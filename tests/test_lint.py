#!/usr/bin/env python3
"""End-to-end tests for `geisha lint`."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path


def run_lint(geisha_bin: str, args: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [geisha_bin, "lint", *args],
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        check=False,
    )


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: test_lint.py <geisha-bin>", file=sys.stderr)
        return 2
    geisha_bin = sys.argv[1]

    with tempfile.TemporaryDirectory(prefix="geisha_lint_test_") as td:
        tmp = Path(td)

        # 1. All 6 lint rules triggered + JSON output + --deny-warnings exit code
        bad_file = tmp / "bad.gsa"
        bad_file.write_text(
            "\n".join(
                [
                    "use std.str.{intToStr, strStartsWith}",
                    "use std.option.{Option, Some, None}",
                    "",
                    "def unusedHelper(a: Int): Int = a + 1",
                    "",
                    "verified def recSum(n: Int): Int",
                    "    requires n >= 0",
                    "    decreases n",
                    "= if (n <= 0) 0 else n + recSum(n - 1)",
                    "",
                    "def testMatch(o: Option Int): Int = match o {",
                    "    Some(x) -> 1,",
                    "    _ -> 2,",
                    "    None -> 0,",
                    "}",
                    "",
                    "def testShadow(old: Int): Int = {",
                    "    let unusedLocal = 42;",
                    "    old + 1",
                    "}",
                    "",
                    "pub def main(): Void = {",
                    "    let _ = recSum(3);",
                    "    let _ = testMatch(None);",
                    "    let _ = testShadow(1);",
                    "    printLn(intToStr(1))",
                    "}",
                    "",
                ]
            ),
            encoding="utf-8",
        )

        res_json = run_lint(geisha_bin, ["--json", "--deny-warnings", str(bad_file)])
        assert res_json.returncode == 1, f"expected exit 1 with --deny-warnings, got {res_json.returncode}: {res_json.stdout} {res_json.stderr}"
        data = json.loads(res_json.stdout)
        assert data["ok"] is False
        rules = {w["rule"] for w in data["warnings"]}
        expected_rules = {
            "unused-var",
            "unused-import",
            "unused-private",
            "unreachable-arm",
            "shadowed-binding",
            "verified-recursion",
        }
        missing = expected_rules - rules
        assert not missing, f"missing lint rules {missing} in {rules}\nfull={data}"

        # 1b. Geisha Taste lint rules
        taste_file = tmp / "taste.gsa"
        taste_file.write_text(
            "\n".join(
                [
                    "data BadBox { MkBadBox { val: Int } }",
                    "",
                    "def tasteChecks(b: Bool, p: (Int, Int)): Bool = {",
                    "    let c = cellNew(1);",
                    "    let r = if (b) true else false;",
                    "    let v = match p { (x, y) -> x + y };",
                    "    (r == true) && (cellGet(c) + v > 0)",
                    "}",
                    "",
                    "pub def main(): Void = {",
                    "    let box = MkBadBox { val: 1 };",
                    "    if (tasteChecks(true, (box.val, 2))) printLn(\"ok\") else ()",
                    "}",
                    "",
                ]
            ),
            encoding="utf-8",
        )
        res_taste = run_lint(geisha_bin, ["--json", str(taste_file)])
        assert res_taste.returncode == 0
        taste_data = json.loads(res_taste.stdout)
        taste_rules = {w["rule"] for w in taste_data["warnings"]}
        expected_taste = {
            "taste-mk-ctor",
            "taste-redundant-cell",
            "taste-redundant-bool",
            "taste-single-arm-match",
        }
        missing_taste = expected_taste - taste_rules
        assert not missing_taste, f"missing taste rules {missing_taste} in {taste_rules}\nfull={taste_data}"

        # 2. Text output uses compact 1D warning[lint/<rule>] format
        res_text = run_lint(geisha_bin, [str(bad_file)])
        assert res_text.returncode == 0, f"without --deny-warnings should exit 0, got {res_text.returncode}"
        assert "warning[lint/unused-var]:" in res_text.stdout
        assert "warning[lint/unused-import]:" in res_text.stdout
        assert "warning[lint/unused-private]:" in res_text.stdout
        assert "warning[lint/unreachable-arm]:" in res_text.stdout
        assert "warning[lint/shadowed-binding]:" in res_text.stdout
        assert "warning[lint/verified-recursion]:" in res_text.stdout

        # 3. `--fix` prefixes unused variables with `_` and eliminates `unused-var`
        fix_file = tmp / "fixable.gsa"
        fix_file.write_text(
            "\n".join(
                [
                    "def f(unusedParam: Int): Int = {",
                    "    let unusedLet = 10;",
                    "    1",
                    "}",
                    "pub def main(): Void = {",
                    "    let _ = f(0);",
                    "    ()",
                    "}",
                    "",
                ]
            ),
            encoding="utf-8",
        )
        res_fix = run_lint(geisha_bin, ["--fix", "--json", "--deny-warnings", str(fix_file)])
        assert res_fix.returncode == 0, f"expected clean after --fix, got {res_fix.returncode}: {res_fix.stdout} {res_fix.stderr}"
        fix_data = json.loads(res_fix.stdout)
        assert fix_data["ok"] is True and fix_data["warnings"] == []
        fixed_src = fix_file.read_text(encoding="utf-8")
        assert "_unusedParam" in fixed_src and "_unusedLet" in fixed_src

        # 4. Clean file exits 0 with 0 warnings
        clean_file = tmp / "clean.gsa"
        clean_file.write_text(
            'pub def main(): Void = printLn("ok")\n',
            encoding="utf-8",
        )
        res_clean = run_lint(geisha_bin, [str(clean_file)])
        assert res_clean.returncode == 0
        assert "(0 warnings)" in res_clean.stdout

    print("PASS [test_lint]: all geisha lint rules, JSON output, --deny-warnings, and --fix passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
