#!/usr/bin/env python3
"""
Multi-Backend Differential Fuzzer & Parity Regression Suite for Geisha.

Compares independent execution backends on deterministic regressions and
type-directed randomly generated Geisha programs:
  - Native LLVM -O0 --contracts=check
  - Native LLVM -O2 --verified-opt
  - JS backend (--target js) via Node.js (when node is available)
  - WasmGC backend (--target wasm-gc) via Node.js (when node is available)
  - Wasm32 backend (--target wasm32) via Node.js (when --wasm-rt & node are available)
  - Lean 4 Core Checker & small-step --eval (when --checker is passed)

Usage:
  python3 tests/test_diff_fuzz.py ./build/geisha2 [--runtime ./build/libgeisha_runtime.a]
                                                  [--wasm-rt ./build/wasm_rt.o]
                                                  [--checker ./formal/.lake/build/bin/geisha-check]
                                                  [--count 16] [--seed 4200] [--workers 4]
"""

import argparse
import concurrent.futures
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

IS_WIN = sys.platform == "win32"
EXE_EXT = ".exe" if IS_WIN else ""


def run_cmd(cmd, timeout=30, env=None):
    try:
        p = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout,
            encoding="utf-8",
            errors="replace",
            env=env,
        )
        return p.returncode, p.stdout.strip().replace("\r\n", "\n"), p.stderr.strip().replace("\r\n", "\n")
    except subprocess.TimeoutExpired:
        return -999, "", "TIMEOUT"


class ProgramGen:
    def __init__(self, rng: random.Random):
        self.rng = rng
        self.vid = 0

    def fresh(self, prefix="v"):
        self.vid += 1
        return f"{prefix}{self.vid}"

    def int_lit(self) -> str:
        pool = [
            "0", "1", "-1", "2", "-2", "3", "7", "-7", "15", "16", "31", "32", "33", "63",
            "255", "-256", "1024", "2147483647", "(-2147483647 - 1)", "(-2147483647)",
        ]
        if self.rng.random() < 0.7:
            return self.rng.choice(pool)
        return str(self.rng.randint(-1000, 1000))

    def gen_int_expr(self, env: dict, depth: int) -> str:
        int_vars = [k for k, t in env.items() if t == "Int"]
        cell_vars = [k for k, t in env.items() if t == "CellInt"]
        fn_vars = [k for k, t in env.items() if t == "FnInt"]
        val_vars = [k for k, t in env.items() if t == "Val"]

        if depth <= 0:
            choices = ["lit"]
            if int_vars:
                choices += ["var", "var"]
            if cell_vars:
                choices += ["cell"]
            pick = self.rng.choice(choices)
            if pick == "var":
                return self.rng.choice(int_vars)
            if pick == "cell":
                return f"cellGet({self.rng.choice(cell_vars)})"
            return self.int_lit()

        kind = self.rng.choices(
            ["binop", "unop", "if", "let", "match_val", "call_fn", "closure", "cell_mut", "lit", "var", "shift_div"],
            weights=[24, 10, 12, 12, 12, 8, 8, 10, 6, 8, 14],
            k=1,
        )[0]

        if kind == "var" and int_vars:
            return self.rng.choice(int_vars)
        if kind == "lit":
            return self.int_lit()
        if kind == "unop":
            op = self.rng.choice(["-", "~"])
            e = self.gen_int_expr(env, depth - 1)
            return f"({op}({e}))"
        if kind == "binop":
            op = self.rng.choice(["+", "-", "*", "&", "|", "^"])
            return f"({self.gen_int_expr(env, depth - 1)} {op} {self.gen_int_expr(env, depth - 1)})"
        if kind == "shift_div":
            op = self.rng.choice(["<<", ">>", ">>>", "/", "%"])
            a = self.gen_int_expr(env, depth - 1)
            b = self.gen_int_expr(env, depth - 1)
            if op in ("/", "%"):
                tmp = self.fresh("d")
                return f"{{ let {tmp} = {b}; if ({tmp} == 0) ({a}) else ({a} {op} {tmp}) }}"
            return f"({a} {op} {b})"
        if kind == "if":
            return f"(if ({self.gen_bool_expr(env, depth - 1)}) ({self.gen_int_expr(env, depth - 1)}) else ({self.gen_int_expr(env, depth - 1)}))"
        if kind == "let":
            name = self.rng.choice(int_vars) if (int_vars and self.rng.random() < 0.3) else self.fresh("x")
            rhs = self.gen_int_expr(env, depth - 1)
            env2 = dict(env)
            env2[name] = "Int"
            return f"{{ let {name} = {rhs}; {self.gen_int_expr(env2, depth - 1)} }}"
        if kind == "match_val":
            scrut = self.rng.choice(val_vars) if (val_vars and self.rng.random() < 0.5) else self.gen_val_expr(env, depth - 1)
            a1, b1 = self.fresh("a"), self.fresh("b")
            env_a = dict(env, **{a1: "Int"})
            env_ab = dict(env, **{a1: "Int", b1: "Int"})
            guard = self.gen_bool_expr(env_ab, max(0, depth - 2))
            return (
                f"(match {scrut} {{ "
                f"VLeaf({a1}) -> {self.gen_int_expr(env_a, depth - 1)}, "
                f"VPair({a1}, {b1}) if ({guard}) -> {self.gen_int_expr(env_ab, depth - 1)}, "
                f"VPair({a1}, {b1}) -> {self.gen_int_expr(env_ab, depth - 1)}, "
                f"VEmpty -> {self.gen_int_expr(env, depth - 1)} "
                f"}})"
            )
        if kind == "call_fn" and fn_vars:
            return f"({self.rng.choice(fn_vars)}({self.gen_int_expr(env, depth - 1)}))"
        if kind == "closure":
            p = self.fresh("p")
            env2 = dict(env, **{p: "Int"})
            fn_name = self.fresh("cls")
            return f"{{ let {fn_name} = ({p}: Int) -> {self.gen_int_expr(env2, depth - 1)}; {fn_name}({self.gen_int_expr(env, depth - 1)}) }}"
        if kind == "cell_mut" and cell_vars:
            c = self.rng.choice(cell_vars)
            return f"{{ cellSet({c}, ({self.gen_int_expr(env, depth - 1)}) ^ cellGet({c})); cellGet({c}) }}"
        return self.int_lit()

    def gen_bool_expr(self, env: dict, depth: int) -> str:
        if depth <= 0:
            op = self.rng.choice(["==", "!=", "<", "<=", ">", ">="])
            return f"({self.gen_int_expr(env, 0)} {op} {self.gen_int_expr(env, 0)})"
        kind = self.rng.choice(["cmp", "and", "or", "not"])
        if kind == "cmp":
            op = self.rng.choice(["==", "!=", "<", "<=", ">", ">="])
            return f"({self.gen_int_expr(env, depth - 1)} {op} {self.gen_int_expr(env, depth - 1)})"
        if kind in ("and", "or"):
            op = "&&" if kind == "and" else "||"
            return f"({self.gen_bool_expr(env, depth - 1)} {op} {self.gen_bool_expr(env, depth - 1)})"
        return f"(!({self.gen_bool_expr(env, depth - 1)}))"

    def gen_val_expr(self, env: dict, depth: int) -> str:
        c = self.rng.choice(["VEmpty", "VLeaf", "VPair"])
        if c == "VEmpty":
            return "VEmpty"
        if c == "VLeaf":
            return f"VLeaf({self.gen_int_expr(env, max(0, depth - 1))})"
        return f"VPair({self.gen_int_expr(env, max(0, depth - 1))}, {self.gen_int_expr(env, max(0, depth - 1))})"

    def gen_core_program(self) -> str:
        c_step = self.rng.randint(1, 5)
        c_mix = self.rng.randint(1, 17)
        lines = [
            "use std.str.{intToStr}",
            "use std.option.{Option, Some, None}",
            "",
            "data Val { VEmpty, VLeaf(Int), VPair(Int, Int) }",
            "data Tree { TLeaf(Int), TNode(Tree, Val, Tree) }",
            "",
            "def applyN(n: Int, acc: Int, f: Int -> Int): Int =",
            "    if (n <= 0) acc else applyN(n - 1, f(acc), f)",
            "",
            "def foldTree(t: Tree, f: (Int, Int) -> Int): Int = match t {",
            "    TLeaf(x) -> x,",
            "    TNode(l, VEmpty, r) -> f(foldTree(l, f), foldTree(r, f)),",
            "    TNode(l, VLeaf(v), r) -> f(foldTree(l, f) + v, foldTree(r, f)),",
            "    TNode(l, VPair(a, b), r) -> f(foldTree(l, f) ^ a, foldTree(r, f) + b),",
            "}",
            "",
            "def tailHelper(n: Int, acc: Int): Int",
            "    requires n >= 0",
            "    decreases n",
            f"= if (n == 0) acc else tailHelper(n - 1, (acc * {c_mix}) ^ (n + {c_step}))",
            "",
            "def unwrapOpt2(x: Option (Option Int)): Int = match x {",
            "    Some(Some(v)) -> v,",
            "    Some(None) -> -17,",
            "    None -> 31,",
            "}",
            "",
        ]
        env = {"c_stack": "CellInt", "c_esc": "CellInt"}
        body = [
            f"let c_stack = cellNew({self.int_lit()});",
            f"let c_esc = cellNew({self.int_lit()});",
        ]
        for i in range(3):
            v = f"a{i}"
            body.append(f"let {v} = {self.gen_int_expr(env, 2)};")
            env[v] = "Int"
        body.append(f"let v_box = {self.gen_val_expr(env, 1)};")
        env["v_box"] = "Val"
        p = self.fresh("p")
        env_fn = dict(env, **{p: "Int"})
        body.append(f"let f_cap = ({p}: Int) -> {{ cellSet(c_esc, cellGet(c_esc) + {p}); {self.gen_int_expr(env_fn, 2)} }};")
        env["f_cap"] = "FnInt"

        iters = self.rng.randint(2, 5)
        body += [
            "let i_loop = cellNew(0);",
            f"while (cellGet(i_loop) < {iters}) {{",
            "    let cur = cellGet(i_loop);",
            f"    cellSet(c_stack, cellGet(c_stack) + {self.gen_int_expr(env, 2)});",
            "    cellSet(i_loop, cur + 1)",
            "};",
            f"let hof_res = applyN({self.rng.randint(1, 4)}, {self.gen_int_expr(env, 1)}, f_cap);",
        ]
        env["hof_res"] = "Int"
        t_expr = (
            f"TNode(TLeaf({self.gen_int_expr(env, 1)}), {self.gen_val_expr(env, 1)}, "
            f"TNode(TLeaf({self.gen_int_expr(env, 1)}), {self.gen_val_expr(env, 1)}, TLeaf({self.gen_int_expr(env, 1)})))"
        )
        body.append(f"let tree_res = foldTree({t_expr}, (x, y) -> (x * 3) ^ (y + cellGet(c_stack)));")
        env["tree_res"] = "Int"
        body.append(f"let tail_res = tailHelper({self.rng.randint(0, 7)}, {self.gen_int_expr(env, 1)});")
        env["tail_res"] = "Int"
        opt_choice = self.rng.choice([f"Some(Some({self.gen_int_expr(env, 1)}))", "Some(None)", "None"])
        body.append(f"let opt_res = unwrapOpt2({opt_choice});")
        env["opt_res"] = "Int"
        body.append(f"({self.gen_int_expr(env, 2)}) ^ hof_res ^ tree_res ^ tail_res ^ opt_res ^ cellGet(c_stack) ^ cellGet(c_esc)")

        lines.append("pub def compute(): Int = {")
        lines.extend("    " + b for b in body)
        lines += ["}", "", "def main(): Void = printLn(intToStr(compute()))", ""]
        return "\n".join(lines)

    def gen_rich_program(self) -> str:
        n_iters = self.rng.randint(3, 10)
        early_stop = self.rng.randint(1, n_iters + 2)
        arr_n = self.rng.randint(3, 7)
        k1, k2, k3 = self.int_lit(), self.int_lit(), self.int_lit()
        fa = self.rng.choice(["0.0", "-0.0", "1.5", "-2.25", "1.0e20", "1.0e-5", "(0.0 / 0.0)"])
        fb = self.rng.choice(["0.0", "-0.0", "0.5", "-4.0", "2.5", "(1.0 / 0.0)"])
        fop = self.rng.choice(["+", "-", "*", "/"])
        fcmp = self.rng.choice(["==", "!=", "<", "<=", ">", ">="])
        sh_op = self.rng.choice(["<<", ">>", ">>>"])
        sh_n = self.rng.choice(["0", "1", "31", "32", "33", "-1", "63", "64"])
        sc_a = self.rng.choice(["true", "false", f"({k1} < {k2})"])
        sc_b = self.rng.choice(["true", "false", f"({k2} != {k3})"])
        sc_op = self.rng.choice(["&&", "||"])
        s1 = self.rng.choice(["", "a", "hello", "中", "🚀test"])
        s2 = self.rng.choice(["", "b", "world", "ab_cd", "日本語"])

        return f'''use std.str.{{intToStr, i64ToStr, floatToStr}}
use std.option.{{Option, Some, None}}
use std.result.{{Result, Ok, Err}}

data Rec {{ a: Int, b: Int64, c: Float, d: Bool, e: String }}
data Wrap1 {{ W1(Int, Bool) }}
data Wrap2 {{ W2(Wrap1, Option Int) }}
data FnBox {{ FnBox(Int -> Int, Int) }}

def makeCurried(base: Int, c: Cell Int): Int -> Int -> Int =
    (x: Int) -> (y: Int) -> {{
        cellSet(c, cellGet(c) + x + base);
        (x * 3) ^ (y + cellGet(c))
    }}

def whileWithQuestion(limit: Int, stopAt: Int, side: Cell Int): Result Int Int = {{
    let i = cellNew(0);
    let acc = cellNew(1);
    while (cellGet(i) < limit) {{
        let cur = cellGet(i);
        let step = if (cur == stopAt) Err(cur * 100 + cellGet(acc)) else Ok(cur + 3);
        let v = step?;
        cellSet(acc, cellGet(acc) * 5 + v);
        cellSet(side, cellGet(side) ^ v);
        cellSet(i, cur + 1)
    }};
    Ok(cellGet(acc))
}}

def contractLoop(n: Int): Int
    requires n >= 0
    ensures res -> res >= 0
= {{
    let i = cellNew(0);
    let acc = cellNew(0);
    while (cellGet(i) < n)
        invariant cellGet(i) >= 0 && cellGet(i) <= n && cellGet(acc) >= 0
        decreases n - cellGet(i)
    {{
        let cur = cellGet(i);
        cellSet(acc, cellGet(acc) + (cur & 7));
        cellSet(i, cur + 1)
    }};
    cellGet(acc)
}}

pub def compute(): String = {{
    let c_shared = cellNew({k1});
    let curried = makeCurried({k2}, c_shared);
    let f1 = curried(5);
    let f2 = curried(-3);
    let fn_arr = arrayNew(2, f1);
    arraySet(fn_arr, 1, f2);
    let r_cls = (arrayGet(fn_arr, 0))(11) ^ (arrayGet(fn_arr, 1))(17);
    let r_box = match FnBox(f2, {k3}) {{ FnBox(g, arg) -> g(arg) }};

    let sc_cell = cellNew(10);
    let sc_b = ({sc_a}) {sc_op} ({{ cellSet(sc_cell, cellGet(sc_cell) + 77); {sc_b} }});
    let sc_res = (if (sc_b) 1 else 0) + cellGet(sc_cell);

    let q_side = cellNew(0);
    let q_res = match whileWithQuestion({n_iters}, {early_stop}, q_side) {{
        Ok(v) -> v ^ cellGet(q_side),
        Err(e) -> (e * 7) ^ cellGet(q_side),
    }};

    let rec = Rec {{ a: {k1}, b: intToI64({k2}) {sh_op} {sh_n}, c: ({fa}) {fop} ({fb}), d: ({fa}) {fcmp} ({fb}), e: "{s1}" + "{s2}" }};
    let w2 = W2(W1({k3}, rec.d), if (rec.d) Some({k1}) else None);
    let r_w2 = match w2 {{
        W2(W1(x, true), Some(y)) -> x + y,
        W2(W1(x, _), _) -> x ^ rec.a,
    }};

    let arr = arrayNew({arr_n}, {k1});
    arraySet(arr, 0, r_w2);
    let c_res = contractLoop({n_iters});
    let f_str = floatToStr(rec.c);
    let slen = strLen(rec.e);
    let b0 = if (slen > 0) strByteAt(rec.e, 0) else -1;

    intToStr(r_cls ^ r_box ^ arrayGet(arr, 0) ^ c_res)
        + "|" + intToStr(sc_res)
        + "|" + intToStr(q_res)
        + "|" + intToStr(slen) + ":" + intToStr(b0)
        + "|" + f_str
        + "|" + i64ToStr(rec.b)
}}

def main(): Void = printLn(compute())
'''


def eval_program(src: str, cfg: dict, is_core: bool, tag: str):
    tmp = Path(tempfile.mkdtemp(prefix=f"gsa_diff_{tag}_"))
    try:
        gsa = tmp / "prog.gsa"
        gsa.write_text(src, encoding="utf-8")
        gscore = tmp / "prog.gscore"
        ghome = tmp / "ghome"
        ghome.mkdir()
        iso_env = dict(os.environ, GEISHA_HOME=str(ghome))
        results = {}

        # 1. Native -O0 --contracts=check
        bin_o0 = tmp / f"prog_o0{EXE_EXT}"
        cmd0 = [cfg["geisha"], "--no-cache", "-O0", "--contracts=check"]
        if cfg["runtime"]:
            cmd0 += ["--runtime", cfg["runtime"]]
        if is_core and cfg["checker"]:
            cmd0 += ["--dump-core", str(gscore)]
        cmd0 += ["-o", str(bin_o0), str(gsa)]
        rc, _, err = run_cmd(cmd0, env=iso_env)
        if rc != 0:
            return f"[{tag}] native -O0 compile failed:\n{err}\n--- SRC ---\n{src}"
        results["native_o0"] = run_cmd([str(bin_o0)])

        # 2. Lean Core Checker + --eval (when enabled)
        if is_core and cfg["checker"]:
            rc_chk, out_chk, err_chk = run_cmd([cfg["checker"], str(gscore)])
            if rc_chk != 0:
                return f"[{tag}] lean geisha-check rejected valid Core IR:\n{err_chk or out_chk}\n--- SRC ---\n{src}"
            results["lean_eval"] = run_cmd([cfg["checker"], "--eval", "compute", str(gscore)])

        # 3. Native -O2 (with --verified-opt when z3 is available, else --contracts=erase)
        bin_o2 = tmp / f"prog_o2{EXE_EXT}"
        cmd2 = [cfg["geisha"], "--no-cache", "-O2"]
        cmd2.append("--verified-opt" if cfg["has_z3"] else "--contracts=erase")
        if cfg["runtime"]:
            cmd2 += ["--runtime", cfg["runtime"]]
        cmd2 += ["-o", str(bin_o2), str(gsa)]
        rc2, _, err2 = run_cmd(cmd2, env=iso_env)
        o2_key = "native_o2_vopt" if cfg["has_z3"] else "native_o2"
        if rc2 != 0:
            return f"[{tag}] {o2_key} compile failed:\n{err2}\n--- SRC ---\n{src}"
        results[o2_key] = run_cmd([str(bin_o2)])

        # 4. JS & WasmGC (when node is available)
        if cfg["has_node"]:
            js_out = tmp / "prog_js.mjs"
            rc_js, _, err_js = run_cmd([cfg["geisha"], "--no-cache", "--target", "js", "--no-dts", "-o", str(js_out), str(gsa)], env=iso_env)
            if rc_js != 0:
                return f"[{tag}] js compile failed:\n{err_js}\n--- SRC ---\n{src}"
            results["js"] = run_cmd(["node", "--input-type=module", "-e", f'await import("{js_out.resolve().as_uri()}");'])

            wgc_wasm = tmp / "prog_wgc.wasm"
            wgc_mjs = tmp / "prog_wgc.mjs"
            rc_wgc, _, err_wgc = run_cmd([cfg["geisha"], "--no-cache", "--target", "wasm-gc", "--no-dts", "-o", str(wgc_wasm), str(gsa)], env=iso_env)
            if rc_wgc != 0:
                return f"[{tag}] wasm-gc compile failed:\n{err_wgc}\n--- SRC ---\n{src}"
            results["wasmgc"] = run_cmd(["node", "--input-type=module", "-e", f'await import("{wgc_mjs.resolve().as_uri()}");'])

            if is_core and cfg["wasm_rt"]:
                w32_wasm = tmp / "prog_w32.wasm"
                rc_w32, _, err_w32 = run_cmd([
                    cfg["geisha"], "--no-cache", "--target", "wasm32", "--export", "compute",
                    "--runtime", cfg["wasm_rt"], "-o", str(w32_wasm), str(gsa),
                ], env=iso_env)
                if rc_w32 != 0:
                    return f"[{tag}] wasm32 compile failed:\n{err_w32}\n--- SRC ---\n{src}"
                w32_js = (
                    f'const fs=require("fs");const b=fs.readFileSync({str(w32_wasm)!r});'
                    'const imports={env:new Proxy({},{get:()=>()=>0})};'
                    'WebAssembly.instantiate(b,imports).then(({instance})=>{'
                    'console.log(String(instance.exports.compute()));});'
                )
                results["wasm32"] = run_cmd(["node", "-e", w32_js])

        ref = results["native_o0"]
        mismatches = {k: v for k, v in results.items() if v[0] != ref[0] or v[1] != ref[1]}
        if mismatches or ref[0] != 0:
            lines = [f"[{tag}] DIFFERENTIAL MISMATCH:"]
            for k, v in results.items():
                lines.append(f"  {k}: rc={v[0]} out={v[1]!r} err={v[2][:200]!r}")
            lines.append("--- SRC ---")
            lines.append(src)
            return "\n".join(lines)
        return None
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def run_deterministic_regressions(cfg: dict):
    # 1. JS unary negation of negative literals (Int, Int64, Float, Float32)
    unneg_src = '''use std.str.{intToStr, i64ToStr, floatToStr}
pub def compute(): String = {
    let a = -(-5);
    let b = -(-145);
    let c = -(-1.5);
    let d = -(-intToI64(42));
    let f32v: Float32 = -(-floatToF32(2.5));
    let f32bit = if (f32v > floatToF32(2.0)) 1 else 0;
    intToStr(a) + "|" + intToStr(b) + "|" + floatToStr(c) + "|" + i64ToStr(d) + "|" + intToStr(f32bit)
}
def main(): Void = printLn(compute())
'''
    err = eval_program(unneg_src, cfg, is_core=False, tag="reg_js_unneg")
    if err:
        return err

    # 2. floatToStr exact cross-backend parity (incl. exact decimal midpoints, subnormals, max finite, & null/cap<=0 ABI guards)
    f2s_src = '''use std.option.{Option, Some, None}
use std.str.{floatToStr, intToStr}
extern "gs_fmt_f64" def raw_fmt_f64(f: Float, buf: Option Ptr, cap: Int32): Int32
pub def compute(): String = {
    let mid = 1.0 + 1.0 / 131072.0;
    let buf = ptrAllocBytes(8);
    let n_null = i32ToInt(raw_fmt_f64(12.25, None, 0i32));
    let n_neg = i32ToInt(raw_fmt_f64(12.25, Some(buf), -1i32));
    floatToStr(0.0)
        + "|" + floatToStr(-0.0)
        + "|" + floatToStr(1.0)
        + "|" + floatToStr(1.5)
        + "|" + floatToStr(0.1 + 0.2)
        + "|" + floatToStr(mid)
        + "|" + floatToStr(-mid)
        + "|" + floatToStr(9.999999999999999e-5)
        + "|" + floatToStr(1.0e-4)
        + "|" + floatToStr(1.0e-5)
        + "|" + floatToStr(1.0e-6)
        + "|" + floatToStr(1.0e14)
        + "|" + floatToStr(1.0e15)
        + "|" + floatToStr(1.0e20)
        + "|" + floatToStr(5.0e-324)
        + "|" + floatToStr(1.7976931348623157e+308)
        + "|" + floatToStr(1.0 / 0.0)
        + "|" + floatToStr(-1.0 / 0.0)
        + "|" + floatToStr(0.0 / 0.0)
        + "|" + intToStr(n_null) + ":" + intToStr(n_neg)
}
def main(): Void = printLn(compute())
'''
    err = eval_program(f2s_src, cfg, is_core=False, tag="reg_float_to_str_parity")
    if err:
        return err

    # 3. Binary & unary op type errors must report actual vs expected in the right order
    diag_cases = [
        ("bad_shift", "def main(): Void = { let _ = intToI64(1) << intToI64(3); () }\n", "has type `Int64`, expected `Int`"),
        ("bad_and", "def main(): Void = { let _ = 42 && true; () }\n", "has type `Int`, expected `Bool`"),
        ("bad_not", "def main(): Void = { let _ = !42; () }\n", "has type `Int`, expected `Bool`"),
        ("bad_cmp", "def main(): Void = { let _ = 1 == true; () }\n", "has type `Bool`, expected `Int`"),
        ("bad_bit", "def main(): Void = { let _ = 1 & true; () }\n", "has type `Bool`, expected `Int`"),
    ]
    with tempfile.TemporaryDirectory(prefix="gsa_diff_diag_") as d:
        for name, code, expect in diag_cases:
            p = Path(d) / f"{name}.gsa"
            p.write_text(code, encoding="utf-8")
            rc, out, err_s = run_cmd([cfg["geisha"], "check", str(p)])
            combined = out + "\n" + err_s
            if rc == 0 or expect not in combined:
                return f"[reg_diag_{name}] expected {expect!r}, got rc={rc}:\n{combined}"

    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("geisha_bin", help="Path to geisha compiler binary")
    ap.add_argument("--runtime", default="", help="Path to libgeisha_runtime.a")
    ap.add_argument("--wasm-rt", default="", help="Path to wasm_rt.o")
    ap.add_argument("--checker", default="", help="Path to Lean geisha-check binary")
    ap.add_argument("--count", type=int, default=16, help="Number of randomized programs to test")
    ap.add_argument("--seed", type=int, default=4200, help="Base PRNG seed")
    ap.add_argument("--workers", type=int, default=4, help="Parallel worker processes")
    args = ap.parse_args()

    if args.wasm_rt and not Path(args.wasm_rt).is_file():
        ap.error(f"--wasm-rt path does not exist: {args.wasm_rt}")
    if args.checker and not Path(args.checker).is_file():
        ap.error(f"--checker path does not exist: {args.checker}")

    cfg = {
        "geisha": str(Path(args.geisha_bin).resolve()),
        "runtime": str(Path(args.runtime).resolve()) if args.runtime else "",
        "wasm_rt": str(Path(args.wasm_rt).resolve()) if args.wasm_rt else "",
        "checker": str(Path(args.checker).resolve()) if args.checker else "",
        "has_node": shutil.which("node") is not None,
        "has_z3": shutil.which("z3") is not None,
    }

    t0 = time.time()
    reg_err = run_deterministic_regressions(cfg)
    if reg_err:
        print(reg_err, file=sys.stderr)
        sys.exit(1)

    tasks = []
    for i in range(args.count):
        s = args.seed + i
        is_core = (s % 2 == 0)
        gen = ProgramGen(random.Random(s))
        src = gen.gen_core_program() if is_core else gen.gen_rich_program()
        tasks.append((src, is_core, f"{'core' if is_core else 'rich'}_s{s}"))

    failures = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=max(1, args.workers)) as ex:
        futs = [ex.submit(eval_program, src, cfg, is_core, tag) for src, is_core, tag in tasks]
        for fut in concurrent.futures.as_completed(futs):
            err = fut.result()
            if err:
                failures.append(err)

    if failures:
        for f in failures[:3]:
            print(f, file=sys.stderr)
        print(f"FAIL [diff_fuzz]: {len(failures)}/{args.count} randomized programs failed", file=sys.stderr)
        sys.exit(1)

    backends = ["native-O0", "native-O2+vopt" if cfg["has_z3"] else "native-O2"]
    if cfg["has_node"]:
        backends += ["js", "wasm-gc"]
        if cfg["wasm_rt"]:
            backends.append("wasm32")
    if cfg["checker"]:
        backends.append("lean-eval")
    print(f"PASS [diff_fuzz]: 3 regressions + {args.count} randomized programs matched across {', '.join(backends)} ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
