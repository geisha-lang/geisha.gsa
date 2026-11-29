import CoreGeisha.ContainerOwnership

open CoreGeisha

private def lengthName := "$gs$scope$arrayLen"

private def input : OwnershipInput := ⟨[], [], [], some "record"⟩
private def layout : OwnershipContext :=
  ⟨[⟨"record", "Pocket", 0, some (0, .array)⟩], [], [], [⟨"snapshot", 0, false⟩]⟩
private def body := Expr.applyDir lengthName [.var "snapshot"]
private def vars : OwnershipVariables := ⟨[("snapshot", .loc 7)], [("snapshot", (4, false))]⟩
private def ordinary : OwnershipValues where
  eval env expr value := substMany env expr = value
  contents _ _ := False

#guard (checkOwnedExpr 16 input layout 0 false body).isSome

-- The source-level length call must dispatch to a length operation with the
-- generation stored by the lexical binding.
private theorem builtin : scopeBuiltin lengthName = some "arrayLen" := by native_decide

example : ExecuteOwnership ordinary (fun _ => none) vars
    (.access (some "snapshot") lengthName 0 [.var "snapshot"]) 4 4 [.access 4 .length] := by
  refine .alias (actual := [.loc 7]) rfl rfl ?_ ?_
  · simp [ordinary, vars, substMany, subst]
  · exact arrayLen_resolves builtin

example (final : Expr × Array Expr)
    (ran : (containerPrimitive lengthName 0 [.loc 7] #[]).bind
      (fun op => containerPrimitiveStep op #[.lit (.int 27)]) = some final) :
    final.2 = #[.lit (.int 27)] := by
  exact (arrayLen_isReadOnly builtin ran).1

-- Executions resolve their actual references, including stale ones.
-- The independent static check, rather than a guard in the semantics,
-- excludes this sequence for checked expressions.
private def replacing :=
  OwnershipFlow.seq (.replace "fresh") (.access (some "snapshot") lengthName 0 [.var "snapshot"])

#guard (checkOwnershipFlow [("fresh", true), ("snapshot", false)] replacing).isNone

example : runOwnership false false ⟨some ⟨5, #[.lit (.int 29)]⟩, [], []⟩ [.access 4 .length]
    = .error (.inl .dangling) := rfl

example : runOwnership false true ⟨none, [], []⟩ [] = .error (.inl .doubleFree) := rfl
