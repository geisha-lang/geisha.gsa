import CoreGeisha.ContainerOwnership
import CoreGeisha.Eval

open CoreGeisha

private def lengthName := "$gs$scope$arrayLen"

private def input : OwnershipInput := ⟨[], [], [], some "record"⟩
private def layout : OwnershipContext :=
  ⟨[⟨"record", "Pocket", 0, some (0, .array)⟩], [], [], [⟨"snapshot", 0, false⟩]⟩
private def body := Expr.applyDir lengthName [.var "snapshot"]
private def vars : OwnershipVariables := ⟨[("snapshot", .loc 7)], [("snapshot", (4, false))]⟩
private def ordinary : OwnershipValues Unit where
  eval _ env expr value _ := substMany env expr = value
  contents _ _ _ := False

#guard (checkOwnedExpr 16 input layout 0 false body).isSome

-- The source-level length call must dispatch to a length operation with the
-- generation stored by the lexical binding.
private theorem builtin : scopeBuiltin lengthName = some "arrayLen" := by native_decide

example : ExecuteOwnership ordinary (fun _ => none) vars
    (.access (some "snapshot") lengthName 0 [.var "snapshot"]) () () 4 4 [.access 4 .length] := by
  exact .alias rfl (.cons rfl .nil) (arrayLen_resolves builtin)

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

example : runOwnership false false ⟨some ⟨5, #[.lit (.int 29)]⟩, [], [], []⟩ [.access 4 .length]
    = .error (.inl .dangling) := rfl

example : runOwnership false true ⟨none, [], [], []⟩ [] = .error (.inl .doubleFree) := rfl

private def i (n : Int32) := Expr.lit (.int n)
private def readName := "$gs$scope$arrayGet"
private def writeName := "$gs$scope$arraySet"
private theorem getBuiltin : scopeBuiltin readName = some "arrayGet" := by native_decide
private theorem setBuiltin : scopeBuiltin writeName = some "arraySet" := by native_decide

private def stagedValues : OwnershipValues Unit where
  eval _ bindings expr value _ :=
    match expr with
    | .cellGet (.var "cell") => value = .loc 8
    | _ => substMany bindings expr = value
  contents _ value payload := value = .loc 8 ∧ payload = #[i 7]

private def setArgs := [Expr.var "fresh", i 0, i 99]
private def getArgs := [Expr.cellGet (.var "cell"), i 0]
private def replaceAfterWrite : OwnershipFlow :=
  .bind "fresh" (.loc 8) (some true)
    (.seq (.access (some "fresh") writeName 0 setArgs)
      (.seq (.replace "fresh") (.access none readName 0 getArgs)))

private def stagedActions : List OwnershipAction :=
  [.stage "fresh" #[i 7], .pending 0 "fresh" (.store 0 (i 99)),
    .replace 0 "fresh", .access 1 (.load 0), .unstage "fresh"]

#guard (checkOwnershipFlow [] replaceAfterWrite).isSome

example : ExecuteOwnership stagedValues (fun _ => none) ⟨[], []⟩
    replaceAfterWrite () () 0 1 stagedActions := by
  refine ExecuteOwnership.bindStaged (middle := ()) (value := .loc 8) (payload := #[i 7])
    (actions := [.pending 0 "fresh" (.store 0 (i 99)), .replace 0 "fresh", .access 1 (.load 0)])
    rfl ⟨rfl, rfl⟩ ?_
  apply ExecuteOwnership.seq (middle := ())
    (a := [.pending 0 "fresh" (.store 0 (i 99))])
    (b := [.replace 0 "fresh", .access 1 (.load 0)])
  · refine .staged (actual := [.loc 8, i 0, i 99]) rfl
      (.cons (middle := ()) rfl (.cons (middle := ()) rfl (.cons rfl .nil))) ?_
    simp [primitiveResolved, containerPrimitive, setBuiltin]
    rfl
  · apply ExecuteOwnership.seq (a := [.replace 0 "fresh"]) (b := [.access 1 (.load 0)])
    · exact .replace rfl
    · refine .active (actual := [.loc 8, i 0]) (.cons (middle := ()) rfl (.cons rfl .nil)) ?_
      simp [primitiveResolved, containerPrimitive, getBuiltin]
      rfl

-- The same execution replays in both memory modes. Promotion takes the
-- staged payload after the write, and the lexical exit clears its slot.
example (heap : Bool) :
    (runOwnership heap false ⟨some ⟨0, #[i 1]⟩, [], [], []⟩ stagedActions).map
      (fun memory => (memory.current.map (·.payload), memory.observed, memory.staged)) =
      .ok (some #[i 99], [i 99, .lit .unit], []) := by
  cases heap <;> rfl

private def counter := Expr.cellGet (.var "counter")
private def condition := Expr.bin .ltInt counter (i 1)
private def increment := Expr.cellSet (.var "counter") (.bin .add counter (i 1))
private def loopArgs := [Expr.var "snapshot", i 0, i 99]
private def loopFlow := OwnershipFlow.loop condition .pure
  (.seq (.access (some "snapshot") writeName 0 loopArgs) (.step increment))
private def loopVars : OwnershipVariables :=
  ⟨[("counter", .loc 0), ("snapshot", .loc 7)], [("snapshot", (4, false))]⟩

private def coreValues : OwnershipValues Store where
  eval store bindings term value after :=
    runSteps (fun _ => none) (fun _ => none) 16 (substMany bindings term) store =
      .ok (value, after)
  contents _ _ _ := False

-- Ordinary evaluation is a deterministic Core reduction on Store. The
-- first test sees 0, the body writes to the buffer and updates the Cell,
-- then the next test sees 1 and exits without another buffer write.
example : ExecuteOwnership coreValues (fun _ => none) loopVars loopFlow
    [i 0] [i 1] 4 4 [.access 4 (.store 0 (i 99))] := by
  apply ExecuteOwnership.loopMore (afterTest := [i 0]) (afterCondition := [i 0])
    (afterBody := [i 1]) (a := []) (b := [.access 4 (.store 0 (i 99))]) (c := [])
  · exact .pure
  · simp only [coreValues]
    cbv
  · apply ExecuteOwnership.seq (middle := [i 0]) (a := [.access 4 (.store 0 (i 99))]) (b := [])
    · refine .alias (actual := [.loc 7, i 0, i 99]) rfl
        (.cons (middle := [i 0]) ?_ (.cons (middle := [i 0]) ?_ (.cons ?_ .nil))) ?_
      · simp only [coreValues]
        cbv
      · simp only [coreValues]
        cbv
      · simp only [coreValues]
        cbv
      · simp [primitiveResolved, containerPrimitive, setBuiltin]
        rfl
    · apply ExecuteOwnership.step (result := .lit .unit)
      simp only [coreValues]
      cbv
  · apply ExecuteOwnership.loopDone (middle := [i 1]) .pure
    simp only [coreValues]
    cbv

private def coreLoop := Expr.while_ condition
  (.block [.applyDir writeName loopArgs, increment])

private def containsStep : OwnershipFlow → Bool
  | .step (.cellSet (.var "counter") _) => true
  | .seq first rest => containsStep first || containsStep rest
  | .loop _ first rest => containsStep first || containsStep rest
  | _ => false

#guard match checkOwnedExpr 64 input layout 0 false coreLoop with
  | some report => containsStep report.effects
  | none => false

private def negativeArgs := [Expr.var "snapshot", i (-1)]

#guard (checkOwnedExpr 16 input layout 0 false (.applyDir readName negativeArgs)).isSome

example : ExecuteOwnership ordinary (fun _ => none) vars
    (.access (some "snapshot") readName 0 negativeArgs) () () 4 4 [.access 4 (.load (-1))] := by
  refine .alias (actual := [.loc 7, i (-1)]) rfl (.cons (middle := ()) rfl (.cons rfl .nil)) ?_
  simp [primitiveResolved, containerPrimitive, getBuiltin]
  rfl

example (heap : Bool) :
    runOwnership heap false ⟨some ⟨4, #[i 7]⟩, [], [], []⟩ [.access 4 (.load (-1))] =
      .error (.inr .hostTrap) := by
  cases heap <;> rfl
