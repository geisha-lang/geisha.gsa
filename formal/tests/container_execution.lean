import CoreGeisha.ContainerOwnership
import CoreGeisha.Eval

open CoreGeisha

private def i (n : Int32) := Expr.lit (.int n)
private def unitValue := Expr.lit .unit
private def lengthName := "$gs$scope$arrayLen"
private def readName := "$gs$scope$arrayGet"
private def writeName := "$gs$scope$arraySet"
private theorem lengthBuiltin : scopeBuiltin lengthName = some "arrayLen" := by native_decide
private theorem getBuiltin : scopeBuiltin readName = some "arrayGet" := by native_decide
private theorem setBuiltin : scopeBuiltin writeName = some "arraySet" := by native_decide

private def coreValues : OwnershipValues Store where
  eval before bindings term value after :=
    runSteps (fun _ => none) (fun _ => none) 64 (substMany bindings term) before =
      .ok (value, after)
  contents _ value payload := value = .loc 8 ∧ payload = #[i 7]

private theorem substManyLiteral (bindings : List (Ident × Expr)) (literal : Lit) :
    substMany bindings (.lit literal) = .lit literal := by
  induction bindings with
  | nil => rfl
  | cons binding rest ih => simp [substMany, subst, ih]

private theorem evalLiteral (store : Store) (bindings : List (Ident × Expr)) (literal : Lit) :
    coreValues.eval store bindings (.lit literal) (.lit literal) store := by
  change runSteps _ _ 64 (substMany bindings (.lit literal)) store = _
  rw [substManyLiteral]
  simp [runSteps, isValB]

private def noCalls : OwnershipCallees := fun _ => none
private def input : OwnershipInput := ⟨[], [], [], some "record"⟩
private def layout : OwnershipContext :=
  ⟨[⟨"record", "Pocket", 0, some (0, .array)⟩], [], [], [⟨"snapshot", 0, false⟩]⟩
private def vars : OwnershipVariables :=
  ⟨[("counter", .loc 0), ("snapshot", .loc 7)], [("snapshot", (0, false))]⟩

private def state (ordinary : Store) (generation : Nat) (payload : Array Expr)
    (seen : List Expr := []) (staged : StagedBuffers := []) (retired : List ActiveBuffer := []) :
    OwnershipState Store :=
  ⟨ordinary, ⟨some ⟨generation, payload⟩, retired, seen, staged⟩⟩

private def atoms (exprs : List Expr) := OwnershipFlow.args (exprs.map .atom)

private theorem argsOfAtoms {env before gen sources actual}
    (lengths : sources.length = actual.length)
    (evaluated : ∀ pair ∈ sources.zip actual,
      coreValues.eval before.ordinary env.values pair.1 pair.2 before.ordinary)
    (values : ∀ expr ∈ actual, IsValue expr) :
    ExecuteOwnership coreValues noCalls env (atoms sources) before before gen gen (.tuple actual) [] := by
  induction sources generalizing actual with
  | nil =>
    cases actual with
    | nil => exact .argsNil
    | cons => simp at lengths
  | cons source sources ih =>
    cases actual with
    | nil => simp at lengths
    | cons value actual =>
      apply ExecuteOwnership.argsCons (a := []) (b := []) (middle := before)
      · exact .atom (evaluated (source, value) (by simp))
      · exact values value (by simp)
      · exact ih (by simpa using lengths)
          (fun pair mem => evaluated pair (by simp [mem])) (fun e mem => values e (by simp [mem]))

private def lengthFlow := OwnershipFlow.primitive lengthName [(some "snapshot", 0)]
  (atoms [.var "snapshot"])

#guard (checkOwnedExpr 16 input layout 0 false (.applyDir lengthName [.var "snapshot"])).isSome

example : ExecuteOwnership coreValues noCalls vars lengthFlow
    (state [] 0 #[i 27]) (state [] 0 #[i 27] [i 1]) 0 0 (i 1) [.access 0 .length] := by
  have args : ExecuteOwnership coreValues noCalls vars (atoms [.var "snapshot"])
      (state [] 0 #[i 27]) (state [] 0 #[i 27]) 0 0 (.tuple [.loc 7]) [] := by
    apply argsOfAtoms
    · rfl
    · intro pair member
      simp at member
      subst pair
      cbv
    · intro value member
      simp at member
      subst value
      exact .loc _
  exact .primitive args (.tuple (by
    intro value member
    simp at member
    subst value
    exact .loc _)) (.alias (name := "snapshot") (old := 0) rfl (arrayLen_resolves lengthBuiltin) .nil)

example (final : Expr × Array Expr)
    (ran : (containerPrimitive lengthName 0 [.loc 7] #[]).bind
      (fun op => containerPrimitiveStep op #[i 27]) = some final) :
    final.2 = #[i 27] := (arrayLen_isReadOnly lengthBuiltin ran).1

private def replacing := OwnershipFlow.seq (.replace "fresh") lengthFlow
#guard (checkOwnershipFlow [("fresh", true), ("snapshot", false)] replacing).isNone

example : runOwnership false false (state [] 5 #[i 29]).owned [.access 4 .length] =
    .error (.inl .dangling) := rfl

example : runOwnership false true ⟨none, [], [], []⟩ [] = .error (.inl .doubleFree) := rfl

private def freshWrite := OwnershipFlow.primitive writeName [(some "fresh", 0)]
  (atoms [.var "fresh", i 0, i 99])
private def afterPromotion := OwnershipFlow.primitive readName [(none, 0)]
  (atoms [.loc 8, i 0])
private def replaceAfterWrite := OwnershipFlow.bind "fresh" (.atom (.loc 8)) (some true)
  (.seq freshWrite (.seq (.replace "fresh") afterPromotion))
private def stagedActions : List OwnershipAction :=
  [.stage "fresh" #[i 7], .pending 0 "fresh" (.store 0 (i 99)),
    .replace 0 "fresh", .access 1 (.load 0), .unstage "fresh"]

#guard (checkOwnershipFlow [] replaceAfterWrite).isSome

private theorem setPrimitive {st callee target}
    (builtin : scopeBuiltin callee = some "arraySet") :
    primitiveResolved coreValues st callee 0 [target, i 0, i 99] (.store 0 (i 99)) := by
  simp [primitiveResolved, containerPrimitive, builtin]
  rfl

private theorem getPrimitive {st callee target index}
    (builtin : scopeBuiltin callee = some "arrayGet") :
    primitiveResolved coreValues st callee 0 [target, i index] (.load index.toInt) := by
  simp [primitiveResolved, containerPrimitive, builtin]
  rfl

-- A staged mutation is visible to the very next managed read, including
-- its returned value. The lexical exit drops the slot in both replays.
example : ExecuteOwnership coreValues noCalls ⟨[], []⟩ replaceAfterWrite
    (state [] 0 #[i 1]) (state [] 1 #[i 99] [i 99, unitValue] [] [⟨0, #[i 1]⟩])
    0 1 (i 99) stagedActions := by
  apply ExecuteOwnership.bindStaged (value := .loc 8) (middle := state [] 0 #[i 1])
    (first := []) (payload := #[i 7])
    (rest := [.pending 0 "fresh" (.store 0 (i 99)), .replace 0 "fresh", .access 1 (.load 0)])
    (finish := state [] 1 #[i 99] [i 99, unitValue] [("fresh", #[i 99])] [⟨0, #[i 1]⟩])
  · apply ExecuteOwnership.atom
    cbv
  · exact .loc _
  · exact ⟨rfl, rfl⟩
  · apply ExecuteOwnership.seq (a := [.pending 0 "fresh" (.store 0 (i 99))])
      (b := [.replace 0 "fresh", .access 1 (.load 0)])
      (middle := state [] 0 #[i 1] [unitValue] [("fresh", #[i 99])])
    · apply ExecuteOwnership.primitive (actual := [.loc 8, i 0, i 99]) (argumentActions := [])
        (actions := [.pending 0 "fresh" (.store 0 (i 99))])
        (middle := state [] 0 #[i 1] [] [("fresh", #[i 7])])
      · apply argsOfAtoms
        · rfl
        · intro pair member
          simp [i] at member
          rcases member with rfl | rfl | rfl <;> cbv
        · intro v member
          simp [i] at member
          rcases member with rfl | rfl | rfl
          · exact .loc _
          · exact .lit _
          · exact .lit _
      · apply IsValue.tuple
        intro v member
        simp [i] at member
        rcases member with rfl | rfl | rfl
        · exact .loc _
        · exact .lit _
        · exact .lit _
      · exact .staged (name := "fresh") (old := 0) rfl (setPrimitive setBuiltin) .nil
    · exact .lit .unit
    · apply ExecuteOwnership.seq (a := [.replace 0 "fresh"]) (b := [.access 1 (.load 0)])
        (middle := state [] 1 #[i 99] [unitValue] [("fresh", #[i 99])] [⟨0, #[i 1]⟩])
      · exact .replace (old := 0) rfl
      · exact .lit .unit
      · apply ExecuteOwnership.primitive (actual := [.loc 8, i 0]) (argumentActions := [])
          (actions := [.access 1 (.load 0)])
          (middle := state [] 1 #[i 99] [unitValue] [("fresh", #[i 99])] [⟨0, #[i 1]⟩])
        · apply argsOfAtoms
          · rfl
          · intro pair member
            simp [i] at member
            rcases member with rfl | rfl <;> cbv
          · intro v member
            simp [i] at member
            rcases member with rfl | rfl
            · exact .loc _
            · exact .lit _
        · apply IsValue.tuple
          intro v member
          simp [i] at member
          rcases member with rfl | rfl
          · exact .loc _
          · exact .lit _
        · exact .active (getPrimitive (index := 0) getBuiltin) .nil

example (heap : Bool) :
    (runOwnership heap false (state [] 0 #[i 1]).owned stagedActions).map
      (fun memory => (memory.current.map (·.payload), memory.observed, memory.staged)) =
      .ok (some #[i 99], [i 99, unitValue], []) := by cases heap <;> rfl

private def negative := Expr.applyDir readName [.var "snapshot", i (-1)]
#guard (checkOwnedExpr 16 input layout 0 false negative).isSome

private theorem negativeRun : ExecuteOwnership coreValues noCalls vars
    (.primitive readName [(some "snapshot", 0)] (atoms [.var "snapshot", i (-1)]))
    (state [] 0 #[i 7]) (state [] 0 #[i 7]) 0 0 (.trap .hostTrap) [.access 0 (.load (-1))] := by
  apply ExecuteOwnership.primitive (actual := [.loc 7, i (-1)]) (argumentActions := [])
    (actions := [.access 0 (.load (-1))]) (middle := state [] 0 #[i 7])
  · apply argsOfAtoms
    · rfl
    · intro pair member
      simp [i] at member
      rcases member with rfl | rfl <;> cbv
    · intro v member
      simp [i] at member
      rcases member with rfl | rfl
      · exact .loc _
      · exact .lit _
  · apply IsValue.tuple
    intro v member
    simp [i] at member
    rcases member with rfl | rfl
    · exact .loc _
    · exact .lit _
  · exact .alias (name := "snapshot") (old := 0) rfl (getPrimitive (index := -1) getBuiltin) .nil

example (heap : Bool) :
    runOwnership heap false (state [] 0 #[i 7]).owned [.access 0 (.load (-1))] =
      .error (.inr .hostTrap) := by cases heap <;> rfl

private def counter := Expr.cellGet (.var "counter")
private def increment := Expr.cellSet (.var "counter") (.bin .add counter (i 1))
private def condition := Expr.bin .eqInt counter (i 1)
private def write := Expr.applyDir writeName [.var "snapshot", i 0, i 99]

private def readCounter := OwnershipFlow.ordinary .cellGet (atoms [.var "counter"])
private def counterOp (op : BinOp) :=
  OwnershipFlow.ordinary (.bin op) (.args [readCounter, .atom (i 1)])
private def incFlow := OwnershipFlow.ordinary .cellSet
  (.args [.atom (.var "counter"), counterOp .add])
private def writeFlow := OwnershipFlow.primitive writeName [(some "snapshot", 0)]
  (atoms [.var "snapshot", i 0, i 99])

private theorem counterExec (env : OwnershipVariables) (before : OwnershipState Store) (count : Int32)
    (located : coreValues.eval before.ordinary env.values (.var "counter") (.loc 0) before.ordinary)
    (read : coreValues.eval before.ordinary [] (.cellGet (.loc 0)) (i count) before.ordinary) :
    ExecuteOwnership coreValues noCalls env readCounter before before 0 0 (i count) [] := by
  refine .ordinary (.argsCons (a := []) (b := []) (.atom located) (.loc _) .argsNil)
    (.tuple ?_) rfl read
  intro value member
  simp at member
  subst value
  exact .loc _

private theorem counterOpExec (env : OwnershipVariables) (before : OwnershipState Store)
    (op : BinOp) (count : Int32) (result : Lit)
    (read : ExecuteOwnership coreValues noCalls env readCounter before before 0 0 (i count) [])
    (operation : coreValues.eval before.ordinary [] (.bin op (i count) (i 1))
      (.lit result) before.ordinary) :
    ExecuteOwnership coreValues noCalls env (counterOp op) before before 0 0 (.lit result) [] := by
  refine .ordinary (.argsCons (a := []) (b := []) read (.lit _)
    (.argsCons (a := []) (b := []) (.atom (finish := before.ordinary) ?_) (.lit _) .argsNil))
    (.tuple ?_) rfl operation
  · exact evalLiteral _ _ _
  · intro value member
    simp at member
    rcases member with rfl | rfl <;> exact .lit _

private theorem incrementOnce (owned : OwnershipMemory) :
    ExecuteOwnership coreValues noCalls vars incFlow
      ⟨[i 0, i 7], owned⟩ ⟨[i 1, i 7], owned⟩ 0 0 unitValue [] := by
  have first : ExecuteOwnership coreValues noCalls vars (.atom (.var "counter"))
      ⟨[i 0, i 7], owned⟩ ⟨[i 0, i 7], owned⟩ 0 0 (.loc 0) [] := by
    apply ExecuteOwnership.atom
    cbv
  have rhs := counterOpExec vars ⟨[i 0, i 7], owned⟩ .add 0 (.int 1)
    (counterExec _ _ 0 (by cbv) (by cbv)) (by cbv)
  refine .ordinary (.argsCons (a := []) (b := []) first (.loc _)
    (.argsCons (a := []) (b := []) rhs (.lit _) .argsNil)) (.tuple ?_) rfl ?_
  · intro value member
    simp at member
    rcases member with rfl | rfl
    · exact .loc _
    · exact .lit _
  · cbv

private theorem writeOnce (env : OwnershipVariables) (store : Store)
    (snapshot : coreValues.eval store env.values (.var "snapshot") (.loc 7) store)
    (alias : env.aliases.lookup "snapshot" = some (0, false)) :
    ExecuteOwnership coreValues noCalls env writeFlow (state store 0 #[i 7])
      (state store 0 #[i 99] [unitValue]) 0 0 unitValue [.access 0 (.store 0 (i 99))] := by
  have arguments : ExecuteOwnership coreValues noCalls env
      (atoms [.var "snapshot", i 0, i 99]) (state store 0 #[i 7]) (state store 0 #[i 7]) 0 0
      (.tuple [.loc 7, i 0, i 99]) [] := by
    apply argsOfAtoms
    · rfl
    · intro pair member
      simp [i] at member
      rcases member with rfl | rfl | rfl
      · exact snapshot
      · exact evalLiteral _ _ _
      · exact evalLiteral _ _ _
    · intro v member
      simp [i] at member
      rcases member with rfl | rfl | rfl
      · exact .loc _
      · exact .lit _
      · exact .lit _
  refine .primitive arguments (.tuple ?_) (.alias alias (setPrimitive setBuiltin) .nil)
  intro v member
  simp [i] at member
  rcases member with rfl | rfl | rfl
  · exact .loc _
  · exact .lit _
  · exact .lit _

private def sourceBranch := Expr.if_ condition write unitValue
private def managedLet := Expr.let_ "u" increment sourceBranch
private def managedCondition := Expr.if_ (.block [increment, condition]) write unitValue
private def projected (expression : Expr) :=
  ((checkOwnedExpr 128 input layout 0 false expression).getD { epoch := 0 }).effects

set_option maxRecDepth 4096 in
private theorem letProjection : projected managedLet =
    .bind "u" incFlow none (.branch (counterOp .eqInt) writeFlow (.atom unitValue)) := by cbv

set_option maxRecDepth 4096 in
private theorem conditionProjection : projected managedCondition =
    .branch (.seq incFlow (counterOp .eqInt)) writeFlow (.atom unitValue) := by cbv

-- Give the opaque arraySet primitive a one-element heap implementation
-- in Core. The source expression itself is unchanged.
private def referenceFunctions : FunEnv := fun name =>
  if name == writeName then
    some ⟨writeName, [("array", .cell .int), ("index", .int), ("value", .int)], .void,
      .cellSet (.var "array") (.var "value")⟩
  else none

private def referenceBindings : List (Ident × Expr) :=
  [("counter", .loc 0), ("snapshot", .loc 1)]

example : runSteps (fun _ => none) referenceFunctions 64
    (substMany referenceBindings managedLet) [i 0, i 7] =
    .ok (unitValue, [i 1, i 99]) := by cbv

example : runSteps (fun _ => none) referenceFunctions 64
    (substMany referenceBindings managedCondition) [i 0, i 7] =
    .ok (unitValue, [i 1, i 99]) := by cbv

private def withUnit : OwnershipVariables :=
  { vars with values := ("u", unitValue) :: vars.values }

example : ExecuteOwnership coreValues noCalls vars (projected managedLet)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [letProjection]
  apply ExecuteOwnership.bind (middle := state [i 1, i 7] 0 #[i 7]) (first := [])
    (value := unitValue) (rest := [.access 0 (.store 0 (i 99))])
  · decide
  · exact incrementOnce _
  · exact .lit .unit
  · change ExecuteOwnership coreValues noCalls withUnit _ _ _ _ _ _ _
    apply ExecuteOwnership.yes (middle := state [i 1, i 7] 0 #[i 7]) (test := [])
      (actions := [.access 0 (.store 0 (i 99))])
    · exact counterOpExec _ _ .eqInt 1 (.bool true) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)
    · exact writeOnce withUnit _ (by cbv) rfl

example : ExecuteOwnership coreValues noCalls vars (projected managedCondition)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [conditionProjection]
  apply ExecuteOwnership.yes (middle := state [i 1, i 7] 0 #[i 7]) (test := [])
    (actions := [.access 0 (.store 0 (i 99))])
  · apply ExecuteOwnership.seq (a := []) (b := []) (middle := state [i 1, i 7] 0 #[i 7])
    · exact incrementOnce _
    · exact .lit .unit
    · exact counterOpExec _ _ .eqInt 1 (.bool true) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)
  · exact writeOnce vars _ (by cbv) rfl

private def loopCondition := Expr.bin .ltInt counter (i 1)
private def loopExpr := Expr.while_ loopCondition (.block [write, increment])

set_option maxRecDepth 4096 in
private theorem loopProjection : projected loopExpr =
    .loop (counterOp .ltInt) (.seq writeFlow incFlow) := by cbv

-- The counter is in the ordinary Core Store and advances before the next
-- test; the write persists in the managed heap.
example : ExecuteOwnership coreValues noCalls vars (projected loopExpr)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [loopProjection]
  apply ExecuteOwnership.loopMore (middle := state [i 0, i 7] 0 #[i 7])
    (afterBody := state [i 1, i 7] 0 #[i 99] [unitValue])
    (a := []) (b := [.access 0 (.store 0 (i 99))]) (c := [])
  · exact counterOpExec _ _ .ltInt 0 (.bool true) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)
  · apply ExecuteOwnership.seq (a := [.access 0 (.store 0 (i 99))]) (b := [])
      (middle := state [i 0, i 7] 0 #[i 99] [unitValue])
    · exact writeOnce vars _ (by cbv) rfl
    · exact .lit .unit
    · exact incrementOnce _
  · exact .lit .unit
  · apply ExecuteOwnership.loopDone
    exact counterOpExec _ _ .ltInt 1 (.bool false) (counterExec _ _ _ (by cbv) (by cbv)) (by cbv)


private def sideEffectArgument := Expr.applyDir writeName [.var "snapshot", .block [increment, i 0], i 99]

set_option maxRecDepth 4096 in
private theorem argumentProjection : projected sideEffectArgument =
    .primitive writeName [(some "snapshot", 0)]
      (.args [.atom (.var "snapshot"), .seq incFlow (.atom (i 0)), .atom (i 99)]) := by cbv

example : ExecuteOwnership coreValues noCalls vars (projected sideEffectArgument)
    (state [i 0, i 7] 0 #[i 7]) (state [i 1, i 7] 0 #[i 99] [unitValue]) 0 0
    unitValue [.access 0 (.store 0 (i 99))] := by
  rw [argumentProjection]
  apply ExecuteOwnership.primitive (actual := [.loc 7, i 0, i 99]) (argumentActions := [])
    (actions := [.access 0 (.store 0 (i 99))]) (middle := state [i 1, i 7] 0 #[i 7])
  · apply ExecuteOwnership.argsCons (a := []) (b := []) (middle := state [i 0, i 7] 0 #[i 7])
    · apply ExecuteOwnership.atom
      cbv
    · exact .loc _
    · apply ExecuteOwnership.argsCons (a := []) (b := []) (middle := state [i 1, i 7] 0 #[i 7])
      · apply ExecuteOwnership.seq (a := []) (b := []) (middle := state [i 1, i 7] 0 #[i 7])
        · exact incrementOnce _
        · exact .lit .unit
        · exact .atom (evalLiteral _ _ _)
      · exact .lit _
      · exact .argsCons (a := []) (b := []) (.atom (evalLiteral _ _ _)) (.lit _) .argsNil
  · apply IsValue.tuple
    intro v member
    simp [i] at member
    rcases member with rfl | rfl | rfl
    · exact .loc _
    · exact .lit _
    · exact .lit _
  · exact .alias (name := "snapshot") (old := 0) rfl (setPrimitive setBuiltin) .nil

-- A trapping initializer produces no execution of the body.
set_option maxRecDepth 4096 in
example : ExecuteOwnership coreValues noCalls vars (projected (.let_ "u" negative unitValue))
    (state [] 0 #[i 7]) (state [] 0 #[i 7]) 0 0 (.trap .hostTrap)
    [.access 0 (.load (-1))] := by
  refine .trapFirst (first := .primitive readName [(some "snapshot", 0)]
    (atoms [.var "snapshot", i (-1)])) ?_ negativeRun
  cbv
