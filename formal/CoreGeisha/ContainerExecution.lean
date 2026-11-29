import CoreGeisha.ScopeAlloc

namespace CoreGeisha

/-! A sequential semantics for the container ownership projection of Core.
    The ordinary Core evaluator supplies the values of non-ownership
    computations. Managed operands, replacements, and frame exit follow
    the rules in this module. -/

/-- Ordered ownership effects of Core. Operands, scrutinees and call
    arguments retain their Core syntax so execution can resolve their
    values and lexical bindings at the corresponding operation. -/
inductive OwnershipFlow where
  | pure
  | seq (first rest : OwnershipFlow)
  | bind (name : Ident) (init : Expr) (alias : Option Bool) (body : OwnershipFlow)
  | project (name : Ident) (pat : Pat) (body : OwnershipFlow)
  | access (source : Option Ident) (callee : Ident) (index : Nat) (args : List Expr)
  | replace (name : Ident)
  | branch (condition : Expr) (yes no : OwnershipFlow)
  | match_ (scrutinee : Expr) (arms : List (Pat × OwnershipFlow))
  | loop (condition : Expr) (test body : OwnershipFlow)
  | call (callee : Ident) (args : List Expr)
  deriving Inhabited

abbrev LiveAliases := List (Ident × Bool)

mutual
/-- The result says whether all runs keep the incoming generation unchanged.
    Both arms of a branch must be checked. A loop that may replace a buffer
    is checked again without any aliases from before the loop. -/
def checkOwnershipFlow (aliases : LiveAliases) : OwnershipFlow → Option Bool
  | .pure => some true
  | .seq first rest => do
    let stable ← checkOwnershipFlow aliases first
    let after ← checkOwnershipFlow (if stable then aliases else []) rest
    return stable && after
  | .bind name _ kind body =>
    checkOwnershipFlow (match kind with | some fresh => (name, fresh) :: aliases | none => aliases) body
  | .project _ _ body => checkOwnershipFlow aliases body
  | .access none _ _ _ => some true
  | .access (some name) _ _ _ =>
    if (aliases.lookup name).isSome then some true else none
  | .replace name =>
    if aliases.lookup name == some true then some false else none
  | .branch _ yes no => do
    let l ← checkOwnershipFlow aliases yes
    let r ← checkOwnershipFlow aliases no
    return l && r
  | .match_ _ arms => checkOwnershipFlowArms aliases arms
  | .loop _ test body => do
    let c ← checkOwnershipFlow aliases test
    let b ← checkOwnershipFlow (if c then aliases else []) body
    if c && b then some true else do
      let _ ← checkOwnershipFlow [] test
      let _ ← checkOwnershipFlow [] body
      return false
  | .call _ _ => some false
termination_by e => sizeOf e

def checkOwnershipFlowArms (aliases : LiveAliases) : List (Pat × OwnershipFlow) → Option Bool
  | [] => some true
  | (_, arm) :: rest => do
    let here ← checkOwnershipFlow aliases arm
    let later ← checkOwnershipFlowArms aliases rest
    return here && later
termination_by arms => sizeOf arms
end

structure ActiveBuffer where
  generation : Nat
  payload : Array Expr
  deriving Repr

/-! ## Executing Core ownership operations

Core itself leaves host primitives opaque. The rules below extend sequential
Core with operations on one managed owner. Active and pending references
are distinct: a fresh replacement can be filled before it becomes current.
-/

inductive ContainerPrimitive where
  | length
  | load (index : Nat)
  | store (index : Nat) (value : Expr)
  | clear (index : Nat) (zero : Expr)
  | readRange (offset count : Nat)
  | copyRange (offset : Nat) (contents : Array Expr)
  | sliceString (count : Nat)
  deriving Repr

private def wordIndex : Expr → Option Nat
  | .lit (.int n) => if n < 0 then none else some n.toInt.toNat
  | .lit (.int64 n) => if n < 0 then none else some n.toInt.toNat
  | _ => none

private def rawByte (n : UInt8) : Expr := .lit (.int (Int32.ofNat n.toNat))

private def wordByte : Expr → Option UInt8
  | .lit (.int n) => some (UInt8.ofNat n.toUInt32.toNat)
  | .lit (.char c) => some (UInt8.ofNat c.toNat)
  | _ => none

private def zeroScalar : Expr → Option Expr
  | .lit (.int _) => some (.lit (.int 0))
  | .lit (.int64 _) => some (.lit (.int64 0))
  | .lit (.floatBits _) => some (.lit (.floatBits 0))
  | .lit (.float32Bits _) => some (.lit (.float32Bits 0))
  | .lit (.char _) => some (.lit (.char 0))
  | .lit (.bool _) => some (.lit (.bool false))
  | .lit .unit => some (.lit .unit)
  | _ => none

def containerPrimitive (callee : Ident) (i : Nat) (args : List Expr) (aux : Array Expr) :
    Option ContainerPrimitive :=
  match scopeBuiltin callee, i, args with
  | some "arrayLen", 0, [_] => some .length
  | some "arrayGet", 0, [_, j] | some "ptrByteAt", 0, [_, j] => wordIndex j |>.map .load
  | some "arraySet", 0, [_, j, v] => (wordIndex j).map (.store · v)
  | some "ptrSetByte", 0, [_, j, v] => do
    return .store (← wordIndex j) (rawByte (← wordByte v))
  | some "arrayClearSlot", 0, [_, j] => do
    let offset ← wordIndex j
    let element ← aux[offset]?
    return .clear offset (← zeroScalar element)
  | some "ptrSliceToString", 0, [_, size] => (wordIndex size).map .sliceString
  | some "ptrCopyBytes", 2, [_, _, _, off, size] => do
    return .readRange (← wordIndex off) (← wordIndex size)
  | some "ptrCopyBytes", 0, [_, dstOff, _, srcOff, size] => do
    let first ← wordIndex srcOff
    let count ← wordIndex size
    if first + count > aux.size then none
    else return .copyRange (← wordIndex dstOff) (aux.extract first (first + count))
  | some "ptrCopyFromStr", 0, [_, off, .lit (.str s), size] => do
    let count ← wordIndex size
    let data := s.toUTF8.data.map rawByte
    if count > data.size then none
    else return .copyRange (← wordIndex off) (data.extract 0 count)
  | _, _, _ => none

def containerPrimitiveStep (op : ContainerPrimitive) (contents : Array Expr) :
    Option (Expr × Array Expr) :=
  match op with
  | .length => some (.lit (.int (Int32.ofNat contents.size)), contents)
  | .load index => do
    let value ← contents[index]?
    return (value, contents)
  | .store index value | .clear index value =>
    if index < contents.size then some (.lit .unit, contents.setIfInBounds index value) else none
  | .readRange offset count =>
    if offset + count ≤ contents.size then some (.lit .unit, contents) else none
  | .copyRange offset data =>
    if offset + data.size ≤ contents.size then
      some (.lit .unit, (contents.extract 0 offset) ++ data ++
        (contents.extract (offset + data.size) contents.size))
    else none
  | .sliceString count => do
    if count > contents.size then none else
      let bytes ← (contents.extract 0 count).toList.mapM wordByte
      let string ← String.fromUTF8? ⟨bytes.toArray⟩
      return (.lit (.str string), contents)

theorem arrayLen_isReadOnly {callee args contents aux value final}
    (builtin : scopeBuiltin callee = some "arrayLen")
    (evaluated : (containerPrimitive callee 0 args aux).bind
      (fun op => containerPrimitiveStep op contents) = some (value, final)) :
    final = contents ∧ value = .lit (.int (Int32.ofNat contents.size)) := by
  cases args with
  | nil => simp [containerPrimitive, builtin] at evaluated
  | cons arg rest =>
    cases rest with
    | nil =>
      simp [containerPrimitive, containerPrimitiveStep, builtin] at evaluated
      exact ⟨evaluated.2.symm, evaluated.1.symm⟩
    | cons b bs => simp [containerPrimitive, builtin] at evaluated

/-- Concrete lexical environment for the ownership projection. A staged
    allocation is distinct from a snapshot of the current owner buffer. -/
structure OwnershipVariables where
  values : List (Ident × Expr) := []
  aliases : List (Ident × (Nat × Bool)) := []

private def OwnershipVariables.bind (env : OwnershipVariables) (name : Ident)
    (value : Expr) (kind : Option Bool) (generation : Nat) : OwnershipVariables :=
  { values := (name, value) :: env.values
    aliases := match kind with
      | none => env.aliases
      | some fresh => (name, (generation, fresh)) :: env.aliases }

def RealizesLiveAliases (env : OwnershipVariables) (live : LiveAliases) (generation : Nat) : Prop :=
  ∀ name kind, live.lookup name = some kind → env.aliases.lookup name = some (generation, kind)

-- This interface interprets the ordinary Core computations used by the
-- ownership projection. The ownership rules fix all managed operations.
structure OwnershipValues where
  eval : List (Ident × Expr) → Expr → Expr → Prop
  contents : Expr → Array Expr → Prop

private def primitiveAux (callee : Ident) (index : Nat) (args : List Expr) : Option Expr :=
  match scopeBuiltin callee, index with
  | some "arrayClearSlot", 0 => args[0]?
  | some "ptrCopyBytes", 0 => args[2]?
  | _, _ => none

private def primitiveResolved (values : OwnershipValues) (callee : Ident) (index : Nat)
    (args : List Expr) (op : ContainerPrimitive) : Prop :=
  ∃ aux, (match primitiveAux callee index args with
    | some source => values.contents source aux
    | none => aux = #[]) ∧ containerPrimitive callee index args aux = some op

theorem arrayLen_resolves {values : OwnershipValues} {callee : Ident} {arg : Expr}
    (builtin : scopeBuiltin callee = some "arrayLen") :
    primitiveResolved values callee 0 [arg] .length := by
  exact ⟨#[], by simp [primitiveAux, builtin], by simp [containerPrimitive, builtin]⟩

abbrev OwnershipCallees := Ident → Option (List (Ident × Ty) × OwnershipFlow)

private def chosenOwnershipArm (value : Expr) :
    List (Pat × OwnershipFlow) → Option (List (Ident × Expr) × OwnershipFlow)
  | [] => none
  | (pat, arm) :: rest =>
    match matchPat pat value with
    | some bindings => some (bindings, arm)
    | none => chosenOwnershipArm value rest

inductive OwnershipAction where
  | access (generation : Nat) (primitive : ContainerPrimitive)
  | pending (generation : Nat) (primitive : ContainerPrimitive) (contents : Array Expr)
  | replace (generation : Nat) (bytes : Array Expr)
  deriving Repr

/-- Big-step ownership execution. A heap execution can visit a stale
    snapshot: these rules resolve its original generation and do not
    test its liveness. The checker proves such visits cannot occur. -/
inductive ExecuteOwnership (values : OwnershipValues) (callees : OwnershipCallees) :
    OwnershipVariables → OwnershipFlow → Nat → Nat → List OwnershipAction → Prop where
  | pure : ExecuteOwnership values callees env .pure n n []
  | seq :
      ExecuteOwnership values callees env first n m a →
      ExecuteOwnership values callees env rest m k b →
      ExecuteOwnership values callees env (.seq first rest) n k (a ++ b)
  | bind :
      values.eval env.values init value →
      ExecuteOwnership values callees (env.bind name value kind n) body n m actions →
      ExecuteOwnership values callees env (.bind name init kind body) n m actions
  | project :
      values.eval env.values (.var name) value →
      matchPat pat value = some bindings →
      ExecuteOwnership values callees { env with values := bindings ++ env.values } body n m actions →
      ExecuteOwnership values callees env (.project name pat body) n m actions
  | active :
      args.length = actual.length → (∀ pair ∈ args.zip actual, values.eval env.values pair.1 pair.2) →
      primitiveResolved values callee index actual op →
      ExecuteOwnership values callees env (.access none callee index args) n n [.access n op]
  | alias :
      env.aliases.lookup name = some (old, false) →
      args.length = actual.length → (∀ pair ∈ args.zip actual, values.eval env.values pair.1 pair.2) →
      primitiveResolved values callee index actual op →
      ExecuteOwnership values callees env (.access (some name) callee index args) n n [.access old op]
  | staged :
      env.aliases.lookup name = some (old, true) →
      args.length = actual.length → (∀ pair ∈ args.zip actual, values.eval env.values pair.1 pair.2) →
      primitiveResolved values callee index actual op →
      values.eval env.values (.var name) address →
      values.contents address data →
      ExecuteOwnership values callees env (.access (some name) callee index args) n n [.pending old op data]
  | replace :
      env.aliases.lookup name = some (old, true) →
      values.eval env.values (.var name) candidate →
      values.contents candidate bytes →
      ExecuteOwnership values callees env (.replace name) n (n + 1) [.replace old bytes]
  | yes :
      values.eval env.values condition (.lit (.bool true)) →
      ExecuteOwnership values callees env yes n m actions →
      ExecuteOwnership values callees env (.branch condition yes no) n m actions
  | no :
      values.eval env.values condition (.lit (.bool false)) →
      ExecuteOwnership values callees env no n m actions →
      ExecuteOwnership values callees env (.branch condition yes no) n m actions
  | match_ :
      values.eval env.values scrutinee value →
      chosenOwnershipArm value arms = some (bindings, body) →
      ExecuteOwnership values callees { env with values := bindings ++ env.values } body n m actions →
      ExecuteOwnership values callees env (.match_ scrutinee arms) n m actions
  | loopDone :
      ExecuteOwnership values callees env test n m actions →
      values.eval env.values condition (.lit (.bool false)) →
      ExecuteOwnership values callees env (.loop condition test body) n m actions
  | loopMore :
      ExecuteOwnership values callees env test n m a →
      values.eval env.values condition (.lit (.bool true)) →
      ExecuteOwnership values callees env body m k b →
      ExecuteOwnership values callees env (.loop condition test body) k l c →
      ExecuteOwnership values callees env (.loop condition test body) n l (a ++ b ++ c)
  | call :
      callees target = some (params, body) →
      args.length = actual.length → (∀ pair ∈ args.zip actual, values.eval env.values pair.1 pair.2) →
      ExecuteOwnership values callees ⟨zipParams params actual, []⟩ body n m actions →
      ExecuteOwnership values callees env (.call target args) n m actions

private inductive LiveActions : Nat → List OwnershipAction → Nat → Prop where
  | empty : LiveActions n [] n
  | access : LiveActions n actions m → LiveActions n (.access n op :: actions) m
  | pending : LiveActions n actions m → LiveActions n (.pending n op data :: actions) m
  | replace : LiveActions (n + 1) actions m → LiveActions n (.replace n bytes :: actions) m

private theorem LiveActions.append {n m k : Nat} {a b : List OwnershipAction}
    (first : LiveActions n a m) (rest : LiveActions m b k) : LiveActions n (a ++ b) k := by
  induction first with
  | empty => exact rest
  | access _ ih => exact .access (ih rest)
  | pending _ ih => exact .pending (ih rest)
  | replace _ ih => exact .replace (ih rest)

private theorem realizes_bind {env live n} (ok : RealizesLiveAliases env live n)
    (name : Ident) (value : Expr) (kind : Option Bool) :
    RealizesLiveAliases (env.bind name value kind n)
      (match kind with | some fresh => (name, fresh) :: live | none => live) n := by
  cases kind with
  | none => exact ok
  | some fresh =>
    intro x k found
    by_cases eq : name = x
    · subst x
      simp [List.lookup] at found
      subst k
      simp [OwnershipVariables.bind]
    · have neq : (x == name) = false := by simp [Ne.symm eq]
      simp [OwnershipVariables.bind, List.lookup, neq] at found ⊢
      exact ok _ _ found

private theorem bothTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

private theorem chosenOwnershipArm_checked {live arms value bindings body stable}
    (checked : checkOwnershipFlowArms live arms = some stable)
    (chosen : chosenOwnershipArm value arms = some (bindings, body)) :
    ∃ ok, checkOwnershipFlow live body = some ok ∧ (stable = true → ok = true) := by
  induction arms generalizing stable with
  | nil => simp [chosenOwnershipArm] at chosen
  | cons head rest ih =>
    rcases head with ⟨pat, arm⟩
    cases a : checkOwnershipFlow live arm with
    | none => simp [checkOwnershipFlowArms, a] at checked
    | some sa =>
      cases b : checkOwnershipFlowArms live rest with
      | none => simp [checkOwnershipFlowArms, a, b] at checked
      | some sb =>
        have joined : (sa && sb) = stable := by simpa [checkOwnershipFlowArms, a, b] using checked
        cases matched : matchPat pat value with
        | none =>
          obtain ⟨ok, check, stableRest⟩ := ih b (by simpa [chosenOwnershipArm, matched] using chosen)
          exact ⟨ok, check, fun h => stableRest (bothTrue (joined.trans h)).2⟩
        | some names =>
          simp [chosenOwnershipArm, matched] at chosen
          obtain ⟨rfl, rfl⟩ := chosen
          exact ⟨sa, a, fun h => (bothTrue (joined.trans h)).1⟩

private theorem checkSeq {aliases first rest stable}
    (checked : checkOwnershipFlow aliases (.seq first rest) = some stable) :
    ∃ a b, checkOwnershipFlow aliases first = some a ∧
      checkOwnershipFlow (if a then aliases else []) rest = some b ∧ stable = (a && b) := by
  cases a : checkOwnershipFlow aliases first with
  | none => simp [checkOwnershipFlow, a] at checked
  | some aValue =>
    cases b : checkOwnershipFlow (if aValue then aliases else []) rest with
    | none => simp [checkOwnershipFlow, a, b] at checked
    | some bValue => exact ⟨aValue, bValue, rfl, by simpa using b, by simpa [checkOwnershipFlow, a, b] using checked.symm⟩

private theorem checkBranch {aliases c yes no stable}
    (checked : checkOwnershipFlow aliases (.branch c yes no) = some stable) :
    ∃ a b, checkOwnershipFlow aliases yes = some a ∧
      checkOwnershipFlow aliases no = some b ∧ stable = (a && b) := by
  cases a : checkOwnershipFlow aliases yes with
  | none => simp [checkOwnershipFlow, a] at checked
  | some aValue =>
    cases b : checkOwnershipFlow aliases no with
    | none => simp [checkOwnershipFlow, a, b] at checked
    | some bValue => exact ⟨aValue, bValue, rfl, rfl, by simpa [checkOwnershipFlow, a, b] using checked.symm⟩

private theorem checkLoop {aliases c test body stable}
    (checked : checkOwnershipFlow aliases (.loop c test body) = some stable) :
    if stable then
      checkOwnershipFlow aliases test = some true ∧ checkOwnershipFlow aliases body = some true
    else
      (checkOwnershipFlow [] test).isSome ∧ (checkOwnershipFlow [] body).isSome := by
  cases a : checkOwnershipFlow aliases test with
  | none => simp [checkOwnershipFlow, a] at checked
  | some av =>
    cases b : checkOwnershipFlow (if av then aliases else []) body with
    | none => simp [checkOwnershipFlow, a, b] at checked
    | some bv =>
      cases av <;> cases bv <;> simp_all [checkOwnershipFlow]
      all_goals
        cases t : checkOwnershipFlow [] test <;>
          cases l : checkOwnershipFlow [] body <;> simp_all

private theorem checkLoop_empty {c test body} (t : (checkOwnershipFlow [] test).isSome)
    (b : (checkOwnershipFlow [] body).isSome) :
    (checkOwnershipFlow [] (.loop c test body)).isSome := by
  cases ht : checkOwnershipFlow [] test with
  | none => simp [ht] at t
  | some tv =>
    cases hb : checkOwnershipFlow [] body with
    | none => simp [hb] at b
    | some bv => cases tv <;> cases bv <;> simp [checkOwnershipFlow, ht, hb]

/-- Unlike the execution rules, the static generation check discards
    aliases at replacing joins and loop back edges. Induction on the
    actual execution establishes liveness at each visited primitive. -/
private theorem executeOwnership_live {values callees env flow n m actions}
    (ran : ExecuteOwnership values callees env flow n m actions)
    (verifiedCallees : ∀ name params body, callees name = some (params, body) →
      (checkOwnershipFlow [] body).isSome)
    {live : LiveAliases} {stable : Bool} (initial : RealizesLiveAliases env live n)
    (checked : checkOwnershipFlow live flow = some stable) :
    LiveActions n actions m ∧ (stable = true → n = m) := by
  induction ran generalizing live stable with
  | pure => exact ⟨.empty, fun _ => rfl⟩
  | @seq runtime firstCode start middle firstActions restCode finish restActions _ _ ih1 ih2 =>
    obtain ⟨a, b, ha, hb, rfl⟩ := checkSeq checked
    obtain ⟨first, same⟩ := ih1 initial ha
    have next : RealizesLiveAliases runtime (if a then live else []) middle := by
      cases a
      · simp [RealizesLiveAliases]
      · rw [← same rfl]
        exact initial
    obtain ⟨rest, sameRest⟩ := ih2 next hb
    exact ⟨first.append rest, fun h => (same (bothTrue h).1).trans
      (sameRest (bothTrue h).2)⟩
  | @bind init value body start finish actions runtime name kind _ _ ih =>
    apply ih (realizes_bind initial name value kind)
    cases kind <;> simpa [checkOwnershipFlow] using checked
  | project _ _ _ ih => exact ih initial (by simpa [checkOwnershipFlow] using checked)
  | active _ _ _ => exact ⟨.access .empty, fun _ => rfl⟩
  | @alias old callee index actual primitive runtime name args n found _ _ _ =>
    cases h : live.lookup name with
    | none => simp [checkOwnershipFlow, h] at checked
    | some kind =>
      have same := Option.some.inj (found.symm.trans (initial _ _ h))
      have epoch : old = n := congrArg Prod.fst same
      subst old
      exact ⟨.access .empty, fun _ => rfl⟩
  | @staged old callee index actual primitive name address data runtime args n found _ _ _ _ _ =>
    have valid : (live.lookup name).isSome := by
      rw [checkOwnershipFlow] at checked
      split at checked
      · assumption
      · contradiction
    obtain ⟨kind, h⟩ := Option.isSome_iff_exists.mp valid
    have same := Option.some.inj (found.symm.trans (initial _ _ h))
    have epoch : old = n := congrArg Prod.fst same
    subst old
    exact ⟨.pending .empty, fun _ => rfl⟩
  | @replace old name candidate bytes env n found _ _ =>
    by_cases h : live.lookup name == some true
    · have valid : live.lookup name = some true := by simpa using h
      have same := Option.some.inj (found.symm.trans (initial _ _ valid))
      have epoch : old = n := congrArg Prod.fst same
      subst old
      simp [checkOwnershipFlow, h] at checked
      subst stable
      exact ⟨.replace .empty, by simp⟩
    · simp [checkOwnershipFlow, h] at checked
  | yes _ _ ih =>
    obtain ⟨a, b, ha, _, rfl⟩ := checkBranch checked
    obtain ⟨valid, same⟩ := ih initial ha
    exact ⟨valid, fun h => same (bothTrue h).1⟩
  | no _ _ ih =>
    obtain ⟨a, b, _, hb, rfl⟩ := checkBranch checked
    obtain ⟨valid, same⟩ := ih initial hb
    exact ⟨valid, fun h => same (bothTrue h).2⟩
  | match_ _ chosen _ ih =>
    obtain ⟨ok, check, same⟩ := chosenOwnershipArm_checked (by simpa [checkOwnershipFlow] using checked) chosen
    obtain ⟨valid, preserved⟩ := ih initial check
    exact ⟨valid, fun h => preserved (same h)⟩
  | loopDone _ _ ih =>
    have ctl := checkLoop checked
    cases stable
    · obtain ⟨ok, h⟩ := Option.isSome_iff_exists.mp ctl.1
      exact ⟨(ih (live := []) (by simp [RealizesLiveAliases, List.lookup]) h).1, by simp⟩
    · exact ih initial ctl.1
  | loopMore _ _ _ _ ih1 ih2 ih3 =>
    have ctl := checkLoop checked
    cases stable
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ctl.1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ctl.2
      have a := (ih1 (live := []) (by simp [RealizesLiveAliases, List.lookup]) ht).1
      have bTrace := (ih2 (by simp [RealizesLiveAliases, List.lookup]) hb).1
      obtain ⟨loopStable, loopCheck⟩ := Option.isSome_iff_exists.mp (checkLoop_empty ctl.1 ctl.2)
      have cTrace := (ih3 (live := []) (by simp [RealizesLiveAliases, List.lookup]) loopCheck).1
      exact ⟨(a.append bTrace).append cTrace, by simp⟩
    · obtain ⟨a, ha⟩ := ih1 initial ctl.1
      obtain ⟨b, hb⟩ := ih2 (by rw [← ha rfl]; exact initial) ctl.2
      obtain ⟨c, hc⟩ := ih3 (by rw [← hb rfl, ← ha rfl]; exact initial) checked
      exact ⟨(a.append b).append c, fun _ => (ha rfl).trans ((hb rfl).trans (hc rfl))⟩
  | call found _ _ _ ih =>
    obtain ⟨ok, h⟩ := Option.isSome_iff_exists.mp (verifiedCallees _ _ _ found)
    have calleeOk := (ih (live := []) (by simp [RealizesLiveAliases, List.lookup]) h).1
    simp [checkOwnershipFlow] at checked
    subst stable
    exact ⟨calleeOk, by simp⟩

/-- Observable state of an owner. The source heap retains retired
    generations in a separate history. -/
structure OwnershipMemory where
  current : Option ActiveBuffer
  retired : List ActiveBuffer := []
  observed : List Expr := []

private def activeAt (keepHistory : Bool) (memory : OwnershipMemory) (generation : Nat) :
    Option ActiveBuffer :=
  let current := memory.current.filter (fun block => block.generation == generation)
  current.orElse fun _ =>
    if keepHistory then memory.retired.find? (fun block => block.generation == generation) else none

private def interpretOwnership (keepHistory : Bool) (memory : OwnershipMemory) :
    OwnershipAction → Except (Sum ScopedFault Trap) OwnershipMemory
  | .access generation primitive => do
    let some block := activeAt keepHistory memory generation | .error (.inl .dangling)
    let some (result, payload) := containerPrimitiveStep primitive block.payload | .error (.inr .hostTrap)
    let current := if (memory.current.any (fun b => b.generation == generation))
      then some { block with payload } else memory.current
    return { memory with current, observed := result :: memory.observed }
  | .pending _ primitive contents => do
    let some (observation, _) := containerPrimitiveStep primitive contents | .error (.inr .hostTrap)
    return { memory with observed := observation :: memory.observed }
  | .replace generation bytes =>
    match memory.current with
    | some current =>
      if current.generation == generation then
        let history := if keepHistory then current :: memory.retired else []
        .ok ⟨some ⟨generation + 1, bytes⟩, history, memory.observed⟩
      else .error (.inl .dangling)
    | none => .error (.inl .dangling)

private def exitOwnership (keepHistory close : Bool) (memory : OwnershipMemory) :
    Except (Sum ScopedFault Trap) OwnershipMemory :=
  if close then
    match memory.current with
    | none => .error (.inl .doubleFree)
    | some active =>
      .ok ⟨none, if keepHistory then active :: memory.retired else [], memory.observed⟩
  else .ok memory

def runOwnership (keepHistory close : Bool) (memory : OwnershipMemory) :
    List OwnershipAction → Except (Sum ScopedFault Trap) OwnershipMemory
  | [] => exitOwnership keepHistory close memory
  | action :: rest => do
    let next ← interpretOwnership keepHistory memory action
    runOwnership keepHistory close next rest

private def observeOwnership (memory : OwnershipMemory) : Option ActiveBuffer × List Expr :=
  (memory.current, memory.observed)

def ownershipAgreement (localFrame : Bool) (generation : Nat) (initial : Array Expr)
    (history : List ActiveBuffer) (seen : List Expr) (actions : List OwnershipAction) : Prop :=
  let frame := runOwnership false localFrame ⟨some ⟨generation, initial⟩, [], seen⟩ actions
  let heap := runOwnership true localFrame ⟨some ⟨generation, initial⟩, history, seen⟩ actions
  (frame.map observeOwnership = heap.map observeOwnership) ∧
    ∀ fault : ScopedFault, frame ≠ .error (.inl fault)

private theorem liveActions_simulate {generation finish actions}
    (valid : LiveActions generation actions finish) (localFrame : Bool) (initial : Array Expr)
    (history : List ActiveBuffer) (seen : List Expr) :
    ownershipAgreement localFrame generation initial history seen actions := by
  induction valid generalizing initial history seen with
  | empty => cases localFrame <;> simp [ownershipAgreement, runOwnership, exitOwnership, Except.map, observeOwnership]
  | @access generation rest next primitive _ ih =>
    cases result : containerPrimitiveStep primitive initial with
    | none =>
      simp [ownershipAgreement, runOwnership, interpretOwnership, activeAt, Option.filter, result, Bind.bind, Except.bind, Except.map]
    | some outcome =>
      rcases outcome with ⟨value, updated⟩
      simpa [ownershipAgreement, runOwnership, interpretOwnership, activeAt, Option.filter, result, Bind.bind, Except.bind, Pure.pure, Except.pure]
        using ih updated history (value :: seen)
  | @pending generation rest next primitive contents _ ih =>
    cases result : containerPrimitiveStep primitive contents with
    | none =>
      simp [ownershipAgreement, runOwnership, interpretOwnership, result, Bind.bind, Except.bind, Except.map]
    | some outcome =>
      rcases outcome with ⟨value, updated⟩
      simpa [ownershipAgreement, runOwnership, interpretOwnership, result, Bind.bind, Except.bind,
        Pure.pure, Except.pure] using ih initial history (value :: seen)
  | @replace generation rest next bytes _ ih =>
    simpa [ownershipAgreement, runOwnership, interpretOwnership, Bind.bind, Except.bind]
      using ih bytes (⟨generation, initial⟩ :: history) seen

/-- Every execution of a checked flow agrees with retaining old
    buffers in the source heap. The lifetime proof starts from the
    lexical binding environment and is derived from the execution. -/
theorem executeOwnership_simulates {values callees env flow n m actions live stable}
    (execution : ExecuteOwnership values callees env flow n m actions)
    (verifiedCallees : ∀ name params body, callees name = some (params, body) →
      (checkOwnershipFlow [] body).isSome)
    (initialEnv : RealizesLiveAliases env live n)
    (checked : checkOwnershipFlow live flow = some stable)
    (localFrame : Bool) (initial : Array Expr) (history : List ActiveBuffer) (seen : List Expr) :
    ownershipAgreement localFrame n initial history seen actions :=
  liveActions_simulate (executeOwnership_live execution verifiedCallees initialEnv checked).1
    localFrame initial history seen

end CoreGeisha
