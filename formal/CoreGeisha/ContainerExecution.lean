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
  | step (expression : Expr)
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
  | .pure | .step _ => some true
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
  | load (index : Int)
  | store (index : Int) (value : Expr)
  | clear (index : Int)
  | readRange (offset count : Int)
  | copyRange (offset sourceOffset count : Int) (source : Array Expr)
  | sliceString (count : Int)
  deriving Repr

private def wordIndex : Expr → Option Int
  | .lit (.int n) => some n.toInt
  | .lit (.int64 n) => some n.toInt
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
  | some "arrayClearSlot", 0, [_, j] => (wordIndex j).map .clear
  | some "ptrSliceToString", 0, [_, size] => (wordIndex size).map .sliceString
  | some "ptrCopyBytes", 2, [_, _, _, off, size] => do
    return .readRange (← wordIndex off) (← wordIndex size)
  | some "ptrCopyBytes", 0, [_, dstOff, _, srcOff, size] => do
    return .copyRange (← wordIndex dstOff) (← wordIndex srcOff) (← wordIndex size) aux
  | some "ptrCopyFromStr", 0, [_, off, .lit (.str s), size] => do
    return .copyRange (← wordIndex off) 0 (← wordIndex size) (s.toUTF8.data.map rawByte)
  | _, _, _ => none

private def rangeFits (offset count : Int) (size : Nat) : Prop :=
  0 ≤ offset ∧ 0 ≤ count ∧ offset.toNat + count.toNat ≤ size

private instance (offset count : Int) (size : Nat) : Decidable (rangeFits offset count size) :=
  inferInstanceAs (Decidable (0 ≤ offset ∧ 0 ≤ count ∧ offset.toNat + count.toNat ≤ size))

def containerPrimitiveStep (op : ContainerPrimitive) (contents : Array Expr) :
    Option (Expr × Array Expr) :=
  match op with
  | .length => some (.lit (.int (Int32.ofNat contents.size)), contents)
  | .load index =>
    if 0 ≤ index ∧ index.toNat < contents.size then do
      let value ← contents[index.toNat]?
      return (value, contents)
    else none
  | .store index value =>
    if 0 ≤ index ∧ index.toNat < contents.size then
      some (.lit .unit, contents.setIfInBounds index.toNat value)
    else none
  | .clear index =>
    if 0 ≤ index ∧ index.toNat < contents.size then do
      let value ← contents[index.toNat]?
      let zero ← zeroScalar value
      return (.lit .unit, contents.setIfInBounds index.toNat zero)
    else none
  | .readRange offset count =>
    if rangeFits offset count contents.size then some (.lit .unit, contents) else none
  | .copyRange offset sourceOffset count source =>
    if rangeFits offset count contents.size ∧ rangeFits sourceOffset count source.size then
      let first := sourceOffset.toNat
      let data := source.extract first (first + count.toNat)
      some (.lit .unit, (contents.extract 0 offset.toNat) ++ data ++
        (contents.extract (offset.toNat + count.toNat) contents.size))
    else none
  | .sliceString count => do
    if rangeFits 0 count contents.size then
      let bytes ← (contents.extract 0 count.toNat).toList.mapM wordByte
      let string ← String.fromUTF8? ⟨bytes.toArray⟩
      return (.lit (.str string), contents)
    else none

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
structure OwnershipValues (σ : Type) where
  eval : σ → List (Ident × Expr) → Expr → Expr → σ → Prop
  contents : σ → Expr → Array Expr → Prop

/-- Evaluate application operands in source order, threading ordinary state. -/
inductive EvaluateOwnershipArgs (values : OwnershipValues σ) (env : List (Ident × Expr)) :
    σ → List Expr → List Expr → σ → Prop where
  | nil : EvaluateOwnershipArgs values env state [] [] state
  | cons :
      values.eval start env arg value middle →
      EvaluateOwnershipArgs values env middle args actual finish →
      EvaluateOwnershipArgs values env start (arg :: args) (value :: actual) finish

/-- Resolve the managed action from the evaluated operands. A byte copy
    samples its other source object after argument evaluation. -/
def primitiveResolved (values : OwnershipValues σ) (state : σ) (callee : Ident) (index : Nat)
    (args : List Expr) (op : ContainerPrimitive) : Prop :=
  match scopeBuiltin callee, index, args with
  | some "ptrCopyBytes", 0, [_, _, source, _, _] =>
    ∃ aux, values.contents state source aux ∧ containerPrimitive callee index args aux = some op
  | _, _, _ => containerPrimitive callee index args #[] = some op

theorem arrayLen_resolves {σ : Type} {values : OwnershipValues σ} {state : σ}
    {callee : Ident} {arg : Expr} (builtin : scopeBuiltin callee = some "arrayLen") :
    primitiveResolved values state callee 0 [arg] .length := by
  simp [primitiveResolved, containerPrimitive, builtin]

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
  | stage (name : Ident) (payload : Array Expr)
  | pending (generation : Nat) (name : Ident) (primitive : ContainerPrimitive)
  | replace (generation : Nat) (name : Ident)
  | unstage (name : Ident)
  deriving Repr

/-- Ordinary evaluation threads its store through the executed path.
    Ownership actions preserve the generation captured by each binding;
    replay handles managed storage and traps independently of that store. -/
inductive ExecuteOwnership (values : OwnershipValues σ) (callees : OwnershipCallees) :
    OwnershipVariables → OwnershipFlow → σ → σ → Nat → Nat → List OwnershipAction → Prop where
  | pure : ExecuteOwnership values callees env .pure state state n n []
  | step :
      values.eval start env.values expression result finish →
      ExecuteOwnership values callees env (.step expression) start finish n n []
  | seq :
      ExecuteOwnership values callees env first start middle n m a →
      ExecuteOwnership values callees env rest middle finish m k b →
      ExecuteOwnership values callees env (.seq first rest) start finish n k (a ++ b)
  | bind :
      kind ≠ some true →
      values.eval start env.values init value middle →
      ExecuteOwnership values callees (env.bind name value kind n) body middle finish n m actions →
      ExecuteOwnership values callees env (.bind name init kind body) start finish n m actions
  | bindStaged :
      values.eval start env.values init value middle →
      values.contents middle value payload →
      ExecuteOwnership values callees (env.bind name value (some true) n) body middle finish n m actions →
      ExecuteOwnership values callees env (.bind name init (some true) body) start finish n m
        (.stage name payload :: (actions ++ [.unstage name]))
  | project :
      values.eval start env.values (.var name) value middle →
      matchPat pat value = some bindings →
      ExecuteOwnership values callees { env with values := bindings ++ env.values } body
        middle finish n m actions →
      ExecuteOwnership values callees env (.project name pat body) start finish n m actions
  | active :
      EvaluateOwnershipArgs values env.values start args actual finish →
      primitiveResolved values finish callee index actual op →
      ExecuteOwnership values callees env (.access none callee index args) start finish n n [.access n op]
  | alias :
      env.aliases.lookup name = some (old, false) →
      EvaluateOwnershipArgs values env.values start args actual finish →
      primitiveResolved values finish callee index actual op →
      ExecuteOwnership values callees env (.access (some name) callee index args) start finish n n
        [.access old op]
  | staged :
      env.aliases.lookup name = some (old, true) →
      EvaluateOwnershipArgs values env.values start args actual finish →
      primitiveResolved values finish callee index actual op →
      ExecuteOwnership values callees env (.access (some name) callee index args) start finish n n
        [.pending old name op]
  | replace :
      env.aliases.lookup name = some (old, true) →
      ExecuteOwnership values callees env (.replace name) state state n (n + 1) [.replace old name]
  | yes :
      values.eval start env.values condition (.lit (.bool true)) middle →
      ExecuteOwnership values callees env yes middle finish n m actions →
      ExecuteOwnership values callees env (.branch condition yes no) start finish n m actions
  | no :
      values.eval start env.values condition (.lit (.bool false)) middle →
      ExecuteOwnership values callees env no middle finish n m actions →
      ExecuteOwnership values callees env (.branch condition yes no) start finish n m actions
  | match_ :
      values.eval start env.values scrutinee value middle →
      chosenOwnershipArm value arms = some (bindings, body) →
      ExecuteOwnership values callees { env with values := bindings ++ env.values } body
        middle finish n m actions →
      ExecuteOwnership values callees env (.match_ scrutinee arms) start finish n m actions
  | loopDone :
      ExecuteOwnership values callees env test start middle n m actions →
      values.eval middle env.values condition (.lit (.bool false)) finish →
      ExecuteOwnership values callees env (.loop condition test body) start finish n m actions
  | loopMore :
      ExecuteOwnership values callees env test start afterTest n m a →
      values.eval afterTest env.values condition (.lit (.bool true)) afterCondition →
      ExecuteOwnership values callees env body afterCondition afterBody m k b →
      ExecuteOwnership values callees env (.loop condition test body) afterBody finish k l c →
      ExecuteOwnership values callees env (.loop condition test body) start finish n l (a ++ b ++ c)
  | call :
      callees target = some (params, body) →
      EvaluateOwnershipArgs values env.values start args actual middle →
      ExecuteOwnership values callees ⟨zipParams params actual, []⟩ body middle finish n m actions →
      ExecuteOwnership values callees env (.call target args) start finish n m actions

/-- Every statically live fresh alias has a slot in the staging stack. -/
def HasStagedAliases (live : LiveAliases) (stages : List Ident) : Prop :=
  ∀ name, live.lookup name = some true → name ∈ stages

private inductive LiveActions : List Ident → Nat → List OwnershipAction → List Ident → Nat → Prop where
  | empty : LiveActions stages n [] stages n
  | access : LiveActions stages n actions final m → LiveActions stages n (.access n op :: actions) final m
  | stage : LiveActions (name :: stages) n actions final m →
      LiveActions stages n (.stage name payload :: actions) final m
  | pending : name ∈ stages → LiveActions stages n actions final m →
      LiveActions stages n (.pending n name op :: actions) final m
  | replace : name ∈ stages → LiveActions stages (n + 1) actions final m →
      LiveActions stages n (.replace n name :: actions) final m
  | unstage : LiveActions stages n actions final m →
      LiveActions (name :: stages) n (.unstage name :: actions) final m

private theorem LiveActions.append {before middle after : List Ident} {n m k : Nat}
    {a b : List OwnershipAction}
    (first : LiveActions before n a middle m) (rest : LiveActions middle m b after k) :
    LiveActions before n (a ++ b) after k := by
  induction first with
  | empty => exact rest
  | access _ ih => exact .access (ih rest)
  | stage _ ih => exact .stage (ih rest)
  | pending present _ ih => exact .pending present (ih rest)
  | replace present _ ih => exact .replace present (ih rest)
  | unstage _ ih => exact .unstage (ih rest)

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

private theorem stages_bind {live stages} (ok : HasStagedAliases live stages) (name : Ident)
    (fresh : Bool) :
    HasStagedAliases ((name, fresh) :: live) (if fresh then name :: stages else stages) := by
  intro x found
  by_cases eq : x = name
  · subst x
    simp at found
    subst fresh
    simp
  · have neq : (x == name) = false := by simp [eq]
    simp [List.lookup, neq] at found
    have member := ok x found
    cases fresh <;> simp [member]

private theorem checkedAlias {live name callee index args stable}
    (checked : checkOwnershipFlow live (.access (some name) callee index args) = some stable) :
    ∃ kind, live.lookup name = some kind := by
  cases h : live.lookup name with
  | none => simp [checkOwnershipFlow, h] at checked
  | some kind => exact ⟨kind, rfl⟩

/-- Induction on execution establishes the current generation of each
    visited operand and the lexical extent of every staged allocation. -/
private theorem executeOwnership_live {σ : Type} {values : OwnershipValues σ}
    {callees env flow start finish n m actions}
    (ran : ExecuteOwnership values callees env flow start finish n m actions)
    (verifiedCallees : ∀ name params body, callees name = some (params, body) →
      (checkOwnershipFlow [] body).isSome)
    {live : LiveAliases} {stable : Bool} {stages : List Ident}
    (initial : RealizesLiveAliases env live n) (staged : HasStagedAliases live stages)
    (checked : checkOwnershipFlow live flow = some stable) :
    LiveActions stages n actions stages m ∧ (stable = true → n = m) := by
  induction ran generalizing live stable stages with
  | pure => exact ⟨.empty, fun _ => rfl⟩
  | step _ => exact ⟨.empty, fun _ => rfl⟩
  | @seq runtime firstCode _ _ start middle firstActions restCode _ finish restActions _ _ ih1 ih2 =>
    obtain ⟨a, b, ha, hb, rfl⟩ := checkSeq checked
    obtain ⟨first, same⟩ := ih1 initial staged ha
    have next : RealizesLiveAliases runtime (if a then live else []) middle := by
      cases a
      · simp [RealizesLiveAliases]
      · rw [← same rfl]
        exact initial
    have present : HasStagedAliases (if a then live else []) stages := by
      cases a
      · simp [HasStagedAliases]
      · exact staged
    obtain ⟨rest, sameRest⟩ := ih2 next present hb
    exact ⟨first.append rest, fun h => (same (bothTrue h).1).trans
      (sameRest (bothTrue h).2)⟩
  | @bind kind _ _ value _ _ _ _ _ _ _ name plain _ _ ih =>
    cases kind with
    | none => exact ih initial staged (by simpa [checkOwnershipFlow] using checked)
    | some fresh =>
      cases fresh
      · exact ih (realizes_bind initial name value (some false)) (stages_bind staged name false)
          (by simpa [checkOwnershipFlow] using checked)
      · exact False.elim (plain rfl)
  | @bindStaged _ _ value _ _ _ _ _ _ _ _ name _ _ _ ih =>
    obtain ⟨liveBody, same⟩ := ih (realizes_bind initial name value (some true))
      (stages_bind staged name true) (by simpa [checkOwnershipFlow] using checked)
    exact ⟨.stage (liveBody.append (.unstage .empty)), same⟩
  | project _ _ _ ih => exact ih initial staged (by simpa [checkOwnershipFlow] using checked)
  | active _ _ => exact ⟨.access .empty, fun _ => rfl⟩
  | @alias old _ _ _ _ _ _ _ _ name n found _ _ =>
    obtain ⟨kind, h⟩ := checkedAlias checked
    have same := Option.some.inj (found.symm.trans (initial _ _ h))
    have epoch : old = n := congrArg Prod.fst same
    subst old
    exact ⟨.access .empty, fun _ => rfl⟩
  | @staged old _ _ _ _ _ _ _ _ name n found _ _ =>
    obtain ⟨kind, h⟩ := checkedAlias checked
    have same := Option.some.inj (found.symm.trans (initial _ _ h))
    have epoch : old = n := congrArg Prod.fst same
    have fresh : true = kind := congrArg Prod.snd same
    subst old kind
    exact ⟨.pending (staged name h) .empty, fun _ => rfl⟩
  | @replace old _ name _ n found =>
    by_cases h : live.lookup name == some true
    · have valid : live.lookup name = some true := by simpa using h
      have same := Option.some.inj (found.symm.trans (initial _ _ valid))
      have epoch : old = n := congrArg Prod.fst same
      subst old
      simp [checkOwnershipFlow, h] at checked
      subst stable
      exact ⟨.replace (staged name valid) .empty, by simp⟩
    · simp [checkOwnershipFlow, h] at checked
  | yes _ _ ih =>
    obtain ⟨a, b, ha, _, rfl⟩ := checkBranch checked
    obtain ⟨valid, same⟩ := ih initial staged ha
    exact ⟨valid, fun h => same (bothTrue h).1⟩
  | no _ _ ih =>
    obtain ⟨a, b, _, hb, rfl⟩ := checkBranch checked
    obtain ⟨valid, same⟩ := ih initial staged hb
    exact ⟨valid, fun h => same (bothTrue h).2⟩
  | match_ _ chosen _ ih =>
    obtain ⟨ok, check, same⟩ := chosenOwnershipArm_checked (by simpa [checkOwnershipFlow] using checked) chosen
    obtain ⟨valid, preserved⟩ := ih initial staged check
    exact ⟨valid, fun h => preserved (same h)⟩
  | loopDone _ _ ih =>
    have ctl := checkLoop checked
    cases stable
    · obtain ⟨ok, h⟩ := Option.isSome_iff_exists.mp ctl.1
      exact ⟨(ih (live := []) (by simp [RealizesLiveAliases]) (by simp [HasStagedAliases]) h).1, by simp⟩
    · exact ih initial staged ctl.1
  | loopMore _ _ _ _ ih1 ih2 ih3 =>
    have ctl := checkLoop checked
    cases stable
    · have empty : HasStagedAliases [] stages := by simp [HasStagedAliases]
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ctl.1
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ctl.2
      have a := (ih1 (live := []) (by simp [RealizesLiveAliases]) empty ht).1
      have bTrace := (ih2 (by simp [RealizesLiveAliases]) empty hb).1
      obtain ⟨loopStable, loopCheck⟩ := Option.isSome_iff_exists.mp (checkLoop_empty ctl.1 ctl.2)
      have cTrace := (ih3 (live := []) (by simp [RealizesLiveAliases]) empty loopCheck).1
      exact ⟨(a.append bTrace).append cTrace, by simp⟩
    · obtain ⟨a, ha⟩ := ih1 initial staged ctl.1
      obtain ⟨b, hb⟩ := ih2 (by rw [← ha rfl]; exact initial) staged ctl.2
      obtain ⟨c, hc⟩ := ih3 (by rw [← hb rfl, ← ha rfl]; exact initial) staged checked
      exact ⟨(a.append b).append c, fun _ => (ha rfl).trans ((hb rfl).trans (hc rfl))⟩
  | call found _ _ ih =>
    obtain ⟨ok, h⟩ := Option.isSome_iff_exists.mp (verifiedCallees _ _ _ found)
    have calleeOk := (ih (live := []) (stages := stages) (by simp [RealizesLiveAliases]) (by simp [HasStagedAliases]) h).1
    simp [checkOwnershipFlow] at checked
    subst stable
    exact ⟨calleeOk, by simp⟩

abbrev StagedBuffers := List (Ident × Array Expr)

/-- Observable state of an owner. Staged payloads are separate lexical
    storage. The source heap also retains retired active generations. -/
structure OwnershipMemory where
  current : Option ActiveBuffer
  retired : List ActiveBuffer := []
  observed : List Expr := []
  staged : StagedBuffers := []

private def updateStaged (name : Ident) (payload : Array Expr) : StagedBuffers → StagedBuffers
  | [] => []
  | (key, prior) :: rest =>
    if name == key then (key, payload) :: rest
    else (key, prior) :: updateStaged name payload rest

private theorem updateStaged_names (name : Ident) (payload : Array Expr) (buffers : StagedBuffers) :
    (updateStaged name payload buffers).map Prod.fst = buffers.map Prod.fst := by
  induction buffers with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨key, prior⟩
    simp only [updateStaged]
    split <;> simp [ih]

private theorem lookupStaged {name : Ident} {buffers : StagedBuffers}
    (present : name ∈ buffers.map Prod.fst) : ∃ payload, buffers.lookup name = some payload := by
  induction buffers with
  | nil => simp at present
  | cons head rest ih =>
    rcases head with ⟨key, payload⟩
    by_cases eq : name = key
    · subst name
      exact ⟨payload, by simp⟩
    · have h : (name == key) = false := by simp [eq]
      obtain ⟨found, read⟩ := ih (by simpa [eq] using present)
      exact ⟨found, by simp [List.lookup, h, read]⟩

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
  | .stage name payload =>
    .ok { memory with staged := (name, payload) :: memory.staged }
  | .pending generation name primitive => do
    if !(memory.current.any (fun block => block.generation == generation)) then
      .error (.inl .dangling)
    else
      let some payload := memory.staged.lookup name | .error (.inl .dangling)
      let some (observation, updated) := containerPrimitiveStep primitive payload |
        .error (.inr .hostTrap)
      return { memory with
        staged := updateStaged name updated memory.staged
        observed := observation :: memory.observed }
  | .replace generation name => do
    let some current := memory.current | .error (.inl .dangling)
    if current.generation != generation then .error (.inl .dangling)
    else
      let some payload := memory.staged.lookup name | .error (.inl .dangling)
      -- The slot remains until lexical exit. Advancing the generation
      -- invalidates every reference to the staged allocation.
      .ok { memory with
        current := some ⟨generation + 1, payload⟩
        retired := if keepHistory then current :: memory.retired else [] }
  | .unstage name =>
    match memory.staged with
    | (key, _) :: rest =>
      if key == name then .ok { memory with staged := rest } else .error (.inl .dangling)
    | [] => .error (.inl .dangling)

private def exitOwnership (keepHistory close : Bool) (memory : OwnershipMemory) :
    Except (Sum ScopedFault Trap) OwnershipMemory :=
  if close then
    match memory.current with
    | none => .error (.inl .doubleFree)
    | some active =>
      .ok { memory with
        current := none
        retired := if keepHistory then active :: memory.retired else [] }
  else .ok memory

def runOwnership (keepHistory close : Bool) (memory : OwnershipMemory) :
    List OwnershipAction → Except (Sum ScopedFault Trap) OwnershipMemory
  | [] => exitOwnership keepHistory close memory
  | action :: rest => do
    let next ← interpretOwnership keepHistory memory action
    runOwnership keepHistory close next rest

private def observeOwnership (memory : OwnershipMemory) :
    Option ActiveBuffer × List Expr × StagedBuffers :=
  (memory.current, memory.observed, memory.staged)

def ownershipAgreement (localFrame : Bool) (generation : Nat) (initial : Array Expr)
    (history : List ActiveBuffer) (seen : List Expr) (actions : List OwnershipAction)
    (staged : StagedBuffers := []) : Prop :=
  let frame := runOwnership false localFrame ⟨some ⟨generation, initial⟩, [], seen, staged⟩ actions
  let heap := runOwnership true localFrame ⟨some ⟨generation, initial⟩, history, seen, staged⟩ actions
  (frame.map observeOwnership = heap.map observeOwnership) ∧
    ∀ fault : ScopedFault, frame ≠ .error (.inl fault)

private theorem liveActions_simulate {before after generation finish actions}
    (valid : LiveActions before generation actions after finish) (localFrame : Bool)
    (initial : Array Expr) (history : List ActiveBuffer) (seen : List Expr) (staged : StagedBuffers)
    (domain : staged.map Prod.fst = before) :
    ownershipAgreement localFrame generation initial history seen actions staged := by
  induction valid generalizing initial history seen staged with
  | empty => cases localFrame <;> simp [ownershipAgreement, runOwnership, exitOwnership, Except.map, observeOwnership]
  | access more ih =>
    rename_i primitive
    cases result : containerPrimitiveStep primitive initial with
    | none =>
      simp [ownershipAgreement, runOwnership, interpretOwnership, activeAt, Option.filter, result,
        Bind.bind, Except.bind, Except.map]
    | some outcome =>
      rcases outcome with ⟨value, updated⟩
      simpa [ownershipAgreement, runOwnership, interpretOwnership, activeAt, Option.filter, result,
        Bind.bind, Except.bind, Pure.pure, Except.pure] using ih updated history (value :: seen) staged domain
  | @stage name _ _ _ _ _ payload _ ih =>
    simpa [ownershipAgreement, runOwnership, interpretOwnership, Bind.bind, Except.bind]
      using ih initial history seen ((name, payload) :: staged) (by simp [domain])
  | @pending stages name _ _ _ _ primitive member _ ih =>
    obtain ⟨payload, payloadAt⟩ := lookupStaged (domain.symm ▸ member)
    cases result : containerPrimitiveStep primitive payload with
    | none =>
      simp [ownershipAgreement, runOwnership, interpretOwnership, payloadAt, result,
        Bind.bind, Except.bind, Except.map]
    | some outcome =>
      rcases outcome with ⟨value, updated⟩
      have named : (updateStaged name updated staged).map Prod.fst = stages :=
        (updateStaged_names name updated staged).trans domain
      simpa [ownershipAgreement, runOwnership, interpretOwnership, payloadAt, result,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
        using ih initial history (value :: seen) (updateStaged name updated staged) named
  | @replace _ name generation _ _ _ member _ ih =>
    obtain ⟨payload, payloadAt⟩ := lookupStaged (domain.symm ▸ member)
    simpa [ownershipAgreement, runOwnership, interpretOwnership, payloadAt, Bind.bind, Except.bind]
      using ih payload (⟨generation, initial⟩ :: history) seen staged domain
  | @unstage stages _ _ _ _ name _ ih =>
    cases staged with
    | nil => simp at domain
    | cons head rest =>
      rcases head with ⟨key, payload⟩
      simp at domain
      obtain ⟨rfl, named⟩ := domain
      simpa [ownershipAgreement, runOwnership, interpretOwnership, Bind.bind, Except.bind]
        using ih initial history seen rest named

/-- Every execution of a checked flow agrees with retaining old buffers
    in the source heap. Live fresh aliases entering an open expression
    must come with their lexical staging slots. -/
theorem executeOwnership_simulates {σ : Type} {values : OwnershipValues σ}
    {callees env flow start finish n m actions live stable}
    (execution : ExecuteOwnership values callees env flow start finish n m actions)
    (verifiedCallees : ∀ name params body, callees name = some (params, body) →
      (checkOwnershipFlow [] body).isSome)
    (initialEnv : RealizesLiveAliases env live n)
    (checked : checkOwnershipFlow live flow = some stable)
    (localFrame : Bool) (initial : Array Expr) (history : List ActiveBuffer) (seen : List Expr)
    (staged : StagedBuffers) (stagedLive : HasStagedAliases live (staged.map Prod.fst)) :
    ownershipAgreement localFrame n initial history seen actions staged :=
  liveActions_simulate (executeOwnership_live execution verifiedCallees initialEnv stagedLive checked).1
    localFrame initial history seen staged rfl

end CoreGeisha
