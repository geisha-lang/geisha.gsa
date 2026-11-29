import CoreGeisha.ScopeAlloc

namespace CoreGeisha

structure ContainerGroupSpec where
  owner : Ident
  cells : List (Ident × Bool)
  deriving Repr

structure ContainerSpec where
  name : Ident
  borrower : Option (Nat × Option Nat)
  groups : List ContainerGroupSpec
  slots : List Ident
  buffers : List Ident
  moves : List Ident
  deriving Repr

inductive BufferFlavor where
  | bytes | array
  deriving BEq, Repr, DecidableEq

private def scalar : Ty → Bool
  | .void | .int | .int64 | .float | .float32 | .char | .bool => true
  | _ => false

private def flavor : Ty → Option BufferFlavor
  | .cell .ptr => some .bytes
  | .cell (.mutArray t) => if scalar t then some .array else none
  | _ => none

private def cellType : Ty → Bool
  | .cell _ => true
  | _ => false

private def recordFields (adts : List AdtDef) (name : Ident) (tag : Nat) : Option (List Ty) :=
  match adts.find? (·.name == name) with
  | some ⟨_, [v]⟩ =>
    if v.tag == tag && v.fields.length >= 2 && v.fields.length <= 8 && v.fields.all cellType
    then some v.fields else none
  | _ => none

private def ownedAllocator (k : BufferFlavor) : Expr → Bool
  | .applyDir f args =>
    match k, scopeBuiltin f with
    | .bytes, some "ptrAllocBytes" => args.length == 1
    | .array, some "arrayNew" => args.length == 2
    | .array, some "arrayNewZeroed" => args.length == 1
    | _, _ => false
  | _ => false

private def bufferOperand (k : BufferFlavor) (f : Ident) (i : Nat) : Bool :=
  match k, scopeBuiltin f with
  | .array, some name =>
    i == 0 && ["arrayLen", "arrayGet", "arraySet", "arrayClearSlot"].contains name
  | .bytes, some name =>
    (i == 0 && ["ptrSetByte", "ptrByteAt", "ptrCopyFromStr", "ptrCopyBytes", "ptrSliceToString"].contains name)
      || (i == 2 && name == "ptrCopyBytes")
  | _, _ => false

structure Owner where
  label : Ident
  adt : Ident
  tag : Nat
  owned : Option (Nat × BufferFlavor)
  deriving Repr

private def ownedIndex (o : Owner) : Option Nat := o.owned.map Prod.fst

private def ownerProjection (o : Owner) : Pat → Option (List Ident × Option Ident)
  | .ctor adt tag ps =>
    if adt == o.adt && tag == o.tag && ps.all (fun | .wild | .var _ => true | _ => false) then
      let slots := ps.filterMap fun | .var n => some n | _ => none
      let selected := o.owned.bind fun (i, _) => ps[i]?.bind fun | .var n => some n | _ => none
      some (slots, selected)
    else none
  | _ => none

private def rootBinding (target : Ident) (preceding : List (Ident × Expr)) :
    Expr → Option (List (Ident × Expr) × Ident × Nat × List Expr)
  | .let_ x init body =>
    if x == target then
      match init with
      | .makeData adt tag fields => some (preceding, adt, tag, fields)
      | _ => none
    else rootBinding target ((x, init) :: preceding) body
  | _ => none

private def rootOwner (adts : List AdtDef) (body : Expr) (group : ContainerGroupSpec) :
    Option Owner := do
  let (preceding, adt, tag, values) ← rootBinding group.owner [] body
  let types ← recordFields adts adt tag
  let names := group.cells.map Prod.fst
  if !(noDupIdents (group.owner :: names)) || types.length != names.length
      || values.length != names.length || values.map asVar? != names.map some then none
  else
    let fresh := (preceding.take names.length).reverse
    if fresh.map Prod.fst != names then none else
      let selected ← inspectGroup (List.zip fresh types) (group.cells.map Prod.snd) names 0 none
      some ⟨group.owner, adt, tag, selected⟩
where
  inspectGroup (fields : List ((Ident × Expr) × Ty)) (claimed : List Bool) (names : List Ident)
      (index : Nat) (known : Option (Nat × BufferFlavor)) : Option (Option (Nat × BufferFlavor)) :=
    match fields, claimed with
    | [], [] => some known
    | ((_, .cellNew init), t) :: rest, wants :: cs =>
      if (freeVars init).any names.contains then none
      else if wants then
        if known.isSome then none else do
          let k ← flavor t
          if ownedAllocator k init then inspectGroup rest cs names (index + 1) (some (index, k)) else none
      else inspectGroup rest cs names (index + 1) known
    | _, _ => none

private def borrowOwner (adts : List AdtDef) (fn : FunDef) (spec : Nat × Option Nat) : Option Owner := do
  let (label, .adt name) ← fn.params[spec.1]? | none
  let fields ← recordFields adts name 0
  match spec.2 with
  | none => some ⟨label, name, 0, none⟩
  | some idx => do
    let field ← fields[idx]?
    let kind ← flavor field
    some ⟨label, name, 0, some (idx, kind)⟩

structure BoundBuffer where
  label : Ident
  epoch : Nat
  fresh : Bool
  deriving Repr

structure OwnershipContext where
  owners : List Owner
  slots : List Ident
  buffers : List Ident
  aliases : List BoundBuffer := []

structure OwnershipReport where
  epoch : Nat
  slots : List Ident := []
  buffers : List Ident := []
  moves : List Ident := []

private def mergeReport (a b : OwnershipReport) : OwnershipReport :=
  ⟨max a.epoch b.epoch, a.slots ++ b.slots, a.buffers ++ b.buffers, a.moves ++ b.moves⟩

private def ownerNamed (env : OwnershipContext) (x : Ident) : Option Owner :=
  env.owners.find? (·.label == x)

private def bufferNamed (env : OwnershipContext) (x : Ident) : Option BoundBuffer :=
  env.aliases.find? (·.label == x)

private def ownedRead (env : OwnershipContext) : Expr → Bool
  | .cellGet (.var x) => env.buffers.contains x
  | _ => false

private def ownedMove (env : OwnershipContext) (name : Ident) : Expr → Bool
  | .cellSet (.var x) (.var y) => env.buffers.contains x && y == name
  | _ => false

mutual
private def definitelyMoves (env : OwnershipContext) (name : Ident) : Expr → Bool
  | .let_ _ _ body => definitelyMoves env name body
  | .block es => anyDefiniteMove env name es
  | e => ownedMove env name e

private def anyDefiniteMove (env : OwnershipContext) (name : Ident) : List Expr → Bool
  | [] => false
  | e :: es => definitelyMoves env name e || anyDefiniteMove env name es
end

private def capturedNames (env : OwnershipContext) : List Ident :=
  env.slots ++ env.owners.map Owner.label ++ env.aliases.map BoundBuffer.label

private def anyBufferFlavor (env : OwnershipContext) (init : Expr) : Bool :=
  env.owners.any fun o => match o.owned with
    | some (_, k) => ownedAllocator k init
    | none => false

private def particularBufferUse (env : OwnershipContext) (f : Ident) (idx : Nat) : Bool :=
  env.owners.any fun o => match o.owned with
    | some (_, k) => bufferOperand k f idx
    | none => false

mutual
private def tailCallInScope (fnNames : List Ident) : Expr → Bool
  | .applyDir fn _ => fnNames.contains fn
  | .apply _ _ => true
  | .let_ _ _ body => tailCallInScope fnNames body
  | .block items => tailCallInList fnNames items
  | .if_ _ t e => tailCallInScope fnNames t || tailCallInScope fnNames e
  | .match_ _ arms => tailCallInArms fnNames arms
  | _ => false

private def tailCallInList (fnNames : List Ident) : List Expr → Bool
  | [] => false
  | [e] => tailCallInScope fnNames e
  | _ :: rest => tailCallInList fnNames rest

private def tailCallInArms (fnNames : List Ident) : List (Pat × Expr) → Bool
  | [] => false
  | (_, e) :: rest => tailCallInScope fnNames e || tailCallInArms fnNames rest
end

structure OwnershipInput where
  plans : List ContainerSpec
  localOwnerNames : List Ident
  declaredGroups : List ContainerGroupSpec

private def verifyCallOwner (input : OwnershipInput) (fn : Ident) (index : Nat)
    (owner : Owner) (tailPosition : Bool) : Bool :=
  match input.plans.find? (·.name == fn) with
  | some spec => spec.borrower == some (index, ownedIndex owner)
      && !(tailPosition && input.localOwnerNames.contains owner.label)
  | none => false

-- Full Core expressions enter this interpreter. Epochs only flow forward;
-- a join forgets aliases whose source could have been replaced.
mutual
def checkOwnedExpr (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : Expr) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | .var x =>
      if (capturedNames env).contains x then none else some ⟨epoch, [], [], []⟩
    | .lam m ps ret e =>
      if (freeVars (.lam m ps ret e)).any ((capturedNames env).contains ·) then none
      else checkOwnedExpr n input ⟨[], [], [], []⟩ epoch true e
    | .let_ x init body => do
      if env.aliases.any (·.label == x) then none
      else if ownedRead env init then
        checkOwnedExpr n input { env with aliases := ⟨x, epoch, false⟩ :: env.aliases } epoch tailPosition body
      else if anyBufferFlavor env init && definitelyMoves env x body then do
        let first ← checkOwnedExpr n input env epoch false init
        let next ← checkOwnedExpr n input { env with aliases := ⟨x, first.epoch, true⟩ :: env.aliases }
          first.epoch tailPosition body
        return mergeReport { first with moves := x :: first.moves } next
      else if let some group := input.declaredGroups.find? (·.owner == x) then
        match init with
        | .makeData _ _ fields =>
          if fields.map asVar? == group.cells.map (some ∘ Prod.fst) then
            checkOwnedExpr n input env epoch tailPosition body
          else none
        | _ => none
      else let (first, next) := (init, body)
           checkOwnedPair n input env epoch tailPosition first next
    | .cellGet e =>
      match e with
      | .var x =>
        if env.buffers.contains x then none
        else if env.slots.contains x then some ⟨epoch, [], [], []⟩
        else checkOwnedExpr n input env epoch false e
      | _ => checkOwnedExpr n input env epoch false e
    | .cellSet l r =>
      match l, r with
      | .var x, .var y =>
        if env.buffers.contains x then
          match bufferNamed env y with
          | some a =>
            if a.fresh && a.epoch == epoch then some ⟨epoch + 1, [], [], []⟩ else none
          | none => none
        else if env.slots.contains x then checkOwnedExpr n input env epoch false r
        else checkOwnedPair n input env epoch false l r
      | .var x, _ =>
        if env.buffers.contains x then none
        else if env.slots.contains x then checkOwnedExpr n input env epoch false r
        else checkOwnedPair n input env epoch false l r
      | _, _ => checkOwnedPair n input env epoch false l r
    | .applyDir f args => do
      let (result, usedOwner) ← checkOwnedArgs n input env epoch f 0 tailPosition args false
      let intendedBorrow := (input.plans.find? (·.name == f)).any (·.borrower.isSome)
      if usedOwner != intendedBorrow then none
      else if (scopeBuiltin f).isSome then
        if result.epoch == epoch then some result else none
      else return { result with epoch := if usedOwner then result.epoch + 1 else result.epoch }
    | .match_ (.var x) [(pat, body)] =>
      match ownerNamed env x with
      | some owner => do
        let (slots, owned) ← ownerProjection owner pat
        if !noDupIdents (capturedNames env ++ slots) then none else
          let buffers := owned.toList
          let projected := { env with
            slots := env.slots ++ slots
            buffers := env.buffers ++ buffers }
          let flow ← checkOwnedExpr n input projected epoch tailPosition body
          return { flow with slots := slots ++ flow.slots, buffers := buffers ++ flow.buffers }
      | none => checkOwnedArms n input env epoch tailPosition [(pat, body)]
    | .match_ scrut arms => do
      let before ← checkOwnedExpr n input env epoch false scrut
      let after ← checkOwnedArms n input env before.epoch tailPosition arms
      return mergeReport before after
    | .if_ c t e => do
      let before ← checkOwnedExpr n input env epoch false c
      let yes ← checkOwnedExpr n input env before.epoch tailPosition t
      let no ← checkOwnedExpr n input env before.epoch tailPosition e
      return mergeReport before (mergeReport yes no)
    | .while_ c b => do
      let done ← checkOwnedPair n input env epoch false c b
      if done.epoch != epoch && (freeVars (.while_ c b)).any (fun name => (bufferNamed env name).isSome)
        then none else some done
    | .block es => checkOwnedList n input env epoch tailPosition es
    | .tuple es | .makeData _ _ es | .concPrim _ es => checkOwnedList n input env epoch false es
    | .apply f es => do
      let left ← checkOwnedExpr n input env epoch false f
      let right ← checkOwnedList n input env left.epoch false es
      return mergeReport left right
    | .bin _ a b => checkOwnedPair n input env epoch false a b
    | .getTag e | .un _ e | .cellNew e | .spawn e | .await e => checkOwnedExpr n input env epoch false e
    | _ => some ⟨epoch, [], [], []⟩

def checkOwnedPair (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (left right : Expr) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 =>
    do
      let first ← checkOwnedExpr n input env epoch false left
      let next ← checkOwnedExpr n input env first.epoch tailPosition right
      return mergeReport first next

def checkOwnedList (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : List Expr) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | [] => some ⟨epoch, [], [], []⟩
    | [e] => checkOwnedExpr n input env epoch tailPosition e
    | e :: rest => do
      let first ← checkOwnedExpr n input env epoch false e
      let next ← checkOwnedList n input env first.epoch tailPosition rest
      return mergeReport first next

def checkOwnedArgs (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (f : Ident) (idx : Nat) (tailPosition : Bool) (args : List Expr) (used : Bool) :
    Option (OwnershipReport × Bool) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match args with
    | [] => some (⟨epoch, [], [], []⟩, used)
    | arg :: rest => do
      let owned := (asVar? arg).bind (ownerNamed env)
      let permitted := particularBufferUse env f idx
      let first ← match owned with
        | some o => if !used && verifyCallOwner input f idx o tailPosition then some ⟨epoch, [], [], []⟩ else none
        | none =>
          let current := ownedRead env arg ||
            ((asVar? arg).bind (bufferNamed env)).any (·.epoch == epoch)
          if permitted && current then some ⟨epoch, [], [], []⟩
          else checkOwnedExpr n input env epoch false arg
      let (next, didUse) ← checkOwnedArgs n input env first.epoch f (idx + 1) tailPosition rest (used || owned.isSome)
      return (mergeReport first next, didUse)

def checkOwnedArms (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : List (Pat × Expr)) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | [] => some ⟨epoch, [], [], []⟩
    | (pat, e) :: rest =>
      if (patBoundNames pat).any ((capturedNames env).contains ·) then none else do
        let here ← checkOwnedExpr n input env epoch tailPosition e
        let other ← checkOwnedArms n input env epoch tailPosition rest
        return mergeReport here other
end

private def sameNames (expected actual : List Ident) : Bool :=
  noDupIdents expected && expected.all actual.contains && actual.all expected.contains

mutual
private def ownershipWeight : Expr → Nat
  | .let_ _ a b | .bin _ a b | .while_ a b | .cellSet a b =>
    1 + ownershipWeight a + ownershipWeight b
  | .if_ c t e => 1 + ownershipWeight c + ownershipWeight t + ownershipWeight e
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es =>
    1 + ownershipListWeight es
  | .apply fn args => 1 + ownershipWeight fn + ownershipListWeight args
  | .match_ e arms => 1 + ownershipWeight e + ownershipArmWeight arms
  | .lam _ _ _ e | .cellNew e | .cellGet e | .getTag e | .un _ e | .spawn e | .await e =>
    1 + ownershipWeight e
  | _ => 1

private def ownershipListWeight : List Expr → Nat
  | [] => 1
  | e :: es => 1 + ownershipWeight e + ownershipListWeight es

private def ownershipArmWeight : List (Pat × Expr) → Nat
  | [] => 1
  | (_, e) :: es => 1 + ownershipWeight e + ownershipArmWeight es
end

def checkContainerFunction (adts : List AdtDef) (plans : List ContainerSpec)
    (fns : List FunDef) (fn : FunDef) : Bool :=
  let spec := (plans.find? (·.name == fn.name)).getD ⟨fn.name, none, [], [], [], []⟩
  match spec.groups.mapM (rootOwner adts fn.body),
      spec.borrower.mapM (borrowOwner adts fn) with
  | some locals, some borrowed =>
    let fields := spec.groups.flatMap (·.cells.map Prod.fst)
    let buffers := spec.groups.flatMap (fun g => (g.cells.filter Prod.snd).map Prod.fst)
    let env : OwnershipContext := ⟨locals ++ borrowed.toList, fields, buffers, []⟩
    let input : OwnershipInput := ⟨plans, locals.map Owner.label, spec.groups⟩
    noDupIdents (capturedNames env)
      && (buffers.isEmpty || !tailCallInScope (fns.map FunDef.name) fn.body)
      && match checkOwnedExpr (4 * ownershipWeight fn.body + 1) input env 0 true fn.body with
         | some r => sameNames spec.slots (fields ++ r.slots)
             && sameNames spec.buffers (buffers ++ r.buffers)
             && sameNames spec.moves r.moves
         | none => false
  | _, _ => false

private def reservedBorrower (name : Ident) : Bool :=
  name.startsWith "$gs$owned$" || name.startsWith "$gs$borrow$"

def checkContainerPlans (adts : List AdtDef) (funs : List FunDef) (plans : List ContainerSpec) :
    Except String Unit := do
  for fn in funs do
    if reservedBorrower fn.name && !(plans.any (fun p => p.name == fn.name && p.borrower.isSome)) then
      throw s!"missing container borrower certificate for '{fn.name}'"
  if plans.isEmpty then return ()
  if !noDupIdents (plans.map ContainerSpec.name) then throw "duplicate container plan"
  for plan in plans do
    if !funs.any (·.name == plan.name) then throw s!"unknown container plan function '{plan.name}'"
  for fn in funs do
    if !checkContainerFunction adts plans funs fn then
      throw s!"invalid container ownership in '{fn.name}'"

/-! ## Core ownership steps

The observable state includes the current generation and its bytes. The heap
reference semantics also keeps prior generations. The native frame semantics
releases a generation on replacement or exit. Core borrow sites use the
epochs checked by the same interpreter that validates the compiler plan.
-/

inductive ContainerAction where
  | borrow (generation : Nat) (op : AtomicOp)
  | replace (bytes : Array UInt8)
  | leave

structure ActiveBuffer where
  generation : Nat
  bytes : Array UInt8
  deriving Repr

structure ContainerState where
  current : Option ActiveBuffer
  heapHistory : List ActiveBuffer
  reads : List (Option UInt8)
  deriving Repr

private def ownedStep (keepHistory : Bool) (state : ContainerState) :
    ContainerAction → Except ScopedFault ContainerState
  | .borrow gen op =>
    let current := state.current.filter (fun b => b.generation == gen)
    let found := current.orElse fun _ =>
      if keepHistory then state.heapHistory.find? (fun b => b.generation == gen) else none
    match found with
    | none => .error .dangling
    | some b =>
      let (bytes, observed) := atomicStep op b.bytes
      let active := if current.isSome then some { b with bytes } else state.current
      .ok { state with current := active, reads := observed :: state.reads }
  | .replace bytes =>
    match state.current with
    | none => .error .dangling
    | some b =>
      let history := if keepHistory then b :: state.heapHistory else []
      .ok ⟨some ⟨b.generation + 1, bytes⟩, history, state.reads⟩
  | .leave =>
    match state.current with
    | none => .error .doubleFree
    | some b =>
      let history := if keepHistory then b :: state.heapHistory else []
      .ok ⟨none, history, state.reads⟩

inductive AcceptedCoreAction (input : OwnershipInput) (env : OwnershipContext)
    (generation : Nat) : ContainerAction → Prop where
  | read (arg : Ident) (f : Ident) (rest : List Expr) (reference : BoundBuffer)
      (op : AtomicOp) (budget : Nat) (report : OwnershipReport) (used : Bool) :
      ownerNamed env arg = none →
      bufferNamed env arg = some reference →
      checkOwnedArgs (budget + 1) input env generation f 0 false (.var arg :: rest) false =
        some (report, used) →
      AcceptedCoreAction input env generation (.borrow reference.epoch op)
  | writeBack (cell fresh : Ident) (newBytes : Array UInt8) (budget : Nat)
      (report : OwnershipReport) :
      env.buffers.contains cell = true →
      checkOwnedExpr (budget + 1) input env generation false (.cellSet (.var cell) (.var fresh)) =
        some report →
      AcceptedCoreAction input env generation (.replace newBytes)
  | exit :
      AcceptedCoreAction input env generation .leave

theorem checkedBorrowUsesCurrentGeneration {input : OwnershipInput} {env : OwnershipContext}
    {current gen : Nat} {op : AtomicOp}
    (accepted : AcceptedCoreAction input env current (.borrow gen op)) :
    gen = current := by
  cases accepted with
  | read arg f rest reference _ budget report used noOwner found checked =>
    by_cases equal : reference.epoch = current
    · exact equal
    · have lookup := found
      simp only [bufferNamed] at lookup
      have member : reference ∈ env.aliases := List.mem_of_find?_eq_some lookup
      have named : reference.label = arg := by
        simpa using List.find?_some lookup
      have appears : arg ∈ capturedNames env := by
        have h : arg ∈ env.aliases.map BoundBuffer.label := List.mem_map.mpr ⟨reference, member, named⟩
        simp [capturedNames, h]
      cases budget with
      | zero => simp [checkOwnedArgs, noOwner, ownedRead, asVar?, found, equal, checkOwnedExpr] at checked
      | succ fuel =>
        simp [checkOwnedArgs, noOwner, ownedRead, asVar?, found, equal, checkOwnedExpr, appears] at checked

/-- One checked Core step preserves the source heap observations. An old
    buffer is retained only in the source semantics. A new current buffer
    is the sole candidate for the next replacement or lexical release. -/
theorem acceptedCoreAction_simulates {input : OwnershipInput} {env : OwnershipContext}
    (active : ActiveBuffer) (history : List ActiveBuffer) (reads : List (Option UInt8))
    (action : ContainerAction)
    (approved : AcceptedCoreAction input env active.generation action) :
    ∃ localState heapState,
      ownedStep false ⟨some active, [], reads⟩ action = .ok localState ∧
      ownedStep true ⟨some active, history, reads⟩ action = .ok heapState ∧
      localState.current = heapState.current ∧ localState.reads = heapState.reads := by
  cases action with
  | borrow gen op =>
    have equal := checkedBorrowUsesCurrentGeneration approved
    subst gen
    cases went : atomicStep op active.bytes with
    | mk bytes observed =>
      let b : Option ActiveBuffer := some ⟨active.generation, bytes⟩
      refine ⟨⟨b, [], observed :: reads⟩, ⟨b, history, observed :: reads⟩, ?_, ?_, rfl, rfl⟩ <;>
        simp [ownedStep, Option.filter, b, went]
  | replace bytes =>
    exact ⟨⟨some ⟨active.generation + 1, bytes⟩, [], reads⟩,
      ⟨some ⟨active.generation + 1, bytes⟩, active :: history, reads⟩, rfl, rfl, rfl, rfl⟩
  | leave =>
    exact ⟨⟨none, [], reads⟩, ⟨none, active :: history, reads⟩, rfl, rfl, rfl, rfl⟩

theorem droppedBorrowCheckCanDangle :
    ownedStep false ⟨some ⟨1, #[27]⟩, [], []⟩ (.borrow 0 (.load 0)) = .error .dangling := rfl

theorem doubleContainerExitFaults :
    ownedStep false ⟨none, [], []⟩ .leave = .error .doubleFree := rfl

theorem scanningBuffersCannotUseManualAllocator (t : Ty) (h : scalar t = false) :
    flavor (.cell (.mutArray t)) = none := by simp [flavor, h]

/-- Execution of a checked scope, including loop iterations. A replacement
    advances the generation, and lexical exit is its last action. -/
inductive CheckedContainerTrace (input : OwnershipInput) (env : OwnershipContext) :
    Nat → List ContainerAction → Prop where
  | empty (generation : Nat) : CheckedContainerTrace input env generation []
  | borrowed {generation alias : Nat} {op : AtomicOp} {rest : List ContainerAction} :
      AcceptedCoreAction input env generation (.borrow alias op) →
      CheckedContainerTrace input env generation rest →
      CheckedContainerTrace input env generation (.borrow alias op :: rest)
  | replaced {generation : Nat} {bytes : Array UInt8} {rest : List ContainerAction} :
      AcceptedCoreAction input env generation (.replace bytes) →
      CheckedContainerTrace input env (generation + 1) rest →
      CheckedContainerTrace input env generation (.replace bytes :: rest)
  | closed (generation : Nat) : CheckedContainerTrace input env generation [.leave]

private def runContainerSteps (heap : Bool) (state : ContainerState) :
    List ContainerAction → Except ScopedFault ContainerState
  | [] => .ok state
  | act :: rest => do
    let next ← ownedStep heap state act
    runContainerSteps heap next rest

/-- All finite checked Core traces preserve the byte observations of the
    heap version, and every compact version step succeeds. In particular,
    replacing a buffer in a loop cannot make an earlier borrow live again. -/
theorem checkedContainerTrace_simulates {input : OwnershipInput} {env : OwnershipContext}
    {generation : Nat} {actions : List ContainerAction}
    (trace : CheckedContainerTrace input env generation actions)
    (initial : Array UInt8) (history : List ActiveBuffer) (seen : List (Option UInt8)) :
    ∃ frame heap,
      runContainerSteps false ⟨some ⟨generation, initial⟩, [], seen⟩ actions = .ok frame ∧
      runContainerSteps true ⟨some ⟨generation, initial⟩, history, seen⟩ actions = .ok heap ∧
      frame.current = heap.current ∧ frame.reads = heap.reads := by
  induction trace generalizing initial history seen with
  | empty =>
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | @borrowed generation alias op rest ok _ ih =>
    have eq := checkedBorrowUsesCurrentGeneration ok
    subst alias
    cases evaluated : atomicStep op initial with
    | mk bytes observation =>
      obtain ⟨frame, heap, hf, hh, hc, hr⟩ := ih bytes history (observation :: seen)
      refine ⟨frame, heap, ?_, ?_, hc, hr⟩ <;>
        simp [runContainerSteps, ownedStep, Option.filter, evaluated, Bind.bind, Except.bind, hf, hh]
  | @replaced generation bytes rest _ _ ih =>
    obtain ⟨frame, heap, hf, hh, hc, hr⟩ := ih bytes (⟨generation, initial⟩ :: history) seen
    exact ⟨frame, heap, by simp [runContainerSteps, ownedStep, Bind.bind, Except.bind, hf],
      by simp [runContainerSteps, ownedStep, Bind.bind, Except.bind, hh], hc, hr⟩
  | closed epoch =>
    exact ⟨⟨none, [], seen⟩, ⟨none, ⟨epoch, initial⟩ :: history, seen⟩, rfl, rfl, rfl, rfl⟩

/-- Cells in a frame and their independently allocated heap counterparts
    represent the same ordered payloads. Updating one field leaves the
    other fields and the GC roots of the payloads identical. -/
def cellRoots (fields : List Expr) : List Loc := fields.flatMap exprLocs

theorem packedCellWritePreservesRoots (heap frame : List Expr) (related : heap = frame)
    (slot : Nat) (value : Expr) :
    cellRoots (heap.set slot value) = cellRoots (frame.set slot value) := by
  cases related
  rfl

end CoreGeisha
