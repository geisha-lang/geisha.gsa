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

/-- Owner-local effects at Core sites. The epoch equality is carried by the
    checker output and erased when the executable checker runs. -/
inductive OwnershipSite where
  | access (callee : Ident) (index : Nat) (operand : Expr)
      (bound current : Nat) (live : bound = current)
  | replace (cell fresh : Ident)
  | project (owner : Owner) (pattern : Pat) (slots : List Ident) (buffer : Option Ident)
      (valid : ownerProjection owner pattern = some (slots, buffer))

structure OwnershipReport where
  epoch : Nat
  slots : List Ident := []
  buffers : List Ident := []
  moves : List Ident := []
  sites : List OwnershipSite := []

private def mergeReport (a b : OwnershipReport) : OwnershipReport :=
  ⟨max a.epoch b.epoch, a.slots ++ b.slots, a.buffers ++ b.buffers,
    a.moves ++ b.moves, a.sites ++ b.sites⟩

private def ownerNamed (env : OwnershipContext) (x : Ident) : Option Owner :=
  env.owners.find? (·.label == x)

private def bufferNamed (env : OwnershipContext) (x : Ident) : Option BoundBuffer :=
  env.aliases.find? (·.label == x)

private def ownedRead (env : OwnershipContext) : Expr → Bool
  | .cellGet (.var x) => env.buffers.contains x
  | _ => false

private def operandEpoch (env : OwnershipContext) (epoch : Nat) (arg : Expr) : Option Nat :=
  if ownedRead env arg then some epoch
  else ((asVar? arg).bind (bufferNamed env)).map BoundBuffer.epoch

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
  tracked : Option Ident

private def trackedFlavor (input : OwnershipInput) (env : OwnershipContext) : Option BufferFlavor :=
  input.tracked.bind fun name => (ownerNamed env name).bind fun o => o.owned.map Prod.snd

private def anyBufferFlavor (input : OwnershipInput) (env : OwnershipContext) (init : Expr) : Bool :=
  (trackedFlavor input env).any (fun k => ownedAllocator k init)

private def particularBufferUse (input : OwnershipInput) (env : OwnershipContext) (f : Ident) (idx : Nat) : Bool :=
  (trackedFlavor input env).any (fun k => bufferOperand k f idx)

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
      if (capturedNames env).contains x then none else some { epoch := epoch }
    | .lam m ps ret e =>
      if (freeVars (.lam m ps ret e)).any ((capturedNames env).contains ·) then none
      else checkOwnedExpr n ⟨input.plans, [], [], none⟩ ⟨[], [], [], []⟩ epoch true e
    | .let_ x init body => do
      if env.aliases.any (·.label == x) then none
      else if ownedRead env init then
        checkOwnedExpr n input { env with aliases := ⟨x, epoch, false⟩ :: env.aliases } epoch tailPosition body
      else if anyBufferFlavor input env init && definitelyMoves env x body then do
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
        else if env.slots.contains x then some { epoch := epoch }
        else checkOwnedExpr n input env epoch false e
      | _ => checkOwnedExpr n input env epoch false e
    | .cellSet l r =>
      match l, r with
      | .var x, .var y =>
        if env.buffers.contains x then
          match bufferNamed env y with
          | some a =>
            if a.fresh && a.epoch == epoch then
              some { epoch := epoch + 1, sites := [.replace x y] }
            else none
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
      else
        let replaces := usedOwner && input.tracked.any (fun name => args.any (fun arg => asVar? arg == some name))
        return { result with epoch := if replaces then result.epoch + 1 else result.epoch }
    | .match_ (.var x) [(pat, body)] =>
      match ownerNamed env x with
      | some owner =>
        match valid : ownerProjection owner pat with
        | none => none
        | some (slots, owned) =>
          if !noDupIdents (capturedNames env ++ slots) then none else do
            let buffers := if input.tracked == some owner.label then owned.toList else []
            let projected := { env with
              slots := env.slots ++ slots
              buffers := env.buffers ++ buffers }
            let flow ← checkOwnedExpr n input projected epoch tailPosition body
            let sites := if input.tracked == some owner.label then
                .project owner pat slots owned valid :: flow.sites
              else flow.sites
            return { flow with slots := slots ++ flow.slots, buffers := buffers ++ flow.buffers, sites }
      | none => do
        let before ← checkOwnedExpr n input env epoch false (.var x)
        let after ← checkOwnedArms n input env before.epoch tailPosition [(pat, body)]
        return mergeReport before after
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
    | _ => some { epoch := epoch }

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
    | [] => some { epoch := epoch }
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
    | [] => some ({ epoch := epoch }, used)
    | arg :: rest => do
      let owned := (asVar? arg).bind (ownerNamed env)
      let permitted := particularBufferUse input env f idx
      let first ← match owned with
        | some o => if !used && verifyCallOwner input f idx o tailPosition then some { epoch := epoch } else none
        | none =>
          match operandEpoch env epoch arg with
          | some bound =>
            if live : bound = epoch then
              if permitted then
                some { epoch := epoch, sites := [.access f idx arg bound epoch live] }
              else none
            else none
          | none => checkOwnedExpr n input env epoch false arg
      let (next, didUse) ← checkOwnedArgs n input env first.epoch f (idx + 1) tailPosition rest (used || owned.isSome)
      return (mergeReport first next, didUse)

def checkOwnedArms (fuel : Nat) (input : OwnershipInput) (env : OwnershipContext) (epoch : Nat)
    (tailPosition : Bool) (work : List (Pat × Expr)) : Option OwnershipReport :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match work with
    | [] => some { epoch := epoch }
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

mutual
private def localBinders : Expr → List Ident
  | .let_ name init body => name :: localBinders init ++ localBinders body
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es => localListBinders es
  | .apply fn es => localBinders fn ++ localListBinders es
  | .bin _ l r | .while_ l r | .cellSet l r => localBinders l ++ localBinders r
  | .if_ c t e => localBinders c ++ localBinders t ++ localBinders e
  | .match_ x arms => localBinders x ++ localArmBinders arms
  | .un _ e | .cellGet e | .cellNew e | .getTag e | .spawn e | .await e => localBinders e
  | _ => []

private def localListBinders : List Expr → List Ident
  | [] => []
  | e :: es => localBinders e ++ localListBinders es

private def localArmBinders : List (Pat × Expr) → List Ident
  | [] => []
  | (pat, e) :: arms => patBoundNames pat ++ localBinders e ++ localArmBinders arms
end

-- The dumper puts globals in a reserved let spine ahead of main's frame.
private def mainBodyAfterGlobals (input : OwnershipInput) : Expr → Option Expr
  | .let_ name init body =>
    if name.startsWith "__glob$" then
      match checkOwnedExpr (4 * ownershipWeight init + 1) input ⟨[], [], [], []⟩ 0 false init with
      | some _ => mainBodyAfterGlobals input body
      | none => none
    else some (.let_ name init body)
  | e => some e

private def rootBufferNames (groups : List ContainerGroupSpec) (owner : Ident) : List Ident :=
  groups.flatMap fun g =>
    if g.owner == owner then (g.cells.filter Prod.snd).map Prod.fst else []

structure OwnerReport where
  owner : Ident
  localFrame : Bool
  flow : OwnershipReport

def containerFunctionReports (adts : List AdtDef) (plans : List ContainerSpec)
    (fns : List FunDef) (fn : FunDef) : Option (List OwnerReport) := do
  let spec := (plans.find? (·.name == fn.name)).getD ⟨fn.name, none, [], [], [], []⟩
  let emptyInput : OwnershipInput := ⟨plans, [], [], none⟩
  let body ← if fn.name == "main" then mainBodyAfterGlobals emptyInput fn.body else some fn.body
  let locals ← spec.groups.mapM (rootOwner adts body)
  let borrowed ← spec.borrower.mapM (borrowOwner adts fn)
  let fields := spec.groups.flatMap (·.cells.map Prod.fst)
  let declared := (fn.params.map Prod.fst) ++ localBinders body
  let owners := locals ++ borrowed.toList
  let planned := spec.slots ++ spec.buffers ++ spec.moves ++ owners.map Owner.label
  if !planned.all (fun name => declared.count name == 1) then none else
    let env : OwnershipContext := ⟨owners, fields, [], []⟩
    let input : OwnershipInput := ⟨plans, locals.map Owner.label, spec.groups, none⟩
    let rootBuffers := spec.groups.flatMap (fun g => (g.cells.filter Prod.snd).map Prod.fst)
    if !noDupIdents (capturedNames env)
        || (!rootBuffers.isEmpty && tailCallInScope (fns.map FunDef.name) body) then none else do
      let fuel := 4 * ownershipWeight body + 1
      let structureReport ← checkOwnedExpr fuel input env 0 true body
      let managed := owners.filter (·.owned.isSome)
      let reports ← managed.mapM fun owner => do
        let roots := rootBufferNames spec.groups owner.label
        let report ← checkOwnedExpr fuel { input with tracked := some owner.label }
          { env with buffers := roots } 0 true body
        return ⟨owner.label, input.localOwnerNames.contains owner.label,
          { report with buffers := roots ++ report.buffers }⟩
      let buffers := reports.flatMap (·.flow.buffers)
      let moves := reports.flatMap (·.flow.moves)
      if !noDupIdents buffers || !noDupIdents moves then none
      else if sameNames spec.slots (fields ++ structureReport.slots)
          && sameNames spec.buffers buffers && sameNames spec.moves moves then
        some reports
      else none

def checkContainerFunction (adts : List AdtDef) (plans : List ContainerSpec)
    (fns : List FunDef) (fn : FunDef) : Bool :=
  (containerFunctionReports adts plans fns fn).isSome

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

theorem droppedBorrowCheckCanDangle :
    ownedStep false ⟨some ⟨1, #[27]⟩, [], []⟩ (.borrow 0 (.load 0)) = .error .dangling := rfl

theorem doubleContainerExitFaults :
    ownedStep false ⟨none, [], []⟩ .leave = .error .doubleFree := rfl

theorem scanningBuffersCannotUseManualAllocator (t : Ty) (h : scalar t = false) :
    flavor (.cell (.mutArray t)) = none := by simp [flavor, h]

/-- The Core execution supplies the order of visited ownership sites and
    evaluated operand effects. `rename` interprets static epochs at a visit:
    a new visit to a loop or a different incoming branch can have a
    different dynamic generation. An owner call uses the callee's own
    sites with the same active buffer, while only a local owner exits it. -/
inductive CoreOwnershipTrace (sites : List OwnershipSite) (mayExit : Bool) :
    Nat → List ContainerAction → Prop where
  | empty (generation : Nat) : CoreOwnershipTrace sites mayExit generation []
  | access {callee index operand bound current live} {rest : List ContainerAction}
      (rename : Nat → Nat) (op : AtomicOp) :
      .access callee index operand bound current live ∈ sites →
      CoreOwnershipTrace sites mayExit (rename current) rest →
      CoreOwnershipTrace sites mayExit (rename current) (.borrow (rename bound) op :: rest)
  | project {owner pat slots buffer valid generation values bindings rest} :
      .project owner pat slots buffer valid ∈ sites →
      matchPat pat (.makeData owner.adt owner.tag values) = some bindings →
      CoreOwnershipTrace sites mayExit generation rest →
      CoreOwnershipTrace sites mayExit generation rest
  | replace {cell fresh generation bytes rest} :
      .replace cell fresh ∈ sites →
      CoreOwnershipTrace sites mayExit (generation + 1) rest →
      CoreOwnershipTrace sites mayExit generation (.replace bytes :: rest)
  | close (generation : Nat) :
      mayExit = true → CoreOwnershipTrace sites mayExit generation [.leave]

private def runContainerSteps (heap : Bool) (state : ContainerState) :
    List ContainerAction → Except ScopedFault ContainerState
  | [] => .ok state
  | act :: rest => do
    let next ← ownedStep heap state act
    runContainerSteps heap next rest

private theorem coreOwnershipTrace_simulates {sites : List OwnershipSite} {mayExit : Bool}
    {generation : Nat} {actions : List ContainerAction}
    (trace : CoreOwnershipTrace sites mayExit generation actions)
    (initial : Array UInt8) (history : List ActiveBuffer) (seen : List (Option UInt8)) :
    ∃ frame heap,
      runContainerSteps false ⟨some ⟨generation, initial⟩, [], seen⟩ actions = .ok frame ∧
      runContainerSteps true ⟨some ⟨generation, initial⟩, history, seen⟩ actions = .ok heap ∧
      frame.current = heap.current ∧ frame.reads = heap.reads := by
  induction trace generalizing initial history seen with
  | empty =>
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | @access _ _ _ bound current live _ rename op _ _ ih =>
    subst bound
    cases evaluated : atomicStep op initial with
    | mk bytes observation =>
      obtain ⟨frame, heap, hf, hh, hc, hr⟩ := ih bytes history (observation :: seen)
      refine ⟨frame, heap, ?_, ?_, hc, hr⟩ <;>
        simp [runContainerSteps, ownedStep, Option.filter, evaluated, Bind.bind, Except.bind, hf, hh]
  | project _ _ _ ih => exact ih initial history seen
  | @replace _ _ generation bytes rest _ _ ih =>
    obtain ⟨frame, heap, hf, hh, hc, hr⟩ := ih bytes (⟨generation, initial⟩ :: history) seen
    exact ⟨frame, heap, by simp [runContainerSteps, ownedStep, Bind.bind, Except.bind, hf],
      by simp [runContainerSteps, ownedStep, Bind.bind, Except.bind, hh], hc, hr⟩
  | close epoch _ =>
    exact ⟨⟨none, [], seen⟩, ⟨none, ⟨epoch, initial⟩ :: history, seen⟩, rfl, rfl, rfl, rfl⟩

/-- Interpreting the ownership projection of an accepted Core expression
    preserves live bytes and observations through replacement and lexical exit. -/
theorem checkOwnedExpr_simulates {fuel input env epoch tail body}
    (checked : (checkOwnedExpr fuel input env epoch tail body).isSome = true)
    (generation : Nat) (initial : Array UInt8) (history : List ActiveBuffer) (seen : List (Option UInt8)) :
    ∃ report, checkOwnedExpr fuel input env epoch tail body = some report ∧
      ∀ actions, CoreOwnershipTrace report.sites
        (input.tracked.any input.localOwnerNames.contains) generation actions →
        ∃ frame heap,
          runContainerSteps false ⟨some ⟨generation, initial⟩, [], seen⟩ actions = .ok frame ∧
          runContainerSteps true ⟨some ⟨generation, initial⟩, history, seen⟩ actions = .ok heap ∧
          frame.current = heap.current ∧ frame.reads = heap.reads := by
  cases eq : checkOwnedExpr fuel input env epoch tail body with
  | none => simp [eq] at checked
  | some report =>
    exact ⟨report, rfl, fun _ trace => coreOwnershipTrace_simulates trace initial history seen⟩

/-- The Boolean certificate checker exposes the same owner-local
    projections used by the simulation. Borrowed parameters cannot be sent
    through the lexical exit of a container allocated in this function. -/
theorem checkContainerFunction_simulates {adts plans fns fn}
    (checked : checkContainerFunction adts plans fns fn = true) :
    ∃ reports, containerFunctionReports adts plans fns fn = some reports ∧
      ∀ report ∈ reports,
      ∀ (generation : Nat) (initial : Array UInt8) (history : List ActiveBuffer)
        (seen : List (Option UInt8)) (actions : List ContainerAction),
        CoreOwnershipTrace report.flow.sites report.localFrame generation actions →
        ∃ frame heap,
          runContainerSteps false ⟨some ⟨generation, initial⟩, [], seen⟩ actions = .ok frame ∧
          runContainerSteps true ⟨some ⟨generation, initial⟩, history, seen⟩ actions = .ok heap ∧
          frame.current = heap.current ∧ frame.reads = heap.reads := by
  unfold checkContainerFunction at checked
  cases eq : containerFunctionReports adts plans fns fn with
  | none => simp [eq] at checked
  | some reports =>
    refine ⟨reports, rfl, ?_⟩
    intro report _ generation initial history seen actions trace
    exact coreOwnershipTrace_simulates trace initial history seen

/-! ## Compact frame layout

Logical Cell locations remain the source addresses. The native layout maps
each one to a payload in the frame and an eight-byte prefix used by release.
Padding and payload width may vary across fields (for example for SIMD).
Only the payload contributes GC roots. -/

structure PackedCellSlot where
  location : Loc
  flagOffset : Nat
  payloadOffset : Nat
  payloadBytes : Nat
  deriving DecidableEq

inductive FrameWord where
  | flag (release : Bool)
  | payload (value : Expr)

abbrev PackedFrame := Nat → Option FrameWord

structure PackedCellLayout (slots : List PackedCellSlot) : Prop where
  nodup : slots.Nodup
  prefixAligned : ∀ slot ∈ slots, slot.flagOffset % 8 = 0 ∧
    slot.flagOffset + 8 = slot.payloadOffset ∧ 0 < slot.payloadBytes
  separate : ∀ l ∈ slots, ∀ r ∈ slots, l ≠ r →
    l.location ≠ r.location ∧
    (l.payloadOffset + l.payloadBytes ≤ r.flagOffset ∨
      r.payloadOffset + r.payloadBytes ≤ l.flagOffset)

def packedCellRead (frame : PackedFrame) (slot : PackedCellSlot) : Option Expr :=
  match frame slot.payloadOffset with
  | some (.payload value) => some value
  | _ => none

def FrameRepresents (slots : List PackedCellSlot) (heap : Store) (frame : PackedFrame) : Prop :=
  ∀ slot ∈ slots, ∃ value release, heap[slot.location]? = some value ∧
    frame slot.flagOffset = some (.flag release) ∧ frame slot.payloadOffset = some (.payload value)

def heapCellRoots (slots : List PackedCellSlot) (heap : Store) : List Loc :=
  (slots.map (fun slot => (heap[slot.location]?).toList.flatMap exprLocs)).flatten

def packedCellRoots (slots : List PackedCellSlot) (frame : PackedFrame) : List Loc :=
  (slots.map (fun slot => (packedCellRead frame slot).toList.flatMap exprLocs)).flatten

theorem packedCellRoots_equivalent {slots heap frame} (related : FrameRepresents slots heap frame) :
    packedCellRoots slots frame = heapCellRoots slots heap := by
  unfold packedCellRoots heapCellRoots
  congr 1
  apply List.map_congr_left
  intro slot mem
  obtain ⟨value, release, loaded, flag, payload⟩ := related slot mem
  simp [packedCellRead, payload, loaded]

def packedCellWrite (frame : PackedFrame) (slot : PackedCellSlot) (value : Expr)
    (release : Bool) : PackedFrame :=
  fun offset =>
    if offset = slot.payloadOffset then some (.payload value)
    else if offset = slot.flagOffset then some (.flag release)
    else frame offset

/-- A native write at the mapped frame offsets simulates Core's independent
    heap Cell update. Other Cell locations and their flags are preserved by
    disjoint byte ranges. The resulting GC root lists agree. -/
theorem packedCellWritePreservesRoots {Δ Φ pool slots heap frame slot value}
    (layout : PackedCellLayout slots) (related : FrameRepresents slots heap frame)
    (selected : slot ∈ slots) (isValue : IsValue value) (release : Bool) :
    let heap' := heap.set slot.location value
    let frame' := packedCellWrite frame slot value release
    Step Δ Φ pool (.cellSet (.loc slot.location) value) heap (.lit .unit) heap' .none ∧
      FrameRepresents slots heap' frame' ∧
      packedCellRoots slots frame' = heapCellRoots slots heap' := by
  obtain ⟨previous, _, readPrevious, _, _⟩ := related slot selected
  have ⟨inBounds, _⟩ := List.getElem?_eq_some_iff.mp readPrevious
  have ⟨_, prefixEq, width⟩ := layout.prefixAligned slot selected
  dsimp only
  refine ⟨.cellSetVal inBounds isValue, ?_⟩
  have preserved : FrameRepresents slots (heap.set slot.location value)
      (packedCellWrite frame slot value release) := by
    intro other member
    by_cases eq : other = slot
    · subst other
      have unaliased : slot.flagOffset ≠ slot.payloadOffset := by omega
      exact ⟨value, release, List.getElem?_set_self inBounds,
        by simp [packedCellWrite, unaliased], by simp [packedCellWrite]⟩
    · obtain ⟨loc, ranges⟩ := layout.separate other member slot selected eq
      obtain ⟨_, otherPrefix, otherWidth⟩ := layout.prefixAligned other member
      have noFF : other.flagOffset ≠ slot.flagOffset := by omega
      have noFP : other.flagOffset ≠ slot.payloadOffset := by omega
      have noPF : other.payloadOffset ≠ slot.flagOffset := by omega
      have noPP : other.payloadOffset ≠ slot.payloadOffset := by omega
      obtain ⟨prior, mark, loaded, flag, payload⟩ := related other member
      exact ⟨prior, mark, by rw [List.getElem?_set_ne loc.symm, loaded],
        by simp [packedCellWrite, noFF, noFP, flag],
        by simp [packedCellWrite, noPF, noPP, payload]⟩
  exact ⟨preserved, packedCellRoots_equivalent preserved⟩

private theorem matchPats_bindCell {pats : List Pat} {values : List Expr} {bindings : List (Ident × Expr)}
    {index : Nat} {x : Ident} {value : Expr}
    (matched : matchPats pats values = some bindings)
    (named : pats[index]? = some (.var x)) (atIndex : values[index]? = some value) :
    (x, value) ∈ bindings := by
  induction pats generalizing values bindings index with
  | nil => simp at named
  | cons head rest ih =>
    cases values with
    | nil => simp at atIndex
    | cons v vs =>
      cases index with
      | zero =>
        simp at named atIndex
        subst head v
        cases tail : matchPats rest vs with
        | none => simp [matchPats, matchPat, tail] at matched
        | some tailBindings =>
          simp [matchPats, matchPat, tail] at matched
          simp [← matched]
      | succ i =>
        cases first : matchPat head v with
        | none => simp [matchPats, first] at matched
        | some headBindings =>
          cases tail : matchPats rest vs with
          | none => simp [matchPats, first, tail] at matched
          | some tailBindings =>
            simp [matchPats, first, tail] at matched
            rw [← matched]
            exact List.mem_append_right _ (ih tail named atIndex)

private theorem matchVariablePats {pats : List Pat} {values : List Expr}
    (simple : pats.all (fun | .wild | .var _ => true | _ => false) = true)
    (sameWidth : pats.length = values.length) :
    ∃ bindings, matchPats pats values = some bindings := by
  induction pats generalizing values with
  | nil =>
    cases values with
    | nil => exact ⟨[], rfl⟩
    | cons => simp at sameWidth
  | cons p rest ih =>
    cases values with
    | nil => simp at sameWidth
    | cons v vs =>
      simp only [List.all_cons, Bool.and_eq_true] at simple
      have ⟨bindings, eq⟩ := ih (values := vs) simple.2 (by simpa using sameWidth)
      cases p <;> simp_all [matchPats, matchPat]

/-- A checked constructor projection binds the same logical Cell as Core's
    match reduction. Reading that location through the packed layout yields
    the source heap payload. A wildcard leaves the other bindings intact. -/
theorem checkedProjectionReadsPackedCell {Δ Φ pool owner pats names buffer body} {index : Nat}
    {x slots slot heap frame}
    (valid : ownerProjection owner (.ctor owner.adt owner.tag pats) = some (names, buffer))
    (sameWidth : pats.length = slots.length)
    (named : pats[index]? = some (Pat.var x)) (inSlot : slots[index]? = some slot)
    (related : FrameRepresents slots heap frame) :
    let record := Expr.makeData owner.adt owner.tag (slots.map (.loc ∘ PackedCellSlot.location))
    ∃ bindings value,
      (x, .loc slot.location) ∈ bindings ∧
      Step Δ Φ pool (.match_ record [(.ctor owner.adt owner.tag pats, body)]) heap
        (substMany bindings body) heap .none ∧
      Step Δ Φ pool (.cellGet (.loc slot.location)) heap value heap .none ∧
      packedCellRead frame slot = some value := by
  have simple : pats.all (fun | .wild | .var _ => true | _ => false) = true := by
    simp only [ownerProjection, BEq.rfl, Bool.true_and] at valid
    split at valid
    · assumption
    · contradiction
  let values := slots.map (Expr.loc ∘ PackedCellSlot.location)
  obtain ⟨bindings, matched⟩ := matchVariablePats (values := values) simple (by simpa [values] using sameWidth)
  have atIndex : values[index]? = some (Expr.loc slot.location) := by simp [values, inSlot, Function.comp_def]
  have recordValue : IsValue (.makeData owner.adt owner.tag values) := by
    apply IsValue.makeData
    intro v mem
    obtain ⟨s, _, eq⟩ := List.mem_map.mp mem
    subst v
    exact .loc s.location
  obtain ⟨value, _, loaded, _, payload⟩ := related slot (List.mem_of_getElem? inSlot)
  exact ⟨bindings, value, matchPats_bindCell matched named atIndex,
    .matchHit recordValue (by simpa [matchPat, values] using matched), .cellGetVal loaded,
    by simp [packedCellRead, payload]⟩

end CoreGeisha
