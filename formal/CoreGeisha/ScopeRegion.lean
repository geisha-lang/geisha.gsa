import CoreGeisha.ScopeAlloc

namespace CoreGeisha

inductive RegionCertificate where
  | scope (fn binding family : Ident)
  | callee (fn family : Ident)
  deriving Repr

private def scalarField : Ty → Bool
  | .void | .int | .int64 | .float | .float32 | .char | .bool => true
  | _ => false

private def closedField (family : Ident) (field : Ty) : Bool :=
  field == .adt family || scalarField field

/-- Each payload is NoScan modulo edges confined to a single region. -/
def closedRegionFamily (adts : List AdtDef) (family : Ident) : Bool :=
  match adts.find? (·.name == family) with
  | some defn =>
    defn.variants.any (fun variant => variant.fields.contains (.adt family)) &&
    defn.variants.all (fun variant =>
      variant.fields.length ≤ 16 && variant.fields.all (closedField family))
  | none => false

inductive RegionValue where
  | ordinary
  | regional (family : Ident)
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

abbrev RegionBindings := List (Ident × RegionValue)

private def typeProvenance (family : Ident) (ty : Ty) : RegionValue :=
  if ty == .adt family then .regional family else .ordinary

private def regionFields (adts : List AdtDef) (family : Ident) (tag : Nat) : Option (List Ty) := do
  let defn ← adts.find? (·.name == family)
  let variant ← defn.variants.find? (·.tag == tag)
  return variant.fields

structure RegionInput where
  adts : List AdtDef
  functions : List FunDef
  scopes : List (Ident × Ident)
  callees : List (Ident × Ident)
  declarations : List Ident

private def binder (input : RegionInput) (name : Ident) (value : RegionValue) : Bool :=
  match value with
  | .ordinary => true
  | .regional _ => input.declarations.count name == 1

mutual
private def regionPattern (input : RegionInput) (value : RegionValue) (pat : Pat) :
    Option RegionBindings :=
    match value, pat with
    | .ordinary, _ => some ((patBoundNames pat).map (fun x => (x, .ordinary)))
    | .regional _, .wild => some []
    | .regional family, .var name =>
      if binder input name value then some [(name, .regional family)] else none
    | .regional family, .ctor adt tag children => do
      if adt != family then none else
        let fields ← regionFields input.adts adt tag
        regionPatternList input (fields.map (typeProvenance family)) children
    | _, _ => none
termination_by sizeOf pat

private def regionPatternList (input : RegionInput) :
    List RegionValue → List Pat → Option RegionBindings
  | [], [] => some []
  | value :: values, pat :: pats => do
    let here ← regionPattern input value pat
    let rest ← regionPatternList input values pats
    return here ++ rest
  | _, _ => none
termination_by _ pats => sizeOf pats
end

private def environmentValue (env : RegionBindings) (name : Ident) : RegionValue :=
  (env.lookup name).getD .ordinary

private def capturesRegion (env : RegionBindings) (names : List Ident) : Bool :=
  names.any (fun x => environmentValue env x != .ordinary)

private def ordinaryValues (values : List RegionValue) : Bool :=
  values.all (· == .ordinary)

private def regionCallResult (input : RegionInput) (active : List Ident) (fn : Ident)
    (values : List RegionValue) : Option RegionValue :=
  match input.callees.lookup fn with
  | none => if ordinaryValues values then some .ordinary else none
  | some family => do
    let callee ← input.functions.find? (·.name == fn)
    if active.contains family && callee.params.map (typeProvenance family ∘ Prod.snd) == values then
      some (typeProvenance family callee.retTy)
    else none

mutual
/-- Validate the descriptor against the dumped Core, deriving provenance
    from the actual expression rather than from compiler-declared aliases. -/
def inferRegion (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (expr : Expr) : Option RegionValue :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match expr with
    | .var x => some (environmentValue env x)
    | .let_ x init body => do
      match input.scopes.lookup x with
      | some family =>
        if active.contains family then none else
          let inside := family :: active
          let allocated ← inferRegion n input inside env init
          if allocated != .regional family || !binder input x allocated then none else
            let result ← inferRegion n input inside ((x, allocated) :: env) body
            if result == .regional family then none else some result
      | none =>
        let value ← inferRegion n input active env init
        if binder input x value then inferRegion n input active ((x, value) :: env) body else none
    | .makeData adt tag fields => do
      let values ← inferRegionArgs n input active env fields
      if active.contains adt then
        let types ← regionFields input.adts adt tag
        if types.map (typeProvenance adt) == values then some (.regional adt) else none
      else if ordinaryValues values then some .ordinary else none
    | .applyDir fn args => do
      let values ← inferRegionArgs n input active env args
      regionCallResult input active fn values
    | .apply callee args => do
      let values ← inferRegionArgs n input active env (callee :: args)
      if ordinaryValues values then some .ordinary else none
    | .match_ scrutinee arms => do
      let value ← inferRegion n input active env scrutinee
      inferRegionArms n input active env value arms
    | .if_ cond yes no => do
      let test ← inferRegion n input active env cond
      let left ← inferRegion n input active env yes
      let right ← inferRegion n input active env no
      if test == .ordinary && left == right then some left else none
    | .block items => inferRegionBlock n input active env items
    | .lam _ _ _ body =>
      if capturesRegion env (freeVars expr) then none else do
        let result ← inferRegion n { input with scopes := [] } [] [] body
        if result == .ordinary then some .ordinary else none
    | .getTag e => (inferRegion n input active env e).map (fun _ => .ordinary)
    | .tuple items | .concPrim _ items => do
      let values ← inferRegionArgs n input active env items
      if ordinaryValues values then some .ordinary else none
    | .cellSet a b | .bin _ a b | .while_ a b => do
      let left ← inferRegion n input active env a
      let right ← inferRegion n input active env b
      if left == .ordinary && right == .ordinary then some .ordinary else none
    | .cellGet e | .cellNew e | .un _ e | .spawn e | .await e => do
      let value ← inferRegion n input active env e
      if value == .ordinary then some .ordinary else none
    | _ => some .ordinary

def inferRegionArgs (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (args : List Expr) : Option (List RegionValue) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match args with
    | [] => some []
    | e :: rest => do
      let first ← inferRegion n input active env e
      let later ← inferRegionArgs n input active env rest
      return first :: later

def inferRegionArms (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (value : RegionValue) (arms : List (Pat × Expr)) : Option RegionValue :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match arms with
    | [] => some .ordinary
    | (pat, body) :: rest => do
      let projected ← regionPattern input value pat
      let result ← inferRegion n input active (projected ++ env) body
      match rest with
      | [] => some result
      | _ =>
        let others ← inferRegionArms n input active env value rest
        if result == others then some result else none

def inferRegionBlock (fuel : Nat) (input : RegionInput) (active : List Ident)
    (env : RegionBindings) (items : List Expr) : Option RegionValue :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match items with
    | [] => some .ordinary
    | [e] => inferRegion n input active env e
    | e :: rest => do
      let first ← inferRegion n input active env e
      if first == .ordinary then inferRegionBlock n input active env rest else none
end

mutual
private def regionDeclarations : Expr → List (Ident × Bool)
  | .let_ name init body => (name, true) :: regionDeclarations init ++ regionDeclarations body
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es => regionListDeclarations es
  | .apply fn es => regionDeclarations fn ++ regionListDeclarations es
  | .bin _ l r | .while_ l r | .cellSet l r => regionDeclarations l ++ regionDeclarations r
  | .if_ c t e => regionDeclarations c ++ regionDeclarations t ++ regionDeclarations e
  | .match_ x arms => regionDeclarations x ++ regionArmDeclarations arms
  | .un _ e | .cellGet e | .cellNew e | .getTag e | .spawn e | .await e => regionDeclarations e
  | _ => []

private def regionListDeclarations : List Expr → List (Ident × Bool)
  | [] => []
  | e :: es => regionDeclarations e ++ regionListDeclarations es

private def regionArmDeclarations : List (Pat × Expr) → List (Ident × Bool)
  | [] => []
  | (pat, e) :: rest => (patBoundNames pat).map (fun name => (name, false)) ++ regionDeclarations e ++ regionArmDeclarations rest
end

mutual
private def regionWeight : Expr → Nat
  | .let_ _ a b | .bin _ a b | .while_ a b | .cellSet a b => 1 + regionWeight a + regionWeight b
  | .if_ c t e => 1 + regionWeight c + regionWeight t + regionWeight e
  | .tuple es | .block es | .makeData _ _ es | .applyDir _ es | .concPrim _ es =>
    1 + regionListWeight es
  | .apply fn args => 1 + regionWeight fn + regionListWeight args
  | .match_ e arms => 1 + regionWeight e + regionArmWeight arms
  | .lam _ _ _ e | .cellNew e | .cellGet e | .getTag e | .un _ e | .spawn e | .await e =>
    1 + regionWeight e
  | _ => 1

private def regionListWeight : List Expr → Nat
  | [] => 1
  | e :: es => 1 + regionWeight e + regionListWeight es

private def regionArmWeight : List (Pat × Expr) → Nat
  | [] => 1
  | (_, e) :: es => 1 + regionWeight e + regionArmWeight es
end

def regionFuel (expr : Expr) : Nat := regionWeight expr * 4 + 1

theorem checkedRegionScope_does_not_escape {fuel input active env label init body family value}
    (declared : input.scopes.lookup label = some family)
    (checked : inferRegion (fuel + 1) input active env (.let_ label init body) = some value) :
    value ≠ .regional family := by
  simp only [inferRegion, declared] at checked
  split at checked
  · contradiction
  · cases alloc : inferRegion fuel input (family :: active) env init with
    | none => simp [alloc] at checked
    | some allocated =>
      simp only [alloc, Bind.bind, Option.bind] at checked
      split at checked
      · contradiction
      · cases result : inferRegion fuel input (family :: active) ((label, allocated) :: env) body with
        | none => simp [result] at checked
        | some output =>
          by_cases escape : output = .regional family
          · simp [result, escape] at checked
          · have equal : output = value := by simpa [result, escape] using checked
            simpa only [← equal] using escape

private def mainAfterGlobals (input : RegionInput) : Expr → Option Expr
  | .let_ name init body =>
    if name.startsWith "__glob$" then
      if inferRegion (regionWeight init * 4 + 1) { input with scopes := [] } [] [] init == some .ordinary
      then mainAfterGlobals input body else none
    else some (.let_ name init body)
  | e => some e

def checkRegionFunction (adts : List AdtDef) (fns : List FunDef) (scopes : List (Ident × Ident))
    (callees : List (Ident × Ident)) (fn : FunDef) : Bool := ((do
  let original := fn.body
  let base : RegionInput := ⟨adts, fns, scopes, callees, []⟩
  let body ← if fn.name == "main" then mainAfterGlobals base original else some original
  let bindings := regionDeclarations body
  let declarations := fn.params.map Prod.fst ++ bindings.map Prod.fst
  let input := { base with declarations }
  let family := callees.lookup fn.name
  let initial := fn.params.map fun (name, ty) =>
    (name, (family.map fun region => typeProvenance region ty).getD .ordinary)
  let expected := (family.map fun region => typeProvenance region fn.retTy).getD .ordinary
  if !scopes.all (fun (label, _) => declarations.count label == 1 &&
      bindings.contains (label, true))
      || !initial.all (fun (name, value) => binder input name value) then none
  else if family.isSome && (!scopes.isEmpty || (ordinaryValues (initial.map Prod.snd) && expected == .ordinary))
    then none
  else
    let actual ← inferRegion (regionWeight body * 4 + 1) input family.toList initial body
    if actual == expected then some () else none) : Option Unit).isSome

def checkRegionPlans (adts : List AdtDef) (fns : List FunDef)
    (certificates : List RegionCertificate) : Except String Unit := do
  let callees := certificates.filterMap fun
    | .callee fn family => some (fn, family)
    | _ => none
  let scopes := certificates.filterMap fun
    | .scope fn x family => some (fn, x, family)
    | _ => none
  for fn in fns do
    if fn.name.startsWith "$gs$region$" && (callees.lookup fn.name).isNone then
      throw s!"missing Out-Region certificate for '{fn.name}'"
  if certificates.isEmpty then return ()
  if !noDupIdents (callees.map Prod.fst)
      || (scopes.map fun (fn, x, _) => (fn, x)).eraseDups.length != scopes.length then
    throw "duplicate region certificate"
  for certificate in certificates do
    let (name, family) := match certificate with
      | .scope fn _ adt | .callee fn adt => (fn, adt)
    if (match certificate with | .callee _ _ => !name.startsWith "$gs$region$" | _ => false) then
      throw s!"invalid Out-Region entry name '{name}'"
    if !fns.any (·.name == name) then throw s!"unknown region function '{name}'"
    if !closedRegionFamily adts family then throw s!"ineligible NoScan region family '{family}'"
  for fn in fns do
    let locals := scopes.filterMap fun (name, x, family) =>
      if name == fn.name then some (x, family) else none
    if !checkRegionFunction adts fns locals callees fn then
      throw s!"invalid region ownership in '{fn.name}'"

end CoreGeisha
