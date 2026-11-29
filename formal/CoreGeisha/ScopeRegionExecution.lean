import CoreGeisha.ScopeRegion
import CoreGeisha.ContainerExecution

namespace CoreGeisha

/-! The value-returning Core projection for implicit regions. Ordinary Core
    computations use the same host and ordinary store in both placements.
    The heap placement keeps retired allocations, the region placement drops
    them. Only active region handles can be supplied to a Core operation. -/

inductive RegionOperand where
  | ordinary (value : Expr)
  | address (handle slot : Nat)
  | nullary (family : Ident) (tag : Nat)
  deriving Repr

structure RegionNode where
  family : Ident
  tag : Nat
  fields : List RegionOperand
  deriving Repr

structure RegionFrame where
  handle : Nat
  nodes : List RegionNode := []
  deriving Repr

structure RegionLive (σ : Type) where
  ordinary : σ
  nextHandle : Nat := 0
  frames : List RegionFrame := []

abbrev RegionHandles := List (Ident × Nat)
abbrev RegionEnv := List (Ident × RegionOperand)

def regionEnter (state : RegionLive σ) : RegionLive σ :=
  { state with
    nextHandle := state.nextHandle + 1
    frames := ⟨state.nextHandle, []⟩ :: state.frames }

def regionRead (state : RegionLive σ) (handle slot : Nat) : Option RegionNode := do
  let frame ← state.frames.find? (·.handle == handle)
  frame.nodes[slot]?

private def appendRegionNode (handle : Nat) (node : RegionNode) : List RegionFrame → List RegionFrame
  | [] => []
  | frame :: rest =>
    if frame.handle == handle then { frame with nodes := frame.nodes ++ [node] } :: rest
    else frame :: appendRegionNode handle node rest

def regionAllocate (state : RegionLive σ) (handle : Nat) (node : RegionNode) :
    Option (RegionOperand × RegionLive σ) := do
  let frame ← state.frames.find? (·.handle == handle)
  return (.address handle frame.nodes.length,
    { state with frames := appendRegionNode handle node state.frames })

def regionLeave (state : RegionLive σ) (handle : Nat) : RegionLive σ :=
  { state with frames := state.frames.filter (·.handle != handle) }

private theorem liveAfterLeaving {state : RegionLive σ} {handle : Nat} :
    (regionLeave state handle).frames.find? (·.handle == handle) = none := by
  apply List.find?_eq_none.mpr
  intro frame member
  simpa using (List.mem_filter.mp member).2

theorem regionLeave_invalidates (state : RegionLive σ) (handle slot : Nat) :
    regionRead (regionLeave state handle) handle slot = none := by
  simp [regionRead, liveAfterLeaving]

private theorem appendRegionNode_find {frames : List RegionFrame} {handle : Nat} {frame : RegionFrame}
    (found : frames.find? (·.handle == handle) = some frame) (node : RegionNode) :
    (appendRegionNode handle node frames).find? (·.handle == handle) =
      some { frame with nodes := frame.nodes ++ [node] } := by
  induction frames with
  | nil => simp at found
  | cons first rest ih =>
    by_cases eq : first.handle = handle
    · simp [eq] at found
      subst frame
      simp [appendRegionNode, eq]
    · simp [eq] at found
      simp [appendRegionNode, eq, ih found]

/-- Allocation makes the freshly returned slot readable in the same handle. -/
theorem regionAllocate_read (state next : RegionLive σ) (handle slot : Nat) (node : RegionNode)
    (allocated : regionAllocate state handle node = some (.address handle slot, next)) :
    regionRead next handle slot = some node := by
  unfold regionAllocate at allocated
  cases found : state.frames.find? (·.handle == handle) with
  | none => simp [found] at allocated
  | some frame =>
    simp [found] at allocated
    obtain ⟨length, rfl⟩ := allocated
    simp [regionRead, appendRegionNode_find found, ← length]

inductive RegionCode where
  | atom (expr : Expr)
  | readVar (name : Ident)
  | args (items : List RegionCode)
  | seq (first rest : RegionCode)
  | bind (name : Ident) (init body : RegionCode)
  | scope (family : Ident) (body : RegionCode)
  | constructor (family : Ident) (tag : Nat) (args : RegionCode)
  | ordinary (operator : OwnershipOperator) (args : RegionCode)
  | tag (e : RegionCode)
  | branch (condition yes no : RegionCode)
  | match_ (scrutinee : RegionCode) (arms : List (Pat × RegionCode))
  | loop (test body : RegionCode)
  | out (callee family : Ident) (args : RegionCode)
  | trap (fault : Trap)
  deriving Inhabited

-- All child values are evaluated by their own node. The host only sees
-- atoms, or operators reconstructed with already evaluated arguments.
abbrev RegionHost (σ : Type) := σ → List (Ident × Expr) → Expr → Except Trap (Expr × σ)
abbrev RegionCallees := Ident → Option (List Ident × RegionCode)

inductive RegionResult where
  | values (items : List RegionOperand)
  | trap (fault : Trap)
  deriving Repr

private def ordinaryOperands (items : List RegionOperand) : Option (List Expr) :=
  items.mapM fun | .ordinary value => some value | _ => none

private def ordinaryEnv (env : RegionEnv) : List (Ident × Expr) :=
  env.filterMap fun | (name, .ordinary x) => some (name, x) | _ => none

private def finishHost (host : RegionHost σ) (env : RegionEnv) (state : RegionLive σ) (expr : Expr) :
    RegionResult × RegionLive σ :=
  match host state.ordinary (ordinaryEnv env) expr with
  | .ok (value, ordinary) => (.values [.ordinary value], { state with ordinary })
  | .error fault => (.trap fault, state)

private def resident (state : RegionLive σ) (operand : RegionOperand) : Option RegionNode :=
  match operand with
  | .address handle slot => regionRead state handle slot
  | .nullary adt tag => some ⟨adt, tag, []⟩
  | .ordinary (.makeData adt tag fields) => some ⟨adt, tag, fields.map .ordinary⟩
  | _ => none

mutual
private def matchRegion (fuel : Nat) (state : RegionLive σ) (pat : Pat) (value : RegionOperand) :
    Option RegionEnv :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match pat with
    | .var name => some [(name, value)]
    | .wild => some []
    | _ =>
      match value, pat with
      | .ordinary e, _ =>
        (matchPat pat e).map (fun bindings => bindings.map fun (name, v) => (name, .ordinary v))
      | _, .ctor family tag children => do
        let node ← resident state value
        if node.family == family && node.tag == tag then matchRegionFields n state children node.fields
        else none
      | _, _ => none

private def matchRegionFields (fuel : Nat) (state : RegionLive σ) (pats : List Pat)
    (values : List RegionOperand) : Option RegionEnv :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match pats, values with
    | [], [] => some []
    | pat :: ps, value :: vs => do
      let here ← matchRegion n state pat value
      let rest ← matchRegionFields n state ps vs
      return here ++ rest
    | _, _ => none
end

private def chooseRegionArm (fuel : Nat) (state : RegionLive σ) (value : RegionOperand) :
    List (Pat × RegionCode) → Option (RegionEnv × RegionCode)
  | [] => none
  | (pat, body) :: rest =>
    match matchRegion fuel state pat value with
    | some bindings => some (bindings, body)
    | none => chooseRegionArm fuel state value rest

private def refersTo (handle : Nat) : RegionOperand → Bool
  | .address id _ => id == handle
  | .ordinary _ | .nullary _ _ => false

private def scopeResult (handle : Nat) (result : RegionResult) : RegionResult :=
  match result with
  | .values items => if items.any (refersTo handle) then .trap .hostTrap else result
  | .trap _ => result

private def regionFirstOperand : RegionCode → Option RegionCode
  | .seq e _ | .bind _ e _ | .args (e :: _) | .constructor _ _ e | .ordinary _ e
  | .tag e | .branch e _ _ | .match_ e _ | .loop e _ | .out _ _ e => some e
  | _ => none

def closedRegionOperands (family : Ident) (handle : Nat) (fields : List RegionOperand) : Prop :=
  ∀ field ∈ fields,
    match field with
    | .ordinary (.lit (.str _)) => False
    | .ordinary (.lit _) => True
    | .ordinary _ => False
    | .nullary name _ => name = family
    | .address pointer _ => pointer = handle

/-- A finite, value-returning execution. Retained heap frames appear only
    at lexical exit; they are unreachable by later Core instructions.
    Borrowed calls carry the same active region handle into the callee. -/
inductive ExecuteRegion (host : RegionHost σ) (callees : RegionCallees) (heap : Bool) :
    RegionHandles → RegionEnv → RegionCode → RegionLive σ → RegionLive σ →
    RegionResult → List RegionFrame → Prop where
  | atom :
      ExecuteRegion host callees heap handles env (.atom e) state (finishHost host env state e).2
        (finishHost host env state e).1 []
  | readVar :
      env.lookup name = some value →
      ExecuteRegion host callees heap handles env (.readVar name) state state (.values [value]) []
  | argsNil :
      ExecuteRegion host callees heap handles env (.args []) state state (.values []) []
  | argsCons :
      ExecuteRegion host callees heap handles env first start mid (.values [value]) a →
      ExecuteRegion host callees heap handles env (.args rest) mid finish (.values values) b →
      ExecuteRegion host callees heap handles env (.args (first :: rest)) start finish
        (.values (value :: values)) (a ++ b)
  | seq :
      ExecuteRegion host callees heap handles env first start mid (.values [value]) a →
      ExecuteRegion host callees heap handles env rest mid finish result b →
      ExecuteRegion host callees heap handles env (.seq first rest) start finish result (a ++ b)
  | bind :
      ExecuteRegion host callees heap handles env init start mid (.values [value]) a →
      ExecuteRegion host callees heap handles ((name, value) :: env) body mid finish result b →
      ExecuteRegion host callees heap handles env (.bind name init body) start finish result (a ++ b)
  | scope :
      ExecuteRegion host callees heap ((family, start.nextHandle) :: handles) env body
        (regionEnter start) finish result history →
      ExecuteRegion host callees heap handles env (.scope family body) start
        (regionLeave finish start.nextHandle) (scopeResult start.nextHandle result)
        (if heap then history ++ finish.frames.filter (·.handle == start.nextHandle) else history)
  | allocate :
      ExecuteRegion host callees heap handles env args start mid (.values fields) history →
      handles.lookup family = some handle →
      fields ≠ [] →
      closedRegionOperands family handle fields →
      regionAllocate mid handle ⟨family, tag, fields⟩ = some (ref, finish) →
      ExecuteRegion host callees heap handles env (.constructor family tag args) start finish
        (.values [ref]) history
  | nullary :
      ExecuteRegion host callees heap handles env args start finish (.values []) history →
      handles.lookup family = some handle →
      ExecuteRegion host callees heap handles env (.constructor family tag args) start finish
        (.values [.nullary family tag]) history
  | ordinaryConstructor :
      ExecuteRegion host callees heap handles env args start finish (.values fields) history →
      handles.lookup family = none →
      ordinaryOperands fields = some actual →
      ExecuteRegion host callees heap handles env (.constructor family tag args) start finish
        (.values [.ordinary (.makeData family tag actual)]) history
  | ordinary :
      ExecuteRegion host callees heap handles env args start mid (.values values) history →
      ordinaryOperands values = some actual →
      operator.expression actual = some ready →
      ExecuteRegion host callees heap handles env (.ordinary operator args) start
        (finishHost host [] mid ready).2 (finishHost host [] mid ready).1 history
  | tag :
      ExecuteRegion host callees heap handles env expr start finish (.values [value]) history →
      resident finish value = some node →
      ExecuteRegion host callees heap handles env (.tag expr) start finish
        (.values [.ordinary (.lit (.int (Int32.ofNat node.tag)))]) history
  | yes :
      ExecuteRegion host callees heap handles env test start mid (.values [.ordinary (.lit (.bool true))]) a →
      ExecuteRegion host callees heap handles env yes mid finish result b →
      ExecuteRegion host callees heap handles env (.branch test yes no) start finish result (a ++ b)
  | no :
      ExecuteRegion host callees heap handles env test start mid (.values [.ordinary (.lit (.bool false))]) a →
      ExecuteRegion host callees heap handles env no mid finish result b →
      ExecuteRegion host callees heap handles env (.branch test yes no) start finish result (a ++ b)
  | match_ :
      ExecuteRegion host callees heap handles env scrutinee start mid (.values [value]) a →
      chooseRegionArm fuel mid value arms = some (bindings, arm) →
      ExecuteRegion host callees heap handles (bindings ++ env) arm mid finish result b →
      ExecuteRegion host callees heap handles env (.match_ scrutinee arms) start finish result (a ++ b)
  | loopDone :
      ExecuteRegion host callees heap handles env test start finish (.values [.ordinary (.lit (.bool false))]) a →
      ExecuteRegion host callees heap handles env (.loop test body) start finish
        (.values [.ordinary (.lit .unit)]) a
  | loopMore :
      ExecuteRegion host callees heap handles env test start checked (.values [.ordinary (.lit (.bool true))]) a →
      ExecuteRegion host callees heap handles env body checked iteration (.values [unused]) b →
      ExecuteRegion host callees heap handles env (.loop test body) iteration finish result c →
      ExecuteRegion host callees heap handles env (.loop test body) start finish result (a ++ b ++ c)
  | loopTrap :
      ExecuteRegion host callees heap handles env test start checked (.values [.ordinary (.lit (.bool true))]) a →
      ExecuteRegion host callees heap handles env body checked finish (.trap fault) b →
      ExecuteRegion host callees heap handles env (.loop test body) start finish (.trap fault) (a ++ b)
  | out :
      ExecuteRegion host callees heap handles env args start mid (.values values) a →
      callees fn = some (params, body) →
      params.length = values.length →
      handles.lookup family = some handle →
      ExecuteRegion host callees heap [(family, handle)] (params.zip values) body mid finish result b →
      ExecuteRegion host callees heap handles env (.out fn family args) start finish result (a ++ b)
  | trap :
      ExecuteRegion host callees heap handles env (.trap fault) state state (.trap fault) []

  | trapFirst :
      regionFirstOperand code = some operand →
      ExecuteRegion host callees heap handles env operand start finish (.trap fault) history →
      ExecuteRegion host callees heap handles env code start finish (.trap fault) history
  | argsTrapRest :
      ExecuteRegion host callees heap handles env first start mid (.values [value]) a →
      ExecuteRegion host callees heap handles env (.args rest) mid finish (.trap fault) b →
      ExecuteRegion host callees heap handles env (.args (first :: rest)) start finish (.trap fault) (a ++ b)

/-- Both placements execute the same branches, pass the same Out-Region
    handle and return the same ordinary store and value. The induction
    reconstructs the retirement history for the other placement. -/
theorem executeRegion_simulates {σ : Type} {host : RegionHost σ} {callees heap handles env code
    start finish result retired}
    (execution : ExecuteRegion host callees heap handles env code start finish result retired)
    (placement : Bool) :
    ∃ history, ExecuteRegion host callees placement handles env code start finish result history := by
  induction execution with
  | atom => exact ⟨[], .atom⟩
  | readVar found => exact ⟨[], .readVar found⟩
  | argsNil => exact ⟨[], .argsNil⟩
  | argsCons _ _ ih1 ih2 =>
    obtain ⟨a, first⟩ := ih1
    obtain ⟨b, rest⟩ := ih2
    exact ⟨a ++ b, .argsCons first rest⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨a, first⟩ := ih1
    obtain ⟨b, rest⟩ := ih2
    exact ⟨a ++ b, .seq first rest⟩
  | bind _ _ ih1 ih2 =>
    obtain ⟨a, init⟩ := ih1
    obtain ⟨b, body⟩ := ih2
    exact ⟨a ++ b, .bind init body⟩
  | scope _ ih =>
    obtain ⟨_, body⟩ := ih
    exact ⟨_, .scope body⟩
  | allocate _ handle fields closed allocated ih =>
    obtain ⟨history, args⟩ := ih
    exact ⟨history, .allocate args handle fields closed allocated⟩
  | nullary _ handle ih =>
    obtain ⟨history, args⟩ := ih
    exact ⟨history, .nullary args handle⟩
  | ordinaryConstructor _ none ordinary ih =>
    obtain ⟨history, args⟩ := ih
    exact ⟨history, .ordinaryConstructor args none ordinary⟩
  | ordinary _ ordinary ready ih =>
    obtain ⟨history, args⟩ := ih
    exact ⟨history, .ordinary args ordinary ready⟩
  | tag _ found ih =>
    obtain ⟨history, read⟩ := ih
    exact ⟨history, .tag read found⟩
  | yes _ _ ih1 ih2 =>
    obtain ⟨a, test⟩ := ih1
    obtain ⟨b, branch⟩ := ih2
    exact ⟨a ++ b, .yes test branch⟩
  | no _ _ ih1 ih2 =>
    obtain ⟨a, test⟩ := ih1
    obtain ⟨b, branch⟩ := ih2
    exact ⟨a ++ b, .no test branch⟩
  | match_ _ chosen _ ih1 ih2 =>
    obtain ⟨a, scrutinee⟩ := ih1
    obtain ⟨b, body⟩ := ih2
    exact ⟨a ++ b, .match_ scrutinee chosen body⟩
  | loopDone _ ih =>
    obtain ⟨history, test⟩ := ih
    exact ⟨history, .loopDone test⟩
  | loopMore _ _ _ ih1 ih2 ih3 =>
    obtain ⟨a, test⟩ := ih1
    obtain ⟨b, body⟩ := ih2
    obtain ⟨c, later⟩ := ih3
    exact ⟨a ++ b ++ c, .loopMore test body later⟩
  | loopTrap _ _ ih1 ih2 =>
    obtain ⟨a, test⟩ := ih1
    obtain ⟨b, body⟩ := ih2
    exact ⟨a ++ b, .loopTrap test body⟩
  | out _ callee arity handle _ ih1 ih2 =>
    obtain ⟨a, args⟩ := ih1
    obtain ⟨b, body⟩ := ih2
    exact ⟨a ++ b, .out args callee arity handle body⟩
  | trap => exact ⟨[], .trap⟩
  | trapFirst first _ ih =>
    obtain ⟨history, stopped⟩ := ih
    exact ⟨history, .trapFirst first stopped⟩
  | argsTrapRest _ _ ih1 ih2 =>
    obtain ⟨a, first⟩ := ih1
    obtain ⟨b, stopped⟩ := ih2
    exact ⟨a ++ b, .argsTrapRest first stopped⟩

theorem executeRegion_releasesFrames {σ : Type} {host : RegionHost σ} {callees heap handles env code
    start finish result retired}
    (execution : ExecuteRegion host callees heap handles env code start finish result retired) :
    heap = false → retired = [] := by
  induction execution <;> simp_all

/-- The NoScan model never embeds an ordinary heap location in a
    regional node. Edges represented by addresses use the same handle. -/
theorem closedRegionOperands_noHeapLocations {family : Ident} {handle : Nat}
    {fields : List RegionOperand} (closed : closedRegionOperands family handle fields)
    {expr : Expr} (member : .ordinary expr ∈ fields) : exprLocs expr = [] := by
  have accepted := closed (.ordinary expr) member
  cases expr <;> simp_all [exprLocs]

theorem closedRegionOperands_sameHandle {family : Ident} {handle : Nat}
    {fields : List RegionOperand} (closed : closedRegionOperands family handle fields)
    {pointer index : Nat} (member : .address pointer index ∈ fields) : pointer = handle :=
  closed (.address pointer index) member

theorem scopeResult_protects_handle {old result : RegionResult} {handle : Nat}
    (exited : scopeResult handle old = result) {slot : Nat} {values : List RegionOperand}
    (returned : result = .values values) : .address handle slot ∉ values := by
  cases old with
  | trap e => simp [returned, scopeResult] at exited
  | values items =>
    rw [returned] at exited
    by_cases bad : items.any (refersTo handle) = true
    · simp [scopeResult, bad] at exited
    · have equal : items = values := by simpa [scopeResult, bad] using exited
      subst values
      intro member
      exact bad (List.any_eq_true.mpr ⟨.address handle slot, member, by simp [refersTo]⟩)


mutual
def projectRegion (fuel : Nat) (scopes callees : List (Ident × Ident)) : Expr → Option RegionCode :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun expr =>
    let child := projectRegion n scopes callees
    let operation := fun op args => (projectRegionList n scopes callees args).map
      (fun items => .ordinary op (.args items))
    match expr with
    | .var name => some (.readVar name)
    | .let_ name init body => do
      let init ← child init
      let body ← child body
      let bind := RegionCode.bind name init body
      return (scopes.lookup name).map (fun family => .scope family bind) |>.getD bind
    | .makeData family tag args =>
      (projectRegionList n scopes callees args).map (fun items => .constructor family tag (.args items))
    | .applyDir callee args => do
      let args ← projectRegionList n scopes callees args
      return match callees.lookup callee with
        | some family => .out callee family (.args args)
        | none => .ordinary (.applyDir callee) (.args args)
    | .apply funExpr args => operation .apply (funExpr :: args)
    | .if_ cond yes no => do return .branch (← child cond) (← child yes) (← child no)
    | .while_ cond body => do return .loop (← child cond) (← child body)
    | .match_ scrutinee arms => do
      return .match_ (← child scrutinee) (← projectRegionArms n scopes callees arms)
    | .block items => projectRegionBlock n scopes callees items
    | .bin .and a b => do return .branch (← child a) (← child b) (.atom (.lit (.bool false)))
    | .bin .or a b => do return .branch (← child a) (.atom (.lit (.bool true))) (← child b)
    | .bin op a b => operation (.bin op) [a, b]
    | .un op e => operation (.un op) [e]
    | .getTag e => (child e).map .tag
    | .cellNew e => operation .cellNew [e]
    | .cellGet e => operation .cellGet [e]
    | .cellSet a b => operation .cellSet [a, b]
    | .tuple items => operation .tuple items
    | .spawn e => operation .spawn [e]
    | .await e => operation .await [e]
    | .concPrim op items => operation (.concPrim op) items
    | .trap fault => some (.trap fault)
    | _ => some (.atom expr)

def projectRegionList (fuel : Nat) (scopes callees : List (Ident × Ident)) :
    List Expr → Option (List RegionCode) :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun es => match es with
    | [] => some []
    | e :: rest => do
      return (← projectRegion n scopes callees e) :: (← projectRegionList n scopes callees rest)

def projectRegionBlock (fuel : Nat) (scopes callees : List (Ident × Ident)) :
    List Expr → Option RegionCode :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun es => match es with
    | [] => some (.atom (.lit .unit))
    | [e] => projectRegion n scopes callees e
    | e :: rest => do
      return .seq (← projectRegion n scopes callees e) (← projectRegionBlock n scopes callees rest)

def projectRegionArms (fuel : Nat) (scopes callees : List (Ident × Ident)) :
    List (Pat × Expr) → Option (List (Pat × RegionCode)) :=
  match fuel with
  | 0 => fun _ => none
  | n + 1 => fun es => match es with
    | [] => some []
    | (pat, e) :: rest => do
      return (pat, ← projectRegion n scopes callees e) :: (← projectRegionArms n scopes callees rest)
end

private def projectMainRegion (scopes callees : List (Ident × Ident)) : Expr → Option RegionCode
  | .let_ name init body =>
    if name.startsWith "__glob$" then do
      return .bind name (← projectRegion (regionFuel init) [] callees init)
        (← projectMainRegion scopes callees body)
    else projectRegion (regionFuel (.let_ name init body)) scopes callees (.let_ name init body)
  | e => projectRegion (regionFuel e) scopes callees e

def checkedRegionProjection (adts : List AdtDef) (fns : List FunDef)
    (scopes callees : List (Ident × Ident)) (fn : FunDef) : Option RegionCode :=
  if checkRegionFunction adts fns scopes callees fn then
    if fn.name == "main" then projectMainRegion scopes callees fn.body
    else projectRegion (regionFuel fn.body) scopes callees fn.body
  else none

def checkedRegionEntries (adts : List AdtDef) (fns : List FunDef)
    (callees : List (Ident × Ident)) : RegionCallees := fun name => do
  let _ ← callees.lookup name
  let fn ← fns.find? (·.name == name)
  let code ← checkedRegionProjection adts fns [] callees fn
  return (fn.params.map Prod.fst, code)

def ExecutesCheckedRegionFunction {σ : Type} (host : RegionHost σ)
    (adts : List AdtDef) (fns : List FunDef) (scopes callees : List (Ident × Ident))
    (fn : FunDef) (heap : Bool) (handles : RegionHandles) (env : RegionEnv)
    (start finish : RegionLive σ) (result : RegionResult) (history : List RegionFrame) : Prop :=
  ∃ code, checkedRegionProjection adts fns scopes callees fn = some code ∧
    ExecuteRegion host (checkedRegionEntries adts fns callees) heap
      handles env code start finish result history

/-- Compare placements from a verified Core function's actual projected
    execution. The premise carries runtime values and the ordinary store. -/
theorem checkedRegionExecution_simulates {σ : Type} {host : RegionHost σ}
    {adts fns scopes callees fn handles env start finish result history}
    (executed : ExecutesCheckedRegionFunction host adts fns scopes callees fn true
      handles env start finish result history) :
    ExecutesCheckedRegionFunction host adts fns scopes callees fn false
      handles env start finish result [] := by
  obtain ⟨code, checked, heapRun⟩ := executed
  obtain ⟨retired, frameRun⟩ := executeRegion_simulates heapRun false
  have noRetirement := executeRegion_releasesFrames frameRun rfl
  exact ⟨code, checked, by simpa only [noRetirement] using frameRun⟩

end CoreGeisha
