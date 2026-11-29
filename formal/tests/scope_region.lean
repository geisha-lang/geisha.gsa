import CoreGeisha.ScopeRegionSafety
import CoreGeisha.Eval

open CoreGeisha

private def family := "Chain"
private def factory := "$gs$region$0$build"
private def adts : List AdtDef :=
  [⟨family, [⟨0, []⟩, ⟨1, [.int, .adt family]⟩]⟩]
private def builder : FunDef :=
  ⟨factory, [("value", .int)], .adt family,
    .makeData family 1 [.var "value", .makeData family 0 []]⟩
private def caller : FunDef :=
  ⟨"local", [], .int,
    .let_ "values" (.applyDir factory [.lit (.int 41)])
      (.match_ (.var "values")
        [(.ctor family 0 [], .lit (.int 0)),
          (.ctor family 1 [.var "head", .wild], .var "head")])⟩
private def callees := [(factory, family)]
private def scopes := [("values", family)]
private def entries := checkedRegionEntries adts [builder, caller] callees
private def host : RegionHost Unit := fun store bindings expr => .ok (substMany bindings expr, store)
private def input : RegionLive Unit := { ordinary := () }
private def inside : RegionLive Unit := regionEnter input family
private def node : RegionNode := ⟨family, 1, [.ordinary (.lit (.int 41)), .nullary family 0]⟩
private def allocatedFrame : RegionFrame := ⟨family, [node], true⟩
private def allocated : RegionLive Unit := setRegionFrame inside 0 (some allocatedFrame)
private def result := RegionResult.values [.ordinary (.lit (.int 41))]
private def nilCode := RegionCode.constructor family 0 (.args [])
private def builtCode := RegionCode.constructor family 1 (.args [.readVar "value", nilCode])
private def localCode := RegionCode.scope family (.bind "values"
  (.out factory family (.args [.atom (.lit (.int 41))]))
  (.match_ (.readVar "values")
    [(.ctor family 0 [], .atom (.lit (.int 0))),
      (.ctor family 1 [.var "head", .wild], .readVar "head")]))

#guard closedRegionFamily adts family
#guard checkRegionFunction adts [builder, caller] [] callees builder
#guard checkRegionFunction adts [builder, caller] scopes callees caller
#guard !checkRegionFunction adts [builder, caller] [] callees caller

private theorem projected :
    projectRegionBody scopes callees caller = some localCode := by cbv

private theorem compiledEntry : entries factory = some (["value"], builtCode) := by
  have built : checkedRegionProjection adts [builder, caller] [] callees builder = some builtCode := by
    rw [checkedRegionProjection_eq (by native_decide)]
    cbv
  have familyFound : callees.lookup factory = some family := by cbv
  have builderFound : [builder, caller].find? (·.name == factory) = some builder := by cbv
  unfold entries checkedRegionEntries
  rw [familyFound, builderFound]
  simp only [Bind.bind, Option.bind]
  rw [built]
  rfl

private theorem intField : scalarLayout .int (.ordinary (.lit (.int 41))) :=
  fun _ => ⟨fun _ => none, fun _ => none, [], emptyTaskTy, .lit _, .lit (.int 41)⟩

private theorem heapExecution :
    ExecuteRegion host entries adts true [] [] localCode input
      (regionRetire allocated true 0) result [allocatedFrame] := by
  apply ExecuteRegion.scope (result := result) (finish := allocated) (history := [])
  apply ExecuteRegion.bind (mid := allocated) (a := []) (b := [])
    (value := .address 0 0)
  · apply ExecuteRegion.out (mid := inside) (a := []) (b := []) (values := [.ordinary (.lit (.int 41))])
    · exact .argsCons (a := []) (b := []) .atom .argsNil
    · exact compiledEntry
    · rfl
    · rfl
    · apply ExecuteRegion.allocate (mid := inside)
        (fields := [.ordinary (.lit (.int 41)), .nullary family 0])
      · exact .argsCons (a := []) (b := []) (.readVar rfl)
          (.argsCons (a := []) (b := []) (.nullary .argsNil rfl rfl) .argsNil)
      · rfl
      · simp
      · rfl
      · exact .cons (intField) (.cons (by simp [scalarLayout, scalarField]) .nil)
      · rfl
  · apply ExecuteRegion.match_ (mid := allocated) (a := []) (b := [])
      (value := .address 0 0)
      (bindings := [("head", .ordinary (.lit (.int 41)))]) (arm := .readVar "head")
    · exact .readVar rfl
    · cbv
    · exact .readVar rfl

private theorem initialWf : RegionHeapWellFormed adts input := by
  intro id frame found
  cases found

private theorem noHandles : LiveRegionHandles input [] := by
  intro name id loaded
  cases loaded

example : ExecutesCheckedRegionFunction host adts [builder, caller] scopes callees caller false
    [] [] (eraseRetired input) (eraseRetired (regionRetire allocated true 0)) result [] :=
  (checkedRegionExecution_simulates (by native_decide) projected heapExecution
    rfl .nil initialWf noHandles).2

-- An unchecked program can return a reference and read it after scope exit
-- in the heap model. The same slot has been freed in the Region model.
private def escaping : FunDef :=
  ⟨"escape", [], .adt family,
    .let_ "x" (.makeData family 1 [.lit (.int 41), .makeData family 0 []]) (.var "x")⟩

#guard !checkRegionFunction adts [escaping] [("x", family)] [] escaping

private def escapedPtr := RegionResult.values [.address 0 0]
private def link41 := RegionCode.constructor family 1 (.args [.atom (.lit (.int 41)), nilCode])
private def escapeCode := RegionCode.scope family (.bind "x" link41 (.readVar "x"))

example : projectRegionBody [("x", family)] [] escaping = some escapeCode := by cbv

private theorem allocateLink (heap : Bool) :
    ExecuteRegion host entries adts heap [(family, 0)] [] link41 inside allocated escapedPtr [] := by
  apply ExecuteRegion.allocate (mid := inside)
    (fields := [.ordinary (.lit (.int 41)), .nullary family 0])
  · exact .argsCons (a := []) (b := []) .atom
      (.argsCons (a := []) (b := []) (.nullary .argsNil rfl rfl) .argsNil)
  · rfl
  · simp
  · rfl
  · exact .cons (intField) (.cons (by simp [scalarLayout, scalarField]) .nil)
  · rfl

private theorem uncheckedBody (heap : Bool) :
    ExecuteRegion host entries adts heap [(family, 0)] [] (.bind "x" link41 (.readVar "x"))
      inside allocated escapedPtr [] :=
  .bind (a := []) (b := []) (allocateLink heap) (.readVar rfl)

example :
    ExecuteRegion host entries adts true [] [] escapeCode input
      (regionRetire allocated true 0) escapedPtr [allocatedFrame] ∧
    ExecuteRegion host entries adts false [] [] escapeCode input
      (regionLeave allocated 0) escapedPtr [] ∧
    regionRead (regionRetire allocated true 0) 0 0 = some node ∧
    regionRead (regionLeave allocated 0) 0 0 = none := by
  exact ⟨.scope (start := input) (uncheckedBody true), .scope (start := input) (uncheckedBody false),
    rfl, regionLeave_invalidates allocated 0 0⟩

-- The constructor pattern precedes the wildcard, even when it descends
-- into subpatterns. Successful execution has only the first arm's result.
private def matchArms : List (Pat × RegionCode) :=
  [(.ctor family 1 [.var "head", .wild], .readVar "head"),
   (.wild, .atom (.lit (.int 0)))]

private def matchSource : Expr :=
  .let_ "x" (.makeData family 1 [.lit (.int 41), .makeData family 0 []])
    (.match_ (.var "x")
      [(.ctor family 1 [.var "head", .wild], .var "head"), (.wild, .lit (.int 0))])

example : Steps (fun _ => none) (fun _ => none) matchSource [] (.lit (.int 41)) [] :=
  (runSteps_sound (fuel := 64) (by cbv)).2

private def matchCode := RegionCode.match_ (.readVar "x") matchArms
private def matchEnv : RegionEnv := [("x", .address 0 0)]
private def headEnv : RegionEnv := [("head", .ordinary (.lit (.int 41)))]

private theorem firstArm :
    chooseRegionArm allocated (.address 0 0) matchArms = some (headEnv, .readVar "head") := by
  cbv

example : ExecuteRegion host entries adts false [] matchEnv matchCode allocated allocated result [] :=
  .match_ (.readVar rfl) firstArm (.readVar rfl)

private theorem matchOnly41 {finish answer history}
    (run : ExecuteRegion host entries adts false [] matchEnv matchCode allocated finish answer history) :
    answer = result := by
  unfold matchCode at run
  cases run with
  | match_ read chosen branch =>
    cases read with
    | readVar found =>
      change some (RegionOperand.address 0 0) = _ at found
      cases found
      rw [firstArm] at chosen
      cases chosen
      cases branch with
      | readVar found =>
        change some (RegionOperand.ordinary (.lit (.int 41))) = _ at found
        cases found
        rfl
      | trapFirst impossible _ => cases impossible
  | trapFirst possible aborted =>
    change some (RegionCode.readVar "x") = _ at possible
    cases possible
    cases aborted with
    | trapFirst impossible _ => cases impossible

example {finish history} :
    ¬ ExecuteRegion host entries adts false [] matchEnv matchCode allocated finish
      (.values [.ordinary (.lit (.int 0))]) history := by
  intro run
  have equal := matchOnly41 run
  cases equal
