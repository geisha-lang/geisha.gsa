import CoreGeisha.ScopeRegionExecution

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
private def input : RegionLive Unit := ⟨(), 0, []⟩
private def inside : RegionLive Unit := regionEnter input
private def node : RegionNode := ⟨family, 1, [.ordinary (.lit (.int 41)), .nullary family 0]⟩
private def allocated : RegionLive Unit := ⟨(), 1, [⟨0, [node]⟩]⟩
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

private theorem compiled :
    checkedRegionProjection adts [builder, caller] scopes callees caller = some localCode := by
  have valid : checkRegionFunction adts [builder, caller] scopes callees caller = true := by native_decide
  simp only [checkedRegionProjection, valid, ite_true]
  cbv

private theorem compiledEntry : entries factory = some (["value"], builtCode) := by
  have valid : checkRegionFunction adts [builder, caller] [] callees builder = true := by native_decide
  have built : checkedRegionProjection adts [builder, caller] [] callees builder = some builtCode := by
    simp only [checkedRegionProjection, valid, ite_true]
    cbv
  have familyFound : callees.lookup factory = some family := by cbv
  have builderFound : [builder, caller].find? (·.name == factory) = some builder := by cbv
  unfold entries checkedRegionEntries
  rw [familyFound, builderFound]
  simp only [Bind.bind, Option.bind]
  rw [built]
  rfl

private theorem heapExecution :
    ExecuteRegion host entries true [] [] localCode input (regionLeave allocated 0) result [⟨0, [node]⟩] := by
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
          (.argsCons (a := []) (b := []) (.nullary .argsNil rfl) .argsNil)
      · rfl
      · simp
      · intro field member
        simp at member
        rcases member with rfl | rfl <;> trivial
      · rfl
  · apply ExecuteRegion.match_ (mid := allocated) (a := []) (b := [])
      (value := .address 0 0) (fuel := 16)
      (bindings := [("head", .ordinary (.lit (.int 41)))]) (arm := .readVar "head")
    · exact .readVar rfl
    · rfl
    · exact .readVar rfl

example : ExecutesCheckedRegionFunction host adts [builder, caller] scopes callees caller false
    [] [] input (regionLeave allocated 0) result [] :=
  checkedRegionExecution_simulates ⟨localCode, compiled, heapExecution⟩

example : regionRead (regionLeave allocated 0) 0 0 = none :=
  regionLeave_invalidates allocated 0 0
