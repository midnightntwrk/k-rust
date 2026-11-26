import KcoreSpec.TieCheck

open KCore KCore.TieCheck KCore.ConsEntail

#check injectionValue
#print axioms injectionValue
#check triangleAt
#print axioms triangleAt
#check composedFun_entailed
#print axioms composedFun_entailed

private def accepts (d : ConsDatum) (ps : List KoreAML.P) : Bool :=
  consEntailed [("spec", ps.map kp)] (({} : ConsIndex).insert d.item.label [d]) d.item

private def chain := ConsDatum.composedFun "A" "B" "C"

/-- info: true -/
#guard_msgs in
#eval accepts chain chain.premises

/-- info: false -/
#guard_msgs in
#eval accepts chain (chain.premises.filter (· != funPrem "C" (.inj "B")))

#check overlap_entailed
#print axioms overlap_entailed

private def diamond := ConsDatum.overlap "N" "A" "B" ["D"] ["D", "E"] false

/-- info: true -/
#guard_msgs in
#eval accepts diamond diamond.premises

/-- info: false -/
#guard_msgs in
#eval accepts diamond (diamond.premises.filter (· != distPrem "N" (.inj "E") (.inj "B")))

#check funUnc_entailed
#print axioms funUnc_entailed
#check distUnc_entailed
#print axioms distUnc_entailed

private def wide : KoreAML.Gen := .ctor ⟨"wide", ["E", "E"], "E"⟩
private def narrow : KoreAML.Gen := .ctor ⟨"narrow", ["E", "I"], "E"⟩
private def guardedFn := ConsDatum.funUnc "E" wide [["I", "I"]]
private def reverseDist := ConsDatum.distUnc "E" narrow wide none (some [["E", "I"]]) true

/-- info: (true, true) -/
#guard_msgs in
#eval (accepts guardedFn guardedFn.premises, accepts reverseDist reverseDist.premises)

private def underReading (r : KCore.Spec.ConvReading) : Bool :=
  let d := reverseDist
  consEntailed [("spec", d.premises.map kp), (r.key, [])]
    (({} : ConsIndex).insert d.item.label [d]) d.item

/-- info: (false, false) -/
#guard_msgs in
#eval (underReading .overloadEqual, underReading .overloadEqualCoveredOnly)

/-- info: false -/
#guard_msgs in
#eval consEntailed [(Spec.ReadingId.functionalAttr.key, guardedFn.premises.map kp)]
  (({} : ConsIndex).insert guardedFn.item.label [guardedFn]) guardedFn.item

#check injUnc_entailed
#print axioms injUnc_entailed

private def guardedInj := ConsDatum.injUnc "E" wide [["I", "I"]]

/-- info: (true, false) -/
#guard_msgs in
#eval (accepts guardedInj guardedInj.premises,
  accepts guardedInj (guardedInj.premises.filter (· != injPrem "E" wide)))

#check pathFunPrem_entailed
#print axioms pathFunPrem_entailed

private def longPath (d : ConsDatum) := ConsDatum.viaPath "A" "N" ["B", "C"] d
private def pathFn := longPath (.fn "N" (.inj "A"))
private def pathInj := longPath (.inj "N" (.inj "A"))

/-- info: (true, true, false, false) -/
#guard_msgs in
#eval (accepts pathFn pathFn.premises, accepts pathInj pathInj.premises,
  accepts pathFn (pathFn.premises.filter (· != funPrem "C" (.inj "B"))),
  accepts pathInj (pathInj.premises.filter (· != injPrem "N" (.inj "A"))))

#check rightOverlap_entailed
#print axioms rightOverlap_entailed

private def rightCover := ConsDatum.rightOverlap "N" "A" "B" ["I"] ["I", "V"]
private def pairIndex : ConsIndex :=
  ({} : ConsIndex).insert rightCover.item.label [.overlap "N" "A" "B" ["I"] [] false]
private def rightAccepted (ps : List KoreAML.P) :=
  consEntailed [("spec", ps.map kp)] pairIndex rightCover.item

/-- info: (true, false) -/
#guard_msgs in
#eval (rightAccepted rightCover.premises, rightAccepted (rightCover.premises.filter
  (· != (KoreAML.Cons.noJunkItem "V" [.inj "I"]).pat)))

#check singletonDist_entailed
#print axioms singletonDist_entailed

private def singletonDist := ConsDatum.singletonDist "A" "B" "wide" "narrow" "unit"

/-- info: (true, false) -/
#guard_msgs in
#eval (accepts singletonDist singletonDist.premises, accepts singletonDist
  (singletonDist.premises.filter (· != (KoreAML.Cons.noJunkItem "A" [.ctor ⟨"unit", [], "A"⟩]).pat)))

#check unaryOverload_entailed
#print axioms unaryOverload_entailed

private def unaryEq := ConsDatum.unaryOverload "A" "B" "wide" "narrow" (by decide)

/-- info: (true, false) -/
#guard_msgs in
#eval (accepts unaryEq unaryEq.premises, consEntailed
  [("spec", unaryEq.premises.map kp), (Spec.ConvReading.overloadDistinct.key, [])]
  (({} : ConsIndex).insert unaryEq.item.label [unaryEq]) unaryEq.item)

#check RuleCut.ruleCut_entailed
#print axioms RuleCut.ruleCut_entailed

private def cutRuleTest (sameSuccessor : Bool) : Bool := Id.run do
  let s := Spec.namedSort "S"
  let t := Spec.namedSort "T"
  let top := Kore.Pattern.top t
  let v := Spec.ev "V" s
  let arg := Spec.app0 "f" [Spec.ev "X" s]
  let lhs := fun a => Spec.app0 "frame" [a, Spec.ev "Y" t]
  let rhs := Spec.app0 "nextState" [Spec.ev "X" s, Spec.ev "Y" t]
  let side := Kore.Pattern.ceil t t rhs
  let kernel := Kore.Pattern.rewrites t (.and t [lhs v, top, .in s t v arg, side]) rhs
  let some d := RuleCut.ofRule? kernel | return false
  let source := Kore.Pattern.rewrites t (.and t [.and t [lhs arg, top], side])
    (if sameSuccessor then rhs else Spec.app0 "different" [])
  let ax := fun p => KoreAML.trAxiom [] [] ⟨0, "kernel", ⟨[], p, []⟩⟩
  return consEntailed [("spec", [kp (ax source).pat])]
    (({} : ConsIndex).insert (ax kernel).label [.ruleCut d]) (ax kernel)

/-- info: (true, false) -/
#guard_msgs in
#eval (cutRuleTest true, cutRuleTest false)
