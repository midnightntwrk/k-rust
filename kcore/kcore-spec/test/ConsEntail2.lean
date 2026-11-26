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
