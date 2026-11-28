import KcoreSpec.ClosureBoolean
import KcoreSpec.ClosureFunctional
import KcoreSpec.ClosureCompare

namespace KCore.ClosureEntail
open ML KoreAML Rename TieAlpha
open RuleRequirement (named literal test)

private def operands (bs : List (EVar × P)) (s : String) (t : P) : List BooleanOperand := Id.run do
  let mut found := []
  if let some (a,b) := conjParts t then
    if let some (_,l,r) := orParts a then found := [.unionAt l r b]
    found := .inter a b :: found
  if let some (a,_) := notParts t then found := .complement a :: found
  -- The selection is checked by reconstructing the entire original equality.
  if let .application .. := t then
    for (pos, a) in positions acFuel t do
      if let some (.evar x, .evar y) := conjParts a then
        if let some (.symbol (.sort dom)) := bs.lookup x then
          found := .argument pos x y dom :: found
  return found.filter (fun o => o.term (named s) == t)

private def BooleanOperand.singleCheck (bs : List (EVar × P)) (k : Kore.Definition) (s : String) :
    BooleanOperand → Bool
  | .inter a b | .unionAt a b _ => binarySingle k bs s a && binarySingle k bs s b
  | .complement _ => true
  | .argument _ x _ dom => RhsEntail.declared k dom && bs.contains (x,named dom)

private theorem BooleanOperand.singleCheck_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {s : String} {σ : M} (hs : IsSort I σ)
    (hS : ∀ a, I.evalSymb (.sort s) a ↔ a = σ) (hook : RhsEntail.hookedBool k s = true)
    {bs : List (EVar × P)} (o : BooleanOperand) (ok : singleCheck bs k s o = true)
    {v : Valuation M} {u : M} (hg : (binderGuards bs).interpret I v u) :
    o.Evidence (I := I) v σ (literal s true) (literal s false) := by
  cases o with
  | inter a b | unionAt a b _ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨fun _ _ => binarySingle_sound hI ha hs hS hg, fun _ _ => binarySingle_sound hI hb hs hS hg⟩
  | complement a =>
    exact fun w hw => RuleRequirement.boolComplement hI hook v w ((interp_inhOf_of hS).mpr hw)
  | argument pos x y dom =>
    obtain ⟨hd,hx⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨δ,hδ,hDom,_⟩ := RhsEntail.carrier hI hd
    have guard : (x ∈∈ inhOf (named dom) : P).interpret I v u :=
      TieUnion.interp_conjListAll.mp hg _ (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp hx,rfl⟩)
    exact ⟨δ, hδ, hDom, (interp_inhOf_of (S := named dom) hDom).mp
      ((interp_member (RhsEntail.definedLaw hI)).mp guard)⟩

/-- A cover over the whole generated family. Each valuation satisfying a written union
selects its own target disjunct. -/
private structure Requirement where
  frame : ClosureBody
  sort : String
  operand : BooleanOperand
  premise : P

private def Requirement.alternatives (r : Requirement) :=
  r.operand.cases (named r.sort) r.frame.cellSort (literal r.sort true) (literal r.sort false)

private def Requirement.rest (r : Requirement) := r.frame.term ⋀ r.frame.rest r.premise

private def Requirement.written (r : Requirement) :=
  bindAll r.frame.binders ((r.rest ⋀ test r.sort r.frame.cell (r.operand.term (named r.sort)) true) ⋀
    binderGuards r.frame.binders)

private def Requirement.generated (r : Requirement) (a : P) :=
  bindAll r.frame.binders ((r.rest ⋀ a) ⋀ sTop r.frame.cellSort)

private def Requirement.valid (r : Requirement) (k : Kore.Definition) :=
  RhsEntail.declared k r.sort && RhsEntail.declared k r.frame.cell && RhsEntail.hookedBool k r.sort &&
    BooleanOperand.singleCheck r.frame.binders k r.sort r.operand

private theorem Requirement.cover {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (r : Requirement) (ok : r.valid k = true)
    (e : Valuation M) (m : M) : r.written.interpret I e m →
    ∃ a ∈ r.alternatives, (r.generated a).interpret I e m := by
  simp only [valid, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hs,hc⟩,hook⟩,one⟩ := ok
  obtain ⟨σ,hσ,hS,n,hn⟩ := RhsEntail.carrier hI hs
  obtain ⟨κ,hκ,hC,_⟩ := RhsEntail.carrier hI hc
  refine bindAll_cover (body := fun a => (r.rest ⋀ a) ⋀ sTop r.frame.cellSort)
    ?_ r.frame.binders e m
  intro v u h
  obtain ⟨h,gs⟩ := interpret_conj.mp h
  obtain ⟨rest,heq⟩ := interpret_conj.mp h
  obtain ⟨t,ht,point⟩ := RhsEntail.literalAt hI hook (l := "true") (.inl rfl) hσ hS hn v
  have hd := RhsEntail.definedLaw hI
  obtain ⟨hu,a,ha,caseH⟩ := r.operand.cover (s := named r.sort) (c := r.frame.cellSort)
    (tt := literal r.sort true) (ff := literal r.sort false)
    hd (RhsEntail.ceilLaw hI) hσ hκ hS hC ht point
    (r.operand.singleCheck_sound hI hσ hS hook one gs) heq
  exact ⟨a,ha,interpret_conj.mpr ⟨interpret_conj.mpr ⟨rest,caseH⟩,(interp_sTop hd rfl u).mpr hu⟩⟩

private def requirements (d : ClosureBody) : List Requirement :=
  d.premises.flatMap fun pred =>
    match RuleRequirement.operands pred with
    | some (s, _, t) => (operands d.binders s t).map fun op => ⟨d, s, op, pred⟩
    | none => []

def requirementsCover (k : Kore.Definition) (ee : List (EVar × EVar)) (p : P) (ds : List P) : Bool :=
  (writtenBody? p).any fun d => (requirements d).any fun r =>
    r.valid k && compareBranch [] p r.written &&
    r.alternatives.all fun a => ds.any (compareBranch ee (r.generated a))

theorem requirementsCover_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {ee : List (EVar × EVar)} {p : P} {ds : List P}
    {e f : Valuation M} {m : M} (h : requirementsCover k ee p ds = true)
    (he : Agree ee e.evalEvar f.evalEvar) (hs : e.evalSvar = f.evalSvar) (hp : p.interpret I e m) :
    ∃ q ∈ ds, q.interpret I f m := by
  simp only [requirementsCover, Option.any_eq_true, List.any_eq_true, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨_,_,r,_,⟨ok,src⟩,dst⟩ := h
  obtain ⟨a,ha,hit⟩ := r.cover hI ok e m (compareBranch_sound src (agree_nil _) rfl hp)
  obtain ⟨q,hq,sub⟩ := dst a ha
  exact ⟨q,hq,compareBranch_sound sub he hs hit⟩

end KCore.ClosureEntail
