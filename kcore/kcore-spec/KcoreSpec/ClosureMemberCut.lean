import KcoreSpec.ClosureBody
import KcoreSpec.ClosurePosition

namespace KCore.ClosureEntail
open ML KoreAML

/-- The generated condition, its local binders, the operand tested at the chosen position,
and the other conjuncts of the rule. -/
structure MemberCut where
  outer : List (EVar × P)
  locals : List (EVar × P)
  x : EVar
  sort : String
  cell : String
  pos : Position
  arg : P
  cond : P
  rest : P
  localBody : P

def MemberCut.guards (d : MemberCut) := binderGuards (d.outer ++ d.locals)
def MemberCut.ps (d : MemberCut) := d.outer ++ d.locals

def MemberCut.written (d : MemberCut) (existing : Bool) : P :=
  let arg := if existing then sAnd (.evar d.x) d.arg else d.arg
  bindAll d.ps ((d.pos.fill arg ⋀ d.rest) ⋀ (d.guards ⋀ sTop (sym (.sort d.cell))))

def MemberCut.expanded (d : MemberCut) (existing : Bool) : P :=
  let b := d.pos.fill (.evar d.x) ⋀ (d.rest ⋀ bindAll d.locals d.localBody)
  bindAll d.ps (if existing then b else sExists d.x (sym (.sort d.sort)) b)

def MemberCut.fresh (d : MemberCut) (existing : Bool) : Bool :=
    (d.localBody == d.cond || d.localBody == (d.cond ⋀ sTop (sym (.sort d.cell)))) &&
    (if existing then d.ps.contains (d.x, sym (.sort d.sort))
     else d.pos.fresh d.x && !d.arg.isFreeEvar d.x && !d.rest.isFreeEvar d.x &&
       !(binderGuards d.locals).isFreeEvar d.x)

theorem MemberCut.expand {M : Type} {I : Interpretation KoreAML.Sym M} (hd : DefOK I)
    (d : MemberCut) (existing : Bool) (ok : d.fresh existing = true)
    (condition : ∀ (e : Valuation M) u, (inhOf (sym (.sort d.cell))).interpret I e u →
      (inhOf (sym (.sort d.sort))).interpret I e (e.evalEvar d.x) →
      d.arg.interpret I e (e.evalEvar d.x) → d.cond.interpret I e u)
    (bound : existing = false → ∀ (e : Valuation M) u, d.guards.interpret I e u →
      ∀ w, d.arg.interpret I e w → (inhOf (sym (.sort d.sort))).interpret I e w)
    (e : Valuation M) (m : M) :
    (d.written existing).interpret I e m → (d.expanded existing).interpret I e m := by
  simp only [fresh, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨hbody,ok⟩ := ok
  apply bindAll_mono
  intro v u h
  simp only [interpret_conj] at h
  obtain ⟨⟨ht,hr⟩,hg,hu⟩ := h
  have hi := (interp_sTop hd (s := sym (.sort d.cell)) rfl u).mp hu
  have hlocal : (binderGuards d.locals).interpret I v u := by
    apply TieUnion.interp_conjListAll.mpr
    intro g hm
    apply TieUnion.interp_conjListAll.mp hg
    exact List.mem_map.mpr (by
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      exact ⟨b,List.mem_append_right _ hb,he⟩)
  have finish (f : Valuation M) (hc' : (sTop (sym (.sort d.cell))).interpret I f u)
      (hl : (binderGuards d.locals).interpret I f u)
      (hx : (inhOf (sym (.sort d.sort))).interpret I f (f.evalEvar d.x))
      (ha : d.arg.interpret I f (f.evalEvar d.x)) :
      (bindAll d.locals d.localBody).interpret I f u := by
    apply bindAtCurrent _ _ hl
    have hat := condition f u ((interp_sTop hd rfl u).mp hc') hx ha
    rcases hbody with h | h
    · exact h ▸ hat
    · exact h ▸ interpret_conj.mpr ⟨hat,hc'⟩
  cases existing with
  | true =>
    obtain ⟨w, hw⟩ := d.pos.uses ht
    obtain ⟨he,ha⟩ := interp_sAnd.mp hw
    have hx : (inhOf (sym (.sort d.sort))).interpret I v (v.evalEvar d.x) := by
      apply (interp_member hd).mp
      exact TieUnion.interp_conjListAll.mp hg _ (List.mem_map.mpr
        ⟨_,List.contains_iff_mem.mp ok,rfl⟩)
    exact interpret_conj.mpr ⟨d.pos.mono (fun _ h => (interp_sAnd.mp h).1) ht,
      interpret_conj.mpr ⟨hr,finish v hu hlocal hx ((interp_evar.mp he) ▸ ha)⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨hf,ha⟩,hr'⟩,hl⟩ := ok
    obtain ⟨w,hw,ht'⟩ := d.pos.extract d.x d.arg hf v u ht
    have inS := bound rfl v u hg w hw
    let f := updE v d.x w
    have atX : f.evalEvar d.x = w := Function.update_same ..
    have iw : (inhOf (sym (.sort d.sort))).interpret I f (f.evalEvar d.x) := by rw [atX]; exact inS
    apply interp_sExists.mpr
    refine ⟨w,(interp_member hd).mpr iw,interpret_conj.mpr ⟨ht',interpret_conj.mpr
      ⟨(noRead hr' v w u).mpr hr,finish f ?_ ((noRead hl v w u).mpr hlocal) iw ?_⟩⟩⟩
    · exact (interp_sTop hd (s := sym (.sort d.cell)) rfl u).mpr hi
    · rw [atX]
      exact (noRead ha v w w).mpr hw

end KCore.ClosureEntail
