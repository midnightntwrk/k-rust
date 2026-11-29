import KcoreSpec.ClosurePosition

namespace KCore.ClosureEntail
open ML KoreAML

/-- Forms of a Boolean term tested for equality with the true literal. -/
inductive BooleanOperand where
  | inter (a b : P)
  | unionAt (a b point : P)
  | complement (a : P)
  | argument (pos : Position) (x y : EVar) (domain : String)

def BooleanOperand.term (s : P) : BooleanOperand → P
  | .inter a b => sAnd a b
  | .unionAt a b z => sAnd (sOr s a b) z
  | .complement a => sNot s a
  | .argument pos x y _ => pos.fill (sAnd (.evar x) (.evar y))

def BooleanOperand.cases (s c tt ff : P) : BooleanOperand → List P
  | .inter a b => [sAnd (sEquals s c a tt) (sEquals s c b tt)]
  | .unionAt a b _ => [sEquals s c a tt, sEquals s c b tt]
  | .complement a => [sEquals s c a ff]
  | .argument pos x y domain => [sAnd (sEquals s c (pos.fill (.evar x)) tt)
      (sIn (sym (.sort domain)) c (.evar x) (.evar y))]

section
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

def UniqueOn (I : Interpretation KoreAML.Sym M) (e : Valuation M) (σ : M) (p : P) : Prop :=
  ∀ u v, Inh I σ u → Inh I σ v → p.interpret I e u → p.interpret I e v → u = v

/-- The two operands of an intersection or union are single-valued on Bool. Complement
uses the two-element law. An argument intersection is witnessed at a value in its domain. -/
def BooleanOperand.Evidence (e : Valuation M) (σ : M) (tt ff : P) : BooleanOperand → Prop
  | .inter a b | .unionAt a b _ => UniqueOn I e σ a ∧ UniqueOn I e σ b
  | .complement _ => ∀ v, Inh I σ v → ((¬ ff.interpret I e v) ↔ tt.interpret I e v)
  | .argument _ x _ d => ∃ δ, IsSort I δ ∧
      (∀ a, I.evalSymb (.sort d) a ↔ a = δ) ∧ Inh I δ (e.evalEvar x)

/-- A written requirement chooses a generated case at the same configuration. A union
may choose a different arm for different valuations of the rule variables. -/
theorem BooleanOperand.cover (d : BooleanOperand) {e : Valuation M} {s c tt ff : P}
    {σ κ t u : M} (hd : DefOK I) (ceil : I ⊧ᴵ ceilDefItem.pat)
    (hs : IsSort I σ) (hc : IsSort I κ)
    (hS : ∀ a, s.interpret I e a ↔ a = σ) (hC : ∀ a, c.interpret I e a ↔ a = κ)
    (ht : Inh I σ t) (point : ∀ a, Inh I σ a → (tt.interpret I e a ↔ a = t))
    (ev : d.Evidence (I := I) e σ tt ff)
    (h : (sEquals s c (d.term s) tt).interpret I e u) :
    (inhOf c).interpret I e u ∧ ∃ q ∈ d.cases s c tt ff, q.interpret I e u := by
  have eqv (a b : P) := interp_sEquals (e := e) (S := s) (S' := c) (φ := a) (ψ := b) hd ceil hS hC hs hc u
  obtain ⟨hu,eq⟩ := (eqv _ _).mp h
  have hit := (eq t ht).mpr ((point t ht).mpr rfl)
  refine ⟨(interp_inhOf_of hC).mpr hu, ?_⟩
  have single {p : P} (one : UniqueOn I e σ p) (hp : p.interpret I e t) :
      (sEquals s c p tt).interpret I e u :=
    (eqv _ _).mpr ⟨hu,fun v hv => ⟨fun h => (point v hv).mpr (one v t hv ht h hp),
      fun h => (point v hv).mp h ▸ hp⟩⟩
  cases d with
  | inter a b =>
    obtain ⟨ha,hb⟩ := interp_sAnd.mp hit
    exact ⟨_,.head _,interp_sAnd.mpr ⟨single ev.1 ha,single ev.2 hb⟩⟩
  | unionAt a b z =>
    rcases (interp_sOr.mp (interp_sAnd.mp hit).1).2 with ha | hb
    · exact ⟨_,.head _,single ev.1 ha⟩
    · exact ⟨_,.tail _ (.head _),single ev.2 hb⟩
  | complement a =>
    refine ⟨_,.head _,(eqv _ _).mpr ⟨hu,fun v hv => ?_⟩⟩
    have h := eq v hv
    change (sNot s a).interpret I e v ↔ _ at h
    rw [interp_sNot, and_iff_left ((interp_inhOf_of hS).mpr hv)] at h
    have nn := h.trans (ev v hv).symm
    exact ⟨fun ha => Classical.byContradiction fun hn => nn.mpr hn ha,
      fun hf => Classical.byContradiction fun hn => nn.mp hn hf⟩
  | argument pos x y dom =>
    obtain ⟨δ,hδ,hDom,hx⟩ := ev
    obtain ⟨w,hi⟩ := pos.uses hit
    obtain ⟨h₁,h₂⟩ := interp_sAnd.mp hi
    have xy := (interp_evar.mp h₁).symm.trans (interp_evar.mp h₂)
    have xyAt {v : M} (h : (Pattern.evar x : P).interpret I e v) : (Pattern.evar y : P).interpret I e v :=
      (interp_evar.mp h).trans xy
    have same (v : M) : (pos.fill (sAnd (.evar x) (.evar y))).interpret I e v ↔
        (pos.fill (.evar x)).interpret I e v :=
      ⟨pos.mono (fun _ h => (interp_sAnd.mp h).1),pos.mono (fun _ h => interp_sAnd.mpr ⟨h,xyAt h⟩)⟩
    refine ⟨_,.head _,interp_sAnd.mpr ⟨(eqv _ _).mpr ⟨hu,fun v hv => (same v).symm.trans (eq v hv)⟩,?_⟩⟩
    apply (interp_sIn (S := sym (.sort dom)) (S' := c) (φ := .evar x) (ψ := .evar y)
      hd ceil hDom hC hδ hc (fun _ h => (interp_evar.mp h) ▸ hx) u).mpr
    exact ⟨⟨_,rfl,xy⟩,hu⟩
end
end KCore.ClosureEntail
