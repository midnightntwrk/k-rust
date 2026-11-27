import KcoreSpec.RegistryIte
import KcoreSpec.Spec
import KcoreSpec.TieInstArity

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful

/-- The signature item is the arity of an instance of the registry conditional.
Check the implementation, the declared family, the sort in the applied head, and
the instance of the declaration's G-arity. -/
def iteArity (k : Kore.Definition) (c : Semantics) (it : KoreAML.Item) : Bool :=
  it.rule == "G-arity" && (c.params.any fun p =>
    p.impl == some kIte && p.sig == RegistryIte.signature p.sig.name p.sig.result &&
    c.lookupParam p.sig.name == some p && (symArityItem c p.sig).pat == it.pat &&
    match instDecode? (c.symName p.sig.name) with
    | some (head, [s]) => s == c.sortName p.sig.result &&
        (Spec.symDecls k).any fun d => d.name == head &&
          decide (Spec.iteCondition? k d = some (srtOf c Srt.bool))
    | _ => false) && KoreAML.instItem k it

/-- The hook declaration supplies the two equations on every carrier, including
sorts at which the text does not write a separate equation or execute a term. -/
theorem iteBranch_of_decl {k : Kore.Definition} {d : Spec.SymDecl} {B : Kore.KSort}
    (hd : d ∈ Spec.symDecls k) (hc : Spec.iteCondition? k d = some B) (b : Bool) :
    Spec.hookSpec k (Spec.iteBranch d.name B b) :=
  .inr (.inr (.inr (.inr (.inl ⟨d, hd, B, hc, b, rfl⟩))))

/-- A certificate identifies an item of the registry at its actual sort and both
branch equations in the text's hook theory. -/
theorem iteArity_registry {k : Kore.Definition} {c : Semantics} {it : KoreAML.Item}
    (h : iteArity k c it = true) :
    ∃ p head, RegistryIte.Instance c p head p.sig.result ∧ (symArityItem c p.sig).pat = it.pat ∧
      ∀ b, Spec.hookSpec k (Spec.iteBranch head (srtOf c Srt.bool) b) := by
  simp only [iteArity, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨_, p, hp, ⟨⟨⟨himpl, hsig⟩, hfind⟩, hpat⟩, hw⟩, _⟩ := h
  split at hw
  · next head s he =>
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    obtain ⟨hs, d, hd, hhead, hcond⟩ := hw
    simp only [beq_iff_eq] at himpl hsig hfind hpat
    subst s
    subst head
    refine ⟨p, d.name, ⟨hfind, himpl, hsig, he⟩, hpat, iteBranch_of_decl hd hcond⟩
  · contradiction

/-- The sorted arity follows from the text's declarations and definedness. -/
theorem iteArity_sound {k : Kore.Definition} {c : Semantics} {it : KoreAML.Item}
    (h : iteArity k c it = true) :
    KoreAML.itemsPremises (KoreAML.Theory.ofDefinition k).signature ⊧ it.pat :=
  KoreAML.instItem_sound (Bool.and_eq_true_iff.mp h).2

/-- In every model of the hook theory the sorted head at a carrier and two of its
elements returns the selected element. Every choice of the sort and both elements
is a valuation of the three variables. -/
theorem iteBranch_at {M : Type} {I : Interpretation KoreAML.Sym M} (hD : KoreAML.DefOK I)
    {head : String} {B : Kore.KSort} (b : Bool) (h : I ⊧ᴵ Spec.iteBranch head B b)
    (e : Valuation M) (hs : KoreAML.IsSort I (e.evalEvar ⟨1⟩))
    (hx : KoreAML.Inh I (e.evalEvar ⟨1⟩) (e.evalEvar ⟨2⟩))
    (hy : KoreAML.Inh I (e.evalEvar ⟨1⟩) (e.evalEvar ⟨3⟩)) (z : M) :
    (KoreAML.appList (KoreAML.sym (.symbol head)) [.evar ⟨1⟩,
      KoreAML.sym (.dv (toString b)) ⬝ KoreAML.trSort [] B, .evar ⟨2⟩, .evar ⟨3⟩]).interpret I e z ↔
      z = RegistryIte.select b (e.evalEvar ⟨2⟩) (e.evalEvar ⟨3⟩) := by
  have law := h e z
  unfold Spec.iteBranch at law
  have branch := KoreAML.interp_guarded law (by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (KoreAML.interp_member hD).mpr (KoreAML.interp_sortsDomain.mpr hs)
    · exact (KoreAML.interp_member hD).mpr (KoreAML.interp_inhOf.mpr ⟨_, rfl, hx⟩)
    · exact (KoreAML.interp_member hD).mpr (KoreAML.interp_inhOf.mpr ⟨_, rfl, hy⟩))
  have eqv := (KoreAML.interp_equal hD).mp branch z
  cases b <;> exact eqv

end KCore.TieCheck
