import KcoreSpec.RuleInclusion
import KcoreSpec.RhsEntail

/-! Recover the result carrier of a rule subterm from guarded variables and the text's G-arity items. -/
namespace KCore.RuleTyping
open ML KoreAML RuleInclusion
abbrev named (s : String) : P := sym (.sort s)

private def leftBound? (k : Kore.Definition) (p q : P) : Option P := do
  let (.symbol (.symbol name), args) := appSpine p | none
  let sd ← k.symbolDecls.find? (·.name == name)
  let inst := instSubst (args.take sd.params.length) (arityBody sd)
  let lhs ← inclLhs? inst
  let law := lhs ⊆⊆ q
  guard ((arityItem sd).pat == law || instItem k ⟨"", "", [], law⟩)
  return lhs

private theorem leftBound_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {p q l : P} (h : leftBound? k p q = some l) :
    I ⊧ᴵ (l ⊆⊆ q) := by
  unfold leftBound? at h
  split at h <;> try contradiction
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,l',_,h⟩ := h
  obtain ⟨_, ok, heq⟩ := h
  cases heq
  simp only [guard, pure, Pure.pure] at ok
  split at ok <;> try contradiction
  rename_i ok'
  rcases Bool.or_eq_true_iff.mp ok' with ha | hi
  · rw [← beq_iff_eq.mp ha]
    exact RhsEntail.signatureLaw hI (arity_mem_sig (List.mem_of_find?_eq_some hd))
  · apply instItem_sound hi
    rintro a (⟨it,hit,rfl⟩ | ⟨x,rfl⟩)
    · exact RhsEntail.signatureLaw hI hit
    · exact hI _ (.inl (.inr ⟨x,rfl⟩))

/-- G-dv-arity confines each spelling to its declared result sort. -/
theorem literal_bound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) (s l : String)
    (hs : RhsEntail.declared k s = true) (e : Valuation M) (u : M) :
    (sym (.dv l) ⬝ named s).interpret I e u → (inhOf (named s)).interpret I e u := by
  have hd := RhsEntail.definedLaw hI
  obtain ⟨σ,hσ,hS,_⟩ := RhsEntail.carrier hI hs
  have ax : I ⊧ᴵ (dvArityItem l).pat := hI _ (.inr (.inr (.inr (.inl ⟨l,rfl⟩))))
  let f : Valuation M := ⟨fun _ => σ,e.evalSvar⟩
  have hg : (sortGuard ⟨1⟩).interpret I f u := (interp_member hd).mpr (interp_sortsDomain.mpr hσ)
  have law := (interp_included hd).mp (ax f u hg)
  intro hv
  obtain ⟨a,b,ha,hb,hab⟩ := interp_app.mp hv
  have hmem := law u (interp_app.mpr ⟨a,σ,ha,rfl,(hS b).mp hb ▸ hab⟩)
  exact (interp_inhOf_of (S := named s) hS).mpr ((interp_inhOf_of (σ := σ) (fun _ => Iff.rfl)).mp hmem)

def below : Nat → Kore.Definition → Facts → P → P → Bool
  | 0, _, _, _, _ => false
  | n+1, k, gs, p, q =>
    if p == q || gs.contains (p,q) then true
    else match q with
    | .application (.symbol .inh) (.symbol (.sort s)) =>
      match p with
      | .application (.symbol (.dv _)) (.symbol (.sort t)) => s == t && RhsEntail.declared k s
      | _ => (leftBound? k p q).any fun l => below n k gs p l
    | .application f a =>
      match p with
      | .application g b => below n k gs g f && below n k gs b a
      | _ => false
    | _ => false

theorem below_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} {k : Kore.Definition}
    (hI : I ⊧ᴵP Spec.specFull k) {e : Valuation M} {gs : Facts} (hg : RuleInclusion.Holds I e gs) :
    ∀ n {p q}, below n k gs p q = true → ∀ u, p.interpret I e u → q.interpret I e u
  | 0,_,_,h => by cases h
  | n+1,p,q,h => by
    unfold below at h
    split at h
    · rename_i h'
      rcases Bool.or_eq_true_iff.mp h' with he | hm
      · cases beq_iff_eq.mp he
        exact fun _ => id
      · exact hg _ _ (List.contains_iff_mem.mp hm)
    · split at h <;> try contradiction
      · split at h
        · obtain ⟨he,hs⟩ := Bool.and_eq_true_iff.mp h
          cases beq_iff_eq.mp he
          exact literal_bound hI _ _ hs e
        · simp only [Option.any_eq_true] at h
          obtain ⟨l, hl, hn⟩ := h
          exact fun u hv => (interp_included (RhsEntail.definedLaw hI)).mp
            (leftBound_sound hI hl e u) u (below_sound hI hg n hn u hv)
      · split at h <;> try contradiction
        obtain ⟨hf,ha⟩ := Bool.and_eq_true_iff.mp h
        intro u hu
        obtain ⟨x,y,hx,hy,hxy⟩ := interp_app.mp hu
        exact interp_app.mpr ⟨x,y,below_sound hI hg n hf x hx,below_sound hI hg n ha y hy,hxy⟩

end KCore.RuleTyping
