import KcoreSpec.RuleTyping
import KcoreSpec.RegistryOwn

set_option autoImplicit false

namespace KCore.InfinityLiteral
open ML KoreAML

private abbrev literal (s l : String) : P := sym (.dv l) ⬝ sym (.sort s)

/-- Equal signed infinities agree at every AML element. Sorted equality gives agreement
inside the sort, and G-dv-arity confines both literals to that carrier. -/
theorem same_denotation {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {s l r : String} {v : Spec.InfinityValue}
    (hd : RhsEntail.declared k s = true) (hs : Spec.namedSort s ∈ Spec.hookedSorts k "FLOAT.Float")
    (hl : Spec.infinityValue? l = some v) (hr : Spec.infinityValue? r = some v)
    (e : Valuation M) (m : M) : (literal s l).interpret I e m ↔ (literal s r).interpret I e m := by
  by_cases he : l = r
  · subst r; exact Iff.rfl
  have schema : Spec.dvInfinitySentences k
      (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvSameAx (Spec.namedSort s) l r)).pat :=
    ⟨_, hs, l, r, v, v, hl, hr, .inr (.inr ⟨rfl, he, rfl⟩)⟩
  have law : I ⊧ᴵ (Spec.readingItem k "kk:t405-hook-attribute"
      (Spec.dvSameAx (Spec.namedSort s) l r)).pat :=
    hI _ (.inr (.inl (.inr (.inr (.inr (.inr (.inr schema)))))))
  let S : P := sym (.sort s)
  let R : P := .evar ⟨1⟩
  change I ⊧ᴵ (sortGuard ⟨1⟩ ⇒ (sEquals S R (literal s l) (literal s r) ≡ inhOf R)) at law
  obtain ⟨σ, hσ, hS, n, hn⟩ := RhsEntail.carrier hI hd
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hD := RhsEntail.definedLaw hI
  have hg : (sortGuard ⟨1⟩).interpret I u n :=
    (interp_member hD).mpr (interp_sortsDomain.mpr hσ)
  have hR : ∀ a, R.interpret I u a ↔ a = σ := fun _ => Iff.rfl
  have eq := ((interp_equal hD).mp (law u n hg) n).mpr ((interp_inhOf_of hR).mpr hn)
  have agree := ((interp_sEquals (S := S) (S' := R) (e := u) hD (RhsEntail.ceilLaw hI)
    hS hR hσ hσ n).mp eq).2
  change (literal s l).interpret I u m ↔ (literal s r).interpret I u m
  constructor
  · intro h
    exact (agree m ((interp_inhOf_of hS).mp (RuleTyping.literal_bound hI s l hd u m h))).mp h
  · intro h
    exact (agree m ((interp_inhOf_of hS).mp (RuleTyping.literal_bound hI s r hd u m h))).mpr h

/-- Check the entire sort application before changing a spelling.
The explicit format must itself read back as the same signed infinity. -/
private def canonApp (k : Kore.Definition) (f a : P) : P :=
  match f, a with
  | .symbol (.dv l), .symbol (.sort s) =>
    match Spec.infinityValue? l with
    | some v =>
      if l != v.text && Spec.infinityValue? v.text == some v &&
          RhsEntail.declared k s && (Spec.hookedSorts k "FLOAT.Float").any (fun t => decide (t = Spec.namedSort s))
      then literal s v.text else f ⬝ a
    | none => f ⬝ a
  | _, _ => f ⬝ a

private theorem canonApp_interp {k : Kore.Definition} {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k)
    (f a : P) (e : Valuation M) (m : M) :
    (canonApp k f a).interpret I e m ↔ (f ⬝ a).interpret I e m := by
  unfold canonApp
  split <;> try exact Iff.rfl
  split <;> try exact Iff.rfl
  split <;> try exact Iff.rfl
  rename_i h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact (same_denotation hI h.1.2 (by simpa [List.any_eq_true] using h.2) (by assumption) h.1.1.2 e m).symm

/-- Canonicalize infinity applications throughout a translated sentence, including under binders. -/
def normalize (k : Kore.Definition) : P → P
  | .application f a => canonApp k (normalize k f) (normalize k a)
  | .implication p q => .implication (normalize k p) (normalize k q)
  | .existential x p => .existential x (normalize k p)
  | .mu X p => .mu X (normalize k p)
  | p => p

theorem normalize_interp {k : Kore.Definition} {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Spec.specFull k) (p : P) :
    ∀ (e : Valuation M) (m : M), (normalize k p).interpret I e m ↔ p.interpret I e m := by
  induction p with
  | application f a ihf iha =>
    intro e m
    refine (canonApp_interp hI (normalize k f) (normalize k a) e m).trans ?_
    simp only [Pattern.interpret, ihf, iha]
  | implication p q ihp ihq => intro e m; simp only [normalize, Pattern.interpret, ihp, ihq]
  | existential x p ih => intro e m; simp only [normalize, Pattern.interpret, ih]
  | mu X p ih => intro e m; simp only [normalize, Pattern.interpret, ih]
  | evar | svar | symbol | bottom => exact fun _ _ => Iff.rfl

private def stepItem (k : Kore.Definition) (row : Nat × Kore.Axiom) : Item :=
  Spec.axiomItem k ⟨row.1, "kk:t02-step-successors", row.2⟩

/-- Match a rule item against the settled step sentence after canonicalizing its infinity literals. -/
def ruleMatch (k : Kore.Definition) (it : Item) : Bool :=
  it.rule == "T-axiom" && ((psymsAcc it.pat []).any fun
    | .dv l => (Spec.infinityValue? l).isSome
    | _ => false) &&
  (Spec.stepSpec k).any fun row => match row.2.pattern with
    | .rewrites .. =>
      ((dvLitsOf row.2.pattern).any fun l => (Spec.infinityValue? l).any (fun v => l != v.text)) &&
        Rename.renLeB (normalize k (stepItem k row).pat) it.pat
    | _ => false

theorem ruleMatch_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} {it : Item} (h : ruleMatch k it = true) (hI : I ⊧ᴵP Spec.specFull k) :
    I ⊧ᴵ it.pat := by
  unfold ruleMatch at h
  obtain ⟨row, hm, hrow⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  split at hrow <;> try contradiction
  have mem : stepItem k row ∈ Spec.convSentences k := by
    simp only [Spec.convSentences, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map.mpr ⟨row, hm, by cases row; rfl⟩))))))
  have src := hI _ (.inl (.inl ⟨_, List.mem_append_right _ mem, rfl⟩))
  exact Rename.renLeB_sat (Bool.and_eq_true_iff.mp hrow).2 fun e m =>
    (normalize_interp hI _ e m).mpr (src e m)

end KCore.InfinityLiteral
