import KcoreSpec.RhsEntail

/-! Forward certificates for guarded rewrite sentences. -/
namespace KCore.RuleEntail
open ML KoreAML Rename TieAlpha

/-- A rewrite at its configuration sort, under the guards on its free variables. -/
structure Rewrite where
  guards : P
  sort : P
  lhs : P
  rhs : P

def Rewrite.pat (r : Rewrite) : P :=
  r.guards ⇒ (sRewrites r.sort r.lhs r.rhs ≡ inhOf r.sort)

private def decode (p : P) : Option Rewrite := do
  let .implication gs body := p | none
  let (rew, .application (.symbol .inh) s) ← eqParts body | none
  let (_, neg, .application (.symbol .next) rhs) ← orParts rew | none
  let (lhs, _) ← notParts neg
  return ⟨gs, s, lhs, rhs⟩

/-- Recover the four operands and check the complete translation. -/
def rewrite? (p : P) : Option Rewrite :=
  (decode p).filter (fun r => r.pat == p)

theorem rewrite?_pat {p : P} {r : Rewrite} (h : rewrite? p = some r) : r.pat = p :=
  beq_iff_eq.mp (Option.filter_eq_some_iff.mp h).2

private def falseEquality (k : Kore.Definition) (p : P) : Bool := Id.run do
  let some (.application (.application (.application (.symbol .ceil) (.symbol (.sort b)))
    (.symbol (.sort s))) _, _) := notParts p | return false
  let B := sym (.sort b)
  return RhsEntail.declared k b && RhsEntail.declared k s && RhsEntail.hookedBool k b &&
    p == sEquals B (sym (.sort s)) (sym (.dv "false") ⬝ B) (sym (.dv "true") ⬝ B)

private theorem falseEquality_empty {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {p : P} (h : falseEquality k p = true)
    (e : Valuation M) (v : M) : ¬ p.interpret I e v := by
  unfold falseEquality at h
  dsimp only [Id.run, pure, Pure.pure] at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hb, hs⟩, hook⟩, rfl⟩ := h
  exact RhsEntail.falseEnsures hI hb hs hook e v

/-- A false conjunct, including one under the definedness guard of a rule. -/
private def impossible (k : Kore.Definition) (lhs : P) : Bool :=
  (conjOps acFuel lhs).any fun p =>
    falseEquality k p || match p with
      | .application (.application (.application (.symbol .ceil) _) _) arg =>
        (conjOps acFuel arg).any (falseEquality k)
      | _ => false

private theorem impossible_empty {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} (hI : I ⊧ᴵP Spec.specFull k) {p : P} (h : impossible k p = true)
    (e : Valuation M) (v : M) : ¬ p.interpret I e v := by
  obtain ⟨a, ha, hf⟩ := List.any_eq_true.mp h
  intro hv
  have h₁ := (conjOps_interp v _ _).mp hv a ha
  rcases Bool.or_eq_true_iff.mp hf with hf | hf
  · exact falseEquality_empty hI hf e v h₁
  · split at hf <;> try contradiction
    obtain ⟨b, hb, h₂⟩ := List.any_eq_true.mp hf
    obtain ⟨_, x, _, hx, _⟩ := interp_app.mp h₁
    exact falseEquality_empty hI h₂ e x ((conjOps_interp x _ _).mp hx b hb)

/-- A guarded rewrite whose left side cannot match any configuration. -/
def ruleEntailed (k : Kore.Definition) (it : Item) : Bool :=
  it.rule == "T-axiom" && (rewrite? it.pat).any fun r => impossible k r.lhs

/-- Every rewrite certified here holds in each model of the specification. -/
theorem ruleEntailed_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {k : Kore.Definition} {it : Item} (h : ruleEntailed k it = true)
    (hI : I ⊧ᴵP Spec.specFull k) : I ⊧ᴵ it.pat := by
  simp only [ruleEntailed, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨_, r, hr, hi⟩ := h
  rw [← rewrite?_pat hr]
  intro e m _
  apply (interp_equal (defOK_of fun x => hI _ (.inl (.inr ⟨x, rfl⟩)))).mpr
  intro v
  exact interp_sImp.trans ⟨And.left, fun hv => ⟨hv, fun hl => (impossible_empty hI hi e v hl).elim⟩⟩

end KCore.RuleEntail
