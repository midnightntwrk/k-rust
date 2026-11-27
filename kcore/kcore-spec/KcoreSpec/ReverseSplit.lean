import KcoreSpec.TieFR
import KcoreSpec.FaithfulStep

set_option autoImplicit false

namespace KCore.Reverse

open ML KoreAML Faithful KoreAML.TieFR

/-- Pointwise inclusion under the actual sorted variable guards, through applications. -/
private def guardedArg (ws : List P) (p q : P) : Bool :=
  p == q || match p, q with
  | .evar x, b => ws.contains (x ∈∈ b)
  | .application f a, .application g b => guardedArg ws f g && guardedArg ws a b
  | _, _ => false

private theorem guardedArg_sound {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I)
    {ws : List P} {e : Valuation M} {m : M} (hw : ∀ w ∈ ws, w.interpret I e m) :
    ∀ {p q : P}, guardedArg ws p q = true → ∀ a, p.interpret I e a → q.interpret I e a := by
  intro p
  induction p with
  | _ =>
    intro q h a ha
    unfold guardedArg at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact beq_iff_eq.mp h ▸ ha
    all_goals try contradiction
    all_goals first
      | exact (interp_evar.mp ha) ▸ ((interp_member hD).mp (hw _ (List.contains_iff_mem.mp h)))
      | cases q <;> try contradiction
        rename_i g b
        obtain ⟨hf, hb⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨x, y, hx, hy, hxy⟩ := ha
        exact ⟨x, y, by solve_by_elim, by solve_by_elim, hxy⟩

private def sortPat (c : Semantics) (s : Srt) : P := sym (.sort ("Sort" ++ c.sortName s))

private def sortedAlt (c : Semantics) (ws : List P) (s : Srt) (p : P) : Bool :=
  guardedArg ws p (inhOf (sortPat c s)) || (kernelSyms c).any fun k =>
    k.result == s && guardedArg ws p (appList (symHead c k.name)
      ((k.args.map c.sortName).map fun n => inhOf (trSort [] (srt n))))

private theorem sortedAlt_sound {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    {c : Semantics} (hI : I ⊧ᴵP Γ c) {ws : List P} {e : Valuation M} {m : M}
    (hw : ∀ w ∈ ws, w.interpret I e m) {s : Srt} {p : P} (h : sortedAlt c ws s p = true)
    {a : M} (ha : p.interpret I e a) : (inhOf (sortPat c s)).interpret I e a := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact guardedArg_sound (defOK hI) hw h a ha
  · obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
    obtain ⟨hs, hp⟩ := Bool.and_eq_true_iff.mp h
    rw [← beq_iff_eq.mp hs]
    exact symArity_at hI hk e a (guardedArg_sound (defOK hI) hw hp a ha)

/-- The two alternatives in a written disjunction and the numbered result sort
whose carrier contains them. The image retains the source axiom's guards. -/
structure BinarySplit where
  ax : Kore.Axiom
  r : EVar
  result : Srt
  premise : P
  lhs : P
  first : P
  second : P

namespace BinarySplit

private def image (b : BinarySplit) (c : Semantics) (prem rhs : P) : P :=
  eqnPat (guardsOf b.ax) b.r prem (sortPat c b.result) b.lhs rhs

def target (b : BinarySplit) (c : Semantics) : P :=
  let S := sortPat c b.result
  b.image c b.premise (sAnd (sOr S b.first b.second) (sTop S))

private def active (b : BinarySplit) (c : Semantics) (x : P) := sCeil (sortPat c b.result) (.evar b.r) x

private def clause (b : BinarySplit) (c : Semantics) (x : P) : P :=
  b.image c (sAnd b.premise (b.active c x)) (sAnd x (sTop (sortPat c b.result)))

private def lastPrem (b : BinarySplit) (c : Semantics) : P :=
  sAnd b.premise (sAnd (sNot (.evar b.r) (b.active c b.first)) (sNot (.evar b.r) (b.active c b.second)))

private def lastRhs (b : BinarySplit) (c : Semantics) : P :=
  let B := trSort [] (srt "Bool")
  sAnd b.first (sEquals B (sortPat c b.result) (sym (.dv "false") ⬝ B) (sym (.dv "true") ⬝ B))

/-- Check all three core images, including the equation that applies when neither
alternative has a witness. -/
def checked (b : BinarySplit) (c : Semantics) (check : P → Bool) : Bool :=
  b.result < nRegSorts + c.sortNames.length && (guardsOf b.ax).contains (sortGuard b.r) &&
    sortedAlt c (guardsOf b.ax) b.result b.first && sortedAlt c (guardsOf b.ax) b.result b.second &&
    check (b.clause c b.first) && check (b.clause c b.second) && check (b.image c (b.lastPrem c) (b.lastRhs c))

theorem checked_sound {b : BinarySplit} {c : Semantics} {check : P → Bool}
    (h : b.checked c check = true) (valid : ∀ p, check p = true → Γ c ⊧ p) : Γ c ⊧ b.target c := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hr⟩, h₁⟩, h₂⟩, hc₁⟩, hc₂⟩, hn⟩ := h
  intro M _ I hI
  obtain ⟨σ, hσ, hsort⟩ := sortSing hI hs
  have hS : SortAt I (sortPat c b.result) σ := ⟨fun _ => hσ, hsort, rfl⟩
  let alts := [b.first, b.second]
  have hin (e : Valuation M) (m : M) (hat : At I (guardsOf b.ax) b.r e m) (x : P) (hx : x ∈ alts)
      (a : M) (ha : x.interpret I e a) : Inh I σ a := by
    have hb : sortedAlt c (guardsOf b.ax) b.result x = true := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h₁
      · exact List.mem_singleton.mp hx ▸ h₂
    exact (interp_inhOf_of (hS.den e)).mp (sortedAlt_sound hI hat.1 hb ha)
  have hD := defOK hI
  have hceil := sat_sigItem hI sig_ceilDef
  have hd {e : Valuation M} {m : M} (hat : At I (guardsOf b.ax) b.r e m) {x : P} (hx : x ∈ alts) :
      (b.active c x).interpret I e m ↔ ∃ a, x.interpret I e a := by
    rw [active, interp_sCeil hD hceil (hS.den e) (fun _ => interp_evar) hsort
      (isSort_of_at hD hr hat) (hin e m hat x hx)]
    exact ⟨And.left, fun he => ⟨he, hat.2⟩⟩
  let Q := fun x => sAnd b.premise (b.active c x)
  have readings : Readings I (guardsOf b.ax) b.r σ b.premise
      (sAnd (sOr (sortPat c b.result) b.first b.second) (sTop (sortPat c b.result)))
      alts id (fun _ _ => True) Q (b.lastPrem c) := {
    inSort := hin
    clause := by
      intro e m hat x hx
      simp only [Q, interp_sAnd, hd hat hx, id, and_true]
    none := by
      intro e m hat
      have hR : ∀ a, (Pattern.evar b.r : P).interpret I e a ↔ a = e.evalEvar b.r := fun _ => interp_evar
      simp only [lastPrem, interp_sAnd, interp_sNot, hd hat (List.mem_cons_self ..),
        hd hat (List.mem_cons_of_mem _ (List.mem_singleton_self _)), interp_inhOf_of hR,
        hat.2, and_true, alts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, id]
    rhs := by
      intro e m hat a ha
      simp only [interp_sAnd, interp_sOr, interp_sTop hD hS.closed, interp_inhOf_of (hS.den e),
        ha, true_and, and_true, alts, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, id] }
  apply text_of_split (BN := b.lastRhs c) hD hceil hS hr (guardsOf_pred hD b.ax) readings
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact valid _ hc₁ hI
    · obtain rfl := List.mem_singleton.mp hx
      exact valid _ hc₂ hI
  · exact valid _ hn hI
  · exact noneEmpty_of_sub (x₁ := b.first) (List.mem_cons_self ..) (fun _ _ _ => trivial)
      (fun _ _ _ _ ha => (interp_sAnd.mp ha).1)

end BinarySplit

/-- Read the disjuncts from the emitted axiom. Compare its entire translated
pattern before using the split, so aliases, sorting and any outer priority guard are retained. -/
def splitImage? (c : Semantics) (ax : Kore.Axiom) : Option BinarySplit := do
  let .implies _ prem (.equals S _ f (.and _ [.or _ [a, b], .top _])) := ax.pattern | none
  let tbl := tableOf ax.sortVars ax.pattern
  let s ← (kernelSorts c).find? fun n => trSort tbl S == sortPat c n
  let translate := tr ⟨tbl, []⟩
  return ⟨ax, tbl.ev (sortVarKey Rv), s, translate prem, translate f, translate a, translate b⟩

end KCore.Reverse
