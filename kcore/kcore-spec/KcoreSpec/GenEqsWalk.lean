/-
  A walk of the theory's lists: every item of `Γc c ∪ Γstep c` that a list holds is rooted, and the
  symbols it names are the semantics' own (`c.symName f`), `inj`, or the head of a symbol of the
  semantics named as an instance (`instDecode?`).

  - **Good patterns (`good ok`).** A pattern whose applications have a rooted left side (`rootedB`)
    and whose symbols `.symbol n` have names that `ok` accepts.
  - **The translation (`good_tr`).** The translation of a KORE pattern whose application heads `ok`
    accepts (`kok ok`) is good: `tr` writes an application as a chain from its head symbol applied
    to the sort arguments and the arguments, and every connective as a pattern of applications of
    `⌈_⌉`, `⟦_⟧`, `•` and `ceil` to its operands; `ν` substitutes a good pattern for a set variable,
    which keeps a pattern good (`good_subst`).
  - **The KORE the semantics writes (`kok_term`, ...).** Its terms, conditions, premises,
    equations and rules apply `c.symName f`, `inj` or the head of an instance-named symbol only.
  - **The lists (`good_lists`).** Every item of the signature, the constructors, the functions, the
    rules, the step's closure, the collections and Bool's closure is good where `ok` accepts every
    `c.symName f`, `inj` and the head of every instance-named symbol (`HeadsOK`).

  Consequences:
  - `rootedListsB_holds`: `rootedListsB c` for every `c` (at `ok` accepting every name), the
    premise `hr` of `model_with_eqns`.
  - `nameFreeB_of_unnumbered`: `nameFreeB c ns` for names that are no symbol's of the semantics,
    none of them `inj`, `Lblite` or the head of an instance-named symbol
    (`Semantics.instHeadFree`); with `nameFree_of_decided`, `premise_symbols`: every symbol a
    premise holds is named by a symbol of the semantics, or is `inj`, `Lblite` or such a head.
  - At the account's arm for generated equations (`genEqClassOK_cases`): a constructor argument's
    projection it accepts is free of the theory and resolves to no constant
    (`nameFree_of_argProj`, `argProj_free_of_genEqClassOK`), and `model_with_eqns_argProj` is
    `model_with_eqns_step` at such names with no decided premise; a sort's projection that
    `predProjOK?` accepts is free where the registry numbers no symbol of its name
    (`sortProj_free_of_predProjOK`), and one the arm accepts (`predProjAcc`, which decides `freeB` at
    a registry-numbered name) is free and resolves to no constant (`sortProj_free_of_predProjAcc`).
-/
import KcoreSpec.GenEqsNames

set_option autoImplicit false

namespace KCore

open ML Faithful

namespace GenEqs

namespace Walk

open KoreAML (P)

variable {ok : String → Bool}

/-! ## The KORE the semantics writes -/

/-- `ok` accepts the name of every symbol of the semantics, `inj`, and the head of every symbol
whose name the decoder reads as an instance (`instDecode?`): the heads `symApp` writes. -/
def HeadsOK (c : Semantics) (ok : String → Bool) : Prop :=
  (∀ f, ok (c.symName f) = true) ∧ ok "inj" = true ∧
    ∀ f h xs, instDecode? (c.symName f) = some (h, xs) → ok h = true

/-- `ok` accepts the head `symApp` writes for a symbol. -/
theorem HeadsOK.head {c : Semantics} {ok : String → Bool} (H : HeadsOK c ok) {f : Sym} {h : String}
    {xs : List String} (hw : ∀ ps, symApp c f ps = .app ⟨⟨h⟩⟩ (xs.map KoreAML.srt) ps) : ok h = true := by
  obtain ⟨h', xs', hof, hw'⟩ := symApp_head c f
  obtain ⟨rfl, rfl⟩ := symApp_writes_eq_iha hw hw'
  rcases hof with ⟨-, rfl⟩ | ⟨-, hd⟩
  · exact H.1 f
  · exact H.2.2 f _ _ hd

/-- A sentence that is an axiom has a pattern whose heads `ok` accepts. -/
def sok (ok : String → Bool) : Kore.Sentence → Bool
  | .axiom a => kok ok a.pattern
  | _ => true

theorem kokL_append (a b : List Kore.Pattern) : kokL ok (a ++ b) = (kokL ok a && kokL ok b) := by
  induction a with
  | nil => simp [kokL]
  | cons p ps ih => simp [kokL, ih, Bool.and_assoc]

theorem kokL_of (l : List Kore.Pattern) (h : ∀ p ∈ l, kok ok p = true) : kokL ok l = true :=
  (kokL_iff l).mpr h

theorem kokL_vars (xs : List Kore.EVar) : kokL ok (KoreAML.vars xs) = true :=
  kokL_of _ fun p hp => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    rfl

theorem kok_foldr_exist {α : Type} (s : Kore.KSort) (g : α → Kore.EVar) (body : Kore.Pattern) :
    ∀ (l : List α), kok ok (l.foldr (fun v p => .exist s (g v) p) body) = kok ok body
  | [] => rfl
  | _ :: l => by rw [List.foldr_cons, kok]; exact kok_foldr_exist s g body l

theorem kok_existsAll (s : Kore.KSort) (bs : List Kore.EVar) (body : Kore.Pattern) :
    kok ok (KoreAML.existsAll s bs body) = kok ok body :=
  kok_foldr_exist s (fun b => b) body bs

theorem kok_anyOf : ∀ (l : List Kore.Pattern), (∀ p ∈ l, kok ok p = true) → kok ok (KoreAML.anyOf l) = true
  | [], _ => rfl
  | p :: l, h => by
    simp only [KoreAML.anyOf, kok, kokL, h p (List.mem_cons_self ..),
      kok_anyOf l (fun x hx => h x (List.mem_cons_of_mem _ hx)), Bool.and_self]

theorem kok_anyOfC (S : Kore.KSort) : ∀ (l : List Kore.Pattern), (∀ p ∈ l, kok ok p = true) →
    kok ok (anyOfC S l) = true
  | [], _ => rfl
  | p :: l, h => by
    simp only [anyOfC, kok, kokL, h p (List.mem_cons_self ..),
      kok_anyOfC S l (fun x hx => h x (List.mem_cons_of_mem _ hx)), Bool.and_self]

theorem kok_argsConj : ∀ (i : Nat) (l : List (String × Kore.Pattern)), (∀ x ∈ l, kok ok x.2 = true) →
    kok ok (KoreAML.argsConj i l) = true
  | _, [], _ => rfl
  | i, (s, p) :: rest, h => by
    simp only [KoreAML.argsConj, kok, kokL, KoreAML.ev, h (s, p) (List.mem_cons_self ..),
      kok_argsConj (i + 1) rest (fun x hx => h x (List.mem_cons_of_mem _ hx)), Bool.and_self]

section Sem

variable {c : Semantics}

mutual
theorem kok_term (H : HeadsOK c ok) (vs : List KoreAML.Var) : ∀ (t : Term), kok ok (Term.kore c vs t) = true
  | .var _ => by rw [Term.kore]; rfl
  | .app f ts => by
    obtain ⟨h, xs, -, hw⟩ := symApp_head c f
    rw [kore_app, hw]
    simp only [kok, H.head hw, kok_terms H vs ts, Bool.and_self]
  | .inj a b t => by
    rw [Term.kore]
    simp only [KoreAML.injP, kok, kokL, H.2.1, kok_term H vs t, Bool.and_self]
  | .as t i => by
    rw [Term.kore]
    simp only [kok, kokL, kok_term H vs t, KoreAML.varAt, Bool.and_self]
  | .dv _ _ => by rw [Term.kore]; rfl
theorem kok_terms (H : HeadsOK c ok) (vs : List KoreAML.Var) : ∀ (ts : List Term),
    kokL ok (Term.koreList c vs ts) = true
  | [] => by rw [Term.koreList]; rfl
  | t :: ts => by rw [Term.koreList, kokL, kok_term H vs t, kok_terms H vs ts]; rfl
end

theorem kok_terms_mem (H : HeadsOK c ok) (vs : List KoreAML.Var) (ts : List Term) :
    ∀ p ∈ Term.koreList c vs ts, kok ok p = true :=
  (kokL_iff _).mp (kok_terms H vs ts)

theorem kok_reqPat (H : HeadsOK c ok) (S : Kore.KSort) (vs : List KoreAML.Var) (r : Option Term) :
    kok ok (reqPat c S (r.map (Term.kore c vs))) = true := by
  cases r with
  | none => rfl
  | some t => simp only [Option.map_some, reqPat, kok, kok_term H vs t, Bool.and_true]

theorem kok_cond (H : HeadsOK c ok) (S : Kore.KSort) : ∀ (p : Cond) (vs : List KoreAML.Var),
    kok ok (Cond.kore c vs S p) = true
  | .top, _ => rfl
  | .bot, _ => rfl
  | .not p, vs => by rw [Cond.kore, kok]; exact kok_cond H S p vs
  | .and p q, vs => by
    simp only [Cond.kore, kok, kokL, kok_cond H S p vs, kok_cond H S q vs, Bool.and_self]
  | .or p q, vs => by
    simp only [Cond.kore, kok, kokL, kok_cond H S p vs, kok_cond H S q vs, Bool.and_self]
  | .implies p q, vs => by
    simp only [Cond.kore, kok, kok_cond H S p vs, kok_cond H S q vs, Bool.and_self]
  | .ceil _ t, vs => by simp only [Cond.kore, kok, kok_term H vs t]
  | .equals _ t u, vs => by simp only [Cond.kore, kok, kok_term H vs t, kok_term H vs u, Bool.and_self]
  | .mem _ t u, vs => by simp only [Cond.kore, kok, kok_term H vs t, kok_term H vs u, Bool.and_self]
  | .exMatch ys s p t body, vs => by
    simp only [Cond.kore, kok_existsAll, kok, kokL, kok_term H, kok_cond H S body, Bool.and_self]
  | .ex _ body, vs => by simp only [Cond.kore, kok]; exact kok_cond H S body _
  | .all _ body, vs => by simp only [Cond.kore, kok]; exact kok_cond H S body _

theorem kok_condConj (H : HeadsOK c ok) (vs : List KoreAML.Var) (S : Kore.KSort) (p : Cond) :
    kokL ok (Cond.conj c vs S p) = true := by
  unfold Cond.conj
  split
  · rfl
  · simp only [kokL, kok_cond H S p vs, Bool.and_self]

theorem kok_premise (H : HeadsOK c ok) (vs : List KoreAML.Var) (args : List String) (req : Option Term)
    (pats : List Term) : kok ok (premise c args (req.map (Term.kore c vs)) (Term.koreList c vs pats)) = true := by
  simp only [premise, kok, kokL, kok_reqPat H, Bool.true_and, Bool.and_true]
  exact kok_argsConj 0 _ fun x hx => kok_terms_mem H vs pats x.2 (List.of_mem_zip hx).2

theorem kok_withPre (H : HeadsOK c ok) (vs : List KoreAML.Var) (cl : Clause) {prem : Kore.Pattern}
    (hp : kok ok prem = true) : kok ok (withPre c vs cl prem) = true := by
  unfold withPre
  split
  · exact hp
  · simp only [kok, kokL, hp, kok_cond H, Bool.and_self]

theorem kok_exclusion (H : HeadsOK c ok) (f : Fn) (cl : Clause) (cp : ClausePres) :
    kok ok (exclusion c f cl cp) = true := by
  unfold exclusion
  rw [kok_existsAll]
  exact kok_withPre H _ cl (kok_premise H _ _ _ _)

theorem kok_clauseRhs (H : HeadsOK c ok) (f : Fn) (cl : Clause) :
    kok ok (clauseRhs c f cl).1 = true ∧ kok ok (clauseRhs c f cl).2 = true := by
  unfold clauseRhs
  split
  · exact ⟨kok_term H _ _, kok_reqPat H _ _ _⟩
  · refine ⟨?_, rfl⟩
    rw [kok_foldr_exist]
    simp only [kok, kokL_append, kokL, kok_term H, kok_reqPat H, kok_condConj H, Bool.and_self]

theorem sok_eqnSentence (H : HeadsOK c ok) (f : Fn) {prem rhs ens : Kore.Pattern} (h1 : kok ok prem = true)
    (h2 : kok ok rhs = true) (h3 : kok ok ens = true) : sok ok (eqnSentence c f prem rhs ens) = true := by
  have hs : kok ok (symApp c f.label (KoreAML.vars (KoreAML.numbered "X" 0 (f.args.map c.sortName)))) = true := by
    obtain ⟨h, xs, -, hw⟩ := symApp_head c f.label
    rw [hw]
    simp only [kok, H.head hw, kokL_vars, Bool.and_self]
  simp only [eqnSentence, KoreAML.equationAt, KoreAML.axiomR, sok, kok, kokL, hs, h1, h2, h3, Bool.and_self]

theorem sok_prioEquation (H : HeadsOK c ok) (f : Fn) (cl : Clause) : sok ok (prioEquation c f cl) = true := by
  have hr := kok_clauseRhs H f cl
  unfold prioEquation clauseEquation competingEquation
  split
  · exact sok_eqnSentence H f (kok_withPre H _ cl (kok_premise H _ _ _ _)) hr.1 hr.2
  · refine sok_eqnSentence H f ?_ hr.1 hr.2
    simp only [kok, kokL, kok_withPre H _ cl (kok_premise H _ _ _ _), Bool.and_true]
    exact kok_anyOf _ fun p hp => by
      obtain ⟨cl', -, rfl⟩ := List.mem_map.mp hp
      exact kok_exclusion H f cl' _

theorem kok_applies (H : HeadsOK c ok) (r : Rule) (rp : RulePres) : kok ok (applies c r rp) = true := by
  unfold applies
  rw [kok_existsAll]
  simp only [kok, kokL_append, kokL, kok_term H, kok_reqPat H, kok_condConj H, Bool.and_self]

theorem kok_ruleRight (H : HeadsOK c ok) (r : Rule) : kok ok (ruleRight c r) = true := by
  unfold ruleRight
  rw [kok_foldr_exist]
  simp only [kok, kokL_append, kokL, kok_term H, kok_reqPat H, kok_condConj H, Bool.and_self]

theorem kok_prioRuleK (H : HeadsOK c ok) (r : Rule) : kok ok (prioRuleK c r) = true := by
  have hR := kok_ruleRight H r
  unfold prioRuleK
  dsimp only
  split
  · simp only [kok, kokL_append, kokL, kok_term H, kok_reqPat H, kok_condConj H, hR, Bool.and_self]
  · simp only [kok, kokL_append, kokL, kok_term H, kok_reqPat H, kok_condConj H, hR, Bool.and_self,
      Bool.and_true]
    exact kok_anyOfC _ _ fun p hp => by
      obtain ⟨r', -, rfl⟩ := List.mem_map.mp hp
      exact kok_applies H r' _

end Sem

/-! ## The items of the theory's lists -/

theorem good_sortP (n : String) : good ok (sortP n) = true := rfl
theorem good_consSortP (n : String) : good ok (KoreAML.Cons.sortP n) = true := rfl
theorem chainB_symP (n : String) : chainB (symP n) = true := rfl
theorem good_symP {n : String} (h : ok n = true) : good ok (symP n) = true := h

theorem good_kernelItems (ss : List Kore.Sentence) (h : ∀ s ∈ ss, sok ok s = true) :
    ∀ it ∈ kernelItems ss, good ok it.pat = true := by
  intro it hit
  unfold kernelItems at hit
  obtain ⟨s, hs, hs'⟩ := List.mem_filterMap.mp hit
  have hk := h s hs
  cases s <;> simp only [Option.some.injEq, reduceCtorEq] at hs'
  subst hs'
  exact good_trAxiom _ _ _ hk

/-- A generator's head is accepted. -/
def genOK (ok : String → Bool) : KoreAML.Gen → Bool
  | .ctor k => ok k.name
  | .inj _ => ok "inj"

theorem good_genPat (N : String) (g : KoreAML.Gen) (hg : genOK ok g = true) (args : List P)
    (ha : ∀ a ∈ args, good ok a = true) : good ok (KoreAML.Cons.genPat N g args) = true := by
  cases g with
  | ctor k => exact (good_appList args (KoreAML.sym (.symbol k.name)) rfl hg ha).2
  | inj A =>
    refine (good_appList _ (KoreAML.sym (.symbol "inj")) rfl hg ?_).2
    intro a hm
    rcases List.mem_append.mp hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rfl
    · exact ha a hm

theorem good_evars (xs : List EVar) : ∀ a ∈ xs.map (.evar : EVar → P), good ok a = true := by
  intro a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  rfl

theorem good_memGuards (xs : List EVar) (ss : List String) :
    ∀ g ∈ KoreAML.Cons.memGuards xs ss, good ok g = true := by
  intro g hg
  obtain ⟨⟨x, s⟩, -, rfl⟩ := List.mem_map.mp hg
  simp only [good_member, good_inhOf]; rfl

theorem good_liesP (hi : ok "inj" = true) (A B : String) (x : P) (hx : good ok x = true) (z : EVar) :
    good ok (KoreAML.Cons.liesP A B x z) = true := by
  simp only [KoreAML.Cons.liesP, good_sExists, good_eq, hx, good_consSortP, Bool.true_and]
  exact (good_appList _ (KoreAML.sym (.symbol "inj")) rfl hi (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> rfl)).2

theorem good_uncoveredP (hi : ok "inj" = true) (bs : List String) (covs : List (List String)) (x : List EVar)
    (z : EVar) : good ok (KoreAML.Cons.uncoveredP bs covs x z) = true := by
  refine good_conjList _ fun φ hφ => ?_
  obtain ⟨as, -, rfl⟩ := List.mem_map.mp hφ
  refine good_disjList _ fun ψ hψ => ?_
  obtain ⟨⟨⟨A, B⟩, xi⟩, -, he⟩ := List.mem_filterMap.mp hψ
  dsimp only at he
  split at he
  · cases he
  · cases he
    rw [good_neg]
    exact good_liesP hi A B _ rfl z

theorem kok_noJunk (N : String) : ∀ (seen : List (String × List String)) (gs : List KoreAML.Gen),
    (∀ g ∈ gs, genOK ok g = true) → ok "inj" = true → kokL ok (KoreAML.noJunkDisjuncts N seen gs) = true
  | _, [], _, _ => rfl
  | seen, .ctor k :: gs, h, hi => by
    rw [KoreAML.noJunkDisjuncts]
    split
    rename_i xs seen' _
    rw [kokL, kok_existsAll, kok_noJunk N seen' gs (fun g hg => h g (List.mem_cons_of_mem _ hg)) hi]
    simp only [kok, KoreAML.ap, kokL_vars, Bool.and_true]
    exact h _ (List.mem_cons_self ..)
  | seen, .inj a :: gs, h, hi => by
    rw [KoreAML.noJunkDisjuncts]
    split
    rename_i n seen' _
    rw [kokL, kok_noJunk N seen' gs (fun g hg => h g (List.mem_cons_of_mem _ hg)) hi]
    simp only [kok, KoreAML.injP, kokL, hi, Bool.and_self]

theorem good_injApp (hi : ok "inj" = true) {a b φ : P} (ha : good ok a = true) (hb : good ok b = true)
    (hφ : good ok φ = true) : good ok (KoreAML.appList (KoreAML.sym (.symbol "inj")) [a, b, φ]) = true :=
  (good_appList _ (KoreAML.sym (.symbol "inj")) rfl hi (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hφ)).2

section Items

variable {c : Semantics}

theorem genOK_toK (H : HeadsOK c ok) (g : Gen) : genOK ok (Gen.toK c g) = true := by
  cases g with
  | ctor k => exact H.1 k.name
  | inj _ => exact H.2.1

theorem good_symArityItem (H : HeadsOK c ok) (k : CtorSig) : good ok (symArityItem c k).pat = true := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c k.name
  rw [symArityItem_of_symApp hw, instHeadP_appList_irs]
  simp only [good_included, good_inhOf, good_sortP, Bool.and_true]
  have hh := good_appList (xs.map sortP) (KoreAML.sym (.symbol h)) rfl (H.head hw) (fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    rfl)
  refine (good_appList _ _ hh.1 hh.2 ?_).2
  intro a ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
  rfl

theorem good_sigItems (H : HeadsOK c ok) : ∀ it ∈ sigItems c, good ok it.pat = true := by
  intro it hit
  simp only [sigItems, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hit
  rcases hit with (((rfl | ⟨s, -, rfl⟩) | ⟨k, -, rfl⟩) | (rfl | rfl | rfl))
  · simp [KoreAML.definednessItem, definedness, good_forall]
  · simp only [KoreAML.sortConstantItem, sortDeclOf, List.map_nil, KoreAML.guarded, KoreAML.appList,
      good_sExists, good_eq]; rfl
  · exact good_symArityItem H k
  · rfl
  · rfl
  · simp only [KoreAML.nextArityItem]
    refine good_guarded _ _ (fun g hg => ?_) ?_
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
      rfl
    · rw [good_included, good_sNext, good_inhOf, good_trSort]; rfl

theorem good_genItem_parts (H : HeadsOK c ok) {N : String} (g : Gen) (xs : List EVar) :
    good ok (KoreAML.Cons.genPat N (Gen.toK c g) (xs.map .evar)) = true :=
  good_genPat _ _ (genOK_toK H g) _ (good_evars _)

theorem good_funItem (H : HeadsOK c ok) (N : String) (g : Gen) :
    good ok (KoreAML.Cons.funItem N (Gen.toK c g)).pat = true := by
  simp only [KoreAML.Cons.funItem]
  refine good_guarded _ _ (good_memGuards _ _) ?_
  rw [good_sExists, good_eq, good_genItem_parts H]; rfl

theorem good_funUncItem (H : HeadsOK c ok) (N : String) (g : Gen) (covs : List (List String)) :
    good ok (KoreAML.Cons.funUncItem N (Gen.toK c g) covs).pat = true := by
  simp only [KoreAML.Cons.funUncItem]
  refine good_guarded _ _ (fun x hx => ?_) ?_
  · rcases List.mem_append.mp hx with hx | hx
    · exact good_memGuards _ _ x hx
    · rw [List.mem_singleton.mp hx]; exact good_uncoveredP H.2.1 _ _ _ _
  · rw [good_sExists, good_eq, good_genItem_parts H]; rfl

theorem good_eqConj (xs ys : List EVar) :
    good ok (KoreAML.conjList ((xs.zip ys).map fun (a, b) => (.evar a ≡ .evar b : P))) = true :=
  good_conjList _ (fun φ hφ => by
    obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.mp hφ
    rw [good_eq]; rfl)

theorem good_injItem (H : HeadsOK c ok) (N : String) (g : Gen) :
    good ok (KoreAML.Cons.injItem N (Gen.toK c g)).pat = true := by
  simp only [KoreAML.Cons.injItem]
  refine good_guarded _ _ (fun x hx => ?_) ?_
  · rcases List.mem_append.mp hx with hx | hx
    · exact good_memGuards _ _ x hx
    · exact good_memGuards _ _ x hx
  · rw [good_imp, good_eq, good_genItem_parts H, good_genItem_parts H, good_eqConj]; rfl

theorem good_injUncItem (H : HeadsOK c ok) (N : String) (g : Gen) (covs : List (List String)) :
    good ok (KoreAML.Cons.injUncItem N (Gen.toK c g) covs).pat = true := by
  simp only [KoreAML.Cons.injUncItem]
  refine good_guarded _ _ (fun x hx => ?_) ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((hx | hx) | rfl | rfl)
    · exact good_memGuards _ _ x hx
    · exact good_memGuards _ _ x hx
    · exact good_uncoveredP H.2.1 _ _ _ _
    · exact good_uncoveredP H.2.1 _ _ _ _
  · rw [good_imp, good_eq, good_genItem_parts H, good_genItem_parts H, good_eqConj]; rfl

theorem good_distItem (H : HeadsOK c ok) (N : String) (g g' : Gen) :
    good ok (KoreAML.Cons.distItem N (Gen.toK c g) (Gen.toK c g')).pat = true := by
  simp only [KoreAML.Cons.distItem, KoreAML.notEqual]
  refine good_guarded _ _ (fun x hx => ?_) ?_
  · rcases List.mem_append.mp hx with hx | hx
    · exact good_memGuards _ _ x hx
    · exact good_memGuards _ _ x hx
  · rw [good_neg, good_eq, good_genItem_parts H, good_genItem_parts H]; rfl

theorem good_distUncItem (H : HeadsOK c ok) (N : String) (g g' : Gen) (ug ug' : Option (List (List String))) :
    good ok (KoreAML.Cons.distUncItem N (Gen.toK c g) (Gen.toK c g') ug ug').pat = true := by
  simp only [KoreAML.Cons.distUncItem, KoreAML.notEqual]
  refine good_guarded _ _ (fun x hx => ?_) ?_
  · simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact good_memGuards _ _ x hx
    · exact good_memGuards _ _ x hx
    · split at hx
      · rw [List.mem_singleton.mp hx]; exact good_uncoveredP H.2.1 _ _ _ _
      · cases hx
    · split at hx
      · rw [List.mem_singleton.mp hx]; exact good_uncoveredP H.2.1 _ _ _ _
      · cases hx
  · rw [good_neg, good_eq, good_genItem_parts H, good_genItem_parts H]; rfl

theorem good_distLbItem (hi : ok "inj" = true) (N A B : String) (lbs : List String) :
    good ok (distLbItem N A B lbs).pat = true := by
  simp only [distLbItem]
  refine good_guarded _ _ (fun x hx => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  · rw [good_imp, good_eq, good_injApp hi rfl rfl rfl, good_injApp hi rfl rfl rfl]
    rw [good_disjList _ (fun φ hφ => by
      obtain ⟨C, -, rfl⟩ := List.mem_map.mp hφ
      rw [good_sExists, good_and, good_eq, good_eq, good_injApp hi rfl rfl rfl, good_injApp hi rfl rfl rfl]; rfl)]
    rfl

theorem good_consItemsK (H : HeadsOK c ok) : ∀ it ∈ consItemsK c, good ok it.pat = true := by
  have hi := H.2.1
  intro it hit
  unfold consItemsK at hit
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hit
  rcases hit with (((⟨N, -, hit⟩ | ⟨⟨a, b⟩, -, ⟨⟨_, e⟩, -, rfl⟩⟩) | ⟨o, -, ⟨kg, -, rfl⟩⟩) | hit)
  · rcases hit with ((⟨g, -, rfl⟩ | ⟨g, -, rfl⟩) | ⟨⟨g, g'⟩, -, hit⟩) | hit
    · split
      · exact good_funUncItem H _ _ _
      · exact good_funItem H _ _
    · split
      · exact good_injUncItem H _ _ _
      · exact good_injItem H _ _
    · cases g <;> cases g' <;> simp only at hit <;> split at hit <;> (try simp only [List.mem_singleton] at hit)
      · subst hit; exact good_distUncItem H _ _ _ _ _
      · subst hit; exact good_distItem H _ _ _
      · subst hit; exact good_distUncItem H _ _ _ _ _
      · subst hit; exact good_distItem H _ _ _
      · subst hit; exact good_distUncItem H _ _ _ _ _
      · subst hit; exact good_distItem H _ _ _
      · cases hit
      · split at hit <;> simp only [List.mem_singleton] at hit <;> subst hit
        · exact good_distItem H _ _ _
        · exact good_distLbItem hi _ _ _ _
    · split at hit
      · cases hit
      · rw [List.mem_singleton.mp hit]
        refine good_trAxiom [] [] ⟨0, "kernel", KoreAML.Cons.noJunkAx (c.sortName N) _⟩ ?_
        simp only [KoreAML.Cons.noJunkAx, kok]
        exact kok_noJunk _ _ _ (fun g hg' => by
          obtain ⟨g0, -, rfl⟩ := List.mem_map.mp hg'
          exact genOK_toK H g0) hi
  · simp only [KoreAML.Cons.cohItem]
    refine good_guarded _ _ (fun x hx => ?_) ?_
    · rw [List.mem_singleton.mp hx]; rfl
    · rw [good_eq, good_injApp hi rfl rfl (good_injApp hi rfl rfl rfl), good_injApp hi rfl rfl rfl]; rfl
  · simp only [KoreAML.Cons.ovlEqItem]
    have hlift : ∀ (A B : String) (φ : P), good ok φ = true →
        good ok (if (A == B) = true then φ else
          KoreAML.appList (KoreAML.sym (.symbol "inj")) [KoreAML.Cons.sortP A, KoreAML.Cons.sortP B, φ]) = true := by
      intro A B φ hφ
      split
      · exact hφ
      · exact good_injApp hi rfl rfl hφ
    refine good_guarded _ _ (good_memGuards _ _) ?_
    rw [good_eq]
    simp only [Bool.and_eq_true]
    refine ⟨(good_appList _ (KoreAML.sym (.symbol (toK c o.sig).name)) rfl (H.1 _) ?_).2,
      hlift _ _ _ (good_appList _ (KoreAML.sym (.symbol (toK c kg).name)) rfl (H.1 _) (good_evars _)).2⟩
    intro φ hφ
    obtain ⟨⟨⟨A, B⟩, xi⟩, -, rfl⟩ := List.mem_map.mp hφ
    exact hlift _ _ _ rfl
  · unfold lawItemsK at hit
    obtain ⟨k, -, hit⟩ := List.mem_flatMap.mp hit
    have hap : ∀ (ps : List Kore.Pattern), kokL ok ps = true →
        kok ok (KoreAML.ap (c.symName k.sig.name) ps) = true := fun ps hps => by
      simp only [KoreAML.ap, kok, H.1, hps, Bool.and_self]
    split at hit
    · rcases List.mem_append.mp hit with hit | hit
      · split at hit
        · rw [List.mem_singleton.mp hit]
          refine good_trAxiom _ _ _ ?_
          simp only [assocAxK, kok, KoreAML.ev]
          simp only [hap, kokL, kok, Bool.and_true]
        · cases hit
      · split at hit
        · rw [List.mem_singleton.mp hit]
          refine good_trAxiom _ _ _ ?_
          simp only [idemAxK, kok, KoreAML.ev, Bool.and_true]
          simp only [hap, kokL, kok, Bool.and_true]
        · cases hit
    · cases hit

theorem good_fnItems (H : HeadsOK c ok) : ∀ it ∈ fnItems c, good ok it.pat = true := by
  intro it hit
  obtain ⟨f, -, hit⟩ := List.mem_flatMap.mp hit
  refine good_kernelItems _ (fun s hs => ?_) it hit
  obtain ⟨cl, -, rfl⟩ := List.mem_map.mp hs
  exact sok_prioEquation H f cl

theorem good_ruleItems (H : HeadsOK c ok) : ∀ it ∈ ruleItems c, good ok it.pat = true := by
  intro it hit
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hit
  exact good_trAxiom _ _ _ (kok_prioRuleK H r)

theorem good_foldr_sExists (table : KoreAML.VarTable) : ∀ (l : List (KoreAML.VarKey × Kore.KSort)) (body : P),
    good ok body = true →
    good ok (l.foldr (fun (k, s) φ => KoreAML.sExists (table.ev k) (KoreAML.trSort table s) φ) body) = true
  | [], _, h => h
  | (_, _) :: l, body, h => by
    rw [List.foldr_cons, good_sExists, good_trSort, good_foldr_sExists table l body h]; rfl

theorem good_closureDisjunct (aliases : List String) (offset : Nat) (y : EVar) (pat : Kore.Pattern)
    (h : kok ok pat = true) : good ok (KoreAML.closureDisjunct aliases offset y pat).2 = true := by
  unfold KoreAML.closureDisjunct
  dsimp only
  refine good_foldr_sExists _ _ _ ?_
  rw [good_and, good_member]
  split
  · simp only [kok, Bool.and_eq_true] at h
    dsimp only
    rw [good_tr _ _ h.1, good_tr _ _ h.2]; rfl
  · rfl

theorem foldl_inv_walk {α β : Type} (Pr : β → Prop) (F : β → α → β) (l : List α)
    (hF : ∀ b a, a ∈ l → Pr b → Pr (F b a)) : ∀ (init : β), Pr init → Pr (l.foldl F init) := by
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih =>
    intro init h
    exact ih (fun b a' ha' hb => hF b a' (List.mem_cons_of_mem _ ha') hb) _ (hF init a (List.mem_cons_self ..) h)

theorem good_stepClosureItem (H : HeadsOK c ok) : good ok (stepClosureItem c).pat = true := by
  unfold stepClosureItem
  dsimp only
  rw [good_forall, good_included, good_sNext, good_evar, Bool.true_and]
  refine good_disjList _ (foldl_inv_walk (fun acc : List String × List P × Nat => ∀ φ ∈ acc.2.1, good ok φ = true)
    _ _ ?_ _ (fun _ h => nomatch h))
  intro b p hp hb
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
  intro ψ hψ
  rcases List.mem_append.mp hψ with hψ | hψ
  · exact hb ψ hψ
  · rw [List.mem_singleton.mp hψ]; exact good_closureDisjunct _ _ _ _ (kok_prioRuleK H r)

theorem good_collNoJunk (H : HeadsOK c ok) (k : CollSig) : good ok (collNoJunk c k) = true := by
  unfold collNoJunk
  dsimp only
  rw [good_included, good_inhOf, good_mu, good_or]
  simp only [good_sortP, Bool.true_and, good_symP (H.1 _)]
  refine (good_appList _ _ (chainB_symP _) (good_symP (H.1 _)) ?_).2
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · split <;>
    · refine (good_appList _ _ (chainB_symP _) (good_symP (H.1 _)) ?_).2
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      first | (obtain rfl | rfl := ha <;> rfl) | (subst ha; rfl)
  · rfl

theorem good_collApp (H : HeadsOK c ok) (f : Sym) (args : List P) (ha : ∀ a ∈ args, good ok a = true) :
    good ok (KoreAML.appList (symP (c.symName f)) args) = true :=
  (good_appList _ _ (chainB_symP _) (good_symP (H.1 _)) ha).2

theorem good_collAxioms (H : HeadsOK c ok) (k : CollSig) : ∀ φ ∈ collAxioms c k, good ok φ = true := by
  have hU : good ok (collU c k) = true := good_symP (H.1 _)
  have h2 : ∀ (f : Sym) (a b : P), good ok a = true → good ok b = true →
      good ok (KoreAML.appList (symP (c.symName f)) [a, b]) = true := fun f a b ha hb =>
    good_collApp H f _ (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
  have h1 : ∀ (f : Sym) (a : P), good ok a = true → good ok (KoreAML.appList (symP (c.symName f)) [a]) = true :=
    fun f a ha => good_collApp H f _ (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact ha)
  have hC : ∀ a b : P, good ok a = true → good ok b = true → good ok (collC c k a b) = true := h2 _
  have hE : ∀ a b : P, good ok a = true → good ok b = true → good ok (collE c k a b) = true := h2 _
  have hI : ∀ a : P, good ok a = true → good ok (collI c k a) = true := h1 _
  have hg : ∀ (x : EVar) (s : Srt), good ok (x ∈∈ inSort c s) = true := fun x s => by rw [good_member]; rfl
  have hv : ∀ x : EVar, good ok (.evar x : P) = true := fun _ => rfl
  intro φ hφ
  unfold collAxioms at hφ
  split at hφ <;>
    simp only [mapCollAxioms, setCollAxioms, listCollAxioms, List.mem_cons, List.not_mem_nil, or_false] at hφ
  all_goals
    rcases hφ with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mapUnitSplitAx, mapElemNotUnitAx, mapElemAtomAx, mapDecompAx, setUnitSplitAx, setElemNotUnitAx,
      setElemAtomAx, setDecompAx, listUnitSplitAx, listElemNotUnitAx, listElemAtomAx, listElemAtomBackAx,
      listDecompAx]
    refine good_guarded _ _ (by
      intro g hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl | rfl | rfl <;> exact hg _ _) ?_
    simp only [good_imp, good_ceil, good_and, good_eq, good_neg, good_or, good_sExists, hU, hv,
      good_sortP, Bool.and_true, Bool.true_and, Bool.and_self]
    simp only [hC _ _ (hv _) (hv _), hE _ _ (hv _) (hv _), hI _ (hv _), Bool.and_true, Bool.true_and,
      Bool.and_self]
    try simp only [hC _ _ (hE _ _ (hv _) (hv _)) (hv _), hC _ _ (hI _ (hv _)) (hv _),
      hC _ _ (hv _) (hI _ (hv _)), Bool.and_self]

theorem good_boolClosed : good ok (boolClosed c) = true := by
  unfold boolClosed
  rw [good_included, good_or]
  simp only [den, KoreAML.den, GroundTerm.kore]
  rw [good_tr _ _ rfl, good_tr _ _ rfl]; rfl

/-- **Every item of the theory's lists is good** where `ok` accepts every name of the semantics,
`inj` and `Lblite`. -/
theorem good_lists (H : HeadsOK c ok) :
    (sigItems c ++ consItemsK c ++ fnItems c ++ ruleItems c ++ [stepClosureItem c]).all
      (fun it => good ok it.pat) = true ∧
    c.allColls.all (fun k => good ok (collNoJunk c k) && (collAxioms c k).all (good ok)) = true ∧
    good ok (boolClosed c) = true := by
  refine ⟨List.all_eq_true.mpr fun it hit => ?_, List.all_eq_true.mpr fun k _ => ?_, good_boolClosed⟩
  · simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with ((((hit | hit) | hit) | hit) | rfl)
    · exact good_sigItems H it hit
    · exact good_consItemsK H it hit
    · exact good_fnItems H it hit
    · exact good_ruleItems H it hit
    · exact good_stepClosureItem H
  · rw [good_collNoJunk H k, List.all_eq_true.mpr (good_collAxioms H k)]; rfl

end Items

end Walk

open Walk

/-- **Every premise of the theory's lists is rooted**, for every semantics: `rootedListsB`, the
premise `hr` of `model_with_eqns`, holds without a decision. -/
theorem rootedListsB_holds (c : Semantics) : rootedListsB c = true := by
  obtain ⟨h1, h2, h3⟩ := good_lists (ok := fun _ => true) (c := c) ⟨fun _ => rfl, rfl, fun _ _ _ _ => rfl⟩
  simp only [rootedListsB, Bool.and_eq_true, List.all_eq_true] at h1 h2 ⊢
  refine ⟨⟨fun it hit => good_rooted (h1 it hit), fun k hk => ⟨good_rooted (h2 k hk).1, fun φ hφ =>
    good_rooted ((h2 k hk).2 φ hφ)⟩⟩, good_rooted h3⟩

/-- A good pattern at `ok` excluding the names `ns` holds none of them. -/
theorem cleanN_of_good {ns : List String} {φ : KoreAML.P} (h : good (fun n => !ns.contains n) φ = true) :
    NameFree.cleanN ns φ = true :=
  List.all_eq_true.mpr fun σ hσ =>
    (show (!NameFree.isNm ns σ) = symOK (fun n => !ns.contains n) σ by cases σ <;> rfl).trans (good_syms h σ hσ)

/-- **Names that are no symbol's of the semantics, none of them `inj`, `Lblite` or the head of a
symbol named as an instance, are free of the theory, decided** (`nameFreeB`): no symbol name of
the semantics is one of them (`symName_ne_of_unnumbered`) and no head `symApp` writes is
(`Semantics.instHeadFree`: the theory applies an instance-named symbol at its head, which is no
symbol's name), so every item of the lists is good at `ok` excluding them, and the values and the
symbols applied at values are named by the semantics' symbols, `inj` and those heads only. -/
theorem nameFreeB_of_unnumbered (c : Semantics) (ns : List String)
    (hn : ∀ n ∈ ns, (Faithful.allSymNames c).contains n = false ∧ n ≠ "" ∧ n ≠ "inj" ∧ n ≠ "Lblite" ∧
      c.instHeadFree n = true) :
    nameFreeB c ns = true := by
  have hsym : ∀ f, (!ns.contains (c.symName f)) = true := fun f => by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hm
    obtain ⟨h1, h2, -, -, -⟩ := hn _ (List.contains_iff_mem.mp hm)
    exact symName_ne_of_unnumbered c h1 h2 f rfl
  have hfix : ∀ m, m = "inj" ∨ m = "Lblite" → (!ns.contains m) = true := fun m hm => by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hc
    obtain ⟨-, -, h3, h4, -⟩ := hn _ (List.contains_iff_mem.mp hc)
    rcases hm with rfl | rfl
    · exact h3 rfl
    · exact h4 rfl
  have hhead : ∀ f h xs, instDecode? (c.symName f) = some (h, xs) → (!ns.contains h) = true :=
    fun f h xs hd => by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hc
      exact instHeadFree_spec (hn _ (List.contains_iff_mem.mp hc)).2.2.2.2 f hd rfl
  have H : Walk.HeadsOK c (fun n => !ns.contains n) := ⟨hsym, hfix _ (.inl rfl), hhead⟩
  obtain ⟨h1, h2, h3⟩ := good_lists H
  have hk : ∀ f, NameFree.kOKN c ns f = true := hsym
  have ha : ∀ f, NameFree.appOKN c ns f = true := fun f => by
    obtain ⟨h, xs, -, hw⟩ := symApp_head c f
    rw [NameFree.appOKN_of_symApp (hw := hw)]
    exact H.head hw
  simp only [nameFreeB, NameFree.listsN, NameFree.valuesN, NameFree.graphsN, Bool.and_eq_true,
    List.all_eq_true]
  simp only [Bool.and_eq_true, List.all_eq_true] at h1 h2
  refine ⟨⟨⟨⟨fun it hit => cleanN_of_good (h1 it hit), fun k hk' => ⟨cleanN_of_good (h2 k hk').1,
    fun φ hφ => cleanN_of_good ((h2 k hk').2 φ hφ)⟩⟩, cleanN_of_good h3⟩,
    ⟨⟨fun k _ => hk _, fun k _ => ⟨⟨hk _, hk _⟩, hk _⟩⟩, hfix _ (.inl rfl)⟩⟩,
    ⟨⟨fun k _ => ha _, fun k _ => ha _⟩, fun f _ => ha _⟩⟩

/-- **A constructor argument's projection that the account's arm accepts is free of the theory**:
a name with the prefix `Lblproject'Coln` that is no registry symbol's and none of the semantics'
own, nor the head of an instance-named symbol of the semantics (the conditions
`Account.genEqClassOK` checks of it), is held by no premise of `Γc c ∪ Γstep c`,
the premise `hfree` of `model_with_eqns`. -/
theorem nameFree_of_argProj (c : Semantics) (h : c.coreOK = true) {n : String}
    (hp : (KoreAML.Parse.dropPrefix? "Lblproject'Coln" n).isSome = true)
    (hr : (regSymNames.map (registrySpelling c.symNames)).contains n = false) (hs : c.symNames.contains n = false)
    (hh : c.instHeadFree n = true) :
    ∀ φ, (Γc c ∪ Γstep c) φ → KoreAML.Sym.symbol n ∉ psyms φ :=
  nameFree_of_decided c [n] h (nameFreeB_of_unnumbered c [n] fun m hm => by
    rw [List.mem_singleton.mp hm]
    refine ⟨by rw [Faithful.allSymNames, List.contains_append, hr, hs]; rfl, ?_, ?_, ?_, hh⟩ <;>
      · rintro rfl; revert hp; decide) n (List.mem_singleton_self _)

/-- **The symbols the theory names.** Every symbol `.symbol n` that a premise of `Γc c ∪ Γstep c`
holds is named by a symbol of the semantics (a name of the registry or of `c.symNames`, or the
empty name of an unnumbered symbol), or is `inj` or `Lblite`, or is the head of a symbol of the
semantics named as an instance (`Semantics.instHeadFree` fails of it). -/
theorem premise_symbols (c : Semantics) (h : c.coreOK = true) :
    ∀ φ, (Γc c ∪ Γstep c) φ → ∀ n, KoreAML.Sym.symbol n ∈ psyms φ →
      n ∈ Faithful.allSymNames c ∨ n = "" ∨ n = "inj" ∨ n = "Lblite" ∨ c.instHeadFree n = false := by
  intro φ hφ n hn
  refine Classical.byContradiction fun hno => ?_
  simp only [not_or] at hno
  obtain ⟨h1, h2, h3, h4, h5⟩ := hno
  have hfree := nameFree_of_decided c [n] h (nameFreeB_of_unnumbered c [n] fun m hm => by
    rw [List.mem_singleton.mp hm]
    exact ⟨by simpa using h1, h2, h3, h4, by simpa using h5⟩) n (List.mem_singleton_self _) φ hφ
  exact hfree hn

/-- **`model_with_eqns_step` at constructor arguments' projections the account's arm accepts**,
with no decided premise: rootedness holds of every semantics (`rootedListsB_holds`), freeness of
such names from the arm's conditions (`nameFree_of_argProj`), and they resolve to no constant
(`spareSymB_of_argProj`). -/
theorem model_with_eqns_argProj (c : Semantics) (h : c.coreOK = true) (hf : FnHyp c) (N : String → Prop)
    (G : String → GroundTerm → Option GroundTerm)
    (hN : ∀ n, N n → (KoreAML.Parse.dropPrefix? "Lblproject'Coln" n).isSome = true ∧
      (regSymNames.map (registrySpelling c.symNames)).contains n = false ∧ c.symNames.contains n = false ∧ c.instHeadFree n = true) :
    ∃ I : ML.Interpretation KoreAML.Sym Faithful.Model.Elem, (I ⊧ᴵP (Γc c ∪ Γstep c)) ∧
      (∀ n, N n → ∀ (w v : GroundTerm) (s s' : Srt), c.sortOf w = some s → c.sortOf v = some s' →
        G n w = some v → I ⊧ᴵ (symP n ⬝ den c w ≡ den c v)) ∧
      ∀ x y : Config c, Step c x y ↔ ¬ (I ⊧ᴵ (den c x.val ⇒ ∼ KoreAML.sNext (den c y.val))) :=
  model_with_eqns_step c h hf N G (rootedListsB_holds c)
    (fun n hn => let ⟨hp, hr, hs, hh⟩ := hN n hn; nameFree_of_argProj c h hp hr hs hh)
    (fun n hn => let ⟨hp, hr, hs, _⟩ := hN n hn; spareSymB_of_argProj c hp hr hs)

/-- **The account's arm for generated equations, read**: an equation `genEqClassOK` accepts is one
`predProjAcc` accepts (a sort predicate's or a sort's projection's), or a constructor argument's
projection, whose name has the prefix `Lblproject'Coln` and is no registry symbol's, none of
the definition's own and the head of no instance-named symbol of it: the conditions `nameFree_of_argProj` and `spareSymB_of_argProj` read. -/
theorem genEqClassOK_cases {E : Parse.Env} {d : Definition} {eqs : List Parse.RawEqn} {e : Parse.RawEqn}
    (h : Parse.genEqClassOK E d eqs e = true) :
    Parse.predProjAcc E.N E.src eqs d.sem e = true ∨
      ((KoreAML.Parse.dropPrefix? "Lblproject'Coln" e.fn).isSome = true ∧ (Parse.registryIndex? regSymNames d.sem.symNames e.fn).isNone = true ∧
        d.sem.symNames.contains e.fn = false ∧ d.sem.instHeadFree e.fn = true) := by
  unfold Parse.genEqClassOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨h.1.1.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- **A constructor argument's projection whose equation the account's arm accepts outside
`predProjAcc` is free of the theory and resolves to no constant**: the premises `hfree` and `hsym`
of `model_with_eqns_step` at its name, from the arm's check alone. -/
theorem argProj_free_of_genEqClassOK {E : Parse.Env} {d : Definition} {eqs : List Parse.RawEqn}
    {e : Parse.RawEqn} (h : Parse.genEqClassOK E d eqs e = true)
    (hp : Parse.predProjAcc E.N E.src eqs d.sem e = false) (hc : d.sem.coreOK = true) :
    (∀ φ, (Γc d.sem ∪ Γstep d.sem) φ → KoreAML.Sym.symbol e.fn ∉ psyms φ) ∧ spareSymB d.sem e.fn = true := by
  rcases genEqClassOK_cases h with h' | ⟨h1, h2, h3, h4⟩
  · rw [hp] at h'; cases h'
  · rw [Parse.registryIndex?_eq, Option.isNone_iff_eq_none, List.idxOf?_eq_none_iff] at h2
    have hr := Bool.eq_false_iff.mpr (fun he => h2 (List.contains_iff_mem.mp he))
    exact ⟨nameFree_of_argProj d.sem hc h1 hr h3 h4, spareSymB_of_argProj d.sem h1 hr h3⟩

/-- **A sort's projection whose equation `predProjOK?` accepts, at a name the registry does not
number, is free of the theory and resolves to no constant**: the arm checks that the name is none
of the semantics' own (`!c.symNames.contains`) and the head of no instance-named symbol of it
(`Semantics.instHeadFree`), and with no registry symbol bearing it no symbol of the semantics does. -/
theorem sortProj_free_of_predProjOK {N : Parse.Names} {msrc : String} {eqs : List Parse.RawEqn} {c : Semantics}
    {e : Parse.RawEqn} (h : Parse.predProjOK? N msrc eqs c e = some true)
    (hX : (KoreAML.Parse.dropPrefix? "Lblproject'Coln'" e.fn).isSome = true)
    (hr : (regSymNames.map (registrySpelling c.symNames)).contains e.fn = false) (hc : c.coreOK = true) :
    (∀ φ, (Γc c ∪ Γstep c) φ → KoreAML.Sym.symbol e.fn ∉ psyms φ) ∧
      Faithful.Model.resolve c e.fn [] = none ∧ spareSymB c e.fn = true := by
  have hs : c.symNames.contains e.fn = false ∧ c.instHeadFree e.fn = true := by
    unfold Parse.predProjOK? at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨h.1.1, h.2⟩
      · cases h
    · rename_i hn
      rw [hn] at hX
      cases hX
  obtain ⟨hs, hh⟩ := hs
  have hu : (Faithful.allSymNames c).contains e.fn = false := by
    rw [Faithful.allSymNames, List.contains_append, hr, hs]; rfl
  have hne : e.fn ≠ "" ∧ e.fn ≠ "inj" ∧ e.fn ≠ "Lblite" := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · intro he; rw [he] at hX; revert hX; decide
  refine ⟨nameFree_of_decided c [e.fn] hc (nameFreeB_of_unnumbered c [e.fn] fun m hm => by
    rw [List.mem_singleton.mp hm]; exact ⟨hu, hne.1, hne.2.1, hne.2.2, hh⟩) e.fn (List.mem_singleton_self _),
    ?_, spareSymB_of_unnumbered c hu hne.1 hne.2.1⟩
  rw [Faithful.Model.resolve_nil, Option.map_eq_none_iff, List.find?_eq_none]
  intro k _ hk
  exact symName_ne_of_unnumbered c hu hne.1 k.name (beq_iff_eq.mp hk)

/-! ## A sort's projection the arm accepts -/

theorem if_pos_walk {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by
  simp [h]

theorem psyms_appList_head {σ : KoreAML.Sym} : ∀ (l : List KoreAML.P) (h : KoreAML.P), σ ∈ psyms h →
    σ ∈ psyms (KoreAML.appList h l)
  | [], _, hm => hm
  | a :: l, h, hm => psyms_appList_head l (h ⬝ a) (List.mem_append_left _ hm)

/-- **A symbol of the semantics is named, at the head `symApp` writes for it, by its arity item**, a
premise of the theory: the symbol's name for a symbol the decoder reads as no instance, the head
of an instance-named symbol. -/
theorem kernelSym_head_named {c : Semantics} {k : CtorSig} (hk : k ∈ kernelSyms c) {h : String} {xs : List String}
    (hw : ∀ ps, symApp c k.name ps = .app ⟨⟨h⟩⟩ (xs.map KoreAML.srt) ps) :
    ∃ φ, (Γc c ∪ Γstep c) φ ∧ KoreAML.Sym.symbol h ∈ psyms φ := by
  have hit : symArityItem c k ∈ sigItems c := by
    unfold sigItems
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
  refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨_, hit, rfl⟩))))))))), ?_⟩
  rw [symArityItem_of_symApp hw, instHeadP_appList_irs]
  have hm := psyms_appList_head (σ := KoreAML.Sym.symbol h)
    (k.args.map fun s => KoreAML.inhOf (sortP (c.sortName s)))
    (KoreAML.appList (KoreAML.sym (.symbol h)) (xs.map sortP))
    (psyms_appList_head _ _ (by simp [psyms, KoreAML.sym]))
  simp only [ML.included, ML.total, Pattern.negation, psyms, List.mem_append]
  exact .inl (.inr (.inl (.inl hm)))

/-- A symbol of the semantics whose name the decoder reads as no instance is named by its arity
item, a premise of the theory. -/
theorem kernelSym_named {c : Semantics} {k : CtorSig} (hk : k ∈ kernelSyms c)
    (hi : instDecode? (c.symName k.name) = none) :
    ∃ φ, (Γc c ∪ Γstep c) φ ∧ KoreAML.Sym.symbol (c.symName k.name) ∈ psyms φ :=
  kernelSym_head_named hk (xs := []) (fun _ => symApp_noInst hi)

/-- A name no premise holds is the head of no instance-named symbol of the semantics. -/
theorem noInstHead_of_free {c : Semantics} {n : String}
    (hfree : ∀ φ, (Γc c ∪ Γstep c) φ → KoreAML.Sym.symbol n ∉ psyms φ) :
    ∀ k ∈ kernelSyms c, ∀ xs, instDecode? (c.symName k.name) ≠ some (n, xs) := fun k hk xs hd => by
  obtain ⟨φ, hφ, hm⟩ := kernelSym_head_named hk (fun _ => symApp_inst hd)
  exact hfree φ hφ hm

/-- A name no premise holds that the decoder reads as no instance is no symbol's of the semantics. -/
theorem resolve_nil_of_free {c : Semantics} {n : String}
    (hfree : ∀ φ, (Γc c ∪ Γstep c) φ → KoreAML.Sym.symbol n ∉ psyms φ) (hi : instDecode? n = none) :
    Faithful.Model.resolve c n [] = none := by
  rw [Faithful.Model.resolve_nil, Option.map_eq_none_iff, List.find?_eq_none]
  intro k hk hn
  have he := beq_iff_eq.mp hn
  obtain ⟨φ, hφ, hm⟩ := kernelSym_named hk (by rw [he]; exact hi)
  rw [he] at hm
  exact hfree φ hφ hm

/-- A name no premise holds, other than `inj`, that the decoder reads as no instance, resolves to no
constant. A name the decoder reads as an instance may be free of the theory and a constant's: the
theory names such a symbol by its head. -/
theorem spareSymB_of_free {c : Semantics} {n : String}
    (hfree : ∀ φ, (Γc c ∪ Γstep c) φ → KoreAML.Sym.symbol n ∉ psyms φ)
    (hinj : n ≠ "inj") (hi : instDecode? n = none) : spareSymB c n = true := by
  simp only [spareSymB, resolve_nil_of_free hfree hi, Bool.and_true]
  exact bne_iff_ne.mpr hinj

/-- **A sort's projection whose equation the arm accepts (`predProjAcc`) is free of the theory,
no symbol of the semantics bears its name, and it resolves to no constant**: at a name the registry
does not number by `sortProj_free_of_predProjOK` (no symbol bears a name that is not numbered); at
a registry-numbered one, the arm's decided check `GenEqs.freeB c [i]` (`regProjFree`), `i` the
registry symbol bearing the name, and the decoder reads no registry name as an instance
(`regSym_noInst_irs`), so a symbol bearing it would be named by its arity item. The decoder is read
on no other name: a name with the projections' prefix may decode as an instance. -/
theorem sortProj_free_of_predProjAcc {N : Parse.Names} {msrc : String} {eqs : List Parse.RawEqn}
    {c : Semantics} {e : Parse.RawEqn} (h : Parse.predProjAcc N msrc eqs c e = true)
    (hX : (KoreAML.Parse.dropPrefix? "Lblproject'Coln'" e.fn).isSome = true) (hc : c.coreOK = true) :
    (∀ φ, (Γc c ∪ Γstep c) φ → KoreAML.Sym.symbol e.fn ∉ psyms φ) ∧
      Faithful.Model.resolve c e.fn [] = none ∧ spareSymB c e.fn = true := by
  unfold Parse.predProjAcc at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, hr⟩ := h
  have hne : e.fn ≠ "" ∧ e.fn ≠ "inj" := by
    refine ⟨?_, ?_⟩ <;>
      · intro he; rw [he] at hX; revert hX; decide
  cases hi : Parse.registryIndex? regSymNames c.symNames e.fn with
  | none =>
    have hreg : (regSymNames.map (registrySpelling c.symNames)).contains e.fn = false := by
      rw [Bool.eq_false_iff]
      intro hm
      rw [Parse.registryIndex?_eq, List.idxOf?_eq_none_iff] at hi
      exact hi (List.contains_iff_mem.mp hm)
    exact sortProj_free_of_predProjOK hp hX hreg hc
  | some i =>
    have hd : freeB c [i] = true := by
      unfold Parse.regProjFree at hr
      simpa only [hX, ↓reduceIte, hi] using hr
    rw [Parse.registryIndex?_eq] at hi
    obtain ⟨hlt', heq, -⟩ := List.idxOf?_eq_some_iff.mp hi
    have hlt : i < nRegSyms := by simpa only [List.length_map, Faithful.regSymNames_length] using hlt'
    have hname : c.symName i = e.fn := by
      rw [Faithful.symName_eq_getD, Faithful.allSymNames, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt', Option.getD_some, heq]
    have hfree : ∀ φ, (Γc c ∪ Γstep c) φ → KoreAML.Sym.symbol e.fn ∉ psyms φ := by
      have := sym_free c [i] hc hd (List.mem_singleton_self _)
      rwa [hname] at this
    have hdec : instDecode? e.fn = none := by
      rw [← hname]
      exact noInst_reg_irs hlt (regSym_noInst_irs hlt)
    exact ⟨hfree, resolve_nil_of_free hfree hdec, spareSymB_of_free hfree hne.2 hdec⟩

end GenEqs

end KCore
