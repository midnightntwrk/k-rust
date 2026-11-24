/-
  Lemma A of the P4 design (findings/work/creview-2026-11-23/n3-core2-probes.md, CORE2.p4-probe):
  in a model of the theory without the registry family at the decided names (`Γown c
  (DetachedB.names c ss ks)`, `detachedB c ss ks`), the elements of a well-sorted term's translation,
  at a valuation of its variables in their sorts, lie in its sort, for a term whose translation
  names none of the names (`clean`). It is `rhsSort_at` / `condTerm_inh` (CondPredAt.lean) with the
  model of `Γ c` weakened to a model of `Γown`.

  The proof reads three facts of the model, each an item of `Γown`:
  - a domain value of a sort without a name is one element of that sort (`elemOf_spec_own`, under
    `OwnVals`, which `ownVals_of_decided` gives); the term's translation names the value's sort, so
    the sort has no name;
  - Cons-Fun of an injection (`gen_fun_own`, a constructor item, which `listsB` asks clean);
  - the arity item of each head the term applies (`arity_own`). `listsB` asks of every item of
    `sigItems` that it is clean or the registry's own (`regSig`). The arity item of a head is no sort
    constant (an inclusion, not an existential), and it is the arity item of no hook of `ks`: such a
    hook is applied at its name (`hook_noInst_irs`), which is one of the names, while the head of
    the term, applied in the clean translation, is not. Read with the symbols' names only
    (`clean c [] ks`), the head's arity item is clean and the hook's is not, so the two differ.
    So the arity item is clean, and is a premise of `Γown`.
  Lemma A at any variables `vs` and table is `LemmaAAt` at the names (`lemmaA_own`), so `WA`, the
  within-ness of a clean well-sorted term's translation, is sound there (`wsound_own`).

  Lemma B: every binder of a well-sorted condition that `Cond.bound` accepts has a numbered sort
  (`condBinders_numbered`).

  Nothing here reads `FnHyp` or `clausesPreTop`.
-/
import KcoreSpec.ConsTransferR
import KcoreSpec.CondPredAt
import KcoreSpec.ConsOwnValues
import KcoreSpec.HoldsModel

set_option autoImplicit false

namespace KCore

namespace Faithful

open ML Cons DetachedB
open KoreAML (DefOK Inh IsSort Closed VarKey VarTable)

section clean
variable {c : Semantics} {ss : List Srt} {ks : List Sym}

/-- A pattern clean at the names of `ss` and `ks` is clean at the names of `ks` alone. -/
theorem isName_of_nil {σ : KoreAML.Sym} (h : isName c [] ks σ = true) : isName c ss ks σ = true := by
  cases σ <;> first | exact h | (simp [isName] at h)

theorem clean_nil_of_clean {φ : KoreAML.P} (h : clean c ss ks φ = true) : clean c [] ks φ = true := by
  unfold clean at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro σ hσ
  have h1 := h σ hσ
  cases h2 : isName c [] ks σ
  · rfl
  · rw [isName_of_nil h2] at h1; cases h1

theorem clean_included (a b : KoreAML.P) :
    clean c ss ks (a ⊆⊆ b) = (clean c ss ks a && clean c ss ks b) := by
  simp only [ML.included, ML.total, Pattern.negation, clean_app, clean_imp, clean_symbol,
    clean_bot, isName_defined]
  cases clean c ss ks a <;> cases clean c ss ks b <;> rfl

theorem clean_inhOf_sortP (n : String) :
    clean c ss ks (KoreAML.inhOf (sortP n)) = !isName c ss ks (.sort ("Sort" ++ n)) := by
  simp [KoreAML.inhOf, KoreAML.sym, clean_sortP, isName]

/-- The arity item of `k`, read at the names of `ks` alone, is clean where its head is. -/
theorem clean_nil_arity {k : CtorSig} (hh : clean c [] ks (symHead c k.name) = true) :
    clean c [] ks (symArityItem c k).pat = true := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c k.name
  rw [symHead_of_symApp hw] at hh
  rw [symArityItem_of_symApp hw, clean_included, clean_appList, hh, clean_inhOf_sortP]
  simp [List.all_map, Function.comp_def, clean_inhOf_sortP, isName]

/-- The arity item of a hook of `ks`, read at the names of `ks` alone, is not clean. -/
theorem not_clean_nil_hookArity {h : CtorSig} (hh : h ∈ hookSigs) (hk : ks.contains h.name = true) :
    clean c [] ks (symArityItem c h).pat = false := by
  rw [symArityItem_plain_irs (fun _ => symApp_noInst (hook_noInst_irs hh)), clean_included, clean_appList]
  have : isName c [] ks (.symbol (c.symName h.name)) = true := by
    simp only [isName, List.any_eq_true, beq_iff_eq]
    exact ⟨h.name, List.contains_iff_mem.mp hk, rfl⟩
  simp [KoreAML.sym, this]

/-- An arity item is no sort constant: an inclusion is an implication, a sort constant of a sort
without parameters an existential. -/
theorem arity_ne_sortConst (k : CtorSig) (s : Srt) :
    (symArityItem c k).pat ≠ (KoreAML.sortConstantItem (sortDeclOf c s)).pat := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c k.name
  rw [symArityItem_of_symApp hw]
  simp only [KoreAML.sortConstantItem, sortDeclOf, List.map_nil, KoreAML.guarded, KoreAML.sExists,
    ML.included, ML.total, Pattern.negation]
  intro he; cases he

/-- **The arity item of a head whose application is clean is not the registry's own**, so
`listsB` asks it clean. -/
theorem arity_clean (hd : detachedB c ss ks = true) {k : CtorSig} (hk : k ∈ kernelSyms c)
    (hh : clean c ss ks (symHead c k.name) = true) : clean c ss ks (symArityItem c k).pat = true := by
  simp only [detachedB, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨-, hL⟩, -⟩, -⟩ := hd
  simp only [listsB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hL
  rcases hL.1.1.1 _ (sig_arity hk) with h | h
  · exact h
  · exfalso
    simp only [regSig, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨s, -, he⟩ | ⟨h', hh', hks, he⟩
    · exact arity_ne_sortConst k s he
    · have h1 := clean_nil_arity (c := c) (ks := ks) (k := k) (clean_nil_of_clean hh)
      rw [he, not_clean_nil_hookArity hh' hks] at h1
      cases h1

/-- A pattern no symbol of which is one of the names is clean: the form `Γown`'s membership and
`ConsTransferFns`'s `hn` hypotheses state. -/
theorem clean_of_psyms {φ : KoreAML.P} (h : ∀ σ ∈ psyms φ, ¬ names c ss ks σ) : clean c ss ks φ = true := by
  unfold clean
  rw [List.all_eq_true]
  intro σ hσ
  cases hn : isName c ss ks σ
  · rfl
  · exact absurd (isName_iff.mp hn) (h σ hσ)

end clean

/-! ## The arity of a head, in a model of `Γown` -/

section
variable {c : Semantics} {ss : List Srt} {ks : List Sym} {M : Type} [Inhabited M]
  {I : Interpretation KoreAML.Sym M}
  (hd : detachedB c ss ks = true) (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks))
include hd hI

omit [Inhabited M] hd in
/-- A clean premise of `ΓsndC` holds in a model of `ΓownSound`. -/
theorem sat_own_clean {φ : KoreAML.P} (h : TieCheck.ΓsndC c φ) (hc : clean c ss ks φ = true) : I ⊧ᴵ φ :=
  hI φ ⟨h, fun σ hσ hn => clean_spec hc ⟨σ, hσ, hn⟩⟩

omit [Inhabited M] in
/-- The arity item of a kernel symbol whose head is clean holds in a model of `Γown`. -/
theorem arity_own {k : CtorSig} (hk : k ∈ kernelSyms c) (hh : clean c ss ks (symHead c k.name) = true) :
    I ⊧ᴵ (symArityItem c k).pat :=
  sat_own_clean hI (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, sig_arity hk, rfl⟩))))))))
    (arity_clean hd hk hh)

/-- **G-arity of a kernel symbol with a clean head, in a model of `Γown`**: what it builds from
elements of its argument sorts lies in its result sort (`head_arity` for `Γ`). -/
theorem head_arity_own {k : CtorSig} (hk : k ∈ kernelSyms c) (hh : clean c ss ks (symHead c k.name) = true)
    {e : Valuation M} {a : M}
    (ha : (symHead c k.name).interpret I e a) {bs : List M}
    (hbl : bs.length = (k.args.map c.sortName).length)
    (hbs : ∀ (i : Nat) x s, bs[i]? = some x → (k.args.map c.sortName)[i]? = some s → InS I s x) {m : M}
    (hm : AppE I a bs m) : InS I (c.sortName k.result) m := by
  have hD := (ownVals_of_decided hd hI).defOK
  have hit := arity_own hd hI hk hh
  have hargs : ∀ (ss : List Srt) (bs : List M), bs.length = (ss.map c.sortName).length →
      (∀ (i : Nat) x s, bs[i]? = some x → (ss.map c.sortName)[i]? = some s → InS I s x) →
      All2 (fun φ b => φ.interpret I KoreAML.val0 b)
        (ss.map fun s => KoreAML.inhOf (KoreAML.Cons.sortP (c.sortName s))) bs := by
    intro ss
    induction ss with
    | nil => intro bs hl _; cases bs with
      | nil => exact .nil
      | cons _ _ => simp at hl
    | cons s ss ih =>
      intro bs hl hb
      cases bs with
      | nil => simp at hl
      | cons b bs =>
        exact .cons ((inS_iff _).mpr (hb 0 b (c.sortName s) rfl rfl))
          (ih bs (by simpa using hl) (fun i x s' h1 h2 => hb (i + 1) x s' (by simpa using h1) (by simpa using h2)))
  obtain ⟨h, xs, -, hw⟩ := symApp_head c k.name
  rw [symArityItem_of_symApp hw] at hit
  rw [symHead_of_symApp hw] at ha
  have hinc := (KoreAML.interp_included hD).mp (hit KoreAML.val0 default) m
  apply hinc
  rw [interp_appList]
  exact ⟨a, ((instHeadP_closed h xs).interp e KoreAML.val0 a).mp ha, bs, hargs k.args bs hbl hbs, hm⟩

end

/-! ## Lemma A: a clean term's elements, in a model of `Γown` -/

section
variable {c : Semantics} {ss : List Srt} {ks : List Sym} {M : Type} [Inhabited M]
  {I : Interpretation KoreAML.Sym M}
  (hd : detachedB c ss ks = true) (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks))
variable [OvlOK c] (hg : genWf c = true) {vars : List Srt} {vs : List KoreAML.Var} {tbl : VarTable}
  {e : Valuation M} {L : List CtorSig} (hL : HeadsOK c L)
include hd hI hg hL

set_option linter.unusedSectionVars false

mutual
  /-- **Lemma A** (`rhsSort_at` in a model of `Γown`): the elements of a well-sorted term's
  translation that names none of the names, at a valuation of the term's variables in their
  sorts, lie in its sort. -/
  theorem rhsSort_own : ∀ {t : Term} {s : Srt}, sortOfTerm (c.rhsCtx L) vars t = some s →
      clean c ss ks (KoreAML.tr ⟨tbl, []⟩ (Term.kore c vs t)) = true →
      (∀ i ∈ varOccs t, InS I (c.sortName (vars.getD i 0)) (e.evalEvar (tbl.ev (keyAt vs i)))) →
      ∀ m, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c vs t)).interpret I e m → InS I (c.sortName s) m
    | .var i, s, ht, _, hin, m, hm => by
      have hi := sortOfTerm_var.mp ht
      rw [tr_var] at hm
      rw [hm]
      have := hin i (by simp [varOccs])
      rwa [List.getD_eq_getElem?_getD, hi, Option.getD_some] at this
    | .dv s' lit, s, ht, hc, _, m, hm => by
      have htr : KoreAML.tr ⟨tbl, []⟩ (Term.kore c vs (.dv s' lit)) =
          KoreAML.sym (.dv lit.text) ⬝ KoreAML.Cons.sortP (c.sortName s') := by
        rw [Term.kore]; unfold srtOf; rw [KoreAML.tr_dv]
      have hdv : (KoreAML.tr ⟨tbl, []⟩ (Term.kore c vs (.dv s' lit))).interpret I e m ↔
          (den c (.dv s' lit)).interpret I e m := by
        rw [Term.kore]; unfold den KoreAML.den; rw [GroundTerm.kore]; unfold srtOf
        rw [KoreAML.tr_dv, KoreAML.tr_dv]
      rw [hdv] at hm
      obtain ⟨hok, rfl⟩ := sortOfTerm_dv.mp ht
      have hO : sOK c ss ks s = true := by
        rw [htr] at hc
        simpa [KoreAML.sym, KoreAML.Cons.sortP, isName, sOK] using hc
      have hs := elemOf_spec_own (ownVals_of_decided hd hI) (sortOf_dv.mpr ⟨hok, rfl⟩) hO e
      rw [(hs.1 m).mp hm]
      exact (inS_iff _).mp hs.2
    | .app f ts, s, ht, hc, hin, m, hm => by
      obtain ⟨k, hk', hargs, rfl⟩ := sortOfTerm_app.mp ht
      obtain ⟨hkm, hkn⟩ := lookupSig_spec hk'
      rw [Model.kore_app_tr, clean_appList, Bool.and_eq_true] at hc
      rw [kore_app, tr_symApp, trArgs_appList, interp_appList] at hm
      obtain ⟨a, ha, bs, hbs, hm⟩ := hm
      have hsorts := rhsSorts_own hargs (List.all_eq_true.mp hc.2)
        (fun i hi => hin i (by rw [varOccs]; exact hi)) hbs
      subst hkn
      exact head_arity_own hd hI (Model.rhsHead_kernel hL hkm) hc.1 ha hsorts.1 hsorts.2 hm
    | .inj a b t, s, ht, hc, hin, m, hm => by
      obtain ⟨hab, ht', rfl⟩ := sortOfTerm_inj.mp ht
      rw [Term.kore, KoreAML.tr_injP, clean_appList] at hc
      have hc' : clean c ss ks (KoreAML.tr ⟨tbl, []⟩ (Term.kore c vs t)) = true := by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hc
        exact hc.2.2.2
      rw [Term.kore, KoreAML.tr_injP, interp_injApp] at hm
      obtain ⟨x, hx, hm⟩ := hm
      have hxs := rhsSort_own ht' hc' (fun i hi => hin i (by rw [varOccs]; exact hi)) x hx
      obtain ⟨y, hy, hys⟩ := gen_fun_own (ownVals_of_decided hd hI) (genWf_sub hg hab).1 (gensF_inj hab) rfl
        (xs := [x]) rfl (single_sorts hxs)
      rw [(hys m).mp hm]; exact hy
    | .as _ _, s, ht, _, _, _, _ => absurd ht Model.sortOfTerm_rhs_as
  theorem rhsSorts_own : ∀ {ts : List Term} {ss' : List Srt} {bs : List M},
      sortsOfTerms (c.rhsCtx L) vars ts = some ss' →
      (∀ p ∈ (Term.koreList c vs ts).map (KoreAML.tr ⟨tbl, []⟩), clean c ss ks p = true) →
      (∀ i ∈ varOccsList ts, InS I (c.sortName (vars.getD i 0)) (e.evalEvar (tbl.ev (keyAt vs i)))) →
      All2 (fun φ b => φ.interpret I e b) ((Term.koreList c vs ts).map (KoreAML.tr ⟨tbl, []⟩)) bs →
      bs.length = (ss'.map c.sortName).length ∧
        ∀ (i : Nat) x s, bs[i]? = some x → (ss'.map c.sortName)[i]? = some s → InS I s x
    | [], ss', bs, ht, _, _, hbs => by
      rw [sortsOfTerms_nil.mp ht]
      rw [Term.koreList] at hbs
      cases hbs
      exact ⟨rfl, fun i x s h _ => by simp at h⟩
    | t :: ts, ss', bs, ht, hc, hin, hbs => by
      obtain ⟨s, ss'', h1, h2, rfl⟩ := sortsOfTerms_cons.mp ht
      rw [Term.koreList, List.map_cons] at hbs hc
      cases hbs with
      | cons hb hbs =>
        have ih := rhsSorts_own h2 (fun p hp => hc p (List.mem_cons_of_mem _ hp))
          (fun i hi => hin i (by rw [varOccsList]; exact List.mem_append_right _ hi)) hbs
        refine ⟨by simp [ih.1], fun i x s' hx hs' => ?_⟩
        cases i with
        | zero =>
          simp at hx hs'; subst hx; subst hs'
          exact rhsSort_own h1 (hc _ (List.mem_cons_self ..))
            (fun i hi => hin i (by rw [varOccsList]; exact List.mem_append_left _ hi)) _ hb
        | succ i =>
          rw [List.map_cons, List.getElem?_cons_succ] at hs'
          rw [List.getElem?_cons_succ] at hx
          exact ih.2 i x s' hx hs'
end

end

/-- **Lemma A, at a condition's term** (`condTerm_inh` in a model of `Γown`): a clean condition
term, at a valuation of its variables in their sorts, denotes elements of its sort's one element
`τ`. -/
theorem condTerm_inh_own {c : Semantics} {ss : List Srt} {ks : List Sym} {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M}
    (hd : detachedB c ss ks = true) (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks))
    [OvlOK c] (hg : genWf c = true) {vars : List Srt} {tbl : VarTable}
    {e : Valuation M} {t : Term} {s : Srt} {τ : M}
    (hτ : ∀ (tbl : VarTable) (e : Valuation M) (a : M), (KoreAML.trSort tbl (srtOf c s)).interpret I e a ↔ a = τ)
    (ht : sortOfTerm (c.rhsCtx (c.fns.map Fn.sig)) vars t = some s)
    (hc : clean c ss ks (KoreAML.tr ⟨tbl, []⟩ (Term.kore c (canonVars c vars) t)) = true)
    (hin : ∀ i ∈ varOccs t, InS I (c.sortName (vars.getD i 0)) (e.evalEvar (tbl.ev (canonKey c vars i)))) :
    ∀ a, (KoreAML.tr ⟨tbl, []⟩ (Term.kore c (canonVars c vars) t)).interpret I e a → Inh I τ a := fun a ha =>
  (KoreAML.interp_inhOf_of (hτ tbl e)).mp
    (HoldsShape.inhOf_srtOf_inS.mpr (rhsSort_own hd hI hg fns_headsOK ht hc hin a ha))

section
variable {c : Semantics} {ss : List Srt} {ks : List Sym} {M : Type} [Inhabited M]
  {I : Interpretation KoreAML.Sym M}

/-- **Lemma A at the decided names** (`LemmaAAt`), in a model of `Γown`, at any variables and any
table: `rhsSort_own` over the right side's context of the definition's functions. -/
theorem lemmaA_own (hd : detachedB c ss ks = true) (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks))
    [OvlOK c] (hg : genWf c = true) : LemmaAAt c (DetachedB.names c ss ks) I :=
  fun ht hn hin m hm => rhsSort_own hd hI hg fns_headsOK ht (clean_of_psyms hn) hin m hm

/-- **`WA` is sound in a model of `Γown` at the decided names**: what `rpred_inv`'s definedness case
reads of a clean well-sorted term on its left. -/
theorem wsound_own (hd : detachedB c ss ks = true) (hI : I ⊧ᴵP TieCheck.ΓownSound c (DetachedB.names c ss ks))
    [OvlOK c] (hg : genWf c = true) : WSound I (WA c (DetachedB.names c ss ks)) :=
  WSound.ofLemmaA (lemmaA_own hd hI hg)

end

/-! ## Lemma B: the binders of a well-sorted condition that `Cond.bound` accepts have numbered sorts

A binder an atom holds has its sort from the atom's sorting; a binder no atom holds has a sort
`Cond.bound` asks to be confined or to have a value. Each of these is numbered. -/

section
variable {c : Semantics}

/-- **The sort of an `\exists` binder that `Cond.bound` accepts is numbered**: a confined sort is
Bool or a sort of constructor terms, and a sort with a value is the sort of that value. -/
theorem exBinder_numbered (h : c.coreOK = true) (hm : Model.HypModelCore c) {s : Srt}
    (hs : c.confined s = true ∨ c.hasValue s = true) : s < nRegSorts + c.sortNames.length := by
  rcases hs with hs | hs
  · exact Model.confined_numberedStdI hm hs
  · obtain ⟨v, hv⟩ := hasValue_value h hs
    exact Model.sortOf_numbered hm hv

/-- **The sort of an `exMatch` binder that `Cond.bound` accepts is numbered**: its variable is held
under constructors by the sorted pattern, whose sort is numbered, or its sort is confined. -/
theorem matchBinder_numbered (hm : Model.HypModelCore c) {vars ys : List Srt} {s : Srt} {p : Term}
    (hp : sortOfTerm c.patCtxNF (vars ++ ys) p = some s) (hn : s < nRegSorts + c.sortNames.length)
    {j : Nat} {y : Srt} (hy : ys[j]? = some y)
    (hb : (ctorOccs c p).contains (vars.length + j) = true ∨ c.confined y = true) :
    y < nRegSorts + c.sortNames.length := by
  rcases hb with hb | hb
  · refine Model.varOccs_num hm p (sortOfTerm_all_of_nf hp) hn (vars.length + j)
      (Model.ctorOccs_varOccsStdI p _ (List.contains_iff_mem.mp hb)) y ?_
    rw [List.getElem?_append_right (by omega)]
    simpa using hy
  · exact Model.confined_numberedStdI hm hb

/-- Every sort a binder of the condition binds (an `ex`'s, an `all`'s, each of an `exMatch`'s)
satisfies `P`. -/
def _root_.KCore.Cond.BindersIn (P : Srt → Prop) : Cond → Prop
  | .not p => p.BindersIn P
  | .and p q | .or p q | .implies p q => p.BindersIn P ∧ q.BindersIn P
  | .exMatch ys _ _ _ body => (∀ y ∈ ys, P y) ∧ body.BindersIn P
  | .ex s body | .all s body => P s ∧ body.BindersIn P
  | .top | .bot | .ceil .. | .equals .. | .mem .. => True

/-- **Lemma B over a condition**: every binder of a well-sorted condition (`condOK`) that
`Cond.bound` accepts has a numbered sort, by `exBinder_numbered`, `confined_numberedStdI` and
`matchBinder_numbered` at each binder. -/
theorem condBinders_numbered (h : c.coreOK = true) (hm : Model.HypModelCore c) :
    ∀ (p : Cond) {vars : List Srt}, c.condOK vars p = true → Cond.bound c vars.length p = true →
      p.BindersIn (· < nRegSorts + c.sortNames.length)
  | .top, _, _, _ | .bot, _, _, _ => trivial
  | .ceil .., _, _, _ | .equals .., _, _, _ | .mem .., _, _, _ => trivial
  | .not p, vars, hok, hb => by
    rw [Semantics.condOK] at hok; rw [Cond.bound] at hb
    exact condBinders_numbered h hm p hok hb
  | .and p q, vars, hok, hb | .or p q, vars, hok, hb | .implies p q, vars, hok, hb => by
    rw [Semantics.condOK, Bool.and_eq_true] at hok; rw [Cond.bound, Bool.and_eq_true] at hb
    exact ⟨condBinders_numbered h hm p hok.1 hb.1, condBinders_numbered h hm q hok.2 hb.2⟩
  | .ex s body, vars, hok, hb => by
    rw [Semantics.condOK] at hok; rw [Cond.bound, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hb
    refine ⟨exBinder_numbered h hm (hb.1.imp id (·.1)), ?_⟩
    exact condBinders_numbered h hm body hok (by simpa using hb.2)
  | .all s body, vars, hok, hb => by
    rw [Semantics.condOK] at hok; rw [Cond.bound, Bool.and_eq_true] at hb
    exact ⟨Model.confined_numberedStdI hm hb.1, condBinders_numbered h hm body hok (by simpa using hb.2)⟩
  | .exMatch ys s p t body, vars, hok, hb => by
    have hp := Semantics.condOK_exMatch_nf c hok
    rw [Semantics.condOK] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rw [Cond.bound, Bool.and_eq_true, List.all_eq_true] at hb
    refine ⟨fun y hy => ?_, condBinders_numbered h hm body hok.1.2 (by simpa using hb.2)⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hbj := hb.1 j (List.mem_range.mpr hj)
    rw [Bool.or_eq_true, List.getElem?_eq_getElem hj] at hbj
    exact matchBinder_numbered hm hp hok.2 (List.getElem?_eq_getElem hj) (hbj.imp id (by simpa using ·))

end

end Faithful

end KCore
