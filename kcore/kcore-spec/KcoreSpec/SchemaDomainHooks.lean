import KcoreSpec.SchemaDomainValues

/-! The entire fixed-hook graph at a scalar declaration in reach, including stated
undefinedness. A silent point has no item in this disjunct of ΓDomains. -/

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful KoreAML

variable {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {c : Semantics} {sig : CtorSig}

/-- Every sorted argument tuple is literal and the declaration states its graph. -/
def statedScalarHook (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) (sig : CtorSig) : Bool :=
  sig.args.all (scalarValueShape c) && scalarHookHead Rs Cs k c sig

private theorem scalarTuple {vs : List GroundTerm} {ss : List Srt}
    (hvs : c.sortsOf vs = some ss) (hshape : ss.all (scalarValueShape c) = true)
    (hs : ss.all Spec.litSorts.contains = true) :
    ∃ xs : List (Srt × Lit), xs.map Prod.fst = ss ∧
      xs.all (fun (s,l) => Spec.litOf s l) = true ∧ vs = xs.map (fun (s,l) => .dv s l) := by
  induction vs generalizing ss with
  | nil => cases hvs; exact ⟨[], rfl, rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨s, ss, hv, htail, rfl⟩ := sortsOf_cons.mp hvs
    simp only [List.all_cons, Bool.and_eq_true] at hs hshape
    obtain ⟨l, rfl, hl⟩ := literal_of_scalarValueShape hshape.1 hv
    have hn : s < nRegSorts := by
      have hm := List.contains_iff_mem.mp hs.1
      simp only [Spec.litSorts, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Lib.carrier_of_lt _ hn] at hl
    obtain ⟨xs, rfl, hx, rfl⟩ := ih htail hshape.2 hs.2
    exact ⟨(s,l) :: xs, rfl, by simp only [List.all_cons, hl, hx, Bool.and_self], rfl⟩

private def litArgs (c : Semantics) (xs : List (Srt × Lit)) :=
  xs.map fun (s,l) => Kore.Pattern.dv (srtOf c s) l.text

private def applied (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) :=
  appList (symHead c f) (xs.map fun (s,l) => ClosedEntail.dvPat l.text (c.sortName s))

private def noValue (c : Semantics) (sig : CtorSig) (xs : List (Srt × Lit)) : P :=
  let R : P := .evar ⟨1⟩
  guarded [sortGuard ⟨1⟩] (sNot R (sCeil (KCore.sortP (c.sortName sig.result)) R
    (applied c sig.name xs)) ≡ inhOf R)

private theorem tr_noValue {xs : List (Srt × Lit)} (hreg : sig ∈ hookSigs)
    (ha : k.aliasNames.contains (c.symName sig.name) = false) :
    (Spec.readingItem k "kk:t405-hook-attribute" ⟨[Spec.sortR], .not (.var Spec.sortR)
      (.ceil (srtOf c sig.result) (.var Spec.sortR)
        (.app ⟨⟨c.symName sig.name⟩⟩ [] (litArgs c xs))), []⟩).pat = noValue c sig xs := by
  have hvars : varsOfList (litArgs c xs) = [] ∧ freeOfList [] (litArgs c xs) = [] := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      obtain ⟨s,l⟩ := x
      simpa only [litArgs, List.map_cons, varsOfList, freeOfList, varsOf, freeOf,
        srtOf, srt, sortVarsOf, sortVarsOfList, List.nil_append] using ih
  simp only [Spec.readingItem, Spec.axiomItem, trAxiom, tableOf, varsOf, freeOf, sortOf,
    srtOf, srt, sortVarsOf, sortVarsOfList, hvars.1, hvars.2, tr, ha, Bool.false_eq_true, ite_false,
    trArgs_appList, noValue, applied, symHead, hook_noInst_irs hreg, List.nil_append, List.append_nil]
  simp only [litArgs, List.map_map]
  rfl

private theorem signatureSat {it : Item} (hit : it ∈ (Theory.ofDefinition k).signature)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) : I ⊧ᴵ it.pat :=
  hI _ (.inl (specFull_of_mem (List.mem_append_left _ (List.mem_append_left _ hit))))

private theorem declaredCarrier {N : String} (hd : literalSortDeclared k N = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    ∃ σ, IsSort I σ ∧ (∀ a, I.evalSymb (.sort ("Sort" ++ N)) a ↔ a = σ) ∧ ∃ m, Inh I σ m := by
  simp only [literalSortDeclared, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hd
  obtain ⟨⟨_, _, b⟩, hd, rfl, rfl⟩ := hd
  have hD := defOK_of (sat_definedness hI)
  obtain ⟨σ, hS, hs⟩ := sortConst_of (n := "Sort" ++ N) (b := b) hD (signatureSat (by
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩))))))) hI)
  obtain ⟨m, hm⟩ := nonempty_of (n := "Sort" ++ N) (b := b) hD (e := val0) (signatureSat (by
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩)))))) hI)
  exact ⟨σ, hs, hS, m, (interp_inhOf_of hS).mp hm⟩

private theorem literalBound {N l : String} (hd : literalSortDeclared k N = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (e : Valuation M) {m : M} (hm : (ClosedEntail.dvPat l N).interpret I e m) :
    (inhOf (KCore.sortP N)).interpret I e m := by
  obtain ⟨σ, hs, hS, _⟩ := declaredCarrier hd hI
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hD := defOK_of (sat_definedness hI)
  have ar := hI _ (.inl (.inr (.inr (.inr (.inl ⟨l, rfl⟩))))) u m
  have inc := ar (show (sortGuard ⟨1⟩).interpret I u m from
    (interp_member hD).mpr (interp_sortsDomain.mpr hs))
  obtain ⟨tag, a, ht, ha, hap⟩ := interp_app.mp hm
  apply (interp_inhOf_of hS).mpr
  apply (interp_inhOf_of (S := .evar ⟨1⟩) (e := u) (σ := σ) (fun _ => Iff.rfl)).mp
  exact (interp_included hD).mp inc m (interp_app.mpr ⟨tag, σ, ht, rfl, (hS a).mp ha ▸ hap⟩)

private theorem empty_of_noValue {xs : List (Srt × Lit)}
    (hd : literalSortDeclared k (c.sortName sig.result) = true)
    (hx : xs.all (fun x => literalSortDeclared k (c.sortName x.1)) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hAr : I ⊧ᴵ (appList (symHead c sig.name) (xs.map (fun x => inhOf (KCore.sortP (c.sortName x.1)))) ⊆⊆
      inhOf (KCore.sortP (c.sortName sig.result))))
    (hN : I ⊧ᴵ noValue c sig xs) :
    I ⊧ᴵ (applied c sig.name xs ≡ ⊥) := by
  obtain ⟨σ, hs, hS, m, hm⟩ := declaredCarrier hd hI
  have hD := defOK_of (sat_definedness hI)
  have hc : I ⊧ᴵ ceilDefItem.pat := signatureSat (by
    simp only [Theory.ofDefinition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact .inl (.inl (.inr (.inr trivial)))) hI
  intro e a
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hg := hN u m (show (sortGuard ⟨1⟩).interpret I u m from
    (interp_member hD).mpr (interp_sortsDomain.mpr hs))
  have hn := (interp_sNot.mp (((interp_equal hD).mp hg m).mpr
    ((interp_inhOf_of (σ := σ) (fun _ => Iff.rfl)).mpr hm))).1
  have bound : ∀ b, (applied c sig.name xs).interpret I u b → Inh I σ b := by
    intro b hb
    apply (interp_inhOf_of (e := u) (S := KCore.sortP (c.sortName sig.result)) hS).mp
    apply (interp_included hD).mp (hAr u m) b
    obtain ⟨f, hf, bs, hbs, hap⟩ := (interp_appList _ _ _).mp hb
    apply (interp_appList _ _ _).mpr
    refine ⟨f, hf, bs, ?_, hap⟩
    clear hap hb hN hg hn hAr
    induction xs generalizing bs with
    | nil => exact hbs
    | cons x xs ih =>
      obtain ⟨s,l⟩ := x
      simp only [List.all_cons, Bool.and_eq_true] at hx
      cases hbs with
      | cons hb ht => exact .cons (literalBound hx.1 hI _ hb) (ih hx.2 _ ht)
  have he := (interp_sCeil (e := u) (S := KCore.sortP (c.sortName sig.result)) (S' := .evar ⟨1⟩)
    hD hc hS (σ' := σ) (fun _ => Iff.rfl) hs hs bound m)
  have closed : Closed (applied c sig.name xs) := (symHead_closed _).appList (by
    rintro p hp
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hp
    exact (Closed.sym _).app (Closed.sym _))
  apply (interp_equal hD).mpr
  intro b
  exact ⟨fun hb => (hn (he.mpr ⟨⟨b, (closed.interp e u b).mp hb⟩, hm⟩)).elim, False.elim⟩

/-- ΓDomains' hook disjunct for every sorted tuple at a checked head, on either answer. -/
theorem graph_of_statedScalarHook (hreg : sig ∈ hookSigs) (hh : statedScalarHook Rs Cs k c sig = true)
    {vs : List GroundTerm} {r : Option GroundTerm} (hvs : c.sortsOf vs = some sig.args)
    (answer : hook sig.name vs = some r) (nonsilent : r = none → silent sig.name vs = false)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ (KoreAML.den (symApp c sig.name (GroundTerm.koreList c vs)) ≡
      (match r with | some v => KCore.den c v | none => ⊥)) := by
  obtain ⟨hshape, head⟩ := Bool.and_eq_true_iff.mp hh
  have hh' := head
  simp only [scalarHookHead, Bool.and_eq_true, List.all_cons, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hh'
  obtain ⟨⟨⟨⟨hlit, hres, hargs⟩, ha⟩, d, hd, ⟨⟨⟨⟨hn, hsig⟩, hr⟩, hdargs⟩, hdres⟩⟩, har⟩ := hh'
  obtain ⟨xs, args, typed, rfl⟩ := scalarTuple hvs hshape hlit.2
  cases r with
  | some v => exact graph_of_scalarHook hreg head args typed answer hI
  | none =>
    let ax : Kore.Axiom := ⟨[Spec.sortR], .not (.var Spec.sortR)
      (.ceil (srtOf c sig.result) (.var Spec.sortR) (.app ⟨⟨c.symName sig.name⟩⟩ [] (litArgs c xs))), []⟩
    have hz : sig.args.zip (xs.map Prod.snd) = xs := by rw [← args, List.zip_map']; simp
    have hlen : (xs.map Prod.snd).length = d.args.length := by simp [hdargs, ← args]
    have hpats : ((d.args.zip (xs.map Prod.snd)).map fun (S,l) => Kore.Pattern.dv S l.text) =
        litArgs c xs := by rw [hdargs, ← args, List.map_map, List.zip_map', List.map_map]; rfl
    have hguard : (sig.result :: sig.args).all Spec.litSorts.contains = true :=
      by simpa only [List.all_cons, Bool.and_eq_true] using hlit
    have hax : Spec.hookLitAxiom? d (xs.map Prod.snd) = some ax := by
      simp only [Spec.hookLitAxiom?, hsig, hlen, hguard, typed, guard, pure, bind, Option.bind,
        hn, hpats, hdres, Spec.litRhs?, Spec.litVals, hz, answer, nonsilent rfl]
      rfl
    have hn' := hI _ (show theory Rs Cs Hs k (Spec.readingItem k "kk:t405-hook-attribute" ax).pat from
      .inl (.inr (.inl (.inl ⟨d, hd, hr, .inl ⟨rfl, _, _, hax, rfl⟩⟩))))
    rw [show (Spec.readingItem k "kk:t405-hook-attribute" ax).pat = _ from tr_noValue hreg ha] at hn'
    rw [← args, List.all_map] at hargs
    rw [← args, List.map_map] at har
    have hempty := empty_of_noValue hres hargs hI (certify1_sound har (sat_textSentences hI)) hn'
    change I ⊧ᴵ (tr ⟨[], []⟩ _ ≡ ⊥)
    rw [tr_symApp, trArgs_appList, DetachedB.koreList_map]
    simp only [List.map_map]
    exact hempty


/-- The parameter implements a declared KEQUAL.ite instance at this result sort. -/
def statedIteHead (k : Kore.Definition) (c : Semantics) (p : ParamSig) : Bool :=
  c.litSort Srt.bool && literalSortDeclared k (c.sortName p.sig.result) &&
    p.impl == some kIte && p.sig == RegistryIte.signature p.sig.name p.sig.result &&
    c.lookupParam p.sig.name == some p &&
    match instDecode? (c.symName p.sig.name) with
    | some (head, [s]) => s == c.sortName p.sig.result &&
        (Spec.symDecls k).any (fun d => d.name == head &&
          decide (Spec.iteCondition? k d = some (srtOf c Srt.bool)))
    | _ => false

private theorem denotingElement {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : DefOK I) {s : Srt} {σ : M} (hS : ∀ a, I.evalSymb (.sort ("Sort" ++ c.sortName s)) a ↔ a = σ)
    {v : GroundTerm} (hv : I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c v ≡ .evar ⟨1⟩))
    (e : Valuation M) : ∃ a, Inh I σ a ∧ ∀ m, (KCore.den c v).interpret I e m ↔ m = a := by
  obtain ⟨a, hmem, he⟩ := interp_sExists.mp (hv e default)
  have hin := (interp_member hD).mp hmem
  simp only [Function.update_same] at hin
  refine ⟨a, (interp_inhOf_of hS).mp hin, fun m => ?_⟩
  rw [(den_closed c v).interp e ⟨Function.update e.evalEvar ⟨1⟩ a, e.evalSvar⟩ m,
    (interp_equal hD).mp he m, interp_evar]
  simp only [Function.update_same]

/-- The two sorted equations of KEQUAL.ite give the parameter graph on ground branches
which denote single elements of their carrier. This includes nonliteral result sorts when
their value items have been proved. -/
theorem graph_of_statedIte {p : ParamSig} (hh : statedIteHead k c p = true)
    {vs : List GroundTerm} (ht : c.sortsOf vs = some p.sig.args)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (values : ∀ v, c.sortOf v = some p.sig.result → I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName p.sig.result))
      (KCore.den c v ≡ .evar ⟨1⟩)) :
    I ⊧ᴵ (KoreAML.den (symApp c p.sig.name (GroundTerm.koreList c vs)) ≡
      match c.paramVal p.sig.name vs with | some v => KCore.den c v | none => ⊥) := by
  simp only [statedIteHead, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨⟨hb, hd⟩, hi⟩, ha⟩, hl⟩, hw⟩ := hh
  split at hw
  · next head s he =>
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
      obtain ⟨rfl, d, hmem, rfl, hc⟩ := hw
      have inst : RegistryIte.Instance c p d.name p.sig.result := ⟨hl, hi, ha, he⟩
      have hargs := congrArg CtorSig.args ha
      rw [hargs] at ht
      change c.sortsOf vs = some [Srt.bool, p.sig.result, p.sig.result] at ht
      obtain ⟨v, x, y, rfl, hv, hx, hy⟩ : ∃ v x y, vs = [v,x,y] ∧ c.sortOf v = some Srt.bool ∧
          c.sortOf x = some p.sig.result ∧ c.sortOf y = some p.sig.result := by
        cases vs with
        | nil => cases ht
        | cons v vs =>
          obtain ⟨hv, ht⟩ := sortsOf_eq_cons.mp ht
          cases vs with
          | nil => cases ht
          | cons x vs =>
            obtain ⟨hx, ht⟩ := sortsOf_eq_cons.mp ht
            obtain ⟨y, rfl, hy⟩ := EmptyInh.sortsOf_single ht
            exact ⟨_, _, _, rfl, hv, hx, hy⟩
      obtain ⟨b, rfl⟩ := boolValuesCl hb hv
      have ret := inst.value b ⟨x, hx⟩ ⟨y, hy⟩
      simp only [bool] at ret
      rw [ret, symApp_inst he]
      obtain ⟨σ, hs, hS, _⟩ := declaredCarrier hd hI
      have hD := defOK_of (sat_definedness hI)
      intro e m
      obtain ⟨a, hax, hdx⟩ := denotingElement hD hS (values _ hx) e
      obtain ⟨z, haz, hdy⟩ := denotingElement hD hS (values _ hy) e
      let u : Valuation M := ⟨fun i => if i = ⟨1⟩ then σ else if i = ⟨2⟩ then a else z, e.evalSvar⟩
      have law := iteBranch_at hD b (hI _ (.inl (.inr (.inl (iteBranch_of_decl hmem hc b))))) u
        (show IsSort I σ from hs) (show Inh I σ a from hax) (show Inh I σ z from haz)
      have eqHead : ∀ m, (sym (.symbol d.name) ⬝ KCore.sortP (c.sortName p.sig.result)).interpret I e m ↔
          (sym (.symbol d.name) ⬝ .evar ⟨1⟩).interpret I u m :=
        interp_app_congr (fun _ => Iff.rfl) hS
      have eqBool : ∀ m, (KCore.den c (bool b)).interpret I e m ↔
          (sym (.dv (toString b)) ⬝ trSort [] (srtOf c Srt.bool)).interpret I u m := by
        cases b <;> intro m <;> rfl
      have same := interp_app_congr (interp_app_congr (interp_app_congr eqHead eqBool)
        (ψ' := .evar ⟨2⟩) hdx) (ψ' := .evar ⟨3⟩) hdy
      apply (interp_equal hD).mpr
      intro n
      have result := (same n).trans (law n)
      cases b
      · exact result.trans (hdy n).symm
      · exact result.trans (hdx n).symm
  · contradiction

end KCore.TieCheck
