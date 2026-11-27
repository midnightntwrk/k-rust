/-
  A decided form of `Detached`: `detachedB c ss ks` for lists of registry sorts `ss` and of
  interpreted hooked symbols `ks`, and `detached_of_decided`: where it is true, the names of `ss`
  and `ks` (`detachedNames`) are detached from `c`.

  The check has two parts. The parts of the theory that are lists (the signature's items, the
  constructor items, the function and rule items, the step's closure, the collections' no-junk
  items and axioms, `boolClosed`) are read item by item: no symbol of an item is a detached name,
  or the item is the sort constant of a sort of `ss`, the arity of a hook of `ks`, or the no-junk
  item of a library collection whose sort is in `ss`. The parts that are stated at every value (the
  graphs, the fallbacks, the value items, distinctness) are covered by the signatures: no symbol
  that builds a value of a sort outside `ss` and no sort such a value holds has a detached name, so
  a value's pattern names none; and a hook outside `ks`, a parameter symbol and a function have no
  detached name and no sort of a detached name in their signature.
-/
import KcoreSpec.RegistryOwn
import KcoreSpec.HypWf
import KcoreSpec.ModelDen
import KcoreSpec.StepClosurePadIx

set_option autoImplicit false

namespace KCore

open ML Faithful

namespace DetachedB

variable (c : Semantics) (ss : List Srt) (ks : List Sym)

/-- The names of the sorts `ss` and of the symbols `ks`, as symbols of the theory. -/
def names : KoreAML.Sym → Prop := fun σ =>
  (∃ s ∈ ss, σ = .sort ("Sort" ++ c.sortName s)) ∨ (∃ k ∈ ks, σ = .symbol (c.symName k))

/-- `names`, decided. -/
def isName : KoreAML.Sym → Bool
  | .sort n => ss.any fun s => "Sort" ++ c.sortName s == n
  | .symbol n => ks.any fun k => c.symName k == n
  | _ => false

/-- Detaching registry slots leaves every allocated user symbol available to the text. -/
theorem isName_ownSymbol {i : Nat} (hi : i < c.symNames.length) (hks : ∀ k ∈ ks, k < nRegSyms) :
    isName c ss ks (.symbol (c.symName (nRegSyms + i))) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨k, hk, he⟩ := List.any_eq_true.mp h
  exact c.symName_reg_ne_own (hks k hk) hi (beq_iff_eq.mp he)

/-- Detaching registry slots leaves every allocated user sort available to the text. -/
theorem isName_ownSort {i : Nat} (hi : i < c.sortNames.length) (hss : ∀ s ∈ ss, s < nRegSorts) :
    isName c ss ks (.sort ("Sort" ++ c.sortName (nRegSorts + i))) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  exact c.sortName_reg_ne_own (hss s hs) hi (by simpa using beq_iff_eq.mp he)

/-- No symbol of the pattern is one of the names. -/
def clean (φ : KoreAML.P) : Bool := (psyms φ).all fun σ => !isName c ss ks σ

/-- The sort's name is none of the names. -/
def sOK (s : Srt) : Bool := !isName c ss ks (.sort ("Sort" ++ c.sortName s))

/-- The symbol's name is none of the names. -/
def kOK (f : Sym) : Bool := !isName c ss ks (.symbol (c.symName f))

/-- The head `symApp` writes for `f`, and each sort it writes the head at, names none of the names:
the head and the sorts the decoder reads from the symbol's name (`instDecode?`), or the name. -/
def appOK (f : Sym) : Bool :=
  match instDecode? (c.symName f) with
  | some (h, xs) => !isName c ss ks (.symbol h) && xs.all fun x => !isName c ss ks (.sort ("Sort" ++ x))
  | none => kOK c ss ks f

/-- `appOK` reads the head `symApp` writes and its sorts. -/
theorem appOK_of_symApp {f : Sym} {h : String} {xs : List String}
    (hw : ∀ ps, symApp c f ps = .app ⟨⟨h⟩⟩ (xs.map KoreAML.srt) ps) :
    appOK c ss ks f = (!isName c ss ks (.symbol h) && xs.all fun x => !isName c ss ks (.sort ("Sort" ++ x))) := by
  unfold appOK
  cases hX : instDecode? (c.symName f) with
  | some p =>
    obtain ⟨h', xs'⟩ := p
    obtain ⟨rfl, rfl⟩ := symApp_writes_eq_iha hw (h' := h') (xs' := xs') (fun ps => symApp_inst hX)
    rfl
  | none =>
    obtain ⟨rfl, rfl⟩ := symApp_writes_eq_iha hw (h' := c.symName f) (xs' := [])
      (fun ps => symApp_noInst hX)
    simp [kOK]

/-- A symbol whose name the decoder reads as no instance is read by its name (`kOK`). -/
theorem appOK_noInst {f : Sym} (h : instDecode? (c.symName f) = none) : appOK c ss ks f = kOK c ss ks f := by
  unfold appOK; rw [h]

/-- The values of a sort outside the names are built from symbols and sorts outside the names:
constructors, overloading symbols and parameter symbols with their argument sorts, both sorts of
a subsort pair, the injection, and the symbols and entry sorts of a collection sort outside the
names. -/
def valuesB : Bool :=
  (c.ctorSigs ++ c.ovlSigs ++ c.params.map (·.sig)).all (fun k => kOK c ss ks k.name && k.args.all (sOK c ss ks)) &&
  c.subsorts.all (fun p => sOK c ss ks p.1 && sOK c ss ks p.2) &&
  c.allColls.all (fun k => !sOK c ss ks k.sort ||
    (kOK c ss ks k.unit && kOK c ss ks k.elem && kOK c ss ks k.concat && sOK c ss ks k.key &&
      k.val.all (sOK c ss ks))) &&
  !isName c ss ks (.symbol "inj")

/-- The symbols the theory applies at values have no name among the names and no sort of such a
name in their signature: a hook outside `ks`, a parameter symbol, a function; and a hook of `ks`
is an interpreted hooked symbol. -/
def graphsB : Bool :=
  hookSigs.all (fun k => !kOK c ss ks k.name ||
    (appOK c ss ks k.name && (k.result :: k.args).all (sOK c ss ks))) &&
  c.params.all (fun k => appOK c ss ks k.sig.name && (k.sig.result :: k.sig.args).all (sOK c ss ks)) &&
  c.allFns.all (fun f => appOK c ss ks f.label && (f.result :: f.args).all (sOK c ss ks))

/-- A sort with one of the names is a sort of `ss`: every numbered sort outside `ss` has another
name, and so has the empty name, which a sort without a number has. -/
def sortsB : Bool :=
  ss.all (fun s => decide (s < nRegSorts)) &&
  (kernelSorts c).all (fun s => sOK c ss ks s || ss.contains s) &&
  !isName c ss ks (.sort ("Sort" ++ ""))

/-- The item is the sort constant of a sort of `ss` or the arity of a hook of `ks`. -/
def regSig (φ : KoreAML.P) : Bool :=
  ss.any (fun s => φ == (KoreAML.sortConstantItem (sortDeclOf c s)).pat) ||
  hookSigs.any (fun h => ks.contains h.name && φ == (symArityItem c h).pat)

/-- `consItemsK c` with the subsorts `sub`, the order `le` and the common lower bounds `lb` as
arguments: at `c.subsorts`, `c.le` and `c.lowerBounds` it is `consItemsK c`
(`consItemsK_eq_withCdp`). -/
def consItemsKWithCdp (sub : List (Srt × Srt)) (le : Srt → Srt → Bool) (lb : Srt → Srt → List Srt) :
    List KoreAML.Item :=
  let n := c.sortName
  let ovlArgs := fun (g : Gen) => match g with
    | .ctor k => if c.isOvl k.name then (c.lookupOvl k.name).map fun o => (c.ovlOver o).map fun kg => kg.args.map n
      else none
    | .inj _ => none
  let perSort := (consSorts c).flatMap fun N =>
    let gs := c.gens N
    let fr := gs.filter (!c.isOpenGen ·)
    (fr.map fun g =>
      if c.fnOvl g then KoreAML.Cons.funUncItem (n N) (Gen.toK c g) ((ovlArgs g).getD [])
      else KoreAML.Cons.funItem (n N) (Gen.toK c g)) ++
    ((fr.filter fun g => !(Gen.toK c g).argSorts.isEmpty).map fun g =>
      if c.fnOvl g then KoreAML.Cons.injUncItem (n N) (Gen.toK c g) ((ovlArgs g).getD [])
      else KoreAML.Cons.injItem (n N) (Gen.toK c g)) ++
    (pairs fr).flatMap (fun (g, g') => match g, g' with
      | .inj a, .inj b =>
        if le a b || le b a then []
        else match lb a b with
          | [] => [KoreAML.Cons.distItem (n N) (Gen.toK c g) (Gen.toK c g')]
          | lbs => [distLbItem (n N) (n a) (n b) (lbs.map n)]
      | _, _ =>
        if c.distGuarded g g' then
          [KoreAML.Cons.distUncItem (n N) (Gen.toK c g) (Gen.toK c g') (ovlArgs g) (ovlArgs g')]
        else [KoreAML.Cons.distItem (n N) (Gen.toK c g) (Gen.toK c g')]) ++
    (if gs.isEmpty then [] else [KoreAML.Cons.noJunkItem (n N) (gs.map (Gen.toK c))])
  let coh := sub.flatMap fun (a, b) =>
    (sub.filter (·.1 == b)).map fun (_, e) => KoreAML.Cons.cohItem (n a) (n b) (n e)
  let ovlEqs := c.ovls.flatMap fun o => (c.ovlOver o).map fun kg => KoreAML.Cons.ovlEqItem (toK c o.sig) (toK c kg)
  perSort ++ coh ++ ovlEqs ++ lawItemsK c

theorem consItemsK_eq_withCdp : consItemsK c = consItemsKWithCdp c c.subsorts c.le c.lowerBounds := rfl

/-- `consItemsK c` computed with `c.subsorts`, its first sorts and each sort's supersorts
(`NatMap.group`) built once per call, where `Semantics.le` and `Semantics.lowerBounds` build the
subsorts again at each comparison (`lowerBounds` at each sort it tries). The compiled code computes
`consItemsK` as it (`consItemsK_eq_fastCdp`), so that `listsB` and the code after it here read
`consItemsK` at that cost. -/
def consItemsKFastCdp : List KoreAML.Item :=
  let sub := c.subsorts
  let up := NatMap.group sub
  let cands := (sub.map (·.1)).eraseDups
  consItemsKWithCdp c sub (fun a b => a == b || (NatMap.succs up a).contains b)
    (fun a b => sortBy id (cands.filter fun s => (NatMap.succs up s).contains a && (NatMap.succs up s).contains b))

/-- `consItemsKFastCdp` is `consItemsK`: the supersorts trie holds exactly the subsort pairs
(`NatMap.mem_group`). -/
@[csimp] theorem consItemsK_eq_fastCdp : @consItemsK = @consItemsKFastCdp := by
  funext c
  have hup : ∀ a b, (NatMap.succs (NatMap.group c.subsorts) a).contains b = c.subsorts.contains (a, b) := by
    intro a b
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, NatMap.mem_group]
  have hle : (fun a b => a == b || (NatMap.succs (NatMap.group c.subsorts) a).contains b) = c.le := by
    funext a b; simp only [hup, Semantics.le]
  have hlb : (fun a b => sortBy id (((c.subsorts.map (·.1)).eraseDups).filter fun s =>
      (NatMap.succs (NatMap.group c.subsorts) s).contains a &&
        (NatMap.succs (NatMap.group c.subsorts) s).contains b)) = c.lowerBounds := by
    funext a b; simp only [hup, Semantics.lowerBounds]
  show consItemsK c = consItemsKWithCdp c c.subsorts _ _
  rw [hle, hlb]
  exact consItemsK_eq_withCdp c

/-- The parts of the theory that are lists. -/
def listsB : Bool :=
  (sigItems c).all (fun it => clean c ss ks it.pat || regSig c ss ks it.pat) &&
  (consItemsK c ++ fnItems c ++ ruleItems c ++ [stepClosureItem c]).all (fun it => clean c ss ks it.pat) &&
  c.allColls.all (fun k =>
    if builtinColls.contains k && ss.contains k.sort then (collAxioms c k).isEmpty
    else clean c ss ks (collNoJunk c k) && (collAxioms c k).all (clean c ss ks)) &&
  clean c ss ks (boolClosed c)

end DetachedB

open DetachedB in
/-- **`Detached`, decided**, for registry sorts `ss` and interpreted hooked symbols `ks`: every
symbol of `ks` is an interpreted hooked symbol and every sort with a name of `ss` is a registry
sort of `ss` (`sortsB`); no library collection with axioms has its sort in `ss`; each item of the
theory's lists names none of them or is the registry's own (`listsB`); the values of the other
sorts (`valuesB`) and the symbols applied at values (`graphsB`) name none of them. -/
def detachedB (c : Semantics) (ss : List Srt) (ks : List Sym) : Bool :=
  sortsB c ss ks && ks.all (fun k => hookSigs.any (·.name == k)) &&
  builtinColls.all (fun k => sOK c ss ks k.sort || (collAxioms c k).isEmpty) &&
  listsB c ss ks && valuesB c ss ks && graphsB c ss ks

namespace DetachedB

variable {c : Semantics} {ss : List Srt} {ks : List Sym}

theorem isName_iff {σ : KoreAML.Sym} : isName c ss ks σ = true ↔ names c ss ks σ := by
  unfold names
  cases σ
  case sort n =>
    simp only [isName, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact .inl ⟨s, hs, rfl⟩
    · rintro (⟨s, hs, he⟩ | ⟨k, hk, he⟩)
      · exact ⟨s, hs, (KoreAML.Sym.sort.inj he).symm⟩
      · cases he
  case symbol n =>
    simp only [isName, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact .inr ⟨k, hk, rfl⟩
    · rintro (⟨s, hs, he⟩ | ⟨k, hk, he⟩)
      · cases he
      · exact ⟨k, hk, (KoreAML.Sym.symbol.inj he).symm⟩
  all_goals
    exact ⟨fun h => Bool.noConfusion (show false = true from h),
      by rintro (⟨s, hs, he⟩ | ⟨k, hk, he⟩) <;> cases he⟩

/-! ## Patterns without a name -/

@[simp] theorem clean_symbol (σ : KoreAML.Sym) : clean c ss ks (.symbol σ) = !isName c ss ks σ := by
  simp [clean, psyms]
@[simp] theorem clean_app (a b : KoreAML.P) : clean c ss ks (a ⬝ b) = (clean c ss ks a && clean c ss ks b) := by
  simp [clean, psyms, List.all_append]
@[simp] theorem clean_imp (a b : KoreAML.P) : clean c ss ks (a ⇒ b) = (clean c ss ks a && clean c ss ks b) := by
  simp [clean, psyms, List.all_append]
@[simp] theorem clean_ex (x : EVar) (a : KoreAML.P) : clean c ss ks (.existential x a) = clean c ss ks a := by
  simp [clean, psyms]
@[simp] theorem clean_mu (X : SVar) (a : KoreAML.P) : clean c ss ks (.mu X a) = clean c ss ks a := by
  simp [clean, psyms]
@[simp] theorem clean_bot : clean c ss ks (⊥ : KoreAML.P) = true := rfl
@[simp] theorem clean_evar (x : EVar) : clean c ss ks (.evar x : KoreAML.P) = true := rfl
@[simp] theorem clean_svar (X : SVar) : clean c ss ks (.svar X : KoreAML.P) = true := rfl
@[simp] theorem isName_defined : isName c ss ks (HasDefined.defined : KoreAML.Sym) = false := rfl

theorem clean_spec {φ : KoreAML.P} (h : clean c ss ks φ = true) : ¬ ∃ σ ∈ psyms φ, names c ss ks σ := by
  rintro ⟨σ, hσ, hn⟩
  have := List.all_eq_true.mp h σ hσ
  rw [isName_iff.mpr hn] at this
  exact absurd this (by decide)

theorem clean_appList : ∀ (φs : List KoreAML.P) (h : KoreAML.P),
    clean c ss ks (KoreAML.appList h φs) = (clean c ss ks h && φs.all (clean c ss ks))
  | [], h => by simp [KoreAML.appList]
  | φ :: φs, h => by simp [KoreAML.appList, clean_appList φs, Bool.and_assoc]

theorem clean_eq (a b : KoreAML.P) : clean c ss ks (a ≡ b) = (clean c ss ks a && clean c ss ks b) := by
  simp only [ML.equal, ML.total, Pattern.equivalence, Pattern.conjunction, Pattern.disjunction, Pattern.negation,
    clean_app, clean_imp, clean_symbol, clean_bot, isName_defined]
  cases clean c ss ks a <;> cases clean c ss ks b <;> rfl

theorem clean_neg (a : KoreAML.P) : clean c ss ks (∼a) = clean c ss ks a := by
  simp [Pattern.negation]

theorem clean_and (a b : KoreAML.P) : clean c ss ks (a ⋀ b) = (clean c ss ks a && clean c ss ks b) := by
  simp only [Pattern.conjunction, Pattern.disjunction, Pattern.negation, clean_imp, clean_bot]
  cases clean c ss ks a <;> cases clean c ss ks b <;> rfl

theorem clean_sortP (n : String) : clean c ss ks (sortP n) = !isName c ss ks (.sort ("Sort" ++ n)) := by
  simp [sortP, KoreAML.sym]

theorem clean_sExists (x : EVar) (n : String) (a : KoreAML.P) :
    clean c ss ks (KoreAML.sExists x (sortP n) a) = (!isName c ss ks (.sort ("Sort" ++ n)) && clean c ss ks a) := by
  simp only [KoreAML.sExists, clean_ex, clean_and, ML.member, clean_app, clean_symbol, isName_defined,
    clean_evar, KoreAML.inhOf, KoreAML.sym, clean_sortP, isName]
  simp

theorem clean_ap (f : String) (ps : List Kore.Pattern) :
    clean c ss ks (KoreAML.den (KoreAML.ap f ps)) =
      (!isName c ss ks (.symbol f) && ps.all fun p => clean c ss ks (KoreAML.den p)) := by
  unfold KoreAML.den
  rw [Model.tr_ap, clean_appList]
  simp [KoreAML.sym, List.all_map, Function.comp_def]

/-- A registered instance uses its head at a particular sort. A successful detachment
retains that application, so the extension can transfer its arity and its graph. -/
theorem registryIte_retained (hd : detachedB c ss ks = true)
    {p : ParamSig} {head : String} {s : Srt} (h : RegistryIte.Instance c p head s) :
    ¬ names c ss ks (.symbol head) ∧ ¬ names c ss ks (.sort ("Sort" ++ c.sortName s)) := by
  simp only [detachedB, Bool.and_eq_true] at hd
  have hg := hd.2
  simp only [graphsB, Bool.and_eq_true, List.all_eq_true] at hg
  have ha := (hg.1.2 p (lookupParam_mem h.lookup)).1
  simp only [appOK, h.written, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true'] at ha
  exact ⟨fun hn => Bool.noConfusion (ha.1.symm.trans (isName_iff.mpr hn)),
    fun hn => Bool.noConfusion (ha.2.symm.trans (isName_iff.mpr hn))⟩

theorem clean_symApp (f : Sym) (ps : List Kore.Pattern) (hf : appOK c ss ks f = true)
    (hps : ∀ p ∈ ps, clean c ss ks (KoreAML.den p) = true) :
    clean c ss ks (KoreAML.den (symApp c f ps)) = true := by
  obtain ⟨h, xs, -, hw⟩ := symApp_head c f
  rw [appOK_of_symApp (hw := hw)] at hf
  unfold KoreAML.den
  rw [hw, tr_instApp, trArgs_appList, clean_appList, instHeadP_appList_irs, clean_appList]
  simp only [KoreAML.sym, clean_symbol, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp_apply,
    clean_sortP] at hf ⊢
  exact ⟨⟨hf.1, hf.2⟩, fun p hp => hps p hp⟩

/-! ## The values of a sort without a name -/

theorem sortsOf_mem {vs : List GroundTerm} : ∀ {ts : List Srt}, c.sortsOf vs = some ts →
    ∀ v ∈ vs, ∃ s ∈ ts, c.sortOf v = some s := by
  induction vs with
  | nil => intro _ _ v hv; cases hv
  | cons w ws ih =>
    intro ts h v hv
    obtain ⟨s, ss', hw, hws, rfl⟩ := sortsOf_cons.mp h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨s, List.mem_cons_self .., hw⟩
    · obtain ⟨s', hs', h'⟩ := ih hws v hv
      exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩

theorem koreList_map : ∀ vs : List GroundTerm, GroundTerm.koreList c vs = vs.map (GroundTerm.kore c)
  | [] => by rw [GroundTerm.koreList]; rfl
  | v :: vs => by rw [GroundTerm.koreList, koreList_map vs]; rfl

/-- A collection of elements: clean where its symbols and its elements are. -/
theorem clean_elems (k : CollSig) (hu : kOK c ss ks k.unit = true) (he : kOK c ss ks k.elem = true)
    (hc : kOK c ss ks k.concat = true) : ∀ es : List GroundTerm,
    (∀ e ∈ es, clean c ss ks (den c e) = true) →
    clean c ss ks (KoreAML.den (GroundTerm.koreElems c k es)) = true
  | [], _ => by rw [GroundTerm.koreElems, clean_ap]; simpa [kOK] using hu
  | [e], h => by
    rw [GroundTerm.koreElems, clean_ap]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨by simpa [kOK] using he, h e (List.mem_cons_self ..)⟩
  | e :: e' :: es, h => by
    rw [GroundTerm.koreElems, clean_ap]
    case x_1 => exact fun h => nomatch h
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨by simpa [kOK] using hc, ?_, clean_elems k hu he hc (e' :: es) fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    rw [clean_ap]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨by simpa [kOK] using he, h e (List.mem_cons_self ..)⟩

/-- A collection of entries: clean where its symbols and its entries' parts are. -/
theorem clean_entries (k : CollSig) (hu : kOK c ss ks k.unit = true) (he : kOK c ss ks k.elem = true)
    (hc : kOK c ss ks k.concat = true) : ∀ es : List (GroundTerm × GroundTerm),
    (∀ e ∈ es, clean c ss ks (den c e.1) = true ∧ clean c ss ks (den c e.2) = true) →
    clean c ss ks (KoreAML.den (GroundTerm.koreEntries c k es)) = true
  | [], _ => by rw [GroundTerm.koreEntries, clean_ap]; simpa [kOK] using hu
  | [(x, v)], h => by
    rw [GroundTerm.koreEntries, GroundTerm.koreEntry, clean_ap]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨by simpa [kOK] using he, (h _ (List.mem_cons_self ..)).1, (h _ (List.mem_cons_self ..)).2⟩
  | (x, v) :: e' :: es, h => by
    rw [GroundTerm.koreEntries, GroundTerm.koreEntry, clean_ap]
    case x_1 => exact fun h => nomatch h
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨by simpa [kOK] using hc, ?_,
      clean_entries k hu he hc (e' :: es) fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    rw [clean_ap]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨by simpa [kOK] using he, (h _ (List.mem_cons_self ..)).1, (h _ (List.mem_cons_self ..)).2⟩

section Values

variable (hV : valuesB c ss ks = true)
include hV

theorem valuesB_sig {k : CtorSig} (hk : k ∈ c.ctorSigs ++ c.ovlSigs ++ c.params.map (·.sig)) :
    kOK c ss ks k.name = true ∧ ∀ s ∈ k.args, sOK c ss ks s = true := by
  simp only [valuesB, Bool.and_eq_true, List.all_eq_true] at hV
  exact hV.1.1.1 k hk

theorem valuesB_sub {a b : Srt} (h : (a, b) ∈ c.subsorts) : sOK c ss ks a = true ∧ sOK c ss ks b = true := by
  simp only [valuesB, Bool.and_eq_true, List.all_eq_true] at hV
  exact hV.1.1.2 (a, b) h

theorem valuesB_coll {k : CollSig} (hk : k ∈ c.allColls) (hs : sOK c ss ks k.sort = true) :
    kOK c ss ks k.unit = true ∧ kOK c ss ks k.elem = true ∧ kOK c ss ks k.concat = true ∧
      sOK c ss ks k.key = true ∧ ∀ v, k.val = some v → sOK c ss ks v = true := by
  simp only [valuesB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hV
  rcases hV.1.2 k hk with h | h
  · rw [hs] at h; cases h
  · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun v hv => by
      have := h.2; rw [hv] at this; simpa using this⟩

theorem valuesB_inj : isName c ss ks (.symbol "inj") = false := by
  simp only [valuesB, Bool.and_eq_true, Bool.not_eq_true'] at hV
  exact hV.2

mutual
/-- **A value of a sort without a name names none.** -/
theorem clean_val : ∀ (v : GroundTerm) (s : Srt), c.sortOf v = some s → sOK c ss ks s = true →
    clean c ss ks (den c v) = true
  | .ctor f ts, s, hv, _ => by
    have key : ∀ k : CtorSig, k ∈ c.ctorSigs ++ c.ovlSigs ++ c.params.map (·.sig) → k.name = f →
        c.sortsOf ts = some k.args → clean c ss ks (den c (.ctor f ts)) = true := by
      intro k hk hn hts
      obtain ⟨h1, h2⟩ := valuesB_sig hV hk
      rw [den_ctor, trArgs_appList, clean_appList, koreList_map, ← hn]
      simp only [KoreAML.sym, clean_symbol, Bool.and_eq_true, List.all_map, List.all_eq_true]
      refine ⟨by simpa [kOK] using h1, fun t ht => ?_⟩
      exact clean_all ts (fun t ht => by
        obtain ⟨s', hs', h'⟩ := sortsOf_mem hts t ht
        exact ⟨s', h', h2 s' hs'⟩) t ht
    rcases c.sortOf_ctor_iff.mp hv with ⟨k, hk, hts, -⟩ | ⟨-, o, ho, hts, -, -⟩ | ⟨-, -, k, hko, hts, -, -⟩
    · exact key k (List.mem_append_left _ (List.mem_append_left _ (lookupSig_spec hk).1)) (lookupSig_spec hk).2 hts
    · have ho' : c.ovls.find? (·.sig.name == f) = some o := ho
      exact key o.sig (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_of_find?_eq_some ho')))) (by simpa using List.find?_some ho') hts
    · obtain ⟨hm, -, hn, -⟩ := c.lookupOpen_spec hko
      exact key k.sig (List.mem_append_right _ (List.mem_map_of_mem hm)) hn hts
  | .inj a b t, s, hv, _ => by
    obtain ⟨hab, -, ht, -⟩ := sortOf_inj.mp hv
    obtain ⟨ha, hb⟩ := valuesB_sub hV hab
    rw [den_inj, clean_appList]
    simp only [KoreAML.sym, clean_symbol, valuesB_inj hV, Bool.not_false, Bool.true_and, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨by simpa [sOK, KoreAML.Cons.sortP, KoreAML.sym] using ha,
      by simpa [sOK, KoreAML.Cons.sortP, KoreAML.sym] using hb, clean_val t a ht ha⟩
  | .dv s0 lit, s, hv, hs => by
    obtain ⟨-, rfl⟩ := sortOf_dv.mp hv
    unfold den KoreAML.den
    rw [GroundTerm.kore, KoreAML.tr_dv]
    simpa [sOK, KoreAML.Cons.sortP, KoreAML.sym, isName] using hs
  | .map s0 es, s, hv, hs => by
    obtain ⟨k, vs, hco, -, hval, -, hes, rfl⟩ := sortOf_mapS_fwd hv
    obtain ⟨hk, rfl⟩ := Model.collOf_spec hco
    obtain ⟨hu, he, hc, hkey, hvs⟩ := valuesB_coll hV hk hs
    unfold den
    rw [GroundTerm.kore, Semantics.collSig, hco]
    exact clean_entries k hu he hc es (clean_ents es fun e he' =>
      ⟨⟨k.key, (entriesOK_iff.mp hes e he').1, hkey⟩, ⟨vs, (entriesOK_iff.mp hes e he').2, hvs vs hval⟩⟩)
  | .set s0 es, s, hv, hs => by
    obtain ⟨k, hco, -, -, hes, rfl⟩ := sortOf_setS.mp hv
    obtain ⟨hk, rfl⟩ := Model.collOf_spec hco
    obtain ⟨hu, he, hc, hkey, -⟩ := valuesB_coll hV hk hs
    unfold den
    rw [GroundTerm.kore, Semantics.collSig, hco]
    exact clean_elems k hu he hc es (clean_all es fun e he' => ⟨k.key, hes e he', hkey⟩)
  | .list s0 es, s, hv, hs => by
    obtain ⟨k, hco, -, hes, rfl⟩ := sortOf_listS.mp hv
    obtain ⟨hk, rfl⟩ := Model.collOf_spec hco
    obtain ⟨hu, he, hc, hkey, -⟩ := valuesB_coll hV hk hs
    unfold den
    rw [GroundTerm.kore, Semantics.collSig, hco]
    exact clean_elems k hu he hc es (clean_all es fun e he' => ⟨k.key, hes e he', hkey⟩)
  termination_by structural v => v
theorem clean_all : ∀ (vs : List GroundTerm),
    (∀ v ∈ vs, ∃ s, c.sortOf v = some s ∧ sOK c ss ks s = true) → ∀ v ∈ vs, clean c ss ks (den c v) = true
  | [], _, v, hv => nomatch hv
  | w :: ws, h, v, hv => by
    rcases List.mem_cons.mp hv with he | hv'
    · obtain ⟨s, h1, h2⟩ := h w (List.mem_cons_self ..)
      rw [he]; exact clean_val w s h1 h2
    · exact clean_all ws (fun x hx => h x (List.mem_cons_of_mem _ hx)) v hv'
  termination_by structural vs => vs
theorem clean_ents : ∀ (es : List (GroundTerm × GroundTerm)),
    (∀ e ∈ es, (∃ s, c.sortOf e.1 = some s ∧ sOK c ss ks s = true) ∧
      (∃ s, c.sortOf e.2 = some s ∧ sOK c ss ks s = true)) →
    ∀ e ∈ es, clean c ss ks (den c e.1) = true ∧ clean c ss ks (den c e.2) = true
  | [], _, e, he => nomatch he
  | e0 :: es, h, e, he => by
    rcases List.mem_cons.mp he with he0 | he'
    · rw [he0]; exact clean_ent e0 (h e0 (List.mem_cons_self ..))
    · exact clean_ents es (fun x hx => h x (List.mem_cons_of_mem _ hx)) e he'
  termination_by structural es => es
theorem clean_ent : ∀ (e : GroundTerm × GroundTerm),
    ((∃ s, c.sortOf e.1 = some s ∧ sOK c ss ks s = true) ∧ (∃ s, c.sortOf e.2 = some s ∧ sOK c ss ks s = true)) →
    clean c ss ks (den c e.1) = true ∧ clean c ss ks (den c e.2) = true
  | (x, v), h => by
    obtain ⟨⟨s, h1, h2⟩, ⟨s', h1', h2'⟩⟩ := h
    exact ⟨clean_val x s h1 h2, clean_val v s' h1' h2'⟩
  termination_by structural e => e
end

/-- The values of sorts without a name, as the arguments of an application. -/
theorem clean_args {vs : List GroundTerm} {ts : List Srt} (h : c.sortsOf vs = some ts)
    (hts : ∀ s ∈ ts, sOK c ss ks s = true) :
    ∀ p ∈ GroundTerm.koreList c vs, clean c ss ks (KoreAML.den p) = true := by
  intro p hp
  rw [koreList_map] at hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  obtain ⟨s, hs, h'⟩ := sortsOf_mem h v hv
  exact clean_val hV v s h' (hts s hs)

/-- A graph's premise names none: the application of a symbol without a name at values of sorts
without a name, equal to a pattern that names none. -/
theorem clean_graph {f : Sym} {vs : List GroundTerm} {ts : List Srt} {ρ : KoreAML.P}
    (hf : appOK c ss ks f = true) (hvs : c.sortsOf vs = some ts) (hts : ∀ s ∈ ts, sOK c ss ks s = true)
    (hρ : clean c ss ks ρ = true) :
    clean c ss ks (KoreAML.den (symApp c f (GroundTerm.koreList c vs)) ≡ ρ) = true := by
  rw [clean_eq, clean_symApp f _ hf (clean_args hV hvs hts), Bool.true_and]
  exact hρ

end Values

/-! ## Patterns without a symbol of a predicate (`cleanBy`)

The lemmas from here to the fallback item are stated for any predicate `bad` on symbols that
accepts sorts and symbols only (`NoBuiltin`). `clean` is its instance at the names of `ss` and
`ks` (`clean_eq_cleanBy`); `GenEqs.NameFree.cleanN` is its instance at a list of names. -/

/-- No symbol of the pattern is one `bad` accepts. -/
def cleanBy (bad : KoreAML.Sym → Bool) (φ : KoreAML.P) : Bool := (psyms φ).all fun σ => !bad σ

theorem clean_eq_cleanBy (φ : KoreAML.P) : clean c ss ks φ = cleanBy (isName c ss ks) φ := rfl

/-- `bad` accepts sorts and symbols only, no built-in symbol of the translation. -/
class NoBuiltin (bad : KoreAML.Sym → Bool) : Prop where
  builtin : ∀ σ, bad σ = true → (∃ n, σ = .sort n) ∨ (∃ n, σ = .symbol n)

instance : NoBuiltin (isName c ss ks) where
  builtin σ h := by
    cases σ with
    | sort n => exact .inl ⟨n, rfl⟩
    | symbol n => exact .inr ⟨n, rfl⟩
    | _ => simp [isName] at h

section CleanBy

variable {bad : KoreAML.Sym → Bool}

theorem NoBuiltin.not_builtin [NoBuiltin bad] {σ : KoreAML.Sym} (h1 : ∀ n, σ ≠ .sort n)
    (h2 : ∀ n, σ ≠ .symbol n) : bad σ = false := by
  cases h : bad σ
  · rfl
  · rcases NoBuiltin.builtin σ h with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact absurd rfl (h1 n)
    · exact absurd rfl (h2 n)

theorem NoBuiltin.defined [NoBuiltin bad] : bad (HasDefined.defined : KoreAML.Sym) = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)
theorem NoBuiltin.defined' [NoBuiltin bad] : bad KoreAML.Sym.defined = false := NoBuiltin.defined
theorem NoBuiltin.inh [NoBuiltin bad] : bad .inh = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)
theorem NoBuiltin.sortSort [NoBuiltin bad] : bad .sortSort = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)
theorem NoBuiltin.ceil [NoBuiltin bad] : bad .ceil = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)
theorem NoBuiltin.next [NoBuiltin bad] : bad .next = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)
theorem NoBuiltin.dv [NoBuiltin bad] (l : String) : bad (.dv l) = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)
theorem NoBuiltin.str [NoBuiltin bad] (l : String) : bad (.str l) = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)
theorem NoBuiltin.untranslated [NoBuiltin bad] (l : String) : bad (.untranslated l) = false :=
  NoBuiltin.not_builtin (fun _ h => by cases h) (fun _ h => by cases h)

-- `bad` is a variable: these rewrite each built-in symbol's `bad` to false, in this section only.
set_option warning.simp.varHead false
attribute [local simp] NoBuiltin.defined NoBuiltin.defined' NoBuiltin.inh NoBuiltin.sortSort NoBuiltin.ceil NoBuiltin.next NoBuiltin.dv NoBuiltin.str NoBuiltin.untranslated

@[simp] theorem cleanBy_symbol (σ : KoreAML.Sym) : cleanBy bad (.symbol σ) = !bad σ := by
  simp [cleanBy, psyms]
@[simp] theorem cleanBy_app (a b : KoreAML.P) : cleanBy bad (a ⬝ b) = (cleanBy bad a && cleanBy bad b) := by
  simp [cleanBy, psyms, List.all_append]
@[simp] theorem cleanBy_imp (a b : KoreAML.P) : cleanBy bad (a ⇒ b) = (cleanBy bad a && cleanBy bad b) := by
  simp [cleanBy, psyms, List.all_append]
@[simp] theorem cleanBy_ex (x : EVar) (a : KoreAML.P) : cleanBy bad (.existential x a) = cleanBy bad a := by
  simp [cleanBy, psyms]
@[simp] theorem cleanBy_mu (X : SVar) (a : KoreAML.P) : cleanBy bad (.mu X a) = cleanBy bad a := by
  simp [cleanBy, psyms]
@[simp] theorem cleanBy_bot : cleanBy bad (⊥ : KoreAML.P) = true := rfl
@[simp] theorem cleanBy_evar (x : EVar) : cleanBy bad (.evar x : KoreAML.P) = true := rfl
@[simp] theorem cleanBy_svar (X : SVar) : cleanBy bad (.svar X : KoreAML.P) = true := rfl

theorem cleanBy_eq [NoBuiltin bad] (a b : KoreAML.P) : cleanBy bad (a ≡ b) = (cleanBy bad a && cleanBy bad b) := by
  simp only [ML.equal, ML.total, Pattern.equivalence, Pattern.conjunction, Pattern.disjunction, Pattern.negation,
    cleanBy_app, cleanBy_imp, cleanBy_symbol, cleanBy_bot, NoBuiltin.defined]
  cases cleanBy bad a <;> cases cleanBy bad b <;> rfl

theorem cleanBy_neg (a : KoreAML.P) : cleanBy bad (∼a) = cleanBy bad a := by
  simp [Pattern.negation]

theorem cleanBy_and (a b : KoreAML.P) : cleanBy bad (a ⋀ b) = (cleanBy bad a && cleanBy bad b) := by
  simp only [Pattern.conjunction, Pattern.disjunction, Pattern.negation, cleanBy_imp, cleanBy_bot]
  cases cleanBy bad a <;> cases cleanBy bad b <;> rfl

variable [NoBuiltin bad]


/-! ## The names of a translated pattern do not depend on its variable table

`tr` reads the table only to number variables, and a variable is no symbol, so whether a
translation names one of the names is the same at every table (`cleanBy_tr`). -/

theorem cleanBy_substSvar {X : SVar} {χ : KoreAML.P} (hχ : cleanBy bad χ = true) :
    ∀ φ : KoreAML.P, cleanBy bad (φ.substSvar X χ) = cleanBy bad φ
  | .svar Y => by unfold Pattern.substSvar; split <;> simp [hχ]
  | .evar _ => rfl
  | .mu Y φ => by unfold Pattern.substSvar; split <;> simp [cleanBy_substSvar hχ φ]
  | .existential x φ => by simp [Pattern.substSvar, cleanBy_substSvar hχ φ]
  | .application φ ψ => by simp [Pattern.substSvar, cleanBy_substSvar hχ φ, cleanBy_substSvar hχ ψ]
  | .implication φ ψ => by simp [Pattern.substSvar, cleanBy_substSvar hχ φ, cleanBy_substSvar hχ ψ]
  | .symbol _ => rfl
  | .bottom => rfl

theorem cleanBy_inhOf (s : KoreAML.P) : cleanBy bad (KoreAML.inhOf s) = cleanBy bad s := by
  simp [KoreAML.inhOf, KoreAML.sym]

theorem cleanBy_sNot (s φ : KoreAML.P) :
    cleanBy bad (KoreAML.sNot s φ) = (cleanBy bad φ && cleanBy bad s) := by
  simp only [KoreAML.sNot, cleanBy_and, cleanBy_neg, cleanBy_inhOf]

theorem cleanBy_member (x : EVar) (φ : KoreAML.P) : cleanBy bad (x ∈∈ φ) = cleanBy bad φ := by
  simp [ML.member]

theorem cleanBy_sExists' (x : EVar) (s φ : KoreAML.P) :
    cleanBy bad (KoreAML.sExists x s φ) = (cleanBy bad s && cleanBy bad φ) := by
  simp only [KoreAML.sExists, cleanBy_ex, cleanBy_and, cleanBy_member, cleanBy_inhOf]

theorem cleanBy_sTop (s : KoreAML.P) : cleanBy bad (KoreAML.sTop s) = cleanBy bad s := by
  simp [KoreAML.sTop, cleanBy_sExists']

theorem cleanBy_sNu (s : KoreAML.P) (X : SVar) (φ : KoreAML.P) :
    cleanBy bad (KoreAML.sNu s X φ) = (cleanBy bad s && cleanBy bad φ) := by
  unfold KoreAML.sNu
  cases hs : cleanBy bad s with
  | false => simp [cleanBy_sNot, hs]
  | true =>
    have hχ : cleanBy bad (KoreAML.sNot s (.svar X)) = true := by simp [cleanBy_sNot, hs]
    simp [cleanBy_sNot, hs, cleanBy_substSvar hχ]

open KoreAML in
mutual
theorem cleanBy_trSort (t t' : VarTable) : ∀ s : Kore.KSort, cleanBy bad (trSort t s) = cleanBy bad (trSort t' s)
  | .var _ => by simp only [trSort]; rfl
  | .ctor _ args => by simp only [trSort]; exact cleanBy_trSortApp t t' args _ _ rfl
theorem cleanBy_trSortApp (t t' : VarTable) : ∀ (l : List Kore.KSort) (a a' : P), cleanBy bad a = cleanBy bad a' →
    cleanBy bad (trSortApp t a l) = cleanBy bad (trSortApp t' a' l)
  | [], _, _, h => by simp only [trSortApp]; exact h
  | s :: l, a, a', h => by
    simp only [trSortApp]
    exact cleanBy_trSortApp t t' l _ _ (by rw [cleanBy_app, cleanBy_app, h, cleanBy_trSort t t' s])
end

open KoreAML in
mutual
theorem cleanBy_tr (t t' : VarTable) (al : List String) : ∀ p : Kore.Pattern,
    cleanBy bad (tr ⟨t, al⟩ p) = cleanBy bad (tr ⟨t', al⟩ p)
  | .var (.evar _) => by simp only [tr]; rfl
  | .var (.svar _) => by simp only [tr]; rfl
  | .app h l ps => by
    simp only [tr]; split
    · rfl
    · exact cleanBy_trArgs t t' al ps _ _ (cleanBy_trSortApp t t' l _ _ rfl)
  | .string _ => by simp only [tr]
  | .top s => by simp only [tr, sTop, cleanBy_sExists', cleanBy_trSort t t' s]
  | .bottom s => by simp only [tr, sBot, sTop, cleanBy_sNot, cleanBy_sExists', cleanBy_trSort t t' s]
  | .not s p => by simp only [tr, cleanBy_sNot, cleanBy_trSort t t' s, cleanBy_tr t t' al p]
  | .and s ps => by simp only [tr]; exact cleanBy_trAndList t t' al ps _ _ (cleanBy_trSort t t' s)
  | .or s ps => by simp only [tr]; exact cleanBy_trOrList t t' al ps _ _ (cleanBy_trSort t t' s)
  | .implies s p q => by
    simp only [tr, sImp, sOr, sAnd, cleanBy_sNot, cleanBy_and, cleanBy_trSort t t' s, cleanBy_tr t t' al p, cleanBy_tr t t' al q]
  | .iff s p q => by
    simp only [tr, sIff, sImp, sOr, sAnd, cleanBy_sNot, cleanBy_and, cleanBy_trSort t t' s, cleanBy_tr t t' al p,
      cleanBy_tr t t' al q]
  | .exist _ x p => by simp only [tr, cleanBy_sExists', cleanBy_trSort t t' x.sort, cleanBy_tr t t' al p]
  | .forall s x p => by
    simp only [tr, sForall, cleanBy_sNot, cleanBy_sExists', cleanBy_trSort t t' s, cleanBy_trSort t t' x.sort,
      cleanBy_tr t t' al p]
  | .mu X p => by simp only [tr, cleanBy_mu, cleanBy_tr t t' al p]
  | .nu X p => by simp only [tr, cleanBy_sNu, cleanBy_trSort t t' X.sort, cleanBy_tr t t' al p]
  | .ceil s s' p => by
    simp only [tr, sCeil, sym, cleanBy_app, cleanBy_trSort t t' s, cleanBy_trSort t t' s', cleanBy_tr t t' al p]
  | .floor s s' p => by
    simp only [tr, sFloor, sCeil, sym, cleanBy_app, cleanBy_sNot, cleanBy_trSort t t' s, cleanBy_trSort t t' s',
      cleanBy_tr t t' al p]
  | .equals s s' p q => by
    simp only [tr, sEquals, sFloor, sCeil, sIff, sImp, sOr, sAnd, sym, cleanBy_app, cleanBy_sNot, cleanBy_and,
      cleanBy_trSort t t' s, cleanBy_trSort t t' s', cleanBy_tr t t' al p, cleanBy_tr t t' al q]
  | .in s s' p q => by
    simp only [tr, sIn, sCeil, sAnd, sym, cleanBy_app, cleanBy_and, cleanBy_trSort t t' s, cleanBy_trSort t t' s',
      cleanBy_tr t t' al p, cleanBy_tr t t' al q]
  | .next _ p => by simp only [tr, sNext, sym, cleanBy_app, cleanBy_tr t t' al p]
  | .rewrites s p q => by
    simp only [tr, sRewrites, sNext, sImp, sOr, sAnd, sym, cleanBy_app, cleanBy_sNot, cleanBy_and, cleanBy_trSort t t' s,
      cleanBy_tr t t' al p, cleanBy_tr t t' al q]
  | .dv s _ => by simp only [tr, cleanBy_app, cleanBy_trSort t t' s]
  | .leftAssoc h l ps => by
    simp only [tr]; split
    · rfl
    · exact cleanBy_trLeftAssoc t t' al ps _ _ (cleanBy_trSortApp t t' l _ _ rfl)
  | .rightAssoc h l ps => by
    simp only [tr]; split
    · rfl
    · exact cleanBy_trRightAssoc t t' al ps _ _ (cleanBy_trSortApp t t' l _ _ rfl)
theorem cleanBy_trArgs (t t' : VarTable) (al : List String) : ∀ (ps : List Kore.Pattern) (a a' : P),
    cleanBy bad a = cleanBy bad a' → cleanBy bad (trArgs ⟨t, al⟩ a ps) = cleanBy bad (trArgs ⟨t', al⟩ a' ps)
  | [], _, _, h => by simp only [trArgs]; exact h
  | p :: ps, a, a', h => by
    simp only [trArgs]
    exact cleanBy_trArgs t t' al ps _ _ (by rw [cleanBy_app, cleanBy_app, h, cleanBy_tr t t' al p])
theorem cleanBy_trAndList (t t' : VarTable) (al : List String) : ∀ (ps : List Kore.Pattern) (s s' : P),
    cleanBy bad s = cleanBy bad s' →
    cleanBy bad (trAndList ⟨t, al⟩ s ps) = cleanBy bad (trAndList ⟨t', al⟩ s' ps)
  | [], s, s', h => by simp only [trAndList, cleanBy_sTop, h]
  | [p], _, _, _ => by simp only [trAndList]; exact cleanBy_tr t t' al p
  | p :: q :: ps, s, s', h => by
    show cleanBy bad (sAnd (tr _ p) (trAndList ⟨t, al⟩ s (q :: ps))) =
      cleanBy bad (sAnd (tr _ p) (trAndList ⟨t', al⟩ s' (q :: ps)))
    rw [sAnd, sAnd, cleanBy_and, cleanBy_and, cleanBy_tr t t' al p, cleanBy_trAndList t t' al (q :: ps) s s' h]
theorem cleanBy_trOrList (t t' : VarTable) (al : List String) : ∀ (ps : List Kore.Pattern) (s s' : P),
    cleanBy bad s = cleanBy bad s' →
    cleanBy bad (trOrList ⟨t, al⟩ s ps) = cleanBy bad (trOrList ⟨t', al⟩ s' ps)
  | [], s, s', h => by simp only [trOrList, sBot, cleanBy_sNot, cleanBy_sTop, h]
  | [p], _, _, _ => by simp only [trOrList]; exact cleanBy_tr t t' al p
  | p :: q :: ps, s, s', h => by
    show cleanBy bad (sOr s (tr _ p) (trOrList ⟨t, al⟩ s (q :: ps))) =
      cleanBy bad (sOr s' (tr _ p) (trOrList ⟨t', al⟩ s' (q :: ps)))
    simp only [sOr, sAnd, cleanBy_sNot, cleanBy_and, cleanBy_tr t t' al p, cleanBy_trOrList t t' al (q :: ps) s s' h, h]
theorem cleanBy_trLeftAssoc (t t' : VarTable) (al : List String) : ∀ (ps : List Kore.Pattern) (hd hd' : P),
    cleanBy bad hd = cleanBy bad hd' →
    cleanBy bad (trLeftAssoc ⟨t, al⟩ hd ps) = cleanBy bad (trLeftAssoc ⟨t', al⟩ hd' ps)
  | [], _, _, h => by simp only [trLeftAssoc]; exact h
  | p :: ps, hd, hd', h => by
    simp only [trLeftAssoc]
    exact cleanBy_trLeftAssocRest t t' al ps _ _ _ _ h (cleanBy_tr t t' al p)
theorem cleanBy_trLeftAssocRest (t t' : VarTable) (al : List String) : ∀ (ps : List Kore.Pattern) (hd hd' a a' : P),
    cleanBy bad hd = cleanBy bad hd' → cleanBy bad a = cleanBy bad a' →
    cleanBy bad (trLeftAssocRest ⟨t, al⟩ hd a ps) = cleanBy bad (trLeftAssocRest ⟨t', al⟩ hd' a' ps)
  | [], _, _, _, _, _, h => by simp only [trLeftAssocRest]; exact h
  | p :: ps, hd, hd', a, a', h1, h2 => by
    simp only [trLeftAssocRest]
    exact cleanBy_trLeftAssocRest t t' al ps _ _ _ _ h1
      (by rw [cleanBy_app, cleanBy_app, cleanBy_app, cleanBy_app, h1, h2, cleanBy_tr t t' al p])
theorem cleanBy_trRightAssoc (t t' : VarTable) (al : List String) : ∀ (ps : List Kore.Pattern) (hd hd' : P),
    cleanBy bad hd = cleanBy bad hd' →
    cleanBy bad (trRightAssoc ⟨t, al⟩ hd ps) = cleanBy bad (trRightAssoc ⟨t', al⟩ hd' ps)
  | [], _, _, h => by simp only [trRightAssoc]; exact h
  | [p], _, _, _ => by simp only [trRightAssoc]; exact cleanBy_tr t t' al p
  | p :: q :: ps, hd, hd', h => by
    show cleanBy bad (hd ⬝ tr _ p ⬝ trRightAssoc ⟨t, al⟩ hd (q :: ps)) =
      cleanBy bad (hd' ⬝ tr _ p ⬝ trRightAssoc ⟨t', al⟩ hd' (q :: ps))
    rw [cleanBy_app, cleanBy_app, cleanBy_app, cleanBy_app, h, cleanBy_tr t t' al p, cleanBy_trRightAssoc t t' al (q :: ps) hd hd' h]
end

/-- A translation names none of the names iff its pattern's `den` does. -/
theorem cleanBy_tr_den (t : KoreAML.VarTable) (p : Kore.Pattern) :
    cleanBy bad (KoreAML.tr ⟨t, []⟩ p) = cleanBy bad (KoreAML.den p) := cleanBy_tr t [] [] p

/-! ## The names of a translated axiom -/

/-- The guard a translated axiom writes for a variable names none of the names: a sort variable's
names none, an element or set variable's names those of its sort. -/
def keyClean (bad : KoreAML.Sym → Bool) : KoreAML.VarKey → Bool
  | .sortVar _ => true
  | .evar _ s | .svar _ s => cleanBy bad (KoreAML.trSort [] s)

@[simp] theorem keyClean_sortVar (n : String) : keyClean bad (.sortVar n) = true := rfl

theorem cleanBy_guardOf (t : KoreAML.VarTable) (k : KoreAML.VarKey) :
    cleanBy bad (KoreAML.guardOf t k) = keyClean bad k := by
  cases k <;> simp [KoreAML.guardOf, KoreAML.sortGuard, KoreAML.sortsDomain, KoreAML.inhOf, KoreAML.sym, ML.member,
    ML.included, ML.total, Pattern.negation, keyClean, cleanBy_trSort t []]

theorem cleanBy_conjList : ∀ ws : List KoreAML.P, cleanBy bad (KoreAML.conjList ws) = ws.all (cleanBy bad)
  | [] => rfl
  | [φ] => by simp [KoreAML.conjList]
  | φ :: ψ :: φs => by
    show cleanBy bad (φ ⋀ KoreAML.conjList (ψ :: φs)) = _
    rw [cleanBy_and, cleanBy_conjList (ψ :: φs)]; rfl

theorem all_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → Bool) :
    l.eraseDups.all f = l.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_eraseDups]

/-- **A translated axiom `\implies{R}(p, q)` over the sort variable `R` names none** iff its
pattern's `den` names none and no free variable's sort does. -/
theorem cleanBy_trAxiom_R {P p q : Kore.Pattern} (hP : P = .implies KoreAML.R p q) (i : Nat) (md : String)
    (attrs : List Kore.AppPattern) :
    cleanBy bad (KoreAML.trAxiom [] [] ⟨i, md, { sortVars := [KoreAML.Rv], pattern := P, attributes := attrs }⟩).pat =
      ((KoreAML.freeOf [] P).all (keyClean bad) && cleanBy bad (KoreAML.den P)) := by
  subst hP
  unfold KoreAML.trAxiom
  simp only [cleanBy_imp, cleanBy_eq, cleanBy_conjList, List.all_map, Function.comp_def, cleanBy_guardOf, all_eraseDups,
    cleanBy_tr_den, KoreAML.sortOf, KoreAML.R, cleanBy_inhOf, KoreAML.trSort, cleanBy_evar, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.all_cons, keyClean_sortVar, KoreAML.sortVarKey, Bool.true_and,
    Bool.and_true]

/-! ## The pieces of a function's equations -/

theorem cleanBy_srt (n : String) : cleanBy bad (KoreAML.trSort [] (KoreAML.srt n)) = !bad (.sort ("Sort" ++ n)) := by
  simp [KoreAML.srt, KoreAML.trSort, KoreAML.trSortApp, KoreAML.sym]

theorem cleanBy_den_R_implies (p q : Kore.Pattern) :
    cleanBy bad (KoreAML.den (.implies KoreAML.R p q)) = (cleanBy bad (KoreAML.den p) && cleanBy bad (KoreAML.den q)) := by
  simp only [KoreAML.den, KoreAML.tr, KoreAML.sImp, KoreAML.sOr, KoreAML.sAnd, cleanBy_sNot, cleanBy_and, KoreAML.R,
    KoreAML.trSort, cleanBy_evar, Bool.and_true]

theorem cleanBy_den_and2 (s : Kore.KSort) (a b : Kore.Pattern) :
    cleanBy bad (KoreAML.den (.and s [a, b])) = (cleanBy bad (KoreAML.den a) && cleanBy bad (KoreAML.den b)) := by
  simp only [KoreAML.den, KoreAML.tr, KoreAML.trAndList, KoreAML.sAnd, cleanBy_and]

theorem cleanBy_den_R_not (p : Kore.Pattern) :
    cleanBy bad (KoreAML.den (.not KoreAML.R p)) = cleanBy bad (KoreAML.den p) := by
  simp only [KoreAML.den, KoreAML.tr, cleanBy_sNot, KoreAML.R, KoreAML.trSort, cleanBy_evar, Bool.and_true]

theorem cleanBy_den_existsAll (s : Kore.KSort) (body : Kore.Pattern) : ∀ bs : List Kore.EVar,
    cleanBy bad (KoreAML.den (KoreAML.existsAll s bs body)) =
      (bs.all (fun b => cleanBy bad (KoreAML.trSort [] b.sort)) && cleanBy bad (KoreAML.den body))
  | [] => by simp [KoreAML.existsAll]
  | b :: bs => by
    show cleanBy bad (KoreAML.den (.exist s b (KoreAML.existsAll s bs body))) = _
    have ih := cleanBy_den_existsAll s body bs
    simp only [KoreAML.den] at ih ⊢
    rw [KoreAML.tr, cleanBy_sExists', ih, List.all_cons, Bool.and_assoc]

theorem cleanBy_den_anyOf : ∀ es : List Kore.Pattern, (∀ e ∈ es, cleanBy bad (KoreAML.den e) = true) →
    cleanBy bad (KoreAML.den (KoreAML.anyOf es)) = true
  | [], _ => by
    simp [KoreAML.anyOf, KoreAML.den, KoreAML.tr, KoreAML.sBot, cleanBy_sNot, cleanBy_sTop, KoreAML.R, KoreAML.trSort]
  | e :: es, h => by
    have ih := cleanBy_den_anyOf es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have he := h e (List.mem_cons_self ..)
    simp only [KoreAML.den] at ih he ⊢
    rw [KoreAML.anyOf, KoreAML.tr, KoreAML.trOrList]
    simp only [KoreAML.trOrList, KoreAML.sOr, KoreAML.sAnd, cleanBy_sNot, cleanBy_and, ih, he, KoreAML.R,
      KoreAML.trSort, cleanBy_evar, Bool.and_self]

theorem cleanBy_den_argsConj : ∀ (i : Nat) (l : List (String × Kore.Pattern)),
    (∀ x ∈ l, (!bad (.sort ("Sort" ++ x.1))) = true ∧ cleanBy bad (KoreAML.den x.2) = true) →
    cleanBy bad (KoreAML.den (KoreAML.argsConj i l)) = true
  | _, [], _ => by simp [KoreAML.argsConj, KoreAML.den, KoreAML.tr, cleanBy_sTop, KoreAML.R, KoreAML.trSort]
  | i, (s, p) :: l, h => by
    have ih := cleanBy_den_argsConj (i + 1) l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hs, hp⟩ := h _ (List.mem_cons_self ..)
    rw [KoreAML.argsConj, cleanBy_den_and2, ih, Bool.and_true]
    simp only [KoreAML.den] at hp ⊢
    simp only [KoreAML.tr, KoreAML.sIn, KoreAML.sCeil, KoreAML.sAnd, KoreAML.sym, cleanBy_app, cleanBy_and, KoreAML.ev,
      cleanBy_evar, hp, KoreAML.R, KoreAML.trSort, cleanBy_symbol, Bool.and_true]
    rw [cleanBy_srt]; simpa using hs

/-! ## A clause's premise, in its equation's item -/

/-- A clause's premise with its predicate, as its equation and its exclusion write it. -/
abbrev clauseW (c : Semantics) (fn : Fn) (cl : Clause) : Kore.Pattern :=
  withPre c (canonVars c cl.vars) cl (clausePrem c fn cl)

/-- **A clause's premise names none of what its equation's item names**: where the function's
items name none, its premise names none and no free variable of it has a sort that names one. -/
theorem clauseW_clean {fn : Fn} (hLf : ∀ it ∈ kernelItems (fnEquationsK c fn), cleanBy bad it.pat = true)
    {cl : Clause} (hcl : cl ∈ fn.clauses) :
    cleanBy bad (KoreAML.den (clauseW c fn cl)) = true ∧
      ∀ k ∈ KoreAML.freeOf [] (clauseW c fn cl), keyClean bad k = true := by
  have hmem : ∀ a, prioEquation c fn cl = .axiom a →
      KoreAML.trAxiom [] [] ⟨0, "kernel", a⟩ ∈ kernelItems (fnEquationsK c fn) := fun a ha =>
    List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem hcl, by rw [ha]⟩
  have hfree : ∀ {P : Kore.Pattern} {k}, k ∈ KoreAML.freeOf [] P → (KoreAML.freeOf [] P).all (keyClean bad) = true →
      keyClean bad k = true := fun hk ha => List.all_eq_true.mp ha _ hk
  by_cases hE : (lowerClauses fn cl).isEmpty = true
  · have hc := hLf _ (hmem _ (by
      unfold prioEquation; simp only [hE, ↓reduceIte]; unfold clauseEquation eqnSentence KoreAML.equationAt KoreAML.axiomR; rfl))
    rw [cleanBy_trAxiom_R rfl, Bool.and_eq_true, cleanBy_den_R_implies, Bool.and_eq_true] at hc
    refine ⟨hc.2.1, fun k hk => hfree ?_ hc.1⟩
    rw [KoreAML.freeOf]; exact List.mem_append_left _ hk
  · have hc := hLf _ (hmem _ (by
      unfold prioEquation; simp only [Bool.not_eq_true] at hE; simp only [hE, Bool.false_eq_true, ↓reduceIte]; unfold competingEquation eqnSentence KoreAML.equationAt KoreAML.axiomR; rfl))
    rw [cleanBy_trAxiom_R rfl, Bool.and_eq_true, cleanBy_den_R_implies, Bool.and_eq_true, cleanBy_den_and2,
      Bool.and_eq_true] at hc
    refine ⟨hc.2.1.2, fun k hk => hfree ?_ hc.1⟩
    rw [KoreAML.freeOf]
    exact List.mem_append_left _ (Model.freeOf_and_memOpen (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hk)

/-- In a semantics `coreOK` accepts, a clause has one pattern per argument. -/
theorem pats_length_core (h : c.coreOK = true) {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause}
    (hcl : cl ∈ fn.clauses) : cl.pats.length = fn.args.length := by
  rcases List.mem_append.mp hfn with hu | hs
  · have hok := Semantics.sortedOK_sorted (Semantics.coreOK_parts h).1
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    have := hok.1.2 fn hu cl hcl
    simp only [Semantics.clauseSorted, Bool.and_eq_true, beq_iff_eq] at this
    exact sortsOfTerms_length this.1.1.1.1.1.1
  · exact sortsOfTerms_length (sortPreds_ctx hs cl hcl).1

/-- **A variable of a clause's patterns or conditions is free in its premise**: in its patterns
(each pattern is matched against a formal argument, one per argument), its `requires` or its
predicate. -/
theorem leftKey_free (h : c.coreOK = true) {fn : Fn} (hfn : fn ∈ c.allFns) {cl : Clause} (hcl : cl ∈ fn.clauses)
    {i : Nat} (hi : i < cl.vars.length) (hl : i ∈ cl.leftVars) :
    canonKey c cl.vars i ∈ KoreAML.freeOf [] (clauseW c fn cl) := by
  simp only [Clause.leftVars, Clause.condVars, List.mem_append] at hl
  rcases hl with hp | hr | hC
  · exact Model.freeOf_withPre_premPre (Model.freeOf_premise_var (pats_length_core h hfn hcl) hp)
  · cases ht : cl.req with
    | none => rw [ht] at hr; cases hr
    | some t =>
      rw [ht] at hr
      exact Model.freeOf_withPre_premPre (Model.freeOf_premise_req ht hr)
  · exact Model.freeOf_withPre_prePre hi hC

/-! ## The guarded fallback item -/

mutual
/-- A variable free under some bound keys is free under fewer. -/
theorem freeOf_anti {k : KoreAML.VarKey} : ∀ (p : Kore.Pattern) {b b' : List KoreAML.VarKey},
    (∀ x ∈ b', x ∈ b) → k ∈ KoreAML.freeOf b p → k ∈ KoreAML.freeOf b' p
  | .var (.evar x), b, b', hb, hk => by
    simp only [KoreAML.freeOf] at hk ⊢
    cases hc : b.contains (KoreAML.evarKey x) with
    | true => rw [hc] at hk; cases hk
    | false =>
      rw [hc] at hk
      cases hc' : b'.contains (KoreAML.evarKey x) with
      | false => exact hk
      | true =>
        rw [List.contains_iff_mem.mpr (hb _ (List.contains_iff_mem.mp hc'))] at hc; cases hc
  | .var (.svar X), b, b', hb, hk => by
    simp only [KoreAML.freeOf] at hk ⊢
    cases hc : b.contains (KoreAML.svarKey X) with
    | true => rw [hc] at hk; cases hk
    | false =>
      rw [hc] at hk
      cases hc' : b'.contains (KoreAML.svarKey X) with
      | false => exact hk
      | true =>
        rw [List.contains_iff_mem.mpr (hb _ (List.contains_iff_mem.mp hc'))] at hc; cases hc
  | .app _ _ ps, _, _, hb, hk | .leftAssoc _ _ ps, _, _, hb, hk | .rightAssoc _ _ ps, _, _, hb, hk
  | .and _ ps, _, _, hb, hk | .or _ ps, _, _, hb, hk => by
    simp only [KoreAML.freeOf] at hk ⊢; exact freeOfList_anti ps hb hk
  | .string _, _, _, _, hk | .top _, _, _, _, hk | .bottom _, _, _, _, hk | .dv _ _, _, _, _, hk => by
    simp only [KoreAML.freeOf] at hk; cases hk
  | .not _ p, _, _, hb, hk | .next _ p, _, _, hb, hk | .ceil _ _ p, _, _, hb, hk | .floor _ _ p, _, _, hb, hk => by
    simp only [KoreAML.freeOf] at hk ⊢; exact freeOf_anti p hb hk
  | .implies _ p q, _, _, hb, hk | .iff _ p q, _, _, hb, hk | .rewrites _ p q, _, _, hb, hk
  | .equals _ _ p q, _, _, hb, hk | .in _ _ p q, _, _, hb, hk => by
    simp only [KoreAML.freeOf, List.mem_append] at hk ⊢
    exact hk.imp (freeOf_anti p hb) (freeOf_anti q hb)
  | .exist _ x p, _, _, hb, hk | .forall _ x p, _, _, hb, hk => by
    simp only [KoreAML.freeOf] at hk ⊢
    exact freeOf_anti p (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hb y hy)) hk
  | .mu X p, _, _, hb, hk | .nu X p, _, _, hb, hk => by
    simp only [KoreAML.freeOf] at hk ⊢
    exact freeOf_anti p (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hb y hy)) hk
theorem freeOfList_anti {k : KoreAML.VarKey} : ∀ (ps : List Kore.Pattern) {b b' : List KoreAML.VarKey},
    (∀ x ∈ b', x ∈ b) → k ∈ KoreAML.freeOfList b ps → k ∈ KoreAML.freeOfList b' ps
  | [], _, _, _, hk => by simp only [KoreAML.freeOfList] at hk; cases hk
  | p :: ps, _, _, hb, hk => by
    simp only [KoreAML.freeOfList, List.mem_append] at hk ⊢
    exact hk.imp (freeOf_anti p hb) (freeOfList_anti ps hb)
end

theorem freeOf_argsConj {k : KoreAML.VarKey} : ∀ (i : Nat) (l : List (String × Kore.Pattern)),
    k ∈ KoreAML.freeOf [] (KoreAML.argsConj i l) →
      (∃ x ∈ l, ∃ n, k = .evar n (KoreAML.srt x.1)) ∨ ∃ x ∈ l, k ∈ KoreAML.freeOf [] x.2
  | _, [], hk => by simp [KoreAML.argsConj, KoreAML.freeOf] at hk
  | i, (s, p) :: l, hk => by
    simp only [KoreAML.argsConj, KoreAML.freeOf, KoreAML.freeOfList, KoreAML.ev, List.mem_append,
      List.append_nil] at hk
    rcases hk with (hk | hk) | hk
    · simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hk
      exact .inl ⟨(s, p), List.mem_cons_self .., _, hk⟩
    · exact .inr ⟨(s, p), List.mem_cons_self .., hk⟩
    · rcases freeOf_argsConj (i + 1) l hk with ⟨x, hx, n, he⟩ | ⟨x, hx, he⟩
      · exact .inl ⟨x, List.mem_cons_of_mem _ hx, n, he⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, he⟩

theorem freeOf_vars_numbered {k : KoreAML.VarKey} (pre : String) : ∀ (i : Nat) (l : List String),
    k ∈ KoreAML.freeOfList [] (KoreAML.vars (KoreAML.numbered pre i l)) → ∃ s ∈ l, ∃ n, k = .evar n (KoreAML.srt s)
  | _, [], hk => by simp [KoreAML.numbered, KoreAML.vars, KoreAML.freeOfList] at hk
  | i, s :: l, hk => by
    simp only [KoreAML.numbered, KoreAML.vars, List.map_cons, KoreAML.freeOfList, List.mem_append] at hk
    rcases hk with hk | hk
    · simp only [Function.comp_apply, KoreAML.freeOf, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton, KoreAML.evar, KoreAML.evarKey] at hk
      exact ⟨s, List.mem_cons_self .., _, hk⟩
    · obtain ⟨s', hs', n, he⟩ := freeOf_vars_numbered pre (i + 1) l hk
      exact ⟨s', List.mem_cons_of_mem _ hs', n, he⟩

theorem cleanBy_den_equals {s s' : Kore.KSort} {p q : Kore.Pattern} (hs : cleanBy bad (KoreAML.trSort [] s) = true)
    (hs' : cleanBy bad (KoreAML.trSort [] s') = true) (hp : cleanBy bad (KoreAML.den p) = true)
    (hq : cleanBy bad (KoreAML.den q) = true) : cleanBy bad (KoreAML.den (.equals s s' p q)) = true := by
  simp only [KoreAML.den] at hp hq ⊢
  simp only [KoreAML.tr, KoreAML.sEquals, KoreAML.sFloor, KoreAML.sCeil, KoreAML.sIff, KoreAML.sImp, KoreAML.sOr,
    KoreAML.sAnd, KoreAML.sym, cleanBy_app, cleanBy_sNot, cleanBy_and, cleanBy_symbol, NoBuiltin.ceil, hs, hs', hp, hq]
  rfl

/-- **A clause's exclusion names none of what its equation's item names**: it is the clause's
premise under binders of the clause's own variables (`exclusion`), and a binder's sort names none
where the variable's key does not (`hkeys`, which holds where the variable is free in the premise). -/
theorem cleanBy_exclusion {fn : Fn} (hLf : ∀ it ∈ kernelItems (fnEquationsK c fn), cleanBy bad it.pat = true)
    {cl : Clause} (hcl : cl ∈ fn.clauses)
    (hkeys : ∀ i, i < cl.vars.length → i ∈ cl.leftVars → keyClean bad (canonKey c cl.vars i) = true) :
    cleanBy bad (KoreAML.den (exclusion c fn cl (canonClausePres cl))) = true ∧
      ∀ k ∈ KoreAML.freeOf [] (exclusion c fn cl (canonClausePres cl)), keyClean bad k = true := by
  obtain ⟨hW, hWk⟩ := clauseW_clean hLf hcl
  have hbs : ∀ b ∈ (((List.range cl.vars.length).filter cl.leftVars.contains).filterMap
      ((canonVars c cl.vars)[·]?)).map KoreAML.Var.kore, cleanBy bad (KoreAML.trSort [] b.sort) = true := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, hi, hiv⟩ := List.mem_filterMap.mp hv
    obtain ⟨hir, hil⟩ := List.mem_filter.mp hi
    have hkey : canonKey c cl.vars i = KoreAML.evarKey v.kore := by
      rw [Model.canonKey_eqKore, List.getD_eq_getElem?_getD, hiv]; rfl
    have := hkeys i (List.mem_range.mp hir) (List.contains_iff_mem.mp hil)
    rw [hkey] at this
    exact this
  refine ⟨?_, fun k hk => ?_⟩
  · unfold exclusion
    rw [cleanBy_den_existsAll, Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr hbs, hW⟩
  · unfold exclusion at hk
    rw [Model.freeOf_existsAll_eqEx] at hk
    exact hWk k (freeOf_anti _ (fun x hx => nomatch hx) hk)

/-- **The guarded fallback item of a function names none of what `bad` accepts**: its formal
arguments and its result are of sorts `bad` does not accept, its left side and its values hold no
symbol `bad` accepts (`hlhs`, `hargs`, `hrestv`), and each clause's exclusion names none
(`hex`, from `cleanBy_exclusion`). -/
theorem cleanBy_fallbackItem {fn : Fn} {vs : List GroundTerm}
    (hsA : ∀ a ∈ fn.args, bad (.sort ("Sort" ++ c.sortName a)) = false)
    (hsR' : bad (.sort ("Sort" ++ c.sortName fn.result)) = false)
    (hex : ∀ cl ∈ fn.clauses, cleanBy bad (KoreAML.den (exclusion c fn cl (canonClausePres cl))) = true ∧
      ∀ k ∈ KoreAML.freeOf [] (exclusion c fn cl (canonClausePres cl)), keyClean bad k = true)
    (hlhs : ∀ ps : List Kore.Pattern, (∀ p ∈ ps, cleanBy bad (KoreAML.den p) = true) →
      cleanBy bad (KoreAML.den (symApp c fn.label ps)) = true)
    (hargs : ∀ p ∈ GroundTerm.koreList c vs, cleanBy bad (KoreAML.den p) = true)
    (hrestv : ∀ v, c.fnRest fn vs = some v → cleanBy bad (den c v) = true) :
    ∀ it ∈ fallbackItems c fn vs, cleanBy bad it.pat = true := by
  have hsR : cleanBy bad (KoreAML.trSort [] (KoreAML.srt (c.sortName fn.result))) = true := by
    rw [cleanBy_srt, hsR']; rfl
  have hrest : cleanBy bad (KoreAML.den (restRhs c fn vs)) = true ∧ ∀ k, k ∉ KoreAML.freeOf [] (restRhs c fn vs) := by
    unfold restRhs
    cases hfr : c.fnRest fn vs with
    | some v =>
      exact ⟨hrestv v hfr,
        fun k => kground_freeOf (kore_ground c v) [] (k := k)⟩
    | none =>
      refine ⟨?_, fun k hk => by simp [KoreAML.freeOf] at hk⟩
      simp only [KoreAML.den, KoreAML.tr, KoreAML.sBot, cleanBy_sNot, cleanBy_sTop, srtOf, hsR, Bool.and_self]
  intro it hit
  rw [fallbackItems_eq, List.mem_singleton] at hit
  rw [hit, cleanBy_trAxiom_R rfl, Bool.and_eq_true]
  constructor
  · -- the free variables: the formal arguments, and those of an exclusion
    apply List.all_eq_true.mpr
    intro k hk
    have hX : ∀ s ∈ fn.args.map c.sortName, ∀ n, keyClean bad (.evar n (KoreAML.srt s)) = true := by
      intro s hs n
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      show cleanBy bad (KoreAML.trSort [] (KoreAML.srt (c.sortName a))) = true
      rw [cleanBy_srt, hsA a ha]; rfl
    simp only [KoreAML.freeOf, KoreAML.freeOfList, List.mem_append, List.append_nil] at hk
    rcases hk with (hk | hk) | (hk | hk)
    · rw [anyOf_eq] at hk
      obtain ⟨e, he, hk⟩ := mem_freeOf_anyOfC hk
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp he
      exact (hex cl hcl).2 k hk
    · simp only [premise, reqPat, KoreAML.freeOf, KoreAML.freeOfList, List.mem_append, List.append_nil,
        List.not_mem_nil, false_or] at hk
      rcases freeOf_argsConj 0 _ hk with ⟨x, hx, n, rfl⟩ | ⟨x, hx, hk⟩
      · exact hX _ (List.of_mem_zip hx).1 n
      · obtain ⟨v, -, hv⟩ := List.mem_map.mp (by rw [← koreList_map]; exact (List.of_mem_zip hx).2)
        rw [← hv] at hk
        exact absurd hk (kground_freeOf (kore_ground c v) [])
    · obtain ⟨hd, xs, -, hw⟩ := symApp_head c fn.label
      rw [hw, KoreAML.freeOf] at hk
      obtain ⟨s, hs, n, rfl⟩ := freeOf_vars_numbered "X" 0 _ hk
      exact hX s hs n
    · rcases hk with hk | hk
      · exact absurd hk (hrest.2 k)
      · simp [reqPat, KoreAML.freeOf] at hk
  · -- the pattern
    rw [cleanBy_den_R_implies, cleanBy_den_and2, cleanBy_den_R_not, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨cleanBy_den_anyOf _ fun e he => ?_, ?_⟩, ?_⟩
    · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp he
      exact (hex cl hcl).1
    · unfold premise reqPat
      rw [cleanBy_den_and2, Bool.and_eq_true]
      refine ⟨by simp [KoreAML.den, KoreAML.tr, cleanBy_sTop, KoreAML.R, KoreAML.trSort], cleanBy_den_argsConj 0 _ ?_⟩
      intro x hx
      obtain ⟨h1, h2⟩ := List.of_mem_zip hx
      obtain ⟨a, ha, he⟩ := List.mem_map.mp h1
      exact ⟨by rw [← he, hsA a ha]; rfl, hargs _ h2⟩
    · refine cleanBy_den_equals hsR (by simp [KoreAML.R, KoreAML.trSort])
        (hlhs _ fun p hp => ?_) ?_
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
        rfl
      · rw [cleanBy_den_and2, Bool.and_eq_true]
        refine ⟨hrest.1, ?_⟩
        simp only [reqPat, KoreAML.den, KoreAML.tr, cleanBy_sTop, srtOf]
        exact hsR


end CleanBy

/-- **The guarded fallback item of a function names none of the names**: `cleanBy_fallbackItem`
at `isName`. Its formal arguments, its left side and its values are of sorts and symbols without a
name (`graphsB`, `valuesB`); each clause's exclusion is the clause's premise under binders of its
own variables, which the clause's equation item holds with those variables free
(`leftKey_free`): the item names nothing the function's items do not. -/
theorem clean_fallbackItem (h : c.coreOK = true) (hV : valuesB c ss ks = true)
    (hLf : ∀ it ∈ fnItems c, clean c ss ks it.pat = true) {fn : Fn} (hfn : fn ∈ c.allFns)
    (hGf : appOK c ss ks fn.label = true ∧ ∀ s ∈ fn.result :: fn.args, sOK c ss ks s = true)
    {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args) :
    ∀ it ∈ fallbackItems c fn vs, clean c ss ks it.pat = true := by
  have hLfn : ∀ it ∈ kernelItems (fnEquationsK c fn), cleanBy (isName c ss ks) it.pat = true := fun it hit =>
    hLf it (List.mem_flatMap.mpr ⟨fn, hfn, hit⟩)
  refine cleanBy_fallbackItem (fun a ha => ?_) ?_ (fun cl hcl => cleanBy_exclusion hLfn hcl fun i hi hl =>
      (clauseW_clean hLfn hcl).2 _ (leftKey_free h hfn hcl hi hl))
    (fun ps hps => clean_symApp _ _ hGf.1 hps)
    (clean_args hV hvs (fun s hs => hGf.2 s (List.mem_cons_of_mem _ hs)))
    (fun v hfr => clean_val hV v _ (Semantics.fnRest_sorted hfr) (hGf.2 _ (List.mem_cons_self ..)))
  · simpa [sOK] using hGf.2 a (List.mem_cons_of_mem _ ha)
  · simpa [sOK] using hGf.2 _ (List.mem_cons_self ..)

end DetachedB

open DetachedB in
/-- **The decided check gives `Detached`** at the names of `ss` and `ks`. -/
theorem detached_of_decided (c : Semantics) (ss : List Srt) (ks : List Sym) (h : c.coreOK = true)
    (hd : detachedB c ss ks = true) : Detached c (DetachedB.names c ss ks) := by
  simp only [detachedB, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨hS, hK⟩, hB⟩, hL⟩, hV⟩, hG⟩ := hd
  simp only [sortsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hS
  obtain ⟨⟨hreg, hnum⟩, hempty⟩ := hS
  simp only [graphsB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hG
  obtain ⟨⟨hGh, hGp⟩, hGf⟩ := hG
  simp only [listsB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hL
  obtain ⟨⟨⟨hLs, hLi⟩, hLc⟩, hLb⟩ := hL
  -- a sort with a name is a registry sort of `ss`
  have hsort : ∀ s, sOK c ss ks s = false → s < nRegSorts ∧ names c ss ks (.sort ("Sort" ++ c.sortName s)) := by
    intro s hs
    have hn : names c ss ks (.sort ("Sort" ++ c.sortName s)) :=
      isName_iff.mp (by simpa [sOK] using hs)
    by_cases hlt : s < nRegSorts + c.sortNames.length
    · rcases hnum s (List.mem_range.mpr hlt) with h' | h'
      · rw [hs] at h'; cases h'
      · exact ⟨hreg s (List.contains_iff_mem.mp h'), hn⟩
    · exfalso
      have hlt' : ¬ s < nRegSorts := fun h' => hlt (Nat.lt_of_lt_of_le h' (Nat.le_add_right _ _))
      have hge : c.sortNames.length ≤ s - nRegSorts :=
        Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_of_not_lt hlt)
      have he : c.sortName s = "" := by
        unfold Semantics.sortName
        simp only [hlt', ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
      unfold sOK at hs
      rw [he, hempty] at hs
      exact absurd hs (by decide)
  have hhook : ∀ k ∈ hookSigs, kOK c ss ks k.name = false →
      k ∈ hookSigs ∧ names c ss ks (.symbol (c.symName k.name)) := fun k hk hn =>
    ⟨hk, isName_iff.mp (by simpa [kOK] using hn)⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro σ (⟨s, hs, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact .inl ⟨s, hreg s hs, rfl⟩
    · obtain ⟨g, hg, hgk⟩ := List.any_eq_true.mp (List.all_eq_true.mp hK k hk)
      exact .inr ⟨g, hg, by rw [beq_iff_eq.mp hgk]⟩
  · intro k hk hn
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hB k hk) with h' | h'
    · have := isName_iff.mpr hn
      simp only [sOK, Bool.not_eq_true'] at h'
      rw [h'] at this; cases this
    · exact List.isEmpty_iff.mp h'
  · intro φ hφ hname
    have hclean : ∀ {ψ : KoreAML.P}, ψ = φ → clean c ss ks ψ = true → RegistryItem c (names c ss ks) φ :=
      fun he hc => absurd (he ▸ hname) (clean_spec hc)
    rcases hφ with hφ | hφ
    rotate_left
    · -- the step's closure
      exact hclean hφ.symm (hLi _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    rcases hφ with hφ | hφ
    rotate_left
    · -- the closure of Bool
      exact hclean hφ.2.2.symm hLb
    rcases hφ with (((((hφ | hφ) | hφ) | hφ) | hφ) | hφ) | hφ
    · -- the signature
      rcases hφ with (⟨it, hit, rfl⟩ | ⟨x, rfl⟩) | ⟨lit, rfl⟩
      · rcases hLs it hit with h' | h'
        · exact hclean rfl h'
        · simp only [regSig, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true] at h'
          rcases h' with ⟨s, hs, he⟩ | ⟨g, hg, hgk, he⟩
          · exact .inl ⟨s, ⟨hreg s hs, .inl ⟨s, hs, rfl⟩⟩, he⟩
          · exact .inr (.inl ⟨g, ⟨hg, .inr ⟨g.name, List.contains_iff_mem.mp hgk, rfl⟩⟩, he⟩)
      · exact hclean rfl (by simp [definedness, Pattern.universal, Pattern.negation])
      · exact hclean rfl (by
          simp [KoreAML.dvArityItem, KoreAML.guarded, KoreAML.conjList, KoreAML.sortGuard, ML.member, ML.included,
            ML.total, Pattern.negation, Pattern.conjunction, Pattern.disjunction, KoreAML.sortsDomain,
            KoreAML.inhOf, KoreAML.sym, isName])
    · -- the constructors
      rcases hφ with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
      · exact hclean rfl (hLi it (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hit))))
      · exact hclean rfl (by simp [definedness, Pattern.universal, Pattern.negation])
    · -- the domains
      rcases hφ with ⟨k, vs, r, hk, hvs, hr, hsil, rfl⟩ | ⟨k, vs, hk, hvs, rfl⟩ | ⟨v, s, hv, rfl⟩ |
        ⟨v, w, s, hds, hv, hw, hne, rfl⟩ | ⟨k, hk, rfl⟩
      · cases hn : kOK c ss ks k.name with
        | false => exact .inr (.inr (.inl ⟨k, vs, r, hhook k hk hn, hvs, hr, hsil, rfl⟩))
        | true =>
          rcases hGh k hk with h' | h'
          · rw [hn] at h'; cases h'
          · refine hclean rfl (clean_graph hV h'.1 hvs (fun s hs => h'.2 s (List.mem_cons_of_mem _ hs)) ?_)
            cases r with
            | none => rfl
            | some v =>
              exact clean_val hV v _ (hook_sorted (fun _ => rangeBelow_of_core h) (hookSigs_lookup k hk) hvs hr)
                (h'.2 _ (List.mem_cons_self ..))
      · have h' := hGp k hk
        refine hclean rfl (clean_graph hV h'.1 hvs (fun s hs => h'.2 s (List.mem_cons_of_mem _ hs)) ?_)
        cases hpv : c.paramVal k.sig.name vs with
        | none => rfl
        | some v =>
          obtain ⟨k', hk', hs'⟩ := c.paramVal_sorted hpv
          rw [c.lookupParam_eq] at hk'
          exact clean_val hV v _ hs' ((hGp k' (List.mem_of_find?_eq_some hk')).2 _ (List.mem_cons_self ..))
      · cases hs : sOK c ss ks s with
        | false => exact .inr (.inr (.inr (.inr (.inl ⟨v, s, hsort s hs, hv, rfl⟩))))
        | true =>
          refine hclean rfl ?_
          rw [clean_sExists, clean_eq, clean_val hV v s hv hs]
          simpa [sOK] using hs
      · cases hs : sOK c ss ks s with
        | false => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨v, w, s, hsort s hs, hds, hv, hw, hne, rfl⟩)))))
        | true =>
          refine hclean rfl ?_
          rw [clean_neg, clean_and, clean_val hV v s hv hs, clean_val hV w s hw hs]; rfl
      · have h' := hLc k hk
        by_cases hb : builtinColls.contains k = true ∧ ss.contains k.sort = true
        · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨k, List.contains_iff_mem.mp hb.1,
            ⟨hreg _ (List.contains_iff_mem.mp hb.2), .inl ⟨_, List.contains_iff_mem.mp hb.2, rfl⟩⟩, .inl rfl⟩)))))
        · simp only [hb, ↓reduceIte] at h'
          exact hclean rfl (Bool.and_eq_true_iff.mp h').1
    · -- the collections
      obtain ⟨k, hk, hmem⟩ := hφ
      have h' := hLc k hk
      by_cases hb : builtinColls.contains k = true ∧ ss.contains k.sort = true
      · simp only [hb, and_self, ↓reduceIte, List.isEmpty_iff] at h'
        rw [h'] at hmem; cases hmem
      · simp only [hb, ↓reduceIte] at h'
        exact hclean rfl (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h').2 φ hmem)
    · -- the functions
      rcases hφ with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
      · exact hclean rfl (hLi it (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit))))
      · exact hclean rfl (by simp [definedness, Pattern.universal, Pattern.negation])
    · -- the rules
      rcases hφ with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
      · exact hclean rfl (hLi it (List.mem_append_left _ (List.mem_append_right _ hit)))
      · exact hclean rfl (by simp [definedness, Pattern.universal, Pattern.negation])
    · -- the fallbacks
      rcases hφ with ⟨k, vs, hk, hvs, hr, hsil, rfl⟩ | ⟨fn, vs, hfn, hvs, -, it, hit, rfl⟩
      · cases hn : kOK c ss ks k.name with
        | false => exact .inr (.inr (.inr (.inl ⟨k, vs, hhook k hk hn, hvs, hr, hsil, rfl⟩)))
        | true =>
          rcases hGh k hk with h' | h'
          · rw [hn] at h'; cases h'
          · refine hclean rfl (clean_graph hV h'.1 hvs (fun s hs => h'.2 s (List.mem_cons_of_mem _ hs)) ?_)
            cases hfb : c.fallback k.name vs with
            | none => rfl
            | some v =>
              exact clean_val hV v _ (c.fallback_sorted (hookSigs_lookup k hk) hfb) (h'.2 _ (List.mem_cons_self ..))
      · exact hclean rfl (clean_fallbackItem h hV
          (fun it hit => hLi it (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit))))
          hfn (hGf fn hfn) hvs it hit)

namespace GenEqs

open DetachedB in
/-- **No premise names the symbols `ks`, decided**: the item lists name none of them (`listsB` at
no sort; the signature's items without the registry's exception, since no hook has such a name),
the values and the symbols applied at values name none (`valuesB`, `graphsB`), and no interpreted
hooked symbol has the name of one. -/
def freeB (c : Semantics) (ks : List Sym) : Bool :=
  listsB c [] ks && valuesB c [] ks && graphsB c [] ks && hookSigs.all (fun k => kOK c [] ks k.name)

end GenEqs

end KCore
