/-
  The forward tie's framework (lane L3a): a checker `tieCheck` over a KORE text `k` and a
  semantics `c`, generic over every text, and `tieForwardOwn_of`: where it accepts, every model of
  the text's theory with the chosen readings (`theory Rs Hs k`, `spec k ∪ readingsP k Rs Hs`) is a
  model of `Γown c` at the detached names, under one named hypothesis per schema part of `Γ`.

  **`Γown`'s premises, split in two** (`mem_items`):
  - the finite part, a list of items (`parts c`, `items c`): the signature's items, the
    constructors', the functions', the rules', the collections' no-junk items and axioms,
    `boolClosed` where `Γcl` states it, and the step's closure;
  - the schemas, infinite predicates:
    - the definedness instance at every variable, which every `itemsPremises` carries; `spec k`
      is an `itemsPremises` too, so it states them, and no hypothesis is taken for them;
    - `dvArityAll` (`SchemaDvArity`);
    - `ΓDomains` without its no-junk items (`domainsSchema`, `SchemaDomains`);
    - `ΓFallback` (`SchemaFallback`).
  Each schema hypothesis says that every model of the text's theory satisfies that schema's
  premises that name no detached name (`EntailsOwn`): `Γown` asks no more. The family lanes
  discharge them generically; here they are hypotheses, never dropped.

  **Family 1** (`certify1`): an item is certified when some sentence of the finite list
  `textSentences Rs k` (`specSentences k` and the items of the chosen finite readings) is equal to
  it up to a renaming of variables (`renEqB`) or entails it pointwise (`renLeB`). The hook
  readings are schemas and are not used by family 1; they enter the theory only.

  **The detached names** (`detSorts`, `detSyms`) are the choice `test/TieKkRegistry.lean`,
  `test/TieKimpRegistry.lean` and `test/TieEnsRegistry.lean` make, the two tests `surplusItem`
  classes a signature item by: the registry sorts the text does not declare without sort
  parameters, and the interpreted hooked symbols (`hookSigs`) it does not declare without sort
  parameters. They are functions of the text alone.
-/
import KcoreSpec.SpecTransfer
import KcoreSpec.Spec
import KcoreSpec.Rename

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful

/-! ## The detached names -/

/-- The registry sorts the text does not declare without sort parameters. -/
def detSorts (k : Kore.Definition) : List Srt := (List.range nRegSorts).filter fun s =>
  !(k.sortDecls.any fun sd => sd.name == "Sort" ++ regSortNames.getD s "" && sd.params.isEmpty)

/-- The interpreted hooked symbols the text does not declare without sort parameters. -/
def detSyms (k : Kore.Definition) : List Sym := (hookSigs.map (·.name)).filter fun f =>
  !(k.symbolDecls.any fun sd => sd.name == regSymNames.getD f "" && sd.params.isEmpty)

/-- The detached names of the text `k` under the semantics `c`. -/
abbrev detNames (k : Kore.Definition) (c : Semantics) : KoreAML.Sym → Prop :=
  DetachedB.names c (detSorts k) (detSyms k)

/-- A pattern names no detached name of `k` (`Γown`'s second conjunct, decided). -/
def own (k : Kore.Definition) (c : Semantics) (φ : KoreAML.P) : Bool :=
  DetachedB.clean c (detSorts k) (detSyms k) φ

theorem own_of_clean {k : Kore.Definition} {c : Semantics} {φ : KoreAML.P}
    (h : ∀ σ ∈ psyms φ, ¬ detNames k c σ) : own k c φ = true := by
  unfold own DetachedB.clean
  refine List.all_eq_true.mpr fun σ hσ => ?_
  cases hn : DetachedB.isName c (detSorts k) (detSyms k) σ with
  | false => rfl
  | true => exact absurd (DetachedB.isName_iff.mp hn) (h σ hσ)

/-! ## The finite part of `Γown` -/

/-- A pattern as an item, for the parts of `Γ` that are lists of patterns. -/
def patItem (label rule : String) (φ : KoreAML.P) : KoreAML.Item :=
  { label := label, rule := rule, names := [], pat := φ }

/-- The collections' items: each collection sort's no-junk item and its axioms. -/
def collItems (c : Semantics) : List KoreAML.Item :=
  c.allColls.flatMap fun k =>
    patItem s!"no-junk {c.sortName k.sort}" "Coll-NoJunk" (collNoJunk c k) ::
      (collAxioms c k).map (patItem s!"coll-axiom {c.sortName k.sort}" "Coll-Axiom")

/-- `boolClosed`, where `Γcl` states it. -/
def clItems (c : Semantics) : List KoreAML.Item :=
  if c.readsConfined && c.litSort Srt.bool then [patItem "bool-closed" "Bool-Closed" (boolClosed c)]
  else []

/-- The finite parts of `Γc c ∪ Γstep c`, by name. -/
def parts (c : Semantics) : List (String × List KoreAML.Item) :=
  [("sig", sigItems c), ("cons", consItemsK c), ("fns", fnItems c), ("rules", ruleItems c),
   ("colls", collItems c), ("cl", clItems c), ("closure", [stepClosureItem c])]

/-- The finite part of `Γc c ∪ Γstep c`. -/
def items (c : Semantics) : List KoreAML.Item := (parts c).flatMap (·.2)

/-- `ΓDomains` without its no-junk items, which are `collItems`'. -/
def domainsSchema (c : Semantics) : Premises KoreAML.Sym := fun φ =>
  ΓDomains c φ ∧ ¬ ∃ k ∈ c.allColls, φ = collNoJunk c k

theorem mem_items_of {c : Semantics} {p : String × List KoreAML.Item} (hp : p ∈ parts c)
    {it : KoreAML.Item} (hit : it ∈ p.2) : it ∈ items c :=
  List.mem_flatMap.mpr ⟨p, hp, hit⟩

/-- **Every premise of `Γc c ∪ Γstep c`** is an item of `items c`, a definedness instance, or a
premise of one of the three schemas. -/
theorem mem_items {c : Semantics} {φ : KoreAML.P} (h : (Γc c ∪ Γstep c) φ) :
    (∃ it ∈ items c, it.pat = φ) ∨ (∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ∨
      KoreAML.dvArityAll φ ∨ domainsSchema c φ ∨ ΓFallback c φ := by
  have hit : ∀ {p : String × List KoreAML.Item}, p ∈ parts c → ∀ it ∈ p.2, it.pat = φ →
      ∃ it ∈ items c, it.pat = φ := fun hp it hi he => ⟨it, mem_items_of hp hi, he⟩
  rcases h with h | h
  rotate_left
  · -- the step's closure
    exact .inl (hit (p := ("closure", [stepClosureItem c])) (by unfold parts; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) _ (List.mem_singleton.mpr rfl) h.symm)
  rcases h with h | h
  rotate_left
  · -- the closure of Bool
    obtain ⟨h1, h2, rfl⟩ := h
    refine .inl (hit (p := ("cl", clItems c)) (by unfold parts; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (patItem "bool-closed" "Bool-Closed" (boolClosed c))
      ?_ rfl)
    simp [clItems, h1, h2]
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · -- the signature
    rcases h with (⟨it, hi, rfl⟩ | ⟨x, rfl⟩) | h
    · exact .inl (hit (p := ("sig", sigItems c)) (by unfold parts; exact .head _) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
    · exact .inr (.inr (.inl h))
  · -- the constructors
    rcases h with ⟨it, hi, rfl⟩ | ⟨x, rfl⟩
    · exact .inl (hit (p := ("cons", consItemsK c)) (by unfold parts; exact .tail _ (.head _)) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
  · -- the domains
    by_cases hj : ∃ k ∈ c.allColls, φ = collNoJunk c k
    · obtain ⟨k, hk, rfl⟩ := hj
      refine .inl (hit (p := ("colls", collItems c)) (by unfold parts; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (patItem s!"no-junk {c.sortName k.sort}" "Coll-NoJunk" (collNoJunk c k)) ?_ rfl)
      exact List.mem_flatMap.mpr ⟨k, hk, List.mem_cons_self⟩
    · exact .inr (.inr (.inr (.inl ⟨h, hj⟩)))
  · -- the collections
    obtain ⟨k, hk, hφ⟩ := h
    refine .inl (hit (p := ("colls", collItems c)) (by unfold parts; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (patItem s!"coll-axiom {c.sortName k.sort}" "Coll-Axiom" φ) ?_ rfl)
    exact List.mem_flatMap.mpr ⟨k, hk, List.mem_cons_of_mem _ (List.mem_map_of_mem hφ)⟩
  · -- the functions
    rcases h with ⟨it, hi, rfl⟩ | ⟨x, rfl⟩
    · exact .inl (hit (p := ("fns", fnItems c)) (by unfold parts; exact .tail _ (.tail _ (.head _))) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
  · -- the rules
    rcases h with ⟨it, hi, rfl⟩ | ⟨x, rfl⟩
    · exact .inl (hit (p := ("rules", ruleItems c)) (by unfold parts; exact .tail _ (.tail _ (.tail _ (.head _)))) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
  · -- the fallback
    exact .inr (.inr (.inr (.inr h)))

/-! ## Family 1: renaming and inclusion -/

/-- Some sentence of `S` is the pattern `φ` up to a renaming of variables (`renEqB`), or entails
it pointwise (`renLeB`: added premises, disjuncts reordered, an equation inside a larger one). -/
def certify1 (S : List KoreAML.Item) (φ : KoreAML.P) : Bool :=
  S.any fun ψ => Rename.renEqB ψ.pat φ || Rename.renLeB ψ.pat φ

/-- **Family 1 is sound**: an interpretation that satisfies every sentence of `S` satisfies every
pattern `certify1` certifies from `S`. -/
theorem certify1_sound {S : List KoreAML.Item} {φ : KoreAML.P} (h : certify1 S φ = true)
    {M : Type} {I : Interpretation KoreAML.Sym M} (hS : ∀ ψ ∈ S, I ⊧ᴵ ψ.pat) : I ⊧ᴵ φ := by
  obtain ⟨ψ, hψ, h⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (Rename.renEqB_sat h).mp (hS ψ hψ)
  · exact Rename.renLeB_sat h (hS ψ hψ)

/-! ## The text's theory -/

/-- The text's theory under the chosen readings: `spec k ∪ readingsP k Rs Hs`. -/
def theory (Rs : List Spec.ReadingId) (Hs : List Spec.HookReadingId) (k : Kore.Definition) :
    Premises KoreAML.Sym :=
  Spec.spec k ∪ Spec.readingsP k Rs Hs

/-- The finite sentences of the text's theory: `spec k`'s and the chosen finite readings'. -/
def textSentences (Rs : List Spec.ReadingId) (k : Kore.Definition) : List KoreAML.Item :=
  Spec.specSentences k ++ Rs.flatMap (Spec.readings k)

theorem sat_textSentences {Rs : List Spec.ReadingId} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Hs k) :
    ∀ ψ ∈ textSentences Rs k, I ⊧ᴵ ψ.pat := by
  intro ψ hψ
  rcases List.mem_append.mp hψ with h | h
  · exact hI _ (Or.inl (Or.inl ⟨ψ, h, rfl⟩))
  · obtain ⟨R, hR, h⟩ := List.mem_flatMap.mp h
    exact hI _ (Or.inr (Or.inl ⟨R, hR, Or.inl ⟨ψ, h, rfl⟩⟩))

theorem sat_definedness {Rs : List Spec.ReadingId} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {M : Type} {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Hs k)
    (x : EVar) : I ⊧ᴵ @definedness KoreAML.Sym _ x :=
  hI _ (Or.inl (Or.inr ⟨x, rfl⟩))

/-! ## The schema hypotheses -/

/-- Every model of `T` satisfies every premise of the schema `Sch` that names nothing of `D`. -/
def EntailsOwn (T Sch : Premises KoreAML.Sym) (D : KoreAML.Sym → Prop) : Prop :=
  ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP T →
    ∀ φ, Sch φ → (∀ σ ∈ psyms φ, ¬ D σ) → I ⊧ᴵ φ

/-- The text's theory entails the arity of every literal (`dvArityAll`). -/
def SchemaDvArity (Rs : List Spec.ReadingId) (Hs : List Spec.HookReadingId) (k : Kore.Definition)
    (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Hs k) KoreAML.dvArityAll (detNames k c)

/-- The text's theory entails `ΓDomains`' own premises at values: the hook and parameter graphs,
the value items and distinctness (`domainsSchema`). -/
def SchemaDomains (Rs : List Spec.ReadingId) (Hs : List Spec.HookReadingId) (k : Kore.Definition)
    (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Hs k) (domainsSchema c) (detNames k c)

/-- The text's theory entails `ΓFallback`'s own premises. -/
def SchemaFallback (Rs : List Spec.ReadingId) (Hs : List Spec.HookReadingId) (k : Kore.Definition)
    (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Hs k) (ΓFallback c) (detNames k c)

/-! ## The checker and the tie -/

/-- **The forward tie's checker**, under the chosen finite readings `Rs`: the detached names are
detached (`detachedB`), and every own item of the finite part is certified by family 1 from the
text's finite sentences. -/
def tieCheck (Rs : List Spec.ReadingId) (k : Kore.Definition) (c : Semantics) : Bool :=
  detachedB c (detSorts k) (detSyms k) &&
    (items c).all fun it => !own k c it.pat || certify1 (textSentences Rs k) it.pat

/-- **The forward tie at one accepted pair**: under the three schema hypotheses, every model of the
text's theory is a model of `Γown` at the detached names. -/
theorem own_of_tieCheck {Rs : List Spec.ReadingId} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {c : Semantics} (ht : tieCheck Rs k c = true)
    (hdv : SchemaDvArity Rs Hs k c) (hdom : SchemaDomains Rs Hs k c) (hfb : SchemaFallback Rs Hs k c)
    (M : Type) [hM : Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Hs k) :
    I ⊧ᴵP Γown c (detNames k c) := by
  intro φ hφ
  obtain ⟨hmem, hcl⟩ := hφ
  simp only [tieCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
  rcases mem_items hmem with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩ | h | h | h
  · rcases ht.2 it hit with h | h
    · rw [own_of_clean hcl] at h; cases h
    · exact certify1_sound h (sat_textSentences hI)
  · exact sat_definedness hI x
  · exact hdv M hM I hI _ h hcl
  · exact hdom M hM I hI _ h hcl
  · exact hfb M hM I hI _ h hcl

/-- **The forward tie, generic** (`TieForwardOwn`), for the text's theory under the chosen
readings, from one hypothesis per schema part at every accepted pair. -/
theorem tieForwardOwn_of (Rs : List Spec.ReadingId) (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheck Rs k c = true → SchemaDvArity Rs Hs k c)
    (hdom : ∀ k c, tieCheck Rs k c = true → SchemaDomains Rs Hs k c)
    (hfb : ∀ k c, tieCheck Rs k c = true → SchemaFallback Rs Hs k c) :
    M1.TieForwardOwn (theory Rs Hs) (tieCheck Rs) := by
  intro k c ht
  have hd : detachedB c (detSorts k) (detSyms k) = true := by
    simp only [tieCheck, Bool.and_eq_true] at ht
    exact ht.1
  exact ⟨detSorts k, detSyms k, hd, fun M _ I hI =>
    own_of_tieCheck ht (hdv k c ht) (hdom k c ht) (hfb k c ht) M I hI⟩

/-- **Soundness over the text's theory** at an accepted pair, for a semantics `coreOK` accepts
whose functions meet `FnHyp`, under the three schema hypotheses
(`specSound_of_tieForwardOwn'`). -/
theorem specSound_of_tieCheck (Rs : List Spec.ReadingId) (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheck Rs k c = true → SchemaDvArity Rs Hs k c)
    (hdom : ∀ k c, tieCheck Rs k c = true → SchemaDomains Rs Hs k c)
    (hfb : ∀ k c, tieCheck Rs k c = true → SchemaFallback Rs Hs k c)
    {k : Kore.Definition} {c : Semantics} (ht : tieCheck Rs k c = true)
    (h : c.coreOK = true) (hf : FnHyp c) :
    ∀ (x y : Config c) (r : Rule) (σ : Subst), StepBy c r σ x y →
      (theory Rs Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
      (theory Rs Hs k ⊧ (den c y.val ⇒ famEx c r σ)) :=
  M1.specSound_of_tieForwardOwn' (theory Rs Hs) (tieForwardOwn_of Rs Hs hdv hdom hfb) ht h hf

/-! ## Tests -/

section Tests

private def x1 : KoreAML.P := .evar ⟨1⟩
private def x2 : KoreAML.P := .evar ⟨2⟩

/-- A sentence certifies its renaming. -/
example : certify1 [patItem "t" "T" (x1 ⇒ x1)] (x2 ⇒ x2) = true := by decide

/-- A sentence does not certify a pattern that renames two variables into one. -/
example : certify1 [patItem "t" "T" (x1 ⇒ x2)] (x1 ⇒ x1) = false := by decide

end Tests

end KCore.TieCheck
