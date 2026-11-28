/-
  The forward tie's framework (lanes L3a, L3b): a checker `tieCheck` over a KORE text `k` and a
  semantics `c`, generic over every text, and `tieForwardOwn_of` (ClosureEntail.lean, with the
  closure family's soundness): where it accepts, every model of
  the text's full theory under the chosen readings (`theory Rs Cs Hs k`,
  `specFull k ∪ readingsFull k Rs Cs Hs`) is a model of `Γown c` at the detached names, under one
  named hypothesis per schema part of `Γ`.

  **`Γown`'s premises, split in two** (`mem_items`):
  - the finite part, a list of items (`parts c`, `items c`): the signature's items, the
    constructors', the functions', the rules', the collections' no-junk items and axioms,
    `boolClosed` where `Γcl` states it, and the step's closure;
  - the schemas, infinite predicates:
    - the definedness instance at every variable, which every `itemsPremises` carries; `specFull k`
      is an `itemsPremises` too, so it states them, and no hypothesis is taken for them;
    - `dvArityAll` (`SchemaDvArity`);
    - `ΓDomains` without its no-junk items (`domainsSchema`, `SchemaDomains`);
    - `ΓFallback` (`SchemaFallback`).
  Each schema hypothesis says that every model of the text's theory satisfies that schema's
  premises that name no detached name (`EntailsOwn`): `Γown` asks no more. The family lanes
  discharge them generically; here they are hypotheses, never dropped.

  **The tie per part** (lane L3c, `own_split`). `Γown` is its sound part `ΓownSound` (the own
  premises of `Γc` but the fallback), its own fallback premises and its own closure.
  `tieCheckSound` checks the sound part's items only (`partsSound`), `closurePass` the closure's
  item (family 1's `closureOK`, or the closure family's `closureEntailed` and `closureMatched`,
  whose soundness is ClosureEntail.lean's and ClosureMatch.lean's), and `tieCheckComplete`, both, is `tieCheck` (`tieCheckComplete_eq`).
  `tieForwardSound_of`: under
  `SchemaDvArity` and `SchemaDomains`, a model of the text's theory is one of `ΓownSound`; with
  `SchemaFallback`, of `ΓownC`, `Γown` without the closure (`ownC_of_tieCheckSound`).

  **Family 1** (`certify1`): an item is certified when some sentence of the finite list
  `textSentences Rs Cs k` is equal to it up to a renaming of variables (`renEqB`) or entails it
  pointwise (`renLeB`). That list is `specFull`'s sentences (`specSentences k`, `convSentences k`)
  and the items of the chosen finite readings (`Spec.readings k R` for `R ∈ Rs`,
  `Spec.convReadingItems k C` for `C ∈ Cs`), grouped by source (`groups`). The hook readings are
  schemas and are not used by family 1; they enter the theory only.

  **The prefilter** (`kp`, `certifyG`, `certifyG_kgroups`). Each pattern is keyed once (`kp`): a
  mask of the set of its symbols (`symMask`) and its free element and set variables in order of
  first occurrence (the pairs `renEqB` and `renLeB` build). `renEq` keeps the set of symbols
  (`renEq_psyms`), so the `renEqB` pass compares masks first and runs `renEq` only on a sentence of
  the item's mask. `renLe` keeps no such set (it allows more conjuncts on one side and more
  disjuncts on the other), so its pass is not bucketed. `certifyG_kgroups`: the keyed check is
  `certify1`, exactly.

  **The detached names** (`detSorts`, `detSyms`) are functions of the text. They include
  registry sorts without a parameter-free declaration and fixed registry symbols whose names
  are absent or used only at other arities of the same hook. The sorted conditional's head
  and carrier are retained (`DetachedB.registryIte_retained`).
-/
import KcoreSpec.RegistryIteArity
import KcoreSpec.SpecTransfer
import KcoreSpec.SpecConv
import KcoreSpec.Rename
import KcoreSpec.FreeSequenceCheck
import KcoreSpec.ConsInjectionPath
import KcoreSpec.ConsOverlap
import KcoreSpec.RuleCutEntail
import KcoreSpec.ConsUnaryOverload
import KcoreSpec.ConsUncovered
import KcoreSpec.LiteralDomain
import KcoreSpec.CollEntail
import KcoreSpec.CollAxEntail
import KcoreSpec.OwiseEntail
import KcoreSpec.RuleEntail
import KcoreSpec.InfinityLiteral
import KcoreSpec.ClosureCheck
import Std.Data.HashMap

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful

export OwiseEntail (owiseEntailed owiseEntailed_sound)
export RhsEntail (rhsEntailed rhsEntailed_sound)
export RuleEntail (ruleEntailed ruleEntailed_sound)

/-- Group entries by key, preserving input order within each bucket. -/
private def buckets {α κ : Type} [BEq κ] [Hashable κ] (f : α → κ) (xs : List α) :
    Std.HashMap κ (List α) :=
  xs.foldr (fun x m => m.insert (f x) (x :: m.getD (f x) [])) {}

/-- A bucket is exactly the corresponding subsequence of the input. -/
private theorem bucket_eq_filter {α κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    (f : α → κ) (xs : List α) (k : κ) :
    (buckets f xs).getD k [] = xs.filter (fun x => f x == k) := by
  induction xs with
  | nil => simp [buckets]
  | cons x xs ih =>
    change ((buckets f xs).insert (f x) (x :: (buckets f xs).getD (f x) [])).getD k [] = _
    by_cases h : f x = k <;> simp [Std.HashMap.getD_insert, h, ih]

/-! ## The detached names -/

/-- The registry sorts the text does not declare without sort parameters. -/
def detSorts (k : Kore.Definition) : List Srt :=
  let N := Parse.namesOf k
  (List.range nRegSorts).filter fun s =>
    let n := "Sort" ++ N.sortNameOf s
    !(k.sortDecls.any fun sd => sd.name == n && sd.params.isEmpty)

/-- A fixed registry symbol may be detached if its name is absent or declared only at
other arities of the same hook. A numbered user declaration retains its source name.
For a sort-parametric declaration, the source head is shared by its numbered instances. -/
def detSyms (k : Kore.Definition) : List Sym :=
  let ownSyms := (Parse.namesOf k).syms
  let name := fun f => registrySpelling ownSyms (regSymNames.getD f "")
  let decls := Spec.symDecls k
  (hookSigs.map (·.name)).filter fun f =>
    let head := name f
    decls.all fun d => d.name != head ||
      (!d.params.isEmpty && (Spec.hookAttr? d.attrs).bind regHookOf == some f)

/-- Look up just the declarations of each registry name, sharing one table across the hooks. -/
def detSymsByName (k : Kore.Definition) : List Sym :=
  let ownSyms := (Parse.namesOf k).syms
  let name := fun f => registrySpelling ownSyms (regSymNames.getD f "")
  let decls := buckets Spec.SymDecl.name (Spec.symDecls k)
  (hookSigs.map (·.name)).filter fun f =>
    (decls.getD (name f) []).all fun d =>
      !d.params.isEmpty && (Spec.hookAttr? d.attrs).bind regHookOf == some f

@[csimp] theorem detSyms_eq_byName : detSyms = detSymsByName := by
  funext k
  unfold detSyms detSymsByName
  dsimp only
  congr 1
  funext f
  rw [bucket_eq_filter]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_filter, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h d ⟨hd, he⟩
    exact (h d hd).resolve_left (not_not_intro he)
  · intro h d hd
    by_cases he : d.name = registrySpelling (Parse.namesOf k).syms (regSymNames.getD f "")
    · exact .inr (h d ⟨hd, he⟩)
    · exact .inl he

/-- The detached names of the text `k` under the semantics `c`. -/
abbrev detNames (k : Kore.Definition) (c : Semantics) : KoreAML.Sym → Prop :=
  DetachedB.names c (detSorts k) (detSyms k)

/-- A certified conditional arity belongs to the same registry family as its two
branch graphs, for the detached names selected by this text. -/
theorem iteArity_registryPremise {k : Kore.Definition} {c : Semantics} {it : KoreAML.Item}
    (h : iteArity k c it = true) : RegistryPremise c (detNames k c) it.pat := by
  obtain ⟨_, _, hi, he, _⟩ := iteArity_registry h
  rw [← he]
  exact (RegistryIte.Item.arity hi).registry _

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

/-! ## The tie per part: the sound part and the closure (lane L3c)

`Γown c D` is cut from `Γc c ∪ Γstep c`, and `Γc c` holds `ΓFallback c`. It splits in three
(`own_split`): `ΓownSound`, the own premises of the six parts of `Γc` other than the fallback
(`ΓsndC`); the own fallback premises; and the own closure. The checker is split the same way:
`tieCheckSound` checks the finite items of `ΓownSound` (`itemsSound`, the parts `partsSound`),
`closurePass` the closure's item, and `tieCheckComplete`, their conjunction, is `tieCheck`
(`tieCheckComplete_eq`). `ΓsndC`, `ΓownSound` and `sndC_Γc` are in RegistryOwn.lean, below the
Cons* modules, whose extension lemma (`ext_model_sound`) reads only `ΓownSound`. -/

/-- The own premises of `Γc c`: `Γown` without its closure. -/
def ΓownC (c : Semantics) (D : KoreAML.Sym → Prop) : Premises KoreAML.Sym := fun φ =>
  Γc c φ ∧ ∀ σ ∈ psyms φ, ¬ D σ

/-- A premise of `Γc c` is of `ΓsndC c` or of `ΓFallback c`. -/
theorem sndC_or_fallback {c : Semantics} {φ : KoreAML.P} (h : Γc c φ) : ΓsndC c φ ∨ ΓFallback c φ := by
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl h))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inr h
  · exact .inl (.inr h)

/-- **`Γown` in three**: its sound part, its own fallback premises and its own closure. -/
theorem own_split {c : Semantics} {D : KoreAML.Sym → Prop} {φ : KoreAML.P} :
    Γown c D φ ↔ ΓownSound c D φ ∨ (ΓFallback c φ ∧ ∀ σ ∈ psyms φ, ¬ D σ) ∨
      (Γstep c φ ∧ ∀ σ ∈ psyms φ, ¬ D σ) := by
  constructor
  · rintro ⟨h | h, hn⟩
    · rcases sndC_or_fallback h with h | h
      · exact .inl ⟨h, hn⟩
      · exact .inr (.inl ⟨h, hn⟩)
    · exact .inr (.inr ⟨h, hn⟩)
  · rintro (⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩)
    · exact ⟨.inl (sndC_Γc h), hn⟩
    · exact ⟨.inl (.inl (.inr h)), hn⟩
    · exact ⟨.inr h, hn⟩

section Models
variable {c : Semantics} {D : KoreAML.Sym → Prop} {M : Type} {I : Interpretation KoreAML.Sym M}

theorem ownC_of_own (hI : I ⊧ᴵP Γown c D) : I ⊧ᴵP ΓownC c D := fun φ h => hI φ ⟨.inl h.1, h.2⟩

theorem ownSound_of_ownC (hI : I ⊧ᴵP ΓownC c D) : I ⊧ᴵP ΓownSound c D := fun φ h =>
  hI φ ⟨sndC_Γc h.1, h.2⟩

/-- The sound part and the own fallback premises give `ΓownC`. -/
theorem ownC_of_sound (hI : I ⊧ᴵP ΓownSound c D)
    (hfb : ∀ φ, ΓFallback c φ → (∀ σ ∈ psyms φ, ¬ D σ) → I ⊧ᴵ φ) : I ⊧ᴵP ΓownC c D := fun φ h =>
  (sndC_or_fallback h.1).elim (fun h' => hI φ ⟨h', h.2⟩) (fun h' => hfb φ h' h.2)

/-- `ΓownC` and the closure, where it is own, give `Γown`. -/
theorem own_of_ownC (hI : I ⊧ᴵP ΓownC c D)
    (hcl : (∀ σ ∈ psyms (stepClosureItem c).pat, ¬ D σ) → I ⊧ᴵ (stepClosureItem c).pat) :
    I ⊧ᴵP Γown c D := by
  rintro φ ⟨h | h, hn⟩
  · exact hI φ ⟨h, hn⟩
  · have h : φ = (stepClosureItem c).pat := h
    subst h
    exact hcl hn

end Models

/-- The finite parts of `ΓsndC c`: `parts c` without the closure. -/
def partsSound (c : Semantics) : List (String × List KoreAML.Item) :=
  [("sig", sigItems c), ("cons", consItemsK c), ("fns", fnItems c), ("rules", ruleItems c),
   ("colls", collItems c), ("cl", clItems c)]

/-- The closure's part. -/
def closurePart (c : Semantics) : String × List KoreAML.Item := ("closure", [stepClosureItem c])

theorem parts_eq (c : Semantics) : parts c = partsSound c ++ [closurePart c] := rfl

/-- The finite part of `ΓsndC c`. -/
def itemsSound (c : Semantics) : List KoreAML.Item := (partsSound c).flatMap (·.2)

theorem items_eq (c : Semantics) : items c = itemsSound c ++ [stepClosureItem c] := by
  simp [items, itemsSound, parts_eq, closurePart, List.flatMap_append]

/-- **Every premise of `ΓsndC c`** is an item of `itemsSound c`, a definedness instance, or a
premise of the schemas `dvArityAll` and `domainsSchema`. -/
theorem mem_itemsSound {c : Semantics} {φ : KoreAML.P} (h : ΓsndC c φ) :
    (∃ it ∈ itemsSound c, it.pat = φ) ∨ (∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ∨
      KoreAML.dvArityAll φ ∨ domainsSchema c φ := by
  have hit : ∀ {p : String × List KoreAML.Item}, p ∈ partsSound c → ∀ it ∈ p.2, it.pat = φ →
      ∃ it ∈ itemsSound c, it.pat = φ := fun hp it hi he => ⟨it, List.mem_flatMap.mpr ⟨_, hp, hi⟩, he⟩
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · -- the signature
    rcases h with (⟨it, hi, rfl⟩ | ⟨x, rfl⟩) | h
    · exact .inl (hit (p := ("sig", sigItems c)) (by unfold partsSound; exact .head _) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
    · exact .inr (.inr (.inl h))
  · -- the constructors
    rcases h with ⟨it, hi, rfl⟩ | ⟨x, rfl⟩
    · exact .inl (hit (p := ("cons", consItemsK c)) (by unfold partsSound; exact .tail _ (.head _)) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
  · -- the domains
    by_cases hj : ∃ k ∈ c.allColls, φ = collNoJunk c k
    · obtain ⟨k, hk, rfl⟩ := hj
      refine .inl (hit (p := ("colls", collItems c))
        (by unfold partsSound; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (patItem s!"no-junk {c.sortName k.sort}" "Coll-NoJunk" (collNoJunk c k)) ?_ rfl)
      exact List.mem_flatMap.mpr ⟨k, hk, List.mem_cons_self⟩
    · exact .inr (.inr (.inr ⟨h, hj⟩))
  · -- the collections
    obtain ⟨k, hk, hφ⟩ := h
    refine .inl (hit (p := ("colls", collItems c))
      (by unfold partsSound; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (patItem s!"coll-axiom {c.sortName k.sort}" "Coll-Axiom" φ) ?_ rfl)
    exact List.mem_flatMap.mpr ⟨k, hk, List.mem_cons_of_mem _ (List.mem_map_of_mem hφ)⟩
  · -- the functions
    rcases h with ⟨it, hi, rfl⟩ | ⟨x, rfl⟩
    · exact .inl (hit (p := ("fns", fnItems c)) (by unfold partsSound; exact .tail _ (.tail _ (.head _))) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
  · -- the rules
    rcases h with ⟨it, hi, rfl⟩ | ⟨x, rfl⟩
    · exact .inl (hit (p := ("rules", ruleItems c))
        (by unfold partsSound; exact .tail _ (.tail _ (.tail _ (.head _)))) it hi rfl)
    · exact .inr (.inl ⟨x, rfl⟩)
  · -- the closure of Bool
    obtain ⟨h1, h2, rfl⟩ := h
    refine .inl (hit (p := ("cl", clItems c))
      (by unfold partsSound; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (patItem "bool-closed" "Bool-Closed" (boolClosed c)) ?_ rfl)
    simp [clItems, h1, h2]

/-- **Every premise of `Γc c ∪ Γstep c`** is an item of `items c`, a definedness instance, or a
premise of one of the three schemas: `mem_itemsSound` at `ΓsndC`, and the closure's item. -/
theorem mem_items {c : Semantics} {φ : KoreAML.P} (h : (Γc c ∪ Γstep c) φ) :
    (∃ it ∈ items c, it.pat = φ) ∨ (∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ∨
      KoreAML.dvArityAll φ ∨ domainsSchema c φ ∨ ΓFallback c φ := by
  rcases h with h | h
  · rcases sndC_or_fallback h with h | h
    · rcases mem_itemsSound h with ⟨it, hi, he⟩ | h | h | h
      · exact .inl ⟨it, by rw [items_eq]; exact List.mem_append_left _ hi, he⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · exact .inl ⟨stepClosureItem c, by rw [items_eq]; exact List.mem_append_right _ (List.mem_singleton_self _),
      h.symm⟩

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

/-! ## `renEq` keeps the set of symbols -/

section Syms

open TieAlpha

theorem mem_psyms_neg {a : KoreAML.P} {σ : KoreAML.Sym} : σ ∈ psyms (∼a) ↔ σ ∈ psyms a := by
  simp [psyms]

theorem mem_psyms_conj {a b : KoreAML.P} {σ : KoreAML.Sym} :
    σ ∈ psyms (a ⋀ b) ↔ σ ∈ psyms a ∨ σ ∈ psyms b := by
  simp [psyms]

/-- The symbols of a sorted disjunction are its operands' and its sort's. -/
theorem mem_psyms_orParts {p i φ ψ : KoreAML.P} (h : orParts p = some (i, φ, ψ)) {σ : KoreAML.Sym} :
    σ ∈ psyms p ↔ (σ ∈ psyms φ ∨ σ ∈ psyms ψ) ∨ σ ∈ psyms i := by
  rw [orParts_eq h]
  simp only [mem_psyms_conj, mem_psyms_neg]
  constructor
  · rintro (((h | h) | (h | h)) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
    · exact .inr h
    · exact .inr h
  · rintro ((h | h) | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr (.inl h))
    · exact .inr h

/-- A chain of one operand. -/
theorem singleChain {i p : KoreAML.P} {σ : KoreAML.Sym} :
    (σ ∈ psyms p → (∃ a ∈ [p], σ ∈ psyms a) ∨ σ ∈ psyms i) ∧ ((∃ a ∈ [p], σ ∈ psyms a) → σ ∈ psyms p) :=
  ⟨fun h => .inl ⟨p, List.mem_singleton_self p, h⟩, fun ⟨_, ha, h⟩ => List.mem_singleton.mp ha ▸ h⟩

/-- The symbols of a chain of disjunctions within `i` are its operands' and `i`'s; each operand's
are the chain's. -/
theorem mem_psyms_orChain (i : KoreAML.P) : ∀ (n : Nat) (p : KoreAML.P) (σ : KoreAML.Sym),
    (σ ∈ psyms p → (∃ a ∈ orChain i n p, σ ∈ psyms a) ∨ σ ∈ psyms i) ∧
      ((∃ a ∈ orChain i n p, σ ∈ psyms a) → σ ∈ psyms p)
  | 0, p, σ => singleChain
  | n + 1, p, σ => by
    unfold orChain
    split
    · rename_i i' φ ψ hp
      split
      · rename_i hi
        subst hi
        have ih := mem_psyms_orChain i' n ψ σ
        have hpm := mem_psyms_orParts hp (σ := σ)
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · intro h
          rcases hpm.mp h with (h | h) | h
          · exact .inl (.inl h)
          · rcases ih.1 h with h | h
            · exact .inl (.inr h)
            · exact .inr h
          · exact .inr h
        · rintro (h | h)
          · exact hpm.mpr (.inl (.inl h))
          · exact hpm.mpr (.inl (.inr (ih.2 h)))
      · exact singleChain
    · exact singleChain

/-- **`renEq` keeps the set of symbols**: patterns that agree up to the order of disjuncts and the
names of variables have the same symbols. -/
theorem renEq_psyms : ∀ (n : Nat) {ee : List (EVar × EVar)} {se : List (SVar × SVar)}
    {g t : KoreAML.P}, Rename.renEq n ee se g t = true → ∀ σ, σ ∈ psyms g ↔ σ ∈ psyms t
  | 0, _, _, _, _, h => by simp [Rename.renEq] at h
  | n + 1, ee, se, g, t, h => by
    unfold Rename.renEq at h
    split at h
    · rename_i i φ ψ j φ' ψ' hg ht
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
      obtain ⟨⟨hij, hgt⟩, htg⟩ := h
      have hi := renEq_psyms n hij
      intro σ
      have cg := mem_psyms_orChain i n g σ
      have ct := mem_psyms_orChain j n t σ
      have ig : σ ∈ psyms i → σ ∈ psyms g := fun h => (mem_psyms_orParts hg).mpr (.inr h)
      have jt : σ ∈ psyms j → σ ∈ psyms t := fun h => (mem_psyms_orParts ht).mpr (.inr h)
      constructor
      · intro h
        rcases cg.1 h with ⟨a, ha, hσ⟩ | h
        · obtain ⟨b, hb, hab⟩ := hgt a ha
          exact ct.2 ⟨b, hb, (renEq_psyms n hab σ).mp hσ⟩
        · exact jt ((hi σ).mp h)
      · intro h
        rcases ct.1 h with ⟨b, hb, hσ⟩ | h
        · obtain ⟨a, ha, hab⟩ := htg b hb
          exact cg.2 ⟨a, ha, (renEq_psyms n hab σ).mpr hσ⟩
        · exact ig ((hi σ).mpr h)
    · split at h
      · intro σ; simp [psyms]
      · intro σ; simp [psyms]
      · intro σ; exact Iff.rfl
      · simp only [decide_eq_true_eq] at h
        subst h
        intro σ; exact Iff.rfl
      · simp only [Bool.and_eq_true] at h
        intro σ
        simp only [psyms, List.mem_append, renEq_psyms n h.1 σ, renEq_psyms n h.2 σ]
      · simp only [Bool.and_eq_true] at h
        intro σ
        simp only [psyms, List.mem_append, renEq_psyms n h.1 σ, renEq_psyms n h.2 σ]
      · intro σ
        simp only [psyms]
        exact renEq_psyms n h σ
      · intro σ
        simp only [psyms]
        exact renEq_psyms n h σ
      · cases h

theorem renEqB_psyms {g t : KoreAML.P} (h : Rename.renEqB g t = true) (σ : KoreAML.Sym) :
    σ ∈ psyms g ↔ σ ∈ psyms t := by
  unfold Rename.renEqB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact renEq_psyms _ h σ
  · exact renEq_psyms _ h σ

end Syms

/-! ## The prefilter -/

/-- A number for a symbol; the mask keeps it modulo `maskWidth`. -/
def symCode : KoreAML.Sym → Nat
  | .symbol n => (hash n).toNat
  | .sort n => (hash n).toNat + 1
  | .dv l => (hash l).toNat + 2
  | .str l => (hash l).toNat + 3
  | .untranslated _ => 4
  | .defined => 5
  | .inh => 6
  | .sortSort => 7
  | .ceil => 8
  | .next => 9

def maskWidth : Nat := 256

/-- The bit of a symbol. -/
def symBit (σ : KoreAML.Sym) : Nat := 2 ^ (symCode σ % maskWidth)

/-- A mask of the set of symbols of a pattern: a function of that set alone (`symMask_eq`). -/
def symMask (φ : KoreAML.P) : Nat := (psymsAcc φ []).foldl (fun acc σ => acc ||| symBit σ) 0

theorem testBit_foldl_bit (i : Nat) : ∀ (l : List KoreAML.Sym) (acc : Nat),
    (l.foldl (fun acc σ => acc ||| symBit σ) acc).testBit i =
      (acc.testBit i || l.any fun σ => (symBit σ).testBit i)
  | [], acc => by simp
  | σ :: l, acc => by
    simp only [List.foldl_cons, List.any_cons]
    rw [testBit_foldl_bit i l, Nat.testBit_or, Bool.or_assoc]

theorem symMask_eq {g t : KoreAML.P} (h : ∀ σ, σ ∈ psyms g ↔ σ ∈ psyms t) : symMask g = symMask t := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [symMask, psymsAcc_eq, List.append_nil, testBit_foldl_bit]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨σ, hσ, e⟩ => ⟨σ, (h σ).mp hσ, e⟩, fun ⟨σ, hσ, e⟩ => ⟨σ, (h σ).mpr hσ, e⟩⟩

/-- A pattern keyed once: its mask and its free element and set variables in order of first
occurrence. -/
structure KP where
  pat : KoreAML.P
  mask : Nat
  fe : List EVar
  fs : List SVar

def kp (φ : KoreAML.P) : KP :=
  ⟨φ, symMask φ, (TieAlpha.freeOcc [] φ).eraseDups, (Rename.freeOccS [] φ).eraseDups⟩

/-- `renEqB` on keyed patterns, masks first. -/
def eqK (s q : KP) : Bool :=
  s.mask == q.mask &&
    (Rename.renEq TieAlpha.acFuel (s.fe.zip q.fe) (s.fs.zip q.fs) s.pat q.pat ||
      Rename.renEq TieAlpha.acFuel (s.fe.zip q.fe) [] s.pat q.pat)

/-- `renLeB` on keyed patterns. -/
def leK (s q : KP) : Bool :=
  Rename.renLe TieAlpha.acFuel (s.fe.zip q.fe) (s.fs.zip q.fs) s.pat q.pat

/-- Equality preserves the cached symbol mask, including for arbitrary keyed patterns. -/
def key (s : KP) : Nat := s.mask

theorem key_eq_of_eqK {s q : KP} (h : eqK s q = true) : key s = key q := by
  simp only [eqK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- One source in its original position, with the ordered equality candidates for each mask.
Inclusion can drop either conjunct, so its search still needs the full source. -/
structure IndexedGroup where
  source : String
  sentences : List KP
  byMask : Std.HashMap Nat (List KP)

/-- The original groups for written-premise checks and their family-1 search index. -/
structure TieIndex where
  groups : List (String × List KP)
  sources : List IndexedGroup

/-- Index the equality candidates independently for each occurrence of a source group. -/
def index (G : List (String × List KP)) : TieIndex :=
  ⟨G, G.map fun g => ⟨g.1, g.2, buckets key g.2⟩⟩

/-- Reuse the buckets of a single group when a diagnostic restricts its sources. -/
def TieIndex.groupAt (I : TieIndex) (n : Nat) : TieIndex :=
  ⟨I.groups[n]?.toList, I.sources[n]?.toList⟩

theorem index_groupAt (G : List (String × List KP)) (n : Nat) :
    (index G).groupAt n = index G[n]?.toList := by
  simp only [TieIndex.groupAt, index, List.getElem?_map]
  cases G[n]? <;> rfl

theorem eqK_kp (ψ φ : KoreAML.P) : eqK (kp ψ) (kp φ) = Rename.renEqB ψ φ := by
  have e : eqK (kp ψ) (kp φ) = (symMask ψ == symMask φ && Rename.renEqB ψ φ) := rfl
  rw [e]
  cases h : Rename.renEqB ψ φ
  · simp
  · simp [symMask_eq (renEqB_psyms h)]

theorem leK_kp (ψ φ : KoreAML.P) : leK (kp ψ) (kp φ) = Rename.renLeB ψ φ := rfl

/-- Sentences by source, keyed. -/
def kgroups (G : List (String × List KoreAML.Item)) : List (String × List KP) :=
  G.map fun g => (g.1, g.2.map fun it => kp it.pat)

/-- **Family 1 on keyed sentences**: the `renEqB` pass over every source (masks first), then the
`renLeB` pass. -/
def certifyG (G : List (String × List KP)) (q : KP) : Bool :=
  G.any (fun g => g.2.any fun s => eqK s q) || G.any (fun g => g.2.any fun s => leK s q)

/-- **The prefilter is exact**: the keyed check is `certify1` over the sentences of every source. -/
theorem certifyG_kgroups (G : List (String × List KoreAML.Item)) (φ : KoreAML.P) :
    certifyG (kgroups G) (kp φ) = certify1 (G.flatMap (·.2)) φ := by
  apply Bool.eq_iff_iff.mpr
  simp only [certifyG, kgroups, certify1, List.any_map, Function.comp_def, eqK_kp, leK_kp,
    Bool.or_eq_true, List.any_eq_true, List.mem_flatMap]
  constructor
  · rintro (⟨g, hg, ψ, hψ, h⟩ | ⟨g, hg, ψ, hψ, h⟩)
    · exact ⟨ψ, ⟨g, hg, hψ⟩, .inl h⟩
    · exact ⟨ψ, ⟨g, hg, hψ⟩, .inr h⟩
  · rintro ⟨ψ, ⟨g, hg, hψ⟩, h | h⟩
    · exact .inl ⟨g, hg, ψ, hψ, h⟩
    · exact .inr ⟨g, hg, ψ, hψ, h⟩

/-- Which checker certified an item. -/
inductive Checker where
  | renEq
  | renLe
  | consEntailed
  | collAxEntailed
  | iteArity
  | functionInstArity
  | owiseEntailed
  | rhsEntailed
  | ruleEntailed
  | closureEntailed
  | closureMatched
  deriving Repr, DecidableEq

def Checker.name : Checker → String
  | .renEq => "renEq"
  | .renLe => "renLe"
  | .consEntailed => "consEntailed"
  | .collAxEntailed => "collAxEntailed"
  | .iteArity => "iteArity"
  | .functionInstArity => "functionInstArity"
  | .rhsEntailed => "rhsEntailed"
  | .ruleEntailed => "ruleEntailed"
  | .owiseEntailed => "owiseEntailed"
  | .closureEntailed => "closureEntailed"
  | .closureMatched => "closureMatched"

/-- The first source, in order, with a sentence that certifies `q`, and the checker (`renEq`
preferred within a source). With the written sentences first, a reading is named only where no
sentence before it certifies the item. -/
def witness (G : List (String × List KP)) (q : KP) : Option (String × Checker) :=
  G.findSome? fun g =>
    if g.2.any (fun s => eqK s q) then some (g.1, .renEq)
    else if g.2.any (fun s => leK s q) then some (g.1, .renLe) else none

/-- A witness exists exactly where the keyed check certifies. -/
theorem witness_isSome : ∀ (G : List (String × List KP)) (q : KP),
    (witness G q).isSome = certifyG G q
  | [], _ => rfl
  | g :: G, q => by
    have ih := witness_isSome G q
    simp only [witness, certifyG, List.findSome?_cons, List.any_cons] at ih ⊢
    by_cases h1 : g.2.any (fun s => eqK s q) = true
    · simp [h1]
    · by_cases h2 : g.2.any (fun s => leK s q) = true
      · simp [h1, h2]
      · simp only [Bool.not_eq_true] at h1 h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact ih

/-- Run the original equality test on the query's ordered candidates. -/
def IndexedGroup.anyEq (g : IndexedGroup) (q : KP) : Bool :=
  (g.byMask.getD (key q) []).any (eqK · q)

private theorem anyEq_eq (name : String) (xs : List KP) (q : KP) :
    (IndexedGroup.mk name xs (buckets key xs)).anyEq q = xs.any (eqK · q) := by
  rw [IndexedGroup.anyEq, bucket_eq_filter]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨x, ⟨hx, _⟩, h⟩ => ⟨x, hx, h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, ⟨hx, key_eq_of_eqK h⟩, h⟩⟩

/-- Family 1 with a mask lookup in each source's equality pass. -/
def certifyGIdx (I : TieIndex) (q : KP) : Bool :=
  I.sources.any (·.anyEq q) || I.sources.any (fun g => g.sentences.any (leK · q))

theorem certifyGIdx_eq (G : List (String × List KP)) (q : KP) :
    certifyGIdx (index G) q = certifyG G q := by
  simp only [certifyGIdx, index, certifyG, List.any_map, Function.comp_def, anyEq_eq]

/-- First witness, keeping source priority and the equality-before-inclusion choice per source. -/
def witnessIdx (I : TieIndex) (q : KP) : Option (String × Checker) :=
  I.sources.findSome? fun g =>
    if g.anyEq q then some (g.source, .renEq)
    else if g.sentences.any (leK · q) then some (g.source, .renLe) else none

theorem witnessIdx_eq (G : List (String × List KP)) (q : KP) :
    witnessIdx (index G) q = witness G q := by
  simp only [witnessIdx, index, witness, List.findSome?_map, Function.comp_def, anyEq_eq]

/-! ## The constructor items entailed by several sentences (`consEntailed`)

A text states a generator's functionality, injectivity and distinctness, and the coherence of its
injections, in KORE's sorted forms, whose images are no renaming of Γ's items (`funItem`,
`injItem`, `distItem`, `cohItem`). ConsEntail.lean proves, generically over texts, that each item
is entailed by a finite list of premise patterns: the image of the ruled sentence and the
signature's sentences it is read with (`funPremises`, `injPremises`, `distPremises`,
`cohPremises`). The checker below certifies an item when it is the item of some generator datum
(`ConsDatum`) and family 1 certifies each of that datum's premises from the text's sentences.
Its soundness reads only the pattern equality and the entailment, never how the data are
enumerated (`consData`): a datum that matches no item, or a premise the text does not state, loses
certification, never soundness. -/

/-- A generator datum: the item of Γ it names, with the premises that entail it. Dist reads the
no-confusion image in either order (`swap`). `noJunkSeq` is K's no-junk item, read from the one-step coverage
sentence of t396's constructors-for-sort reading, and `boolClosed` Bool's closure (`bool-closed`, at the
sort named `N`), read from t405 D's sentence `\or{N}(\dv{N}("true"), \dv{N}("false"))`
(ClosedEntail.lean). `collNoJunk` is a collection sort's no-junk item, read from the least fixed
point kk:t34-collection-values `[ruling.kore]` (2)(a) states at it (CollEntail.lean). -/
inductive ConsDatum where
  | fn (N : String) (g : KoreAML.Gen)
  | inj (N : String) (g : KoreAML.Gen)
  | dist (N : String) (g g' : KoreAML.Gen) (swap : Bool)
  | injUnc (N : String) (g : KoreAML.Gen) (covs : List (List String))
  | funUnc (N : String) (g : KoreAML.Gen) (covs : List (List String))
  | distUnc (N : String) (g g' : KoreAML.Gen) (ug ug' : Option (List (List String))) (swap : Bool)
  | ruleCut (d : ConsEntail.RuleCut)
  | unaryOverload (A B f g : String) (hne : A ≠ B)
  | singletonDist (A B f g z : String)
  | rightOverlap (N A B : String) (lbs outer : List String)
  | overlap (N A B : String) (lbs branches : List String) (swap : Bool)
  | viaPath (A N : String) (via : List String) (goal : ConsDatum)
  | composedFun (A B C : String)
  | coh (A B C : String)
  | noJunkSeq
  | boolClosed (N : String)
  | collNoJunk (map : Bool) (S K V u e cc : String)

def ConsDatum.item : ConsDatum → KoreAML.Item
  | .fn N g => KoreAML.Cons.funItem N g
  | .inj N g => KoreAML.Cons.injItem N g
  | .dist N g g' _ => KoreAML.Cons.distItem N g g'
  | .injUnc N g covs => KoreAML.Cons.injUncItem N g covs
  | .funUnc N g covs => KoreAML.Cons.funUncItem N g covs
  | .distUnc N g g' ug ug' _ => KoreAML.Cons.distUncItem N g g' ug ug'
  | .ruleCut d => d.item
  | .unaryOverload A B f g _ => KoreAML.Cons.ovlEqItem (ConsEntail.endoSig B f) (ConsEntail.endoSig A g)
  | .singletonDist A B f _ _ =>
    KoreAML.Cons.distUncItem B (.ctor (ConsEntail.endoSig B f)) (.inj A) (some [[A]]) none
  | .rightOverlap N A B lbs _ => distLbItem N A B lbs
  | .overlap N A B lbs _ _ => distLbItem N A B lbs
  | .viaPath _ _ _ goal => goal.item
  | .composedFun A _ C => KoreAML.Cons.funItem C (.inj A)
  | .coh A B C => KoreAML.Cons.cohItem A B C
  | .noJunkSeq => ClosedEntail.seqNoJunkItem
  | .boolClosed N => patItem "bool-closed" "Bool-Closed" (ClosedEntail.boolClosedPat N)
  | .collNoJunk map S K V u e cc =>
    patItem s!"no-junk {S}" "Coll-NoJunk" (CollEntail.noJunkPat map S K V u e cc)

def ConsDatum.premises : ConsDatum → List KoreAML.P
  | .fn N g => ConsEntail.funPremises N g
  | .inj N g => ConsEntail.injPremises N g
  | .dist N g g' swap => ConsEntail.distPremises N g g' swap
  | .injUnc N g _ => ConsEntail.injPremises N g
  | .funUnc N g _ => ConsEntail.funPremises N g
  | .distUnc N g g' _ _ swap => ConsEntail.distPremises N g g' swap
  | .ruleCut d => [d.premise]
  | .unaryOverload A B f g _ => ConsEntail.unaryOverloadPremises A B f g
  | .singletonDist A B f g z => ConsEntail.singletonDistPremises A B f g z
  | .rightOverlap N A B lbs outer => ConsEntail.rightOverlapPremises N A B lbs outer
  | .overlap N A B lbs branches swap => ConsEntail.overlapPremises N A B lbs branches swap
  | .viaPath A N via goal =>
    [KoreAML.ceilDefItem.pat, ConsEntail.sortConstPat N] ++ ConsEntail.pathPremises A N via ++
      goal.premises.filter (· != ConsEntail.funPrem N (.inj A))
  | .composedFun A B C => ConsEntail.composedFunPremises A B C
  | .coh A B C => ConsEntail.cohPremises A B C
  | .noJunkSeq => [ClosedEntail.seqNoJunkPrem]
  | .boolClosed N => [ClosedEntail.boolOrPrem N]
  | .collNoJunk map S K V u e cc => [CollEntail.muPrem map S K V u e cc]

/-- **A datum's premises entail its item**, in every model of definedness. -/
theorem ConsDatum.entailed {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : KoreAML.DefOK I) : ∀ d : ConsDatum, (∀ φ ∈ d.premises, I ⊧ᴵ φ) → I ⊧ᴵ d.item.pat
  | .fn _ _, h => ConsEntail.funItem_entailed hD h
  | .inj _ _, h => ConsEntail.injItem_entailed hD h
  | .dist _ _ _ _, h => ConsEntail.distItem_entailed hD h
  | .injUnc _ _ covs, h => ConsEntail.injUnc_entailed hD covs h
  | .funUnc _ _ covs, h => ConsEntail.funUnc_entailed hD covs h
  | .distUnc _ _ _ ug ug' _, h => ConsEntail.distUnc_entailed hD ug ug' h
  | .ruleCut d, h => d.ruleCut_entailed hD (h _ (List.mem_singleton_self _))
  | .unaryOverload _ _ _ _ hne, h => ConsEntail.unaryOverload_entailed hD hne h
  | .singletonDist .., h => ConsEntail.singletonDist_entailed hD h
  | .rightOverlap .., h => ConsEntail.rightOverlap_entailed hD h
  | .overlap .., h => ConsEntail.overlap_entailed hD h
  | .viaPath A N via goal, h => by
    apply ConsDatum.entailed hD goal
    intro p hp
    by_cases he : p = ConsEntail.funPrem N (.inj A)
    · subst p
      exact ConsEntail.pathFunPrem_entailed hD
        (h _ (List.mem_append_left _ (List.mem_append_left _ (.head _))))
        (h _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))))
        (fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp)))
    · exact h p (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa using he⟩))
  | .composedFun _ _ _, h => ConsEntail.composedFun_entailed hD h
  | .coh _ _ _, h => ConsEntail.cohItem_entailed hD h
  | .noJunkSeq, h => ClosedEntail.seqNoJunk_of_ctorsForSort hD (h _ (List.mem_singleton_self _))
  | .boolClosed _, h => ClosedEntail.boolClosed_entailed hD (h _ (List.mem_singleton_self _))
  | .collNoJunk .., h => CollEntail.noJunk_entailed hD (h _ (List.mem_singleton_self _))

/-- Find intermediate sorts on a simple declared path. This supplies candidates only;
every edge's one-value sentence and every triangle are checked in the text's groups. -/
private def intermediateSorts (succ : NatMap (List Nat)) (dest : Srt) :
    Nat → Srt → List Srt → Option (List Srt)
  | 0, _, _ => none
  | fuel + 1, a, visited =>
    let next := NatMap.succs succ a
    if next.contains dest then some [] else next.findSome? fun b =>
      if visited.contains b then none
      else (intermediateSorts succ dest fuel b (b :: visited)).map (b :: ·)

/-- Unary overloads whose argument and result are lifted along the same edge. -/
private def endoOverloads (c : Semantics) : List (Srt × Srt × String × String) :=
  c.ovls.flatMap fun o => (c.ovlOver o).filterMap fun k =>
    if o.sig.args == [o.sig.result] && k.args == [k.result] && k.result != o.sig.result then
      some (k.result, o.sig.result, c.symName o.sig.name, c.symName k.name)
    else none

/-- The generator data of `c`, as `consItemsK` enumerates its constructor items: per constructor
sort, Fun, Inj and Dist (both orders) of its generators that are no open generator, then the
coherence triangles of every chain of `subsorts`, K's no-junk item, Bool's closure, and the no-junk
item of each collection sort (`collItems`' label and `CollEntail.collNoJunk_eq`'s names). -/
def consData (c : Semantics) : List ConsDatum :=
  let n := c.sortName
  let covs : Gen → Option (List (List String)) := fun
    | .ctor sig => if c.isOvl sig.name then
        (c.lookupOvl sig.name).map fun o => (c.ovlOver o).map fun k => k.args.map n
      else none
    | .inj _ => none
  let perSort := (consSorts c).flatMap fun N =>
    let fr := (c.gens N).filter (!c.isOpenGen ·)
    let ks := fr.map (Gen.toK c)
    let genPairs := pairs fr
    let guardedUnary := (fr.filter c.fnOvl).flatMap fun g =>
      let k := Gen.toK c g
      let covers := (covs g).getD [];
      [ConsDatum.funUnc (n N) k covers, .injUnc (n N) k covers]
    let guardedDist := genPairs.flatMap fun (g, g') =>
      if c.distGuarded g g' then [false, true].map fun swap =>
        ConsDatum.distUnc (n N) (Gen.toK c g) (Gen.toK c g') (covs g) (covs g') swap
      else []
    let overlaps := genPairs.filterMap fun
      | (.inj a, .inj b) => Id.run do
        if c.le a b || c.le b a then return none
        let lbs := c.lowerBounds a b
        if lbs.isEmpty then return none
        return some (.overlap (n N) (n a) (n b) (lbs.map n) [] false)
      | _ => none
    guardedUnary ++ guardedDist ++ overlaps ++ ks.map (.fn (n N)) ++ ks.map (.inj (n N)) ++
      (pairs ks).flatMap fun (g, g') => [.dist (n N) g g' false, .dist (n N) g g' true]
  let triangles := c.subsorts.flatMap fun (a, b) =>
    (c.subsorts.filter (·.1 == b)).map fun (_, e) => (n a, n b, n e)
  let colls := c.allColls.map fun k => ConsDatum.collNoJunk (CollEntail.kindHasVal k.kind) (n k.sort)
    (n k.key) (n (valSort k)) (c.symName k.unit) (c.symName k.elem) (c.symName k.concat)
  let composed := triangles.map fun (a, b, e) => ConsDatum.composedFun a b e
  let coh := triangles.map fun (a, b, e) => ConsDatum.coh a b e
  let edges := c.userSubsorts ++ c.lib.subsorts
  let succ := NatMap.group edges
  let paths : Std.HashMap (String × String) (List String) := c.declaredClosure.foldl (fun m (a, b) =>
    if (NatMap.succs succ a).contains b then m else
      match intermediateSorts succ b edges.length a [a] with
      | some via => m.insert (n a, n b) (via.map n)
      | none => m) {}
  let withPath := perSort.filterMap fun d =>
    match d with
    | .fn N (.inj A) | .inj N (.inj A) | .dist N (.inj A) _ _ =>
      (paths.get? (A, N)).map fun via => ConsDatum.viaPath A N via d
    | _ => none
  let endos := endoOverloads c
  let overloadEqs := endos.filterMap fun (a, b, f, g) =>
    if h : n a = n b then none else some (ConsDatum.unaryOverload (n a) (n b) f g h)
  let singletonDists := endos.flatMap fun (a, b, f, g) =>
    (c.ctorSigs.filter fun k => k.result == a && k.args.isEmpty).map fun k =>
      ConsDatum.singletonDist (n a) (n b) f g (c.symName k.name)
  let ruleCuts := c.rules.filterMap fun r =>
    if r.pre.isTop then none
    else (ConsEntail.RuleCut.ofRule? (Faithful.prioRuleK c r)).map ConsDatum.ruleCut
  ruleCuts ++ overloadEqs ++ singletonDists ++ withPath ++ composed ++ perSort ++ coh ++ [.noJunkSeq, .boolClosed (n Srt.bool)] ++ colls

/-- The data by their item's label, a lookup only: soundness reads none of it. -/
abbrev ConsIndex := Std.HashMap String (List ConsDatum)

def consIndex (c : Semantics) : ConsIndex :=
  (consData c).foldl (fun m d => m.insert d.item.label (d :: m.getD d.item.label [])) {}

/-- The source that certifies each premise of `d` (`witness`), if each has one. -/
def premiseSources (G : List (String × List KP)) (d : ConsDatum) : Option (List String) :=
  let ws := d.premises.map fun φ => witness G (kp φ)
  if ws.all (·.isSome) then some (ws.filterMap (·.map (·.1))).eraseDups else none

/-- The same premise labels and order, with family 1 sharing the text's index. -/
def premiseSourcesIdx (I : TieIndex) (d : ConsDatum) : Option (List String) :=
  let ws := d.premises.map fun φ => witnessIdx I (kp φ)
  if ws.all (·.isSome) then some (ws.filterMap (·.map (·.1))).eraseDups else none

theorem premiseSourcesIdx_eq (G : List (String × List KP)) (d : ConsDatum) :
    premiseSourcesIdx (index G) d = premiseSources G d := by
  simp only [premiseSourcesIdx, premiseSources, witnessIdx_eq]

/-- Read every injection disjunct, in order, up to the written sorted bottom.
An unrecognized disjunct rejects the whole sentence. -/
private partial def injectionDisjuncts? (A : String) (p : KoreAML.P) : Option (List String) := do
  let upper := KoreAML.Cons.sortP A
  if p == KoreAML.sBot upper then return []
  let (s, branch, rest) ← KoreAML.Print.asSOr? p
  guard (s == upper)
  let (v, .symbol (.sort name), body) ← KoreAML.Print.asSExists? branch | none
  let D := (name.drop 4).toString
  guard (name == "Sort" ++ D && body == ConsEntail.injAp D A (.evar v))
  return D :: (← injectionDisjuncts? A rest)

/-- Extract the sources from the closed, written coverage of A. Candidate generation alone
does not certify it: the entire reconstructed coverage remains a checked premise. -/
private def writtenCoverage? (A : String) (p : KoreAML.P) : Option (List String) := do
  let (guards, eqn) ← KoreAML.Print.asImp? p
  guard (guards == KoreAML.conjList [])
  let (lhs, rhs) ← KoreAML.Print.asEqual? eqn
  guard (rhs == KoreAML.inhOf (KoreAML.Cons.sortP A))
  injectionDisjuncts? A lhs

/-- Check the unconditional sentence itself in the kept written group. A reading's
one-value or no-confusion convention alone does not activate a written premise. -/
private def hasWritten (G : List (String × List KP)) (p : KoreAML.P) : Bool :=
  let q := kp p
  ((G.lookup "spec").getD []).any (eqK · q)

private def consCandidates (G : List (String × List KP)) (X : ConsIndex) (label : String) :
    List ConsDatum :=
  (X.getD label []).flatMap fun
    | .overlap N A B lbs _ _ =>
      ((G.lookup "spec").getD []).flatMap fun s =>
        match writtenCoverage? A s.pat with
        | some ds => [.overlap N A B lbs ds false, .overlap N A B lbs ds true]
        | none => (writtenCoverage? B s.pat).toList.map (.rightOverlap N A B lbs ·)
    | d@(.unaryOverload A B f g _) =>
      if (G.lookup Spec.ConvReading.overloadDistinct.key).isNone &&
          hasWritten G (ConsEntail.unaryOverloadPrem A B f g) then [d] else []
    | d@(.singletonDist A B f g _) =>
      let changed := G.any fun (key, _) => [Spec.ConvReading.overloadEqual.key,
        Spec.ConvReading.overloadEqualCoveredOnly.key, Spec.ConvReading.overloadDistinct.key].contains key
      if !changed && hasWritten G (ConsEntail.unaryOverloadPrem A B f g) &&
          hasWritten G (ConsEntail.injPrem B (.ctor (ConsEntail.endoSig B f))) then [d] else []
    | d@(.injUnc N g _) => if hasWritten G (ConsEntail.injPrem N g) then [d] else []
    | d@(.funUnc N g _) => if hasWritten G (ConsEntail.funPrem N g) then [d] else []
    | d@(.distUnc N g g' _ _ swap) =>
      -- Both equal readings restrict or drop the written unconditional no-confusion.
      let restricted := G.any fun (key, _) => key == Spec.ConvReading.overloadEqual.key ||
        key == Spec.ConvReading.overloadEqualCoveredOnly.key
      let p := if swap then ConsEntail.distPrem N g' g else ConsEntail.distPrem N g g'
      if !restricted && hasWritten G p then [d] else []
    | d => [d]

private def consWitnessWith (premises : ConsDatum → Option (List String)) (G : List (String × List KP)) (X : ConsIndex) (it : KoreAML.Item) : Option String :=
  (consCandidates G X it.label).findSome? fun d =>
    if d.item.pat == it.pat then (premises d).map ("+".intercalate ·) else none

/-- The sources an item's datum reads, joined by `+`: a datum of `X` whose item is `it`, and whose
premises family 1 all certifies. -/
def consWitness (G : List (String × List KP)) (X : ConsIndex) (it : KoreAML.Item) : Option String :=
  consWitnessWith (premiseSources G) G X it

/-- Constructor witnesses with indexed premise searches. -/
def consWitnessIdx (I : TieIndex) (X : ConsIndex) (it : KoreAML.Item) : Option String :=
  consWitnessWith (premiseSourcesIdx I) I.groups X it

theorem consWitnessIdx_eq (G : List (String × List KP)) (X : ConsIndex) (it : KoreAML.Item) :
    consWitnessIdx (index G) X it = consWitness G X it := by
  rw [consWitnessIdx, funext (premiseSourcesIdx_eq G)]
  rfl

/-- **The constructor items' checker**: `it` is the item of a datum of `X` whose premises family 1
all certifies. -/
def consEntailed (G : List (String × List KP)) (X : ConsIndex) (it : KoreAML.Item) : Bool :=
  (consWitness G X it).isSome

/-- **`consEntailed` is sound**: where family 1 is sound on `G`, in every model of definedness. -/
theorem consEntailed_sound {G : List (String × List KP)} {X : ConsIndex} {it : KoreAML.Item}
    (h : consEntailed G X it = true) {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hD : KoreAML.DefOK I) (hG : ∀ φ, certifyG G (kp φ) = true → I ⊧ᴵ φ) : I ⊧ᴵ it.pat := by
  unfold consEntailed consWitness at h
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some hs
  by_cases he : (d.item.pat == it.pat) = true
  · simp only [he, ↓reduceIte] at hd
    obtain ⟨ss, hss, -⟩ := Option.map_eq_some_iff.mp hd
    unfold premiseSources at hss
    by_cases hall : ((d.premises.map fun φ => witness G (kp φ)).all (·.isSome)) = true
    · rw [← beq_iff_eq.mp he]
      refine ConsDatum.entailed hD d fun φ hφ => hG φ ?_
      rw [← witness_isSome]
      exact List.all_eq_true.mp hall _ (List.mem_map_of_mem hφ)
    · simp only [hall, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hss
  · simp only [he, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hd

/-! ## The collections' axiom items entailed by t34's sentences (`collAxEntailed`)

Γ's axioms of a collection sort (`Faithful.collAxioms`) are facts about finite sequences, sets and
maps. The text states kk:t34-collection-values `[ruling.kore]` (2)(c), an infinite schema, at each
of its collections (`Spec.collDistinctSentences`, in `Spec.specFull`), which family 1 cannot read.
CollAxEntail.lean proves, generically over texts, that an item is entailed by that schema with
finite premises. The checker certifies an item when it is the item of a collection datum whose
gate holds at the text (the collection is one of `Spec.collAts k`) and whose premises family 1
certifies. Its soundness reads the pattern equality, the gate and the entailment only. -/

/-- The data of `c`'s collections: one per item kind of each list, set and map, at its names. -/
def collAxData (c : Semantics) : List CollAxEntail.CollAxDatum :=
  c.allColls.flatMap fun k =>
    let d (dom : String) : List CollAxEntail.CollAxDatum :=
      CollAxEntail.CollAxKind.all.map fun kd =>
        ⟨kd, dom, c.sortName k.sort, c.symName k.unit, c.symName k.elem, c.symName k.concat⟩
    match k.kind with
    | .list => d "LIST.List"
    | .set => d "SET.Set"
    | .map => d "MAP.Map"
    | .rangeMap => []

private def collAxWitnessWith (find : KP → Option (String × Checker)) (k : Kore.Definition) (c : Semantics)
    (it : KoreAML.Item) : Option String :=
  if it.rule != "Coll-Axiom" then none else
    (collAxData c).findSome? fun d =>
      if d.item == it.pat && d.gate k then
        if (d.premises.map fun φ => find (kp φ)).all (·.isSome) then
          some ("+".intercalate
            ((d.premises.filterMap fun φ => (find (kp φ)).map (·.1)) ++ ["spec"]).eraseDups)
        else none
      else none

/-- The sources a collection axiom item's datum reads, joined by `+`: its premises', and `spec`
for the schema. Only an item of the rule `Coll-Axiom` is looked up. -/
def collAxWitness (G : List (String × List KP)) (k : Kore.Definition) (c : Semantics)
    (it : KoreAML.Item) : Option String :=
  collAxWitnessWith (witness G) k c it

/-- Collection witnesses with the same indexed search for their premises. -/
def collAxWitnessIdx (I : TieIndex) (k : Kore.Definition) (c : Semantics)
    (it : KoreAML.Item) : Option String :=
  collAxWitnessWith (witnessIdx I) k c it

theorem collAxWitnessIdx_eq (G : List (String × List KP)) (k : Kore.Definition) (c : Semantics)
    (it : KoreAML.Item) : collAxWitnessIdx (index G) k c it = collAxWitness G k c it := by
  rw [collAxWitnessIdx, funext (witnessIdx_eq G)]
  rfl

/-- **The collection axiom items' checker.** -/
def collAxEntailed (G : List (String × List KP)) (k : Kore.Definition) (c : Semantics)
    (it : KoreAML.Item) : Bool :=
  (collAxWitness G k c it).isSome

/-- **`collAxEntailed` is sound**: where family 1 is sound on `G`, in every model of definedness
and of the text's theory `Spec.specFull k`. -/
theorem collAxEntailed_sound {G : List (String × List KP)} {k : Kore.Definition} {c : Semantics}
    {it : KoreAML.Item} (h : collAxEntailed G k c it = true) {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (hD : KoreAML.DefOK I) (hI : I ⊧ᴵP Spec.specFull k)
    (hG : ∀ φ, certifyG G (kp φ) = true → I ⊧ᴵ φ) : I ⊧ᴵ it.pat := by
  unfold collAxEntailed collAxWitness collAxWitnessWith at h
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  split at hs
  · cases hs
  · obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some hs
    by_cases he : (d.item == it.pat && d.gate k) = true
    · simp only [he, ↓reduceIte] at hd
      by_cases hall : ((d.premises.map fun φ => witness G (kp φ)).all (·.isSome)) = true
      · rw [Bool.and_eq_true] at he
        rw [← beq_iff_eq.mp he.1]
        refine CollAxEntail.CollAxDatum.entailed hD hI he.2 fun φ hφ => hG φ ?_
        rw [← witness_isSome]
        exact List.all_eq_true.mp hall _ (List.mem_map_of_mem hφ)
      · simp only [hall, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hd
    · simp only [he, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hd

/-- The source certifying the priority restriction under the selected readings. -/
def competingWitnessWith (find : KP → Option (String × Checker)) (k : Kore.Definition)
    (it : KoreAML.Item) : Option String :=
  (RuleEntail.competingPremises k it).findSome? fun p =>
    (find (kp p)).map fun (source, _) => if source == "conv" then source else "conv+" ++ source

/-- A definition's function or unimplemented parameter at concrete sort arguments.
The instantiated arity must match the written declaration at sorts declared by the text.
This certifies only the arity. The function's equations have their own witnesses. -/
def functionInstArity (k : Kore.Definition) (c : Semantics) (it : KoreAML.Item) : Bool :=
  let atInstance := fun (s : CtorSig) =>
    (instDecode? (c.symName s.name)).isSome && (symArityItem c s).pat == it.pat
  it.rule == "G-arity" &&
    (c.fns.any (fun f => atInstance f.sig) ||
      c.params.any (fun p => p.impl.isNone && atInstance p.sig)) &&
    KoreAML.instItem k it

/-- The written signature entails each certified instance at its declared argument and result sorts. -/
theorem functionInstArity_sound {k : Kore.Definition} {c : Semantics} {it : KoreAML.Item}
    (h : functionInstArity k c it = true) :
    KoreAML.itemsPremises (KoreAML.Theory.ofDefinition k).signature ⊧ it.pat :=
  KoreAML.instItem_sound (Bool.and_eq_true_iff.mp h).2

private def witnessItemWith (find : KP → Option (String × Checker))
    (ctor coll : KoreAML.Item → Option String) (k : Kore.Definition) (c : Semantics)
    (it : KoreAML.Item) : Option (String × Checker) :=
  match find (kp it.pat) with
  | some w => some w
  | none =>
    match ctor it with
    | some s => some (s, .consEntailed)
    | none => if iteArity k c it then some ("KEQUAL.ite", .iteArity)
      else if functionInstArity k c it then some ("spec", .functionInstArity)
      else if owiseEntailed k it then
        some ((if OwiseEntail.vacuousEquation it then "spec" else "conv"), .owiseEntailed)
      else if rhsEntailed k it then some ("conv", .rhsEntailed)
      else if ruleEntailed k it then some ("conv", .ruleEntailed)
      else if InfinityLiteral.ruleMatch k it then some ("conv+spec", .ruleEntailed)
      else match competingWitnessWith find k it with
        | some source => some (source, .ruleEntailed)
        | none => (coll it).map (·, .collAxEntailed)

/-- The original item search, for comparison with the indexed result. -/
def witnessItemScan (G : List (String × List KP)) (X : ConsIndex) (k : Kore.Definition) (c : Semantics) :=
  witnessItemWith (witness G) (consWitness G X) (collAxWitness G k c) k c

/-- The item search with all family-1 queries sharing one source index. -/
def witnessItemIdx (I : TieIndex) (X : ConsIndex) (k : Kore.Definition) (c : Semantics) :=
  witnessItemWith (witnessIdx I) (consWitnessIdx I X) (collAxWitnessIdx I k c) k c

theorem witnessItemIdx_eq (G : List (String × List KP)) (X : ConsIndex) (k : Kore.Definition)
    (c : Semantics) : witnessItemIdx (index G) X k c = witnessItemScan G X k c := by
  rw [witnessItemIdx, funext (witnessIdx_eq G), funext (consWitnessIdx_eq G X),
    funext (collAxWitnessIdx_eq G k c)]
  rfl

/-- An item's witness: family 1's (`witness`), else `consEntailed`'s, with the sources its
premises read, else an instantiated arity, an entailed equation or rewrite, or the collection axioms. -/
def witnessItem (G : List (String × List KP)) (X : ConsIndex) (k : Kore.Definition) (c : Semantics) :=
  witnessItemIdx (index G) X k c

/-- An item's witness exists exactly where one of its checkers certifies it. -/
theorem witnessItem_isSome (G : List (String × List KP)) (X : ConsIndex) (k : Kore.Definition)
    (c : Semantics) (it : KoreAML.Item) :
    (witnessItem G X k c it).isSome =
      (certifyG G (kp it.pat) || consEntailed G X it || collAxEntailed G k c it || iteArity k c it ||
       functionInstArity k c it || owiseEntailed k it || rhsEntailed k it || ruleEntailed k it ||
       InfinityLiteral.ruleMatch k it ||
       (competingWitnessWith (witness G) k it).isSome) := by
  rw [← witness_isSome]
  rw [witnessItem, witnessItemIdx_eq]
  unfold witnessItemScan witnessItemWith consEntailed collAxEntailed
  cases witness G (kp it.pat) <;> simp
  cases consWitness G X it <;> simp
  cases iteArity k c it <;> simp
  cases functionInstArity k c it <;> simp
  cases owiseEntailed k it <;> simp
  cases rhsEntailed k it <;> simp
  cases ruleEntailed k it <;> simp
  cases InfinityLiteral.ruleMatch k it <;> simp
  cases competingWitnessWith (witness G) k it <;> simp

/-! ## The text's theory -/

theorem readingsFull_of_reading {k : Kore.Definition} {Rs : List Spec.ReadingId}
    {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId} {R : Spec.ReadingId}
    (hR : R ∈ Spec.liveReadings Rs) {ψ : KoreAML.Item} (h : ψ ∈ Spec.readings k R) : Spec.readingsFull k Rs Cs Hs ψ.pat :=
  Or.inl (Or.inl ⟨R, hR, Or.inl (Or.inl ⟨ψ, h, rfl⟩)⟩)

theorem readingsFull_of_conv {k : Kore.Definition} {Rs : List Spec.ReadingId}
    {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId} {C : Spec.ConvReading} (hC : C ∈ Cs)
    {ψ : KoreAML.Item} (h : ψ ∈ Spec.convReadingItems k C) : Spec.readingsFull k Rs Cs Hs ψ.pat :=
  Or.inr (Or.inl ⟨C, hC, Or.inl ⟨ψ, h, rfl⟩⟩)

/-- The finite sentences of the text's theory by source: `spec` (the kept written sentences),
`conv` (the conventions in `specFull`), then each chosen finite reading by its key. -/
def groups (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition) :
    List (String × List KoreAML.Item) :=
  [("spec", Spec.specSentences k), ("conv", Spec.convSentences k)] ++
    ((Spec.liveReadings Rs).filter (· != .tokenDistinctElements)).map (fun R => (R.key, Spec.readings k R)) ++
    Cs.map (fun C => (C.key, Spec.convReadingItems k C))

/-- The finite sentences of the text's theory. -/
def textSentences (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition) :
    List KoreAML.Item :=
  (groups Rs Cs k).flatMap (·.2)

theorem sat_textSentences {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {M : Type} {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP theory Rs Cs Hs k) : ∀ ψ ∈ textSentences Rs Cs k, I ⊧ᴵ ψ.pat := by
  intro ψ hψ
  obtain ⟨g, hg, hψ⟩ := List.mem_flatMap.mp hψ
  simp only [groups, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl) | ⟨R, hR, rfl⟩) | ⟨C, hC, rfl⟩
  · exact hI _ (Or.inl (specFull_of_mem (List.mem_append_left _ hψ)))
  · exact hI _ (Or.inl (specFull_of_mem (List.mem_append_right _ hψ)))
  · exact hI _ (Or.inr (readingsFull_of_reading (List.mem_filter.mp hR).1 hψ))
  · exact hI _ (Or.inr (readingsFull_of_conv hC hψ))

/-! ## The schema hypotheses -/

/-- Every model of `T` satisfies every premise of the schema `Sch` that names nothing of `D`. -/
def EntailsOwn (T Sch : Premises KoreAML.Sym) (D : KoreAML.Sym → Prop) : Prop :=
  ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP T →
    ∀ φ, Sch φ → (∀ σ ∈ psyms φ, ¬ D σ) → I ⊧ᴵ φ

/-- The text's theory entails the arity of every literal (`dvArityAll`). -/
def SchemaDvArity (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Cs Hs k) KoreAML.dvArityAll (detNames k c)

/-- Sorts for which Γ takes tokens as values and the text declares the hookless token marker.
The reading applies to all strings at a declared sort, independently of their occurrence. -/
def claimedTokenSorts (k : Kore.Definition) (c : Semantics) : List Srt :=
  let sorts := Spec.hooklessTokenSorts k
  (Srt.kconfigVar :: c.lib.tokenSorts).filter fun s => sorts.any fun S => decide (S = srtOf c s)

/-- The tie needs distinct-elements exactly when it uses these token premises. -/
def tokenReadingOK (Rs : List Spec.ReadingId) (k : Kore.Definition) (c : Semantics) : Bool :=
  (claimedTokenSorts k c).isEmpty || Rs.contains .tokenDistinctElements

/-- The remaining own domain premises. The selected reading discharges the hookless token
singleton and apartness premises separately in `ownSound_of_tieCheckSound`. -/
def SchemaDomains (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Cs Hs k)
    (fun φ => domainsSchema c φ ∧ ¬ tokenDomainPremise c (claimedTokenSorts k c) φ) (detNames k c)

private theorem sat_domains_of_tokenReadingOK {Rs Cs Hs k c φ} (ok : tokenReadingOK Rs k c = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (rest : ∀ φ, (domainsSchema c φ ∧ ¬ tokenDomainPremise c (claimedTokenSorts k c) φ) →
      (∀ σ ∈ psyms φ, ¬ detNames k c σ) → I ⊧ᴵ φ)
    (hI : I ⊧ᴵP theory Rs Cs Hs k) (hp : domainsSchema c φ) (own : ∀ σ ∈ psyms φ, ¬ detNames k c σ) :
    I ⊧ᴵ φ := by
  by_cases ht : tokenDomainPremise c (claimedTokenSorts k c) φ
  · have copy := ht
    obtain ⟨s, hs, _⟩ := copy
    have sel : .tokenDistinctElements ∈ Rs := by
      simpa [tokenReadingOK, List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hs)] using ok
    apply sat_tokenDomainPremise sel _ ht hI
    intro s hs
    simpa [List.any_eq_true] using (List.mem_filter.mp hs).2
  · exact rest _ ⟨hp, ht⟩ own

/-- An unimplemented declaration is free when `Semantics.paramVal` reads the supplied interpretation
at its head, including the raw-generator default.
Checking the lookup as well as the declaration makes the rule apply even before name uniqueness is proved. -/
def isFreeParameter (c : Semantics) (p : ParamSig) : Bool :=
  p.impl.isNone && (c.lookupParam p.sig.name).any (·.impl.isNone)

/-- The free declarations in the reader's parameter list (including its used imported parameters). -/
def freeParameters (c : Semantics) : List ParamSig :=
  c.params.filter (isFreeParameter c)

/-- The domains schema with just the free declarations left out of the parameter-graph family.
Hook graphs, implemented parameter graphs, singletonhood and apartness keep their original witnesses. -/
def nonFreeDomains (c : Semantics) : Premises KoreAML.Sym := fun φ =>
  domainsWithParameters c (c.params.filter fun p => !isFreeParameter c p) φ ∧
    ¬ ∃ k ∈ c.allColls, φ = collNoJunk c k

/-- The selected theory entails all own domain premises generated by the non-free families. -/
def SchemaNonFreeDomains (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Cs Hs k) (fun φ => nonFreeDomains c φ ∧ ¬ tokenDomainPremise c (claimedTokenSorts k c) φ) (detNames k c)

/-- The free part of a model's interpretation on sorted ground tuples in the own signature.
At `c.withHooks H`, satisfaction says exactly that these applications have the denotations
specified by `paramVal` under `H`, including bottom for an undefined answer. -/
def freeParameterGraphs (k : Kore.Definition) (c : Semantics) : Premises KoreAML.Sym := fun φ =>
  parameterGraphs c (freeParameters c) φ ∧ ∀ σ ∈ psyms φ, ¬ detNames k c σ

/-- The two sources of domain premises together cover exactly the original schema. -/
theorem domainsSchema_split {c : Semantics} {φ : KoreAML.P} :
    domainsSchema c φ ↔ nonFreeDomains c φ ∨ parameterGraphs c (freeParameters c) φ := by
  constructor
  · rintro ⟨hook | ⟨p, vs, hp, ha, he⟩ | value, hnj⟩
    · exact .inl ⟨.inl hook, hnj⟩
    · cases h : isFreeParameter c p with
      | true => exact .inr ⟨p, vs, List.mem_filter.mpr ⟨hp, h⟩, ha, he⟩
      | false => exact .inl ⟨.inr (.inl ⟨p, vs, List.mem_filter.mpr ⟨hp, by simp [h]⟩, ha, he⟩), hnj⟩
    · exact .inl ⟨.inr (.inr value), hnj⟩
  · rintro (⟨hook | ⟨p, vs, hp, ha, he⟩ | value, hnj⟩ | ⟨p, vs, hp, ha, rfl⟩)
    · exact ⟨.inl hook, hnj⟩
    · exact ⟨.inr (.inl ⟨p, vs, (List.mem_filter.mp hp).1, ha, he⟩), hnj⟩
    · exact ⟨.inr (.inr value), hnj⟩
    · refine ⟨.inr (.inl ⟨p, vs, (List.mem_filter.mp hp).1, ha, rfl⟩), ?_⟩
      rintro ⟨_, _, he⟩
      cases he

theorem SchemaDomains.nonFree {Rs Cs Hs k c} (h : SchemaDomains Rs Cs Hs k c) :
    SchemaNonFreeDomains Rs Cs Hs k c :=
  fun M hM I hI φ hφ => h M hM I hI φ ⟨domainsSchema_split.mpr (.inl hφ.1), hφ.2⟩

theorem SchemaDomains.freeGraphs {Rs Cs Hs k c} (ok : tokenReadingOK Rs k c = true) (h : SchemaDomains Rs Cs Hs k c)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵP freeParameterGraphs k c :=
  fun _ hφ => sat_domains_of_tokenReadingOK ok (h M inferInstance I hI) hI (domainsSchema_split.mpr (.inr hφ.1)) hφ.2

/-- With no free declaration, every interpretation agrees on the empty graph family. -/
theorem freeGraphs_of_noFreeParameters {k : Kore.Definition} {c : Semantics}
    (h : freeParameters c = []) {M : Type} (I : Interpretation KoreAML.Sym M) :
    I ⊧ᴵP freeParameterGraphs k c := by
  rintro φ ⟨⟨p, _, hp, _⟩, _⟩
  rw [h] at hp
  cases hp

/-- The text's theory entails `ΓFallback`'s own premises. -/
def SchemaFallback (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Cs Hs k) (ΓFallback c) (detNames k c)

/-! ## The checker and the tie -/

/-- Check an item with the text's prepared ownership predicate and family-1 index. -/
def itemOKIdx (I : TieIndex) (X : ConsIndex) (k : Kore.Definition) (c : Semantics)
    (isOwn : KoreAML.P → Bool) (it : KoreAML.Item) : Bool :=
  !isOwn it.pat || (certifyGIdx I (kp it.pat) || (consWitnessIdx I X it).isSome ||
    (collAxWitnessIdx I k c it).isSome || iteArity k c it || functionInstArity k c it ||
    owiseEntailed k it || rhsEntailed k it || ruleEntailed k it || InfinityLiteral.ruleMatch k it ||
    (competingWitnessWith (witnessIdx I) k it).isSome)

/-- An item passes: it names a detached name (it is not `Γown`'s), or family 1 certifies it, or
it is a constructor item whose premises family 1 certifies (`consEntailed`), or a collection axiom
item t34's sentences entail (`collAxEntailed`), the verified arity of a conditional or written function instance,
or a guarded equation entailed by its settled sentence or by its impossible antecedent
(`owiseEntailed` or `rhsEntailed`), or a rewrite entailed by the specification and the selected
readings (`ruleEntailed`). -/
def itemOK (G : List (String × List KP)) (X : ConsIndex) (k : Kore.Definition) (c : Semantics)
    (it : KoreAML.Item) : Bool :=
  itemOKIdx (index G) X k c (own k c) it

theorem itemOK_eq_scan (G : List (String × List KP)) (X : ConsIndex) (k : Kore.Definition)
    (c : Semantics) (it : KoreAML.Item) :
    itemOK G X k c it = (!own k c it.pat || (certifyG G (kp it.pat) ||
      consEntailed G X it || collAxEntailed G k c it || iteArity k c it || functionInstArity k c it ||
      owiseEntailed k it || rhsEntailed k it || ruleEntailed k it || InfinityLiteral.ruleMatch k it ||
      (competingWitnessWith (witness G) k it).isSome)) := by
  simp only [itemOK, itemOKIdx, certifyGIdx_eq, consWitnessIdx_eq, collAxWitnessIdx_eq,
    consEntailed, collAxEntailed, funext (witnessIdx_eq G)]

/-! ### The closure family's checker

Its soundness (`ClosureEntail.closureEntailed_sound`) is in ClosureEntail.lean, above the modules
of the sorted step and of the sort bridge; only what `tieCheck` computes is here and in
ClosureCheck.lean (the gates, `paramsDistinctB` among them, and the match). -/

/-- **The closure's checker, at a text with no rule**: each declared sort's parameters distinct and
no rule in the text. No step then lies in any sort of the text, so the closure holds whatever its
disjuncts (`ClosureEntail.closureEntailed_sound`). -/
def closureEntailed (k : Kore.Definition) : Bool :=
  paramsDistinctB k.sortDecls && (Spec.rules k).isEmpty

/-- The closure's item passes by family 1. -/
def closureOK (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) : Bool :=
  itemOK (kgroups (groups Rs Cs k)) (consIndex c) k c (stepClosureItem c)

/-- **The closure's checker, at a text with rules**: inside the family's gates
(`ClosureEntail.gates`: distinct parameters, every rule at the top cell's sort with no sort
variable, spec's closure at that sort in the theory under the chosen readings), each disjunct of
spec's closure at the top cell's sort is inside one of Γ's (`ClosureEntail.topMatch`). Sound by
`ClosureEntail.sat_stepClosure` and `ClosureEntail.topMatch_sound`. -/
def closureMatched (Cs : List Spec.ConvReading) (k : Kore.Definition) (c : Semantics) : Bool :=
  ClosureEntail.gates Cs k c && ClosureEntail.topMatch k c

/-- **The closure's item passes**: by family 1 (`closureOK`) or by the closure family, at a text
with no rule (`closureEntailed`) or by the match at the top cell's sort (`closureMatched`). -/
def closurePass (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) : Bool :=
  closureOK Rs Cs k c || closureEntailed k || closureMatched Cs k c

/-- The source of spec's closure at the top cell's sort: `spec` where no rule there has a
competitor (`Spec.closureFree`), else the reading that states it. -/
def closureSource (k : Kore.Definition) (c : Semantics) : String :=
  if Spec.closureFree (Spec.rules k) (srtOf c topCellSort) then "spec"
  else Spec.ConvReading.appliedRuleBlocks.key

/-- The closure item's witness: family 1's, else the closure family's, from spec's closures. -/
def closureWitnessIdx (I : TieIndex) (X : ConsIndex) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) : Option (String × Checker) :=
  match witnessItemIdx I X k c (stepClosureItem c) with
  | some w => some w
  | none =>
    if closureEntailed k then some ("spec", .closureEntailed)
    else if closureMatched Cs k c then some (closureSource k c, .closureMatched) else none

/-- The closure witness for an unindexed list of source groups. -/
def closureWitness (G : List (String × List KP)) (X : ConsIndex) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) : Option (String × Checker) :=
  closureWitnessIdx (index G) X Cs k c

/-- **The forward tie's checker**, under the chosen finite readings `Rs` and `Cs`: the contradiction check is clear, the detached
names are detached (`detachedB`), every own item of the finite part but the closure is certified by
family 1 from the text's finite sentences, keyed once, or, a constructor item, entailed by premises
family 1 certifies (`consEntailed`), and the closure's item passes (`closurePass`). -/
def tieCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) : Bool :=
  let I := index (kgroups (groups Rs Cs k))
  let X := consIndex c
  let ss := detSorts k
  let ks := detSyms k
  let ok := itemOKIdx I X k c (DetachedB.clean c ss ks)
  tokenReadingOK Rs k c && (NoModelCheck.conflictScope? Rs Cs k).isNone && detachedB c ss ks && (itemsSound c).all ok &&
    (ok (stepClosureItem c) || closureEntailed k || closureMatched Cs k c)

/-- An accepted text whose semantics uses even one qualifying sort selects distinct-elements. -/
theorem tokenDistinctElements_of_tieCheck {Rs Cs k c s} (ht : tieCheck Rs Cs k c = true)
    (hs : s ∈ claimedTokenSorts k c) : Spec.ReadingId.tokenDistinctElements ∈ Rs := by
  simp only [tieCheck, Bool.and_eq_true] at ht
  simpa [tokenReadingOK, List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hs)] using ht.1.1.1.1

/-! ### The sound check, the closure's check and the complete check -/

/-- **The sound part's checker**: the contradiction check is clear, the detached names are detached (`detachedB`), and every own item
of `itemsSound c` is certified by family 1 from the text's finite sentences, or by `consEntailed`.
It reads neither the closure's item nor a fallback premise. -/
def tieCheckSound (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) : Bool :=
  let I := index (kgroups (groups Rs Cs k))
  let X := consIndex c
  let ss := detSorts k
  let ks := detSyms k
  let ok := itemOKIdx I X k c (DetachedB.clean c ss ks)
  tokenReadingOK Rs k c && (NoModelCheck.conflictScope? Rs Cs k).isNone && detachedB c ss ks && (itemsSound c).all ok

/-- **The complete checker**: the sound part and the closure. It is `tieCheck`
(`tieCheckComplete_eq`). -/
def tieCheckComplete (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) : Bool :=
  tieCheckSound Rs Cs k c && closurePass Rs Cs k c

theorem tieCheckComplete_eq (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) : tieCheckComplete Rs Cs k c = tieCheck Rs Cs k c := by
  rfl

/-- `tieCheckSound` part by part, through the witnesses `tiecount` reports. -/
theorem tieCheckSound_eq_witness (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) :
    tieCheckSound Rs Cs k c = (tokenReadingOK Rs k c && (NoModelCheck.conflictScope? Rs Cs k).isNone && detachedB c (detSorts k) (detSyms k) && (partsSound c).all fun p =>
      p.2.all fun it => !own k c it.pat ||
        (witnessItem (kgroups (groups Rs Cs k)) (consIndex c) k c it).isSome) := by
  change (tokenReadingOK Rs k c && (NoModelCheck.conflictScope? Rs Cs k).isNone && detachedB c (detSorts k) (detSyms k) &&
    (itemsSound c).all (fun it => itemOK (kgroups (groups Rs Cs k)) (consIndex c) k c it)) = _
  simp only [itemsSound, List.all_flatMap, itemOK_eq_scan, witnessItem_isSome]

/-- `closurePass` through the closure item's witness. -/
theorem closurePass_eq_witness (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) :
    closurePass Rs Cs k c = (!own k c (stepClosureItem c).pat ||
      (closureWitness (kgroups (groups Rs Cs k)) (consIndex c) Cs k c).isSome) := by
  simp only [closurePass, closureOK, itemOK_eq_scan, ← witnessItem_isSome, closureWitness,
    closureWitnessIdx, witnessItem]
  cases witnessItemIdx (index (kgroups (groups Rs Cs k))) (consIndex c) k c (stepClosureItem c) <;>
    cases closureEntailed k <;> cases closureMatched Cs k c <;> simp

/-- `tieCheck` part by part, through the witnesses `tiecount` reports: the sound parts' items by
`witnessItem`, the closure's by `closureWitness`. -/
theorem tieCheck_eq_witness (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) :
    tieCheck Rs Cs k c = (tokenReadingOK Rs k c && (NoModelCheck.conflictScope? Rs Cs k).isNone && detachedB c (detSorts k) (detSyms k) && ((partsSound c).all fun p =>
      p.2.all fun it => !own k c it.pat ||
        (witnessItem (kgroups (groups Rs Cs k)) (consIndex c) k c it).isSome) &&
      (!own k c (stepClosureItem c).pat ||
        (closureWitness (kgroups (groups Rs Cs k)) (consIndex c) Cs k c).isSome)) := by
  rw [← closurePass_eq_witness, ← tieCheckSound_eq_witness]
  rfl

/-- Selecting the token reading preserves the pre-reading verdict for every text and semantics:
the original conflict, detachment, finite item witnesses and closure, with the original sources. -/
theorem tieCheck_with_tokenDistinctElements (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) :
    tieCheck (Rs ++ [.tokenDistinctElements]) Cs k c =
      ((NoModelCheck.conflictScope? Rs Cs k).isNone && detachedB c (detSorts k) (detSyms k) &&
      ((partsSound c).all fun p => p.2.all fun it => !own k c it.pat ||
        (witnessItem (kgroups (groups Rs Cs k)) (consIndex c) k c it).isSome) &&
      (!own k c (stepClosureItem c).pat ||
        (closureWitness (kgroups (groups Rs Cs k)) (consIndex c) Cs k c).isSome)) := by
  rw [tieCheck_eq_witness]
  simp [groups, Spec.liveReadings, tokenReadingOK, NoModelCheck.conflictScope?, List.filter_append]

theorem detachedB_of_tieCheckSound {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {k : Kore.Definition} {c : Semantics} (ht : tieCheckSound Rs Cs k c = true) :
    detachedB c (detSorts k) (detSyms k) = true := by
  simp only [tieCheckSound, Bool.and_eq_true] at ht
  exact ht.1.2

/-- An own item that passes holds in every model of the text's theory, whatever the index `X` of
generator data: family 1 is sound (`certify1_sound`), and so is `consEntailed`
(`consEntailed_sound`), the theory stating definedness. -/
theorem sat_itemOK {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {c : Semantics} {X : ConsIndex} {M : Type}
    [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) {it : KoreAML.Item}
    (h : itemOK (kgroups (groups Rs Cs k)) X k c it = true)
    (hcl : ∀ σ ∈ psyms it.pat, ¬ detNames k c σ) : I ⊧ᴵ it.pat := by
  have hG : ∀ φ, certifyG (kgroups (groups Rs Cs k)) (kp φ) = true → I ⊧ᴵ φ := fun φ hφ => by
    rw [certifyG_kgroups] at hφ
    exact certify1_sound hφ (sat_textSentences hI)
  have hsig : I ⊧ᴵP KoreAML.itemsPremises (KoreAML.Theory.ofDefinition k).signature := by
    rintro φ (⟨ψ, hm, rfl⟩ | ⟨x, rfl⟩)
    · exact hI _ (theory_signature hm)
    · exact sat_definedness hI x
  simp only [itemOK_eq_scan, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · rw [own_of_clean hcl] at h; cases h
  · exact hG _ h
  · exact consEntailed_sound h (KoreAML.defOK_of (sat_definedness hI)) hG
  · exact collAxEntailed_sound h (KoreAML.defOK_of (sat_definedness hI)) (fun φ hφ => hI φ (Or.inl hφ)) hG
  · exact iteArity_sound h hsig
  · exact functionInstArity_sound h hsig
  · exact owiseEntailed_sound h (fun φ hφ => hI φ (Or.inl hφ))
  · exact rhsEntailed_sound h (fun φ hφ => hI φ (Or.inl hφ))
  · exact ruleEntailed_sound h (fun φ hφ => hI φ (Or.inl hφ))
  · exact InfinityLiteral.ruleMatch_sound h (fun φ hφ => hI φ (Or.inl hφ))
  · obtain ⟨_, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨p, hm, hs⟩ := List.exists_of_findSome?_eq_some hw
    obtain ⟨_, hp, _⟩ := Option.map_eq_some_iff.mp hs
    exact RuleEntail.competingPremises_sound (fun φ hφ => hI φ (.inl hφ)) hm
      (hG p ((witness_isSome _ _).symm ▸ Option.isSome_iff_exists.mpr ⟨_,hp⟩))

/-- The sound part of the tie uses the domain premises only in the current model. -/
theorem ownSound_of_tieCheckSound_at {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {c : Semantics}
    (ht : tieCheckSound Rs Cs k c = true) (hdv : SchemaDvArity Rs Cs Hs k c)
    {M : Type} [hM : Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hdom : ∀ φ, (domainsSchema c φ ∧ ¬ tokenDomainPremise c (claimedTokenSorts k c) φ) → (∀ σ ∈ psyms φ, ¬ detNames k c σ) → I ⊧ᴵ φ) :
    I ⊧ᴵP ΓownSound c (detNames k c) := by
  rintro φ ⟨hmem, hcl⟩
  simp only [tieCheckSound, Bool.and_eq_true, List.all_eq_true] at ht
  rcases mem_itemsSound hmem with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩ | h | h
  · exact sat_itemOK hI (ht.2 it hit) hcl
  · exact sat_definedness hI x
  · exact hdv M hM I hI _ h hcl
  · exact sat_domains_of_tokenReadingOK ht.1.1.1 hdom hI h hcl

/-- **The sound part of the tie at one pair `tieCheckSound` accepts**: under `SchemaDvArity` and
`SchemaDomains`, every model of the text's theory is a model of `ΓownSound` at the detached names.
`SchemaFallback` is not taken because `ΓownSound` holds no fallback premise, not because soundness
does without them: evaluation through a function's rest reads them (`sat_rest`, FaithfulStep.lean). -/
theorem ownSound_of_tieCheckSound {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {c : Semantics}
    (ht : tieCheckSound Rs Cs k c = true)
    (hdv : SchemaDvArity Rs Cs Hs k c) (hdom : SchemaDomains Rs Cs Hs k c)
    (M : Type) [hM : Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵP ΓownSound c (detNames k c) :=
  ownSound_of_tieCheckSound_at ht hdv hI (hdom M hM I hI)

/-- **`Γown` without the closure (`ΓownC`) at one pair `tieCheckSound` accepts**, under the three
schema hypotheses: the sound part and the own fallback premises. -/
theorem ownC_of_tieCheckSound {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {c : Semantics}
    (ht : tieCheckSound Rs Cs k c = true)
    (hdv : SchemaDvArity Rs Cs Hs k c) (hdom : SchemaDomains Rs Cs Hs k c)
    (hfb : SchemaFallback Rs Cs Hs k c)
    (M : Type) [hM : Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵP ΓownC c (detNames k c) :=
  ownC_of_sound (ownSound_of_tieCheckSound ht hdv hdom M I hI) (hfb M hM I hI)

/-- **The forward tie at the sound part**: for every text and semantics `check` accepts, there are
registry sorts and hooked symbols, detached as decided, such that every model of the text's theory
is a model of `ΓownSound` at their names. -/
def TieForwardSound (T : Kore.Definition → Premises KoreAML.Sym)
    (check : Kore.Definition → Semantics → Bool) : Prop :=
  ∀ (k : Kore.Definition) (c : Semantics), check k c = true →
    ∃ (ss : List Srt) (ks : List Sym), detachedB c ss ks = true ∧
      ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M),
        I ⊧ᴵP T k → I ⊧ᴵP ΓownSound c (DetachedB.names c ss ks)

/-- **`tieCheckSound`'s tie, generic**, from `SchemaDvArity` and `SchemaDomains` at every accepted
pair. -/
theorem tieForwardSound_of (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheckSound Rs Cs k c = true → SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, tieCheckSound Rs Cs k c = true → SchemaDomains Rs Cs Hs k c) :
    TieForwardSound (theory Rs Cs Hs) (tieCheckSound Rs Cs) := fun k c ht =>
  ⟨detSorts k, detSyms k, detachedB_of_tieCheckSound ht, fun M _ I hI =>
    ownSound_of_tieCheckSound ht (hdv k c ht) (hdom k c ht) M I hI⟩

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
