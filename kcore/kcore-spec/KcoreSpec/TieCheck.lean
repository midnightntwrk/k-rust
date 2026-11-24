/-
  The forward tie's framework (lanes L3a, L3b): a checker `tieCheck` over a KORE text `k` and a
  semantics `c`, generic over every text, and `tieForwardOwn_of`: where it accepts, every model of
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

  **The detached names** (`detSorts`, `detSyms`) are the choice `test/TieKkRegistry.lean`,
  `test/TieKimpRegistry.lean` and `test/TieEnsRegistry.lean` make, the two tests `surplusItem`
  classes a signature item by: the registry sorts the text does not declare without sort
  parameters, and the interpreted hooked symbols (`hookSigs`) it does not declare without sort
  parameters. They are functions of the text alone.
-/
import KcoreSpec.SpecTransfer
import KcoreSpec.SpecConv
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
  deriving Repr, DecidableEq

def Checker.name : Checker → String
  | .renEq => "renEq"
  | .renLe => "renLe"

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

/-! ## The text's theory -/

/-- The text's full theory under the chosen readings: `specFull k ∪ readingsFull k Rs Cs Hs`.

TODO (owner, L2c): add `Spec.hookSpec k` (t405's hook models, a schema: the equations at literal
tuples and `\not(\ceil(f(..)))` at stated-none points) as a third union member once L2c's
Spec.lean lands, so that `SchemaDomains` can be discharged against it; the proofs here read the
union only through `sat_textSentences` and `sat_definedness`, which stay as they are. -/
def theory (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (Hs : List Spec.HookReadingId)
    (k : Kore.Definition) : Premises KoreAML.Sym :=
  Spec.specFull k ∪ Spec.readingsFull k Rs Cs Hs

/-! The bodies of `specFull` and `readingsFull` are read here only. -/

theorem specFull_of_mem {k : Kore.Definition} {ψ : KoreAML.Item}
    (h : ψ ∈ Spec.specSentences k ++ Spec.convSentences k) : Spec.specFull k ψ.pat :=
  Or.inl (Or.inl ⟨ψ, h, rfl⟩)

theorem specFull_definedness (k : Kore.Definition) (x : EVar) :
    Spec.specFull k (@definedness KoreAML.Sym _ x) :=
  Or.inl (Or.inr ⟨x, rfl⟩)

theorem readingsFull_of_reading {k : Kore.Definition} {Rs : List Spec.ReadingId}
    {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId} {R : Spec.ReadingId}
    (hR : R ∈ Spec.liveReadings Rs) {ψ : KoreAML.Item} (h : ψ ∈ Spec.readings k R) : Spec.readingsFull k Rs Cs Hs ψ.pat :=
  Or.inl (Or.inl ⟨R, hR, Or.inl ⟨ψ, h, rfl⟩⟩)

theorem readingsFull_of_conv {k : Kore.Definition} {Rs : List Spec.ReadingId}
    {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId} {C : Spec.ConvReading} (hC : C ∈ Cs)
    {ψ : KoreAML.Item} (h : ψ ∈ Spec.convReadingItems k C) : Spec.readingsFull k Rs Cs Hs ψ.pat :=
  Or.inr ⟨C, hC, Or.inl ⟨ψ, h, rfl⟩⟩

/-- The finite sentences of the text's theory by source: `spec` (the kept written sentences),
`conv` (the conventions in `specFull`), then each chosen finite reading by its key. -/
def groups (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition) :
    List (String × List KoreAML.Item) :=
  [("spec", Spec.specSentences k), ("conv", Spec.convSentences k)] ++
    (Spec.liveReadings Rs).map (fun R => (R.key, Spec.readings k R)) ++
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
  · exact hI _ (Or.inr (readingsFull_of_reading hR hψ))
  · exact hI _ (Or.inr (readingsFull_of_conv hC hψ))

theorem sat_definedness {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {M : Type} {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP theory Rs Cs Hs k) (x : EVar) : I ⊧ᴵ @definedness KoreAML.Sym _ x :=
  hI _ (Or.inl (specFull_definedness k x))

/-! ## The schema hypotheses -/

/-- Every model of `T` satisfies every premise of the schema `Sch` that names nothing of `D`. -/
def EntailsOwn (T Sch : Premises KoreAML.Sym) (D : KoreAML.Sym → Prop) : Prop :=
  ∀ (M : Type) (_ : Inhabited M) (I : Interpretation KoreAML.Sym M), I ⊧ᴵP T →
    ∀ φ, Sch φ → (∀ σ ∈ psyms φ, ¬ D σ) → I ⊧ᴵ φ

/-- The text's theory entails the arity of every literal (`dvArityAll`). -/
def SchemaDvArity (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Cs Hs k) KoreAML.dvArityAll (detNames k c)

/-- The text's theory entails `ΓDomains`' own premises at values: the hook and parameter graphs,
the value items and distinctness (`domainsSchema`). -/
def SchemaDomains (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Cs Hs k) (domainsSchema c) (detNames k c)

/-- The text's theory entails `ΓFallback`'s own premises. -/
def SchemaFallback (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  EntailsOwn (theory Rs Cs Hs k) (ΓFallback c) (detNames k c)

/-! ## The checker and the tie -/

/-- An item passes: it names a detached name (it is not `Γown`'s), or family 1 certifies it. -/
def itemOK (G : List (String × List KP)) (k : Kore.Definition) (c : Semantics) (it : KoreAML.Item) :
    Bool :=
  !own k c it.pat || certifyG G (kp it.pat)

/-- **The forward tie's checker**, under the chosen finite readings `Rs` and `Cs`: the detached
names are detached (`detachedB`), and every own item of the finite part is certified by family 1
from the text's finite sentences, keyed once. -/
def tieCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) : Bool :=
  let G := kgroups (groups Rs Cs k)
  detachedB c (detSorts k) (detSyms k) && (items c).all (itemOK G k c)

/-- `tieCheck` part by part, through the witnesses `tiecount` reports. -/
theorem tieCheck_eq_witness (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) :
    tieCheck Rs Cs k c = (detachedB c (detSorts k) (detSyms k) && (parts c).all fun p =>
      p.2.all fun it => !own k c it.pat ||
        (witness (kgroups (groups Rs Cs k)) (kp it.pat)).isSome) := by
  simp only [tieCheck, items, List.all_flatMap, witness_isSome]
  rfl

/-- **The forward tie at one accepted pair**: under the three schema hypotheses, every model of the
text's theory is a model of `Γown` at the detached names. -/
theorem own_of_tieCheck {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading}
    {Hs : List Spec.HookReadingId} {k : Kore.Definition} {c : Semantics} (ht : tieCheck Rs Cs k c = true)
    (hdv : SchemaDvArity Rs Cs Hs k c) (hdom : SchemaDomains Rs Cs Hs k c)
    (hfb : SchemaFallback Rs Cs Hs k c)
    (M : Type) [hM : Inhabited M] (I : Interpretation KoreAML.Sym M) (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵP Γown c (detNames k c) := by
  intro φ hφ
  obtain ⟨hmem, hcl⟩ := hφ
  simp only [tieCheck, itemOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at ht
  rcases mem_items hmem with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩ | h | h | h
  · rcases ht.2 it hit with h | h
    · rw [own_of_clean hcl] at h; cases h
    · rw [certifyG_kgroups] at h
      exact certify1_sound h (sat_textSentences hI)
  · exact sat_definedness hI x
  · exact hdv M hM I hI _ h hcl
  · exact hdom M hM I hI _ h hcl
  · exact hfb M hM I hI _ h hcl

/-- **The forward tie, generic** (`TieForwardOwn`), for the text's full theory under the chosen
readings, from one hypothesis per schema part at every accepted pair. -/
theorem tieForwardOwn_of (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheck Rs Cs k c = true → SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, tieCheck Rs Cs k c = true → SchemaDomains Rs Cs Hs k c)
    (hfb : ∀ k c, tieCheck Rs Cs k c = true → SchemaFallback Rs Cs Hs k c) :
    M1.TieForwardOwn (theory Rs Cs Hs) (tieCheck Rs Cs) := by
  intro k c ht
  have hd : detachedB c (detSorts k) (detSyms k) = true := by
    simp only [tieCheck, Bool.and_eq_true] at ht
    exact ht.1
  exact ⟨detSorts k, detSyms k, hd, fun M _ I hI =>
    own_of_tieCheck ht (hdv k c ht) (hdom k c ht) (hfb k c ht) M I hI⟩

/-- **Soundness over the text's full theory** at an accepted pair, for a semantics `coreOK` accepts
whose functions meet `FnHyp`, under the three schema hypotheses
(`specSound_of_tieForwardOwn'`). -/
theorem specSound_of_tieCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId)
    (hdv : ∀ k c, tieCheck Rs Cs k c = true → SchemaDvArity Rs Cs Hs k c)
    (hdom : ∀ k c, tieCheck Rs Cs k c = true → SchemaDomains Rs Cs Hs k c)
    (hfb : ∀ k c, tieCheck Rs Cs k c = true → SchemaFallback Rs Cs Hs k c)
    {k : Kore.Definition} {c : Semantics} (ht : tieCheck Rs Cs k c = true)
    (h : c.coreOK = true) (hf : FnHyp c) :
    ∀ (x y : Config c) (r : Rule) (σ : Subst), StepBy c r σ x y →
      (theory Rs Cs Hs k ⊧ (den c x.val ⇒ KoreAML.sNext (famEx c r σ))) ∧
      (theory Rs Cs Hs k ⊧ (den c y.val ⇒ famEx c r σ)) :=
  M1.specSound_of_tieForwardOwn' (theory Rs Cs Hs) (tieForwardOwn_of Rs Cs Hs hdv hdom hfb) ht h hf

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
