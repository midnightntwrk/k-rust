/-
  The sorts with a written path into KItem, and the sorts `Γ` puts below KItem without one.

  The text's subsort relation is the set of pairs some axiom carries in a `subsort{A, B}()`
  attribute, closed under transitivity (kk:t399-inj-coherence-convention, [ruling.kore] (4)). The
  reader records the sorts X of the written pairs `subsort{X, KItem}` (`Semantics.writtenKItem`);
  no part of the semantics reads the record: `Semantics.subsorts` puts every sort of
  `sortsBelowKItem` below KItem, written or not (`Parse.ReadingNote.tokKItem`).

  - `Semantics.writtenBelowKItem`: the sorts below KItem in the written relation, as far as the
    semantics holds its pairs: a sort of `sortsBelowKItem` that is one of `writtenKItem` or below
    one of them by a declared pair (`Semantics.declaredClosure`). A sort of `sortsBelowKItem` by
    definition (`writtenBelowKItem_sub`), and closed downward under the declared pairs and under
    `Semantics.subsorts` (`writtenBelowKItem_closed`, `writtenBelowKItem_closed_subsorts`).
  - `Semantics.kitemOmitted`: the sorts of `sortsBelowKItem` outside it. These are the sorts X for
    which the pair X < KItem is `Γ`'s and not the text's.
  - `inj_kitem_gen_iff`: the injections among KItem's generators (`Semantics.gens`) are the
    injections from those two lists, so `kitemOmitted` holds exactly the sources of KItem's
    injection generators with no written path (`mem_kitemOmitted_iff_gen`): the sorts
    TieTokKItem.lean's `kitemOmitB` asks `kitemOmitGenB` of, where a no-junk sentence of KItem
    leaves them out.

  What is not proved, because it is false of a text in general: that `kitemOmitted` is the list
  `Parse.tokKItemOmitted` reports. That one lists, sentence by sentence, the generators absent
  from the disjuncts of a KItem no-junk axiom; a text may write the pair `subsort{X, KItem}` and
  leave `inj{X, KItem}` out of the no-junk axiom (the account's `stated` flag), or list the
  disjunct and write no pair. tiecount prints both lists (`kitem_omitted`, `kitem_nojunk_omitted`).
-/
import KcoreSpec.TieTokKItem
import KcoreSpec.TieCheck
import KcoreSpec.TieHeads

set_option autoImplicit false

namespace KCore

namespace Semantics
variable (c : Semantics)

/-- The sorts of `sortsBelowKItem` with a written path into KItem: one of `writtenKItem`, or below
one of them by a declared pair (`declaredClosure`, transitively closed). -/
def writtenBelowKItem : List Srt :=
  c.sortsBelowKItem.filter fun s => c.writtenKItem.contains s ||
    c.declaredClosure.any fun p => p.1 == s && c.writtenKItem.contains p.2

/-- The sorts `Γ` holds below KItem (`sortsBelowKItem`) with no written path into KItem. -/
def kitemOmitted : List Srt :=
  c.sortsBelowKItem.filter (!c.writtenBelowKItem.contains ·)

end Semantics

namespace KItemWritten

open NamesApart Faithful

variable {c : Semantics}

theorem mem_writtenBelowKItem {s : Srt} : s ∈ c.writtenBelowKItem ↔
    s ∈ c.sortsBelowKItem ∧ (s ∈ c.writtenKItem ∨ ∃ b ∈ c.writtenKItem, (s, b) ∈ c.declaredClosure) := by
  unfold Semantics.writtenBelowKItem
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | ⟨p, hp, rfl, hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p.2, hb, hp⟩
  · rintro (h | ⟨b, hb, hp⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(s, b), hp, rfl, hb⟩

/-- **The written set is within the sorts `Γ` holds below KItem.** -/
theorem writtenBelowKItem_sub {s : Srt} (h : s ∈ c.writtenBelowKItem) : s ∈ c.sortsBelowKItem :=
  (mem_writtenBelowKItem.mp h).1

/-- A recorded sort that `Γ` holds below KItem has a written path. -/
theorem writtenBelowKItem_of_written {s : Srt} (hs : s ∈ c.sortsBelowKItem) (h : s ∈ c.writtenKItem) :
    s ∈ c.writtenBelowKItem :=
  mem_writtenBelowKItem.mpr ⟨hs, Or.inl h⟩

/-- **The written set is closed downward under the declared pairs.** A sort below a sort with a
written path into KItem has one (kk:t399-inj-coherence-convention, [ruling.kore] (4): the relation
is transitively closed). -/
theorem writtenBelowKItem_closed (hids : c.idsOK = true) (hso : c.subsortsOK = true) {a b : Srt}
    (hab : (a, b) ∈ c.declaredClosure) (hb : b ∈ c.writtenBelowKItem) : a ∈ c.writtenBelowKItem := by
  rw [mem_writtenBelowKItem] at hb ⊢
  refine ⟨(ul_facts hids (closure_sorts (lib_ok hids) hso hab).1).1, Or.inr ?_⟩
  rcases hb.2 with h | ⟨e, he, hbe⟩
  · exact ⟨b, h, hab⟩
  · exact ⟨e, he, declaredClosure_trans hab hbe⟩

/-- No declared pair is into KItem: `Γ`'s pairs into KItem are those of `sortsBelowKItem` only. -/
theorem mem_subsorts_kitem (hids : c.idsOK = true) (hso : c.subsortsOK = true) {s : Srt} :
    (s, Srt.kitem) ∈ c.subsorts ↔ s ∈ c.sortsBelowKItem := by
  rw [mem_subsorts]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd rfl (ul_facts hids (closure_sorts (lib_ok hids) hso h).2).2
    · exact h
  · exact fun h => Or.inr ⟨rfl, h⟩

/-- The written set is closed downward under `Γ`'s subsort relation. -/
theorem writtenBelowKItem_closed_subsorts (hids : c.idsOK = true) (hso : c.subsortsOK = true) {a b : Srt}
    (hab : (a, b) ∈ c.subsorts) (hb : b ∈ c.writtenBelowKItem) : a ∈ c.writtenBelowKItem := by
  rcases mem_subsorts.mp hab with h | ⟨rfl, -⟩
  · exact writtenBelowKItem_closed hids hso h hb
  · exact absurd (writtenBelowKItem_sub hb) (sorts_facts hids)

theorem mem_kitemOmitted {s : Srt} :
    s ∈ c.kitemOmitted ↔ s ∈ c.sortsBelowKItem ∧ s ∉ c.writtenBelowKItem := by
  unfold Semantics.kitemOmitted
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]

/-- **KItem's injection generators are the injections from the written set and from the omitted
set.** -/
theorem inj_kitem_gen_iff (hids : c.idsOK = true) (hso : c.subsortsOK = true) {s : Srt} :
    Gen.inj s ∈ c.gens Srt.kitem ↔ s ∈ c.writtenBelowKItem ∨ s ∈ c.kitemOmitted := by
  have hsb : s ∈ c.sortsBelowKItem ↔ s ∈ c.writtenBelowKItem ∨ s ∈ c.kitemOmitted := by
    rw [mem_kitemOmitted]
    constructor
    · intro h
      by_cases hw : s ∈ c.writtenBelowKItem
      · exact Or.inl hw
      · exact Or.inr ⟨h, hw⟩
    · rintro (h | h)
      · exact writtenBelowKItem_sub h
      · exact h.1
  rw [← hsb, ← mem_subsorts_kitem hids hso]
  constructor
  · intro h
    rcases Model.mem_gens h with ⟨k, -, -, hk⟩ | ⟨o, -, -, ho⟩ | ⟨a, ha, he⟩ | ⟨k, -, -, -, hk⟩
    · cases hk
    · cases ho
    · cases he; exact ha
    · cases hk
  · exact gens_inj

/-- **The omitted sorts are the sources of KItem's injection generators with no written path.**
`kitemOmitGenB` is what TieTokKItem.lean's `kitemOmitB` asks of each sort a no-junk sentence of
KItem leaves out. -/
theorem mem_kitemOmitted_iff_gen (hids : c.idsOK = true) (hso : c.subsortsOK = true) {s : Srt} :
    s ∈ c.kitemOmitted ↔ kitemOmitGenB c s = true ∧ s ∉ c.writtenBelowKItem := by
  have hg : kitemOmitGenB c s = true ↔ Gen.inj s ∈ c.gens Srt.kitem := by
    constructor
    · exact kitemOmit_gen_mem
    · intro h
      exact List.any_eq_true.mpr ⟨.inj s, h, by simp⟩
  rw [hg, inj_kitem_gen_iff hids hso]
  constructor
  · intro h
    exact ⟨Or.inr h, (mem_kitemOmitted.mp h).2⟩
  · rintro ⟨h | h, hn⟩
    · exact absurd h hn
    · exact h

/-- Where every sort `Γ` holds below KItem has a written path, nothing is omitted: every pair
X < KItem of `Γ` is the text's. -/
theorem kitemOmitted_nil_iff : c.kitemOmitted = [] ↔ ∀ s ∈ c.sortsBelowKItem, s ∈ c.writtenBelowKItem := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h s hs
    exact Classical.byContradiction fun hn => h s (mem_kitemOmitted.mpr ⟨hs, hn⟩)
  · intro h s hs
    exact (mem_kitemOmitted.mp hs).2 (h s (mem_kitemOmitted.mp hs).1)

end KItemWritten

end KCore

namespace KCore.TieCheck

open ML

/-- Both names use KCore's spelling, as in `KoreAML.subsortAx`. -/
abbrev SubsortPair := String × String

/-- Concrete injections that occur in the item and whose pair has no path of written subsort
axioms (kk:t241-kitem-nojunk-sort-left-out). Inspect the application in the pattern, independently of its printed label. -/
def missingInjections (rel : List (Kore.KSort × Kore.KSort)) (p : KoreAML.P) : List SubsortPair :=
  let rec visit : KoreAML.P → List SubsortPair → List SubsortPair
    | .application (.application (.application (.symbol (.symbol "inj")) (.symbol (.sort a)))
        (.symbol (.sort b))) x, acc =>
      let acc := visit x acc
      let pair := ((a.drop 4).toString, (b.drop 4).toString)
      if a.startsWith "Sort" && b.startsWith "Sort" && a != b &&
          !rel.contains (Spec.namedSort a, Spec.namedSort b) && !acc.contains pair then pair :: acc
      else acc
    | .application a b, acc | .implication a b, acc => visit a (visit b acc)
    | .existential _ a, acc | .mu _ a, acc => visit a acc
    | _, acc => acc
  visit p []

/-- The explicit model condition: the hypothesized subsort sentences and the t399/t401
injection laws those pairs select. Existing conventions use the written relation including its
transitive closure. Only this list is hypothetical; the text theory and its index stay fixed. -/
def subsortConditions (k : Kore.Definition) (ps : List SubsortPair) : List KoreAML.Item :=
  let ss := ps.map fun (a, b) => KoreAML.subsortAx a b
  let hypothetical := { k with
    modules := k.modules.modify (k.modules.length - 1) fun m => { m with sentences := m.sentences ++ ss } }
  let axioms := ss.filterMap (fun | .axiom ax => some ax | _ => none)
  let syms := k.symbolDecls
  let aliases := k.aliasNames
  let pairs := ps.map fun (a, b) => (KoreAML.srt a, KoreAML.srt b)
  let usesPair (ax : Kore.Axiom) := (appHeadsOf ax.pattern).any fun
    | ("inj", [a, b]) => pairs.contains (a, b)
    | _ => false
  let laws := (Spec.injAxioms hypothetical ++ Spec.ctorApartAxioms hypothetical).filter usesPair
  (axioms ++ laws).map fun ax =>
    KoreAML.trAxiom syms aliases ⟨0, "conditioned", ax⟩

/-- Reuse the text's buckets and check the extra assumptions only in the conditional search. -/
def conditionedIndex (I : TieIndex) (laws : List KoreAML.Item) : TieIndex :=
  let extra := index (kgroups [("conditioned", laws)])
  ⟨I.groups ++ extra.groups, I.sources ++ extra.sources⟩

/-- The constructor entailment from the text and the listed model condition (kk:t423-unstated-fact-conditional-end).
A missing declaration or any other premise outside those sources still prevents a witness. -/
theorem conditionedCons_sound {Rs Cs Hs k} {X : ConsIndex} {ps : List SubsortPair}
    {it : KoreAML.Item} {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (h : (consWitnessIdx (conditionedIndex (index (kgroups (groups Rs Cs k)))
      (subsortConditions k ps)) X it).isSome = true)
    (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hcond : ∀ s ∈ subsortConditions k ps, I ⊧ᴵ s.pat) : I ⊧ᴵ it.pat := by
  let G := groups Rs Cs k ++ [("conditioned", subsortConditions k ps)]
  have he : conditionedIndex (index (kgroups (groups Rs Cs k))) (subsortConditions k ps) =
      index (kgroups G) := by simp [G, conditionedIndex, kgroups, index, List.map_append]
  rw [he, consWitnessIdx_eq] at h
  apply consEntailed_sound h (KoreAML.defOK_of (sat_definedness hI))
  intro φ hφ
  rw [certifyG_kgroups] at hφ
  apply certify1_sound hφ
  intro s hs
  change s ∈ (groups Rs Cs k ++ _).flatMap _ at hs
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hs
  exact hs.elim (sat_textSentences hI s) (hcond s)

/-- Classify the cons items left without a text witness. Check each distinct set of missing
pairs once as a source index, and return the results in the original item order. -/
def classifyMissingCons (k : Kore.Definition) (I : TieIndex) (X : ConsIndex)
    (items : List KoreAML.Item) : List (KoreAML.Item × List SubsortPair) :=
  let rel := Spec.subsortRel k
  let rows := items.map fun it =>
    (it, (missingInjections rel it.pat).mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)))
  let keys := (rows.map Prod.snd).eraseDups.filter (!·.isEmpty)
  let indices := keys.map fun ps => (ps, conditionedIndex I (subsortConditions k ps))
  rows.map fun (it, ps) =>
    let proved := indices.any fun (key, idx) => key == ps && (consWitnessIdx idx X it).isSome
    (it, if proved then ps else [])

/-- Every conditioned row reported by the classifier holds in each model of the text that
satisfies the injection laws for exactly the subsort pairs printed on that row. -/
theorem classifyMissingCons_sound {Rs Cs Hs k} {X : ConsIndex} {items : List KoreAML.Item}
    {it : KoreAML.Item} {ps : List SubsortPair} (hne : ps ≠ [])
    (h : (it, ps) ∈ classifyMissingCons k (index (kgroups (groups Rs Cs k))) X items)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hcond : ∀ s ∈ subsortConditions k ps, I ⊧ᴵ s.pat) : I ⊧ᴵ it.pat := by
  obtain ⟨⟨j, qs⟩, _, hr⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, hr⟩ := hr
  split at hr
  · rename_i hw
    obtain rfl := hr
    obtain ⟨_, hm, hw⟩ := List.any_eq_true.mp hw
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨he, hw⟩ := Bool.and_eq_true_iff.mp hw
    obtain rfl := beq_iff_eq.mp he
    apply conditionedCons_sound (X := X) _ hI hcond
    simpa using hw
  · exact (hne hr.symm).elim

end KCore.TieCheck
