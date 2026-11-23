/-
  The no-junk sentences of kore.k's text as kompile wrote it
  (`examples/ref-kk/RefKk/definition.kore`, user module `KORE`), layer 2 of the tie (C14), on the
  literals `kore` and `defn`. Nothing here reads `Parse.parse` or `emit`. Run from the package
  root: `lake env lean test/TieKkNoJunk.lean`.

  The account's 28 no-junk sentences (test/TieKk.lean, `classes`), each entailed by Γ for every H:
  - `nojunk_items`: the 22 of the sorts with generators other than KItem are the patterns of
    Γ's constructor items;
  - `nojunk_trivial_entailed`: the 5 of the sorts without constructors (Bool, Float, Int, KConfigVar,
    String: 352, 355, 361, 364, 375) are `\or{S}(\top{S}(), \bottom{S}())`, valid in any model
    of definedness;
  - `nojunk_kitem_entailed`: KItem's (365) is Γ's item over the same generators in another order.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieKk

open KCore ML Faithful KoreAML

kore_term kore from "examples/ref-kk/RefKk/definition.kore"
definition_of defn from "examples/ref-kk/RefKk/definition.kore"
user_axioms U from "examples/ref-kk/RefKk/definition.kore" module "KORE"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

/-- The no-junk sentences that are Γ's constructor items. -/
-- kk/tie-data.py: BEGIN njItems
noncomputable def njItems : List AxiomDecl :=
    [U.ax379, U.ax381, U.ax382, U.ax384, U.ax385, U.ax386, U.ax387, U.ax388, U.ax390, U.ax391, U.ax394,
     U.ax395, U.ax396, U.ax397, U.ax398, U.ax399, U.ax400, U.ax401, U.ax402, U.ax403, U.ax405, U.ax406,
     U.ax407, U.ax408]
-- kk/tie-data.py: END njItems

/-- **No junk of the sorts with generators other than KItem**: the translation of each text
sentence is the pattern of one of Γ's constructor items. -/
theorem nojunk_items : njItems.all (fun ad => (consItemsK c).any (·.pat == (trS ad).pat)) = true := by
  decide +kernel

theorem nojunk_items_entailed (H : HookParams) : ∀ ad ∈ njItems, Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  obtain ⟨it, hit, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp nojunk_items ad had)
  exact sat_cons hI (Or.inl ⟨it, hit, (beq_iff_eq.mp he)⟩)

def orTopBot (S : P) : P := conjList [] ⇒ (sOr S (sTop S) (sBot S) ≡ inhOf S)

theorem orTopBot_valid {M : Type} {I : Interpretation KoreAML.Sym M} (hD : DefOK I) {S : P}
    (hS : S.isFreeEvar topVar = false) : I ⊧ᴵ orTopBot S := by
  intro e m
  unfold orTopBot
  rw [interpret_impl]
  intro _
  rw [interp_equal hD]
  intro a
  rw [interp_sOr, interp_sTop hD hS]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩

-- kk/tie-data.py: BEGIN trivial
theorem nj380 : (trS U.ax380).pat = orTopBot (sym (.sort "SortBool")) := by decide +kernel
theorem nj383 : (trS U.ax383).pat = orTopBot (sym (.sort "SortFloat")) := by decide +kernel
theorem nj389 : (trS U.ax389).pat = orTopBot (sym (.sort "SortInt")) := by decide +kernel
theorem nj392 : (trS U.ax392).pat = orTopBot (sym (.sort "SortKConfigVar")) := by decide +kernel
theorem nj404 : (trS U.ax404).pat = orTopBot (sym (.sort "SortString")) := by decide +kernel

/-- **E for the sorts without constructors**: entailed by Γ (by any theory with definedness), for
every H. -/
theorem nojunk_trivial_entailed (H : HookParams) :
    ∀ ad ∈ [U.ax380, U.ax383, U.ax389, U.ax392, U.ax404], Γ (cH H) ⊧ (trS ad).pat := by
  intro ad had M _ I hI
  have hD := defOK hI
  simp only [List.mem_cons, List.not_mem_nil, or_false] at had
  rcases had with rfl | rfl | rfl | rfl | rfl
  · rw [nj380]; exact orTopBot_valid hD rfl
  · rw [nj383]; exact orTopBot_valid hD rfl
  · rw [nj389]; exact orTopBot_valid hD rfl
  · rw [nj392]; exact orTopBot_valid hD rfl
  · rw [nj404]; exact orTopBot_valid hD rfl
-- kk/tie-data.py: END trivial

-- kk/tie-data.py: BEGIN kitem
noncomputable abbrev njKItem : AxiomDecl := U.ax393
-- kk/tie-data.py: END kitem

/-- KItem's (`njKItem`) is the item over KItem's generators in the text's order (`gensInOrder`), the
same generators as `Semantics.gens` lists, in another order. -/
theorem nojunk_kitem_order : (trS njKItem).pat =
    (KoreAML.Cons.noJunkItem (c.sortName Srt.kitem) ((gensInOrder c defn.pres Srt.kitem).map (Gen.toK c))).pat := by
  decide +kernel
theorem nojunk_kitem_members :
    ((gensInOrder c defn.pres Srt.kitem).map (Gen.toK c)).isPerm ((c.gens Srt.kitem).map (Gen.toK c)) = true := by
  decide +kernel

/-- **E for `njKItem`**: Γ entails KItem's no-junk sentence, for every H (`noJunkItem_of_subset`). -/
theorem nojunk_kitem_entailed (H : HookParams) : Γ (cH H) ⊧ (trS njKItem).pat := by
  intro M _ I hI
  rw [nojunk_kitem_order]
  refine noJunkItem_of_subset (defOK hI) (gs := (c.gens Srt.kitem).map (Gen.toK c))
    (fun g hg => (List.isPerm_iff.mp nojunk_kitem_members).mem_iff.mpr hg) ?_
  exact sat_cons hI (Or.inl ⟨_, noJunkItem_mem (c := cH H) (N := Srt.kitem)
    (show Srt.kitem ∈ consSorts c by decide +kernel) (show (c.gens Srt.kitem).isEmpty = false by decide +kernel), rfl⟩)

end KCore.TieKk

#print axioms KCore.TieKk.nojunk_items_entailed
#print axioms KCore.TieKk.nojunk_trivial_entailed
#print axioms KCore.TieKk.nojunk_kitem_entailed
