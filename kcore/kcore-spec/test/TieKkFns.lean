/-
  The function equations of kore.k's text as kompile wrote it
  (`examples/ref-kk/RefKk/definition.kore`, user module `KORE`), layer 2 of the tie (C14), on the
  literals `kore` and `defn`. Nothing here reads `Parse.parse` or `emit`. Run from the package
  root: `lake env lean test/TieKkFns.lean`.

  - `fnText`: the account's 350 function-equation sentences (test/TieKk.lean, `classes`), in the
    order of Γ's items (`fnItems`, `TiePair.gammaPats`): the j-th is the equation of the j-th clause,
    found by its head symbol and priority.
  - `fns_same`: at 339 positions (`goodPos`) the item and the sentence's translation are one
    pattern up to one renaming of a free variable (`TiePair.sameB`), decided by ranges of 20.
  - `fns_entailed` (E): Γ entails the sentence at each of these 339 positions, for every H;
    `fns_from_text` (the converse): the item at each of them is a consequence of its sentence.
  - `fns_positions`: the 339 shown positions and the 11 others are the 350. At the 11 others the
    two are not one pattern up to `sameB`'s renamings (evaluated natively; not stated as a kernel
    decision: `sameB`'s failing search tries every renaming of `renCands` on patterns of up to
    17579 nodes);
    each is the `[owise]` equation of a function (positions 33 `cmp` 536, 51 `ensure` 563, 119 `hookOp` 605, 121 `injOk` 641, 145 `isElem` 671,
    178 `match` 756, 184 `matchCol` 771, 197 `mkInj` 786, 207 `orW` 799, 250 `tag` 879, 259 `tf` 894).
    Each is the item up to the order of the operands of its sorted disjunctions and the names of
    its variables (`TieAlpha.acEqB`): the exclusion lists the other equations' conditions in
    another order, or binds its variables under other keys. These 11 are tied in
    `test/TieKkOwise.lean`. kk/tie-data.py writes the positions from the text.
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

/-- The text's function equations, in the order of Γ's items. -/
-- kk/tie-data.py: BEGIN fnText
noncomputable def fnText : List AxiomDecl :=
  [U.ax510, U.ax511, U.ax512, U.ax513, U.ax514, U.ax515, U.ax516, U.ax517, U.ax518, U.ax519, U.ax520,
   U.ax521, U.ax522, U.ax523, U.ax524, U.ax525, U.ax526, U.ax527, U.ax528, U.ax530, U.ax531, U.ax532,
   U.ax533, U.ax534, U.ax535, U.ax537, U.ax538, U.ax539, U.ax540, U.ax541, U.ax542, U.ax543, U.ax544,
   U.ax536, U.ax545, U.ax546, U.ax547, U.ax548, U.ax549, U.ax550, U.ax551, U.ax552, U.ax553, U.ax556,
   U.ax557, U.ax558, U.ax559, U.ax560, U.ax561, U.ax562, U.ax564, U.ax563, U.ax565, U.ax566, U.ax567,
   U.ax568, U.ax569, U.ax570, U.ax571, U.ax572, U.ax573, U.ax574, U.ax575, U.ax576, U.ax577, U.ax578,
   U.ax579, U.ax580, U.ax581, U.ax582, U.ax585, U.ax586, U.ax587, U.ax588, U.ax589, U.ax590, U.ax591,
   U.ax592, U.ax593, U.ax594, U.ax595, U.ax598, U.ax599, U.ax600, U.ax601, U.ax602, U.ax603, U.ax604,
   U.ax606, U.ax607, U.ax608, U.ax609, U.ax610, U.ax611, U.ax612, U.ax613, U.ax614, U.ax615, U.ax616,
   U.ax617, U.ax618, U.ax619, U.ax620, U.ax621, U.ax622, U.ax623, U.ax624, U.ax625, U.ax626, U.ax627,
   U.ax628, U.ax629, U.ax630, U.ax631, U.ax632, U.ax633, U.ax634, U.ax635, U.ax636, U.ax605, U.ax640,
   U.ax641, U.ax642, U.ax643, U.ax644, U.ax645, U.ax646, U.ax647, U.ax648, U.ax649, U.ax650, U.ax651,
   U.ax652, U.ax653, U.ax654, U.ax655, U.ax656, U.ax657, U.ax658, U.ax659, U.ax660, U.ax661, U.ax662,
   U.ax672, U.ax673, U.ax671, U.ax735, U.ax736, U.ax737, U.ax738, U.ax739, U.ax740, U.ax741, U.ax742,
   U.ax743, U.ax744, U.ax745, U.ax746, U.ax747, U.ax748, U.ax749, U.ax750, U.ax751, U.ax752, U.ax753,
   U.ax754, U.ax755, U.ax757, U.ax758, U.ax759, U.ax760, U.ax761, U.ax762, U.ax763, U.ax764, U.ax765,
   U.ax766, U.ax767, U.ax756, U.ax768, U.ax769, U.ax770, U.ax772, U.ax773, U.ax771, U.ax774, U.ax775,
   U.ax776, U.ax777, U.ax778, U.ax779, U.ax782, U.ax783, U.ax784, U.ax785, U.ax787, U.ax788, U.ax786,
   U.ax789, U.ax790, U.ax791, U.ax792, U.ax793, U.ax794, U.ax797, U.ax798, U.ax800, U.ax799, U.ax801,
   U.ax802, U.ax803, U.ax804, U.ax805, U.ax806, U.ax807, U.ax808, U.ax809, U.ax811, U.ax810, U.ax812,
   U.ax813, U.ax814, U.ax815, U.ax816, U.ax851, U.ax852, U.ax853, U.ax854, U.ax860, U.ax861, U.ax862,
   U.ax863, U.ax866, U.ax868, U.ax869, U.ax870, U.ax871, U.ax872, U.ax873, U.ax874, U.ax875, U.ax876,
   U.ax877, U.ax878, U.ax880, U.ax881, U.ax882, U.ax883, U.ax884, U.ax885, U.ax879, U.ax886, U.ax887,
   U.ax888, U.ax889, U.ax890, U.ax891, U.ax892, U.ax893, U.ax894, U.ax895, U.ax896, U.ax897, U.ax898,
   U.ax899, U.ax900, U.ax901, U.ax902, U.ax903, U.ax905, U.ax904, U.ax906, U.ax907, U.ax908, U.ax909,
   U.ax910, U.ax911, U.ax912, U.ax913, U.ax914, U.ax915, U.ax916, U.ax917, U.ax688, U.ax696, U.ax695,
   U.ax694, U.ax693, U.ax704, U.ax703, U.ax718, U.ax717, U.ax700, U.ax699, U.ax666, U.ax665, U.ax687,
   U.ax686, U.ax675, U.ax674, U.ax724, U.ax723, U.ax683, U.ax682, U.ax685, U.ax684, U.ax690, U.ax689,
   U.ax692, U.ax691, U.ax679, U.ax678, U.ax681, U.ax680, U.ax726, U.ax725, U.ax728, U.ax727, U.ax698,
   U.ax697, U.ax732, U.ax731, U.ax668, U.ax667, U.ax712, U.ax711, U.ax706, U.ax705, U.ax722, U.ax721,
   U.ax677, U.ax676, U.ax702, U.ax701, U.ax714, U.ax713, U.ax716, U.ax715, U.ax710, U.ax709, U.ax730,
   U.ax729, U.ax708, U.ax707, U.ax670, U.ax669, U.ax664, U.ax663, U.ax720, U.ax719]

theorem fnText_length : fnText.length = 350 ∧ (TiePair.gammaPats c).length = 350 := by decide +kernel
-- kk/tie-data.py: END fnText

/-- The item at position j and the sentence's translation are one pattern up to `sameB`. -/
noncomputable def fnSame (j : Nat) : Bool :=
  match (TiePair.gammaPats c)[j]?, fnText[j]? with
  | some g, some ad => TiePair.sameB g (trS ad).pat
  | _, _ => false

/-- The positions shown by `fnSame`. -/
-- kk/tie-data.py: BEGIN goodPos
def goodPos : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54,
    55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103,
    104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 123, 124, 125,
    126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 146,
    147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166,
    167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 180, 181, 182, 183, 185, 186, 187, 188,
    189, 190, 191, 192, 193, 194, 195, 196, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210,
    211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230,
    231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 251,
    252, 253, 254, 255, 256, 257, 258, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
    273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292,
    293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312,
    313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332,
    333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349]

theorem fns_0 : ((goodPos.drop 0).take 20).all fnSame = true := by decide +kernel
theorem fns_20 : ((goodPos.drop 20).take 20).all fnSame = true := by decide +kernel
theorem fns_40 : ((goodPos.drop 40).take 20).all fnSame = true := by decide +kernel
theorem fns_60 : ((goodPos.drop 60).take 20).all fnSame = true := by decide +kernel
theorem fns_80 : ((goodPos.drop 80).take 20).all fnSame = true := by decide +kernel
theorem fns_100 : ((goodPos.drop 100).take 20).all fnSame = true := by decide +kernel
theorem fns_120 : ((goodPos.drop 120).take 20).all fnSame = true := by decide +kernel
theorem fns_140 : ((goodPos.drop 140).take 20).all fnSame = true := by decide +kernel
theorem fns_160 : ((goodPos.drop 160).take 20).all fnSame = true := by decide +kernel
theorem fns_180 : ((goodPos.drop 180).take 20).all fnSame = true := by decide +kernel
theorem fns_200 : ((goodPos.drop 200).take 20).all fnSame = true := by decide +kernel
theorem fns_220 : ((goodPos.drop 220).take 20).all fnSame = true := by decide +kernel
theorem fns_240 : ((goodPos.drop 240).take 20).all fnSame = true := by decide +kernel
theorem fns_260 : ((goodPos.drop 260).take 20).all fnSame = true := by decide +kernel
theorem fns_280 : ((goodPos.drop 280).take 20).all fnSame = true := by decide +kernel
theorem fns_300 : ((goodPos.drop 300).take 20).all fnSame = true := by decide +kernel
theorem fns_320 : (goodPos.drop 320).all fnSame = true := by decide +kernel

theorem fns_same : goodPos.all fnSame = true :=
  tieAll_whole (p := fnSame) <|
    tieAll_range (a := 0) (n := 20) fns_0 <|
    tieAll_range (a := 20) (n := 20) fns_20 <|
    tieAll_range (a := 40) (n := 20) fns_40 <|
    tieAll_range (a := 60) (n := 20) fns_60 <|
    tieAll_range (a := 80) (n := 20) fns_80 <|
    tieAll_range (a := 100) (n := 20) fns_100 <|
    tieAll_range (a := 120) (n := 20) fns_120 <|
    tieAll_range (a := 140) (n := 20) fns_140 <|
    tieAll_range (a := 160) (n := 20) fns_160 <|
    tieAll_range (a := 180) (n := 20) fns_180 <|
    tieAll_range (a := 200) (n := 20) fns_200 <|
    tieAll_range (a := 220) (n := 20) fns_220 <|
    tieAll_range (a := 240) (n := 20) fns_240 <|
    tieAll_range (a := 260) (n := 20) fns_260 <|
    tieAll_range (a := 280) (n := 20) fns_280 <|
    tieAll_range (a := 300) (n := 20) fns_300 <|
    fns_320
-- kk/tie-data.py: END goodPos

-- kk/tie-data.py: BEGIN shown
/-- The positions the tie shows: those of `goodPos`; the others are tied in test/TieKkOwise.lean. -/
def shownPos : List Nat := goodPos

theorem shown_good {j : Nat} (hj : j ∈ shownPos) : j ∈ goodPos := hj
-- kk/tie-data.py: END shown

/-- At a shown position the item and the sentence are satisfied by the same interpretations. -/
theorem shown_iff {j : Nat} (hj : j ∈ shownPos) : ∃ g ad, (TiePair.gammaPats c)[j]? = some g ∧
    fnText[j]? = some ad ∧ ∀ {M : Type} {I : Interpretation KoreAML.Sym M}, (I ⊧ᴵ (trS ad).pat) ↔ (I ⊧ᴵ g) := by
  have h := List.all_eq_true.mp fns_same j (shown_good hj)
  unfold fnSame at h
  cases hg : (TiePair.gammaPats c)[j]? with
  | none => rw [hg] at h; cases h
  | some g =>
    cases ha : fnText[j]? with
    | none => rw [hg, ha] at h; cases h
    | some ad =>
      rw [hg, ha] at h
      exact ⟨g, ad, rfl, rfl, fun {M I} => TiePair.sameB_iff h⟩

/-- **E for the shown function equations**: Γ entails the sentence at each shown position, for
every H. -/
theorem fns_entailed (H : HookParams) : ∀ j ∈ shownPos, ∀ ad, fnText[j]? = some ad → Γ (cH H) ⊧ (trS ad).pat := by
  intro j hj ad had M _ I hI
  obtain ⟨g, ad', hg, ha, hiff⟩ := shown_iff hj
  rw [had, Option.some.injEq] at ha
  subst ha
  refine hiff.mpr ?_
  obtain ⟨it, hit, rfl⟩ : ∃ it ∈ fnItems c, it.pat = g := by
    unfold TiePair.gammaPats at hg
    rw [List.getElem?_map] at hg
    cases h : (fnItems c)[j]? with
    | none => rw [h] at hg; cases hg
    | some it => rw [h] at hg; exact ⟨it, List.mem_of_getElem? h, Option.some.inj hg⟩
  exact hI _ (Or.inl (Or.inl (Or.inr (Or.inl ⟨it, by rw [TiePair.fnItems_withHooks]; exact hit, rfl⟩))))

/-- **The converse at the shown positions**: the item at each is a consequence of its sentence,
for every H. -/
theorem fns_from_text (H : HookParams) : ∀ j ∈ shownPos, ∀ it, (fnItems (cH H))[j]? = some it →
    ∃ ad, fnText[j]? = some ad ∧ (itemsPremises [trS ad] ⊧ it.pat) := by
  intro j hj it hit
  rw [TiePair.fnItems_withHooks] at hit
  obtain ⟨g, ad, hg, ha, hiff⟩ := shown_iff hj
  have : g = it.pat := by
    unfold TiePair.gammaPats at hg
    rw [List.getElem?_map, hit] at hg
    exact (Option.some.inj hg).symm
  subst this
  exact ⟨ad, ha, fun {M} _ {I} hI => hiff.mp (hI _ (Or.inl ⟨trS ad, List.mem_singleton_self _, rfl⟩))⟩

-- kk/tie-data.py: BEGIN positions
/-- The shown and the open positions are all 350. -/
theorem fns_positions : (([33, 51, 119, 121, 145, 178, 184, 197, 207, 250, 259] ++ shownPos).isPerm (List.range 350)) = true := by
  decide +kernel
-- kk/tie-data.py: END positions

end KCore.TieKk

#print axioms KCore.TieKk.fns_entailed
#print axioms KCore.TieKk.fns_from_text
