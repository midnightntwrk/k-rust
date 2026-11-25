/-
  kk:t34-collection-values `[ruling.kore]` (2)(c), written as a schema over n and m (lane L23).

  **In spec.** `Spec.collDistinctSentences` (KcoreSpec/Spec.lean, with the definitions it is made
  of) is a disjunct of `Spec.hookSpec`, beside t405's schemas, at every collection of the text by
  hook (`Spec.collAts`), as (2)(a) and (b) are. It is proved in the standard interpretation at a
  collection of the semantics, a `CollSig` (`CollDistinctModel.collDistinctModel`, with the image
  `CollDistinctImage.collDistinctImage`). It is not yet linked to `collAts`: no lemma says that a
  `CollAt` of the text is read as a `CollSig` (ticket coll-text-link, which is open for (a) and
  (b) alike). This file keeps the ruling's words and the tests of the forms.

  The ruling's words (krs/semantics/kore/texts/t34-collection-values/entry.toml:50, 53):
  "Write T0 for UNIT{}(), and Tn(E1, ..., En) for CONCAT{}(ELEM{}(E1:SortKItem{}), T(n-1)(E2, ...,
  En)), with E1, ..., En element variables of SortKItem{}; for MAP.Map, ELEM{}(Ki:SortKItem{},
  Vi:SortKItem{}) in place of ELEM{}(Ei:SortKItem{}). A conjunction or disjunction of one pattern
  below is that pattern."
  "(c) Different collections, different elements: for every n and m, axiom{} \implies{S}(\and{S}(
  Tn(E1, ..., En), Tm(F1, ..., Fm)), P), where P says that the two are one collection. With Q(E, F)
  for \equals{SortKItem{}, S}(E, F), and for MAP.Map Q((K, V), (K', V')) for \and{S}(\equals{
  SortKItem{}, S}(K, K'), \equals{SortKItem{}, S}(V, V')): P is \top{S}() where n and m are 0, and
  \bottom{S}() where one of them is 0 and the other not. Otherwise, for LIST.List, P is
  \bottom{S}() where n and m differ and \and{S}(Q(E1, F1), ..., Q(En, Fn)) where they are equal:
  the same items in the same order. For SET.Set and MAP.Map, P is \and{S}(R1, ..., Rn, R'1, ...,
  R'm), with Ri the disjunction \or{S}(Q(Ei, F1), ..., Q(Ei, Fm)) and R'j the disjunction
  \or{S}(Q(Fj, E1), ..., Q(Fj, En)): the same items (pairs), whatever their order and however
  often written. P is a predicate, so the sentence states that the two terms have no element in
  common unless they are one collection. An infinite schema, one sentence for each n and m".
-/
import KcoreSpec.Spec

set_option autoImplicit false

namespace KCore.Spec

open ML KoreAML

section Tests

private def S : Kore.KSort := namedSort "SortC"
private def lst : CollAt := ⟨"LIST.List", S, "u", "e", "c"⟩
private def set : CollAt := ⟨"SET.Set", S, "u", "e", "c"⟩
private def map : CollAt := ⟨"MAP.Map", S, "u", "e", "c"⟩
private def v (n : String) : Kore.Pattern := evP n kItemSort
private def q (x y : Kore.Pattern) : Kore.Pattern := .equals kItemSort S x y

/-- `T1(E)` is `CONCAT(ELEM(E), UNIT)`, not `ELEM(E)`. -/
example : collTerm set "E" 1 = app0 "c" [app0 "e" [v "E1"], app0 "u" []] := by decide
example : collSame lst 0 0 = .top S ∧ collSame set 0 2 = .bottom S ∧ collSame map 1 0 = .bottom S := by decide
/-- A list: other lengths are apart; one length, the items in order. -/
example : collSame lst 1 2 = .bottom S ∧ collSame lst 1 1 = q (v "E1") (v "F1") ∧
    collSame lst 2 2 = .and S [q (v "E1") (v "F1"), q (v "E2") (v "F2")] := by decide
/-- A set: each item of one is an item of the other, both ways. -/
example : collSame set 1 2 = .and S [.or S [q (v "E1") (v "F1"), q (v "E1") (v "F2")],
    q (v "F1") (v "E1"), q (v "F2") (v "E1")] := by decide
/-- A map: the pairs. -/
example : collSame map 1 1 =
    .and S [.and S [q (v "EK1") (v "FK1"), q (v "EV1") (v "FV1")],
            .and S [q (v "FK1") (v "EK1"), q (v "FV1") (v "EV1")]] := by decide

end Tests

end KCore.Spec
