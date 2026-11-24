/-
  kk:t34-collection-values `[ruling.kore]` (2)(c), written as a schema over n and m (lane L23).

  **Not joined to `spec` yet.** `collDistinctSentences` is the schema `Spec.hookSpec` is to hold
  beside t405's (as `dvStringSentences` is held); it is kept out until it is shown to hold in the
  model the other collection sentences are read in, so that spec states no unmodelled schema.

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

/-- The `i`-th item variable of a side (`"E"` or `"F"`): `Ei:SortKItem{}`; for a map its key and
value variables are `collItemVar (side ++ "K") i` and `collItemVar (side ++ "V") i`. -/
def collItemVar (side : String) (i : Nat) : Kore.Pattern := evP s!"{side}{i}" kItemSort

/-- `ELEM{}(Ei)`, for MAP.Map `ELEM{}(Ki, Vi)`, at the side's `i`-th variables. -/
def collItemAt (c : CollAt) (side : String) (i : Nat) : Kore.Pattern :=
  if c.dom = "MAP.Map" then app0 c.elem [collItemVar (side ++ "K") i, collItemVar (side ++ "V") i]
  else app0 c.elem [collItemVar side i]

/-- `Tn` from the item `i` on: `collTermFrom c side i n` is `CONCAT{}(ELEM{}(Ei), … CONCAT{}(
ELEM{}(E(i+n-1)), UNIT{}()))`, and `UNIT{}()` at `n = 0`. -/
def collTermFrom (c : CollAt) (side : String) : Nat → Nat → Kore.Pattern
  | _, 0 => app0 c.unit []
  | i, n + 1 => app0 c.concat [collItemAt c side i, collTermFrom c side (i + 1) n]

/-- `Tn(E1, ..., En)` at a side's variables. -/
def collTerm (c : CollAt) (side : String) (n : Nat) : Kore.Pattern := collTermFrom c side 1 n

/-- "A conjunction or disjunction of one pattern below is that pattern." -/
def andOne (S : Kore.KSort) : List Kore.Pattern → Kore.Pattern
  | [p] => p
  | ps => .and S ps

def orOne (S : Kore.KSort) : List Kore.Pattern → Kore.Pattern
  | [p] => p
  | ps => .or S ps

/-- `Q`: the `i`-th item of side `a` is the `j`-th of side `b`, at the sort `S`. -/
def collSameItem (c : CollAt) (a : String) (i : Nat) (b : String) (j : Nat) : Kore.Pattern :=
  let q (x y : Kore.Pattern) : Kore.Pattern := .equals kItemSort c.S x y
  if c.dom = "MAP.Map" then
    .and c.S [q (collItemVar (a ++ "K") i) (collItemVar (b ++ "K") j),
              q (collItemVar (a ++ "V") i) (collItemVar (b ++ "V") j)]
  else q (collItemVar a i) (collItemVar b j)

/-- `P`: the two terms are one collection. -/
def collSame (c : CollAt) (n m : Nat) : Kore.Pattern :=
  let ix (k : Nat) : List Nat := (List.range k).map (· + 1)
  if n = 0 ∧ m = 0 then .top c.S
  else if n = 0 ∨ m = 0 then .bottom c.S
  else if c.dom = "LIST.List" then
    if n = m then andOne c.S ((ix n).map fun i => collSameItem c "E" i "F" i) else .bottom c.S
  else
    andOne c.S (((ix n).map fun i => orOne c.S ((ix m).map fun j => collSameItem c "E" i "F" j)) ++
      ((ix m).map fun j => orOne c.S ((ix n).map fun i => collSameItem c "F" j "E" i)))

/-- kk:t34-collection-values `[ruling.kore]` (2)(c), entry.toml:53, at `n` and `m`:
`axiom{} \implies{S}(\and{S}(Tn(E1, ..., En), Tm(F1, ..., Fm)), P)`. -/
def collDistinctAx (c : CollAt) (n m : Nat) : Kore.Axiom :=
  ⟨[], .implies c.S (.and c.S [collTerm c "E" n, collTerm c "F" m]) (collSame c n m), []⟩

/-- The schema: (c) at every collection of the text (`collAts`) and every `n` and `m`. -/
def collDistinctSentences (k : Kore.Definition) : Premises KoreAML.Sym := fun φ =>
  ∃ c ∈ collAts k, ∃ n m : Nat,
    φ = (readingItem k "kk:t34-collection-values" (collDistinctAx c n m)).pat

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
