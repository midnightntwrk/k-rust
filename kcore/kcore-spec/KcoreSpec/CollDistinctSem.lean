/-
  kk:t34-collection-values `[ruling.kore]` (2)(c), read in an interpretation (lane L23c).

  `Spec.collDistinctAx c n m` is a schema over `n` and `m`. `CollDistinct` is what the whole schema
  says of an interpretation, as one statement over lists of items: an element of the collection sort
  that two terms `Tn(ē)` and `Tm(f̄)` both hold has the two terms' items the same, for the kind
  (`SameItems`). It is over names, as `CollEntail.noJunkPat` is, so it is one predicate for the
  text's sentences (items of `SortKItem{}`) and for the standard interpretation (items of the
  collection's key and value sorts).

  **State of the proofs.** `CollDistinctImage` (the schema's image is this predicate) is proved in
  KcoreSpec/CollDistinctImage.lean (`collDistinctImage`). `CollDistinctModel`
  (KcoreSpec/CollDistinctModel.lean: the standard interpretation satisfies it at each list, set and map; the list case is proved there) is stated as a
  proposition, to be replaced by its theorem; nothing reads it as proved.
-/
import KcoreSpec.CollDistinct
import KcoreSpec.FaithfulColl

set_option autoImplicit false

namespace KCore
namespace CollDistinctSem

open ML Faithful
open KoreAML (DefOK IsSort)
open KoreAML.Cons (sortP)

variable {M : Type}

/-- The elements the term `Tn` holds at the items `xs`, each item the list of its `ELEM`'s
arguments (`[x]`, for a map `[k, v]`): `T0` is `u()`, and `T(n+1)(x, x̄)` is
`cc(e(x), Tn(x̄))`, the applications read as `SymE` reads them. -/
def TermHolds (I : Interpretation KoreAML.Sym M) (u e cc : String) : List (List M) → M → Prop
  | [], a => SymE I u [] a
  | x :: xs, a => ∃ el b, SymE I e x el ∧ TermHolds I u e cc xs b ∧ SymE I cc [el, b] a

/-- The ruling's `P`, "the two are one collection": for a list, "the same items in the same order";
for a set and a map, "the same items (pairs), whatever their order and however often written".
No case on the lengths: at no item on both sides it holds, and at no item on one side only it
fails, as the ruling's `\top{S}()` and `\bottom{S}()` do. -/
def SameItems (list : Bool) (xs ys : List (List M)) : Prop :=
  if list then xs = ys else (∀ x ∈ xs, x ∈ ys) ∧ (∀ y ∈ ys, y ∈ xs)

/-- The items a term is stated at: each has one element of each sort of `Ks`, in order. -/
def ItemsOf [Inhabited M] (I : Interpretation KoreAML.Sym M) (Ks : List String) (xs : List (List M)) : Prop :=
  ∀ x ∈ xs, All2 (fun K a => InS I K a) Ks x

/-- **(2)(c) in an interpretation.** For all items `xs` and `ys` of the sorts `Ks` (so for every
`n` and `m`), an element of the sort `S` that `Tn(xs)` and `Tm(ys)` both hold makes `xs` and `ys`
the same items. `list` is whether the collection is a list; `Ks` is `[K]`, for a map `[K, V]`. -/
def CollDistinct [Inhabited M] (I : Interpretation KoreAML.Sym M) (list : Bool) (S : String) (Ks : List String)
    (u e cc : String) : Prop :=
  ∀ xs ys : List (List M), ItemsOf I Ks xs → ItemsOf I Ks ys →
    ∀ a, InS I S a → TermHolds I u e cc xs a → TermHolds I u e cc ys a → SameItems list xs ys

/-- The item sorts of the ruled sentence: `SortKItem{}`, twice for MAP.Map. -/
def itemSorts (c : Spec.CollAt) : List String :=
  if c.dom = "MAP.Map" then ["KItem", "KItem"] else ["KItem"]

/-- A sort name the interpretation reads as one sort: its symbol is one element, a sort. -/
def SortNamed (I : Interpretation KoreAML.Sym M) (S : String) : Prop :=
  ∃ σ, IsSort I σ ∧ ∀ (ev : Valuation M) a, (sortP S).interpret I ev a ↔ a = σ

/-- **The image of the schema (statement; proved as `collDistinctImage` in
KcoreSpec/CollDistinctImage.lean).** In a model of definedness and of
`\ceil`'s definition that reads the collection's sort `Sort{S}{}` and `SortKItem{}` as sorts, and
where no alias has the name of the unit, element or concatenation symbol: the image of
`Spec.collDistinctAx c n m` holds for every `n` and `m` exactly when `CollDistinct` holds at the
collection's names. The hypotheses are the ones the translation's lemmas read (`interp_sEquals`,
the alias branch of `tr`); none is about the collection. -/
def CollDistinctImage : Prop :=
  ∀ {M : Type} [Inhabited M] (I : Interpretation KoreAML.Sym M), DefOK I → (I ⊧ᴵ KoreAML.ceilDefItem.pat) →
    ∀ (decls : List KoreAML.SymbolDecl) (aliases : List String) (key : String) (c : Spec.CollAt) (S : String),
    c.S = Spec.namedSort ("Sort" ++ S) → SortNamed I S → SortNamed I "KItem" →
    aliases.contains c.unit = false → aliases.contains c.elem = false → aliases.contains c.concat = false →
    ((∀ n m : Nat, I ⊧ᴵ (KoreAML.trAxiom decls aliases ⟨0, key, Spec.collDistinctAx c n m⟩).pat) ↔
      CollDistinct I (decide (c.dom = "LIST.List")) S (itemSorts c) c.unit c.elem c.concat)

end CollDistinctSem
end KCore
