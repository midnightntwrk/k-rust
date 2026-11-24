/-
  The collections' no-junk items of Γ, entailed by the text's sentence (lane L23).

  Γ states no junk in a collection sort as an inclusion in a least fixed point over the sorts'
  inhabitants (`Faithful.collNoJunk`):
  `⟦S⟧ ⊆ μX. unit ∨ concat(elem(⟦K⟧, ⟦V⟧), X)` (a map), `⟦S⟧ ⊆ μX. unit ∨ concat(elem(⟦K⟧), X)`
  (a set, a list). The text's theory states it as kk:t34-collection-values `[ruling.kore]` (2)(a)
  (entry.toml:51, `Spec.collMuAx`), whose image is
  `⊤ → (μX. unit ∨[S] (∃k:K. ∃v:V. concat(elem(k, v), X))) = ⟦S⟧` (`muPrem`).

  The entailment (`noJunk_entailed`), in every model of definedness: a set closed under Γ's body is
  closed under the sentence's body, because an element the sentence's body builds from `k` in K and
  `v` in V is built by Γ's from `⟦K⟧` and `⟦V⟧` (an application to a set is the union of the
  applications to its elements), and the sorted disjunction only adds the conjunct `⟦S⟧`. So the
  sentence's least fixed point lies in Γ's, and the sentence makes it the whole of `⟦S⟧`. No
  monotonicity, arity or functionality sentence is read.

  The patterns are over names, so the lemma is one for the library's and a definition's own
  collections alike; the checker certifies an item only where family 1 finds the premise among the
  text's sentences (`TieCheck.ConsDatum.collNoJunk`).
-/
import KcoreSpec.ClosedEntail

set_option autoImplicit false

namespace KCore
namespace CollEntail

open ML Faithful
open KoreAML (DefOK)
open KoreAML.Cons (sortP)

/-! ## The premise and the item -/

/-- A symbol applied to no sort argument, as the image of a hooked collection symbol is. -/
def symC (f : String) : KoreAML.P := KoreAML.sym (.symbol f)

/-- The element of Γ's fixed point: `elem(⟦K⟧, ⟦V⟧)` for a map, `elem(⟦K⟧)` otherwise. -/
def elemInh : Bool → String → String → String → KoreAML.P
  | true, K, V, e => KoreAML.appList (symC e) [KoreAML.inhOf (sortP K), KoreAML.inhOf (sortP V)]
  | false, K, _, e => KoreAML.appList (symC e) [KoreAML.inhOf (sortP K)]

/-- Γ's no-junk item of the collection sort `S` with unit `u`, element `e` and concatenation `cc`,
keys of `K` and, for a map (`map`), values of `V`. -/
def noJunkPat (map : Bool) (S K V u e cc : String) : KoreAML.P :=
  KoreAML.inhOf (sortP S) ⊆⊆
    .mu ⟨1⟩ (symC u ⋁ KoreAML.appList (symC cc) [elemInh map K V e, .svar ⟨1⟩])

/-- The sentence's step: `∃k:K. ∃v:V. concat(elem(k, v), X)` for a map, `∃k:K. concat(elem(k), X)`
otherwise; `X` at set variable 1, `k` and `v` at element variables 2 and 3. -/
def muStep : Bool → String → String → String → String → KoreAML.P
  | true, K, V, e, cc => KoreAML.sExists ⟨2⟩ (sortP K) (KoreAML.sExists ⟨3⟩ (sortP V)
      (KoreAML.appList (symC cc) [KoreAML.appList (symC e) [.evar ⟨2⟩, .evar ⟨3⟩], .svar ⟨1⟩]))
  | false, K, _, e, cc => KoreAML.sExists ⟨2⟩ (sortP K)
      (KoreAML.appList (symC cc) [KoreAML.appList (symC e) [.evar ⟨2⟩], .svar ⟨1⟩])

/-- The image of kk:t34-collection-values `[ruling.kore]` (2)(a) (`Spec.collMuAx`):
`⊤ → (μX. u ∨[S] step) = ⟦S⟧`. -/
def muPrem (map : Bool) (S K V u e cc : String) : KoreAML.P :=
  KoreAML.conjList [] ⇒
    (.mu ⟨1⟩ (KoreAML.sOr (sortP S) (symC u) (muStep map K V e cc)) ≡ KoreAML.inhOf (sortP S))

/-- Whether Γ's no-junk item of a collection of this kind has a value sort. -/
def kindHasVal : CollKind → Bool
  | .map | .rangeMap => true
  | _ => false

/-- Γ's item is `noJunkPat` at the semantics' names. -/
theorem collNoJunk_eq (c : Semantics) (k : CollSig) :
    collNoJunk c k = noJunkPat (kindHasVal k.kind) (c.sortName k.sort) (c.sortName k.key)
      (c.sortName (valSort k)) (c.symName k.unit) (c.symName k.elem) (c.symName k.concat) := by
  unfold collNoJunk noJunkPat
  cases k.kind <;> rfl

/-! ## Shape tests: the premise is the image of the ruled sentence, at each domain -/

section Tests

private def ks (n : String) : Kore.KSort := .ctor ⟨⟨"Sort" ++ n⟩⟩ []
private def img (ax : Kore.Axiom) : KoreAML.P := (KoreAML.trAxiom [] [] ⟨0, "t", ax⟩).pat

example : img (Spec.collMuAx ⟨"MAP.Map", ks "Map", "u", "e", "c"⟩) = muPrem true "Map" "KItem" "KItem" "u" "e" "c" := by
  decide
example : img (Spec.collMuAx ⟨"SET.Set", ks "Set", "u", "e", "c"⟩) = muPrem false "Set" "KItem" "" "u" "e" "c" := by
  decide
example : img (Spec.collMuAx ⟨"LIST.List", ks "List", "u", "e", "c"⟩) = muPrem false "List" "KItem" "" "u" "e" "c" := by
  decide

end Tests

/-! ## The entailment -/

section Entail
variable {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}

/-- **A collection's no-junk item entailed** by the least fixed point t34 (2)(a) states, in every
model of definedness. -/
theorem noJunk_entailed (hD : DefOK I) {map : Bool} {S K V u e cc : String}
    (h : I ⊧ᴵ muPrem map S K V u e cc) : I ⊧ᴵ noJunkPat map S K V u e cc := by
  intro ev m
  unfold noJunkPat
  rw [KoreAML.interp_included hD]
  intro a ha
  have h1 := h ev a
  unfold muPrem at h1
  rw [interpret_impl] at h1
  have hmu := ((KoreAML.interp_equal hD).mp (h1 ClosedEntail.interp_top) a).mpr ha
  intro B hB
  refine hmu B fun x hx => hB x ?_
  rw [KoreAML.interp_sOr] at hx
  rw [interpret_disj]
  obtain ⟨-, hx | hx⟩ := hx
  · exact .inl hx
  · refine .inr ?_
    cases map with
    | true =>
      simp only [muStep] at hx
      simp only [elemInh]
      rw [KoreAML.interp_sExists] at hx
      obtain ⟨k, hk, hx⟩ := hx
      rw [KoreAML.interp_sExists] at hx
      obtain ⟨v, hv, hx⟩ := hx
      rw [KoreAML.interp_member hD] at hk hv
      have hkK : InS I K k := by simpa [Function.update] using (inS_iff _).mp hk
      have hvV : InS I V v := by simpa [Function.update] using (inS_iff _).mp hv
      rw [interp_appList] at hx ⊢
      obtain ⟨f, hf, bs, hbs, happ⟩ := hx
      match bs, hbs with
      | [b0, b1], .cons h0 (.cons h1 .nil) =>
        refine ⟨f, hf, [b0, b1], .cons ?_ (.cons h1 .nil), happ⟩
        rw [interp_appList] at h0 ⊢
        obtain ⟨g, hg, cs, hcs, happ2⟩ := h0
        match cs, hcs with
        | [c0, c1], .cons k0 (.cons k1 .nil) =>
          rw [KoreAML.interp_evar] at k0 k1
          have e0 : c0 = k := by simpa [Function.update] using k0
          have e1 : c1 = v := by simpa [Function.update] using k1
          subst e0 e1
          exact ⟨g, hg, [c0, c1], .cons ((inS_iff _).mpr hkK) (.cons ((inS_iff _).mpr hvV) .nil), happ2⟩
    | false =>
      simp only [muStep] at hx
      simp only [elemInh]
      rw [KoreAML.interp_sExists] at hx
      obtain ⟨k, hk, hx⟩ := hx
      rw [KoreAML.interp_member hD] at hk
      have hkK : InS I K k := by simpa [Function.update] using (inS_iff _).mp hk
      rw [interp_appList] at hx ⊢
      obtain ⟨f, hf, bs, hbs, happ⟩ := hx
      match bs, hbs with
      | [b0, b1], .cons h0 (.cons h1 .nil) =>
        refine ⟨f, hf, [b0, b1], .cons ?_ (.cons h1 .nil), happ⟩
        rw [interp_appList] at h0 ⊢
        obtain ⟨g, hg, cs, hcs, happ2⟩ := h0
        match cs, hcs with
        | [c0], .cons k0 .nil =>
          rw [KoreAML.interp_evar] at k0
          have e0 : c0 = k := by simpa [Function.update] using k0
          subst e0
          exact ⟨g, hg, [c0], .cons ((inS_iff _).mpr hkK) .nil, happ2⟩

end Entail

end CollEntail
end KCore
