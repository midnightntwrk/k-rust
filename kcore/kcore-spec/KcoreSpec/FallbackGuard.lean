/-
  KCore. The guarded fallback of a function (ticket CORE2.fallback-guard, first part): the sentence
  `ΓFallback`'s function disjunct is to state, and the fact each reading of `Eval.rest` in a model is
  to supply. Staged here, beside the library, until `ΓFallback` (Faithful.lean) is switched to it.

  Why. `ΓFallback` states `f(vs) ≡ rest` at value arguments vs where every clause `Fails`. `Fails`
  quantifies over the values of a clause's condition variables, the clause's equation in `ΓFns` over
  every element of their sorts. Where a condition variable's sort has elements no value denotes
  (every model of the text gives a sort that reaches a sort without a value an element, kk:t192),
  "fails at every value" is not "no equation applies", and the item can be a sentence every model
  of the text refutes (test/FallbackGenlessWitness.lean, the 2d text of
  findings/work/creview-2026-11-23/n3-genless.md). The guarded item states `f(vs) ≡ rest` only where,
  in the model, no clause applies at vs: under the negation of every clause's exclusion, the premise
  `competingEquation` writes for an `[owise]` equation, here with every clause of f as a competitor
  and the values vs as the patterns (`fallbackEquation`). Argued, not yet proved here: where no
  clause applies in the model the text says nothing of `f(vs)`, so the item is true in every model
  of the text with the interpretation's rest; and the guarded item is weaker than the unguarded
  graph (its premise fixes Xⱼ to the element of vⱼ), so the value model stays a model.

  - `fallbackEquation c fn vs` (FaithfulStep.lean, beside its reader `fallback_den`):
    `\implies{R}(\and{R}(\not{R}(⋁ exclusions), ⊤ ∧ X̄ ∈ v̄), \equals{S,R}(f(X̄), \and{S}(rest, ⊤)))`,
    rest being the KORE of `fnRest`'s value, `\bottom` where it gives none (`restRhs`);
    `fallbackItems` its translation, as `fnItems` translates an equation. `fallback_den` reads it in
    a model where the clauses' exclusions are scoped (`ExclScoped`) and `RestGuard` holds.
  - `ΓFallbackG`: `ΓFallback` with that item in the function disjunct, membership still at the
    points where every clause `Fails` (the guard is added, not substituted).
  - `RestGuard c I fn ws` (FaithfulStep.lean, beside `rest_den`, which takes it): in the model I,
    every clause's exclusion is empty at a valuation that gives each `Xⱼ` the element of `wsⱼ` and
    `R` a sort: what `ExclEmptyCl` concludes. Each reading of `Eval.rest` supplies it:
    - the open-clause paths (`eval_den4ClPre`, `eval_den4ClQ`) from the clauses' `Fails`, their
      `fails_den4Cl*` and `ExclEmptyCl` for every clause (`restGuard_of_exclEmptyCl`, here), which
      `neg_of_coreCl` and `neg_of_coreClEx` give;
    - the second and third stages (`eval_den2`, `eval_den3`) from `ModelFails` and
      `exclusion_empty` (`restGuard_of_plain`, FaithfulNeg.lean), the fourth (`eval_den4`) from
      `ModelFails` and `ExclEmpty` for every clause (`restGuard_of_exclEmpty`,
      FaithfulStage4.lean), which `neg_of_core` gives;
    - the first stage's `eval_den`, which has neither a `fails_den` nor `genWf`, by a hypothesis
      (`RestGuards`; `restGuards_of_fns` asks it of the user's functions only), beside which it takes
      the clauses' scoping (`ExclScopeds`, `exclScopeds_of_fns`); the other stages and paths derive
      `ExclScoped` from their clauses' facts (`exclScoped_of_ctx`, `exclScoped_of_cl`).
-/
import KcoreSpec.OpenClause

set_option autoImplicit false

namespace KCore

open ML Faithful

namespace Faithful

/-- **`ΓFallback` with the function disjunct guarded**: the hook disjunct as `ΓFallback`'s; at
values of a function's argument sorts where every clause fails, the guarded fallback equation
(`fallbackEquation`) in place of the unguarded graph. -/
def ΓFallbackG (c : Semantics) : Premises KoreAML.Sym := fun φ =>
  (∃ (k : CtorSig) (vs : List GroundTerm),
    k ∈ hookSigs ∧ c.sortsOf vs = some k.args ∧ hook k.name vs = some none ∧ silent k.name vs = true ∧
    φ = (KoreAML.den (symApp c k.name (GroundTerm.koreList c vs)) ≡ (match c.fallback k.name vs with
      | some v => den c v
      | none => ⊥))) ∨
  (∃ (fn : Fn) (vs : List GroundTerm),
    fn ∈ c.allFns ∧ c.sortsOf vs = some fn.args ∧ (∀ cl ∈ fn.clauses, Fails c vs cl) ∧
    ∃ it ∈ fallbackItems c fn vs, it.pat = φ)

/-- The hook disjunct is unchanged. -/
theorem ΓFallbackG_hook {c : Semantics} {φ : KoreAML.P} (h : ΓFallback c φ)
    (hk : ∀ fn vs, ¬ (fn ∈ c.allFns ∧ c.sortsOf vs = some fn.args ∧ (∀ cl ∈ fn.clauses, Fails c vs cl) ∧
      φ = (KoreAML.den (symApp c fn.label (GroundTerm.koreList c vs)) ≡ (match c.fnRest fn vs with
        | some v => den c v
        | none => ⊥)))) : ΓFallbackG c φ := by
  rcases h with h | ⟨fn, vs, h⟩
  · exact Or.inl h
  · exact absurd h (hk fn vs)

end Faithful

section
variable {M : Type} [Inhabited M]

/-- **The guard from the clauses' failure in the model**: where every clause of `fn` fails at `ws`
(`Fails`) and in the model (`ModelFailsCl`), and the exclusion of each is empty where it fails
(`ExclEmptyCl`, which `neg_of_coreCl` gives for every clause of a semantics `coreOK` accepts under
the owed `CondDecided`), the guard holds. -/
theorem restGuard_of_exclEmptyCl {c : Semantics} {I : Interpretation KoreAML.Sym M} {fn : Fn}
    {ws : List GroundTerm} (hws : c.sortsOf ws = some fn.args)
    (hex : ∀ cl ∈ fn.clauses, ExclEmptyCl c I fn cl) (hf : ∀ cl ∈ fn.clauses, Fails c ws cl)
    (hmf : ∀ cl ∈ fn.clauses, ModelFailsCl c I cl ws) : RestGuard c I fn ws :=
  fun cl hcl _ hk hp hX hR _ he _ hRe hσ m =>
    hex cl hcl hws (hf cl hcl) (hmf cl hcl) hk hp hX hR he hRe hσ m

end

end KCore
