/-
  KCore. The guard of a function's fallback equation from its clauses' failure in a model
  (`restGuard_of_exclEmptyCl`), for the open-clause readings of `Eval.rest`.

  `ΓFallback` (Faithful.lean) states, at values vs of a function's argument sorts where every clause
  `Fails`, the guarded fallback equation (`fallbackEquation`): `f(vs) ≡ rest` under the negation of
  every clause's exclusion. `Fails` quantifies over the values of a clause's condition variables, the
  clause's equation in `ΓFns` over every element of their sorts; where a condition variable's sort
  has elements no value denotes, a clause can apply in a model where it fails at every value, and
  there the text says nothing of `f(vs)` (test/FallbackGenlessWitness.lean). The equation's reader
  (`fallback_den`, FaithfulStep.lean) takes the guard as `RestGuard c I fn ws`: in the model I, every
  clause's exclusion is empty at a valuation that gives each `Xⱼ` the element of `wsⱼ` and `R` a
  sort. Each reading of `Eval.rest` supplies it:
  - the open-clause paths (`eval_den4ClPre`, `eval_den4ClQ`) from the clauses' `Fails`, their
    `fails_den4Cl*` and `ExclEmptyCl` for every clause (`restGuard_of_exclEmptyCl`, here), which
    `neg_of_coreCl` and `neg_of_coreClEx` give;
  - the second and third stages (`eval_den2`, `eval_den3`) from `ModelFails` and `exclusion_empty`
    (`restGuard_of_plain`, FaithfulNeg.lean), the fourth (`eval_den4`) from `ModelFails` and
    `ExclEmpty` for every clause (`restGuard_of_exclEmpty`, FaithfulStage4.lean), which
    `neg_of_core` gives;
  - the first stage's `eval_den`, which has neither a `fails_den` nor `genWf`, by a hypothesis
    (`RestGuards`; `restGuards_of_fns` asks it of the user's functions only), beside which it takes
    the clauses' scoping (`ExclScopeds`, `exclScopeds_of_fns`); the other stages and paths derive
    `ExclScoped` from their clauses' facts (`exclScoped_of_ctx`, `exclScoped_of_cl`).
-/
import KcoreSpec.OpenClause

set_option autoImplicit false

namespace KCore

open ML Faithful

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
