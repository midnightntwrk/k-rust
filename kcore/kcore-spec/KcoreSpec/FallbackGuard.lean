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

  - `fallbackEquation c fn vs`: `\implies{R}(\and{R}(\not{R}(⋁ exclusions), ⊤ ∧ X̄ ∈ v̄),
    \equals{S,R}(f(X̄), \and{S}(rest, ⊤)))`, rest being the KORE of `fnRest`'s value, `\bottom`
    where it gives none (`restRhs`); `fallbackItems` its translation, as `fnItems` translates an
    equation.
  - `ΓFallbackG`: `ΓFallback` with that item in the function disjunct, membership still at the
    points where every clause `Fails` (the guard is added, not substituted).
  - `RestGuard c I fn ws`: in the model I, every clause's exclusion is empty at a valuation that
    gives each `Xⱼ` the element of `wsⱼ` and `R` a sort: what `ExclEmptyCl` concludes. On the
    open-clause paths (`eval_den4ClPre`, `eval_den4ClQ`) a `.rest` case gives it from the clauses'
    `Fails`, their `fails_den*` and `ExclEmptyCl` (`restGuard_of_exclEmptyCl`); `neg_of_coreCl` and
    `neg_of_coreClEx` give `ExclEmptyCl` for every clause (their `ClauseNeg` premise is unread).
    The stage paths (`eval_den2`/`3`/`4`) hold `ModelFails` and `ExclEmpty`/`exclusion_empty`
    instead and need a bridge of their own; the first stage's `eval_den` has neither a `fails_den`
    nor `genWf`.
-/
import KcoreSpec.OpenClause

set_option autoImplicit false

namespace KCore

open ML Faithful

namespace Faithful

/-- The right side of a function's fallback equation at the values `vs`: the KORE of the
interpretation's rest (`Semantics.fnRest`), `\bottom` where it gives none. -/
def restRhs (c : Semantics) (fn : Fn) (vs : List GroundTerm) : Kore.Pattern :=
  match c.fnRest fn vs with
  | some v => v.kore c
  | none => .bottom (srtOf c fn.result)

/-- **The guarded fallback equation of `fn` at the values `vs`**: where none of its clauses applies
(the negation of every clause's exclusion, as `competingEquation` writes the competitors of an
`[owise]` equation) and the formal arguments are the values' elements, `f(X̄)` is the rest:
`\implies{R}(\and{R}(\not{R}(⋁ exclusions), ⊤ ∧ X̄ ∈ v̄), \equals{S,R}(f(X̄), \and{S}(rest, ⊤)))`. -/
def fallbackEquation (c : Semantics) (fn : Fn) (vs : List GroundTerm) : Kore.Sentence :=
  eqnSentence c fn
    (competingPremise (fn.args.map c.sortName)
      (fn.clauses.map fun cl => exclusion c fn cl (canonClausePres cl)) none (GroundTerm.koreList c vs))
    (restRhs c fn vs) (reqPat (srtOf c fn.result) none)

/-- The fallback equation's items, as `fnItems` translates a function's equations. -/
def fallbackItems (c : Semantics) (fn : Fn) (vs : List GroundTerm) : List KoreAML.Item :=
  kernelItems [fallbackEquation c fn vs]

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

/-- A fallback equation has one item. -/
theorem fallbackItems_eq (c : Semantics) (fn : Fn) (vs : List GroundTerm) :
    fallbackItems c fn vs = [KoreAML.trAxiom [] [] ⟨0, "kernel",
      { sortVars := [KoreAML.Rv],
        pattern := .implies KoreAML.R
          (competingPremise (fn.args.map c.sortName)
            (fn.clauses.map fun cl => exclusion c fn cl (canonClausePres cl)) none (GroundTerm.koreList c vs))
          (.equals (KoreAML.srt (c.sortName fn.result)) KoreAML.R
            (symApp c fn.label (KoreAML.vars (KoreAML.numbered "X" 0 (fn.args.map c.sortName))))
            (.and (KoreAML.srt (c.sortName fn.result)) [restRhs c fn vs, reqPat (srtOf c fn.result) none])),
        attributes := [] }⟩] := rfl

end Faithful

section
variable {M : Type} [Inhabited M]

/-- **The model-level guard at `ws`**: in I, the exclusion of every clause of `fn` is empty at a
valuation that gives each formal argument `Xⱼ` the element of `wsⱼ` and `R` a sort, for any table
holding the keys `ExclEmptyCl` asks. What a reading of `Eval.rest` in a model supplies, and what the
guarded fallback equation's premise needs beside the arguments. -/
def RestGuard (c : Semantics) (I : Interpretation KoreAML.Sym M) (fn : Fn) (ws : List GroundTerm) : Prop :=
  ∀ cl ∈ fn.clauses, ∀ {tbl : KoreAML.VarTable},
    (∀ i < cl.vars.length, i ∈ cl.leftVars → canonKey c cl.vars i ∈ tbl) →
    (cl.pre.isTop = false →
      ∀ k ∈ KoreAML.varsOf (Cond.kore c (canonVars c cl.vars) KoreAML.R cl.pre), k ∈ tbl) →
    (∀ (j : Nat) s, fn.args[j]? = some s → KoreAML.VarKey.evar ("X" ++ toString j) (KoreAML.srt (c.sortName s)) ∈ tbl) →
    KoreAML.VarKey.sortVar "R" ∈ tbl →
    ∀ {e : Valuation M}, (∀ (j : Nat) w s, ws[j]? = some w → fn.args[j]? = some s →
      e.evalEvar (tbl.ev (.evar ("X" ++ toString j) (KoreAML.srt (c.sortName s)))) = elemOf c I w) →
    ∀ {σR : M}, e.evalEvar (tbl.ev (.sortVar "R")) = σR → KoreAML.IsSort I σR →
    ∀ m, ¬ (KoreAML.tr ⟨tbl, []⟩ (exclusion c fn cl (canonClausePres cl))).interpret I e m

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

/-- A function without clauses is guarded everywhere. -/
theorem restGuard_nil {c : Semantics} {I : Interpretation KoreAML.Sym M} {fn : Fn} {ws : List GroundTerm}
    (h : fn.clauses = []) : RestGuard c I fn ws := fun cl hcl => by rw [h] at hcl; cases hcl

end

end KCore
