/-
  A function of the text with no equation at a hooked own sort, on K 7.1.337 kompile's own text
  `f2-examples/rdr-ite-own-hooked-sort.kompile.kore` (the text its fixture's kompile.txt hashes,
  BUILTIN/ restored as K's builtin directory and FIXTURE/ as the fixture's directory relative to the
  tree): `syntax {S} S ::= pick(Bool, S, S) [function, symbol(ite)]` (K-EQUAL not imported),
  `syntax Name [token, hook(KVAR.KVar)]` in the user's file, `rule f(X) => g(pick(false, X, X))`.

  f's equation (axiom 141) applies `Lblite{SortName{}}`, the instance at Name of the text's own
  one-sort function, read as every instance of a sort-parametric function of the text at a sort of
  the definition: a parameter symbol no hook implements (`impl = none`, `raw = false`; params.txt).
  Name is a token sort of the definition (`Parse.ownTokenHookedSort?`): its values are its literals.
  The text fixes nothing of the instance's graph:
  - the declaration `symbol Lblite{SortS}(SortBool{}, SortS, SortS) : SortS [function{}()]` has no
    hook, so no registry operation interprets the instance;
  - the hook `KVAR.KVar` on Name's declaration names no domain any text the reader holds gives a
    meaning: it states nothing of Name's values beyond their being its literals, and nothing of any
    function over them;
  - the one sentence applying the instance, axiom 141, states f's value through it, not its value;
    no other sentence of the text applies `Lblite{SortName{}}`.
  So Γ holds the instance's graph from the interpretation (`ΓDomains`, `paramVal`), as at any own
  sort (`test/ParamRdrReach.lean`, IteOwn at Foo).

  The `param_undetermined` shape at a point (DONE-0 C2, row `parameter`; C7 form (c)): over all
  interpretations H, Γ entails neither that `ite{Name}(false, x, x)` has no value nor that it is the
  token `x`, the value f's equation would give if the symbol were K's ite (`undetermined_of_paramOK`,
  KcoreSpec/ParamSchema.lean: under `HookParams.none` the application is ⊥ in every model of Γ,
  under `constH x` it is `x`, and both theories have models). `FnHyp` holds under every H: the
  text's one function `f`, not declared total, owes no fact the deciders name (`fnHyp_decided`).

  Run from the package root: `lake env lean -j1 test/ParamRdrIteOwnHookedSort.lean`.
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.ParamRdrIteOwnHookedSort

open KCore ML Faithful ParamSchema

definition_of defn from "f2-examples/rdr-ite-own-hooked-sort.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem

theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

theorem coreOK : c.coreOK = true := by decide_cheap

/-- The text's function `f` owes no fact, so `FnHyp` holds under every interpretation. -/
theorem fnHyp (H : HookParams) : FnHyp (c.withHooks H) :=
  fnHyp_decided c coreOK noRaw (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (ord := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) H

/-- The token `x` of sort Name, the instance's result sort. -/
noncomputable def xV : GroundTerm := .dv (paramNamed c "Lblite{Name}").sig.result (.tok "x")

/-- **`ite{Name}(false, x, x)` is not determined by the text**: over all H, Γ entails neither that
it has no value nor that it is `x`. -/
theorem ite_undetermined :
    ¬ (∀ H : HookParams, Γ (c.withHooks H) ⊧
      (paramApp (c.withHooks H) (paramNamed c "Lblite{Name}").sig.name [bool false, xV, xV] ≡ ⊥)) ∧
    ¬ (∀ H : HookParams, Γ (c.withHooks H) ⊧
      (paramApp (c.withHooks H) (paramNamed c "Lblite{Name}").sig.name [bool false, xV, xV] ≡
        den (c.withHooks H) xV)) :=
  undetermined_of_paramOK c coreOK noRaw fnHyp (by decide +kernel)

end KCore.ParamRdrIteOwnHookedSort

/-- info: 'KCore.ParamRdrIteOwnHookedSort.ite_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KCore.ParamRdrIteOwnHookedSort.ite_undetermined
