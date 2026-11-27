/-
  Guards of the reading notes (findings/REVIEW-RN-reading-notes.md §3): for each note whose
  justification is about a value `Γ` gives, the statement of that justification for every
  interpretation H of the points the text leaves open, never only at the parsed semantics (whose
  interpretation, `HookParams.none`, gives nothing). Run `test/guards.sh` from the package root.

  - G0, "where every clause fails, no value": false since the rest is the interpretation's
    (`Eval.rest`, `Semantics.fnRest`); `g0_refuted` is its refutation. No reading note rests on it:
    the one that did (`ensuresAsRequires`) is replaced by `Clause.ens`.
  - G1, a function equation's `ensures` (`Clause.ens`, in place of `ensuresAsRequires`): where a
    clause decides and its `ensures` has a result other than `true`, the function has no value
    (`eval_noValue_of_ens_fails`, every semantics). On `f2-examples/ens.kompile.kore`, for every H:
    `half(-4)` has no value and `Γ` entails `half(-4) = ⊥` (`Ens.half_neg4_gamma`). For a clause with
    existential variables (`eval_noValue_of_exs_none`, every semantics): where it decides, has an
    instance and every instance is decided and gives nothing (its `ensures` not `true`, its `post`
    false or its right side without a value), the function has no value. On a hand-built
    `g1x() => ?B ensures ?B` with `post := ?B ∈ false`, for every H: no value
    (`G1Ex.g1x_noValue_everyH`); without the `post`, the instance at `B := true` gives `true`
    (`G1Ex.g1x_reached_everyH`). `g1x` is hand-built; the reader writes a clause with existential
    variables from an equation whose right side has `\exists`, a conjunction or a disjunction of
    terms (`Parse.ceRead`, `existentialClause`).
  - G2, the same beside an `[owise]` equation (in place of the refusal `ensuresPriority`):
    `f2-examples/ens-owise.kompile.kore`, for every H (`EnsOwise.half_neg4_gamma`).
  - G3, `projectionDomainAsClause`: krust's texts hold, for every sort X, the selector-domain axiom
    of its projection, `⌈project:X(K)⌉ = ∃V. K = kseq(inj{X,KItem}(V), dotk)`; K 7.1.337's kompile
    writes none (`starinit.kompile.kore` names `project:Int` in its declaration, one use and its
    one equation only). On `f2-examples/projapp.kore`, krust's text of a rule applying
    `project:Int`, the axiom is read as a clause of `project:Int` with the `ensures` `false`: for every H, `project:Int(K)` has
    no value at every K of sort K that is not an injected Int (`ProjK.projInt_none_off`) and `Γ`
    entails `project:Int(K) = ⊥` there (`ProjK.projInt_off_gamma`), `.K` among them
    (`ProjK.dotk_off`). On `starinit.kompile.kore` the text is silent at `.K`: its value there is
    the interpretation's (`Proj.projInt_dotk_open`), as the text allows.
  - G4, the selector-inverse lemma `⌈project:Int(K)⌉ → kseq(inj(project:Int(K)), dotk) = K`, a
    `simplification` axiom of krust's text (kompile's has none): for every H, where `project:Int(K)`
    has a value v, K is `kseq(inj{Int,KItem}(v), dotk)` (`ProjK.inverse_holds`, at the values `Eval`
    gives; its statement in `Γ`'s models is not proved here).
  - G5, `total`: under `RestTotal`, a function declared total is total wherever, at each argument
    list, every clause fails or the function has a value (`total_of_restTotal`).
  - G6, a parameter symbol that is no open generator and a function with no clause have one value
    under every interpretation (`fnRest_nil_eq_paramVal`, in every semantics;
    `fnRest_nil_eq_paramVal_everyH`, at `c.withHooks H` for every H). That value is not the text's:
    at a parameter symbol no hook implements, over all interpretations `Γ` entails neither that the
    application has no value nor that it is a given value of its result sort (`param_undetermined`
    of KcoreSpec/ParamSchema.lean, every semantics `coreOK` accepts with no open generator, from
    `HookParams.none` and an interpretation giving the value). Between two definitions, one
    holding a function with no clause and one a parameter of its name and signature:
    `fnRest_eq_hooks` and `paramVal_eq_hooks` state each value as one expression in H.
  - G7, `setIdempotence`: `_Set_` at a common member is no silent point, and `hook` gives it no value
    (`setIdem_bot`); in every semantics and under every H, `Γ` holds `_Set_(S₁, S₂) = ⊥` at sets
    where `hook` gives the concatenation no value (`setIdem_gamma`; at `{1} {1}`, `setIdem_everyH`).
    The point is reached (`setIdem_reached`): were `_Set_` a key of `silentTable`, which
    `silentKey_fixed` forbids, its value at a common member would be the interpretation's.
  - `rest_undetermined`, the statement of what replaced G0: at an argument list where every clause
    of a function fails, `Γ` holds the function's rest where no clause applies in the model (its
    guarded fallback equation, `gamma_rest`), and over all interpretations it entails neither that
    the function has no value there nor that it has a given one (`rest_undetermined`, every
    semantics `coreOK` accepts, from two interpretations under which every clause fails, one giving
    no rest and one giving the value, each read in its value model; `RestOpen.F0_undetermined`, a
    function with no clause at 0). With G1 it says where the text speaks (an `ensures` that is not `true`: ⊥ under
    every H) and where it does not (every clause fails: the interpretation's).
  - G8, `ruleRightDefined`: for every semantics and every rule with no existential variables and
    whose predicates `pre` and `post` are `\top`, so under every interpretation, the rule's axiom
    without the premise `⌈rhs ∧ ens⌉` (`UndefRhsWitness.textRuleK`, the text's rewrite with the
    competitors' negation of the priority reading), with the definedness axioms, entails the axiom
    `Γ` reads (`prioRuleK`): `ruleRightDefined_weaker`.
  - G9, `existsDropped`: a rewrite axiom `\rewrites{C}(L, \exists Z:s. R)` whose binder binds
    nothing, with the definedness axioms, entails the axiom without the binder,
    `\rewrites{C}(L, R)`, in every interpretation and with no premise on the sort s
    (`existsDropped_weaker`): where s has an element the two right sides are equal; where it has
    none the text's right side is empty and so is its next, so the text says the left side has no
    instance. The statement has five premises on the two sentences' translations, each decided by
    computation on given sentences: the binder does not renumber the variables of C, L and R
    (the two tables give them one index each: so where the binder's variable is declared after
    every variable of R, or is a variable of L), the guards of the free variables are the same,
    and the binder's index is not free in the translated R. That they follow from "Z does not
    occur in R" for every sentence needs the translation's invariance under renumbering, which
    no theorem states. Instance at a sort the instance's signature gives no constructor:
    `existsDropped_empty`, `c(X:Int) => \exists Z:Empty. d(X:Int)`.
  - G8 for every rule and every H (`ruleRightDefined_everyH`, from `ruleRightDefined_weaker_all`): the
    axiom of any rule without the premise `⌈right⌉` (`textRuleKAll`), existential variables, `pre`
    and `post` included, entails the one `Γ (c.withHooks H)` reads; an appended conjunct changes
    neither the variable table nor the guards (`table_ceil`, `free_ceil`) and only narrows
    (`trAndList_init`).
  - The rule-side readings through a cut or a binder, each on a text (namespaces `DevAndWeak` to
    `DevAlias`), for every H about `c.withHooks H`: `andTermsWeaker` (e3-ml-rule-rhs-and-fn's text,
    f2-examples/mlandfn, the kompiled text its fixture's kompile.txt records with its paths
    restored), `andTermsCut` (`DevAndCut`), `connectiveCut` on a left side (`DevConnNot`) and on a
    right side (`DevConnOr`), `lhsAndCut` with a predicate operand (`DevLhsAnd`) and a variable
    operand (`DevLhsAndVar`), `existsDropped` (`DevExDrop`, hand-written text), `existsRenamedApart`
    (`DevExApart`, hand-written text) and `identityAlias` (`DevAlias`, hand-written text). A rule
    the step checks read (`Cert`, or `CExec` for a `pre` or `post` of `\equals` and `\in` atoms)
    is carried to every H as the devices are. A rule with an existential variable, or a `pre` or
    `post` under `\not` or `\or`, is read by neither check: its steps are from `Step.rule` and
    `Holds` at `c.withHooks H` directly (`DevConnNot`, `DevConnOr`, `DevExApart`), the rule
    applying no function. The companions are the same text read by the rival law (the predicate
    of the cut dropped, the binder's variable taken for the left side's); `existsDropped` and
    `identityAlias` have none, their table entries saying why.
  - The reader's devices (`orSplit`, `topAsVariable`, `existsAsVariable`, `andAsEnsures`,
    `bottomAsEnsures`, `orBottom`, `predicateAtBool`, `andAtBool`, `requiresOrSplit`), each on the
    kompiled text of its construct fixture (namespaces `DevOr` to `DevOrBot`): the steps, or the
    values, the law of the note gives, stated for every H about `c.withHooks H`. The checks that
    decide them on the data read no interpretation (`Cert.checkStep_withHooks`,
    `Cert.stuckCheck_sound`, `Cert.evalFC_withHooks`; for a rule with a `pre`, `DevAndBool`, the
    executable step `CExec.successorsN`, equal under every H by `kernel_rfl`), which is what carries
    them to every H; a
    function has no value under every H only where a clause decides and its `ensures` is not `true`
    (`Eval.ensFails`), so `Γ` entails ⊥ there. Each has its companion, the semantics of the same
    text read without the device (the sentence not read, or read by the law the note rejects),
    where the result differs: under every H where no function is at the point, and at a named H
    where the other reading makes the point one where every clause fails (the interpretation's:
    `DevAndEns.andEns_asRequires_H7`, `DevOrBot.orBot_unread_H7`).
  - `reflectionAsOwn` (`DevRefl`, e6-configuration's text): for every H the value of
    `#configuration` is H's answer, kept where it is of sort K (`conf_value`, with G6); the point
    is reached: under `Hk` `go` steps to `wrap(.K)` (`go_step_Hk`), under `HookParams.none` it has
    no successor (test/Configuration.lean). The statement in `Γ`'s models that over all H it entails
    neither is the schema `param_undetermined` (KcoreSpec/ParamSchema.lean); its instance at
    `#configuration` is not written here.
  - `keyFunctionAsMember` (`DevKey`, `keyfn-partial`'s text): for every H `look(1)` steps to the
    entry of `k(1)`, `kf(1)` being `k(1)` by its equation (`key_steps`); the point is reached:
    `kf(2)` is the interpretation's, and under `Hk` `look(2)` steps to that entry (`look2_Hk`). The
    bridge between the text's rule, whose left side applies the function, and the read one is not
    stated: the kernel has no pattern applying a function.
  - `equationPriority` (`DevPrio`, on `Faithful.PrioTextWitness.c`, two equations of priorities 50
    and 60 that both apply): for every H a model of the theory with each equation under its own
    premise is a model of `Γ` (`prio_gamma_of_text`); the point is reached: that theory has no
    model, `Γ` has one (`PrioTextWitness.not_model_text`, `has_model`). For one semantics: the
    entailment for every semantics is not stated.
  - `owiseAsPriority` (`DevOwise`, `owise2`'s text): for every H the `[owise]` equations give the
    values where no other equation applies and do not override one that applies (`owise_values`);
    the point is reached: with the `[owise]` equations not read, `f(1, 5)` is the interpretation's
    (`owise_unread_H9`).
  - `orAsCases` (`DevOrCases`, `h(X) => f(X) #Or g(X)` with the clauses `Parse.frClauses` writes):
    for every semantics holding h with those clauses and every H, a value of `f(x)` is a result of
    `h(x)`, a value of `g(x)` is one, and where neither has a value `h(x)` has none
    (`orCases_everyH`). On a hand-built semantics with f partial, for every H: `h(-1)` is the value
    of `g(-1)`, and `h(1)` has the two results `f(1)` and `g(1)` (`orCases_values`); the point is
    reached: read as its first alternative alone, `h(-1)` has no value (`orCases_first_none`).
  - `existsAsCases` (`DevExCases`, `f(X) => #Exists B:Bool. (B #And {B #Equals notBool X})` with the
    clauses `Parse.exClauses` writes): for every semantics holding f with those clauses and every
    H, `f(b)` is `notBool(b)` (`exCases_everyH`, `exCases_values`); the point is reached: with the
    binder read at its first instance alone, `f(true)` is the interpretation's (`exCases_first_Ht`).
  - `andUnderAppCut` (`DevAndApp`, e3-ml-req-and-under-app's text): for every H, `go(1, 1)` steps
    and `go(1, 2)`, `go(2, 2)` have no successor (`andApp_steps`); the point is reached: with the
    conjunction read as its first conjunct alone, `go(1, 2)` steps (`andApp_first_steps`).
  - `setVarInDropped` and `owiseDisjunctNarrower` (`DevSetVar`, e3-setvar-owise's text): for every
    H, `f(a, b)` is `one` as `f(a, a)` is (`sv_values`), and is not `two` (`ow_values`); the points
    are reached: with the first equation read at one element for both arguments, `f(a, b)` is `two`
    (`sv_diagonal_two`); with the `[owise]` equation under the premise the text writes, `f(a, b)`
    has both results (`ow_text_both`).
  - `tokKItem` (a sort below KItem that KItem's no-junk sentence does not list; the reading adds the
    subsort): for every semantics with `coreOK` and every H, a no-junk sentence without a non-open
    injection from a sort with a value, its generators injections from sorts apart from that one,
    has no model with `Γ (c.withHooks H)` (`Faithful.noJunk_omitted_refuted`, the shape of TieEns'
    `idem_refuted`). On hashsort's text (`#Tok`), test/TokKItem.lean: the sentence entails `Γ`'s
    item (`text_entails_item`), is refuted for every H (`tok_refuted`), and `Γ` has a model
    (`consistent`), so `Γ` does not entail it (`text_not_entailed`). At a sort without a value, for
    every semantics without a function overload and every H, no model of `Γ (c.withHooks H)` with
    an element x of a sort a satisfies a constructor sort's no-junk sentence that leaves out the
    non-open injection `inj{a, N}`, its generators injections from sorts incomparable with a and
    sharing no lower bound with it (`Faithful.noJunk_omitted_refuted_elem`); on the texts
    importing SORT-KBOTT and KVARIABLE-SYNTAX (KBott, `#KVariable`), test/TieE6ModSortKbott.lean and
    test/TieE6ModKvariableSyntax.lean: the sentence entails `Γ`'s item (`tokkitem_entails_item`), no
    model of `Γ` satisfies it with the text's G-nonempty item of the sort
    (`tokkitem_refuted_with_nonempty`), and in a model of `Γ` it holds exactly where the sort has no
    element (`tokkitem_holds_iff_empty`).
  - G4 for the inert constructor classes (`distinctCtors`, `injectivity`, `noJunk`), for every
    semantics with `coreOK` and every H: a constructor sentence the check `Faithful.tieConsB`
    accepts on the data is entailed by `Γ (c.withHooks H)` (`inertCons_everyH`; the check reads no
    interpretation), and `Γ (c.withHooks H)` entails the no-junk item of every constructor sort
    with a generator (`inertNoJunk_everyH`). The fixture sentences are ens's, in test/TieEns.lean
    (`cons_entailed`, `nojunk_items`, `nojunk_trivial_entailed`, `nojunk_kitem_entailed`), which
    this file cannot import.
  - G4 for `collectionLaw`, `parametricFunctional` and `vacuousLeft`, for every H, each the
    library's statement of the class (KcoreSpec/InertEv.lean) at `c.withHooks H`: the associativity
    and the two unit sentences of `_List_` are entailed at values (`inertListLaw_everyH`); the
    `functional` sentence of `ite` at a sort the definition has is entailed at values
    (`inertIteFunctional_everyH`: at the instance, the text's sentence being over a sort variable,
    which no value has for its sort); a rewrite axiom whose left side is empty is entailed
    (`inertVacuousLeft_everyH`). G4 for `vacuousLeftAtBool`, for every semantics with `coreOK` and
    every H: a rewrite axiom whose left side holds `\floor{B, B}(x)` at the registry Bool sort B of an element
    variable is entailed by Γ, from Bool's two literals (`inertVacuousLeftAtBool_everyH`). The
    fixture sentences are in test/InertEvFixtures.lean.
  - `existentialClause` (`CeGuard`), for every semantics with `coreOK` and every H: an item of
    `Γ (c.withHooks H)` whose right side is `∃x:s. t ∧ (⊤_S ∧ ψ)`, a conjunction of terms
    `∃z. z ∧ (⊤ ∧ (z ∈ t ∧ z ∈ u))` or a disjunction of terms, is a consequence of the text's
    sentence with right side `∃x:s. t ∧ ψ`, `t ∧ u` or `t ∨ u`, with definedness and the signature,
    and `Γ (c.withHooks H)` entails that sentence (`exists_everyH`, `andTerms_everyH`,
    `orTerms_everyH`); the other shapes and the sentences of the fixtures tied there, for every H,
    are test/TieExClauseShapes.lean's. The values are G1's for a clause with existential variables
    (`G1Ex`): the right-side predicate decides `g1x()`'s value under every H.
  - `existsBindsNothing` (`CeGuard`), for every semantics with `coreOK` and every H: the text's
    equation and the one `Parse.ceBinders` writes hold in the same interpretations with the
    signature's facts, so `Γ (c.withHooks H)` entails either where it entails the other: the
    innermost of several binders of one variable alone, at every sort (`innermost_everyH`); a
    binder binding nothing left out where an argument's guard gives its sort an element
    (`unheld_everyH`); kept with `⌈x⌉` beside the body, at every sort (`kept_everyH`). The companion
    is a hypothesis form, no interpretation being constructed: where the sort has no element the
    text's right side holds nothing, whatever the body without the binder holds (`empty_everyH`),
    so the sort separates the readings.
  - The pieces of `Γ` that no sentence states (`GammaFamily`, namespace `Fam`): one constructor per
    part, disjunct and list kind of `Faithful.Γ`'s seven parts, of `Γcl` and of `Γstep`;
    `families_cover` puts every premise of `Γc` and `Γstep` in a piece, so a definition that gains a
    part, a disjunct, an item kind of `sigItems` or a list of `distinctSorts` fails this file (the
    items of `consItemsK`, `fnItems`, `ruleItems` and `collAxioms` are pieces as whole lists), and
    `families_sound` puts nothing else there.
    The table `gammaFamily` gives each piece its note and its guard: the pieces the translation of
    the text holds as well (the encoding's items, the own sorts' and symbols' items, the function
    equations, the rule axioms) are `stated`, with the theorems that say so; every other piece is
    guarded for every H. The guards proved here: the value model of `c.withHooks H` satisfies each
    piece of the signature, the constructors, the domains, the collections, the fallback and the
    closure of Bool (`family_model_everyH`); the registry family is conservative at the names
    `detachedB` passes (`registry_everyH`); a definition without rules has no step
    (`nextless_everyH`); the step's closure gives the successors `Step` gives
    (`stepClosure_everyH`); over all H, `Γ` determines no silent point (`silent_undetermined`, every
    semantics with `coreOK`). A piece that reads no interpretation has no companion H; its entry says
    so and names the model that would separate the readings where none is built.
    The hooks' graphs, the value items and distinctness read the interpretation only through which
    terms are values (`Semantics.sortOf`), at an open generator's application; there the companions
    of the value items and of distinctness at a collection sort are
    `test/GuardOpenGen.lean`'s `valElem_open_reached` and `distinct_open_reached`.
  - The tie classes whose direction is neither `entailed` nor `equal` (`tieClassRows`, exhaustive
    over `tieClassesOvl` by `tieClassRows_exhaustive`): a class with a reading note cites that
    note's entry; a class without one (hooked functional, library, set-variable lemma, and the
    hypothesis classes function functional, function law, open generator functional, parameter
    functional) cites the hypothesis or the class statement that stands for the note and its guard
    for every H (`hookedFunctional_everyH`, `library_everyH`, `setVarLemma_everyH`,
    `fnLaws_everyH`, the library's `fnFun_evC_withHooks`, `fnHyp_withHooks`, `open_undetermined`),
    with a fixture account that lists sentences of the class.
-/
import KcoreSpec
import KcoreTests.ModelPrioTextWitness
import KcoreTests.ModelUndefRhsWitness

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.Guards

open KCore ML Faithful

def int (n : Int) : GroundTerm := .dv Srt.int (.int n)

kernel_rfl clausesFixed_withHooks : ∀ (c : Semantics) (H : HookParams),
  (c.withHooks H).clausesFixed = c.clausesFixed
/-- The matcher and `evalFC` read no interpretation where no parameter is raw. -/
theorem clauseMatches_withHooks (c : Semantics) (H : HookParams) (hr : ∀ k ∈ c.params, k.raw = false) (cl : Clause)
    (vs : List GroundTerm) : Exec.clauseMatches (c.withHooks H) cl vs = Exec.clauseMatches c cl vs :=
  Cert.clauseMatches_withHooks_hr c H hr cl vs
theorem evalFC_withHooks (c : Semantics) (H : HookParams) (hr : ∀ k ∈ c.params, k.raw = false) (n : Nat) (f : Sym)
    (vs : List GroundTerm) : Cert.evalFC (c.withHooks H) n f vs = Cert.evalFC c n f vs :=
  Cert.evalFC_withHooks c H hr n f vs

/-- A function's result that `evalFC` computes on the data, which reads no interpretation, is its
result under every interpretation. -/
theorem eval_everyH {c : Semantics} (hok : c.ok = true) (hsr : c.srReady = true) (hmr : c.matchReady = true)
    (hr : ∀ k ∈ c.params, k.raw = false)
    {f : Sym} {fn : Fn} (hfn : c.lookupFn f = some fn) {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args)
    {n : Nat} {r : Option GroundTerm} (h : Cert.evalFC c n f vs = some r) (H : HookParams) :
    Eval (c.withHooks H) f vs r := by
  have hok' := (Semantics.ok_withHooks c H).trans hok
  have hsr' := (Semantics.srReady_withHooks c H).trans hsr
  have hmr' := (Semantics.matchReady_withHooks c H).trans hmr
  exact Exec.evalF_sound (sortCtx_of hok' hsr' (Exec.ovlCase_of hmr')) (Exec.clauseCtx_of hok') (Exec.matchCtx_of hmr') n
    (Cert.evalFC_sound n (by rw [evalFC_withHooks c H hr]; exact h)) (by rw [Semantics.lookupFn_withHooks]; exact hfn)
    (by rw [Semantics.sortsOf_withHooks c H hr]; exact hvs)

/-! ## G0: where every clause fails, the value is the interpretation's -/

namespace NoClause

def cellSorts : List Srt := [Srt.top, Srt.topFrag, nRegSorts, nRegSorts + 1, Srt.counter, Srt.counterOpt]
def cellCtors : List CtorSig :=
  [⟨topLabel, [nRegSorts, Srt.counter], Srt.top⟩, ⟨topFragLabel, [nRegSorts + 1, Srt.counterOpt], Srt.topFrag⟩,
   ⟨nRegSyms + 50, [Srt.k], nRegSorts⟩, ⟨nRegSyms + 51, [], nRegSorts + 1⟩,
   ⟨counterLabel, [Srt.int], Srt.counter⟩, ⟨noCounter, [], Srt.counterOpt⟩]
def cellSubsorts : List (Srt × Srt) := [(nRegSorts, nRegSorts + 1), (Srt.counter, Srt.counterOpt)]

def F : Sym := nRegSyms + 100
def fnF : Fn := ⟨F, [Srt.int], Srt.int, [], false⟩

def nc : Semantics where
  lib := { sortsBelowKItem := [Srt.map, Srt.list, Srt.int, Srt.bool] }
  sortNames := []
  symNames := []
  userSorts := cellSorts
  ctors := cellCtors
  fns := [fnF]
  userSubsorts := cellSubsorts
  pgmSort := Srt.k
  rules := []

/-- The interpretation that gives `F` the value 0 everywhere. -/
def Hc : HookParams := ⟨fun f _ => if f = F then some (int 0) else none⟩

end NoClause

open NoClause in
/-- **G0 is false**: a function with no clause has the interpretation's value at every argument
list of its sorts. -/
theorem g0_refuted : ¬ ∀ (c : Semantics) (f : Sym) (fn : Fn) (vs : List GroundTerm), c.lookupFn f = some fn →
    (∀ cl ∈ fn.clauses, Fails c vs cl) → ¬ ∃ v, Eval c f vs (some v) := by
  intro h
  have hl : (nc.withHooks Hc).lookupFn F = some fnF := by rw [Semantics.lookupFn_withHooks]; rfl
  have hr : (nc.withHooks Hc).fnRest fnF [int 0] = some (int 0) := by decide +kernel
  have hE := Eval.rest (c := nc.withHooks Hc) (vs := [int 0]) hl (fun cl hcl => by simp [fnF] at hcl)
  rw [hr] at hE
  exact h _ F fnF [int 0] hl (fun cl hcl => by simp [fnF] at hcl) ⟨_, hE⟩

/-! ## G1: an `ensures` that is not `true` where its clause decides gives no value -/

/-- **G1**, in every semantics whose clauses of one priority are coherent: a clause without
existential variables that decides at `vs` (it applies, every clause of a smaller priority fails)
and whose `ensures` has a result other than `true` leaves its function without a value there. -/
theorem eval_noValue_of_ens_fails {c : Semantics} {f : Sym} {fn : Fn} {vs : List GroundTerm} {cl : Clause}
    {σ : Subst} {e : Term} {r : Option GroundTerm} (hco : CoherentAll c)
    (hfn : c.lookupFn f = some fn) (hmem : cl ∈ fn.clauses) (hσ : c.WellSorted cl.vars σ)
    (hmatch : PatVals c σ cl.pats vs) (hreq : ∀ t, cl.req = some t → EvalTerm c σ t (some (bool true)))
    (hpre : Holds c cl.vars.length σ cl.pre true)
    (hprio : ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails c vs cl')
    (hex : cl.exs = []) (he : cl.ens = some e) (hev : EvalTerm c σ e r) (hr : r ≠ some (bool true)) :
    ¬ ∃ v, Eval c f vs (some v) := fun ⟨_, h⟩ =>
  nomatch Eval.functional hco h (.ensFails hfn hmem hσ hmatch hreq hpre hprio hex he hev hr)

/-- **G1 for a clause with existential variables**, in every semantics whose clauses of one
priority are coherent: a clause with existential variables that decides at `vs` (its patterns
denote `vs` under a σ well sorted on the variables its right side does not bind, its `requires`
and predicate `pre` hold, every clause of a smaller priority fails), with an instance of its right
side, and every instance decided and giving nothing (`InstIs … none`: its predicate `post` has a
truth value, and its `ensures` is not `true`, its `post` is false or its right-hand side has no
value), leaves its function without a value there. -/
theorem eval_noValue_of_exs_none {c : Semantics} {f : Sym} {fn : Fn} {vs : List GroundTerm} {cl : Clause}
    {σ : Subst} (hco : CoherentAll c)
    (hfn : c.lookupFn f = some fn) (hmem : cl ∈ fn.clauses) (hne : cl.exs ≠ [])
    (hσ : c.WellSortedAt cl.vars cl.univ σ) (hmatch : PatVals c σ cl.pats vs)
    (hreq : ∀ t, cl.req = some t → EvalTerm c σ t (some (bool true)))
    (hpre : Holds c cl.vars.length σ cl.pre true)
    (hprio : ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails c vs cl')
    (hsome : ∃ σ', AgreeOff cl.exsFree σ σ' ∧ c.WellSorted cl.vars σ')
    (hall : ∀ σ', AgreeOff cl.exsFree σ σ' → c.WellSorted cl.vars σ' → InstIs c σ' cl none) :
    ¬ ∃ v, Eval c f vs (some v) := fun ⟨_, h⟩ =>
  nomatch Eval.functional hco h (.exNone hfn hmem hne hσ hmatch hreq hpre hprio hsome hall)

/-- `Γ` entails `f(vs) = ⊥` where `f` has no value, for every interpretation, from `coreOK` and
`clausesPreTop` on the data (neither reads the interpretation). -/
theorem gamma_bot_everyH {c : Semantics} (hcore : c.coreOK = true) (hr : ∀ k ∈ c.params, k.raw = false)
    (hbc : ∀ fn ∈ c.fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true) {f : Sym} {fn : Fn} {vs : List GroundTerm}
    (hfn : c.lookupFn f = some fn) (hvs : c.sortsOf vs = some fn.args) (H : HookParams)
    (hE : Eval (c.withHooks H) f vs none) (hpreTop : c.clausesPreTop = true := by decide +kernel) :
    Γ (c.withHooks H) ⊧ (KoreAML.den (symApp (c.withHooks H) f (GroundTerm.koreList (c.withHooks H) vs)) ≡ ⊥) :=
  eval_none_sound_core _ ((Semantics.clausesPreTop_withHooks c H).trans hpreTop) (hypSound_of_core ((Semantics.coreOK_withHooks c H).trans hcore)) hbc hE
    (by rw [Semantics.lookupFn_withHooks]; exact hfn) (by rw [Semantics.sortsOf_withHooks _ _ hr]; exact hvs)

namespace Ens

definition_of defn from "f2-examples/ens.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

def half : Sym := 387

theorem half_named : c.symName half = "Lblhalf" := by decide +kernel

private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn half = some (c.fns[0]'(by decide +kernel)) := rfl
theorem coreOK : c.coreOK = true := by decide_cheap

theorem half_neg4_none (H : HookParams) : Eval (c.withHooks H) half [int (-4)] none :=
  eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H

/-- **G1 on `ens`**: under every interpretation, `Γ` entails `half(-4) = ⊥`. -/
theorem half_neg4_gamma (H : HookParams) :
    Γ (c.withHooks H) ⊧
      (KoreAML.den (symApp (c.withHooks H) half (GroundTerm.koreList (c.withHooks H) [int (-4)])) ≡ ⊥) :=
  gamma_bot_everyH coreOK noRaw (by decide +kernel) hfn (by decide +kernel) H (half_neg4_none H)

end Ens

/-! ### G1 on clauses with existential variables, for every interpretation

The definition of one function `g1x()` of sort Bool, beside the cell sorts, with one clause:
- `clNone`, `g1x() => ?B ensures ?B` with the right side's predicate `post := ?B ∈ false`: the
  instance at `B := false` has the `ensures` `false`, the one at `B := true` the `post` false, so
  every instance gives nothing (`exNone`); `g1x()` has no value (`g1x_none_everyH`,
  `g1x_noValue_everyH`, the latter by `eval_noValue_of_exs_none`).
- `clSome`, `g1x() => ?B ensures ?B`: the instance at `B := true` has the `ensures` `true` and
  gives `true`, so the hypothesis "every instance gives nothing" is the one that decides
  (`g1x_reached_everyH`: the value `true`, by `clauseEx`). -/

namespace G1Ex

open GroundTerm

def cellSorts : List Srt := [Srt.top, Srt.topFrag, nRegSorts, nRegSorts + 1, Srt.counter, Srt.counterOpt]
def cellCtors : List CtorSig :=
  [⟨topLabel, [nRegSorts, Srt.counter], Srt.top⟩, ⟨topFragLabel, [nRegSorts + 1, Srt.counterOpt], Srt.topFrag⟩,
   ⟨nRegSyms + 2, [Srt.k], nRegSorts⟩, ⟨nRegSyms + 3, [], nRegSorts + 1⟩,
   ⟨counterLabel, [Srt.int], Srt.counter⟩, ⟨noCounter, [], Srt.counterOpt⟩]
def cellSubsorts : List (Srt × Srt) := [(nRegSorts, nRegSorts + 1), (Srt.counter, Srt.counterOpt)]

def g1x : Sym := nRegSyms + 4

/-- The definition with the one function `g1x` and its clauses `cls`. -/
def cF (cls : List Clause) : Semantics :=
  { lib := { sortsBelowKItem := [Srt.int] }
    sortNames := ["KCell", "KCellOpt"]
    symNames := ["LblisKCell", "LblisKCellOpt", "Lbl'-LT-'k'-GT-'", "LblnoKCell", "Lblg1x"]
    userSorts := cellSorts
    ctors := cellCtors
    fns := [{ label := g1x, args := [], result := Srt.bool, clauses := cls }]
    userSubsorts := cellSubsorts
    pgmSort := Srt.k
    rules := [] }

def clNone : Clause :=
  { vars := [Srt.bool], pats := [], req := none, rhs := .var 0, ens := some (.var 0), exs := [0],
    post := .mem Srt.bool (.var 0) (.dv Srt.bool (.bool false)) }
def clSome : Clause := { vars := [Srt.bool], pats := [], req := none, rhs := .var 0, ens := some (.var 0), exs := [0] }

theorem lookup_g1x (cls : List Clause) (H : HookParams) :
    ((cF cls).withHooks H).lookupFn g1x = some { label := g1x, args := [], result := Srt.bool, clauses := cls } := by
  rw [Semantics.lookupFn_withHooks, Semantics.lookupFn_eq]; rfl

/-- The extension of σ that gives the variable 0 the Bool b. -/
def ext (b : Bool) (σ : Subst) : Subst := (0, bool b) :: σ

theorem ext_sorted (c : Semantics) (b : Bool) (σ : Subst) : c.WellSorted [Srt.bool] (ext b σ) := by
  intro i s h
  match i, h with
  | 0, h => cases h; exact ⟨_, by simp [ext], sortOf_bool b⟩

theorem ext_agree (b : Bool) (σ : Subst) : AgreeOff [0] σ (ext b σ) := by
  intro i hi
  have hb : (i == 0) = false := by simp; intro h; exact hi (by simp [h])
  simp [ext, List.lookup, hb]

theorem clNone_free : clNone.exsFree = [0] := by decide
theorem clSome_free : clSome.exsFree = [0] := by decide

/-- `true` and `false` are two results. -/
theorem sameResult_tf : sameResult (some (bool true)) (some (bool false)) = false := by decide

/-- Every instance of `clNone` at a Bool value is decided and gives nothing. -/
theorem clNone_inst (c : Semantics) (σ' : Subst) (hσ' : c.WellSorted clNone.vars σ') : InstIs c σ' clNone none := by
  obtain ⟨v, hv, -⟩ := hσ' 0 Srt.bool rfl
  have e : EvalTerm c σ' (.var 0) (some v) := hv ▸ .var (i := 0)
  have hp : Holds c clNone.vars.length σ' clNone.post ((some v).isSome && sameResult (some v) (some (bool false))) :=
    .mem e .dv
  by_cases hvt : v = bool true
  · subst hvt
    exact .fails hp (.post (by rw [sameResult_tf] at hp; simpa using hp))
  · exact .fails hp (.ens (t := .var 0) rfl e (by intro h; exact hvt (Option.some.inj h)))

/-- Every instance of `clSome` at a Bool value is decided and gives `true` or nothing. -/
theorem clSome_inst (c : Semantics) (σ' : Subst) (hσ' : c.WellSorted clSome.vars σ') :
    InstIs c σ' clSome (some (bool true)) := by
  obtain ⟨v, hv, -⟩ := hσ' 0 Srt.bool rfl
  have e : EvalTerm c σ' (.var 0) (some v) := hv ▸ .var (i := 0)
  by_cases hvt : v = bool true
  · subst hvt
    exact .gives e (fun t ht => by cases ht; exact e) .top
  · exact .fails .top (.ens (t := .var 0) rfl e (by intro h; exact hvt (Option.some.inj h)))

/-- A `post` `?B ∈ false` that holds gives `B := false`. -/
theorem clNone_post_true {c : Semantics} {σ : Subst} {v : GroundTerm} (hv : EvalTerm c σ (.var 0) (some v))
    (h : Holds c clNone.vars.length σ clNone.post true) : v ≠ bool true := by
  rintro rfl
  generalize hq : clNone.post = q at h
  generalize hb : true = b at h
  cases h with
  | mem h1 h2 =>
    cases hq
    have e1 := (EvalTerm.var_inv h1).trans (EvalTerm.var_inv hv).symm
    rw [e1, EvalTerm.dv_inv h2] at hb
    revert hb; decide
  | _ => cases hq

/-- Every result of `clNone` at every match is none. -/
theorem clNone_res (c : Semantics) (σ : Subst) (r : Option GroundTerm) (h : clNone.Res c σ r) : r = none := by
  rcases h with ⟨hex, -⟩ | ⟨-, ⟨σ₁, v, -, -, ⟨grhs, gens, gpost⟩, -, rfl⟩ | ⟨rfl, -, -⟩⟩
  · exact absurd hex (by decide)
  · exact absurd (Option.some.inj ((EvalTerm.var_inv grhs).trans (EvalTerm.var_inv (gens _ rfl)).symm))
      (clNone_post_true grhs gpost)
  · rfl

/-- A clause without existential variables or an `ensures` whose right side holds no variable is
coherent with itself: the same instance. -/
theorem coherent_self_closed {c : Semantics} {cl : Clause} (hx : cl.exs = [])
    (hn : cl.ens = none) (hv : varOccs cl.rhs = []) : Coherent c cl cl := by
  intro vs σ σ' _ _ _ _ _ _ _
  exact .inl ⟨hx, hx, rfl, rfl, (fun i hi => by rw [hv] at hi; cases hi), (fun t ht => by rw [hn] at ht; cases ht)⟩

/-- The generated sort predicates' clauses that compete are coherent, in every semantics. -/
theorem sortPreds_coherent {c : Semantics} {fn : Fn} (hfn : fn ∈ c.sortPreds) {cl cl' : Clause}
    (hm : cl ∈ fn.clauses) (hm' : cl' ∈ fn.clauses)
    (hc : cl.prio = cl'.prio ∨ (cl.aside = true ∧ cl.prio < cl'.prio) ∨ (cl'.aside = true ∧ cl'.prio < cl.prio)) :
    Coherent c cl cl' := by
  simp only [Semantics.sortPreds, List.mem_append, List.mem_cons, List.mem_filterMap, List.not_mem_nil,
    or_false, Option.map_eq_some_iff] at hfn
  rcases hfn with (rfl | rfl) | ⟨X, -, p, -, rfl⟩
  · simp only [List.mem_singleton] at hm hm'
    subst hm hm'
    exact coherent_self_closed rfl rfl rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hm'
    rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
    · exact coherent_self_closed rfl rfl rfl
    · rcases hc with h | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
    · rcases hc with h | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
    · exact coherent_self_closed rfl rfl rfl

/-- The clauses of `cF [cl]` that compete are coherent where `cl` is coherent with itself. -/
theorem coherentAll_one {cl : Clause} (H : HookParams) (hc : Coherent ((cF [cl]).withHooks H) cl cl) :
    CoherentAll ((cF [cl]).withHooks H) := by
  intro f fn hfn c1 hm c2 hm' hp
  rw [Semantics.lookupFn_eq] at hfn
  have hmem := List.mem_of_find?_eq_some hfn
  rcases List.mem_append.mp hmem with h | h
  · have h' : fn = { label := g1x, args := [], result := Srt.bool, clauses := [cl] } := by
      simpa [Semantics.withHooks, cF] using h
    subst h'
    simp only [List.mem_singleton] at hm hm'
    subst hm hm'
    exact hc
  · exact sortPreds_coherent h hm hm' hp

theorem coherentAll_none (H : HookParams) : CoherentAll ((cF [clNone]).withHooks H) :=
  coherentAll_one H fun _ σ σ' _ _ _ _ _ _ _ =>
    .inr fun r r' h1 h2 => (clNone_res _ σ r h1).trans (clNone_res _ σ' r' h2).symm

/-- **`g1x()` has no value under every interpretation**, by `exNone`. -/
theorem g1x_none_everyH (H : HookParams) : Eval ((cF [clNone]).withHooks H) g1x [] none := by
  refine .exNone (cl := clNone) (σ := []) (lookup_g1x _ H) (by simp) (by decide) (fun i hi => by cases hi) .nil
    (fun t ht => by cases ht) .top (fun cl' hm _ hlt => ?_) ⟨ext true [], clNone_free ▸ ext_agree true [], ext_sorted _ _ _⟩
    (fun σ' _ hσ' => clNone_inst _ σ' hσ')
  simp at hm; subst hm; exact absurd hlt (by decide)

/-- **G1 for a clause with existential variables, for every interpretation**: `g1x()` has no
value, by `eval_noValue_of_exs_none`. -/
theorem g1x_noValue_everyH (H : HookParams) : ¬ ∃ v, Eval ((cF [clNone]).withHooks H) g1x [] (some v) :=
  eval_noValue_of_exs_none (coherentAll_none H) (lookup_g1x _ H) (by simp) (by decide) (σ := [])
    (fun i hi => by cases hi) .nil (fun t ht => by cases ht) .top
    (fun cl' hm _ hlt => by simp at hm; subst hm; exact absurd hlt (by decide))
    ⟨ext true [], clNone_free ▸ ext_agree true [], ext_sorted _ _ _⟩ (fun σ' _ hσ' => clNone_inst _ σ' hσ')

/-- **The point is reached**: with one instance whose `ensures` is `true`, `g1x()` is `true` under
every interpretation, by `clauseEx`. -/
theorem g1x_reached_everyH (H : HookParams) : Eval ((cF [clSome]).withHooks H) g1x [] (some (bool true)) := by
  refine .clauseEx (cl := clSome) (σ := ext true []) (lookup_g1x _ H) (by simp) (ext_sorted _ _ _) .nil
    (fun t ht => by cases ht) .top (fun cl' hm _ hlt => ?_) (by decide) (.var (i := 0))
    (fun t ht => by cases ht; exact .var (i := 0)) .top (fun σ' _ hσ' => clSome_inst _ σ' hσ')
  simp at hm; subst hm; exact absurd hlt (by decide)

end G1Ex

/-! ## G2: the same beside an `[owise]` equation -/

namespace EnsOwise

definition_of defn from "f2-examples/ens-owise.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

def half : Sym := 387

theorem half_named : c.symName half = "Lblhalf" := by decide +kernel

private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn half = some (c.fns[0]'(by decide +kernel)) := rfl
theorem coreOK : c.coreOK = true := by decide_cheap

theorem half_neg4_none (H : HookParams) : Eval (c.withHooks H) half [int (-4)] none :=
  eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H

/-- **G2 on `ens-owise`**: under every interpretation, `Γ` entails `half(-4) = ⊥`; the `[owise]`
equation does not give it 0. -/
theorem half_neg4_gamma (H : HookParams) :
    Γ (c.withHooks H) ⊧
      (KoreAML.den (symApp (c.withHooks H) half (GroundTerm.koreList (c.withHooks H) [int (-4)])) ≡ ⊥) :=
  gamma_bot_everyH coreOK noRaw (by decide +kernel) hfn (by decide +kernel) H (half_neg4_none H)

end EnsOwise

/-! ## G3, G4: the projection's domain and its selector-inverse lemma -/

-- K 7.1.337's text: no selector-domain axiom, so `project:Int` is the one clause of its equation.
namespace Proj

definition_of defn from "f2-examples/starinit.kompile.kore"

noncomputable abbrev c : Semantics := defn.sem

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

def projInt : Sym := 416

theorem projInt_named : c.symName projInt = "Lblproject'Coln'Int" := by decide +kernel

noncomputable abbrev fn : Fn := c.fns[4]'(by decide +kernel)

theorem fn_label : fn.label = projInt := by decide +kernel

/-- `project:Int`'s one clause, its equation `project:Int(kseq(inj{Int,KItem}(V), dotk)) = V`. -/
theorem fn_clauses : fn.clauses =
    [⟨[Srt.int], [.app kseq [.inj Srt.int Srt.kitem (.var 0), .app dotk []]], none, .var 0, none, 50, false, [], .top, .top⟩] := rfl

private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn projInt = some fn := rfl

/-- The interpretation that gives `project:Int(.K)` the value 0 and nothing else. -/
def H0 : HookParams := ⟨fun f vs => if f = projInt ∧ vs = [.ctor dotk []] then some (int 0) else none⟩

/-- `project:Int`'s one clause, `project:Int(kseq(inj{Int,KItem}(V), dotk)) = V`, does not match `.K`. -/
theorem fails_dotk (H : HookParams) : ∀ cl ∈ fn.clauses, Fails (c.withHooks H) [.ctor dotk []] cl := by
  have hok' := (Semantics.ok_withHooks c H).trans hok
  have hsr' := (Semantics.srReady_withHooks c H).trans hsr
  have hmr' := (Semantics.matchReady_withHooks c H).trans hmr
  have hfnH : (c.withHooks H).lookupFn projInt = some fn := by rw [Semantics.lookupFn_withHooks]; exact hfn
  have hnil : ∀ cl ∈ fn.clauses, Exec.clauseMatches c cl [.ctor dotk []] = [] := by decide +kernel
  have hd : ∀ cl ∈ fn.clauses, ∀ σ ∈ Exec.clauseMatches (c.withHooks H) cl [.ctor dotk []],
      Exec.clauseReq (c.withHooks H) 10 cl σ = some false := by
    intro cl hcl σ hσ
    rw [clauseMatches_withHooks c H (by decide +kernel), hnil cl hcl] at hσ
    cases hσ
  intro cl hcl
  have hmem : fn ∈ (c.withHooks H).allFns := (lookupFn_spec hfnH).1
  obtain ⟨L, hL, hclk⟩ := Exec.clauseCtx_of hok' fn hmem
  obtain ⟨hpt, hmf, hlc, hreq, -⟩ := hclk cl hcl
  exact Exec.fails_of_false (Exec.matchCtx_of hmr') (n := 10) (by rw [Semantics.sortsOf_withHooks _ _ noRaw]; decide +kernel)
    hpt hmf hlc hreq
    (fun σ t r h hσ ht => Exec.evalT_sound (sortCtx_of hok' hsr' (Exec.ovlCase_of hmr')) (Exec.clauseCtx_of hok')
      (Exec.matchCtx_of hmr') 10 h hL hσ ht)
    (hd cl hcl)

/-- **The text is silent at `.K`**: the one equation does not apply there and no sentence speaks of
`project:Int(.K)`, so its value is the interpretation's rest: 0 under `H0`, none under
`HookParams.none`. -/
theorem projInt_dotk_open : Eval (c.withHooks H0) projInt [.ctor dotk []] (some (int 0)) ∧
    Eval (c.withHooks HookParams.none) projInt [.ctor dotk []] none := by
  have hl : ∀ H, (c.withHooks H).lookupFn projInt = some fn := fun H => by
    rw [Semantics.lookupFn_withHooks]; exact hfn
  have h0 : (c.withHooks H0).fnRest fn [.ctor dotk []] = some (int 0) := by decide +kernel
  have h1 : (c.withHooks HookParams.none).fnRest fn [.ctor dotk []] = none := by decide +kernel
  have e0 := Eval.rest (hl H0) (fails_dotk H0)
  have e1 := Eval.rest (hl HookParams.none) (fails_dotk HookParams.none)
  rw [h0] at e0; rw [h1] at e1
  exact ⟨e0, e1⟩

end Proj

-- krust's text of `projapp.k`, whose rule applies `project:Int`: it holds `project:Int`'s
-- selector-domain axiom (`\implies{R}(
-- \top{R}(), \equals{R,R}(\ceil{SortInt{},R}(Lblproject'Coln'Int{}(SelectorInput:SortK{})),
-- \exists{R}(VarK:SortInt{}, \equals{SortK{},R}(SelectorInput:SortK{}, kseq{}(inj{SortInt{},
-- SortKItem{}}(VarK:SortInt{}), dotk{}())))))`) and its selector-inverse lemma.
namespace ProjK

definition_of defn from "f2-examples/projapp.kore"

noncomputable abbrev c : Semantics := defn.sem

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

def projInt : Sym := 387

theorem projInt_named : c.symName projInt = "Lblproject'Coln'Int" := by decide +kernel

noncomputable abbrev fn : Fn := c.fns[0]'(by decide +kernel)

theorem fn_label : fn.label = projInt := by decide +kernel

/-- The equation's clause and the clause read from the selector-domain axiom. -/
def eqnCl : Clause := ⟨[Srt.int], [.app kseq [.inj Srt.int Srt.kitem (.var 0), .app dotk []]], none, .var 0, none, 50, false, [], .top, .top⟩
def domCl : Clause := ⟨[Srt.k], [.var 0], none, .app projInt [.var 0], some (.dv Srt.bool (.bool false)), 200, false, [], .top, .top⟩

theorem fn_clauses : fn.clauses = [eqnCl, domCl] := rfl

private theorem hfn : c.lookupFn projInt = some fn := rfl
theorem coreOK : c.coreOK = true := by decide_cheap

kernel_rfl isCtor_withHooks : ∀ (c : Semantics) (H : HookParams), (c.withHooks H).isCtor = c.isCtor

theorem kseq_ctor : c.isCtor kseq = true := by decide +kernel
theorem dotk_ctor : c.isCtor dotk = true := by decide +kernel

/-- A value the equation's pattern matches is an injected Int in `kseq(…, dotk)`. -/
theorem eqn_match {H : HookParams} {σ : Subst} {K : GroundTerm}
    (h : PatVals (c.withHooks H) σ [.app kseq [.inj Srt.int Srt.kitem (.var 0), .app dotk []]] [K]) :
    ∃ w, σ.lookup 0 = some w ∧ K = .ctor kseq [injNormal Srt.int Srt.kitem w, .ctor dotk []] := by
  have hk := kseq_ctor; have hd := dotk_ctor
  rw [← isCtor_withHooks c H] at hk hd
  cases h with
  | cons h _ =>
    cases h with
    | ctor _ hs =>
      cases hs with
      | cons h1 hs =>
        cases hs with
        | cons h2 hs =>
          cases hs
          cases h1 with
          | inj h1 =>
            cases h1 with
            | var hw =>
              cases h2 with
              | ctor _ hn => cases hn; exact ⟨_, hw, rfl⟩
              | hook hp => exact absurd hp (by decide)
              | coll hc => rw [hd] at hc; cases hc
              | ovl hc => rw [hd] at hc; cases hc
    | hook hp => exact absurd hp (by decide)
    | coll hc => rw [hk] at hc; cases hc
    | ovl hc => rw [hk] at hc; cases hc

/-- **G3 on krust's text**: for every H, `project:Int(K)` has no value at every K of sort K that is
not an injected Int in `kseq(…, dotk)`: the equation fails there, and the clause read from the
selector-domain axiom decides with its `ensures` false. -/
theorem projInt_none_off (H : HookParams) (K : GroundTerm) (hK : c.sortOf K = some Srt.k)
    (hoff : ∀ v, K ≠ .ctor kseq [injNormal Srt.int Srt.kitem v, .ctor dotk []]) :
    Eval (c.withHooks H) projInt [K] none := by
  rw [← Semantics.sortOf_withHooks c H noRaw] at hK
  have hfnH : (c.withHooks H).lookupFn projInt = some fn := by rw [Semantics.lookupFn_withHooks]; exact hfn
  refine Eval.ensFails (cl := domCl) (σ := [(0, K)]) hfnH (by rw [fn_clauses]; simp) ?_ ?_
    (fun t ht => nomatch ht) .top ?_ rfl rfl .dv (by decide)
  · intro i s hs
    cases i with
    | zero => cases hs; exact ⟨K, rfl, hK⟩
    | succ i => simp [domCl] at hs
  · exact .cons (.var rfl) .nil
  · intro cl' hcl' _ hlt
    rw [fn_clauses] at hcl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
    rcases hcl' with rfl | rfl
    · exact .intro fun σ _ hpv => by
        obtain ⟨w, -, rfl⟩ := eqn_match hpv
        exact absurd rfl (hoff w)
    · exact absurd hlt (by decide)

/-- `.K` is no injected Int. -/
theorem dotk_off : ∀ v, GroundTerm.ctor dotk [] ≠ .ctor kseq [injNormal Srt.int Srt.kitem v, .ctor dotk []] :=
  fun v h => by cases h

/-- **G3 in `Γ`**: for every H, `Γ` entails `project:Int(K) = ⊥` at every such K. -/
theorem projInt_off_gamma (H : HookParams) (K : GroundTerm) (hK : c.sortOf K = some Srt.k)
    (hoff : ∀ v, K ≠ .ctor kseq [injNormal Srt.int Srt.kitem v, .ctor dotk []]) :
    Γ (c.withHooks H) ⊧
      (KoreAML.den (symApp (c.withHooks H) projInt (GroundTerm.koreList (c.withHooks H) [K])) ≡ ⊥) :=
  gamma_bot_everyH coreOK noRaw (by decide +kernel) hfn (by
    have ha : fn.args = [Srt.k] := by decide +kernel
    rw [ha]; exact OvlLaws.sortsOf_cons_iff.mpr ⟨hK, sortsOf_nil⟩) H (projInt_none_off H K hK hoff)

/-- **G4 on krust's text**: for every H, where `project:Int(K)` has a value v, K is
`kseq(inj{Int,KItem}(v), dotk)`, the selector-inverse lemma's statement at `Eval`'s values. -/
theorem inverse_holds (H : HookParams) (K v : GroundTerm) (hK : c.sortOf K = some Srt.k)
    (hE : Eval (c.withHooks H) projInt [K] (some v)) :
    K = .ctor kseq [injNormal Srt.int Srt.kitem v, .ctor dotk []] := by
  rw [← Semantics.sortOf_withHooks c H noRaw] at hK
  have hfnH : (c.withHooks H).lookupFn projInt = some fn := by rw [Semantics.lookupFn_withHooks]; exact hfn
  generalize hr : (some v : Option GroundTerm) = r at hE
  cases hE with
  | clause hf hmem _ hmatch _ _ _ _ hrhs hens _ =>
    rw [hfnH] at hf; cases hf
    rw [fn_clauses] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · obtain ⟨w, hw, rfl⟩ := eqn_match hmatch
      change EvalTerm _ _ (.var 0) _ at hrhs
      cases hrhs
      rw [hw] at hr; cases hr; rfl
    · have := hens _ rfl
      cases this
  | rest hf hnone =>
    rw [hfnH] at hf; cases hf
    cases hnone domCl (by rw [fn_clauses]; simp) with
    | intro h =>
      cases h [(0, K)] (fun i _ s hs => by
          cases i with
          | zero => cases hs; exact ⟨K, rfl, hK⟩
          | succ i => simp [domCl] at hs)
        (.cons (.var rfl) .nil) with
      | intro ht => cases ht
      | pre h => exact absurd (Holds.top_eq h) (by simp)
  | ensFails => cases hr
  | clauseEx hf hmem _ _ _ _ _ hne =>
    rw [hfnH] at hf; cases hf
    rw [fn_clauses] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact absurd rfl hne
  | exNone => cases hr

end ProjK

/-! ## G5: a function declared total, under `RestTotal` -/

/-- **G5**: under an interpretation that gives every function declared total a value where its
clauses give none (`RestTotal`), a function declared total is total wherever, at each argument list
of its sorts, every clause fails or it has a value. -/
theorem total_of_restTotal {c : Semantics} {H : HookParams} (h : RestTotal c H) {fn : Fn} (hfn : fn ∈ c.fns)
    (ht : fn.total = true) (hlook : c.lookupFn fn.label = some fn)
    (hcl : ∀ vs, c.sortsOf vs = some fn.args → (∀ cl ∈ fn.clauses, Fails (c.withHooks H) vs cl) ∨
      ∃ v, Eval (c.withHooks H) fn.label vs (some v)) (hr : ∀ k ∈ c.params, k.raw = false) :
    Total (c.withHooks H) fn.label := by
  intro fn' hlook' vs hvs
  rw [Semantics.lookupFn_withHooks, hlook] at hlook'
  cases hlook'
  rw [Semantics.sortsOf_withHooks c H hr] at hvs
  rcases hcl vs hvs with hnone | hv
  · exact eval_rest_of_restTotal h hfn ht hlook hvs hnone hr
  · exact hv

/-! ## G6: a parameter symbol and a function with no clause -/

/-- **G6**: a function with no clause and a parameter symbol of its signature with no registry
hook, no open generator, have one value at every argument list of its sorts, under every
interpretation: both are the interpretation's, kept where it has the result sort. (An open
generator's value where the interpretation gives none is its raw application, `paramVal`.) -/
theorem fnRest_nil_eq_paramVal (c : Semantics) (fn : Fn) (k : ParamSig) (hn : k.sig.name = fn.label)
    (ha : k.sig.args = fn.args) (hr : k.sig.result = fn.result) (hi : k.impl = none) (hraw : k.raw = false)
    (hk : c.lookupParam fn.label = some k) (vs : List GroundTerm) (hvs : c.sortsOf vs = some fn.args) :
    c.fnRest fn vs = c.paramVal fn.label vs := by
  simp [Semantics.fnRest, CellCollection.valueSorts, CellCollection.valueSort, hvs,
    Semantics.paramVal, hk, hi, hraw, hr]

/-- **G6, for every interpretation**: under each H, a function with no clause and a parameter symbol
of its signature (no registry hook, no open generator) have one value at every argument list of
its sorts, H's where it has the result sort. -/
theorem fnRest_nil_eq_paramVal_everyH (c : Semantics) (H : HookParams) (fn : Fn) (k : ParamSig)
    (hn : k.sig.name = fn.label) (ha : k.sig.args = fn.args) (hr : k.sig.result = fn.result) (hi : k.impl = none)
    (hraw : k.raw = false) (hk : c.lookupParam fn.label = some k) (vs : List GroundTerm)
    (hvs : (c.withHooks H).sortsOf vs = some fn.args) :
    (c.withHooks H).fnRest fn vs = (c.withHooks H).paramVal fn.label vs :=
  fnRest_nil_eq_paramVal (c.withHooks H) fn k hn ha hr hi hraw hk vs hvs

/-- **A function's rest, as an expression in the interpretation**: at argument lists of the
function's sorts, its value where every clause fails is the interpretation's, kept where it has the
result sort. Stated of one semantics, so that two definitions, one holding `fn` as a function with
no clause and one holding a parameter of its name, can be compared through it
(`paramVal_eq_hooks`). -/
theorem fnRest_eq_hooks (c : Semantics) (fn : Fn) (vs : List GroundTerm) (hvs : c.sortsOf vs = some fn.args) :
    c.fnRest fn vs = (c.hooks.app fn.label vs).filter (c.sortOf · == some fn.result) := by
  simp [Semantics.fnRest, CellCollection.valueSorts, CellCollection.valueSort, hvs]

/-- **A parameter's value, as an expression in the interpretation**: for a parameter that no registry
hook interprets and that is no open generator, its value at every argument list is the
interpretation's, kept where it has the result sort. With `fnRest_eq_hooks`, the value `ΓFallback`
states of a function without clauses and the value `ΓDomains` states of such a parameter of its
signature are one expression in the interpretation. -/
theorem paramVal_eq_hooks (c : Semantics) (f : Sym) (k : ParamSig) (hk : c.lookupParam f = some k)
    (hi : k.impl = none) (hraw : k.raw = false) (vs : List GroundTerm) :
    c.paramVal f vs = (c.hooks.app f vs).filter (c.sortOf · == some k.sig.result) := by
  unfold Semantics.paramVal
  rw [hk]
  simp only [hi, hraw, Bool.false_eq_true, ↓reduceIte]

/-! ## G7: `_Set_` at a common member -/

/-- **G7**: `_Set_` applied to two sets with a member in common is no silent point, and `hook` gives
it no value there, so `Γ` states ⊥ at it under every interpretation (`silentKey_fixed`). -/
theorem setIdem_bot :
    silent setConcat [.set Srt.set [int 1], .set Srt.set [int 1]] = false ∧
    hook setConcat [.set Srt.set [int 1], .set Srt.set [int 1]] = some none := by decide +kernel

/-! ## `rest_undetermined`: where every clause fails, `Γ` states the interpretation's value -/

namespace RestOpen
/-- A semantics with the configuration `<k> K </k>`, the generated counter and one function
`F : Int → Int` with no clause, not declared total. -/
def F : Sym := nRegSyms + 4
def fnF : Fn := ⟨F, [Srt.int], Srt.int, [], false⟩
def nc : Semantics :=
  { lib := { sortsBelowKItem := [Srt.int] }
    sortNames := ["KCell", "KCellOpt"]
    symNames := ["LblisKCell", "LblisKCellOpt", "Lbl'-LT-'k'-GT-'", "LblnoKCell", "LblF"]
    userSorts := [Srt.top, Srt.topFrag, nRegSorts, nRegSorts + 1, Srt.counter, Srt.counterOpt]
    ctors := [⟨topLabel, [nRegSorts, Srt.counter], Srt.top⟩, ⟨topFragLabel, [nRegSorts + 1, Srt.counterOpt], Srt.topFrag⟩,
      ⟨nRegSyms + 2, [Srt.k], nRegSorts⟩, ⟨nRegSyms + 3, [], nRegSorts + 1⟩,
      ⟨counterLabel, [Srt.int], Srt.counter⟩, ⟨noCounter, [], Srt.counterOpt⟩]
    fns := [fnF]
    userSubsorts := [(nRegSorts, nRegSorts + 1), (Srt.counter, Srt.counterOpt)]
    pgmSort := Srt.k
    rules := [] }
def Hc : HookParams := ⟨fun f _ => if f = F then some (int 0) else none⟩
end RestOpen

/-- A function's application to values, as `Γ` writes it. -/
abbrev fnApp (c : Semantics) (f : Sym) (vs : List GroundTerm) : KoreAML.P :=
  KoreAML.den (symApp c f (GroundTerm.koreList c vs))

/-- At values where every clause of a function fails, `Γ` holds its guarded fallback equation: its
rest where no clause applies in the model (`fallbackItems`). -/
theorem gamma_rest {c : Semantics} {f : Sym} {fn : Fn} (hfn : c.lookupFn f = some fn) {vs : List GroundTerm}
    (hvs : c.sortsOf vs = some fn.args) (hfail : ∀ cl ∈ fn.clauses, Fails c vs cl) :
    ∀ it ∈ fallbackItems c fn vs, Γ c it.pat := by
  obtain ⟨hmem, -⟩ := lookupFn_spec hfn
  exact fun it hit => Or.inr (Or.inr ⟨fn, vs, hmem, hvs, hfail, it, hit, rfl⟩)

/-- **The value model of a semantics `coreOK` accepts whose functions meet `FnHyp`** satisfies `Γ`
(`stdI_V_model_coreEx`, the model `consistent_of_coreEx` exhibits), and where every clause of a
function fails at values of its argument sorts it holds the function's rest graph there
(`AtT.sat_restGraph`: `f` at those values is `Eval`'s result, which `Eval.rest` and `FnDet` make
the rest). -/
theorem valueModel_rest (c : Semantics) (hok : c.coreOK = true) (hf : FnHyp c) :
    (Model.stdI_T c (Model.StepV c) ⊧ᴵP Γ c) ∧
    ∀ {fn : Fn} {vs : List GroundTerm}, fn ∈ c.allFns → c.sortsOf vs = some fn.args →
      (∀ cl ∈ fn.clauses, Fails c vs cl) →
      Model.stdI_T c (Model.StepV c) ⊧ᴵ (KoreAML.den (symApp c fn.label (GroundTerm.koreList c vs)) ≡
        (match c.fnRest fn vs with
          | some v => den c v
          | none => ⊥)) := by
  have h := Semantics.coreOK_iff_ex.mp hok
  have hm := Model.hypModelCore_of_coreEx h (fnModel_of_fnHypCEx h hf).1
  refine ⟨fun φ hφ => Model.stdI_V_model_coreEx hm (fnModel_of_fnHypCEx h hf).2
    (fun fn hfn cl hcl =>
      have hcp := (Semantics.sortedOKClEx_parts (Semantics.sortedOKClEx_of_sortedOKEx
        (Semantics.coreOKEx_parts h).1)).2.1 fn hfn cl hcl
      ⟨hcp.1, (Semantics.clausePlainOpenEx_parts hcp.2).1, (Semantics.clausePlainOpenEx_parts hcp.2).2.1⟩)
    (clausePreDecided_of_fnHypCEx h hf) (clausePostDecided_of_fnHypCEx h hf) hf.2.2.2.2.2 φ (Or.inl hφ),
    fun hfn hvs hfail => Model.AtT.sat_restGraph hm hfn hvs hfail⟩

/-- **`rest_undetermined`: `Γ` does not determine a function where every clause fails.** At an
argument list where every clause of `f` fails under H₀ and under Hv, H₀ giving no rest and Hv the
rest `v`: over all interpretations `Γ` entails neither that `f(vs)` has no value nor that it is `v`.
Under H₀ it is ⊥, under Hv it is `v`, in the value model of each (`valueModel_rest`), which is a
model of `Γ`. `Γ` itself states the rest only where no clause applies in the model (the guarded
`fallbackEquation`), a guard the value model meets at values where every clause fails. -/
theorem rest_undetermined (c : Semantics) (hok : c.coreOK = true) (hr : ∀ k ∈ c.params, k.raw = false)
    {f : Sym} {fn : Fn} (hfn : c.lookupFn f = some fn) {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args)
    {v : GroundTerm} (hv : c.sortOf v = some fn.result) {H₀ Hv : HookParams}
    (hfail₀ : ∀ cl ∈ fn.clauses, Fails (c.withHooks H₀) vs cl)
    (hfailv : ∀ cl ∈ fn.clauses, Fails (c.withHooks Hv) vs cl)
    (h0 : (c.withHooks H₀).fnRest fn vs = none) (h1 : (c.withHooks Hv).fnRest fn vs = some v)
    (hfn₀ : FnHyp (c.withHooks H₀)) (hfnv : FnHyp (c.withHooks Hv)) :
    ¬ (∀ H : HookParams, Γ (c.withHooks H) ⊧ (fnApp (c.withHooks H) f vs ≡ ⊥)) ∧
    ¬ (∀ H : HookParams, Γ (c.withHooks H) ⊧ (fnApp (c.withHooks H) f vs ≡ den (c.withHooks H) v)) := by
  have hl : ∀ H, (c.withHooks H).lookupFn f = some fn := fun H => by rw [Semantics.lookupFn_withHooks]; exact hfn
  have hs : ∀ H, (c.withHooks H).sortsOf vs = some fn.args := fun H => by
    rw [Semantics.sortsOf_withHooks c H hr]; exact hvs
  have hlab : fn.label = f := (lookupFn_spec hfn).2
  constructor
  · intro hall
    obtain ⟨hIΓ, hgr⟩ := valueModel_rest (c.withHooks Hv) ((Semantics.coreOK_withHooks c _).trans hok) hfnv
    have hD := defOK hIΓ
    have hfb := hgr (lookupFn_spec (hl Hv)).1 (hs Hv) hfailv
    rw [h1, hlab] at hfb
    have hbot := hall Hv hIΓ
    obtain ⟨a, ha, -⟩ := den_single hIΓ (c := c.withHooks Hv)
      (by rw [Semantics.sortOf_withHooks c _ hr]; exact hv) KoreAML.val0
    have e1 := (KoreAML.interp_equal hD).mp (hfb KoreAML.val0 default) a
    have e2 := (KoreAML.interp_equal hD).mp (hbot KoreAML.val0 default) a
    exact absurd (e2.mp (e1.mpr ((ha a).mpr rfl))) (by simp [Pattern.interpret])
  · intro hall
    obtain ⟨hIΓ, hgr⟩ := valueModel_rest (c.withHooks H₀) ((Semantics.coreOK_withHooks c _).trans hok) hfn₀
    have hD := defOK hIΓ
    have hfb := hgr (lookupFn_spec (hl H₀)).1 (hs H₀) hfail₀
    rw [h0, hlab] at hfb
    have hval := hall H₀ hIΓ
    obtain ⟨a, ha, -⟩ := den_single hIΓ (c := c.withHooks H₀)
      (by rw [Semantics.sortOf_withHooks c _ hr]; exact hv) KoreAML.val0
    have e1 := (KoreAML.interp_equal hD).mp (hfb KoreAML.val0 default) a
    have e2 := (KoreAML.interp_equal hD).mp (hval KoreAML.val0 default) a
    exact e1.mp (e2.mpr ((ha a).mpr rfl))

namespace RestOpen

theorem nc_coreOK : nc.coreOK = true := by decide_cheap
theorem nc_noRaw : ∀ k ∈ nc.params, k.raw = false := by decide +kernel

/-- `F` has no clause, so `FnHyp` holds under every interpretation: `F`'s result everywhere is its
rest, and it is not declared total. -/
theorem nc_fnHyp (H : HookParams) : FnHyp (nc.withHooks H) := by
  have hlook : (nc.withHooks H).lookupFn fnF.label = some fnF := by rw [Semantics.lookupFn_withHooks]; rfl
  have hp : (nc.withHooks H).plain = true := (Semantics.plain_withHooks nc H).trans (by decide +kernel)
  have hfns : (nc.withHooks H).fns = [fnF] := rfl
  refine ⟨fun fn hfn vs _ => ?_, fun fn hfn ht => ?_, fun fn hfn => ?_, fun fn hfn cl hcl => ?_,
    openDecided_of_plain (fun r hr => needsWitness_of_binds ((Semantics.plain_parts hp).1 r hr))
      (fun fn hfn cl hcl => Clause.needsWitness_of_binds ((Semantics.plain_parts hp).2.1 fn hfn cl hcl)),
    openLaws_of_plain (Semantics.plain_parts hp).2.2⟩
  · rw [hfns] at hfn; rw [List.mem_singleton.mp hfn]
    exact ⟨_, .rest hlook fun cl hcl => by simp [fnF] at hcl⟩
  · rw [hfns] at hfn; rw [List.mem_singleton.mp hfn] at ht; cases ht
  · rw [hfns] at hfn; rw [List.mem_singleton.mp hfn]
    intro cl cl' h
    simp [fnF, pairs] at h
  · rw [hfns] at hfn; rw [List.mem_singleton.mp hfn] at hcl
    simp [fnF] at hcl

/-- **`rest_undetermined` at `F(0)`**: `F` has no clause, so over all interpretations `Γ` entails
neither `F(0) = ⊥` (under `Hc` it is 0) nor `F(0) = 0` (under `HookParams.none` it is ⊥). -/
theorem F0_undetermined :
    ¬ (∀ H : HookParams, Γ (nc.withHooks H) ⊧ (fnApp (nc.withHooks H) F [int 0] ≡ ⊥)) ∧
    ¬ (∀ H : HookParams, Γ (nc.withHooks H) ⊧ (fnApp (nc.withHooks H) F [int 0] ≡ den (nc.withHooks H) (int 0))) :=
  rest_undetermined nc nc_coreOK nc_noRaw (f := F) (fn := fnF) rfl (by decide +kernel) (v := int 0) (by decide +kernel)
    (H₀ := HookParams.none) (Hv := Hc) (fun cl hcl => by simp [fnF] at hcl) (fun cl hcl => by simp [fnF] at hcl)
    (by decide +kernel) (by decide +kernel) (nc_fnHyp _) (nc_fnHyp _)

end RestOpen

/-! ## G7, for every interpretation -/

def ki (n : Int) : GroundTerm := .inj Srt.int Srt.kitem (int n)
def set1 : GroundTerm := .set Srt.set [ki 1]

/-- `_Set_`'s signature in the registry. -/
def setConcatSig : CtorSig := (lookupSig hookSigs setConcat).getD default

theorem setConcatSig_ok : lookupSig hookSigs setConcat = some setConcatSig ∧ setConcatSig.name = setConcat ∧
    setConcatSig.args = [Srt.set, Srt.set] := by decide +kernel

/-- `_Set_` is no key of `silentTable`: it has no silent point. -/
theorem setConcat_not_silent (vs : List GroundTerm) : silent setConcat vs = false := by
  cases h : silent setConcat vs with
  | false => rfl
  | true => exact absurd (silentKey_of_silent h) (by decide +kernel)

/-- **G7, for every interpretation**: in every semantics and under every H, `Γ` holds
`_Set_(S₁, S₂) = ⊥` at sets where `hook` gives the concatenation no value (a member in common). -/
theorem setIdem_gamma (c : Semantics) (H : HookParams) {vs : List GroundTerm}
    (hvs : (c.withHooks H).sortsOf vs = some [Srt.set, Srt.set]) (hh : hook setConcat vs = some none) :
    Γ (c.withHooks H) (fnApp (c.withHooks H) setConcat vs ≡ ⊥) :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨setConcatSig, vs, none, (lookupSig_spec setConcatSig_ok.1).1,
    by rw [setConcatSig_ok.2.2]; exact hvs, hh, fun _ => setConcat_not_silent vs, rfl⟩)))))

open RestOpen in
/-- **G7 at `{1} {1}`**, on `RestOpen.nc`: under every interpretation `Γ` holds `_Set_({1}, {1}) = ⊥`. -/
theorem setIdem_everyH (H : HookParams) :
    Γ (nc.withHooks H) (fnApp (nc.withHooks H) setConcat [set1, set1] ≡ ⊥) :=
  setIdem_gamma nc H (by rw [Semantics.sortsOf_withHooks nc H nc_noRaw]; decide +kernel) (by decide +kernel)

/-- `silent` and `hookRes` over a table `T` in `silentTable`'s place. -/
def silentWith (T : List (Sym × (List GroundTerm → Bool))) (f : Sym) (vs : List GroundTerm) : Bool :=
  match T.find? (·.1 == f) with
  | some (_, p) => p vs
  | none => false
def hookResWith (T : List (Sym × (List GroundTerm → Bool))) (c : Semantics) (f : Sym)
    (vs : List GroundTerm) : Option (Option GroundTerm) :=
  if silentWith T f vs then (hook f vs).map fun r => r.or (c.fallback f vs) else hook f vs
theorem hookResWith_table (c : Semantics) (f : Sym) (vs : List GroundTerm) :
    c.hookRes f vs = hookResWith silentTable c f vs := rfl

/-- The interpretation that answers the empty set everywhere. -/
def Hempty : HookParams := ⟨fun _ _ => some (.set Srt.set [])⟩

open RestOpen in
/-- **The point is reached**: were `_Set_` a key of `silentTable` at a common member, its value
there would be the interpretation's: the empty set under `Hempty`, where `hookRes` gives none. -/
theorem setIdem_reached :
    hookResWith ((setConcat, fun _ => true) :: silentTable) (nc.withHooks Hempty) setConcat [set1, set1] =
      some (some (.set Srt.set [])) ∧
    (nc.withHooks Hempty).hookRes setConcat [set1, set1] = some none := by decide +kernel

/-! ## G8: `ruleRightDefined`, the text's rule axiom entails the read one -/

section RightDefined


theorem eraseDups_drop {α : Type} [DecidableEq α] {A X Y : List α} (hX : ∀ x ∈ X, x ∈ A) :
    (A ++ X ++ Y ++ Y).eraseDups = (A ++ Y).eraseDups := by
  have hsub : ∀ y ∈ Y, y ∈ A ++ X ++ Y := fun y hy => List.mem_append_right _ hy
  rw [List.eraseDups_append (as := A ++ X ++ Y), List.eraseDups_append (as := A ++ X),
    List.eraseDups_append (as := A)]
  rw [List.eraseDups_append (as := A)]
  have h1 : Y.removeAll (A ++ X ++ Y) = [] := by
    simp only [List.removeAll, List.filter_eq_nil_iff]
    intro y hy
    have h := hsub y hy
    simp only [List.mem_append] at h
    rcases h with (h | h) | h <;> simp [h]
  have h2 : X.removeAll A = [] := by
    simp only [List.removeAll, List.filter_eq_nil_iff]
    intro x hx
    simp [hX x hx]
  have h3 : Y.removeAll (A ++ X) = Y.removeAll A := by
    simp only [List.removeAll]
    refine List.filter_congr fun y _ => ?_
    by_cases hy : y ∈ A
    · simp [hy]
    · by_cases hy' : y ∈ X
      · exact absurd (hX y hy') hy
      · simp [hy, hy']
  rw [h1, h2, h3]
  simp

theorem varsOfList_append : ∀ (ps qs : List Kore.Pattern),
    KoreAML.varsOfList (ps ++ qs) = KoreAML.varsOfList ps ++ KoreAML.varsOfList qs
  | [], qs => by simp [KoreAML.varsOfList]
  | p :: ps, qs => by
    simp only [List.cons_append, KoreAML.varsOfList, varsOfList_append ps qs, List.append_assoc]

theorem freeOfList_append (b : List KoreAML.VarKey) : ∀ (ps qs : List Kore.Pattern),
    KoreAML.freeOfList b (ps ++ qs) = KoreAML.freeOfList b ps ++ KoreAML.freeOfList b qs
  | [], qs => by simp [KoreAML.freeOfList]
  | p :: ps, qs => by
    simp only [List.cons_append, KoreAML.freeOfList, freeOfList_append b ps qs, List.append_assoc]

/-- The premise `⌈R⌉` appended to a rewrite's left side changes neither the variable table nor the
guarded variables: its variables are the right side's, met later anyway. -/
theorem table_ceil (C : Kore.KSort) (ps : List Kore.Pattern) (R : Kore.Pattern) :
    KoreAML.tableOf [] (.rewrites C (.and C (ps ++ [.ceil C C R])) R) = KoreAML.tableOf [] (.rewrites C (.and C ps) R) := by
  simp only [KoreAML.tableOf, List.map_nil, List.nil_append, KoreAML.varsOf, varsOfList_append,
    KoreAML.varsOfList, List.append_nil]
  have := eraseDups_drop (A := KoreAML.sortVarsOf C ++ (KoreAML.sortVarsOf C ++ KoreAML.varsOfList ps))
    (X := KoreAML.sortVarsOf C ++ KoreAML.sortVarsOf C) (Y := KoreAML.varsOf R)
    (fun x hx => by simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> exact .inl h)
  simpa only [List.append_assoc] using this

theorem free_ceil (C : Kore.KSort) (ps : List Kore.Pattern) (R : Kore.Pattern) :
    (([] : List Kore.SortVar).map KoreAML.sortVarKey ++ KoreAML.freeOf [] (.rewrites C (.and C (ps ++ [.ceil C C R])) R)).eraseDups =
    (([] : List Kore.SortVar).map KoreAML.sortVarKey ++ KoreAML.freeOf [] (.rewrites C (.and C ps) R)).eraseDups := by
  simp only [List.map_nil, List.nil_append, KoreAML.freeOf, freeOfList_append, KoreAML.freeOfList, List.append_nil]
  have := eraseDups_drop (A := KoreAML.freeOfList [] ps) (X := []) (Y := KoreAML.freeOf [] R) (fun x hx => by cases hx)
  simpa only [List.append_nil, List.append_assoc] using this

/-- For a rule with no existential variables (`r.exs = []`) and whose predicates `pre` and `post` are
`\top`, in every semantics: `prioRuleK` is `UndefRhsWitness.textRuleK` with `⌈rhs ∧ ens⌉` appended to its
left side, whose conjuncts are the left side and the `requires`, and the competitors' negation where
there are competitors. -/
theorem prio_eq_text (c : Semantics) (r : Rule) (hex : r.exs = []) (hpre : r.pre = .top)
    (hpost : r.post = .top) : ∃ (C : Kore.KSort) (l q R : Kore.Pattern) (ps : List Kore.Pattern),
    (ps = [l, q] ∨ ∃ n, ps = [l, q, n]) ∧
    UndefRhsWitness.textRuleK c r = .rewrites C (.and C ps) R ∧ prioRuleK c r = .rewrites C (.and C (ps ++ [.ceil C C R])) R := by
  rw [prioRuleK_top hex hpre hpost]
  unfold UndefRhsWitness.textRuleK
  dsimp only
  by_cases hc : ((c.rules.filter (·.prio < r.prio)).map fun r' => applies c r' (canonRulePres r')).isEmpty = true
  · rw [if_pos hc, if_pos hc]; exact ⟨_, _, _, _, _, .inl rfl, rfl, rfl⟩
  · rw [if_neg hc, if_neg hc]; exact ⟨_, _, _, _, _, .inr ⟨_, rfl⟩, rfl, rfl⟩

/-- **G8** (`ReadingNote.ruleRightDefined`): for every semantics and every rule with no existential
variables (`r.exs = []`) and whose predicates `pre` and `post` are `\top`, so under every interpretation of
the points the text leaves open, the rule's axiom as the text writes it (`UndefRhsWitness.textRuleK`: no premise
`⌈rhs ∧ ens⌉`), with the definedness axioms, entails the axiom `Γ` reads (`prioRuleK`). The
competitors' negation, the priority reading, is in both. -/
theorem ruleRightDefined_weaker (c : Semantics) (r : Rule) (hex : r.exs = []) (hpre : r.pre = .top)
    (hpost : r.post = .top) :
    (fun φ => φ = (UndefRhsWitness.textRuleItem c r).pat ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ⊧
      (KoreAML.trAxiom [] [] ⟨0, "kernel", { sortVars := [], pattern := prioRuleK c r, attributes := [] }⟩).pat := by
  intro M _ I hI
  have hD : KoreAML.DefOK I := KoreAML.defOK_of fun x => hI _ (.inr ⟨x, rfl⟩)
  have h := hI _ (.inl rfl)
  obtain ⟨C, l, q, R, ps, hps, ht, hp⟩ := prio_eq_text c r hex hpre hpost
  intro e m
  have h1 := h e m
  unfold UndefRhsWitness.textRuleItem KoreAML.trAxiom at h1
  unfold KoreAML.trAxiom
  dsimp only at h1 ⊢
  rw [ht] at h1
  rw [hp, table_ceil, free_ceil]
  have hs : ∀ L, KoreAML.sortOf [] (.rewrites C L R) = some C := fun _ => rfl
  simp only [hs] at h1 ⊢
  rw [interpret_impl] at h1 ⊢
  intro hg
  have h2 := h1 hg
  rw [KoreAML.interp_equal hD] at h2 ⊢
  intro a
  have h3 := h2 a
  generalize KoreAML.tableOf [] (.rewrites C (.and C ps) R) = tb at h3 ⊢
  rw [KoreAML.tr] at h3 ⊢
  unfold KoreAML.sRewrites at h3 ⊢
  rw [KoreAML.interp_sImp] at h3 ⊢
  refine ⟨fun h' => h'.1, fun ha => ⟨ha, fun hL => (h3.mpr ha).2 ?_⟩⟩
  rcases hps with rfl | ⟨n, rfl⟩
  · simp only [List.cons_append, List.nil_append] at hL
    rw [tr_and3, KoreAML.interp_sAnd, KoreAML.interp_sAnd] at hL
    rw [tr_and2, KoreAML.interp_sAnd]
    exact ⟨hL.1, hL.2.1⟩
  · simp only [List.cons_append, List.nil_append] at hL
    rw [tr_and4, KoreAML.interp_sAnd, KoreAML.interp_sAnd, KoreAML.interp_sAnd] at hL
    rw [tr_and3, KoreAML.interp_sAnd, KoreAML.interp_sAnd]
    exact ⟨hL.1, hL.2.1, hL.2.2.1⟩

end RightDefined

/-! ## G8 for every rule and every interpretation -/

section RightDefinedAll

/-- A rule's axiom as the text writes it, for any rule: `prioRuleK` without its conjunct `⌈right⌉`,
`\rewrites(lhs ∧ ⌈req = true⌉ ∧ pre ∧ ¬ ⋁ competitors, right)`, `right` the right side under its
binder with the `ensures` and `post` (`ruleRight`). -/
def textRuleKAll (c : Semantics) (r : Rule) : Kore.Pattern :=
  let C := srtOf c topCellSort
  let vs := canonVars c r.vars
  let comps := (c.rules.filter (·.prio < r.prio)).map fun r' => applies c r' (canonRulePres r')
  let left := [Term.kore c vs r.lhs, reqPat c C (r.req.map (Term.kore c vs))] ++ Cond.conj c vs C r.pre
  if comps.isEmpty then .rewrites C (.and C left) (ruleRight c r)
  else .rewrites C (.and C (left ++ [.not C (anyOfC C comps)])) (ruleRight c r)

/-- In every semantics, for every rule: `prioRuleK` is `textRuleKAll` with `⌈right⌉` appended to
its left side, which has a conjunct. -/
theorem prio_eq_textAll (c : Semantics) (r : Rule) : ∃ (C : Kore.KSort) (R : Kore.Pattern) (ps : List Kore.Pattern),
    ps ≠ [] ∧ textRuleKAll c r = .rewrites C (.and C ps) R ∧
      prioRuleK c r = .rewrites C (.and C (ps ++ [.ceil C C R])) R := by
  unfold textRuleKAll prioRuleK
  dsimp only
  by_cases hc : ((c.rules.filter (·.prio < r.prio)).map fun r' => applies c r' (canonRulePres r')).isEmpty = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨_, _, _, by simp, rfl, rfl⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    refine ⟨_, _, _, ?_, rfl, ?_⟩
    · simp
    · simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- A conjunction with one more conjunct at its end holds only of elements of the conjunction
without it. -/
theorem trAndList_init {M : Type} {I : Interpretation KoreAML.Sym M} (ctx : KoreAML.Ctx) (s : KoreAML.P)
    (x : Kore.Pattern) (e : Valuation M) (a : M) : ∀ (ps : List Kore.Pattern), ps ≠ [] →
    (KoreAML.trAndList ctx s (ps ++ [x])).interpret I e a → (KoreAML.trAndList ctx s ps).interpret I e a
  | [], h, _ => absurd rfl h
  | [p], _, h => by
    simp only [List.cons_append, List.nil_append, KoreAML.trAndList] at h ⊢
    exact (KoreAML.interp_sAnd.mp h).1
  | p :: q :: ps, _, h => by
    simp only [List.cons_append, KoreAML.trAndList] at h ⊢
    rw [KoreAML.interp_sAnd] at h ⊢
    exact ⟨h.1, trAndList_init ctx s x e a (q :: ps) (by simp) h.2⟩

/-- **G8 for every rule** (`ReadingNote.ruleRightDefined`): in every semantics, for every rule,
with existential variables, a `pre` and a `post` or without, the rule's axiom as the text writes
it (`textRuleKAll`: no premise `⌈right⌉`), with the definedness axioms, entails the axiom `Γ`
reads (`prioRuleK`). -/
theorem ruleRightDefined_weaker_all (c : Semantics) (r : Rule) :
    (fun φ => φ = (KoreAML.trAxiom [] [] ⟨0, "kernel", { sortVars := [], pattern := textRuleKAll c r, attributes := [] }⟩).pat ∨
        ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ⊧
      (KoreAML.trAxiom [] [] ⟨0, "kernel", { sortVars := [], pattern := prioRuleK c r, attributes := [] }⟩).pat := by
  intro M _ I hI
  have hD : KoreAML.DefOK I := KoreAML.defOK_of fun x => hI _ (.inr ⟨x, rfl⟩)
  have h := hI _ (.inl rfl)
  obtain ⟨C, R, ps, hps, ht, hp⟩ := prio_eq_textAll c r
  intro e m
  have h1 := h e m
  unfold KoreAML.trAxiom at h1
  unfold KoreAML.trAxiom
  dsimp only at h1 ⊢
  rw [ht] at h1
  rw [hp, table_ceil, free_ceil]
  have hs : ∀ L, KoreAML.sortOf [] (.rewrites C L R) = some C := fun _ => rfl
  simp only [hs] at h1 ⊢
  rw [interpret_impl] at h1 ⊢
  intro hg
  have h2 := h1 hg
  rw [KoreAML.interp_equal hD] at h2 ⊢
  intro a
  have h3 := h2 a
  generalize KoreAML.tableOf [] (.rewrites C (.and C ps) R) = tb at h3 ⊢
  rw [KoreAML.tr] at h3 ⊢
  unfold KoreAML.sRewrites at h3 ⊢
  rw [KoreAML.interp_sImp] at h3 ⊢
  refine ⟨fun h' => h'.1, fun ha => ⟨ha, fun hL => (h3.mpr ha).2 ?_⟩⟩
  rw [KoreAML.tr] at hL ⊢
  exact trAndList_init _ _ _ _ _ ps hps hL

/-- **`ruleRightDefined`, for every interpretation**: under every H, for every rule of every
semantics, the text's axiom of the rule entails the axiom `Γ (c.withHooks H)` reads. -/
theorem ruleRightDefined_everyH (c : Semantics) (H : HookParams) (r : Rule) :
    (fun φ => φ = (KoreAML.trAxiom [] [] ⟨0, "kernel",
          { sortVars := [], pattern := textRuleKAll (c.withHooks H) r, attributes := [] }⟩).pat ∨
        ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ⊧
      (KoreAML.trAxiom [] [] ⟨0, "kernel",
        { sortVars := [], pattern := prioRuleK (c.withHooks H) r, attributes := [] }⟩).pat :=
  ruleRightDefined_weaker_all (c.withHooks H) r

/-- On a rule with no existential variables and `\top` predicates, `textRuleKAll` is
`UndefRhsWitness.textRuleK`, the text's axiom of G8. -/
theorem textRuleKAll_top (c : Semantics) (r : Rule) (hex : r.exs = []) (hpre : r.pre = .top)
    (hpost : r.post = .top) : textRuleKAll c r = UndefRhsWitness.textRuleK c r := by
  simp only [textRuleKAll, UndefRhsWitness.textRuleK, ruleRight, hex, hpre, hpost, Cond.conj, Cond.isTop, ite_true,
    List.filterMap_nil, List.foldr_nil, List.append_nil, List.cons_append, List.nil_append]

end RightDefinedAll

/-! ## G9: `existsDropped`, the text's rewrite axiom entails the one without the binder -/

section ExistsDropped

/-- The item of the rewrite axiom `\rewrites{C}(L, R)` with no sort variables (`trAxiom`). -/
def rwItem (C : Kore.KSort) (L R : Kore.Pattern) : KoreAML.Item :=
  KoreAML.trAxiom [] [] ⟨0, "kernel", { sortVars := [], pattern := .rewrites C L R, attributes := [] }⟩

/-- The guards of that item: one for each free variable of the axiom, numbered by its table. -/
def rwGuards (C : Kore.KSort) (L R : Kore.Pattern) : List KoreAML.P :=
  ((([] : List Kore.SortVar).map KoreAML.sortVarKey ++ KoreAML.freeOf [] (.rewrites C L R)).eraseDups).map
    (KoreAML.guardOf (KoreAML.tableOf [] (.rewrites C L R)))

/-- The item's pattern: under the guards, the translated rewrite is all of the sort C. -/
theorem rwItem_pat (C : Kore.KSort) (L R : Kore.Pattern) :
    (rwItem C L R).pat = (KoreAML.conjList (rwGuards C L R) ⇒
      (KoreAML.sRewrites (KoreAML.trSort (KoreAML.tableOf [] (.rewrites C L R)) C)
          (KoreAML.tr ⟨KoreAML.tableOf [] (.rewrites C L R), []⟩ L)
          (KoreAML.tr ⟨KoreAML.tableOf [] (.rewrites C L R), []⟩ R) ≡
        KoreAML.inhOf (KoreAML.trSort (KoreAML.tableOf [] (.rewrites C L R)) C))) := by
  unfold rwItem rwGuards KoreAML.trAxiom
  have hs : KoreAML.sortOf [] (.rewrites C L R) = some C := rfl
  simp only [hs]
  rw [KoreAML.tr]

/-- **G9** (`ReadingNote.existsDropped`): the rewrite axiom `\rewrites{C}(L, \exists Z:s. R)` as
the text writes it, with the definedness axioms, entails `\rewrites{C}(L, R)`, the axiom the reader
reads where the binder binds nothing, in every interpretation: nothing is asked of the sort s of Z,
which may have no element. The premises are about the numbering of the two sentences' variables
(`tableOf` numbers a sentence's variables in the order it first holds them, the binder's among
them): `hC`, `hL`, `hR`, the sort C, the left side and R translate to one pattern under both
tables; `hG`, the free variables' guards are the same; `hZ`, the binder's index is not free in the
translated R (Z is not free in R). Each is an equation between computed values of the two
sentences. Where s has an element the text's right side is R's; where it has none it is empty,
and the text's sentence then states `L → ⊥`, of which `L → •R` is a consequence. -/
theorem existsDropped_weaker (C : Kore.KSort) (L R : Kore.Pattern) (Z : Kore.EVar)
    (hC : KoreAML.trSort (KoreAML.tableOf [] (.rewrites C L (.exist C Z R))) C =
      KoreAML.trSort (KoreAML.tableOf [] (.rewrites C L R)) C)
    (hL : KoreAML.tr ⟨KoreAML.tableOf [] (.rewrites C L (.exist C Z R)), []⟩ L =
      KoreAML.tr ⟨KoreAML.tableOf [] (.rewrites C L R), []⟩ L)
    (hR : KoreAML.tr ⟨KoreAML.tableOf [] (.rewrites C L (.exist C Z R)), []⟩ R =
      KoreAML.tr ⟨KoreAML.tableOf [] (.rewrites C L R), []⟩ R)
    (hG : rwGuards C L (.exist C Z R) = rwGuards C L R)
    (hZ : (KoreAML.tr ⟨KoreAML.tableOf [] (.rewrites C L R), []⟩ R).isFreeEvar
      ((KoreAML.tableOf [] (.rewrites C L (.exist C Z R))).ev (KoreAML.evarKey Z)) = false) :
    (fun φ => φ = (rwItem C L (.exist C Z R)).pat ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ⊧
      (rwItem C L R).pat := by
  intro M _ I hI
  have hD : KoreAML.DefOK I := KoreAML.defOK_of fun x => hI _ (.inr ⟨x, rfl⟩)
  have h := hI _ (.inl rfl)
  intro e m
  have h1 := h e m
  rw [rwItem_pat] at h1 ⊢
  rw [KoreAML.tr, hC, hL, hR, hG] at h1
  rw [interpret_impl] at h1 ⊢
  intro hg
  have h2 := h1 hg
  rw [KoreAML.interp_equal hD] at h2 ⊢
  intro a
  have h3 := h2 a
  unfold KoreAML.sRewrites at h3 ⊢
  rw [KoreAML.interp_sImp] at h3 ⊢
  refine ⟨fun h' => h'.1, fun ha => ⟨ha, fun hLa => ?_⟩⟩
  have h4 := (h3.mpr ha).2 hLa
  unfold KoreAML.sNext at h4 ⊢
  rw [KoreAML.interp_app] at h4 ⊢
  obtain ⟨u, b, hu, hb, hab⟩ := h4
  refine ⟨u, b, hu, ?_, hab⟩
  rw [KoreAML.interp_sExists] at hb
  obtain ⟨v, _, hv⟩ := hb
  refine (only_free_var_relevant (I := I) _ _ _ _ (fun x hx => ?_) (fun _ _ => rfl) b).mp hv
  by_cases hxz : x = (KoreAML.tableOf [] (.rewrites C L (.exist C Z R))).ev (KoreAML.evarKey Z)
  · rw [hxz, hZ] at hx; cases hx
  · simp [Function.update, hxz]

/-! The instance: `c(X:Int) => \exists Z:Empty. d(X:Int)` entails `c(X:Int) => d(X:Int)`, Empty a
sort of which the two sentences state nothing (no constructor, no element): the shape of
test/ExReader.lean's site c at a sort without a constructor. -/

def exC : Kore.KSort := KoreAML.srt "GeneratedTopCell"
def exL : Kore.Pattern := .and exC [KoreAML.ap "Lblc" [KoreAML.ev "VarX" (KoreAML.srt "Int")], .top exC]
def exR : Kore.Pattern := .and exC [KoreAML.ap "Lbld" [KoreAML.ev "VarX" (KoreAML.srt "Int")], .top exC]
def exZ : Kore.EVar := KoreAML.evar "VarZ" (KoreAML.srt "Empty")

/-- G9 at `c(X:Int) => \exists Z:Empty. d(X:Int)`: the five premises by the kernel. -/
theorem existsDropped_empty :
    (fun φ => φ = (rwItem exC exL (.exist exC exZ exR)).pat ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x) ⊧
      (rwItem exC exL exR).pat :=
  existsDropped_weaker exC exL exR exZ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ExistsDropped

/-! ## The reader's devices: what the checks on the data give under every interpretation -/

section EveryH
open KCore.Exec KCore.Cert
variable {c : Semantics}

/-- A configuration of the data is one under every interpretation, where no parameter is an open
generator. -/
def cfgH (hr : ∀ k ∈ c.params, k.raw = false) (x : Config c) (H : HookParams) : Config (c.withHooks H) :=
  ⟨x.val, by rw [Semantics.sortOf_withHooks _ _ hr]; exact x.property⟩

/-- A step some rule's check accepts on the data, which reads no interpretation
(`Cert.checkStep_withHooks`), is a step under every interpretation. -/
theorem step_everyH (hok : c.ok = true) (hsr : c.srReady = true) (hmr : c.matchReady = true)
    (hr : ∀ k ∈ c.params, k.raw = false) {x y : Config c} {n : Nat}
    (hc : c.rules.any (fun r => checkStep c n r x.val y.val) = true) (H : HookParams) :
    Step (c.withHooks H) (cfgH hr x H) (cfgH hr y H) := by
  obtain ⟨r, hmem, hc⟩ := List.any_eq_true.mp hc
  obtain ⟨_, hstep⟩ := step_of_listed ((Semantics.ok_withHooks c H).trans hok)
    ((Semantics.srReady_withHooks c H).trans hsr) ((Semantics.matchReady_withHooks c H).trans hmr)
    (x := cfgH hr x H)
    (listed_of_checkStep (c := c.withHooks H) (r := r) hmem ((checkStep_withHooks c H hr n r _ _).trans hc))
  exact hstep

/-- A configuration `stuckCheck` accepts on the data has no successor under any interpretation. -/
theorem stuck_everyH (hok : c.ok = true) (hsr : c.srReady = true) (hmr : c.matchReady = true)
    (hr : ∀ k ∈ c.params, k.raw = false) (hcf : c.clausesFixed = true) (hag : c.agreeObligations = [])
    (hna : c.asideFree = true) {x : Config c} {n : Nat} (h : stuckCheck c n x.val = true) (H : HookParams) :
    ∀ y, ¬ Step (c.withHooks H) (cfgH hr x H) y :=
  stuckCheck_sound hok hsr hmr H
    (Det.coherentAll_of_nil ((Semantics.ok_withHooks c H).trans hok) ((Semantics.srReady_withHooks c H).trans hsr)
      ((Semantics.matchReady_withHooks c H).trans hmr) ((Semantics.clausesFixed_withHooks c H).trans hcf)
      ((Semantics.agreeObligations_withHooks c H).trans hag))
    (x := cfgH hr x H) h hna hr

/-- A successor the executable step lists under the interpretation H is a step under H. -/
theorem step_atH (hok : c.ok = true) (hsr : c.srReady = true) (hmr : c.matchReady = true)
    (hr : ∀ k ∈ c.params, k.raw = false) {x y : Config c} (H : HookParams) {n : Nat}
    (h : (successorsN (c.withHooks H) n x.val).any (same · y.val) = true) :
    Step (c.withHooks H) (cfgH hr x H) (cfgH hr y H) := by
  obtain ⟨_, hstep⟩ := step_of_listed ((Semantics.ok_withHooks c H).trans hok)
    ((Semantics.srReady_withHooks c H).trans hsr) ((Semantics.matchReady_withHooks c H).trans hmr)
    (x := cfgH hr x H) h
  exact hstep

/-- A function's result the executable evaluation finds under the interpretation H is its result
under H. -/
theorem eval_atH (hok : c.ok = true) (hsr : c.srReady = true) (hmr : c.matchReady = true)
    (hr : ∀ k ∈ c.params, k.raw = false) {f : Sym} {fn : Fn} (hfn : c.lookupFn f = some fn)
    {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args) (H : HookParams) {n : Nat} {r : Option GroundTerm}
    (h : evalF (c.withHooks H) n f vs = some r) : Eval (c.withHooks H) f vs r := by
  have hok' := (Semantics.ok_withHooks c H).trans hok
  have hsr' := (Semantics.srReady_withHooks c H).trans hsr
  have hmr' := (Semantics.matchReady_withHooks c H).trans hmr
  exact evalF_sound (sortCtx_of hok' hsr' (ovlCase_of hmr')) (clauseCtx_of hok') (matchCtx_of hmr') n h
    (by rw [Semantics.lookupFn_withHooks]; exact hfn) (by rw [Semantics.sortsOf_withHooks c H hr]; exact hvs)

end EveryH

/-- The configuration with `it` in the k cell `kCell` and the counter at 0. -/
def cfgOf (kCell : Sym) (it : GroundTerm) : GroundTerm :=
  .ctor topLabel [.ctor kCell [.ctor kseq [it, .ctor dotk []]], .ctor counterLabel [.dv Srt.int (.int 0)]]

/-! ### `orSplit`: one rule per disjunct of a left side -/

-- `c(a() #Or b()) => a()` (the construct fixture e7-guardors).
namespace DevOr

definition_of defn from "f2-examples/mlor.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def cc : Sym := 387
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.symName cc = "Lblc" ∧
    c.sortName exp = "Exp" := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def CA : Config c := ⟨cfg (.ctor cc [.ctor a []]), by decide +kernel⟩
def CB : Config c := ⟨cfg (.ctor cc [.ctor b []]), by decide +kernel⟩
def A : Config c := ⟨cfg (.ctor a []), by decide +kernel⟩

/-- **`orSplit`, for every interpretation**: `c(a)` and `c(b)` each step to `a`, as the axiom
`c(a ∨ b) → •a` says of each disjunct. -/
theorem or_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw CA H) (cfgH noRaw A H) ∧ Step (c.withHooks H) (cfgH noRaw CB H) (cfgH noRaw A H) :=
  ⟨step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H⟩

/-- The axiom read as its first disjunct's rule alone. -/
noncomputable def c1 : Semantics := { c with rules := c.rules.take 1 }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def CA1 : Config c1 := ⟨CA.val, by decide +kernel⟩
def CB1 : Config c1 := ⟨CB.val, by decide +kernel⟩

/-- **The point is reached**: read as one disjunct's rule, the other disjunct's configuration has
no successor, under every interpretation. -/
theorem or_one_stuck (H : HookParams) :
    (∀ y, ¬ Step (c1.withHooks H) (cfgH noRaw1 CA1 H) y) ∨ (∀ y, ¬ Step (c1.withHooks H) (cfgH noRaw1 CB1 H) y) :=
  .inr (stuck_everyH hok1 hsr1 hmr1 noRaw1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H)

end DevOr

/-! ### `topAsVariable`: `\top` in a left side is a variable of the rule -/

-- `c(#Top) => a()` (the construct fixture e3-ml-rule-lhs-top).
namespace DevTop

definition_of defn from "f2-examples/mltop.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def cc : Sym := 387
def d : Sym := 388
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.symName cc = "Lblc" ∧ c.symName d = "Lbld" ∧
    c.sortName exp = "Exp" := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def CB : Config c := ⟨cfg (.ctor cc [.ctor b []]), by decide +kernel⟩
def CD : Config c := ⟨cfg (.ctor cc [.ctor d [.ctor a [], .ctor b []]]), by decide +kernel⟩
def A : Config c := ⟨cfg (.ctor a []), by decide +kernel⟩

/-- **`topAsVariable`, for every interpretation**: `c(b)` and `c(d(a, b))` each step to `a`:
`c(⊤)` holds `c(v)` for every value `v` of Exp. -/
theorem top_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw CB H) (cfgH noRaw A H) ∧ Step (c.withHooks H) (cfgH noRaw CD H) (cfgH noRaw A H) :=
  ⟨step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H⟩

/-- The text with the axiom not read: no rule. -/
noncomputable def c0 : Semantics := { c with rules := [] }
theorem noRaw0 : ∀ k ∈ c0.params, k.raw = false := by decide +kernel
private theorem hok0 : c0.ok = true := by decide +kernel
private theorem hsr0 : c0.srReady = true := by decide +kernel
private theorem hmr0 : c0.matchReady = true := by decide +kernel
def CB0 : Config c0 := ⟨CB.val, by decide +kernel⟩

/-- **The point is reached**: without the rule `c(b)` has no successor, under every interpretation. -/
theorem top_unread_stuck (H : HookParams) : ∀ y, ¬ Step (c0.withHooks H) (cfgH noRaw0 CB0 H) y :=
  stuck_everyH hok0 hsr0 hmr0 noRaw0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H

end DevTop

/-! ### `existsAsVariable`: `\exists` in a left side binds a variable of the rule -/

-- `c(#Exists Y:Exp. d(Y, b())) => a()` (the construct fixture e3-ml-rule-lhs-exists).
namespace DevEx

definition_of defn from "f2-examples/mlex.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def cc : Sym := 387
def d : Sym := 388
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.symName cc = "Lblc" ∧ c.symName d = "Lbld" ∧
    c.sortName exp = "Exp" := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def CDA : Config c := ⟨cfg (.ctor cc [.ctor d [.ctor a [], .ctor b []]]), by decide +kernel⟩
def CDB : Config c := ⟨cfg (.ctor cc [.ctor d [.ctor b [], .ctor b []]]), by decide +kernel⟩
def CDX : Config c := ⟨cfg (.ctor cc [.ctor d [.ctor b [], .ctor a []]]), by decide +kernel⟩
def A : Config c := ⟨cfg (.ctor a []), by decide +kernel⟩

/-- **`existsAsVariable`, for every interpretation**: `c(d(a, b))` and `c(d(b, b))` each step to
`a` (Y is `a`, then `b`), and `c(d(b, a))`, which no Y makes an instance of the left side, has no
successor. -/
theorem ex_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw CDA H) (cfgH noRaw A H) ∧ Step (c.withHooks H) (cfgH noRaw CDB H) (cfgH noRaw A H) ∧
    ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw CDX H) y :=
  ⟨step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   stuck_everyH hok hsr hmr noRaw (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H⟩

/-- The text with the axiom not read: no rule. -/
noncomputable def c0 : Semantics := { c with rules := [] }
theorem noRaw0 : ∀ k ∈ c0.params, k.raw = false := by decide +kernel
private theorem hok0 : c0.ok = true := by decide +kernel
private theorem hsr0 : c0.srReady = true := by decide +kernel
private theorem hmr0 : c0.matchReady = true := by decide +kernel
def CDB0 : Config c0 := ⟨CDB.val, by decide +kernel⟩

/-- **The point is reached**: without the rule `c(d(b, b))` has no successor, under every
interpretation. -/
theorem ex_unread_stuck (H : HookParams) : ∀ y, ¬ Step (c0.withHooks H) (cfgH noRaw0 CDB0 H) y :=
  stuck_everyH hok0 hsr0 hmr0 noRaw0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H

end DevEx

/-! ### `andTermsWeaker`: a conjunction of terms on a right side, with the `ensures` of their equality -/

-- `go(X) => f(f(X) #And g(X))`, f the identity and g the negation (the construct fixture
-- e3-ml-rule-rhs-and-fn), read as `go(X) => f(f(X)) ensures f(X) ==Int g(X)`.
namespace DevAndWeak

definition_of defn from "f2-examples/mlandfn.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def go : Sym := 386
def f : Sym := 388
def g : Sym := 389
def exp : Srt := 32
theorem names_ok : c.symName go = "Lblgo" ∧ c.symName f = "Lblf" ∧ c.symName g = "Lblg" ∧
    c.sortName exp = "Exp" := by decide +kernel
/-- The rule as read: the `ensures` `f(X) ==Int g(X)`, no existential variable, no `post`. -/
theorem read_shape : c.rules.map (fun r => (r.ens, r.exs, r.post.isTop)) =
    [(some (.app intEq [.app f [.var 0], .app g [.var 0]]), [], true)] := rfl
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def Go0 : Config c := ⟨cfg (.ctor go [.dv Srt.int (.int 0)]), by decide +kernel⟩
def Go1 : Config c := ⟨cfg (.ctor go [.dv Srt.int (.int 1)]), by decide +kernel⟩
def Zero : Config c := ⟨cfgOf 383 (.inj Srt.int Srt.kitem (.dv Srt.int (.int 0))), by decide +kernel⟩
def One : Config c := ⟨cfgOf 383 (.inj Srt.int Srt.kitem (.dv Srt.int (.int 1))), by decide +kernel⟩

/-- **`andTermsWeaker`, for every interpretation**: `go(0)` steps to 0, where `f(0)` and `g(0)`
are one Int, and `go(1)` has no successor, where `f(1) ∧ g(1)` is empty. -/
theorem andWeak_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw Go0 H) (cfgH noRaw Zero H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw Go1 H) y :=
  ⟨step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   stuck_everyH hok hsr hmr noRaw (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H⟩

/-- The right side read as its first conjunct alone, `f(f(X))`: no `ensures`. -/
noncomputable def c1 : Semantics := { c with rules := c.rules.map fun r => { r with ens := none } }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def Go11 : Config c1 := ⟨Go1.val, by decide +kernel⟩
def One1 : Config c1 := ⟨One.val, by decide +kernel⟩

/-- **The point is reached**: read so, `go(1)` steps to 1 under every interpretation. -/
theorem andWeak_first_steps (H : HookParams) : Step (c1.withHooks H) (cfgH noRaw1 Go11 H) (cfgH noRaw1 One1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevAndWeak

/-! ### `andTermsCut`: a conjunction of terms on a right side, through the cut -/

-- `c(X) => X #And a()` (the construct fixture e3-ml-rule-rhs-and-ctor), read as `c(X) => X` with
-- `post := X ∈ a()`.
namespace DevAndCut

definition_of defn from "f2-examples/mlandc.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def cc : Sym := 387
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.symName cc = "Lblc" ∧
    c.sortName exp = "Exp" := by decide +kernel
/-- The rule as read: no `ensures`, `post` the membership `X ∈ a()`. -/
theorem read_shape : c.rules.map (fun r => (r.ens.isNone, r.exs, r.post)) =
    [(true, [], .mem exp (.var 0) (.app a []))] := rfl
private theorem hready : CExec.execReady c = true := by decide +kernel
private theorem noFns : c.fns = [] := by decide +kernel
private theorem fnDetH (H : HookParams) : FnDet (c.withHooks H) :=
  fnDet_of_agree (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
    (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def CA : Config c := ⟨cfg (.ctor cc [.ctor a []]), by decide +kernel⟩
def CB : Config c := ⟨cfg (.ctor cc [.ctor b []]), by decide +kernel⟩
def A : Config c := ⟨cfg (.ctor a []), by decide +kernel⟩
def B : Config c := ⟨cfg (.ctor b []), by decide +kernel⟩

kernel_rfl ca_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 CA.val = CExec.successorsN c 50 CA.val
kernel_rfl cb_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 CB.val = CExec.successorsN c 50 CB.val
kernel_rfl cb_fuel_withHooks : ∀ H : HookParams,
  CExec.outOfFuel (c.withHooks H) 50 CB.val = CExec.outOfFuel c 50 CB.val

/-- **`andTermsCut`, for every interpretation**: `c(a)` steps to `a` and `c(b)` has no successor:
`X ∧ a()` is X where X is `a` and is empty elsewhere. -/
theorem andCut_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw CA H) (cfgH noRaw A H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw CB H) y := by
  have hr := (CExec.execReady_withHooks c H).trans hready
  refine ⟨?_, CExec.noStep_at hr (fnDetH H) (n := 50) (x := cfgH noRaw CB H)
    ((cb_fuel_withHooks H).trans (by decide +kernel)) ((cb_withHooks H).trans (by decide +kernel))⟩
  have hy : A.val ∈ CExec.successorsN (c.withHooks H) 50 CA.val := by
    rw [ca_withHooks]; decide +kernel
  obtain ⟨_, h⟩ := CExec.successorsN_step_ready hr (x := cfgH noRaw CA H) hy
  exact h

/-- The right side read as its first conjunct alone, X: no `post`. -/
noncomputable def c1 : Semantics := { c with rules := c.rules.map fun r => { r with post := .top } }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def CB1 : Config c1 := ⟨CB.val, by decide +kernel⟩
def B1 : Config c1 := ⟨B.val, by decide +kernel⟩

/-- **The point is reached**: read so, `c(b)` steps to `b` under every interpretation. -/
theorem andCut_first_steps (H : HookParams) : Step (c1.withHooks H) (cfgH noRaw1 CB1 H) (cfgH noRaw1 B1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevAndCut

/-! ### `connectiveCut`: a connective at a term position of a rule's side, through the cut -/

section RuleSideInv

/-- A negation's truth value is its operand's, negated. -/
theorem rsHolds_not_inv {c : Semantics} {n : Nat} {σ : Subst} {p : Cond} {b : Bool}
    (h : Holds c n σ (.not p) b) : ∃ b', Holds c n σ p b' ∧ b = !b' := by
  generalize hq : Cond.not p = q at h
  cases h with
  | not h => cases hq; exact ⟨_, h, rfl⟩
  | _ => cases hq

/-- A membership's truth value, from the two terms' results. -/
theorem rsHolds_mem_inv {c : Semantics} {n : Nat} {σ : Subst} {s : Srt} {t u : Term} {b : Bool}
    (h : Holds c n σ (.mem s t u) b) :
    ∃ r r', EvalTerm c σ t r ∧ EvalTerm c σ u r' ∧ b = (r.isSome && sameResult r r') := by
  generalize hq : Cond.mem s t u = q at h
  cases h with
  | mem h h' => cases hq; exact ⟨_, _, h, h', rfl⟩
  | _ => cases hq

/-- A nullary constructor evaluates to itself. -/
theorem rsEvalTerm_const {c : Semantics} {σ : Subst} {f : Sym} {r : Option GroundTerm}
    (hc : c.isCtor f = true) (h : EvalTerm c σ (.app f []) r) : r = some (.ctor f []) := by
  obtain ⟨rs, hrs, rfl⟩ := EvalTerm.ctor_inv hc h
  cases EvalTerms.nil_inv hrs
  rfl

/-- `sameResult` of two results is their equality. -/
theorem rsSameResult_some {v w : GroundTerm} : sameResult (some v) (some w) = decide (v = w) := by
  unfold sameResult
  by_cases h : v = w
  · subst h; simp [cmp_eq_iff]
  · simp [cmp_eq_iff, h]

/-- The pattern of a constructor application of two arguments at a constructor term. -/
theorem rsPatVal_ctor2 {c : Semantics} {σ : Subst} {f : Sym} {p q : Term} {v w : GroundTerm}
    (hf : patternHooks.contains f = false) (hc : c.isCtor f = true)
    (h : PatVal c σ (.app f [p, q]) (.ctor f [v, w])) : PatVal c σ p v ∧ PatVal c σ q w := by
  obtain ⟨-, vs, he, hs⟩ := PatVal.app_inv hf h hc
  cases he
  obtain ⟨_, _, he1, h1, hs1⟩ := PatVals.cons_inv hs
  cases he1
  obtain ⟨_, _, he2, h2, _⟩ := PatVals.cons_inv hs1
  cases he2
  exact ⟨h1, h2⟩

/-- The pattern of a constructor application of one argument at a constructor term. -/
theorem rsPatVal_ctor1 {c : Semantics} {σ : Subst} {f : Sym} {p : Term} {v : GroundTerm}
    (hf : patternHooks.contains f = false) (hc : c.isCtor f = true)
    (h : PatVal c σ (.app f [p]) (.ctor f [v])) : PatVal c σ p v := by
  obtain ⟨-, vs, he, hs⟩ := PatVal.app_inv hf h hc
  cases he
  obtain ⟨_, _, he1, h1, _⟩ := PatVals.cons_inv hs
  cases he1
  exact h1

end RuleSideInv

-- `c(#Not(a())) => b()` (the construct fixture e3-ml-rule-lhs-not-other), read as `c(Z) => b` with
-- `pre := ¬(Z ∈ a())`.
namespace DevConnNot

definition_of defn from "f2-examples/mlnoto.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def cc : Sym := 387
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.symName cc = "Lblc" ∧
    c.sortName exp = "Exp" := by decide +kernel

noncomputable def r0 : Rule := c.rules[0]'(by decide +kernel)
theorem r0_mem : r0 ∈ c.rules := List.getElem_mem _
/-- The text has the one rule. -/
theorem rule_eq {r : Rule} (hr : r ∈ c.rules) : r = r0 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have h1 : c.rules.length = 1 := by decide +kernel
  have : i = 0 := by omega
  subst this
  rfl
theorem r0_lhs : r0.lhs =
    .app topLabel [.app 383 [.app kseq [.inj exp Srt.kitem (.app cc [.var 0]), .var 1]], .var 2] := rfl
theorem r0_rhs : r0.rhs =
    .app topLabel [.app 383 [.app kseq [.inj exp Srt.kitem (.app b []), .var 1]], .var 2] := rfl
/-- The rule as read: `c(Z) => b` with `pre := ¬(Z ∈ a())`, Z the variable 0. -/
theorem read_shape : r0.req = none ∧ r0.ens = none ∧ r0.exs = [] ∧ r0.post = .top ∧
    r0.pre = .not (.mem exp (.var 0) (.app a [])) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem syms_ok : c.isCtor topLabel = true ∧ c.isCtor 383 = true ∧ c.isCtor kseq = true ∧
    c.isCtor a = true ∧ c.isCtor b = true ∧ c.isCtor cc = true := by decide +kernel
theorem hooks_ok : patternHooks.contains topLabel = false ∧ patternHooks.contains 383 = false ∧
    patternHooks.contains kseq = false ∧ patternHooks.contains cc = false := by decide +kernel
theorem symsH (H : HookParams) : (c.withHooks H).isCtor topLabel = true ∧ (c.withHooks H).isCtor 383 = true ∧
    (c.withHooks H).isCtor kseq = true ∧ (c.withHooks H).isCtor a = true ∧ (c.withHooks H).isCtor b = true ∧
    (c.withHooks H).isCtor cc = true := syms_ok

def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def CA : Config c := ⟨cfg (.ctor cc [.ctor a []]), by decide +kernel⟩
def CB : Config c := ⟨cfg (.ctor cc [.ctor b []]), by decide +kernel⟩
def B : Config c := ⟨cfg (.ctor b []), by decide +kernel⟩
def σ (z : GroundTerm) : Subst := [(0, z), (1, .ctor dotk []), (2, .ctor counterLabel [.dv Srt.int (.int 0)])]

/-- `pre` under H where Z has the value z: true exactly where z is not `a`. -/
theorem pre_at (H : HookParams) {τ : Subst} {z : GroundTerm} (h0 : τ.lookup 0 = some z) {v : Bool} :
    Holds (c.withHooks H) r0.vars.length τ r0.pre v ↔ v = !(decide (z = .ctor a [])) := by
  rw [read_shape.2.2.2.2]
  constructor
  · intro h
    obtain ⟨b', hp, rfl⟩ := rsHolds_not_inv h
    obtain ⟨r₁, r₁', e₁, e₁', rfl⟩ := rsHolds_mem_inv hp
    rw [EvalTerm.var_inv e₁, rsEvalTerm_const (symsH H).2.2.2.1 e₁', h0]
    simp only [Option.isSome_some, Bool.true_and, rsSameResult_some]
  · intro hb
    have h : Holds (c.withHooks H) r0.vars.length τ (.not (.mem exp (.var 0) (.app a [])))
        (!((τ.lookup 0).isSome && sameResult (τ.lookup 0) (some (.ctor a [])))) :=
      .not (.mem .var (.ctor (symsH H).2.2.2.1 .nil))
    rw [h0] at h
    simp only [Option.isSome_some, Bool.true_and, rsSameResult_some] at h
    rw [hb]; exact h

/-- A match of the left side under H at `c(z)` gives Z the value z. -/
theorem lookup0 (H : HookParams) {τ : Subst} {z : GroundTerm}
    (hm : PatVal (c.withHooks H) τ r0.lhs (cfg (.ctor cc [z]))) : τ.lookup 0 = some z := by
  rw [r0_lhs] at hm
  have h1 := (rsPatVal_ctor2 hooks_ok.1 (symsH H).1 hm).1
  have h2 := rsPatVal_ctor1 hooks_ok.2.1 (symsH H).2.1 h1
  have h3 := (rsPatVal_ctor2 hooks_ok.2.2.1 (symsH H).2.2.1 h2).1
  obtain ⟨w, hw, he⟩ := PatVal.inj_inv h3
  obtain ⟨-, vs, rfl, hs⟩ := PatVal.app_inv hooks_ok.2.2.2 hw (symsH H).2.2.2.2.2
  have he' : GroundTerm.inj exp Srt.kitem (.ctor cc [z]) = .inj exp Srt.kitem (.ctor cc vs) := he
  cases he'
  obtain ⟨_, _, he1, h4, _⟩ := PatVals.cons_inv hs
  cases he1
  exact PatVal.var_inv h4

/-- **`connectiveCut` on a left side, for every interpretation**: `c(b)` steps to `b` and `c(a)`
has no successor: `c(¬a)` holds `c(v)` for the values v of Exp other than `a`. -/
theorem not_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw CB H) (cfgH noRaw B H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw CA H) y := by
  constructor
  · refine .rule r0 r0_mem (σ (.ctor b [])) ?_ ?_ (fun t ht => by rw [read_shape.1] at ht; cases ht) ?_ ?_
      (fun t ht => by rw [read_shape.2.1] at ht; cases ht) (by rw [read_shape.2.2.2.1]; exact .top)
      (fun r' hr' hlt => absurd hlt (by rw [rule_eq hr']; exact Nat.lt_irrefl _))
    · exact Exec.wellSorted_iff.mp ((congrFun (Cert.wellSorted_withHooks_hr c H noRaw r0.vars) _).trans
        (by decide +kernel))
    · rw [r0_lhs]
      have hiz : injNormal exp Srt.kitem (.ctor cc [.ctor b []]) = .inj exp Srt.kitem (.ctor cc [.ctor b []]) := rfl
      exact .ctor (symsH H).1 (.cons (.ctor (symsH H).2.1 (.cons (.ctor (symsH H).2.2.1
        (.cons (hiz ▸ .inj (.ctor (symsH H).2.2.2.2.2 (.cons (.var rfl) .nil))) (.cons (.var rfl) .nil))) .nil))
        (.cons (.var rfl) .nil))
    · exact (pre_at H (τ := σ (.ctor b [])) rfl).mpr (by decide)
    · rw [r0_rhs]
      have he : EvalTerm (c.withHooks H) (σ (.ctor b [])) (.inj exp Srt.kitem (.app b []))
          (some (.inj exp Srt.kitem (.ctor b []))) := .inj (.ctor (symsH H).2.2.2.2.1 .nil)
      exact .ctor (symsH H).1 (.cons (.ctor (symsH H).2.1 (.cons (.ctor (symsH H).2.2.1
        (.cons he (.cons .var .nil))) .nil)) (.cons .var .nil))
  · intro y h
    obtain ⟨r, τ, hs⟩ := step_iff_by.mp h
    have hr := rule_eq hs.mem
    subst hr
    have hp := (pre_at H (lookup0 H hs.hmatch)).mp hs.hpre
    simp at hp

/-- The connective not read: the position a variable of the rule, no `pre`. -/
noncomputable def c1 : Semantics := { c with rules := c.rules.map fun r => { r with pre := .top } }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def CA1 : Config c1 := ⟨CA.val, by decide +kernel⟩
def B1 : Config c1 := ⟨B.val, by decide +kernel⟩

/-- **The point is reached**: read so, `c(a)` steps to `b` under every interpretation. -/
theorem not_dropped_steps (H : HookParams) : Step (c1.withHooks H) (cfgH noRaw1 CA1 H) (cfgH noRaw1 B1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevConnNot

-- `go => a() #Or b()` (the construct fixture e3-ml-rule-rhs-or), read as `go => ?Z` with
-- `post := Z ∈ a() ∨ Z ∈ b()`, Z an existential variable of the rule.
namespace DevConnOr

definition_of defn from "f2-examples/mlror.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def go : Sym := 389
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.symName go = "Lblgo" ∧
    c.sortName exp = "Exp" := by decide +kernel

noncomputable def r0 : Rule := c.rules[0]'(by decide +kernel)
theorem r0_mem : r0 ∈ c.rules := List.getElem_mem _
theorem prios : ∀ r ∈ c.rules, r.prio = 50 := by decide +kernel
theorem r0_lhs : r0.lhs =
    .app topLabel [.app 383 [.app kseq [.inj exp Srt.kitem (.app go []), .var 0]], .var 1] := rfl
theorem r0_rhs : r0.rhs =
    .app topLabel [.app 383 [.app kseq [.inj exp Srt.kitem (.var 2), .var 0]], .var 1] := rfl
/-- The rule as read: `go => ?Z`, Z the variable 2, with `post := Z ∈ a() ∨ Z ∈ b()`. -/
theorem read_shape : r0.req = none ∧ r0.ens = none ∧ r0.exs = [2] ∧ r0.pre = .top ∧
    r0.post = .or (.mem exp (.var 2) (.app a [])) (.mem exp (.var 2) (.app b [])) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem syms_ok : c.isCtor topLabel = true ∧ c.isCtor 383 = true ∧ c.isCtor kseq = true ∧
    c.isCtor a = true ∧ c.isCtor b = true ∧ c.isCtor go = true := by decide +kernel
theorem symsH (H : HookParams) : (c.withHooks H).isCtor topLabel = true ∧ (c.withHooks H).isCtor 383 = true ∧
    (c.withHooks H).isCtor kseq = true ∧ (c.withHooks H).isCtor a = true ∧ (c.withHooks H).isCtor b = true ∧
    (c.withHooks H).isCtor go = true := syms_ok

def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def Go : Config c := ⟨cfg (.ctor go []), by decide +kernel⟩
def A : Config c := ⟨cfg (.ctor a []), by decide +kernel⟩
def B : Config c := ⟨cfg (.ctor b []), by decide +kernel⟩
def σ (z : GroundTerm) : Subst := [(0, .ctor dotk []), (1, .ctor counterLabel [.dv Srt.int (.int 0)]), (2, z)]

/-- `go` steps under H to the configuration of z where `post` is true of the value z of Z. -/
theorem step_at (H : HookParams) (z : GroundTerm) (y : Config c) (hy : y.val = cfg z)
    (hz : Exec.wellSorted c r0.vars (σ z) = true) (hi : injNormal exp Srt.kitem z = .inj exp Srt.kitem z)
    (hp : ((some z).isSome && sameResult (some z) (some (.ctor a [])) ||
      (some z).isSome && sameResult (some z) (some (.ctor b []))) = true) :
    Step (c.withHooks H) (cfgH noRaw Go H) (cfgH noRaw y H) := by
  refine .rule r0 r0_mem (σ z) ?_ ?_ (fun t ht => by rw [read_shape.1] at ht; cases ht)
    (by rw [read_shape.2.2.2.1]; exact .top) ?_
    (fun t ht => by rw [read_shape.2.1] at ht; cases ht) ?_
    (fun r' hr' hlt => absurd hlt (by rw [prios r' hr', prios r0 r0_mem]; exact Nat.lt_irrefl _))
  · exact Exec.wellSorted_iff.mp ((congrFun (Cert.wellSorted_withHooks_hr c H noRaw r0.vars) _).trans hz)
  · rw [r0_lhs]
    exact .ctor (symsH H).1 (.cons (.ctor (symsH H).2.1 (.cons (.ctor (symsH H).2.2.1
      (.cons (.inj (.ctor (symsH H).2.2.2.2.2 .nil)) (.cons (.var rfl) .nil))) .nil)) (.cons (.var rfl) .nil))
  · rw [r0_rhs]
    show EvalTerm (c.withHooks H) (σ z) _ (some y.val)
    rw [hy]
    have he : EvalTerm (c.withHooks H) (σ z) (.inj exp Srt.kitem (.var 2)) (some (.inj exp Srt.kitem z)) := by
      have h : EvalTerm (c.withHooks H) (σ z) (.inj exp Srt.kitem (.var 2)) (some (injNormal exp Srt.kitem z)) :=
        .inj .var
      rw [hi] at h; exact h
    exact .ctor (symsH H).1 (.cons (.ctor (symsH H).2.1 (.cons (.ctor (symsH H).2.2.1
      (.cons he (.cons .var .nil))) .nil)) (.cons .var .nil))
  · rw [read_shape.2.2.2.2]
    have h : Holds (c.withHooks H) r0.vars.length (σ z)
        (.or (.mem exp (.var 2) (.app a [])) (.mem exp (.var 2) (.app b []))) _ :=
      .or (.mem .var (.ctor (symsH H).2.2.2.1 .nil)) (.mem .var (.ctor (symsH H).2.2.2.2.1 .nil))
    exact hp ▸ h

/-- **`connectiveCut` on a right side, for every interpretation**: `go` steps to `a` and to `b`,
the elements of `a ∨ b`. -/
theorem or_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw Go H) (cfgH noRaw A H) ∧ Step (c.withHooks H) (cfgH noRaw Go H) (cfgH noRaw B H) :=
  ⟨step_at H (.ctor a []) A rfl (by decide +kernel) rfl (by decide +kernel),
   step_at H (.ctor b []) B rfl (by decide +kernel) rfl (by decide +kernel)⟩

end DevConnOr

/-! ### `lhsAndCut`: a conjunction at a term position of a left side -/

-- `go(X) #And {X #Equals 1} => done` (the construct fixture e3-ml-rule-lhs-equals), read as
-- `go(X) => done` with `pre := X = 1`.
namespace DevLhsAnd

definition_of defn from "f2-examples/mllhseq.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def done : Sym := 385
def go : Sym := 386
def exp : Srt := 32
theorem names_ok : c.symName done = "Lbldone" ∧ c.symName go = "Lblgo" ∧ c.sortName exp = "Exp" := by
  decide +kernel
/-- The rule as read: no `requires`, `pre` the predicate `X = 1`. -/
theorem read_shape : c.rules.map (fun r => (r.req.isNone, r.pre)) =
    [(true, .equals Srt.int (.var 0) (.dv Srt.int (.int 1)))] := rfl
private theorem hready : CExec.execReady c = true := by decide +kernel
private theorem noFns : c.fns = [] := by decide +kernel
private theorem fnDetH (H : HookParams) : FnDet (c.withHooks H) :=
  fnDet_of_agree (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
    (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def Go1 : Config c := ⟨cfg (.ctor go [.dv Srt.int (.int 1)]), by decide +kernel⟩
def Go2 : Config c := ⟨cfg (.ctor go [.dv Srt.int (.int 2)]), by decide +kernel⟩
def Done : Config c := ⟨cfg (.ctor done []), by decide +kernel⟩

kernel_rfl go1_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 Go1.val = CExec.successorsN c 50 Go1.val
kernel_rfl go2_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 Go2.val = CExec.successorsN c 50 Go2.val
kernel_rfl go2_fuel_withHooks : ∀ H : HookParams,
  CExec.outOfFuel (c.withHooks H) 50 Go2.val = CExec.outOfFuel c 50 Go2.val

/-- **`lhsAndCut` with a predicate operand, for every interpretation**: `go(1)` steps to `done`
and `go(2)` has no successor: `go(X) ∧ (X = 1)` is `go(X)` where X is 1 and is empty elsewhere. -/
theorem lhsAnd_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw Go1 H) (cfgH noRaw Done H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw Go2 H) y := by
  have hr := (CExec.execReady_withHooks c H).trans hready
  refine ⟨?_, CExec.noStep_at hr (fnDetH H) (n := 50) (x := cfgH noRaw Go2 H)
    ((go2_fuel_withHooks H).trans (by decide +kernel)) ((go2_withHooks H).trans (by decide +kernel))⟩
  have hy : Done.val ∈ CExec.successorsN (c.withHooks H) 50 Go1.val := by
    rw [go1_withHooks]; decide +kernel
  obtain ⟨_, h⟩ := CExec.successorsN_step_ready hr (x := cfgH noRaw Go1 H) hy
  exact h

/-- The conjunction read as its term operand alone, `go(X)`: no `pre`. -/
noncomputable def c1 : Semantics := { c with rules := c.rules.map fun r => { r with pre := .top } }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def Go21 : Config c1 := ⟨Go2.val, by decide +kernel⟩
def Done1 : Config c1 := ⟨Done.val, by decide +kernel⟩

/-- **The point is reached**: read so, `go(2)` steps to `done` under every interpretation. -/
theorem lhsAnd_term_steps (H : HookParams) : Step (c1.withHooks H) (cfgH noRaw1 Go21 H) (cfgH noRaw1 Done1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevLhsAnd

-- `c(X #And d(_, b())) => X` (the construct fixture e3-ml-rule-lhs-and), read as
-- `c(d(G, b()) #as X) => X`.
namespace DevLhsAndVar

definition_of defn from "f2-examples/mllhsandv.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def cc : Sym := 387
def d : Sym := 388
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.symName cc = "Lblc" ∧ c.symName d = "Lbld" ∧
    c.sortName exp = "Exp" := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def CD : Config c := ⟨cfg (.ctor cc [.ctor d [.ctor a [], .ctor b []]]), by decide +kernel⟩
def CA : Config c := ⟨cfg (.ctor cc [.ctor a []]), by decide +kernel⟩
def D : Config c := ⟨cfg (.ctor d [.ctor a [], .ctor b []]), by decide +kernel⟩

/-- **`lhsAndCut` with a variable operand, for every interpretation**: `c(d(a, b))` steps to
`d(a, b)` and `c(a)` has no successor: `X ∧ d(_, b)` is X where X is a `d(_, b)` and is empty
elsewhere. -/
theorem lhsAndVar_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw CD H) (cfgH noRaw D H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw CA H) y :=
  ⟨step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   stuck_everyH hok hsr hmr noRaw (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H⟩

end DevLhsAndVar

/-! ### `existsDropped`: a right side's binder that binds nothing -/

-- `c(_, _Y) => \exists ?Z:Int. d(_Y)` (the hand-written fixture hw-ex-unused-int), read as
-- `c(_, Y) => d(Y)`.
namespace DevExDrop

definition_of defn from "test/constructs/fixtures/hw-ex-unused-int/hw-ex-unused-int.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def cc : Sym := 391
def d : Sym := 392
def exp : Srt := 34
theorem names_ok : c.symName cc = "Lblc" ∧ c.symName d = "Lbld" ∧ c.symName 385 = "Lbl'-LT-'k'-GT-'" ∧
    c.symName 387 = "Lbl'-LT-'n'-GT-'" ∧ c.sortName exp = "Exp" := by decide +kernel
/-- No rule has an existential variable: the binder is not one. -/
theorem read_shape : c.rules.map (·.exs) = [[], [], []] := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
/-- The configuration with `e` of sort Exp in the k cell, the n cell at 0 and the counter at 0. -/
def cfg (e : GroundTerm) : GroundTerm :=
  .ctor topLabel [.ctor 385 [.ctor kseq [.inj exp Srt.kitem e, .ctor dotk []]], .ctor 387 [.dv Srt.int (.int 0)],
    .ctor counterLabel [.dv Srt.int (.int 0)]]
def C12 : Config c := ⟨cfg (.ctor cc [.dv Srt.int (.int 1), .dv Srt.int (.int 2)]), by decide +kernel⟩
def D2 : Config c := ⟨cfg (.ctor d [.dv Srt.int (.int 2)]), by decide +kernel⟩
def D7 : Config c := ⟨cfg (.ctor d [.dv Srt.int (.int 7)]), by decide +kernel⟩

/-- **`existsDropped`, for every interpretation**: `c(1, 2)` steps to `d(2)`, with no value asked
of the binder's sort. -/
theorem drop_steps (H : HookParams) : Step (c.withHooks H) (cfgH noRaw C12 H) (cfgH noRaw D2 H) :=
  step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H

/-- Every successor of `c(1, 2)` is `d(2)`, under every interpretation. -/
theorem drop_only (H : HookParams) : ∀ y, Step (c.withHooks H) (cfgH noRaw C12 H) y → y.val = D2.val := by
  intro y hy
  have h := TieRulePair.listed_sound hok hsr hmr H
    (Det.coherentAll_of_nil ((Semantics.ok_withHooks c H).trans hok) ((Semantics.srReady_withHooks c H).trans hsr)
      ((Semantics.matchReady_withHooks c H).trans hmr) ((Semantics.clausesFixed_withHooks c H).trans (by decide +kernel))
      ((Semantics.agreeObligations_withHooks c H).trans (by decide +kernel)))
    (x := C12) (ys := [D2.val]) (n := 50) (by decide +kernel) (by decide +kernel) noRaw y hy
  exact List.mem_singleton.mp h

end DevExDrop

/-! ### `existsRenamedApart`: a right side's binder of a name the left side holds -/

-- `c(_, _Y) => \exists _Y:Int. d(_Y)` (the hand-written fixture hw-ex-shadow), read as
-- `c(_, Y) => d(?Y')`, the binder's variable an existential variable of the rule.
namespace DevExApart

definition_of defn from "test/constructs/fixtures/hw-ex-shadow/hw-ex-shadow.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def cc : Sym := 391
def d : Sym := 392
def exp : Srt := 34
theorem names_ok : c.symName cc = "Lblc" ∧ c.symName d = "Lbld" ∧ c.symName 385 = "Lbl'-LT-'k'-GT-'" ∧
    c.symName 387 = "Lbl'-LT-'n'-GT-'" ∧ c.sortName exp = "Exp" := by decide +kernel

noncomputable def r2 : Rule := c.rules[2]'(by decide +kernel)
theorem r2_mem : r2 ∈ c.rules := List.getElem_mem _
theorem prios : ∀ r ∈ c.rules, r.prio = 50 := by decide +kernel
theorem r2_lhs : r2.lhs = .app topLabel [.app 385 [.app kseq [.inj exp Srt.kitem (.app cc [.var 0, .var 1]), .var 2]],
    .var 3, .var 4] := rfl
theorem r2_rhs : r2.rhs = .app topLabel [.app 385 [.app kseq [.inj exp Srt.kitem (.app d [.var 5]), .var 2]],
    .var 3, .var 4] := rfl
/-- The rule as read: the binder's variable, the sixth, is the rule's one existential variable, and
the right side holds it and not the left side's second variable. -/
theorem read_shape : r2.vars = [Srt.int, Srt.int, Srt.k, 32, 19, Srt.int] ∧ r2.exs = [5] ∧ r2.req = none ∧
    r2.ens = none ∧ r2.pre = .top ∧ r2.post = .top := ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩
theorem syms_ok : c.isCtor topLabel = true ∧ c.isCtor 385 = true ∧ c.isCtor kseq = true ∧
    c.isCtor cc = true ∧ c.isCtor d = true := by decide +kernel
theorem symsH (H : HookParams) : (c.withHooks H).isCtor topLabel = true ∧ (c.withHooks H).isCtor 385 = true ∧
    (c.withHooks H).isCtor kseq = true ∧ (c.withHooks H).isCtor cc = true ∧ (c.withHooks H).isCtor d = true :=
  syms_ok

def int (n : Int) : GroundTerm := .dv Srt.int (.int n)
def nCell : GroundTerm := .ctor 387 [int 0]
def ctr : GroundTerm := .ctor counterLabel [int 0]
/-- The configuration with `e` of sort Exp in the k cell, the n cell at 0 and the counter at 0. -/
def cfg (e : GroundTerm) : GroundTerm :=
  .ctor topLabel [.ctor 385 [.ctor kseq [.inj exp Srt.kitem e, .ctor dotk []]], nCell, ctr]
def C12 : Config c := ⟨cfg (.ctor cc [int 1, int 2]), by decide +kernel⟩
def D2 : Config c := ⟨cfg (.ctor d [int 2]), by decide +kernel⟩
def D7 : Config c := ⟨cfg (.ctor d [int 7]), by decide +kernel⟩
def σ (z : Int) : Subst := [(0, int 1), (1, int 2), (2, .ctor dotk []), (3, nCell), (4, ctr), (5, int z)]

/-- `c(1, 2)` steps to `d(z)` under H where the binder's variable has the value z, a configuration. -/
theorem step_at (H : HookParams) (z : Int) (y : Config c) (hy : y.val = cfg (.ctor d [int z]))
    (hz : Exec.wellSorted c r2.vars (σ z) = true) : Step (c.withHooks H) (cfgH noRaw C12 H) (cfgH noRaw y H) := by
  refine .rule r2 r2_mem (σ z) ?_ ?_ (fun t ht => by rw [read_shape.2.2.1] at ht; cases ht)
    (by rw [read_shape.2.2.2.2.1]; exact .top) ?_
    (fun t ht => by rw [read_shape.2.2.2.1] at ht; cases ht) (by rw [read_shape.2.2.2.2.2]; exact .top)
    (fun r' hr' hlt => absurd hlt (by rw [prios r' hr', prios r2 r2_mem]; exact Nat.lt_irrefl _))
  · exact Exec.wellSorted_iff.mp ((congrFun (Cert.wellSorted_withHooks_hr c H noRaw r2.vars) _).trans hz)
  · rw [r2_lhs]
    have hi : injNormal exp Srt.kitem (.ctor cc [int 1, int 2]) = .inj exp Srt.kitem (.ctor cc [int 1, int 2]) := rfl
    exact .ctor (symsH H).1 (.cons (.ctor (symsH H).2.1 (.cons (.ctor (symsH H).2.2.1
      (.cons (hi ▸ .inj (.ctor (symsH H).2.2.2.1 (.cons (.var rfl) (.cons (.var rfl) .nil)))) (.cons (.var rfl) .nil)))
      .nil)) (.cons (.var rfl) (.cons (.var rfl) .nil)))
  · rw [r2_rhs]
    show EvalTerm (c.withHooks H) (σ z) _ (some y.val)
    rw [hy]
    have he : EvalTerm (c.withHooks H) (σ z) (.inj exp Srt.kitem (.app d [.var 5]))
        (some (.inj exp Srt.kitem (.ctor d [int z]))) := .inj (.ctor (symsH H).2.2.2.2 (.cons .var .nil))
    exact .ctor (symsH H).1 (.cons (.ctor (symsH H).2.1 (.cons (.ctor (symsH H).2.2.1
      (.cons he (.cons .var .nil))) .nil)) (.cons .var (.cons .var .nil)))

/-- **`existsRenamedApart`, for every interpretation**: `c(1, 2)` steps to `d(7)` and to `d(2)`:
the binder's variable is not the left side's `_Y`, whose value is 2, and takes every value of Int. -/
theorem apart_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw C12 H) (cfgH noRaw D7 H) ∧ Step (c.withHooks H) (cfgH noRaw C12 H) (cfgH noRaw D2 H) :=
  ⟨step_at H 7 D7 rfl (by decide +kernel), step_at H 2 D2 rfl (by decide +kernel)⟩

/-- **The point is reached**: with the binder's variable read as the left side's `_Y`, the rule is
`c(_, Y) => d(Y)`, the rule of `DevExDrop`'s text, where `d(7)` is no successor of `c(1, 2)` under
any interpretation. -/
theorem captured_not_seven (H : HookParams) :
    ¬ Step (DevExDrop.c.withHooks H) (cfgH DevExDrop.noRaw DevExDrop.C12 H) (cfgH DevExDrop.noRaw DevExDrop.D7 H) :=
  fun h => absurd (DevExDrop.drop_only H _ h) (show DevExDrop.D7.val ≠ DevExDrop.D2.val by decide +kernel)

end DevExApart

/-! ### `identityAlias`: a right side under an alias the text defines as the identity -/

-- `a => b` of a module carrying all-path, its right side `weakAlwaysFinally{C}(\and(b, \top))`
-- (the hand-written fixture hw-allpath-alias).
namespace DevAlias

definition_of defn from "test/constructs/fixtures/hw-allpath-alias/hw-allpath-alias.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def a : Sym := 385
def b : Sym := 386
def exp : Srt := 32
theorem names_ok : c.symName a = "Lbla" ∧ c.symName b = "Lblb" ∧ c.sortName exp = "Exp" := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def A : Config c := ⟨cfg (.ctor a []), by decide +kernel⟩
def B : Config c := ⟨cfg (.ctor b []), by decide +kernel⟩

/-- **`identityAlias`, for every interpretation**: `a` steps to `b`, the alias's argument, and `b`
has no successor. -/
theorem alias_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw A H) (cfgH noRaw B H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw B H) y :=
  ⟨step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   stuck_everyH hok hsr hmr noRaw (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H⟩

end DevAlias

/-! ### `predicateAtBool`: a predicate at sort Bool is never `true` -/

-- `go(X) => done requires #Ceil(1 /Int X)` beside `go(_) => other [priority(60)]` (the construct
-- fixture e3-ml-req-ceil).
namespace DevCeil

definition_of defn from "f2-examples/mlceil.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def done : Sym := 385
def go : Sym := 386
def other : Sym := 387
def exp : Srt := 32
theorem names_ok : c.symName done = "Lbldone" ∧ c.symName go = "Lblgo" ∧ c.symName other = "Lblother" ∧
    c.sortName exp = "Exp" := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def Go1 : Config c := ⟨cfg (.ctor go [int 1]), by decide +kernel⟩
def Other : Config c := ⟨cfg (.ctor other []), by decide +kernel⟩
def Done : Config c := ⟨cfg (.ctor done []), by decide +kernel⟩

/-- **`predicateAtBool`, for every interpretation**: `go(1)` steps to `other`, by the rule of
priority 60: the first rule's `requires`, a predicate at Bool equated with `true`, holds nowhere, so
it neither steps nor blocks. -/
theorem ceil_steps (H : HookParams) : Step (c.withHooks H) (cfgH noRaw Go1 H) (cfgH noRaw Other H) :=
  step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H

/-- The first rule read with the predicate as holding where `1 /Int X` has a value: no `requires`
at `X = 1`. -/
noncomputable def c1 : Semantics :=
  { c with rules := c.rules.map fun r => if r.prio = 50 then { r with req := none } else r }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def Go11 : Config c1 := ⟨Go1.val, by decide +kernel⟩
def Done1 : Config c1 := ⟨Done.val, by decide +kernel⟩

/-- **The point is reached**: read so, `go(1)` steps to `done` under every interpretation. -/
theorem ceil_defined_steps (H : HookParams) : Step (c1.withHooks H) (cfgH noRaw1 Go11 H) (cfgH noRaw1 Done1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevCeil

/-! ### `andAtBool`: `\and{SortBool{}}` of terms, on a rule conjunct by conjunct -/

-- `go(B) => done requires true #And B` (the construct fixture e3-ml-req-and-var), read with the
-- `requires` `true` and the conjunct `B = true` of `pre`.
namespace DevAndBool

definition_of defn from "f2-examples/mlreqv.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def done : Sym := 385
def go : Sym := 386
def exp : Srt := 32
theorem names_ok : c.symName done = "Lbldone" ∧ c.symName go = "Lblgo" ∧ c.sortName exp = "Exp" := by
  decide +kernel
private theorem hready : CExec.execReady c = true := by decide +kernel
private theorem noFns : c.fns = [] := by decide +kernel
/-- The semantics has no function of its own: `Eval` has one result at most, for every H. -/
private theorem fnDetH (H : HookParams) : FnDet (c.withHooks H) :=
  fnDet_of_agree (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
    (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def GoT : Config c := ⟨cfg (.ctor go [.dv Srt.bool (.bool true)]), by decide +kernel⟩
def GoF : Config c := ⟨cfg (.ctor go [.dv Srt.bool (.bool false)]), by decide +kernel⟩
def Done : Config c := ⟨cfg (.ctor done []), by decide +kernel⟩

-- The executable step at `go(true)` and at `go(false)` reads no interpretation of the parameters:
-- the rule's `requires` and `pre` apply no function.
kernel_rfl got_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 GoT.val = CExec.successorsN c 50 GoT.val
kernel_rfl gof_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 GoF.val = CExec.successorsN c 50 GoF.val
kernel_rfl gof_fuel_withHooks : ∀ H : HookParams,
  CExec.outOfFuel (c.withHooks H) 50 GoF.val = CExec.outOfFuel c 50 GoF.val

/-- **`andAtBool`, for every interpretation**: `go(true)` steps to `done` and `go(false)` has no
successor: `{true} ∩ {B}` is `{true}` exactly where B is `true`. -/
theorem and_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw GoT H) (cfgH noRaw Done H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw GoF H) y := by
  have hr := (CExec.execReady_withHooks c H).trans hready
  refine ⟨?_, CExec.noStep_at hr (fnDetH H) (n := 50) (x := cfgH noRaw GoF H)
    ((gof_fuel_withHooks H).trans (by decide +kernel)) ((gof_withHooks H).trans (by decide +kernel))⟩
  have hy : Done.val ∈ CExec.successorsN (c.withHooks H) 50 GoT.val := by
    rw [got_withHooks]; decide +kernel
  obtain ⟨_, h⟩ := CExec.successorsN_step_ready hr (x := cfgH noRaw GoT H) hy
  exact h

/-- The `requires` read as its first conjunct alone, `true`: no `pre`. -/
noncomputable def c1 : Semantics := { c with rules := c.rules.map fun r => { r with pre := .top } }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def GoF1 : Config c1 := ⟨GoF.val, by decide +kernel⟩
def Done1 : Config c1 := ⟨Done.val, by decide +kernel⟩

/-- **The point is reached**: read so, `go(false)` steps to `done` under every interpretation. -/
theorem and_first_steps (H : HookParams) : Step (c1.withHooks H) (cfgH noRaw1 GoF1 H) (cfgH noRaw1 Done1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevAndBool

/-! ### `notAsCondition`: a condition `\not{SortBool{}}(B)` of a term is `B = false` -/

-- `go(X) => done requires #Not(X >Int 0)` (the construct fixture e3-ml-req-not), read with no
-- `requires` and the conjunct `X >Int 0 = false` of `pre`.
namespace DevNotCond

definition_of defn from "f2-examples/mlreqnot.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def done : Sym := 385
def go : Sym := 386
def exp : Srt := 32
theorem names_ok : c.symName done = "Lbldone" ∧ c.symName go = "Lblgo" ∧ c.sortName exp = "Exp" := by
  decide +kernel
/-- The rule as read: no `requires`, `pre` the condition `X >Int 0 = false`. -/
theorem read_shape : c.rules.map (fun r => (r.req.isNone, r.pre.isTop)) = [(true, false)] := by
  decide +kernel
private theorem hready : CExec.execReady c = true := by decide +kernel
private theorem noFns : c.fns = [] := by decide +kernel
/-- The semantics has no function of its own: `Eval` has one result at most, for every H. -/
private theorem fnDetH (H : HookParams) : FnDet (c.withHooks H) :=
  fnDet_of_agree (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
    (fun _ h => by rw [show (c.withHooks H).fns = c.fns from rfl, noFns] at h; cases h)
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def Go0 : Config c := ⟨cfg (.ctor go [int 0]), by decide +kernel⟩
def GoM3 : Config c := ⟨cfg (.ctor go [int (-3)]), by decide +kernel⟩
def Go1 : Config c := ⟨cfg (.ctor go [int 1]), by decide +kernel⟩
def Done : Config c := ⟨cfg (.ctor done []), by decide +kernel⟩

-- The executable step at these points reads no interpretation of the parameters: the rule's
-- `pre` applies the registry's `_>Int_` only.
kernel_rfl go0_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 Go0.val = CExec.successorsN c 50 Go0.val
kernel_rfl gom3_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 GoM3.val = CExec.successorsN c 50 GoM3.val
kernel_rfl go1_withHooks : ∀ H : HookParams,
  CExec.successorsN (c.withHooks H) 50 Go1.val = CExec.successorsN c 50 Go1.val
kernel_rfl go1_fuel_withHooks : ∀ H : HookParams,
  CExec.outOfFuel (c.withHooks H) 50 Go1.val = CExec.outOfFuel c 50 Go1.val

/-- **`notAsCondition`, for every interpretation**: `go(0)` and `go(-3)` step to `done`, and `go(1)`
has no successor: `\not{SortBool{}}(X >Int 0)` is `{true}` exactly where `X >Int 0` is `false`. -/
theorem not_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw Go0 H) (cfgH noRaw Done H) ∧
    Step (c.withHooks H) (cfgH noRaw GoM3 H) (cfgH noRaw Done H) ∧
    ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw Go1 H) y := by
  have hr := (CExec.execReady_withHooks c H).trans hready
  refine ⟨?_, ?_, CExec.noStep_at hr (fnDetH H) (n := 50) (x := cfgH noRaw Go1 H)
    ((go1_fuel_withHooks H).trans (by decide +kernel)) ((go1_withHooks H).trans (by decide +kernel))⟩
  · have hy : Done.val ∈ CExec.successorsN (c.withHooks H) 50 Go0.val := by
      rw [go0_withHooks]; decide +kernel
    obtain ⟨_, h⟩ := CExec.successorsN_step_ready hr (x := cfgH noRaw Go0 H) hy
    exact h
  · have hy : Done.val ∈ CExec.successorsN (c.withHooks H) 50 GoM3.val := by
      rw [gom3_withHooks]; decide +kernel
    obtain ⟨_, h⟩ := CExec.successorsN_step_ready hr (x := cfgH noRaw GoM3 H) hy
    exact h

/-- The `requires` read without its `\not`, as `X >Int 0`: no `pre`. -/
noncomputable def c1 : Semantics :=
  { c with rules := c.rules.map fun r =>
      { r with req := (match r.pre with
          | .equals _ t _ => some t
          | _ => r.req), pre := .top } }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def Go11 : Config c1 := ⟨Go1.val, by decide +kernel⟩
def Done1 : Config c1 := ⟨Done.val, by decide +kernel⟩

/-- **The point is reached**: read so, `go(1)` steps to `done` under every interpretation. -/
theorem not_dropped_steps (H : HookParams) :
    Step (c1.withHooks H) (cfgH noRaw1 Go11 H) (cfgH noRaw1 Done1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevNotCond

/-! ### `andUnderAppCut`: a conjunction of terms under an application of a condition -/

-- `go(X, Y) => done requires f(X #And Y) ==Int 0` beside `f(X) => X -Int 1` (the construct fixture
-- e3-ml-req-and-under-app).
namespace DevAndApp

definition_of defn from "f2-examples/mlreqandapp.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def done : Sym := 385
def go : Sym := 386
def f : Sym := 387
def exp : Srt := 32
theorem names_ok : c.symName done = "Lbldone" ∧ c.symName go = "Lblgo" ∧ c.symName f = "Lblf" ∧
    c.sortName exp = "Exp" := by decide +kernel
/-- The rule as read: the `requires` `f(X) ==Int 0`, and `pre` the membership `X ∈ Y` at Int. -/
theorem read_shape : c.rules.map (fun r => (r.req, r.pre)) =
    [(some (.app intEq [.app f [.var 0], .dv Srt.int (.int 0)]), .mem Srt.int (.var 0) (.var 1))] := rfl
private theorem hready : CExec.execReady c = true := by decide +kernel
kernel_rfl sortedOK_withHooksA : ∀ H : HookParams, (c.withHooks H).sortedOK = c.sortedOK

/-- Evaluation has one result under every interpretation: the deciders on the data confirm
coherence. -/
private theorem fnDetH (H : HookParams) : FnDet (c.withHooks H) := by
  have hag : (c.withHooks H).agreeObligations = [] := (Semantics.agreeObligations_withHooks c H).trans (by decide +kernel)
  have hcf : (c.withHooks H).clausesFixed = true := (Semantics.clausesFixed_withHooks c H).trans (by decide +kernel)
  have hso : (c.withHooks H).sortedOK = true := (sortedOK_withHooksA H).trans (by decide +kernel)
  have hsr' : (c.withHooks H).srReady = true := (Semantics.srReady_withHooks c H).trans (by decide +kernel)
  have hmr' : (c.withHooks H).matchReady = true := (Semantics.matchReady_withHooks c H).trans (by decide +kernel)
  have hnx : (c.withHooks H).FnsNoExs := (Semantics.fnsNoExs_withHooks c H).mpr (Semantics.fnsNoExs_of_all (by decide +kernel))
  refine fnDet_of_coherent (coherentAll_of_parts (matchIndependentAll_of_sortedOK hso hnx hmr'
    (.of_fixed hcf (Exec.matchCtx_of hmr').noOvl)) fun g fn hfn => ?_)
  obtain ⟨hmem, -⟩ := lookupFn_spec hfn
  rcases List.mem_append.mp hmem with h | h
  · exact clausesAgree_of_sortedOK hso hnx hsr' hmr' (fun g hg => by rw [hag] at hg; nomatch hg) fn h
  · exact sortPreds_agree h

def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def Go11 : Config c := ⟨cfg (.ctor go [int 1, int 1]), by decide +kernel⟩
def Go12 : Config c := ⟨cfg (.ctor go [int 1, int 2]), by decide +kernel⟩
def Go22 : Config c := ⟨cfg (.ctor go [int 2, int 2]), by decide +kernel⟩
def Done : Config c := ⟨cfg (.ctor done []), by decide +kernel⟩

-- The executable step at these points reads no interpretation of the parameters: f's clause and
-- the rule's conditions apply the registry's `_-Int_` and `_==Int_` only.
-- Each side is stated against the computed value: a `kernel_rfl` of the two applications to each other
-- makes the kernel compare them in lockstep, and since KEQUAL.ite is applied through its sorted
-- parameter instance (`paramVal`, `hookRes`), every nested comparison of a `c.hooks`-mentioning
-- branch fails at H against `HookParams.none` before reducing (GUARDS-TIMEOUT). Reducing the H side
-- alone to the value reads no interpretation.
private theorem go11_c : CExec.successorsN c 50 Go11.val = [Done.val] := by decide +kernel
kernel_rfl go11_lit : ∀ H : HookParams, CExec.successorsN (c.withHooks H) 50 Go11.val = [Done.val]
theorem go11_withHooks (H : HookParams) :
    CExec.successorsN (c.withHooks H) 50 Go11.val = CExec.successorsN c 50 Go11.val :=
  (go11_lit H).trans go11_c.symm
private theorem go12_c : CExec.successorsN c 50 Go12.val = [] := by decide +kernel
kernel_rfl go12_lit : ∀ H : HookParams, CExec.successorsN (c.withHooks H) 50 Go12.val = []
theorem go12_withHooks (H : HookParams) :
    CExec.successorsN (c.withHooks H) 50 Go12.val = CExec.successorsN c 50 Go12.val :=
  (go12_lit H).trans go12_c.symm
private theorem go22_c : CExec.successorsN c 50 Go22.val = [] := by decide +kernel
kernel_rfl go22_lit : ∀ H : HookParams, CExec.successorsN (c.withHooks H) 50 Go22.val = []
theorem go22_withHooks (H : HookParams) :
    CExec.successorsN (c.withHooks H) 50 Go22.val = CExec.successorsN c 50 Go22.val :=
  (go22_lit H).trans go22_c.symm
private theorem go12_fuel_c : CExec.outOfFuel c 50 Go12.val = false := by decide +kernel
kernel_rfl go12_fuel_lit : ∀ H : HookParams, CExec.outOfFuel (c.withHooks H) 50 Go12.val = false
theorem go12_fuel_withHooks (H : HookParams) :
    CExec.outOfFuel (c.withHooks H) 50 Go12.val = CExec.outOfFuel c 50 Go12.val :=
  (go12_fuel_lit H).trans go12_fuel_c.symm
private theorem go22_fuel_c : CExec.outOfFuel c 50 Go22.val = false := by decide +kernel
kernel_rfl go22_fuel_lit : ∀ H : HookParams, CExec.outOfFuel (c.withHooks H) 50 Go22.val = false
theorem go22_fuel_withHooks (H : HookParams) :
    CExec.outOfFuel (c.withHooks H) 50 Go22.val = CExec.outOfFuel c 50 Go22.val :=
  (go22_fuel_lit H).trans go22_fuel_c.symm

/-- **`andUnderAppCut`, for every interpretation**: `go(1, 1)` steps to `done` (X and Y are one
element and `f(1)` is 0); `go(1, 2)` has no successor (`1 ∧ 2` is empty, so `f` of it is, and the
`requires` is not `true`), and neither has `go(2, 2)` (`f(2)` is 1). -/
theorem andApp_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw Go11 H) (cfgH noRaw Done H) ∧
    (∀ y, ¬ Step (c.withHooks H) (cfgH noRaw Go12 H) y) ∧
    ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw Go22 H) y := by
  have hr := (CExec.execReady_withHooks c H).trans hready
  refine ⟨?_, CExec.noStep_at hr (fnDetH H) (n := 50) (x := cfgH noRaw Go12 H)
      ((go12_fuel_withHooks H).trans (by decide +kernel)) ((go12_withHooks H).trans (by decide +kernel)),
    CExec.noStep_at hr (fnDetH H) (n := 50) (x := cfgH noRaw Go22 H)
      ((go22_fuel_withHooks H).trans (by decide +kernel)) ((go22_withHooks H).trans (by decide +kernel))⟩
  have hy : Done.val ∈ CExec.successorsN (c.withHooks H) 50 Go11.val := by
    rw [go11_withHooks]; decide +kernel
  obtain ⟨_, h⟩ := CExec.successorsN_step_ready hr (x := cfgH noRaw Go11 H) hy
  exact h

/-- The conjunction read as its first conjunct alone: the `requires` `f(X) ==Int 0`, no `pre`. -/
noncomputable def c1 : Semantics := { c with rules := c.rules.map fun r => { r with pre := .top } }
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def Go121 : Config c1 := ⟨Go12.val, by decide +kernel⟩
def Done1 : Config c1 := ⟨Done.val, by decide +kernel⟩

/-- **The point is reached**: read so, `go(1, 2)` steps to `done` under every interpretation. -/
theorem andApp_first_steps (H : HookParams) :
    Step (c1.withHooks H) (cfgH noRaw1 Go121 H) (cfgH noRaw1 Done1 H) :=
  step_everyH hok1 hsr1 hmr1 noRaw1 (n := 50) (by decide +kernel) H

end DevAndApp

/-! ### `requiresOrSplit`: one rule per disjunct of a `requires` -/

-- `go(X) => done requires X >=Int 0 #Or 10 /Int X >Int 0` (the construct fixture
-- e3-ml-req-or-undef).
namespace DevReqOr

definition_of defn from "f2-examples/mlreqor.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def done : Sym := 385
def go : Sym := 386
def exp : Srt := 32
theorem names_ok : c.symName done = "Lbldone" ∧ c.symName go = "Lblgo" ∧ c.sortName exp = "Exp" := by
  decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf 383 (.inj exp Srt.kitem e)
def Go0 : Config c := ⟨cfg (.ctor go [int 0]), by decide +kernel⟩
def GoM1 : Config c := ⟨cfg (.ctor go [int (-1)]), by decide +kernel⟩
def Done : Config c := ⟨cfg (.ctor done []), by decide +kernel⟩

/-- **`requiresOrSplit`, for every interpretation**: `go(0)` steps to `done` (`0 >=Int 0` is
`true`; `10 /Int 0` has no value, and the union of the two disjuncts still holds `true`), and
`go(-1)` has no successor (both disjuncts are `false`). -/
theorem reqOr_steps (H : HookParams) :
    Step (c.withHooks H) (cfgH noRaw Go0 H) (cfgH noRaw Done H) ∧ ∀ y, ¬ Step (c.withHooks H) (cfgH noRaw GoM1 H) y :=
  ⟨step_everyH hok hsr hmr noRaw (n := 50) (by decide +kernel) H,
   stuck_everyH hok hsr hmr noRaw (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H⟩

/-- The two disjuncts read as one `requires`, `A₁ orBool A₂`. -/
noncomputable def c1 : Semantics :=
  { c with rules := match c.rules with
      | [r₁, r₂] => [{ r₁ with req := match r₁.req, r₂.req with
          | some t₁, some t₂ => some (.app boolOr [t₁, t₂])
          | _, _ => none }]
      | rs => rs }
theorem one_rule : c1.rules.map (fun r => r.req.map Term.heads) = [some [boolOr, intGe, intGt, intTDiv]] := by
  decide +kernel
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
def Go01 : Config c1 := ⟨Go0.val, by decide +kernel⟩

/-- **The point is reached**: read as `orBool`, which has no value where one argument has none,
`go(0)` has no successor under every interpretation. -/
theorem reqOr_orBool_stuck (H : HookParams) : ∀ y, ¬ Step (c1.withHooks H) (cfgH noRaw1 Go01 H) y :=
  stuck_everyH hok1 hsr1 hmr1 noRaw1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (n := 50)
    (by decide +kernel) H

end DevReqOr

/-! ### `andAsEnsures`: `t ∧ ⌈B = true⌉` in an equation's right side is t with the `ensures` B -/

-- `f(X) => X #And {(X >Int 0) #Equals true}` (the construct fixture e3-ml-eq-rhs-and-pred).
namespace DevAndEns

definition_of defn from "f2-examples/mleqand.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def f : Sym := 384
theorem names_ok : c.symName f = "Lblf" := by decide +kernel
noncomputable abbrev fn : Fn := c.fns[0]'(by decide +kernel)
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn f = some fn := rfl
theorem coreOK : c.coreOK = true := by decide_cheap

/-- **`andAsEnsures`, for every interpretation**: `f(1)` is 1, and `f(0)` has no value: the right
side `X ∧ ⌈X >Int 0 = true⌉` is empty at 0, so `Γ` entails `f(0) = ⊥`. -/
theorem andEns_values (H : HookParams) :
    Eval (c.withHooks H) f [int 1] (some (int 1)) ∧ Eval (c.withHooks H) f [int 0] none ∧
    (Γ (c.withHooks H) ⊧ (KoreAML.den (symApp (c.withHooks H) f (GroundTerm.koreList (c.withHooks H) [int 0])) ≡ ⊥)) :=
  have h0 := eval_everyH hok hsr hmr noRaw hfn (vs := [int 0]) (r := none) (by decide +kernel) (n := 10) (by decide +kernel) H
  ⟨eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H, h0,
   gamma_bot_everyH coreOK noRaw (by decide +kernel) hfn (by decide +kernel) H h0⟩

/-- The predicate read as a `requires` of the equation: the clause fails where it is not `true`. -/
noncomputable def c1 : Semantics :=
  { c with fns := c.fns.map fun g => if g.label = f then
      { g with clauses := g.clauses.map fun cl => { cl with req := cl.ens, ens := none } } else g }
noncomputable abbrev fn1 : Fn := c1.fns[0]'(by decide +kernel)
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
private theorem hfn1 : c1.lookupFn f = some fn1 := rfl

/-- The interpretation that gives `f(0)` the value 7 and nothing else. -/
def H7 : HookParams := ⟨fun g vs => if g = f ∧ vs = [int 0] then some (int 7) else none⟩

/-- **The point is reached**: read so, `f(0)` is a point where every clause fails, and under `H7`
it is 7. -/
theorem andEns_asRequires_H7 : Eval (c1.withHooks H7) f [int 0] (some (int 7)) :=
  eval_atH hok1 hsr1 hmr1 noRaw1 hfn1 (by decide +kernel) H7 (n := 10) (by decide +kernel)

end DevAndEns

/-! ### `bottomAsEnsures`: `\bottom` in an equation's right side is the `ensures` false -/

-- `f(X) => #Bottom requires X <Int 0` beside `f(X) => X [owise]` (the construct fixture
-- e3-ml-eq-rhs-bottom).
namespace DevBot

definition_of defn from "f2-examples/mleqbot.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def f : Sym := 384
theorem names_ok : c.symName f = "Lblf" := by decide +kernel
noncomputable abbrev fn : Fn := c.fns[0]'(by decide +kernel)
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn f = some fn := rfl
theorem coreOK : c.coreOK = true := by decide_cheap

/-- **`bottomAsEnsures`, for every interpretation**: `f(2)` is 2 (the `[owise]` equation), and
`f(-1)` has no value: the first equation applies there, its right side is empty, and it blocks the
`[owise]` one; `Γ` entails `f(-1) = ⊥`. -/
theorem bot_values (H : HookParams) :
    Eval (c.withHooks H) f [int 2] (some (int 2)) ∧ Eval (c.withHooks H) f [int (-1)] none ∧
    (Γ (c.withHooks H) ⊧ (KoreAML.den (symApp (c.withHooks H) f (GroundTerm.koreList (c.withHooks H) [int (-1)])) ≡ ⊥)) :=
  have h0 := eval_everyH hok hsr hmr noRaw hfn (vs := [int (-1)]) (r := none) (by decide +kernel) (n := 10) (by decide +kernel) H
  ⟨eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H, h0,
   gamma_bot_everyH coreOK noRaw (by decide +kernel) hfn (by decide +kernel) H h0⟩

/-- The equation with the empty right side not read: `f` has the `[owise]` clause alone. -/
noncomputable def c1 : Semantics :=
  { c with fns := c.fns.map fun g => if g.label = f then
      { g with clauses := g.clauses.filter fun cl => cl.ens.isNone } else g }
noncomputable abbrev fn1 : Fn := c1.fns[0]'(by decide +kernel)
theorem one_clause : fn1.clauses.map (·.prio) = [200] := by decide +kernel
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
private theorem hfn1 : c1.lookupFn f = some fn1 := rfl

/-- **The point is reached**: read so, `f(-1)` is -1 under every interpretation. -/
theorem bot_unread_value (H : HookParams) : Eval (c1.withHooks H) f [int (-1)] (some (int (-1))) :=
  eval_everyH hok1 hsr1 hmr1 noRaw1 hfn1 (by decide +kernel) (n := 10) (by decide +kernel) H

end DevBot

/-! ### `orBottom`: `t ∨ ⊥` in a right side is t -/

-- `f(X) => X #Or #Bottom` (the construct fixture e3-ml-eq-rhs-or-bottom).
namespace DevOrBot

definition_of defn from "f2-examples/mleqorb.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def f : Sym := 384
theorem names_ok : c.symName f = "Lblf" := by decide +kernel
noncomputable abbrev fn : Fn := c.fns[0]'(by decide +kernel)
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn f = some fn := rfl

/-- **`orBottom`, for every interpretation**: `f(3)` is 3. -/
theorem orBot_value (H : HookParams) : Eval (c.withHooks H) f [int 3] (some (int 3)) :=
  eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H

/-- The equation not read: `f` has no clause. -/
noncomputable def c1 : Semantics :=
  { c with fns := c.fns.map fun g => if g.label = f then { g with clauses := [] } else g }
noncomputable abbrev fn1 : Fn := c1.fns[0]'(by decide +kernel)
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
private theorem hfn1 : c1.lookupFn f = some fn1 := rfl

/-- The interpretation that gives `f(3)` the value 7 and nothing else. -/
def H7 : HookParams := ⟨fun g vs => if g = f ∧ vs = [int 3] then some (int 7) else none⟩

/-- **The point is reached**: read so, `f(3)` is the interpretation's, 7 under `H7`. -/
theorem orBot_unread_H7 : Eval (c1.withHooks H7) f [int 3] (some (int 7)) :=
  eval_atH hok1 hsr1 hmr1 noRaw1 hfn1 (by decide +kernel) H7 (n := 10) (by decide +kernel)

end DevOrBot

/-! ### `orAsCases`: an equation's right side with `\or` is a clause for each alternative -/

-- `h(X) => f(X) #Or g(X)`, h `total` (the shape of the construct fixture e3-ml-eq-rhs-or-total),
-- with the clauses `Parse.frClauses` writes for the two alternatives.
namespace DevOrCases

def cellSorts : List Srt := [Srt.top, Srt.topFrag, nRegSorts, nRegSorts + 1, Srt.counter, Srt.counterOpt]
def cellCtors : List CtorSig :=
  [⟨topLabel, [nRegSorts, Srt.counter], Srt.top⟩, ⟨topFragLabel, [nRegSorts + 1, Srt.counterOpt], Srt.topFrag⟩,
   ⟨nRegSyms + 2, [Srt.k], nRegSorts⟩, ⟨nRegSyms + 3, [], nRegSorts + 1⟩,
   ⟨counterLabel, [Srt.int], Srt.counter⟩, ⟨noCounter, [], Srt.counterOpt⟩]
def cellSubsorts : List (Srt × Srt) := [(nRegSorts, nRegSorts + 1), (Srt.counter, Srt.counterOpt)]

def F : Sym := nRegSyms + 4
def G : Sym := nRegSyms + 5
def Hh : Sym := nRegSyms + 6
def fX : Term := .app F [.var 0]
def gX : Term := .app G [.var 0]
/-- h, with the reading's clauses for the alternatives `f(X)` and `g(X)`. -/
def hFn : Fn := ⟨Hh, [Srt.int], Srt.int, Parse.frClauses Srt.int [Srt.int] [.var 0] none 50 false [(fX, []), (gX, [])], true⟩
/-- `h(X) => f(X)` where `⌈f(X)⌉`; `h(X) => g(X)` where `⌈g(X)⌉`; and `h(X) => f(X) ensures false`
where neither is defined. -/
def hCl1 : Clause := ⟨[Srt.int], [.var 0], none, fX, none, 50, false, [], .ceil Srt.int fX, .top⟩
def hCl2 : Clause := ⟨[Srt.int], [.var 0], none, gX, none, 50, false, [], .ceil Srt.int gX, .top⟩
def hCl3 : Clause := ⟨[Srt.int], [.var 0], none, fX, some (.dv Srt.bool (.bool false)), 50, false, [],
  .and (.not (.ceil Srt.int fX)) (.not (.ceil Srt.int gX)), .top⟩
theorem hFn_clauses : hFn.clauses = [hCl1, hCl2, hCl3] := rfl

/-- The symbol is a function's: no constructor, hook or parameter. -/
def IsFnOC (c : Semantics) (k : Sym) : Prop := c.isCtor k = false ∧ isHook k = false ∧ c.isParam k = false

/-- The substitution that gives X the integer x. -/
def σOC (x : Int) : Subst := [(0, int x)]

theorem sortedOC (c : Semantics) (x : Int) : c.WellSorted [Srt.int] (σOC x) := by
  intro i s hs
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    exact ⟨int x, rfl, rmS_sortOf_int c x⟩
  | succ i => simp at hs

theorem matchOC (c : Semantics) (x : Int) : PatVals c (σOC x) [.var 0] [int x] := .cons (.var rfl) .nil

/-- A function applied to X has the function's result at x. -/
theorem appOC {c : Semantics} {k : Sym} (hk : IsFnOC c k) {x : Int} {r : Option GroundTerm}
    (he : Eval c k [int x] r) : EvalTerm c (σOC x) (.app k [.var 0]) r :=
  .call hk.1 hk.2.1 (.cons .var .nil) rfl he hk.2.2

theorem prioOC {c : Semantics} {x : Int} {cl : Clause} (hcl : cl ∈ hFn.clauses) :
    ∀ cl' ∈ hFn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails c [int x] cl' := by
  intro cl' hcl' _ hlt
  simp only [hFn_clauses, List.mem_cons, List.not_mem_nil, or_false] at hcl hcl'
  rcases hcl with rfl | rfl | rfl <;> rcases hcl' with rfl | rfl | rfl <;> exact absurd hlt (by decide)

/-- h's results from f's and g's, in a semantics holding h with these clauses. -/
theorem orCases_of {c : Semantics} (hH : c.lookupFn Hh = some hFn) (hF : IsFnOC c F) (hG : IsFnOC c G) (x : Int) :
    (∀ a, Eval c F [int x] (some a) → Eval c Hh [int x] (some a)) ∧
    (∀ b, Eval c G [int x] (some b) → Eval c Hh [int x] (some b)) ∧
    (Eval c F [int x] none → Eval c G [int x] none → Eval c Hh [int x] none) := by
  refine ⟨fun a he => ?_, fun b he => ?_, fun hf hg => ?_⟩
  · exact .clause (cl := hCl1) hH (by simp [hFn_clauses]) (sortedOC c x) (matchOC c x) (fun _ ht => nomatch ht)
      (.ceil (appOC hF he)) (prioOC (by simp [hFn_clauses])) rfl (appOC hF he) (fun _ ht => nomatch ht) .top
  · exact .clause (cl := hCl2) hH (by simp [hFn_clauses]) (sortedOC c x) (matchOC c x) (fun _ ht => nomatch ht)
      (.ceil (appOC hG he)) (prioOC (by simp [hFn_clauses])) rfl (appOC hG he) (fun _ ht => nomatch ht) .top
  · exact .ensFails (cl := hCl3) hH (by simp [hFn_clauses]) (sortedOC c x) (matchOC c x) (fun _ ht => nomatch ht)
      (.and (.not (.ceil (appOC hF hf))) (.not (.ceil (appOC hG hg)))) (prioOC (by simp [hFn_clauses])) rfl rfl .dv
      (by decide)

/-- **`orAsCases`, for every semantics holding h with the reading's clauses and every
interpretation**: at every integer x, a value of `f(x)` is a result of `h(x)`, a value of `g(x)` is
a result of `h(x)`, and where neither has a value `h(x)` has none. -/
theorem orCases_everyH (c : Semantics) (Hk : HookParams) (hH : c.lookupFn Hh = some hFn) (hF : IsFnOC c F)
    (hG : IsFnOC c G) (x : Int) :
    (∀ a, Eval (c.withHooks Hk) F [int x] (some a) → Eval (c.withHooks Hk) Hh [int x] (some a)) ∧
    (∀ b, Eval (c.withHooks Hk) G [int x] (some b) → Eval (c.withHooks Hk) Hh [int x] (some b)) ∧
    (Eval (c.withHooks Hk) F [int x] none → Eval (c.withHooks Hk) G [int x] none →
      Eval (c.withHooks Hk) Hh [int x] none) :=
  orCases_of (c := c.withHooks Hk) (by rw [Semantics.lookupFn_withHooks]; exact hH) hF hG x

/-- `f(X) => X ensures X >=Int 0`: no value at a negative integer. -/
def fFn : Fn := ⟨F, [Srt.int], Srt.int,
  [⟨[Srt.int], [.var 0], none, .var 0, some (.app intGe [.var 0, .dv Srt.int (.int 0)]), 50, false, [], .top, .top⟩], false⟩
/-- `g(X) => 0 -Int X`. -/
def gFn : Fn := ⟨G, [Srt.int], Srt.int,
  [⟨[Srt.int], [.var 0], none, .app intSub [.dv Srt.int (.int 0), .var 0], none, 50, false, [], .top, .top⟩], true⟩

/-- The semantics with f, g and the function `hf` for h. -/
def sem (hf : Fn) : Semantics :=
  { lib := {}
    sortNames := ["KCell", "KCellOpt"]
    symNames := ["LblisKCell", "LblisKCellOpt", "Lbl'-LT-'k'-GT-'", "LblnoKCell", "Lblf", "Lblg", "Lblh"]
    userSorts := cellSorts
    ctors := cellCtors
    fns := [fFn, gFn, hf]
    userSubsorts := cellSubsorts
    pgmSort := Srt.k
    rules := [] }
def c : Semantics := sem hFn
theorem coreOK : c.coreOK = true := by decide_cheap

/-- A registry hook of two arguments at values where it has a value. -/
theorem hook2OC {d : Semantics} {k : Sym} (hc : d.isCtor k = false) (hh : isHook k = true) {σ : Subst} {t u : Term}
    {a b v : GroundTerm} (ht : EvalTerm d σ t (some a)) (hu : EvalTerm d σ u (some b))
    (hv : hook k [a, b] = some (some v)) : EvalTerm d σ (.app k [t, u]) (some v) :=
  .hook hc hh (.cons ht (.cons hu .nil))
    (fun vs hvs => by
      have : vs = [a, b] := Option.some.inj hvs.symm
      subst this; exact Semantics.hookRes_of_value hv)
    (fun hn => nomatch hn)

section Values
variable {d : Semantics} (hF : d.lookupFn F = some fFn) (hG : d.lookupFn G = some gFn)
  (hge : d.isCtor intGe = false) (hsub : d.isCtor intSub = false)

private theorem prio1 {fn : Fn} {cl : Clause} {vs : List GroundTerm} (h : fn.clauses = [cl]) :
    ∀ cl' ∈ fn.clauses, cl'.aside = false → cl'.prio < cl.prio → Fails d vs cl' := by
  intro cl' hcl' _ hlt
  rw [h, List.mem_singleton] at hcl'
  subst hcl'; exact absurd hlt (Nat.lt_irrefl _)

include hF hge in
/-- `f(x)` is x where `x >=Int 0` is `true`, and has no value where it is `false`. -/
theorem evalF_OC (x : Int) (b : Bool) (hb : hook intGe [int x, int 0] = some (some (.dv Srt.bool (.bool b)))) :
    Eval d F [int x] (if b then some (int x) else none) := by
  have hens : EvalTerm d (σOC x) (.app intGe [.var 0, .dv Srt.int (.int 0)]) (some (.dv Srt.bool (.bool b))) :=
    hook2OC hge rfl (.var : EvalTerm d (σOC x) (.var 0) _) .dv hb
  cases b with
  | true =>
    exact .clause hF (List.mem_singleton_self _) (sortedOC d x) (matchOC d x) (fun _ ht => nomatch ht) .top
      (prio1 rfl) rfl (.var : EvalTerm d (σOC x) (.var 0) _) (fun _ ht => by cases ht; exact hens) .top
  | false =>
    exact .ensFails hF (List.mem_singleton_self _) (sortedOC d x) (matchOC d x) (fun _ ht => nomatch ht) .top
      (prio1 rfl) rfl rfl hens (by decide)

include hG hsub in
/-- `g(x)` is the value of `0 -Int x`. -/
theorem evalG_OC (x : Int) (v : GroundTerm) (hv : hook intSub [int 0, int x] = some (some v)) :
    Eval d G [int x] (some v) :=
  .clause hG (List.mem_singleton_self _) (sortedOC d x) (matchOC d x) (fun _ ht => nomatch ht) .top
    (prio1 rfl) rfl (hook2OC hsub rfl .dv (.var : EvalTerm d (σOC x) (.var 0) _) hv) (fun _ ht => nomatch ht) .top

end Values

theorem lookupsOC : c.lookupFn F = some fFn ∧ c.lookupFn G = some gFn ∧ c.lookupFn Hh = some hFn := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Semantics.lookupFn_eq] <;> rfl
theorem isFnOC : IsFnOC c F ∧ IsFnOC c G := by unfold IsFnOC; decide +kernel

/-- **`orAsCases` on this semantics, for every interpretation**: `h(-1)` is 1, the value of
`g(-1)`, where `f(-1)` has none (the second alternative's clause); and `h(1)` has the two results 1
and -1, the values of `f(1)` and of `g(1)`: where the alternatives differ the reading keeps both,
as the sentence does. -/
theorem orCases_values (Hk : HookParams) :
    Eval (c.withHooks Hk) Hh [int (-1)] (some (int 1)) ∧
    Eval (c.withHooks Hk) Hh [int 1] (some (int 1)) ∧ Eval (c.withHooks Hk) Hh [int 1] (some (int (-1))) := by
  have hl := lookupsOC
  have hF : (c.withHooks Hk).lookupFn F = some fFn := by rw [Semantics.lookupFn_withHooks]; exact hl.1
  have hG : (c.withHooks Hk).lookupFn G = some gFn := by rw [Semantics.lookupFn_withHooks]; exact hl.2.1
  have hge : (c.withHooks Hk).isCtor intGe = false := by show c.isCtor intGe = false; decide +kernel
  have hsub : (c.withHooks Hk).isCtor intSub = false := by show c.isCtor intSub = false; decide +kernel
  have h1 := orCases_everyH c Hk hl.2.2 isFnOC.1 isFnOC.2 1
  have hm := orCases_everyH c Hk hl.2.2 isFnOC.1 isFnOC.2 (-1)
  exact ⟨hm.2.1 _ (evalG_OC hG hsub (-1) (int 1) (by decide +kernel)),
    h1.1 _ (evalF_OC hF hge 1 true (by decide +kernel)),
    h1.2.1 _ (evalG_OC hG hsub 1 (int (-1)) (by decide +kernel))⟩

/-- The `\or` read as its first alternative alone: `h(X) => f(X)`. -/
def hFn1 : Fn := ⟨Hh, [Srt.int], Srt.int, [⟨[Srt.int], [.var 0], none, fX, none, 50, false, [], .top, .top⟩], true⟩
def c1 : Semantics := sem hFn1
theorem lookupsOC1 : c1.lookupFn F = some fFn ∧ c1.lookupFn Hh = some hFn1 := by
  refine ⟨?_, ?_⟩ <;> rw [Semantics.lookupFn_eq] <;> rfl

/-- **The point is reached**: read so, `h(-1)` has no value under every interpretation, `f(-1)`
having none. -/
theorem orCases_first_none (Hk : HookParams) : Eval (c1.withHooks Hk) Hh [int (-1)] none := by
  have hl := lookupsOC1
  have hF : (c1.withHooks Hk).lookupFn F = some fFn := by rw [Semantics.lookupFn_withHooks]; exact hl.1
  have hH : (c1.withHooks Hk).lookupFn Hh = some hFn1 := by rw [Semantics.lookupFn_withHooks]; exact hl.2
  have hge : (c1.withHooks Hk).isCtor intGe = false := by show c1.isCtor intGe = false; decide +kernel
  have hk : IsFnOC (c1.withHooks Hk) F := by
    show c1.isCtor F = false ∧ isHook F = false ∧ c1.isParam F = false; decide +kernel
  exact .clause hH (List.mem_singleton_self _) (sortedOC _ (-1)) (matchOC _ (-1)) (fun _ ht => nomatch ht) .top
    (prio1 rfl) rfl (appOC hk (evalF_OC hF hge (-1) false (by decide +kernel))) (fun _ ht => nomatch ht) .top

end DevOrCases

/-! ### `existsAsCases`: an equation's right side `\exists B:Bool` is a clause for each instance -/

-- `f(X) => #Exists B:Bool. (B #And {B #Equals notBool X})`, f `total` (the construct fixture
-- e3-eq-exists-bool-ml), with the clauses `Parse.exClauses` writes for the instances `true` and
-- `false` of the binder.
namespace DevExCases

def cellSorts : List Srt := [Srt.top, Srt.topFrag, nRegSorts, nRegSorts + 1, Srt.counter, Srt.counterOpt]
def cellCtors : List CtorSig :=
  [⟨topLabel, [nRegSorts, Srt.counter], Srt.top⟩, ⟨topFragLabel, [nRegSorts + 1, Srt.counterOpt], Srt.topFrag⟩,
   ⟨nRegSyms + 2, [Srt.k], nRegSorts⟩, ⟨nRegSyms + 3, [], nRegSorts + 1⟩,
   ⟨counterLabel, [Srt.int], Srt.counter⟩, ⟨noCounter, [], Srt.counterOpt⟩]
def cellSubsorts : List (Srt × Srt) := [(nRegSorts, nRegSorts + 1), (Srt.counter, Srt.counterOpt)]

def Fs : Sym := nRegSyms + 4
def notX : Term := .app boolNot [.var 0]
def litT (b : Bool) : Term := .dv Srt.bool (.bool b)
def bv (b : Bool) : GroundTerm := .dv Srt.bool (.bool b)
/-- The instance at the literal b: the term b, with the condition `b = notBool(X)`. -/
def instOf (b : Bool) : Term × List Cond := (litT b, [.equals Srt.bool (litT b) notX])
/-- The clause of the instance at b: `f(X) => b` where `⌈b⌉ ∧ b = notBool(X)`. -/
def clOf (b : Bool) : Clause := ⟨[Srt.bool], [.var 0], none, litT b, none, 50, false, [],
  .and (.ceil Srt.bool (litT b)) (.equals Srt.bool (litT b) notX), .top⟩
/-- The clause where no instance has an element: `f(X) => true ensures false` where
`¬∃B:Bool. ⌈B⌉ ∧ B = notBool(X)`. -/
def clNone : Clause := ⟨[Srt.bool], [.var 0], none, litT true, some (litT false), 50, false, [],
  .not (.ex Srt.bool (.and (.ceil Srt.bool (.var 1)) (.equals Srt.bool (.var 1) notX))), .top⟩
/-- f, with the reading's clauses: the two instances, and the body with B the variable 1. -/
def fFn : Fn := ⟨Fs, [Srt.bool], Srt.bool, Parse.exClauses Srt.bool [Srt.bool] [.var 0] none 50 false
  [instOf true, instOf false] [(.var 1, [.equals Srt.bool (.var 1) notX])], true⟩
theorem fFn_clauses : fFn.clauses = [clOf true, clOf false, clNone] := rfl

/-- `notBool(X)` where X is b. -/
theorem notX_at {d : Semantics} (hc : d.isCtor boolNot = false) {σ : Subst} {b : Bool}
    (hl : σ.lookup 0 = some (bv b)) : EvalTerm d σ notX (some (bv !b)) := by
  have hv : EvalTerm d σ (.var 0) (some (bv b)) := hl ▸ EvalTerm.var
  exact .hook hc rfl (.cons hv .nil)
    (fun vs hvs => by
      have : vs = [bv b] := Option.some.inj hvs.symm
      subst this; exact Semantics.hookRes_of_value (by cases b <;> rfl))
    (fun hn => nomatch hn)

theorem sortedEC (d : Semantics) (b : Bool) : d.WellSorted [Srt.bool] [(0, bv b)] := by
  intro i s hs
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    exact ⟨bv b, rfl, rmS_sortOf_bool d b⟩
  | succ i => simp at hs

/-- **`existsAsCases`, for every semantics holding f with the reading's clauses and every
interpretation**: `f(b)` is `notBool(b)`, the one instance of the binder whose condition holds. -/
theorem exCases_everyH (c : Semantics) (Hk : HookParams) (hf : c.lookupFn Fs = some fFn)
    (hc : c.isCtor boolNot = false) (b : Bool) : Eval (c.withHooks Hk) Fs [bv b] (some (bv !b)) := by
  have hfH : (c.withHooks Hk).lookupFn Fs = some fFn := by rw [Semantics.lookupFn_withHooks]; exact hf
  have hcH : (c.withHooks Hk).isCtor boolNot = false := hc
  have hprio : ∀ cl ∈ fFn.clauses, ∀ cl' ∈ fFn.clauses, cl'.aside = false → cl'.prio < cl.prio →
      Fails (c.withHooks Hk) [bv b] cl' := by
    intro cl hcl cl' hcl' _ hlt
    simp only [fFn_clauses, List.mem_cons, List.not_mem_nil, or_false] at hcl hcl'
    rcases hcl with rfl | rfl | rfl <;> rcases hcl' with rfl | rfl | rfl <;> exact absurd hlt (by decide)
  have hn := notX_at hcH (σ := [(0, bv b)]) (b := b) rfl
  cases b with
  | false =>
    exact .clause (cl := clOf true) hfH (by simp [fFn_clauses]) (sortedEC _ false) (.cons (.var rfl) .nil)
      (fun _ ht => nomatch ht) (.and (.ceil .dv) (.equals .dv hn)) (hprio _ (by simp [fFn_clauses])) rfl .dv
      (fun _ ht => nomatch ht) .top
  | true =>
    exact .clause (cl := clOf false) hfH (by simp [fFn_clauses]) (sortedEC _ true) (.cons (.var rfl) .nil)
      (fun _ ht => nomatch ht) (.and (.ceil .dv) (.equals .dv hn)) (hprio _ (by simp [fFn_clauses])) rfl .dv
      (fun _ ht => nomatch ht) .top

/-- The semantics with the one function `fn`. -/
def sem (fn : Fn) : Semantics :=
  { lib := {}
    sortNames := ["KCell", "KCellOpt"]
    symNames := ["LblisKCell", "LblisKCellOpt", "Lbl'-LT-'k'-GT-'", "LblnoKCell", "Lblf"]
    userSorts := cellSorts
    ctors := cellCtors
    fns := [fn]
    userSubsorts := cellSubsorts
    pgmSort := Srt.k
    rules := [] }
def c : Semantics := sem fFn
theorem coreOK : c.coreOK = true := by decide_cheap
theorem lookupEC : c.lookupFn Fs = some fFn := by rw [Semantics.lookupFn_eq]; rfl

/-- **`existsAsCases` on this semantics, for every interpretation**: `f(false)` is `true` and
`f(true)` is `false`. -/
theorem exCases_values (Hk : HookParams) :
    Eval (c.withHooks Hk) Fs [bv false] (some (bv true)) ∧ Eval (c.withHooks Hk) Fs [bv true] (some (bv false)) :=
  ⟨exCases_everyH c Hk lookupEC (by decide +kernel) false, exCases_everyH c Hk lookupEC (by decide +kernel) true⟩

/-- The binder read at its first instance alone: `f(X) => true` where `true = notBool(X)`. -/
def fFn1 : Fn := ⟨Fs, [Srt.bool], Srt.bool, [clOf true], true⟩
def c1 : Semantics := sem fFn1
theorem lookupEC1 : c1.lookupFn Fs = some fFn1 := by rw [Semantics.lookupFn_eq]; rfl

/-- The interpretation that gives `f(true)` the value `true` and nothing else. -/
def Ht : HookParams := ⟨fun g vs => if g = Fs ∧ vs = [bv true] then some (bv true) else none⟩

/-- **The point is reached**: read so, `f(true)` is a point where the clause fails, the
interpretation's: `true` under `Ht`. -/
theorem exCases_first_Ht : Eval (c1.withHooks Ht) Fs [bv true] (some (bv true)) := by
  have hfH : (c1.withHooks Ht).lookupFn Fs = some fFn1 := by rw [Semantics.lookupFn_withHooks]; exact lookupEC1
  have hcH : (c1.withHooks Ht).isCtor boolNot = false := by decide +kernel
  have hrest : (c1.withHooks Ht).fnRest fFn1 [bv true] = some (bv true) := by decide +kernel
  refine hrest ▸ Eval.rest hfH fun cl hcl => ?_
  obtain rfl := List.mem_singleton.mp hcl
  refine .intro fun σ _ hm => .pre ?_
  obtain ⟨v, vs, he, hv, -⟩ := PatVals.cons_inv hm
  cases he
  exact .and (.ceil .dv) (.equals .dv (notX_at hcH (b := true) (PatVal.var_inv hv)))

end DevExCases

/-! ## The other notes: `reflectionAsOwn`, `keyFunctionAsMember`, `equationPriority`, `owiseAsPriority` -/

/-! ### `reflectionAsOwn`: a K-REFLECTION symbol is a parameter symbol -/

-- `<k> go => wrap(#configuration) ... </k>` with K-REFLECTION imported (the construct fixture
-- e6-configuration).
namespace DevRefl
noncomputable section

definition_of defn from "f2-examples/e6cfg.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
private def ownSym (name : String) : Sym := nRegSyms + c.symNames.idxOf name
def cfgSym : Sym := ownSym "Lbl'Hash'configuration'Unds'K-REFLECTION'Unds'K"
def go : Sym := ownSym "Lblgo"
def wrap : Sym := ownSym "Lblwrap"
def expS : Srt := nRegSorts + c.sortNames.idxOf "Exp"
theorem names_ok : c.symName cfgSym = "Lbl'Hash'configuration'Unds'K-REFLECTION'Unds'K" ∧
    c.symName go = "Lblgo" ∧ c.symName wrap = "Lblwrap" ∧ c.sortName expS = "Exp" := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
def cfg (e : GroundTerm) : GroundTerm := cfgOf (ownSym "Lbl'-LT-'k'-GT-'") (.inj expS Srt.kitem e)
def Go : Config c := ⟨cfg (.ctor go []), by decide +kernel⟩
def WrapK : Config c := ⟨cfg (.ctor wrap [.ctor dotk []]), by decide +kernel⟩

/-- `#configuration` is a parameter symbol with no registry hook, no open generator, of result
sort K. -/
theorem conf_param : (c.lookupParam cfgSym).map (fun k => (k.impl, k.raw, k.sig.result)) =
    some (none, false, Srt.k) := by decide +kernel

/-- **`reflectionAsOwn`, for every interpretation**: the value of `#configuration` is the
interpretation's answer, kept where it is of sort K: the text states nothing else of it. -/
theorem conf_value (H : HookParams) :
    (c.withHooks H).paramVal cfgSym [] =
      (H.app cfgSym []).filter fun v => (c.withHooks H).sortOf v == some Srt.k := by
  have hl : (c.withHooks H).lookupParam cfgSym = c.lookupParam cfgSym := rfl
  have hp := conf_param
  unfold Semantics.paramVal
  rw [hl]
  cases hk : c.lookupParam cfgSym with
  | none => rw [hk] at hp; cases hp
  | some k =>
    rw [hk] at hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨hi, hraw, hres⟩ := hp
    simp only [hi, hraw, hres, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The interpretation that gives `#configuration` the empty K sequence. -/
def Hk : HookParams := ⟨fun f _ => if f = cfgSym then some (.ctor dotk []) else none⟩

/-- **The point is reached**: under `Hk`, `go` steps to `wrap(.K)`; under `HookParams.none` it has
no successor (test/Configuration.lean, `stuck_go`). Over all interpretations the text fixes
neither. -/
theorem go_step_Hk : Step (c.withHooks Hk) (cfgH noRaw Go Hk) (cfgH noRaw WrapK Hk) :=
  step_atH hok hsr hmr noRaw Hk (n := 50) (by decide +kernel)

end
end DevRefl

/-! ### `keyFunctionAsMember`: a function applied as a map key in a left side -/

-- `<k> look(I) => V ... </k> <tab> kf(I) |-> V ... </tab>`, `kf(1) => k(1)` its one equation
-- (`f2-examples/keyfn-partial.k`).
namespace DevKey

definition_of defn from "f2-examples/keyfn-partial.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def kCell : Sym := 389
def baseCell : Sym := 391
def memCell : Sym := 393
def tabCell : Sym := 395
def kk : Sym := 398
def look : Sym := 399
def kf : Sym := 402
def key : Srt := 38
theorem names_ok : c.symName kCell = "Lbl'-LT-'k'-GT-'" ∧ c.symName baseCell = "Lbl'-LT-'base'-GT-'" ∧
    c.symName memCell = "Lbl'-LT-'mem'-GT-'" ∧ c.symName tabCell = "Lbl'-LT-'tab'-GT-'" ∧ c.symName kk = "Lblk" ∧
    c.symName look = "Lbllook" ∧ c.symName kf = "Lblkf" ∧ c.sortName key = "Key" := by decide +kernel
private theorem hready : CExec.execReady c = true := by decide +kernel
/-- The table `k(1) |-> 3`. -/
def tab : GroundTerm := .map Srt.map [(.inj key Srt.kitem (.ctor kk [int 1]), .inj Srt.int Srt.kitem (int 3))]
def cfg (pgm : GroundTerm) : GroundTerm :=
  .ctor topLabel [.ctor kCell [.ctor kseq [pgm, .ctor dotk []]], .ctor baseCell [int 0],
    .ctor memCell [.map Srt.map []], .ctor tabCell [tab], .ctor counterLabel [int 0]]
def Look1 : Config c := ⟨cfg (.ctor look [int 1]), by decide +kernel⟩
def Look2 : Config c := ⟨cfg (.ctor look [int 2]), by decide +kernel⟩
def Three : Config c := ⟨cfg (.inj Srt.int Srt.kitem (int 3)), by decide +kernel⟩

-- The executable step at `look(1)` reads no interpretation of the parameters: the rule's `pre`
-- `Key0 ∈ kf(1)` is decided by `kf`'s equation, and no other rule matches.
-- Each side is stated against the computed value: a `kernel_rfl` of the two applications to each other
-- makes the kernel compare them in lockstep, and since KEQUAL.ite is applied through its sorted
-- parameter instance (`paramVal`, `hookRes`), every nested comparison of a `c.hooks`-mentioning
-- branch fails at H against `HookParams.none` before reducing (GUARDS-TIMEOUT). Reducing the H side
-- alone to the value reads no interpretation.
private theorem look1_c : CExec.successorsN c 50 Look1.val = [Three.val] := by decide +kernel
kernel_rfl look1_lit : ∀ H : HookParams, CExec.successorsN (c.withHooks H) 50 Look1.val = [Three.val]
theorem look1_withHooks (H : HookParams) :
    CExec.successorsN (c.withHooks H) 50 Look1.val = CExec.successorsN c 50 Look1.val :=
  (look1_lit H).trans look1_c.symm

/-- **`keyFunctionAsMember`, for every interpretation**: with the table `k(1) |-> 3`, `look(1)`
steps to 3: `kf(1)` is `k(1)` by its equation, a key of the table. -/
theorem key_steps (H : HookParams) : Step (c.withHooks H) (cfgH noRaw Look1 H) (cfgH noRaw Three H) := by
  have hy : Three.val ∈ CExec.successorsN (c.withHooks H) 50 Look1.val := by
    rw [look1_withHooks]; decide +kernel
  obtain ⟨_, h⟩ := CExec.successorsN_step_ready ((CExec.execReady_withHooks c H).trans hready)
    (x := cfgH noRaw Look1 H) hy
  exact h

/-- The interpretation that gives `kf(2)` the value `k(1)` and nothing else. -/
def Hk : HookParams := ⟨fun f vs => if f = kf ∧ vs = [int 2] then some (.ctor kk [int 1]) else none⟩

/-- **The point is reached**: no equation of `kf` applies at 2, so `kf(2)` is the interpretation's.
Under `Hk` it is `k(1)`, a key of the table, and `look(2)` steps to 3; under `HookParams.none` it
has no value and `look(2)` has no successor (test/KeyFunction.lean, the compiled step). -/
theorem look2_Hk : Step (c.withHooks Hk) (cfgH noRaw Look2 Hk) (cfgH noRaw Three Hk) := by
  obtain ⟨_, h⟩ := CExec.successorsN_step_ready ((CExec.execReady_withHooks c Hk).trans hready)
    (x := cfgH noRaw Look2 Hk) (n := 50) (y := Three.val) (by decide +kernel)
  exact h

end DevKey

/-! ### `equationPriority`: an equation is read under the negation of the smaller priorities -/

-- `Faithful.PrioTextWitness.c`: `f() = 1` of priority 50 and `f() = 2` of priority 60.
namespace DevPrio

open Faithful.PrioTextWitness

kernel_rfl fnItems_withHooks : ∀ (c : Semantics) (H : HookParams), fnItems (c.withHooks H) = fnItems c
kernel_rfl fnItemsText_withHooks : ∀ (c : Semantics) (H : HookParams),
  fnItemsText (c.withHooks H) = fnItemsText c

/-- **`equationPriority`, for every interpretation**: a model of the theory with each equation
under its own premise, as the text writes it (`ΓFnText`), is a model of `Γ`, whose second equation
is under the negation of the first: the text entails what is read. -/
theorem prio_gamma_of_text (H : HookParams) {M : Type} {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP ΓFnText (c.withHooks H)) : I ⊧ᴵP Γ (c.withHooks H) := by
  have hD : KoreAML.DefOK I :=
    KoreAML.defOK_of fun x => hI _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩))))))))
  have htext : ∀ {it : KoreAML.Item}, it ∈ fnItemsText c → I ⊧ᴵ it.pat := fun {it} h =>
    hI _ (Or.inl (Or.inl (Or.inr (Or.inl ⟨it, by rw [fnItemsText_withHooks]; exact h, rfl⟩))))
  intro φ hφ
  rcases hφ with ((((((h | h) | h) | h) | h) | h) | h)
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact hI φ (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · rcases h with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
    · rw [fnItems_withHooks, fnItems_eq] at hit
      rcases List.mem_append.mp hit with hit | hit
      · rcases List.mem_cons.mp hit with rfl | hit
        · exact htext (by rw [fnItemsText_eq]; exact List.mem_cons_self ..)
        rcases List.mem_cons.mp hit with rfl | hit
        · exact item2C_of hD (htext (by rw [fnItemsText_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        · cases hit
      · exact htext (by rw [fnItemsText_eq]; exact List.mem_append_right _ hit)
    · exact hI _ (Or.inl (Or.inl (Or.inr (Or.inr ⟨x, rfl⟩))))
  · exact hI φ (Or.inl (Or.inr h))
  · exact hI φ (Or.inr h)

end DevPrio

/-! ### `owiseAsPriority`: an `[owise]` equation is the clause of priority 200 -/

-- `f(0, _) => 0`, `f(_, 0) => 1`, `f(1, Y) => Y [owise]`, `f(X, 1) => X [owise]`
-- (`f2-examples/owise2.k`).
namespace DevOwise

definition_of defn from "f2-examples/owise2.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def f : Sym := 387
theorem names_ok : c.symName f = "Lblf" := by decide +kernel
noncomputable abbrev fn : Fn := c.fns[0]'(by decide +kernel)
theorem prios : fn.clauses.map (·.prio) = [50, 50, 200, 200] := by decide +kernel
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn f = some fn := rfl

/-- **`owiseAsPriority`, for every interpretation**: `f(1, 5)` is 5 and `f(7, 1)` is 7, by the
`[owise]` equations, where neither other equation applies; `f(1, 0)` is 1, by `f(_, 0) => 1`, which
the `[owise]` equation `f(1, Y) => Y` (it would give 0) does not override. -/
theorem owise_values (H : HookParams) :
    Eval (c.withHooks H) f [int 1, int 5] (some (int 5)) ∧ Eval (c.withHooks H) f [int 7, int 1] (some (int 7)) ∧
    Eval (c.withHooks H) f [int 1, int 0] (some (int 1)) :=
  ⟨eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H,
   eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H,
   eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H⟩

/-- The `[owise]` equations not read: `f` has its two other clauses alone. -/
noncomputable def c1 : Semantics :=
  { c with fns := c.fns.map fun g => if g.label = f then
      { g with clauses := g.clauses.filter fun cl => cl.prio != 200 } else g }
noncomputable abbrev fn1 : Fn := c1.fns[0]'(by decide +kernel)
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hok1 : c1.ok = true := by decide +kernel
private theorem hsr1 : c1.srReady = true := by decide +kernel
private theorem hmr1 : c1.matchReady = true := by decide +kernel
private theorem hfn1 : c1.lookupFn f = some fn1 := rfl

/-- The interpretation that gives `f(1, 5)` the value 9 and nothing else. -/
def H9 : HookParams := ⟨fun g vs => if g = f ∧ vs = [int 1, int 5] then some (int 9) else none⟩

/-- **The point is reached**: read so, `f(1, 5)` is a point where every clause fails, the
interpretation's: 9 under `H9`. -/
theorem owise_unread_H9 : Eval (c1.withHooks H9) f [int 1, int 5] (some (int 9)) :=
  eval_atH hok1 hsr1 hmr1 noRaw1 hfn1 (by decide +kernel) H9 (n := 10) (by decide +kernel)

end DevOwise

/-! ### `setVarInDropped` and `owiseDisjunctNarrower`: an equation over one set variable at two arguments -/

-- `f(@S, @S) => one()` beside `f(_, _) => two() [owise]` (the construct fixture e3-setvar-owise).
namespace DevSetVar

definition_of defn from "f2-examples/svowise.kompile.kore"
noncomputable abbrev c : Semantics := defn.sem
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel
def f : Sym := 389
def exp : Srt := 32
def ca : GroundTerm := .ctor 385 []
def cb : GroundTerm := .ctor 386 []
def one : GroundTerm := .ctor 387 []
def two : GroundTerm := .ctor 388 []
theorem names_ok : c.symName f = "Lblf" ∧ c.symName 385 = "Lbla" ∧ c.symName 386 = "Lblb" ∧
    c.symName 387 = "Lblone" ∧ c.symName 388 = "Lbltwo" ∧ c.sortName exp = "Exp" := by decide +kernel
noncomputable abbrev fn : Fn := c.fns[0]'(by decide +kernel)
/-- The clauses as read: the first equation with its two memberships dropped (two distinct
variables, no condition), then the `[owise]` one, of priority 200. -/
theorem read_shape : fn.clauses.map (fun cl => (cl.pats, cl.pre.isTop, cl.prio)) =
    [([.var 0, .var 1], true, 50), ([.var 0, .var 1], true, 200)] := rfl
private theorem hok : c.ok = true := by decide +kernel
private theorem hsr : c.srReady = true := by decide +kernel
private theorem hmr : c.matchReady = true := by decide +kernel
private theorem hfn : c.lookupFn f = some fn := rfl

/-- Evaluation has one result under every interpretation. -/
theorem svCoherentH (H : HookParams) : CoherentAll (c.withHooks H) :=
  Det.coherentAll_of_nil ((Semantics.ok_withHooks c H).trans hok) ((Semantics.srReady_withHooks c H).trans hsr)
    ((Semantics.matchReady_withHooks c H).trans hmr) ((Semantics.clausesFixed_withHooks c H).trans (by decide +kernel))
    ((Semantics.agreeObligations_withHooks c H).trans (by decide +kernel))

/-- **`setVarInDropped`, for every interpretation**: `f(a, b)` is `one`, as `f(a, a)` is: the
sentence `X₀ ∈ @S ∧ X₁ ∈ @S → f(X₀, X₁) = one` holds at every set `@S`, and a set holds two
elements, so it states the value at every pair, equal or not. -/
theorem sv_values (H : HookParams) :
    Eval (c.withHooks H) f [ca, cb] (some one) ∧ Eval (c.withHooks H) f [ca, ca] (some one) :=
  ⟨eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H,
   eval_everyH hok hsr hmr noRaw hfn (by decide +kernel) (n := 10) (by decide +kernel) H⟩

/-- **`owiseDisjunctNarrower`, for every interpretation**: `f(a, b)` is `one` and not `two`: the
`[owise]` equation is read as applying where the first equation as read does not, which is nowhere. -/
theorem ow_values (H : HookParams) :
    Eval (c.withHooks H) f [ca, cb] (some one) ∧ ¬ Eval (c.withHooks H) f [ca, cb] (some two) :=
  ⟨(sv_values H).1, fun h => nomatch Eval.functional (svCoherentH H) h (sv_values H).1⟩

/-- The first equation read with one element at both arguments (its two memberships kept as one
element variable's), beside the `[owise]` equation. -/
noncomputable def c1 : Semantics :=
  { c with fns := c.fns.map fun g => if g.label = f then
      { g with clauses := g.clauses.map fun cl => if cl.prio = 50 then { cl with pats := [.var 0, .var 0] } else cl }
      else g }
noncomputable abbrev fn1 : Fn := c1.fns[0]'(by decide +kernel)
theorem noRaw1 : ∀ k ∈ c1.params, k.raw = false := by decide +kernel
private theorem hfn1 : c1.lookupFn f = some fn1 := rfl
def svDiag : Clause := ⟨[exp, exp], [.var 0, .var 0], none, .app 387 [], none, 50, false, [], .top, .top⟩
def svOwise : Clause := ⟨[exp, exp], [.var 0, .var 1], none, .app 388 [], none, 200, false, [], .top, .top⟩
theorem clauses1 : fn1.clauses = [svDiag, svOwise] := rfl
def σab : Subst := [(0, ca), (1, cb)]

/-- **The point is reached** (`setVarInDropped`): read so, the first equation does not apply at
`(a, b)` (no element is both `a` and `b`), and `f(a, b)` is `two`, by the `[owise]` equation, under
every interpretation. -/
theorem sv_diagonal_two (H : HookParams) : Eval (c1.withHooks H) f [ca, cb] (some two) := by
  have hfnH : (c1.withHooks H).lookupFn f = some fn1 := by rw [Semantics.lookupFn_withHooks]; exact hfn1
  have hσ : (c1.withHooks H).WellSorted [exp, exp] σab := by
    intro i s hs
    match i with
    | 0 => exact ⟨ca, rfl, by rw [Semantics.sortOf_withHooks _ _ noRaw1]; simp at hs; subst hs; decide +kernel⟩
    | 1 => exact ⟨cb, rfl, by rw [Semantics.sortOf_withHooks _ _ noRaw1]; simp at hs; subst hs; decide +kernel⟩
    | i + 2 => simp at hs
  have hprio : ∀ cl' ∈ fn1.clauses, cl'.aside = false → cl'.prio < svOwise.prio →
      Fails (c1.withHooks H) [ca, cb] cl' := by
    intro cl' hcl' _ hlt
    simp only [clauses1, List.mem_cons, List.not_mem_nil, or_false] at hcl'
    rcases hcl' with rfl | rfl
    · refine .intro fun σ _ hm => ?_
      obtain ⟨v, vs, he, hv, hs⟩ := PatVals.cons_inv hm
      obtain ⟨w, ws, he', hw, -⟩ := PatVals.cons_inv hs
      cases he; cases he'
      exact absurd ((PatVal.var_inv hv).symm.trans (PatVal.var_inv hw)) (by decide)
    · exact absurd hlt (by decide)
  have hc2 : (c1.withHooks H).isCtor 388 = true := by show c1.isCtor 388 = true; decide +kernel
  exact .clause (cl := svOwise) hfnH (by simp [clauses1]) hσ (.cons (.var rfl) (.cons (.var rfl) .nil))
    (fun _ ht => nomatch ht) .top hprio rfl (.ctor hc2 .nil) (fun _ ht => nomatch ht) .top

/-- The `[owise]` equation with the premise the text writes: excluded where the two arguments are
one element (the text's disjunct `∃G. X₀ ∈ G ∧ X₁ ∈ G`), and so a clause of the first equation's
priority with the predicate `¬(X₀ ∈ X₁)`. -/
def owText : Clause := ⟨[exp, exp], [.var 0, .var 1], none, .app 388 [], none, 50, false, [],
  .not (.mem exp (.var 0) (.var 1)), .top⟩
def owFirst : Clause := ⟨[exp, exp], [.var 0, .var 1], none, .app 387 [], none, 50, false, [], .top, .top⟩
noncomputable def c2 : Semantics :=
  { c with fns := c.fns.map fun g => if g.label = f then { g with clauses := [owFirst, owText] } else g }
noncomputable abbrev fn2 : Fn := c2.fns[0]'(by decide +kernel)
theorem noRaw2 : ∀ k ∈ c2.params, k.raw = false := by decide +kernel
private theorem hfn2 : c2.lookupFn f = some fn2 := rfl
theorem owFirst_read : fn.clauses.head? = some owFirst := rfl
theorem clauses2 : fn2.clauses = [owFirst, owText] := rfl

/-- **The point is reached** (`owiseDisjunctNarrower`): with the text's premise, `f(a, b)` has the
two results `one` and `two` under every interpretation: off the diagonal the text states both. -/
theorem ow_text_both (H : HookParams) :
    Eval (c2.withHooks H) f [ca, cb] (some one) ∧ Eval (c2.withHooks H) f [ca, cb] (some two) := by
  have hfnH : (c2.withHooks H).lookupFn f = some fn2 := by rw [Semantics.lookupFn_withHooks]; exact hfn2
  have hσ : (c2.withHooks H).WellSorted [exp, exp] σab := by
    intro i s hs
    match i with
    | 0 => exact ⟨ca, rfl, by rw [Semantics.sortOf_withHooks _ _ noRaw2]; simp at hs; subst hs; decide +kernel⟩
    | 1 => exact ⟨cb, rfl, by rw [Semantics.sortOf_withHooks _ _ noRaw2]; simp at hs; subst hs; decide +kernel⟩
    | i + 2 => simp at hs
  have hm : PatVals (c2.withHooks H) σab [.var 0, .var 1] [ca, cb] := .cons (.var rfl) (.cons (.var rfl) .nil)
  have hprio : ∀ cl ∈ fn2.clauses, ∀ cl' ∈ fn2.clauses, cl'.aside = false → cl'.prio < cl.prio →
      Fails (c2.withHooks H) [ca, cb] cl' := by
    intro cl hcl cl' hcl' _ hlt
    simp only [clauses2, List.mem_cons, List.not_mem_nil, or_false] at hcl hcl'
    rcases hcl with rfl | rfl <;> rcases hcl' with rfl | rfl <;> exact absurd hlt (by decide)
  have hc1 : (c2.withHooks H).isCtor 387 = true := by show c2.isCtor 387 = true; decide +kernel
  have hc2 : (c2.withHooks H).isCtor 388 = true := by show c2.isCtor 388 = true; decide +kernel
  have hpre : Holds (c2.withHooks H) 2 σab owText.pre true :=
    Holds.not (Holds.mem (s := exp) (EvalTerm.var (i := 0)) (EvalTerm.var (i := 1)))
  exact ⟨.clause (cl := owFirst) hfnH (by simp [clauses2]) hσ hm (fun _ ht => nomatch ht) .top
      (hprio _ (by simp [clauses2])) rfl (.ctor hc1 .nil) (fun _ ht => nomatch ht) .top,
    .clause (cl := owText) hfnH (by simp [clauses2]) hσ hm (fun _ ht => nomatch ht) hpre
      (hprio _ (by simp [clauses2])) rfl (.ctor hc2 .nil) (fun _ ht => nomatch ht) .top⟩

end DevSetVar


/-! ## G4: the inert constructor classes, for every interpretation -/

/-- **A constructor sentence the data accepts is entailed, for every interpretation**: the text's
`functional` or subsort sentence of a generator, its no-confusion sentence (`injectivity`) and the
no-confusion sentence of two generators (`distinctCtors`), where `tieConsB` finds the constructor
items `Γ` holds for them. `tieConsB` reads no interpretation. -/
theorem inertCons_everyH (c : Semantics) (hcore : c.coreOK = true) (H : HookParams) {a : Kore.Axiom}
    (h : tieConsB c a = true) (i : Nat) (mod : String) :
    Γ (c.withHooks H) ⊧ (KoreAML.trAxiom [] [] ⟨i, mod, a⟩).pat := by
  intro M _ I hI
  haveI : OvlOK (c.withHooks H) := ovlOK_of_core ((Semantics.coreOK_withHooks c H).trans hcore)
  exact tieCons_entailed (c := c.withHooks H) ((tieConsB_withHooks c H a).trans h) i mod hI

/-- **No junk, for every interpretation**: `Γ` entails the no-junk item of every constructor sort
that has a generator, over the sort's generators. -/
theorem inertNoJunk_everyH (c : Semantics) (H : HookParams) {N : Srt} (hN : N ∈ consSorts (c.withHooks H))
    (hg : ((c.withHooks H).gens N).isEmpty = false) :
    Γ (c.withHooks H) ⊧ (KoreAML.Cons.noJunkItem ((c.withHooks H).sortName N)
      (((c.withHooks H).gens N).map (Gen.toK (c.withHooks H)))).pat := by
  intro M _ I hI
  exact sat_cons (c := c.withHooks H) hI (Or.inl ⟨_, noJunkItem_mem (c := c.withHooks H) hN hg, rfl⟩)

/-! ## G4: the inert classes `collectionLaw`, `parametricFunctional`, `vacuousLeft` -/

/-- **The laws of `_List_` are entailed at values, for every interpretation**: an axiom declaration
whose pattern is the associativity, the right unit or the left unit of `_List_`. `_List_` is total
on lists and has no silent point: the value of each side is `hook`'s, whatever H. -/
theorem inertListLaw_everyH (c : Semantics) (hcore : c.coreOK = true) (hs : c.shapesOK = true) (H : HookParams)
    {E : InertEv.LawEqn} (hE : E = InertEv.listAssoc ∨ E = InertEv.listUnitRight ∨ E = InertEv.listUnitLeft)
    (ad : KoreAML.AxiomDecl) (hp : ad.ax.pattern = E.patR c.registryNames) (hsv : ad.ax.sortVars = [KoreAML.Rv]) :
    EntailsAtValues (c.withHooks H) ad (KoreAML.trAxiom [] [] ad).pat :=
  InertEv.listLaw_ev (c := c.withHooks H) ((Semantics.coreOK_withHooks c H).trans hcore) hs hE ad hp hsv

/-- **`ite` at a sort is total at values, for every interpretation**: for a parameter symbol
`f : Bool × S × S → S` implemented by the registry's `kIte`, an axiom declaration whose pattern is
the `functional` sentence of `f` (`InertEv.iteFunPat`). The sentence is the instance at the sort S
of the text's sentence over a sort variable. `kIte` has no silent point: the value is that of the
second or of the third argument, whatever H. -/
theorem inertIteFunctional_everyH (c : Semantics) (hcore : c.coreOK = true) (hs : c.shapesOK = true)
    (H : HookParams) {k : ParamSig} (hk : c.lookupParam k.sig.name = some k) (himpl : k.impl = some kIte)
    {S : Srt} (hargs : k.sig.args = [Srt.bool, S, S]) (hres : k.sig.result = S)
    (hS : S < nRegSorts + c.sortNames.length) (ad : KoreAML.AxiomDecl)
    (hp : ad.ax.pattern = InertEv.iteFunPat c k.sig.name S) (hsv : ad.ax.sortVars = [KoreAML.Rv]) :
    EntailsAtValues (c.withHooks H) ad (KoreAML.trAxiom [] [] ad).pat :=
  InertEv.iteFun_entailed (c := c.withHooks H) ((Semantics.coreOK_withHooks c H).trans hcore) hs hk himpl hargs
    hres hS ad hp hsv

/-- **A rewrite axiom with an empty left side is entailed, for every interpretation**: where the
left side is one `Parse.vacuous` accepts (the condition of `Parse.classifyAxiom`), with any
declarations and no alias. The proof reads definedness alone, and so no interpretation. -/
theorem inertVacuousLeft_everyH (c : Semantics) (H : HookParams) {a : Kore.Axiom}
    (hv : (match a.pattern with
      | .rewrites _ (.and _ [l, _]) _ => Parse.vacuous l
      | _ => false) = true)
    (decls : List KoreAML.SymbolDecl) (i : Nat) (mod : String) :
    Γ (c.withHooks H) ⊧ (KoreAML.trAxiom decls [] ⟨i, mod, a⟩).pat :=
  InertEv.vacuousLeft_entailed (c.withHooks H) hv decls i mod

/-- **A rewrite axiom whose left side is empty in every model of Γ is entailed, for every
interpretation**: where the left side is one `Parse.vacuousAtBool` accepts (the condition of
`Parse.classifyAxiom`, `InertReason.vacuousLeftAtBool`), with any declarations and no alias, for a
semantics meeting `coreOK`. The proof reads definedness, `⌈_⌉`'s definition and Bool's sort from
`ΓSig` and Bool's two literals from `ΓDomains`, and no hook. -/
theorem inertVacuousLeftAtBool_everyH (c : Semantics) (hcore : c.coreOK = true) (H : HookParams)
    {a : Kore.Axiom}
    (hv : (match a.pattern with
      | .rewrites _ (.and _ [l, _]) _ => Parse.vacuousAtBool (srtOf c Srt.bool) l
      | _ => false) = true)
    (decls : List KoreAML.SymbolDecl) (i : Nat) (mod : String) :
    Γ (c.withHooks H) ⊧ (KoreAML.trAxiom decls [] ⟨i, mod, a⟩).pat :=
  haveI : OvlOK (c.withHooks H) := ovlOK_of_core ((Semantics.coreOK_withHooks c H).trans hcore)
  InertEv.vacuousLeftAtBool_entailed (c.withHooks H) hv decls i mod

/-! ## `existentialClause` and `existsBindsNothing`: an equation's right side, for every interpretation

The sentence the reader writes for an equation whose right side has `\exists`, a conjunction of terms
or an `\or` (`Parse.ceRead`), and the one it writes where a binder binds nothing (`Parse.ceBinders`),
against the text's sentence: each right-side equality holds in every interpretation where
definedness is definedness, the item of `⌈_⌉` holds and the sorts named denote sorts
(`TieFRSig.SigFacts`), which every model of `Γ (c.withHooks H)` has, for every semantics with
`coreOK` and every H. The equalities of the bodies are of this section (`vac_body`,
`innermost_body`, `kept_body`, `ceilVar_body`) or of `KcoreSpec/TieExClause.lean` (`ensTop_ex_body`,
`cutAnd_body`, `cutOr_body`); the instances on the fixtures' texts tied there are test/TieExClauseShapes.lean's; nothing here
is instantiated on a text. -/

namespace CeGuard

open KoreAML KoreAML.TieFR KCore.TieExClause

/-! ### Right sides, in every interpretation -/

section
variable {M : Type} {I : Interpretation KoreAML.Sym M}

/-- A chain of binders `∃y₁:s₁. … ∃yₙ:sₙ. φ`. -/
def chain : List (EVar × P) → P → P
  | [], φ => φ
  | (y, s) :: ys, φ => sExists y s (chain ys φ)

/-- Where a chain of binders holds an element, its body holds it at some valuation. -/
theorem chain_body {ys : List (EVar × P)} {φ : P} {e : Valuation M} {m : M}
    (h : (chain ys φ).interpret I e m) : ∃ e' : Valuation M, φ.interpret I e' m := by
  induction ys generalizing e with
  | nil => exact ⟨e, h⟩
  | cons y ys ih =>
    obtain ⟨y, s⟩ := y
    obtain ⟨_, -, h'⟩ := interp_sExists.mp h
    exact ih h'

variable (hD : DefOK I)
include hD

/-- **A binder whose variable the body does not hold, over a sort with an element, binds nothing**:
`∃x:s. φ` is φ at every element, where s has some element b (any one: not the element at which the
sentence is read). -/
theorem vac_body {x : EVar} {s φ : P} {τ : M} (hs : SortAt I s τ) (hφ : φ.isFreeEvar x = false)
    {b : M} (hb : Inh I τ b) {e : Valuation M} {m : M} :
    (sExists x s φ).interpret I e m ↔ φ.interpret I e m := by
  rw [exS_iff hD hs]
  exact ⟨fun ⟨b', _, h⟩ => (upd_irrel hφ e b' m).mp h, fun h => ⟨b, hb, (upd_irrel hφ e b m).mpr h⟩⟩

/-- Where `∃x:s. φ` holds an element, s has one. -/
theorem exS_inh {x : EVar} {s φ : P} {τ : M} (hs : SortAt I s τ) {e : Valuation M} {m : M}
    (h : (sExists x s φ).interpret I e m) : ∃ b, Inh I τ b := by
  obtain ⟨b, hb, -⟩ := (exS_iff hD hs).mp h
  exact ⟨b, hb⟩

/-- **Of several binders of one variable the innermost alone binds**: `∃x:s. ∃ȳ. ∃x:s. φ` is
`∃ȳ. ∃x:s. φ` at every element, at every sort s, empty or not: where the inner chain holds an
element, the inner binder's own witness is an element of s. -/
theorem innermost_body {x : EVar} {s φ : P} {τ : M} (hs : SortAt I s τ) {ys : List (EVar × P)}
    (hfree : (chain ys (sExists x s φ)).isFreeEvar x = false) {e : Valuation M} {m : M} :
    (sExists x s (chain ys (sExists x s φ))).interpret I e m ↔ (chain ys (sExists x s φ)).interpret I e m := by
  constructor
  · intro h
    obtain ⟨b, -, h'⟩ := (exS_iff hD hs).mp h
    exact (upd_irrel hfree e b m).mp h'
  · intro h
    obtain ⟨_, h'⟩ := chain_body h
    obtain ⟨b, hb⟩ := exS_inh hD hs h'
    exact (vac_body hD hs hfree hb).mpr h

/-- **Over a sort without an element a binder holds nothing**, whatever its body. -/
theorem empty_body {x : EVar} {s B : P} {τ : M} (hs : SortAt I s τ) (hτ : ∀ b, ¬ Inh I τ b)
    {e : Valuation M} {m : M} : ¬ (sExists x s B).interpret I e m := fun h =>
  let ⟨b, hb⟩ := exS_inh hD hs h
  hτ b hb

section
variable [Inhabited M] (hc : I ⊧ᴵ ceilDefItem.pat)
include hc

/-- **`⌈x⌉` of an element variable is the sort**: where x holds an element of s, `B ∧ ⌈x⌉{s,S}` is
B at every element of S. -/
theorem ceilVar_body {x : EVar} {s S B : P} {τ σ : M} (hs : SortAt I s τ) (hS : SortAt I S σ)
    {e : Valuation M} (hx : Inh I τ (e.evalEvar x)) {m : M} (hm : Inh I σ m) :
    (sAnd B (sCeil s S (.evar x))).interpret I e m ↔ B.interpret I e m := by
  rw [interp_sAnd, interp_sCeil hD hc (hs.den e) (hS.den e) hs.isSort hS.isSort
    (fun a ha => by rw [interp_evar] at ha; rw [ha]; exact hx) m]
  exact ⟨fun h => h.1, fun h => ⟨h, ⟨_, interp_evar.mpr rfl⟩, hm⟩⟩

/-- **A kept binder with `⌈x⌉` beside its body**: `∃x:s. B` is `∃x:s. (B ∧ ⌈x⌉{s,S})` at every
element of S, at every sort s. -/
theorem kept_body {x : EVar} {s S B : P} {τ σ : M} (hs : SortAt I s τ) (hS : SortAt I S σ)
    {e : Valuation M} {m : M} (hm : Inh I σ m) :
    (sExists x s B).interpret I e m ↔ (sExists x s (sAnd B (sCeil s S (.evar x)))).interpret I e m := by
  rw [exS_iff hD hs, exS_iff hD hs]
  exact exists_congr fun b => and_congr_right fun hb =>
    (ceilVar_body hD hc hs hS (by rw [upd_same]; exact hb) hm).symm

end
end

/-! ### The sentences, for every interpretation H -/

/-- An equation sentence over the guards of the axiom `a`, at the numbered sort `S0`. -/
noncomputable abbrev eqn (c : Semantics) (a : Kore.Axiom) (tbl : VarTable) (S0 : Srt) (r : EVar)
    (prem F B ens : P) : P :=
  eqnPat (guardsOf a) r prem (trSort tbl (srtOf c S0)) F (sAnd B ens)

/-- **Two sentences that hold in the same interpretations among those with the facts of the
signature of `c.withHooks H` are entailed by `Γ (c.withHooks H)` together.** -/
theorem entails_iff_everyH {c : Semantics} (hcore : c.coreOK = true) (H : HookParams) {t t' : P}
    (h : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, TieFRSig.SigFacts (c.withHooks H) I →
      ((I ⊧ᴵ t) ↔ (I ⊧ᴵ t'))) :
    (Γ (c.withHooks H) ⊧ t) ↔ (Γ (c.withHooks H) ⊧ t') := by
  have hcore' := (Semantics.coreOK_withHooks c H).trans hcore
  have sig : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, I ⊧ᴵP Γ (c.withHooks H) →
      TieFRSig.SigFacts (c.withHooks H) I := fun hI =>
    (TieFRSig.sig_of_core hcore' (Faithful.defOK hI)
      fun φ hφ => hI φ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hφ))))))).1
  exact ⟨fun ht M _ I hI => (h (sig hI)).mp (ht hI), fun ht M _ I hI => (h (sig hI)).mpr (ht hI)⟩

/-- **existsBindsNothing, nested binders, for every H**: the equation whose right side is
`∃x:s. ∃ȳ. ∃x:s. φ` and the one whose right side is `∃ȳ. ∃x:s. φ` hold in the same interpretations
with the signature's facts, at every sort s of the definition, and `Γ (c.withHooks H)` entails
either where it entails the other. -/
theorem innermost_everyH {c : Semantics} (hcore : c.coreOK = true) (H : HookParams) (a : Kore.Axiom)
    (tbl : VarTable) (S0 : Srt) {s0 : Srt} (hs0 : s0 < nRegSorts + c.sortNames.length) {r x : EVar}
    {prem F φ ens : P} {ys : List (EVar × P)}
    (hfree : (chain ys (sExists x (trSort tbl (srtOf c s0)) φ)).isFreeEvar x = false) :
    (∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, TieFRSig.SigFacts (c.withHooks H) I →
      ((I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0))
          (chain ys (sExists x (trSort tbl (srtOf c s0)) φ))) ens) ↔
        (I ⊧ᴵ eqn c a tbl S0 r prem F (chain ys (sExists x (trSort tbl (srtOf c s0)) φ)) ens))) ∧
    ((Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0))
          (chain ys (sExists x (trSort tbl (srtOf c s0)) φ))) ens) ↔
      (Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (chain ys (sExists x (trSort tbl (srtOf c s0)) φ)) ens)) := by
  have h : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, TieFRSig.SigFacts (c.withHooks H) I →
      ((I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0))
          (chain ys (sExists x (trSort tbl (srtOf c s0)) φ))) ens) ↔
        (I ⊧ᴵ eqn c a tbl S0 r prem F (chain ys (sExists x (trSort tbl (srtOf c s0)) φ)) ens)) := by
    intro M _ I Fs
    obtain ⟨τ, hs⟩ := sortAt_sig Fs hs0 tbl
    have hs' : SortAt I (trSort tbl (srtOf c s0)) τ := hs
    exact TieExHoistB.eqnPat_congr fun e m => by
      rw [interp_sAnd, interp_sAnd, innermost_body Fs.defOK hs' hfree]
  exact ⟨h, entails_iff_everyH hcore H h⟩

/-- **existsBindsNothing, a binder no argument's sort leaves empty, for every H**: where an
argument pattern holds a variable y of the binder's sort s (its guard `y ∈ ⟦s⟧` is one of the
sentence's), the equation with right side `∃x:s. B`, x not free in B, and the one with right side
B hold in the same interpretations with the signature's facts, and `Γ (c.withHooks H)` entails
either where it entails the other. -/
theorem unheld_everyH {c : Semantics} (hcore : c.coreOK = true) (H : HookParams) (a : Kore.Axiom)
    (tbl : VarTable) {S0 s0 : Srt} (hS0 : S0 < nRegSorts + c.sortNames.length)
    (hs0 : s0 < nRegSorts + c.sortNames.length) {r x y : EVar} {prem F B ens : P}
    (hr : sortGuard r ∈ guardsOf a) (hy : (y ∈∈ inhOf (trSort tbl (srtOf c s0))) ∈ guardsOf a)
    (hB : B.isFreeEvar x = false) :
    (∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, TieFRSig.SigFacts (c.withHooks H) I →
      ((I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0)) B) ens) ↔
        (I ⊧ᴵ eqn c a tbl S0 r prem F B ens))) ∧
    ((Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0)) B) ens) ↔
      (Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F B ens)) := by
  have h : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, TieFRSig.SigFacts (c.withHooks H) I →
      ((I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0)) B) ens) ↔
        (I ⊧ᴵ eqn c a tbl S0 r prem F B ens)) := by
    intro M _ I Fs
    obtain ⟨σ, hS⟩ := sortAt_sig Fs hS0 tbl
    obtain ⟨τ, hs⟩ := sortAt_sig Fs hs0 tbl
    exact eqnPat_of_body Fs.defOK Fs.ceilDef hS hr (guardsOf_pred Fs.defOK a) fun _ _ hat _ _ =>
      vac_body Fs.defOK hs hB (var_in Fs.defOK hs hy hat)
  exact ⟨h, entails_iff_everyH hcore H h⟩

/-- **existsBindsNothing, a binder kept with `⌈x⌉`, for every H**: the equation with right side
`∃x:s. B` and the one with right side `∃x:s. (B ∧ ⌈x⌉{s,S})`, S the equation's sort, hold in the
same interpretations with the signature's facts, at every sort s of the definition, and
`Γ (c.withHooks H)` entails either where it entails the other. -/
theorem kept_everyH {c : Semantics} (hcore : c.coreOK = true) (H : HookParams) (a : Kore.Axiom)
    (tbl : VarTable) {S0 s0 : Srt} (hS0 : S0 < nRegSorts + c.sortNames.length)
    (hs0 : s0 < nRegSorts + c.sortNames.length) {r x : EVar} {prem F B ens : P}
    (hr : sortGuard r ∈ guardsOf a) :
    (∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, TieFRSig.SigFacts (c.withHooks H) I →
      ((I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0)) B) ens) ↔
        (I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0))
          (sAnd B (sCeil (trSort tbl (srtOf c s0)) (trSort tbl (srtOf c S0)) (.evar x)))) ens))) ∧
    ((Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0)) B) ens) ↔
      (Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0))
          (sAnd B (sCeil (trSort tbl (srtOf c s0)) (trSort tbl (srtOf c S0)) (.evar x)))) ens)) := by
  have h : ∀ {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}, TieFRSig.SigFacts (c.withHooks H) I →
      ((I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0)) B) ens) ↔
        (I ⊧ᴵ eqn c a tbl S0 r prem F (sExists x (trSort tbl (srtOf c s0))
          (sAnd B (sCeil (trSort tbl (srtOf c s0)) (trSort tbl (srtOf c S0)) (.evar x)))) ens)) := by
    intro M _ I Fs
    obtain ⟨σ, hS⟩ := sortAt_sig Fs hS0 tbl
    obtain ⟨τ, hs⟩ := sortAt_sig Fs hs0 tbl
    exact eqnPat_of_body Fs.defOK Fs.ceilDef hS hr (guardsOf_pred Fs.defOK a) fun _ _ _ _ hm =>
      kept_body Fs.defOK Fs.ceilDef hs hS hm
  exact ⟨h, entails_iff_everyH hcore H h⟩

/-- **The point is reached: a binder dropped where no argument holds its sort**, for every H: in
an interpretation with the signature's facts of `c.withHooks H` where the binder's sort s has no
element, the text's right side `∃x:s. B` holds nothing, whatever B holds, so the text's equation
states the function's application empty there; the right side B, the binder dropped as a rule's
`existsDropped` drops it, holds what B holds. -/
theorem empty_everyH {c : Semantics} (H : HookParams) (tbl : VarTable) {s0 : Srt} {x : EVar} {B : P} {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (Fs : TieFRSig.SigFacts (c.withHooks H) I) {τ : M}
    (hτ : SortAt I (trSort tbl (srtOf c s0)) τ) (hempty : ∀ b, ¬ Inh I τ b) (e : Valuation M) (m : M) :
    ¬ (sExists x (trSort tbl (srtOf c s0)) B).interpret I e m :=
  empty_body Fs.defOK hτ hempty

/-- **existentialClause, an `\exists` right side, for every H**: Γ's item j of the clause, whose
right side is `∃x:s. t ∧ (⊤_S ∧ ψ)` (the clause's right side t and its predicate ψ under the
binder, S the equation's sort), is a consequence of the text's sentence, the right side
`∃x:s. t ∧ ψ`, with definedness and `ΓSig (c.withHooks H)`, and `Γ (c.withHooks H)` entails the
text's sentence. -/
theorem exists_everyH {c : Semantics} (hcore : c.coreOK = true) (H : HookParams) (a : Kore.Axiom)
    (tbl : VarTable) {S0 : Srt} (hS0 : S0 < nRegSorts + c.sortNames.length) {j : Nat} {r x : EVar}
    {s prem F t ψ ens : P} (hr : sortGuard r ∈ guardsOf a)
    (hitem : (TiePair.gammaPats c)[j]? =
      some (eqn c a tbl S0 r prem F (sExists x s (sAnd t (sAnd (sTop (trSort tbl (srtOf c S0))) ψ))) ens)) :
    (∀ it, (fnItems (c.withHooks H))[j]? = some it →
      (TiePair.Texts [eqn c a tbl S0 r prem F (sExists x s (sAnd t ψ)) ens] ∪ ΓSig (c.withHooks H)) ⊧ it.pat) ∧
    (Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (sExists x s (sAnd t ψ)) ens) :=
  tie_of_iff ((Semantics.coreOK_withHooks c H).trans hcore) (by rw [TiePair.gammaPats_withHooks]; exact hitem)
    fun Fs _ => by
      obtain ⟨σ, hS⟩ := sortAt_sig Fs hS0 tbl
      exact eqnPat_of_body Fs.defOK Fs.ceilDef hS hr (guardsOf_pred Fs.defOK a) fun _ _ _ _ hb =>
        ensTop_ex_body Fs.defOK hS hb

/-- **existentialClause, a conjunction of terms, for every H**: Γ's item j, whose right side is
`∃z:S. z ∧ (⊤_S ∧ (z ∈ t ∧ z ∈ u))` (the conjunction's position a variable with its memberships),
and the text's sentence, with right side `t ∧ u`, z free in neither, entail each other as
`exists_everyH` states. -/
theorem andTerms_everyH {c : Semantics} (hcore : c.coreOK = true) (H : HookParams) (a : Kore.Axiom)
    (tbl : VarTable) {S0 : Srt} (hS0 : S0 < nRegSorts + c.sortNames.length) {j : Nat} {r z : EVar}
    {prem F t u ens : P} (hr : sortGuard r ∈ guardsOf a) (ht : t.isFreeEvar z = false)
    (hu : u.isFreeEvar z = false)
    (hitem : (TiePair.gammaPats c)[j]? =
      some (eqn c a tbl S0 r prem F (sExists z (trSort tbl (srtOf c S0)) (sAnd (.evar z)
        (sAnd (sTop (trSort tbl (srtOf c S0))) (sAnd (sIn (trSort tbl (srtOf c S0)) (trSort tbl (srtOf c S0)) (.evar z) t)
          (sIn (trSort tbl (srtOf c S0)) (trSort tbl (srtOf c S0)) (.evar z) u))))) ens)) :
    (∀ it, (fnItems (c.withHooks H))[j]? = some it →
      (TiePair.Texts [eqn c a tbl S0 r prem F (sAnd t u) ens] ∪ ΓSig (c.withHooks H)) ⊧ it.pat) ∧
    (Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (sAnd t u) ens) :=
  tie_of_iff ((Semantics.coreOK_withHooks c H).trans hcore) (by rw [TiePair.gammaPats_withHooks]; exact hitem)
    fun Fs _ => by
      obtain ⟨σ, hS⟩ := sortAt_sig Fs hS0 tbl
      exact eqnPat_of_body Fs.defOK Fs.ceilDef hS hr (guardsOf_pred Fs.defOK a) fun _ _ _ _ hb =>
        cutAnd_body Fs.defOK Fs.ceilDef hS ht hu hb

/-- **existentialClause, a disjunction of terms, for every H**: Γ's item j, whose right side is
`∃z:S. z ∧ (⊤_S ∧ (z ∈ t ∨ z ∈ u))`, and the text's sentence, with right side `t ∨ u`, z free in
neither, entail each other as `exists_everyH` states. -/
theorem orTerms_everyH {c : Semantics} (hcore : c.coreOK = true) (H : HookParams) (a : Kore.Axiom)
    (tbl : VarTable) {S0 : Srt} (hS0 : S0 < nRegSorts + c.sortNames.length) {j : Nat} {r z : EVar}
    {prem F t u ens : P} (hr : sortGuard r ∈ guardsOf a) (ht : t.isFreeEvar z = false)
    (hu : u.isFreeEvar z = false)
    (hitem : (TiePair.gammaPats c)[j]? =
      some (eqn c a tbl S0 r prem F (sExists z (trSort tbl (srtOf c S0)) (sAnd (.evar z)
        (sAnd (sTop (trSort tbl (srtOf c S0))) (sOr (trSort tbl (srtOf c S0))
          (sIn (trSort tbl (srtOf c S0)) (trSort tbl (srtOf c S0)) (.evar z) t)
          (sIn (trSort tbl (srtOf c S0)) (trSort tbl (srtOf c S0)) (.evar z) u))))) ens)) :
    (∀ it, (fnItems (c.withHooks H))[j]? = some it →
      (TiePair.Texts [eqn c a tbl S0 r prem F (sOr (trSort tbl (srtOf c S0)) t u) ens] ∪ ΓSig (c.withHooks H)) ⊧ it.pat) ∧
    (Γ (c.withHooks H) ⊧ eqn c a tbl S0 r prem F (sOr (trSort tbl (srtOf c S0)) t u) ens) :=
  tie_of_iff ((Semantics.coreOK_withHooks c H).trans hcore) (by rw [TiePair.gammaPats_withHooks]; exact hitem)
    fun Fs _ => by
      obtain ⟨σ, hS⟩ := sortAt_sig Fs hS0 tbl
      exact eqnPat_of_body Fs.defOK Fs.ceilDef hS hr (guardsOf_pred Fs.defOK a) fun _ _ _ _ hb =>
        cutOr_body Fs.defOK Fs.ceilDef hS ht hu hb

end CeGuard

end KCore.Guards

#print axioms KCore.Guards.g0_refuted
#print axioms KCore.Guards.eval_noValue_of_ens_fails
#print axioms KCore.Guards.Ens.half_neg4_gamma
#print axioms KCore.Guards.eval_noValue_of_exs_none
#print axioms KCore.Guards.G1Ex.g1x_noValue_everyH
#print axioms KCore.Guards.G1Ex.g1x_reached_everyH
#print axioms KCore.Guards.EnsOwise.half_neg4_gamma
#print axioms KCore.Guards.Proj.projInt_dotk_open
#print axioms KCore.Guards.ProjK.projInt_none_off
#print axioms KCore.Guards.ProjK.projInt_off_gamma
#print axioms KCore.Guards.ProjK.inverse_holds
#print axioms KCore.Guards.total_of_restTotal
#print axioms KCore.Guards.fnRest_nil_eq_paramVal
#print axioms KCore.Guards.setIdem_bot
#print axioms KCore.Guards.fnRest_nil_eq_paramVal_everyH
#print axioms KCore.Guards.fnRest_eq_hooks
#print axioms KCore.Guards.paramVal_eq_hooks
#print axioms KCore.Guards.rest_undetermined
#print axioms KCore.Guards.RestOpen.F0_undetermined
#print axioms KCore.Guards.setIdem_gamma
#print axioms KCore.Guards.setIdem_everyH
#print axioms KCore.Guards.setIdem_reached
#print axioms KCore.Guards.ruleRightDefined_weaker
#print axioms KCore.Guards.existsDropped_weaker
#print axioms KCore.Guards.existsDropped_empty
#print axioms KCore.Guards.inertCons_everyH
#print axioms KCore.Guards.inertNoJunk_everyH
#print axioms KCore.Guards.inertListLaw_everyH
#print axioms KCore.Guards.inertIteFunctional_everyH
#print axioms KCore.Guards.inertVacuousLeft_everyH
#print axioms KCore.Guards.inertVacuousLeftAtBool_everyH
#print axioms KCore.Guards.DevOr.or_steps
#print axioms KCore.Guards.DevOr.or_one_stuck
#print axioms KCore.Guards.DevTop.top_steps
#print axioms KCore.Guards.DevTop.top_unread_stuck
#print axioms KCore.Guards.DevEx.ex_steps
#print axioms KCore.Guards.DevEx.ex_unread_stuck
#print axioms KCore.Guards.ruleRightDefined_weaker_all
#print axioms KCore.Guards.ruleRightDefined_everyH
#print axioms KCore.Guards.textRuleKAll_top
#print axioms KCore.Guards.DevAndWeak.andWeak_steps
#print axioms KCore.Guards.DevAndWeak.andWeak_first_steps
#print axioms KCore.Guards.DevAndCut.andCut_steps
#print axioms KCore.Guards.DevAndCut.andCut_first_steps
#print axioms KCore.Guards.DevConnNot.not_steps
#print axioms KCore.Guards.DevConnNot.not_dropped_steps
#print axioms KCore.Guards.DevConnOr.or_steps
#print axioms KCore.Guards.DevLhsAnd.lhsAnd_steps
#print axioms KCore.Guards.DevLhsAnd.lhsAnd_term_steps
#print axioms KCore.Guards.DevLhsAndVar.lhsAndVar_steps
#print axioms KCore.Guards.DevExDrop.drop_steps
#print axioms KCore.Guards.DevExDrop.drop_only
#print axioms KCore.Guards.DevExApart.apart_steps
#print axioms KCore.Guards.DevExApart.captured_not_seven
#print axioms KCore.Guards.DevAlias.alias_steps
#print axioms KCore.Guards.DevCeil.ceil_steps
#print axioms KCore.Guards.DevCeil.ceil_defined_steps
#print axioms KCore.Guards.DevAndBool.and_steps
#print axioms KCore.Guards.DevAndBool.and_first_steps
#print axioms KCore.Guards.DevReqOr.reqOr_steps
#print axioms KCore.Guards.DevReqOr.reqOr_orBool_stuck
#print axioms KCore.Guards.DevAndEns.andEns_values
#print axioms KCore.Guards.DevAndEns.andEns_asRequires_H7
#print axioms KCore.Guards.DevBot.bot_values
#print axioms KCore.Guards.DevBot.bot_unread_value
#print axioms KCore.Guards.DevOrBot.orBot_value
#print axioms KCore.Guards.DevOrBot.orBot_unread_H7
#print axioms KCore.Guards.DevOrCases.orCases_everyH
#print axioms KCore.Guards.DevOrCases.orCases_values
#print axioms KCore.Guards.DevOrCases.orCases_first_none
#print axioms KCore.Guards.DevExCases.exCases_everyH
#print axioms KCore.Guards.DevExCases.exCases_values
#print axioms KCore.Guards.DevExCases.exCases_first_Ht
#print axioms KCore.Guards.DevAndApp.andApp_steps
#print axioms KCore.Guards.DevAndApp.andApp_first_steps
#print axioms KCore.Guards.DevSetVar.sv_values
#print axioms KCore.Guards.DevSetVar.sv_diagonal_two
#print axioms KCore.Guards.DevSetVar.ow_values
#print axioms KCore.Guards.DevSetVar.ow_text_both
#print axioms KCore.Guards.DevRefl.conf_value
#print axioms KCore.Guards.DevRefl.go_step_Hk
#print axioms KCore.Guards.DevKey.key_steps
#print axioms KCore.Guards.DevKey.look2_Hk
#print axioms KCore.Guards.DevPrio.prio_gamma_of_text
#print axioms KCore.Guards.DevOwise.owise_values
#print axioms KCore.Guards.DevOwise.owise_unread_H9
#print axioms KCore.Guards.CeGuard.innermost_everyH
#print axioms KCore.Guards.CeGuard.unheld_everyH
#print axioms KCore.Guards.CeGuard.kept_everyH
#print axioms KCore.Guards.CeGuard.empty_everyH
#print axioms KCore.Guards.CeGuard.exists_everyH
#print axioms KCore.Guards.CeGuard.andTerms_everyH
#print axioms KCore.Guards.CeGuard.orTerms_everyH

/-! ## The pieces of Γ that no sentence states (DONE-0 C14 part 2, "more, with its note")

`GammaFamily` has one constructor per piece of `Faithful.Γ`'s seven parts, of `Γcl` and of `Γstep`,
as their definitions write them: the items of the lists (`sigItems` by kind and by registry or own
name, `consItemsK`, `fnItems`, `ruleItems`), `dvArityAll`, each disjunct of `ΓDomains` (the
distinctness split at the six literal sorts and the rest of `distinctSorts`) and of `ΓFallback`,
`ΓColls`, `Γcl` and `Γstep`. `families_cover` splits `Γc` and `Γstep` into those pieces, so a part
of `Γ`, a disjunct of `ΓSig`, `ΓDomains` or `ΓFallback`, an item kind of `sigItems` or a list of
`distinctSorts` added without a piece fails this file (an item added inside `consItemsK`,
`fnItems`, `ruleItems` or `collAxioms` falls in that list's piece);
`families_sound` says the pieces hold nothing else. The table `gammaFamily` gives each piece its
note and its guard. -/

namespace KCore.Guards.Fam

open KCore ML Faithful

/-- The pieces of `Faithful.Γ`, `Γcl` and `Γstep`, read from their definitions. -/
inductive GammaFamily where
  | sigEncoding | sigOwn | sigRegistry | sigNext | sigDv
  | consItems
  | domHookGraph | domParamGraph | domValElem | domDistinctLit | domDistinctLib | domCollNoJunk
  | collAxioms
  | fallbackSilent | fallbackRest
  | fnEquations | ruleAxioms
  | boolClosed | stepClosure
  deriving Repr, DecidableEq

/-- The six sorts `distinctSorts` lists first, whose values are their literals. -/
def litDistinctSorts : List Srt := [Srt.int, Srt.bool, Srt.kconfigVar, Srt.float, Srt.string, Srt.bytes]

/-- The premises of each piece, each written as the definition of its part writes it. -/
def GammaFamily.holds : GammaFamily → Semantics → Premises KoreAML.Sym
  | .sigEncoding, _ => fun φ => φ = KoreAML.definednessItem.pat ∨ φ = KoreAML.ceilArityItem.pat ∨
      φ = KoreAML.ceilDefItem.pat ∨ ∃ x : EVar, φ = @definedness KoreAML.Sym _ x
  | .sigOwn, c => fun φ =>
      (∃ s ∈ kernelSorts c, nRegSorts ≤ s ∧ φ = (KoreAML.sortConstantItem (sortDeclOf c s)).pat) ∨
      (∃ k ∈ kernelSyms c, nRegSyms ≤ k.name ∧ φ = (symArityItem c k).pat)
  | .sigRegistry, c => fun φ =>
      (∃ s ∈ kernelSorts c, s < nRegSorts ∧ φ = (KoreAML.sortConstantItem (sortDeclOf c s)).pat) ∨
      (∃ k ∈ kernelSyms c, k.name < nRegSyms ∧ φ = (symArityItem c k).pat)
  | .sigNext, c => fun φ => φ = (KoreAML.nextArityItem [] (srtOf c topCellSort)).pat
  | .sigDv, _ => KoreAML.dvArityAll
  | .consItems, c => fun φ => ∃ it ∈ consItemsK c, it.pat = φ
  | .domHookGraph, c => fun φ => ∃ (k : CtorSig) (vs : List GroundTerm) (r : Option GroundTerm),
      k ∈ hookSigs ∧ c.sortsOf vs = some k.args ∧ hook k.name vs = some r ∧
      (r = none → silent k.name vs = false) ∧
      φ = (KoreAML.den (symApp c k.name (GroundTerm.koreList c vs)) ≡ (match r with
        | some v => den c v
        | none => ⊥))
  | .domParamGraph, c => fun φ => ∃ (k : ParamSig) (vs : List GroundTerm),
      k ∈ c.params ∧ c.sortsOf vs = some k.sig.args ∧
      φ = (KoreAML.den (symApp c k.sig.name (GroundTerm.koreList c vs)) ≡
        (match c.paramVal k.sig.name vs with
          | some v => den c v
          | none => ⊥))
  | .domValElem, c => fun φ => ∃ (v : GroundTerm) (s : Srt), c.sortOf v = some s ∧
      φ = KoreAML.sExists ⟨1⟩ (sortP (c.sortName s)) (den c v ≡ .evar ⟨1⟩)
  | .domDistinctLit, c => fun φ => ∃ (v w : GroundTerm) (s : Srt),
      s ∈ litDistinctSorts ∧ c.sortOf v = some s ∧ c.sortOf w = some s ∧ GroundTerm.cmp v w ≠ .eq ∧
      φ = ∼(den c v ⋀ den c w)
  | .domDistinctLib, c => fun φ => ∃ (v w : GroundTerm) (s : Srt),
      s ∈ c.lib.tokenSorts ++ c.lib.byteSorts ++ c.allColls.map (·.sort) ++ c.lib.carriers.map (·.1) ∧
      c.sortOf v = some s ∧ c.sortOf w = some s ∧ GroundTerm.cmp v w ≠ .eq ∧
      φ = ∼(den c v ⋀ den c w)
  | .domCollNoJunk, c => fun φ => ∃ k ∈ c.allColls, φ = collNoJunk c k
  | .collAxioms, c => ΓColls c
  | .fallbackSilent, c => fun φ => ∃ (k : CtorSig) (vs : List GroundTerm),
      k ∈ hookSigs ∧ c.sortsOf vs = some k.args ∧ hook k.name vs = some none ∧ silent k.name vs = true ∧
      φ = (KoreAML.den (symApp c k.name (GroundTerm.koreList c vs)) ≡ (match c.fallback k.name vs with
        | some v => den c v
        | none => ⊥))
  | .fallbackRest, c => fun φ => ∃ (fn : Fn) (vs : List GroundTerm),
      fn ∈ c.allFns ∧ c.sortsOf vs = some fn.args ∧ (∀ cl ∈ fn.clauses, Fails c vs cl) ∧
      ∃ it ∈ fallbackItems c fn vs, it.pat = φ
  | .fnEquations, c => fun φ => ∃ it ∈ fnItems c, it.pat = φ
  | .ruleAxioms, c => fun φ => ∃ it ∈ ruleItems c, it.pat = φ
  | .boolClosed, c => Γcl c
  | .stepClosure, c => Γstep c

/-- A sort of the library's lists of `distinctSorts` is a sort of `distinctSorts`. -/
theorem distinct_lib_mem {c : Semantics} {s : Srt}
    (h : s ∈ c.lib.tokenSorts ++ c.lib.byteSorts ++ c.allColls.map (·.sort) ++ c.lib.carriers.map (·.1)) :
    s ∈ distinctSorts c := by
  show s ∈ litDistinctSorts ++ c.lib.tokenSorts ++ c.lib.byteSorts ++ c.allColls.map (·.sort) ++
    c.lib.carriers.map (·.1)
  rcases List.mem_append.mp h with h3 | hK
  · rcases List.mem_append.mp h3 with h2 | hC
    · rcases List.mem_append.mp h2 with hT | hB
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hT)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB))
    · exact List.mem_append_left _ (List.mem_append_right _ hC)
  · exact List.mem_append_right _ hK

/-- **Every premise of the theory and of the step's closure is a premise of one of the pieces.**
The proof splits `Γc` and `Γstep` into the parts and the disjuncts of their definitions, the items of
`sigItems` by kind and `distinctSorts` by list, so any of those added without a piece fails it. -/
theorem families_cover (c : Semantics) (φ : KoreAML.P) (h : Γc c φ ∨ Γstep c φ) :
    ∃ f : GammaFamily, f.holds c φ := by
  rcases h with (((((((hφ | hφ) | hφ) | hφ) | hφ) | hφ) | hφ) | hφ) | hφ
  · rcases hφ with (⟨it, hit, rfl⟩ | ⟨x, rfl⟩) | ⟨lit, rfl⟩
    · simp only [sigItems, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hit
      rcases hit with ((rfl | ⟨s, hs, rfl⟩) | ⟨k, hk, rfl⟩) | rfl | rfl | rfl
      · exact ⟨.sigEncoding, Or.inl rfl⟩
      · by_cases hr : s < nRegSorts
        · exact ⟨.sigRegistry, Or.inl ⟨s, hs, hr, rfl⟩⟩
        · exact ⟨.sigOwn, Or.inl ⟨s, hs, Nat.le_of_not_lt hr, rfl⟩⟩
      · by_cases hr : k.name < nRegSyms
        · exact ⟨.sigRegistry, Or.inr ⟨k, hk, hr, rfl⟩⟩
        · exact ⟨.sigOwn, Or.inr ⟨k, hk, Nat.le_of_not_lt hr, rfl⟩⟩
      · exact ⟨.sigEncoding, Or.inr (Or.inl rfl)⟩
      · exact ⟨.sigEncoding, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨.sigNext, rfl⟩
    · exact ⟨.sigEncoding, Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))⟩
    · exact ⟨.sigDv, ⟨lit, rfl⟩⟩
  · rcases hφ with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨.consItems, it, hit, rfl⟩
    · exact ⟨.sigEncoding, Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))⟩
  · rcases hφ with hd | hd | hd | ⟨v, w, s, hs, hd⟩ | hd
    · exact ⟨.domHookGraph, hd⟩
    · exact ⟨.domParamGraph, hd⟩
    · exact ⟨.domValElem, hd⟩
    · have hs' : s ∈ litDistinctSorts ++ c.lib.tokenSorts ++ c.lib.byteSorts ++ c.allColls.map (·.sort) ++
          c.lib.carriers.map (·.1) := List.contains_iff_mem.mp hs
      rcases List.mem_append.mp hs' with h4 | hK
      · rcases List.mem_append.mp h4 with h3 | hC
        · rcases List.mem_append.mp h3 with h2 | hB
          · rcases List.mem_append.mp h2 with hL | hT
            · exact ⟨.domDistinctLit, v, w, s, hL, hd⟩
            · exact ⟨.domDistinctLib, v, w, s,
                List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hT)), hd⟩
          · exact ⟨.domDistinctLib, v, w, s,
              List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB)), hd⟩
        · exact ⟨.domDistinctLib, v, w, s, List.mem_append_left _ (List.mem_append_right _ hC), hd⟩
      · exact ⟨.domDistinctLib, v, w, s, List.mem_append_right _ hK, hd⟩
    · exact ⟨.domCollNoJunk, hd⟩
  · exact ⟨.collAxioms, hφ⟩
  · rcases hφ with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨.fnEquations, it, hit, rfl⟩
    · exact ⟨.sigEncoding, Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))⟩
  · rcases hφ with ⟨it, hit, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨.ruleAxioms, it, hit, rfl⟩
    · exact ⟨.sigEncoding, Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))⟩
  · rcases hφ with hd | hd
    · exact ⟨.fallbackSilent, hd⟩
    · exact ⟨.fallbackRest, hd⟩
  · exact ⟨.boolClosed, hφ⟩
  · exact ⟨.stepClosure, hφ⟩

/-- **Every premise of a piece is a premise of the theory or of the step's closure**: the pieces
add nothing to `Γc` and `Γstep`. -/
theorem families_sound (c : Semantics) (f : GammaFamily) (φ : KoreAML.P) (h : f.holds c φ) :
    Γc c φ ∨ Γstep c φ := by
  have sig : ∀ {it}, it ∈ sigItems c → it.pat = φ → Γc c φ ∨ Γstep c φ := by
    intro it hit he
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨it, hit, he⟩)))))))))
  cases f with
  | sigEncoding =>
    rcases h with rfl | rfl | rfl | ⟨x, rfl⟩
    · exact sig (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))) rfl
    · exact sig (List.mem_append_right _ (List.mem_cons_self ..)) rfl
    · exact sig (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩)))))))))
  | sigOwn =>
    rcases h with ⟨s, hs, -, rfl⟩ | ⟨k, hk, -, rfl⟩
    · exact sig (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))) rfl
    · exact sig (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))) rfl
  | sigRegistry =>
    rcases h with ⟨s, hs, -, rfl⟩ | ⟨k, hk, -, rfl⟩
    · exact sig (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))) rfl
    · exact sig (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))) rfl
  | sigNext => exact sig (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) h.symm
  | sigDv => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
  | consItems => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))))))
  | domHookGraph => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h)))))))
  | domParamGraph => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))))))
  | domValElem => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  | domDistinctLit =>
    obtain ⟨v, w, s, hs, hd⟩ := h
    have hm : (distinctSorts c).contains s = true :=
      List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hs))))
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨v, w, s, hm, hd⟩))))))))))
  | domDistinctLib =>
    obtain ⟨v, w, s, hs, hd⟩ := h
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨v, w, s, List.contains_iff_mem.mpr (distinct_lib_mem hs), hd⟩))))))))))
  | domCollNoJunk => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))
  | collAxioms => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  | fallbackSilent => exact Or.inl (Or.inl (Or.inr (Or.inl h)))
  | fallbackRest => exact Or.inl (Or.inl (Or.inr (Or.inr h)))
  | fnEquations => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h)))))
  | ruleAxioms => exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))
  | boolClosed => exact Or.inl (Or.inr h)
  | stepClosure => exact Or.inr h


/-! ## Guards of the pieces -/

open Faithful.Model in
/-- **The value model satisfies each piece, for every H**: the pieces of `ΓSig`, `ΓCons`,
`ΓDomains`, `ΓColls`, `ΓFallback` and `Γcl` hold in the intended interpretation of
`c.withHooks H` (its elements the values, each symbol its graph on them), for every semantics with
`coreOK` and every H meeting `FnHyp`, the constructors' law items where the interpretation meets
the laws (`OpenLaws`). The function equations, the rule axioms and the step's closure are left out:
they are stated per sentence (the first two) or beside Γ. -/
theorem family_model_everyH (c : Semantics) (H : HookParams) (hok : c.coreOK = true)
    (hf : FnHyp (c.withHooks H)) (f : GammaFamily) (hl : f = .consItems → OpenLaws (c.withHooks H))
    (hfe : f ≠ .fnEquations) (hre : f ≠ .ruleAxioms) (hst : f ≠ .stepClosure) :
    stdI (c.withHooks H) ⊧ᴵP f.holds (c.withHooks H) := by
  have h : HypModelCore (c.withHooks H) := hypModel_of_fnHyp ((Semantics.coreOK_withHooks c H).trans hok) hf
  have hsig := satSigGoal h
  have hdom := satDomainsGoal h
  cases f with
  | sigEncoding =>
    intro φ hφ
    rcases hφ with rfl | rfl | rfl | ⟨x, rfl⟩
    · exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_self ..))), rfl⟩))
    · exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩))
    · exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩))
    · exact hsig _ (Or.inl (Or.inr ⟨x, rfl⟩))
  | sigOwn =>
    rintro φ (⟨s, hs, -, rfl⟩ | ⟨k, hk, -, rfl⟩)
    · exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨s, hs, rfl⟩))), rfl⟩))
    · exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k, hk, rfl⟩)), rfl⟩))
  | sigRegistry =>
    rintro φ (⟨s, hs, -, rfl⟩ | ⟨k, hk, -, rfl⟩)
    · exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨s, hs, rfl⟩))), rfl⟩))
    · exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k, hk, rfl⟩)), rfl⟩))
  | sigNext =>
    intro φ hφ
    exact hsig _ (Or.inl (Or.inl ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))), hφ.symm⟩))
  | sigDv => exact fun φ hφ => hsig φ (Or.inr hφ)
  | consItems => exact fun φ hφ => satConsGoal h (hl rfl) φ (Or.inl hφ)
  | domHookGraph => exact fun φ hφ => hdom φ (Or.inl hφ)
  | domParamGraph => exact fun φ hφ => hdom φ (Or.inr (Or.inl hφ))
  | domValElem => exact fun φ hφ => hdom φ (Or.inr (Or.inr (Or.inl hφ)))
  | domDistinctLit =>
    rintro φ ⟨v, w, s, hs, hd⟩
    exact hdom φ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, w, s, List.contains_iff_mem.mpr (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs)))), hd⟩))))
  | domDistinctLib =>
    rintro φ ⟨v, w, s, hs, hd⟩
    exact hdom φ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, w, s, List.contains_iff_mem.mpr (distinct_lib_mem hs), hd⟩))))
  | domCollNoJunk => exact fun φ hφ => hdom φ (Or.inr (Or.inr (Or.inr (Or.inr hφ))))
  | collAxioms => exact satCollsGoal h
  | fallbackSilent => exact fun φ hφ => satFallbackGoal h φ (Or.inl hφ)
  | fallbackRest => exact fun φ hφ => satFallbackGoal h φ (Or.inr hφ)
  | fnEquations => exact absurd rfl hfe
  | ruleAxioms => exact absurd rfl hre
  | boolClosed =>
    rintro φ ⟨-, hl', rfl⟩
    exact boolClosed_modelCl h hl'
  | stepClosure => exact absurd rfl hst

/-- **The registry family is conservative at the names a text does not declare, for every H**:
`registry_conservative` and `exact_own` at `c.withHooks H`, at the names the decided check
`detachedB` passes. -/
theorem registry_everyH (c : Semantics) (H : HookParams) (ss : List Srt) (ks : List Sym)
    (hok : c.coreOK = true) (hpre : c.clausesPreTop = true) (hf : FnHyp (c.withHooks H))
    (hd : detachedB (c.withHooks H) ss ks = true) :
    Detached (c.withHooks H) (DetachedB.names (c.withHooks H) ss ks) ∧
    RegistryConservative (c.withHooks H) (DetachedB.names (c.withHooks H) ss ks) ∧
    ExactOwn (c.withHooks H) (DetachedB.names (c.withHooks H) ss ks) :=
  have h := (Semantics.coreOK_withHooks c H).trans hok
  have hp := (Semantics.clausesPreTop_withHooks c H).trans hpre
  ⟨detached_of_decided _ ss ks h hd, registry_conservative _ ss ks h (fnModel_of_fnHyp h hf).1 hd, exact_own _ hp ss ks h hf hd⟩

/-- **A definition without rules has no step, for every H**: next's arity at the configuration
sort, which `ΓSig` states whether or not the text has a rule, speaks of no step there. -/
theorem nextless_everyH (c : Semantics) (H : HookParams) (hr : c.rules = []) (x y : Config (c.withHooks H)) :
    ¬ Step (c.withHooks H) x y := by
  rintro ⟨r, hm⟩
  have : r ∈ c.rules := hm
  rw [hr] at this
  exact absurd this List.not_mem_nil

/-- **The step's closure makes the successors of a model those of `Step`, for every H**:
`step_iff_model` at `c.withHooks H`. -/
theorem stepClosure_everyH (c : Semantics) (H : HookParams) (hpreTop : (c.withHooks H).clausesPreTop = true)
    (h : HypSoundCore (c.withHooks H))
    (hb : ∀ r ∈ (c.withHooks H).rules, binds r.vars.length (varOccs r.lhs) = true)
    (htop : ∀ r ∈ (c.withHooks H).rules, r.pre = .top ∧ r.post = .top)
    (hbc : ∀ fn ∈ (c.withHooks H).fns, ∀ cl ∈ fn.clauses, binds cl.vars.length (varOccsList cl.pats) = true)
    (x y : Config (c.withHooks H)) (hd : StepDecided (c.withHooks H) x.val)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP (Γ (c.withHooks H) ∪ Γstep (c.withHooks H))) :
    Step (c.withHooks H) x y ↔ ¬ (I ⊧ᴵ (den (c.withHooks H) x.val ⇒ ∼ KoreAML.sNext (den (c.withHooks H) y.val))) :=
  step_iff_model hpreTop h hb htop hbc x y hd hI

/-- At a silent point, `Γ (c.withHooks H)` holds the interpretation's value of the result sort. -/
theorem gamma_silent_everyH (c : Semantics) (H : HookParams) {k : CtorSig}
    (hks : lookupSig hookSigs k.name = some k) {vs : List GroundTerm}
    (hvs : (c.withHooks H).sortsOf vs = some k.args) (hh : hook k.name vs = some none) (hs : silent k.name vs = true) :
    Γ (c.withHooks H) (KoreAML.den (symApp (c.withHooks H) k.name (GroundTerm.koreList (c.withHooks H) vs)) ≡
      (match (c.withHooks H).fallback k.name vs with
      | some v => den (c.withHooks H) v
      | none => ⊥)) :=
  Or.inr (Or.inl ⟨k, vs, (lookupSig_spec hks).1, hvs, hh, hs, rfl⟩)

theorem fallback_none_fam (c : Semantics) (k : CtorSig) (vs : List GroundTerm) :
    (c.withHooks HookParams.none).fallback k.name vs = none := by
  unfold Semantics.fallback; split <;> rfl

/-- **Γ does not determine a silent point, over all H**: at a silent point of an interpreted
symbol, Γ entails for every H neither that the application has no value nor that it is `v`: under
`HookParams.none` it is ⊥ in every model, under an interpretation `Hv` whose value there is `v` it
is `v` in every model, and both theories have models (`sound_hyp`). -/
theorem silent_undetermined (c : Semantics) (hok : c.coreOK = true) (hr : ∀ k ∈ c.params, k.raw = false)
    {k : CtorSig} (hks : lookupSig hookSigs k.name = some k) {vs : List GroundTerm}
    (hvs : c.sortsOf vs = some k.args) (hh : hook k.name vs = some none) (hs : silent k.name vs = true)
    {v : GroundTerm} (hv : c.sortOf v = some k.result) {Hv : HookParams}
    (hHv : (c.withHooks Hv).fallback k.name vs = some v)
    (hfn₀ : FnHyp (c.withHooks HookParams.none)) (hfnv : FnHyp (c.withHooks Hv)) :
    ¬ (∀ H : HookParams, Γ (c.withHooks H) ⊧
      (KoreAML.den (symApp (c.withHooks H) k.name (GroundTerm.koreList (c.withHooks H) vs)) ≡ ⊥)) ∧
    ¬ (∀ H : HookParams, Γ (c.withHooks H) ⊧
      (KoreAML.den (symApp (c.withHooks H) k.name (GroundTerm.koreList (c.withHooks H) vs)) ≡
        den (c.withHooks H) v)) := by
  constructor
  · intro hall
    obtain ⟨M, _, I, hI⟩ := (sound_hyp (c.withHooks Hv) ((Semantics.coreOK_withHooks c _).trans hok) hfnv).1
    have hIΓ : I ⊧ᴵP Γ (c.withHooks Hv) := fun φ h => hI φ (Or.inl (Or.inl h))
    have hD := defOK hIΓ
    have hfb := hIΓ _ (gamma_silent_everyH c Hv hks (by rw [Semantics.sortsOf_withHooks c _ hr]; exact hvs) hh hs)
    rw [hHv] at hfb
    have hbot := hall Hv hIΓ
    obtain ⟨a, ha, -⟩ := den_single hIΓ (c := c.withHooks Hv)
      (by rw [Semantics.sortOf_withHooks c _ hr]; exact hv) KoreAML.val0
    have h1 := (KoreAML.interp_equal hD).mp (hfb KoreAML.val0 default) a
    have h2 := (KoreAML.interp_equal hD).mp (hbot KoreAML.val0 default) a
    exact absurd ((h2.mp (h1.mpr ((ha a).mpr rfl)))) (by simp [Pattern.interpret])
  · intro hall
    obtain ⟨M, _, I, hI⟩ := (sound_hyp (c.withHooks HookParams.none) ((Semantics.coreOK_withHooks c _).trans hok) hfn₀).1
    have hIΓ : I ⊧ᴵP Γ (c.withHooks HookParams.none) := fun φ h => hI φ (Or.inl (Or.inl h))
    have hD := defOK hIΓ
    have hfb := hIΓ _ (gamma_silent_everyH c HookParams.none hks (by rw [Semantics.sortsOf_withHooks c _ hr]; exact hvs) hh hs)
    rw [fallback_none_fam c k vs] at hfb
    have hval := hall HookParams.none hIΓ
    obtain ⟨a, ha, -⟩ := den_single hIΓ (c := c.withHooks HookParams.none)
      (by rw [Semantics.sortOf_withHooks c _ hr]; exact hv) KoreAML.val0
    have h1 := (KoreAML.interp_equal hD).mp (hfb KoreAML.val0 default) a
    have h2 := (KoreAML.interp_equal hD).mp (hval KoreAML.val0 default) a
    exact absurd (h1.mp (h2.mpr ((ha a).mpr rfl))) (by simp [Pattern.interpret])

/-- The translation of any text's declarations holds the three items of definedness of the piece
`sigEncoding`: they are the encoding's, read from no sentence. -/
theorem encoding_in_text (d : Kore.Definition) :
    KoreAML.definednessItem ∈ (KoreAML.Theory.ofDefinition d).signature ∧
    KoreAML.ceilArityItem ∈ (KoreAML.Theory.ofDefinition d).signature ∧
    KoreAML.ceilDefItem ∈ (KoreAML.Theory.ofDefinition d).signature := by
  unfold KoreAML.Theory.ofDefinition
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- The translation of a text's declarations holds next's arity at each sort of its rewrites, and
the arity of a domain value at each literal it writes. -/
theorem dv_in_text (d : Kore.Definition) (lit : String)
    (h : lit ∈ (d.axiomDecls.flatMap fun ad => KoreAML.dvLitsOf ad.ax.pattern).eraseDups) :
    KoreAML.dvArityItem lit ∈ (KoreAML.Theory.ofDefinition d).signature := by
  simp only [KoreAML.Theory.ofDefinition, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨lit, h, rfl⟩)

/-! ## Guards of the tie classes without a reading note -/

open LibEv in
/-- **Hooked functional, for every H**: the `functional` sentence of an interpreted symbol with a
value at every argument list of its sorts holds at values in every model of `Γ (c.withHooks H)`
(`LibEv.functional_ev` at `c.withHooks H`). -/
theorem hookedFunctional_everyH (c : Semantics) (H : HookParams) (h : c.coreOK = true)
    (hs : (c.withHooks H).shapesOK = true) {k : CtorSig} (hk : k ∈ hookSigs)
    (hkind : partialHooks.contains k.name = false ∨ (k.name ∈ totalSilentKeys ∧ (c.withHooks H).silentTotal) ∨
      (k.name ∈ floatLitTotal ∧ (c.withHooks H).floatShapeOK = true))
    (hr : funReg c.registryNames k = true) (ad : KoreAML.AxiomDecl) (hp : ad.ax.pattern = funPatR c.registryNames k)
    (hsv : ad.ax.sortVars = [KoreAML.Rv]) :
    EntailsAtValues (c.withHooks H) ad (KoreAML.trAxiom [] [] ad).pat :=
  functional_ev ((Semantics.coreOK_withHooks c H).trans h) hs hk hkind hr ad hp hsv

open LibEv in
/-- **Library, for every H**: a library equation whose sides have equal values wherever its
`requires` is true holds at values in every model of `Γ (c.withHooks H)` (`LibEv.Eqn.entailed`
at `c.withHooks H`). -/
theorem library_everyH (c : Semantics) (H : HookParams) (h : c.coreOK = true) (E : Eqn)
    (ht : E.typed (c.withHooks H) = true) (hE : E.Holds (c.withHooks H)) (ad : KoreAML.AxiomDecl)
    (hp : ad.ax.pattern = E.pattern (c.withHooks H)) (hsv : ad.ax.sortVars = [KoreAML.Rv])
    (hfv : ∀ i, i < E.vars.length → vkey (c.withHooks H) E.vars i ∈ KoreAML.freeOf [] ad.ax.pattern) :
    EntailsAtValues (c.withHooks H) ad (KoreAML.trAxiom [] [] ad).pat :=
  Eqn.entailed ((Semantics.coreOK_withHooks c H).trans h) E ht hE ad hp hsv hfv

open LibEv in
/-- **Set-variable lemma, for every H**: the definedness lemma `#Ceil(f(@I1, @I2)) => g(@I2, 0) ==
false`-shaped over set variables fails in every model of `Γ (c.withHooks H)` at a valuation sending
each set variable to a set of values, where `f(p, q)` has a value and `g(z, 0)` is `false`
(`LibEv.ceilInt_refuted_at` at `c.withHooks H`). -/
theorem setVarLemma_everyH (c : Semantics) (H : HookParams) (h : c.coreOK = true) (f g : Sym)
    (hr : (ceilIntEqn f g).regular c.registryNames = true) (ht : (ceilIntEqn f g).typed (c.withHooks H) = true) (p q z : Int)
    (hf : ∃ r, (c.withHooks H).hv f [int p, int q] = some r)
    (hg : (c.withHooks H).hv g [int z, int 0] = some (bool false)) (ad : KoreAML.AxiomDecl)
    (hp : ad.ax.pattern = (ceilIntEqn f g).patR c.registryNames) (hsv : ad.ax.sortVars = [KoreAML.Rv, Q0v])
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP Γ (c.withHooks H)) :
    ∃ e : Valuation M, AtValues (c.withHooks H) I e ad.ax ∧ SetVarsAtValues (c.withHooks H) I e ad.ax ∧
      ¬ (KoreAML.trAxiom [] [] ad).pat.interpret I e default :=
  ceilInt_refuted_at ((Semantics.coreOK_withHooks c H).trans h) f g hr ht p q z hf hg ad hp hsv hI

/-- **Function law, for every H**: where the interpretation `H` meets the obligations and, at
values, the laws the text writes for its functions (`FnLaws`), the value model of
`c.withHooks H` satisfies `Γc` with the step's closure and each law's sentence
(`consistent_with_laws` at `c.withHooks H`). -/
theorem fnLaws_everyH (c : Semantics) (H : HookParams) (h : c.coreOK = true) (hd : FnDet (c.withHooks H))
    (hs : FnSolves (c.withHooks H)) (hp : ClausePreDecided (c.withHooks H)) (hq : ClausePostDecided (c.withHooks H))
    (ho : OpenLaws (c.withHooks H)) {ls : List LawEq} (hl : FnLaws (c.withHooks H) ls)
    (hsort : ∀ l ∈ ls, lawSorted (c.withHooks H) l = true) :
    ∃ (M : Type) (_ : Inhabited M) (I : ML.Interpretation KoreAML.Sym M),
      (I ⊧ᴵP (Γc (c.withHooks H) ∪ Γstep (c.withHooks H))) ∧ ∀ l ∈ ls, I ⊧ᴵ lawPattern (c.withHooks H) l :=
  consistent_with_laws ((Semantics.coreOK_withHooks c H).trans h) hd hs hp hq ho hl hsort

end KCore.Guards.Fam

#print axioms KCore.Guards.Fam.families_cover
#print axioms KCore.Guards.Fam.families_sound
#print axioms KCore.Guards.Fam.family_model_everyH
#print axioms KCore.Guards.Fam.registry_everyH
#print axioms KCore.Guards.Fam.nextless_everyH
#print axioms KCore.Guards.Fam.stepClosure_everyH
#print axioms KCore.Guards.Fam.gamma_silent_everyH
#print axioms KCore.Guards.Fam.silent_undetermined
#print axioms KCore.Guards.Fam.encoding_in_text
#print axioms KCore.Guards.Fam.dv_in_text
#print axioms KCore.Guards.Fam.hookedFunctional_everyH
#print axioms KCore.Guards.Fam.library_everyH
#print axioms KCore.Guards.Fam.setVarLemma_everyH
#print axioms KCore.Guards.Fam.fnLaws_everyH

/-! ## The table of readings (DONE-0 C6)

One entry for every constructor of `Parse.ReadingNote`, `Parse.InertReason` and
`Parse.UnreadReason`: its guard theorem, its "point is reached" companion (an H, or a semantics, at
which the reading without its guard differs), the invariants it cites, or the reader test that
guards it where no value is at stake; otherwise `pending`, with the ticket that owes the entry and
what exists so far. A guarded entry that names no companion says why in its note: the ten of DONE-0
C6's amendment of 2026-11-21 (the eight guarded `InertReason` entries, `identityAlias`,
`existsDropped`). Each table is a `match` with no wildcard arm, so a constructor added to
`Parse.lean` without an entry fails this file ("missing cases"); `test/guards.sh` checks that no
wildcard arm is between the `table:begin` and `table:end` lines, checks each pointer into another
test file, and prints the pending entries.

A pointer to a declaration of this file or of the library is a name literal (``n``), resolved when
the file is elaborated: a guard renamed or deleted fails the file. The other test files are not
modules this file can import, so a pointer into one is the file and a text it holds (a theorem's
name, or the `#guard_msgs` of its verdict test), checked by `test/guards.sh`.

The four readings REVIEW-RN finding 7 found without a note each have a `ReadingNote` constructor
now (`unnoted` below lists them), so they are entries of the first table.
-/

namespace KCore.Guards.Table

open Lean KCore.Parse

/-- Where a guard, a companion or a reader test is. -/
inductive GuardRef where
  /-- A declaration of this file or of the library, by a name literal. -/
  | decl (n : Name)
  /-- Another test file (relative to the package root) and a text it holds. -/
  | test (file needle : String)

/-- How far an entry is. -/
inductive GuardStatus where
  /-- The guard, its companion and its invariant are named, and a guard is a declaration stated about
  `c.withHooks H` for every `H : HookParams` (C6's form; the `run_cmd` after the lists checks it). -/
  | guarded
  /-- No value is at stake: the reading decides which sentences are part of the definition, and the
  reader test that fixes its verdict is named. -/
  | readerTest
  /-- Not yet: the ticket that owes the entry. -/
  | pending (ticket : String)
  /-- A piece of `Γ` that the text's translation holds as well: each of its items is a sentence's
  translation, a consequence of one, or an item of the translation's own signature; the pointers
  are the theorems that say so (per text, or for every text). -/
  | stated

structure GuardEntry where
  status : GuardStatus
  guard : List GuardRef := []
  companion : List GuardRef := []
  invariant : List Name := []
  note : String

def GuardRef.show : GuardRef → String
  | .decl n => n.toString
  | .test f n => s!"{f}#{n}"

def GuardStatus.show : GuardStatus → String
  | .guarded => "guarded"
  | .readerTest => "reader-test"
  | .pending t => s!"pending {t}"
  | .stated => "stated"

def GuardEntry.line (ctor : String) (e : GuardEntry) : String :=
  let refs := fun (rs : List GuardRef) => ";".intercalate (rs.map GuardRef.show)
  s!"GUARD|{ctor}|{e.status.show}|{refs e.guard}|{refs e.companion}|{";".intercalate (e.invariant.map toString)}|{e.note}"

/-- The line of an entry of the families table or of the class table, under its own prefix. -/
def GuardEntry.lineAs (pre ctor : String) (e : GuardEntry) : String :=
  let refs := fun (rs : List GuardRef) => ";".intercalate (rs.map GuardRef.show)
  s!"{pre}|{ctor}|{e.status.show}|{refs e.guard}|{refs e.companion}|{";".intercalate (e.invariant.map toString)}|{e.note}"

-- table:begin
def readingNote : ReadingNote → GuardEntry
  | .reflectionAsOwn =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevRefl.conf_value, .decl ``KCore.Guards.fnRest_nil_eq_paramVal_everyH],
      companion := [.decl ``KCore.Guards.DevRefl.go_step_Hk, .test "test/Configuration.lean" "stuck_go",
        .decl ``KCore.ParamSchema.param_undetermined],
      invariant := [``KCore.Semantics.paramVal],
      note := "on e6-configuration's text, every H: #configuration's value is H's answer, kept where it is of sort K (conf_value), as a function with no clause (G6); the point is reached: under Hk go steps to wrap(.K), under HookParams.none it has no successor (stuck_go), so the text fixes neither; the statement in Γ's models (REVIEW-RN section 3: over all H, Γ entails neither ⊥ nor a value) is the schema param_undetermined of KcoreSpec/ParamSchema.lean, at every parameter no hook implements; its instance at #configuration is not written" }
  | .streamRule =>
    { status := .readerTest,
      guard := [.test "test/StreamIO.lean" "#guard_msgs"],
      note := "the sentence is a rule of the definition read as written, its hooks parameter symbols (REVIEW-RN RN7): no value-level claim" }
  | .ruleRightDefined =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.ruleRightDefined_everyH, .decl ``KCore.Guards.ruleRightDefined_weaker_all,
        .decl ``KCore.Guards.ruleRightDefined_weaker, .test "test/NoteOrVar.lean" "rule_from_text"],
      companion := [.decl ``KCore.Faithful.UndefRhsWitness.not_model_text,
        .decl ``KCore.Faithful.UndefRhsWitness.gamma_of_text],
      invariant := [``KCore.Faithful.prioRuleK, ``KCore.Faithful.ruleRight],
      note := "for every semantics, every H and every rule, with existential variables, a pre and a post or without: the rule's axiom without the premise ⌈right⌉ (textRuleKAll: prioRuleK without that conjunct, the competitors' negation in both), with the definedness axioms, entails the axiom Γ (c.withHooks H) reads (ruleRightDefined_everyH); the axiom reads no hook, and the premise only narrows; on a rule with no existential variable and ⊤ predicates textRuleKAll is G8's text axiom (textRuleKAll_top); that the text's sentence is that axiom is per text: on e3-ml-rule-lhs-or's, each read rule's item follows from the text's sentence 104 with the signature and the domains, for every H (test/NoteOrVar.lean); the companion is a semantics whose text reading has no model while Γ's does" }
  | .projectionDomainAsClause =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.ProjK.projInt_none_off, .decl ``KCore.Guards.ProjK.projInt_off_gamma,
        .decl ``KCore.Guards.ProjK.dotk_off],
      companion := [.decl ``KCore.Guards.Proj.projInt_dotk_open],
      invariant := [``KCore.Semantics.coreOK, ``KCore.Eval.ensFails, ``KCore.Semantics.fnRest],
      note := "G3 on krust's projapp text, every H; the companion is K 7.1.337's starinit text, which states no domain axiom, where H0 gives project:Int(.K) a value" }
  | .orSplit =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevOr.or_steps, .test "test/Connectives.lean" "orSplit"],
      companion := [.decl ``KCore.Guards.DevOr.or_one_stuck],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound],
      note := "on e7-guardors' text (c(a ∨ b) => a), every H: c(a) and c(b) each step to a; the companion is the text read as its first disjunct's rule alone, where c(b) has no successor under every H (no function is at the point, so no H separates the two readings: the semantics does)" }
  | .topAsVariable =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevTop.top_steps, .test "test/Connectives.lean" "topAsVariable"],
      companion := [.decl ``KCore.Guards.DevTop.top_unread_stuck],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound],
      note := "on e3-ml-rule-lhs-top's text (c(⊤) => a), every H: c(b) and c(d(a, b)) each step to a; the companion is the text with the axiom not read, where c(b) has no successor under every H (no function is at the point)" }
  | .existsAsVariable =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevEx.ex_steps, .test "test/Connectives.lean" "existsAsVariable"],
      companion := [.decl ``KCore.Guards.DevEx.ex_unread_stuck],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound],
      note := "on e3-ml-rule-lhs-exists' text (c(∃Y. d(Y, b)) => a), every H: c(d(a, b)) and c(d(b, b)) each step to a and c(d(b, a)) has no successor; the companion is the text with the axiom not read, where c(d(b, b)) has no successor under every H (no function is at the point)" }
  | .andAsEnsures =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevAndEns.andEns_values, .test "test/Connectives.lean" "andAsEnsures"],
      companion := [.decl ``KCore.Guards.DevAndEns.andEns_asRequires_H7],
      invariant := [``KCore.Eval.ensFails, ``KCore.Semantics.fnRest, ``KCore.Cert.evalFC_withHooks],
      note := "on e3-ml-eq-rhs-and-pred's text (f(X) = X ∧ ⌈X >Int 0 = true⌉), every H: f(1) = 1, f(0) has no value and Γ entails f(0) = ⊥; the companion is the predicate read as a requires, where f(0) is a point every clause fails at, 7 under H7" }
  | .andTermsWeaker =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevAndWeak.andWeak_steps, .test "test/Connectives.lean" "andTermsWeaker",
        .test "test/RuleAndSame.lean" "step_and_same"],
      companion := [.decl ``KCore.Guards.DevAndWeak.andWeak_first_steps],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound],
      note := "on e3-ml-rule-rhs-and-fn's text (go(X) => f(f(X) ∧ g(X)), f the identity and g the negation, read as go(X) => f(f(X)) with the ensures f(X) ==Int g(X)), every H: go(0) steps to 0, where f(0) and g(0) are one Int, and go(1) has no successor, where f(1) ∧ g(1) is empty; the companion is the right side read as its first conjunct alone, no ensures, where go(1) steps to 1 under every H (no parameter is at the point); that the reading with the ensures and the reading through the cut have the same steps is test/RuleAndSame.lean's, at the parsed semantics of two texts; the entailment of the read rule's sentence by the text's (the note's docstring) is stated by no theorem" }
  | .andTermsCut =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevAndCut.andCut_steps, .test "test/PredFixtures.lean" "parsed",
        .test "test/Connectives.lean" "andTermsCut", .test "test/RuleAndIn.lean" "rule_and_var",
        .decl ``KoreAML.rule_and_in, .decl ``KoreAML.rule_and_var],
      companion := [.decl ``KCore.Guards.DevAndCut.andCut_first_steps],
      invariant := [``KCore.CExec.successorsN_step_ready, ``KCore.CExec.noStep_at, ``KCore.CExec.execReady_withHooks],
      note := "on e3-ml-rule-rhs-and-ctor's text (c(X) => X ∧ a(), read as c(X) => X with post X ∈ a()), every H: c(a) steps to a and c(b) has no successor; the companion is the right side read as its first conjunct alone, no post, where c(b) steps to b under every H (no function is at the point); the read right side is the text's under the cut's premises, in every interpretation (KoreAML.rule_and_var at this text, rule_and_in at e3-ml-rule-rhs-and-term's: test/RuleAndIn.lean); the form with a fresh existential variable (no conjunct a variable, e3-ml-rule-rhs-and-term) has its steps at the parsed semantics only (test/PredFixtures.lean, RhsAnd)" }
  | .bottomAsEnsures =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevBot.bot_values, .test "test/Connectives.lean" "bottomAsEnsures"],
      companion := [.decl ``KCore.Guards.DevBot.bot_unread_value],
      invariant := [``KCore.Eval.ensFails, ``KCore.Cert.evalFC_withHooks],
      note := "on e3-ml-eq-rhs-bottom's text (f(X) = ⊥ requires X <Int 0 beside f(X) = X [owise]), every H: f(2) = 2, f(-1) has no value and Γ entails f(-1) = ⊥; the companion is the equation with the empty right side not read, where the [owise] clause gives f(-1) = -1 under every H" }
  | .orBottom =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevOrBot.orBot_value, .test "test/Connectives.lean" "orBottom"],
      companion := [.decl ``KCore.Guards.DevOrBot.orBot_unread_H7],
      invariant := [``KCore.Semantics.fnRest, ``KCore.Cert.evalFC_withHooks],
      note := "on e3-ml-eq-rhs-or-bottom's text (f(X) = X ∨ ⊥), every H: f(3) = 3; the companion is the equation not read, where f has no clause and f(3) is the interpretation's, 7 under H7" }
  | .orAsCases =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevOrCases.orCases_everyH, .decl ``KCore.Guards.DevOrCases.orCases_values,
        .test "test/ReaderWire.lean" "orAsCases", .test "test/RhsReader.lean" "fr", .test "test/EqRhsOr.lean" "eval",
        .test "test/TieFR.lean" "gamma_of_text", .test "test/TieFR.lean" "text_of_gamma", .decl ``KCore.Parse.frClauses],
      companion := [.decl ``KCore.Guards.DevOrCases.orCases_first_none,
        .test "test/TieE3MlEqRhsOrTotalNoModel.lean" "no_model"],
      invariant := [``KCore.Parse.frClauses, ``KCore.Eval.ensFails],
      note := "an equation's right side with \\or, of a function with its functional sentence, read as a clause for each alternative and one where none has an element (Parse.frRead through Parse.clausesBody). For every semantics holding h(X) => f(X) #Or g(X) with the clauses Parse.frClauses writes and every H: a value of f(x) is a result of h(x), a value of g(x) is one, and where neither has a value h(x) has none (orCases_everyH); on a hand-built semantics with f(X) => X ensures X >=Int 0 and g(X) => 0 -Int X, every H: h(-1) is 1, g's value where f has none, and h(1) has the two results 1 and -1 (orCases_values); the companion is the \\or read as its first alternative alone, where h(-1) has no value under every H. The clauses on e3-ml-eq-rhs-or-total's text are the reader tests'; the sentence with the functional sentence and the clauses' items entail each other (test/TieFR.lean); on that text, where f and g are total and differ at 1, the text has no model and neither has the reading, for every H (test/TieE3MlEqRhsOrTotalNoModel.lean)" }
  | .existsAsCases =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevExCases.exCases_everyH, .decl ``KCore.Guards.DevExCases.exCases_values,
        .test "test/ReaderWire.lean" "existsAsCases", .test "test/RhsReader.lean" "ex", .test "test/TieEX.lean" "gamma_of_text",
        .test "test/TieEX.lean" "text_of_gamma", .decl ``KCore.Parse.exClauses],
      companion := [.decl ``KCore.Guards.DevExCases.exCases_first_Ht, .test "test/ExTwoResults.lean" "no_model"],
      invariant := [``KCore.Parse.exClauses, ``KCore.Semantics.fnRest],
      note := "an equation's right side \\exists B:Bool, of a function with its functional sentence in a text whose Bool has its literals only, read as the clauses of its two instances and one whose pre keeps the binder (Parse.exRead through Parse.clausesBody). For every semantics holding f(X) => #Exists B:Bool. (B #And {B #Equals notBool X}) with the clauses Parse.exClauses writes (e3-eq-exists-bool-ml's, by the reader tests) and every H: f(b) is notBool(b), the one instance whose condition holds (exCases_everyH; on a hand-built semantics, exCases_values); the companion is the binder read at its first instance alone, where f(true) is a point the clause fails at, true under Ht. The sentence with the functional sentence and the clauses' items entail each other (test/TieEX.lean); where the instances differ Γc has no model (test/ExTwoResults.lean)" }
  | .predicateAtBool =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevCeil.ceil_steps, .test "test/Connectives.lean" "predicateAtBool"],
      companion := [.decl ``KCore.Guards.DevCeil.ceil_defined_steps],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound],
      note := "on e3-ml-req-ceil's text (go(X) => done requires ⌈1 /Int X⌉ beside go(_) => other of priority 60), every H: go(1) steps to other; the companion is the predicate read as holding where 1 /Int X has a value, where go(1) steps to done under every H (no function is at the point)" }
  | .andAtBool =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevAndBool.and_steps, .test "test/Connectives.lean" "andAtBool",
        .test "test/AndBoolSingle.lean" "#guard_msgs"],
      companion := [.decl ``KCore.Guards.DevAndBool.and_first_steps, .test "test/AndBoolNotStrict.lean" "not_strict"],
      invariant := [``KCore.CExec.successorsN_step_ready, ``KCore.CExec.noStep_at, ``KCore.CExec.execReady_withHooks],
      note := "on e3-ml-req-and-var's text (go(B) => done requires true ∧ B, read with the requires true and the conjunct B = true of pre), every H: go(true) steps to done and go(false) has no successor; the companions are the requires read as its first conjunct alone (no pre), where go(false) steps to done under every H, and an interpretation where an equation's strict conjunction under an [owise] negation is not the text's intersection (not_strict), which is why an equation reads the note only at single-valued conjuncts" }
  | .requiresOrSplit =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevReqOr.reqOr_steps, .test "test/Connectives.lean" "requiresOrSplit"],
      companion := [.decl ``KCore.Guards.DevReqOr.reqOr_orBool_stuck],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound],
      note := "on e3-ml-req-or-undef's text (go(X) => done requires X >=Int 0 ∨ 10 /Int X >Int 0), every H: go(0) steps to done and go(-1) has no successor; the companion is the two disjuncts read as one requires A1 orBool A2, which has no value at 0 (10 /Int 0 has none), where go(0) has no successor under every H" }
  | .setVarInDropped =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevSetVar.sv_values, .decl ``KCore.setvar_in_drop,
        .decl ``KCore.setvar_in_drop_e3_owise, .test "test/SetVarOwise.lean" "f_one"],
      companion := [.decl ``KCore.Guards.DevSetVar.sv_diagonal_two],
      invariant := [``KCore.Cert.evalFC_withHooks, ``KCore.setvar_in_drop],
      note := "on e3-setvar-owise's text (f(@S, @S) => one() beside f(_, _) => two() [owise]), every H: f(a, b) is one, as f(a, a) is; the sentence X0 ∈ @S ∧ X1 ∈ @S → f(X0, X1) = one at every set @S inside the sort is the sentence without the two memberships, at every valuation and point of a model of definedness (setvar_in_drop, at the fixture's sentence setvar_in_drop_e3_owise); the companion is the first equation read with one element at both arguments, where it does not apply at (a, b) and f(a, b) is two under every H" }
  | .keyFunctionAsMember =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevKey.key_steps, .test "test/KeyFunction.lean" "#guard_msgs"],
      companion := [.decl ``KCore.Guards.DevKey.look2_Hk, .test "test/KeyFunction.lean" "look(2): []"],
      invariant := [``KCore.CExec.successorsN_step_ready, ``KCore.CExec.execReady_withHooks, ``KCore.Semantics.fnRest],
      note := "on keyfn-partial's text, every H: look(1) steps to the entry of k(1), kf(1) being k(1) by its equation; the point is reached: kf(2) is a point where no equation applies, under Hk it is k(1) and look(2) steps to that entry, under HookParams.none look(2) has no successor (the compiled step, AtNone.steps); the bridge between the text's rule and the read one (REVIEW-RN RN12) is not written: the kernel has no pattern applying a function (functionInPattern)" }
  | .equationPriority =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevPrio.prio_gamma_of_text, .decl ``KCore.Faithful.PrioTextWitness.gamma_of_text],
      companion := [.decl ``KCore.Faithful.PrioTextWitness.not_model_text, .decl ``KCore.Faithful.PrioTextWitness.has_model],
      invariant := [``KCore.Faithful.prioEquation, ``KCore.Faithful.lowerClauses],
      note := "on PrioTextWitness.c (f() = 1 of priority 50, f() = 2 of priority 60), every H: a model of the theory with each equation under its own premise, as the text writes it, is a model of Γ (c.withHooks H), whose second equation is under the negation of the first; the point is reached: the text's theory has no model there and Γ has one; one hand-built semantics: the entailment for every semantics (as G8 for rules) is not written, the competitors' bound variables changing the translated sentence's variable table" }
  | .owiseAsPriority =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevOwise.owise_values, .test "test/OwisePriority.lean" "#guard_msgs",
        .test "test/OwiseSeveral.lean" "f_prios"],
      companion := [.decl ``KCore.Guards.DevOwise.owise_unread_H9],
      invariant := [``KCore.Faithful.prioEquation, ``KCore.Cert.evalFC_withHooks, ``KCore.Semantics.fnRest],
      note := "on owise2's text (two equations and two [owise] equations), every H: f(1, 5) = 5 and f(7, 1) = 7 by the [owise] equations, f(1, 0) = 1 by the equation the [owise] one does not override; the companion is the [owise] equations not read, where f(1, 5) is a point every clause fails at, 9 under H9; that the text's premise (one negated disjunct per other equation) and Γ's (the clauses of a smaller priority) are one is the reader's check (fnFrom, fnPairs, excludes), stated by no theorem" }
  | .owiseDisjunctNarrower =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevSetVar.ow_values, .decl ``KCore.owise_disjunct_narrower,
        .decl ``KCore.owise_disjunct_narrower_e3_owise, .test "test/SetVarOwise.lean" "f_not_two"],
      companion := [.decl ``KCore.Guards.DevSetVar.ow_text_both, .decl ``KCore.owise_diag_svin],
      invariant := [``KCore.Eval.functional, ``KCore.Det.coherentAll_of_nil, ``KCore.owise_disjunct_narrower],
      note := "on e3-setvar-owise's text, every H: f(a, b) is one and not two: the [owise] equation is read as excluded wherever the first equation as read applies, which is at every pair, a premise narrower than the text's, whose disjunct holds one element variable at both arguments and so excludes the diagonal only (owise_diag_svin); the text's [owise] sentence entails the one read (owise_disjunct_narrower, at the fixture's sentence owise_disjunct_narrower_e3_owise); the companion is the [owise] equation under the text's premise, a clause of the first equation's priority with the predicate ¬(X0 ∈ X1), where f(a, b) has the two results one and two under every H" }
  | .identityAlias =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevAlias.alias_steps, .test "test/AliasRhs.lean" "Semantics equal: true"],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound, ``KCore.Parse.aliasIsIdentity],
      note := "on hw-allpath-alias's text (a => b of a module carrying all-path, the right side weakAlwaysFinally{C}(b ∧ ⊤)), every H: a steps to b and b has no successor; the Semantics read is that of the text with the alias removed (test/AliasRhs.lean); no companion, because no rival reading exists: the text's own alias sentence defines the alias as its argument, the reading is made only where that sentence is the identity (aliasIsIdentity, decided on the sentence), and an alias application denotes the alias's body, so the axiom with the argument in the alias's place is the text's axiom; an alias with another body or arity is refused (aliasApplication)" }

  | .existsRenamedApart =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevExApart.apart_steps, .test "test/ExReader.lean" "exApart_shadow",
        .test "test/ExClauseReader.lean" "ceRead_binders"],
      companion := [.decl ``KCore.Guards.DevExApart.captured_not_seven, .decl ``KCore.Guards.DevExDrop.drop_only],
      invariant := [``KCore.Step, ``KCore.Cert.wellSorted_withHooks_hr, ``KCore.TieRulePair.listed_sound],
      note := "on hw-ex-shadow's text (e3-vars' with the binder and its occurrence spelled as the left side's second variable: c(_, _Y) => ∃_Y:Int. d(_Y), read as c(_, Y) => d(?Y'), the binder's variable the rule's existential variable), every H: c(1, 2) steps to d(7) and to d(2), the binder's variable taking a value that is not the left side's; the companion is the binder's variable read as the left side's, which gives the rule c(_, Y) => d(Y), the rule hw-ex-unused-int's text is read as (that the two texts' other rules are the same is stated by no theorem), where every successor of c(1, 2) is d(2) and d(7) is none, under every H; the renaming on the sentence is test/ExReader.lean's (exApart_shadow); that the axiom and its α-variant denote the same is the scoping of a binder (the note's docstring), stated by no theorem" }
  | .existsDropped =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevExDrop.drop_steps, .decl ``KCore.Guards.DevExDrop.drop_only,
        .decl ``KCore.Guards.existsDropped_weaker, .decl ``KCore.Guards.existsDropped_empty,
        .test "test/ExReader.lean" "exKept_drop"],
      invariant := [``KCore.Cert.checkStep_withHooks, ``KCore.TieRulePair.listed_sound],
      note := "on hw-ex-unused-int's text (c(_, _Y) => ∃?Z:Int. d(_Y), the binder binding nothing, read as c(_, Y) => d(Y) with no existential variable), every H: c(1, 2) steps to d(2) and has no other successor; G9: the text's rewrite axiom with the definedness axioms entails the one without the binder in every interpretation, with no premise on the binder's sort (existsDropped_weaker, on translated sentences under five premises on the numbering of their variables, decided at the instance existsDropped_empty, a sort without a constructor); no companion, because no rival reading is refuted: a reading keeping the binder as an existential variable of the rule asks a value of the binder's sort for a step, the same step where the sort has a value; where it has none the text's right side is empty and its sentence states that the left side has no instance, of which the read sentence is a consequence (G9), so the read sentence is the weaker" }
  | .overloadFunction =>
    { status := .guarded,
      guard := [.decl ``KCore.Faithful.tieOvlFnFun_item_withHooks, .decl ``KCore.Faithful.tieOvlFnInj_item_withHooks,
        .decl ``KCore.Faithful.tieOvlFnDist_item_withHooks,
        .decl ``KCore.Faithful.tieOvlFnFun_weaker_Γ, .decl ``KCore.Faithful.tieOvlFnInj_weaker_Γ,
        .decl ``KCore.Faithful.tieOvlFnDist_weaker_Γ,
        .decl ``KCore.Faithful.tieOvlFnBase_of_Γ_dotk, .decl ``KCore.Faithful.tieOvlFnArity_of_Γ,
        .test "test/TieOvlFn.lean" "base_arity_Γ",
        .decl ``KCore.Faithful.ovlFnTotal_atValues, .decl ``KCore.Faithful.ovlFnInj_atValues,
        .decl ``KCore.Faithful.ovlFnDist_atValues,
        .decl ``KCore.Faithful.ovlFnTotal_refuted, .decl ``KCore.Faithful.ovlFnInj_refuted,
        .decl ``KCore.Faithful.ovlFnDist_refuted,
        .test "test/TieOvlFnCov.lean" "fun_atValues", .test "test/TieOvlFnCov.lean" "dist_refuted",
        .test "test/Overloads.lean" "overloadFunction", .test "test/OvlFun.lean" "cons_items"],
      companion := [.test "test/OvlFnCovered.lean" "fnl_refuted_none", .test "test/OvlFnCovered.lean" "capNY_Hz",
        .test "test/OvlFnCovered.lean" "capNY_Hy"],
      invariant := [``KCore.Faithful.consItemsK, ``KCore.Semantics.fnOvlSyms, ``KCore.Faithful.ovlArgsOf],
      note := "the part read, at the arguments no overload covers: for a function-overloaded symbol whose functional, same-constructor or different-constructors axiom has the decided form, Γ (c.withHooks H) holds the item at those arguments for every H (tieOvlFnFun_item_withHooks, tieOvlFnInj_item_withHooks, tieOvlFnDist_item_withHooks), and in every model of Γ the axiom entails it: the functional axiom alone, the same-constructor axiom with the functional axiom of the symbol, a different-constructors axiom with the functional axiom of one of its two generators, not alone (two empty applications are equal and satisfy it) (tieOvlFnFun_weaker_Γ, tieOvlFnInj_weaker_Γ, tieOvlFnDist_weaker_Γ); the sort and arity facts these use hold in every model of Γ (tieOvlFnBase_of_Γ_dotk, tieOvlFnArity_of_Γ; on e5-ovl-fun-lhs for every H, Lhs.base_arity_Γ). The part owed, at covered arguments, as hypotheses on H over values (OvlFnTotal, OvlFnInj, OvlFnDist of c.withHooks H): for a semantics with coreOK, under FnHyp, under each the axiom holds at values in every model of Γc (ovlFnTotal_atValues, ovlFnInj_atValues, ovlFnDist_atValues), and a witness at values against it refutes the axiom in every model of Γc (ovlFnTotal_refuted, ovlFnInj_refuted, ovlFnDist_refuted); the different-constructors lemmas read the axiom naming the overloading symbol first, against a constructor of its sort. Instances (test/TieOvlFnCov.lean, every H): on e5-ovl-fun-lhs the functional and different-constructors axioms at values, the same-constructor one under OvlFnInj as a hypothesis; on e5-ovl-fun-keep-run the different-constructors axiom refuted; FnHyp is a hypothesis of the instances. Companion: on e5-ovl-fun-partial, whose covering function has no clause applying at y, at HookParams.none with Consistent and FnHyp no model of Γ satisfies the functional axiom (fnl_refuted_none), at the H whose rest gives z, Γ states capN(y) = z (capNY_Hz), and at the one whose rest gives y, capN(y) = y (capNY_Hy): what Γ says at a covered argument depends on H" }
  | .tokKItem =>
    { status := .guarded,
      guard := [.decl ``KCore.Faithful.noJunk_omitted_refuted, .test "test/TokKItem.lean" "tok_refuted",
        .test "test/TokKItem.lean" "text_entails_item", .test "test/HashSort.lean" "tokKItem",
        .decl ``KCore.Faithful.noJunk_omitted_refuted_elem,
        .test "test/TieE6ModSortKbott.lean" "tokkitem_refuted_with_nonempty",
        .test "test/TieE6ModSortKbott.lean" "tokkitem_entails_item",
        .test "test/TieE6ModKvariableSyntax.lean" "tokkitem_refuted_with_nonempty",
        .test "test/TieE6ModKvariableSyntax.lean" "tokkitem_entails_item"],
      companion := [.test "test/TokKItem.lean" "consistent", .test "test/TokKItem.lean" "text_not_entailed",
        .test "test/TieE6ModSortKbott.lean" "tokkitem_holds_iff_empty",
        .test "test/TieE6ModKvariableSyntax.lean" "tokkitem_holds_iff_empty"],
      invariant := [``KCore.Semantics.sortsBelowKItem, ``KCore.Faithful.consItemsK, ``KCore.Semantics.gens],
      note := "for every semantics with coreOK and every H, a no-junk sentence of a constructor sort that leaves out a non-open injection inj{a, N} from a sort with a value, its generators injections from sorts incomparable with a and sharing no lower bound with it, has no model with Γ (c.withHooks H) (noJunk_omitted_refuted: Cons-Fun and Cons-Dist); on hashsort's text (syntax #Tok [token]; KItem's no-junk sentence, axiom 125, lists 13 injections and not inj{#Tok, KItem}; no subsort axiom states #Tok < KItem; the equations of is#Tok apply inj{#Tok, KItem}), where the reading adds the subsort #Tok < KItem: the sentence entails Γ's no-junk item of KItem in every interpretation with definedness (text_entails_item), Γ with it has no model for every H (tok_refuted), and Γ has one (consistent), so Γ does not entail it (text_not_entailed); at a sort without a value (KBott, #KVariable: a sort with no production, which no term denotes and which the text gives neither a subsort axiom into KItem nor a disjunct in KItem's no-junk sentence, kk:t241-kitem-nojunk-sort-left-out), for every semantics without a function overload and every H, no model of Γ (c.withHooks H) with an element x of a sort a satisfies a constructor sort's no-junk sentence that leaves out the non-open injection inj{a, N}, its generators injections from sorts incomparable with a and sharing no lower bound with it (noJunk_omitted_refuted_elem); on e6-mod-sort-kbott's and e6-mod-kvariable-syntax's texts (axiom 89), for every H: the sentence entails Γ's no-junk item of KItem (tokkitem_entails_item), no model of Γ satisfies it with the text's G-nonempty item of the sort (tokkitem_refuted_with_nonempty), and in a model of Γ it holds exactly where the sort has no element (tokkitem_holds_iff_empty): the reading and the text part where the sort has an element; Γ's Cons-Dist items, held through the reading's subsort, put that element's image apart from the listed injections' images, which the text does not state either way, and no claim is made that the kompiled text has or lacks a model" }
  | .notAsCondition =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevNotCond.not_steps, .test "test/CondCut.lean" "notAsCondition"],
      companion := [.decl ``KCore.Guards.DevNotCond.not_dropped_steps],
      invariant := [``KCore.CExec.successorsN_step_ready, ``KCore.CExec.noStep_at, ``KCore.CExec.execReady_withHooks],
      note := "on e3-ml-req-not's text (go(X) => done requires #Not(X >Int 0), read with no requires and the conjunct X >Int 0 = false of pre), every H: go(0) and go(-3) step to done and go(1) has no successor; the companion is the requires read without its #Not, as X >Int 0, where go(1) steps to done under every H. For every integer, at the parsed semantics: test/CondCut.lean (ReqNot.step_iff)" }
  | .andUnderAppCut =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevAndApp.andApp_steps, .test "test/CondCut.lean" "andUnderAppCut",
        .test "test/CondCut.lean" "ReqAndApp", .test "test/TieE3MlReqAndUnderApp.lean" "rule_from_text"],
      companion := [.decl ``KCore.Guards.DevAndApp.andApp_first_steps],
      invariant := [``KCore.CExec.successorsN_step_ready, ``KCore.CExec.noStep_at, ``KCore.CExec.execReady_withHooks],
      note := "a conjunction of single-valued terms under an application of a condition read as its first conjunct with the memberships of the others (Parse.condAndCutT through Parse.condCuts); on e3-ml-req-and-under-app's text (go(X, Y) => done requires f(X #And Y) ==Int 0, f(X) => X -Int 1, read with the requires f(X) ==Int 0 and the conjunct X ∈ Y of pre), every H: go(1, 1) steps to done and go(1, 2) and go(2, 2) have no successor; the companion is the conjunction read as its first conjunct alone (no pre), where go(1, 2) steps to done under every H (no function of the interpretation is at the point). Γ's rule item from the text's sentence, for every H: test/TieE3MlReqAndUnderApp.lean (rule_from_text)" }
  | .connectiveCut =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevConnNot.not_steps, .decl ``KCore.Guards.DevConnOr.or_steps,
        .test "test/PredFixtures.lean" "step_iff", .test "test/PredFixtures.lean" "step_inv",
        .test "test/PredReader.lean" "cut_right", .test "test/PredReader.lean" "cut_left",
        .test "test/TieRuleConn.lean" "TieRuleConn.RhsOr.tie", .test "test/TieRuleConn.lean" "TieRuleConn.LhsNot.at_rule",
        .test "test/TieRuleConn.lean" "TieRuleConn.LhsNotOther.at_rule",
        .decl ``KoreAML.rule_cut_mem, .decl ``KoreAML.cut_sorted, .decl ``KoreAML.MemOf.or, .decl ``KoreAML.MemOf.not],
      companion := [.decl ``KCore.Guards.DevConnNot.not_dropped_steps],
      invariant := [``KCore.Step, ``KCore.Holds, ``KCore.Cert.wellSorted_withHooks_hr],
      note := "on a left side, e3-ml-rule-lhs-not-other's text (c(¬a()) => b(), read as c(Z) => b with pre ¬(Z ∈ a())), every H: c(b) steps to b and c(a) has no successor; on a right side, e3-ml-rule-rhs-or's text (go => a() ∨ b(), read as go => ?Z with post Z ∈ a() ∨ Z ∈ b()), every H: go steps to a and to b; each from Step's rule and Holds on the read rule, which applies no function; the companion is the left side's connective not read, the position a variable of the rule and no pre, where c(a) steps to b under every H; the right side has no companion here, and that go has no other successor is at the parsed semantics (test/PredFixtures.lean, RhsOr.step_inv), as are the steps of e3-ml-rule-lhs-not's text; the read side is the text's under the cut's premises, in every interpretation (KoreAML.rule_cut_mem at the three fixtures, test/TieRuleConn.lean)" }
  | .lhsAndCut =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevLhsAnd.lhsAnd_steps, .decl ``KCore.Guards.DevLhsAndVar.lhsAndVar_steps,
        .test "test/PredFixtures.lean" "LhsAnd.Ceil.step", .test "test/PredFixtures.lean" "LhsAnd.Eq.step_iff",
        .test "test/PredFixtures.lean" "LhsAnd.Var.step", .test "test/PredFixtures.lean" "LhsAnd.Var.stuck_a",
        .test "test/PredReader.lean" "lhsAnd_pred", .test "test/PredReader.lean" "lhsAnd_var", .test "test/PredReader.lean" "lhsAnd_terms",
        .test "test/TieRuleLhsAnd.lean" "TieRuleLhsAnd.Equals.tie", .test "test/TieRuleLhsAnd.lean" "TieRuleLhsAnd.Var.tie",
        .decl ``KoreAML.rule_and_pred, .decl ``KoreAML.rule_and_as],
      companion := [.decl ``KCore.Guards.DevLhsAnd.lhsAnd_term_steps],
      invariant := [``KCore.CExec.successorsN_step_ready, ``KCore.CExec.noStep_at, ``KCore.CExec.execReady_withHooks,
        ``KCore.Cert.checkStep_withHooks, ``KCore.Cert.stuckCheck_sound],
      note := "a predicate operand, on e3-ml-rule-lhs-equals' text (go(X) ∧ (X = 1) => done, read as go(X) => done with pre X = 1), every H: go(1) steps to done and go(2) has no successor; the companion is the conjunction read as its term operand alone, no pre, where go(2) steps to done under every H (no function is at the point); a variable operand, on e3-ml-rule-lhs-and's text (c(X ∧ d(_, b())) => X, read as c(d(G, b()) #as X) => X), every H: c(d(a, b)) steps to d(a, b) and c(a) has no successor, with no companion here; the read left side is the text's in every interpretation (KoreAML.rule_and_pred, rule_and_as at the fixtures, test/TieRuleLhsAnd.lean); two term operands (exMatch in pre) and a ⌈ ⌉ operand have their steps at the parsed semantics only (test/PredFixtures.lean, LhsAnd)" }
  | .existentialClause =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.CeGuard.exists_everyH, .decl ``KCore.Guards.CeGuard.andTerms_everyH,
        .decl ``KCore.Guards.CeGuard.orTerms_everyH, .decl ``KCore.Guards.G1Ex.g1x_noValue_everyH,
        .decl ``KCore.TieExClause.ensTop_ex_body, .decl ``KCore.TieExClause.cutAnd_body,
        .decl ``KCore.TieExClause.cutOr_body, .decl ``KCore.TieExClause.tie_of_iff,
        .test "test/TieExClauseShapes.lean" "Ctor.ex_from_text187", .test "test/TieExClauseShapes.lean" "Ctor.ex_entailed_c187",
        .test "test/TieE3EqExistsPartialMl131.lean" "ex_from_text_sig",
        .test "test/TieE3EqExistsTwiceMl.lean" "p_value", .test "test/TieCeDisagreeValues.lean" "f_values",
        .test "test/ReaderWire.lean" "wire_ce_or", .test "test/ReaderWire.lean" "wire_ce_and",
        .test "test/ReaderWire.lean" "wire_ce_noLits", .test "test/ExClauseReader.lean" "ceRead_eqB",
        .decl ``KCore.Parse.ceRead, .decl ``KCore.Parse.clauseRefusal],
      companion := [.decl ``KCore.Guards.G1Ex.g1x_reached_everyH],
      invariant := [``KCore.Faithful.clauseRhs, ``KCore.Semantics.clausePlainEx, ``KCore.Eval],
      note := "an equation's right side with \\exists, a conjunction of terms or an \\or that frRead does not read, read as one clause with existential variables and a right-side predicate (Parse.ceRead through Parse.clausesBody, ceCases), whose item in Γ is prem → F = (∃x̄. rhs ∧ ⊤_S ∧ post) ∧ ens. For every semantics with coreOK and every H, for an item of Γ of each of three shapes, the item is a consequence of the text's sentence with definedness and ΓSig (c.withHooks H), and Γ (c.withHooks H) entails the sentence: the right side ∃x:s. t ∧ (⊤_S ∧ ψ) against the text's ∃x:s. t ∧ ψ (exists_everyH, by ensTop_ex_body), a conjunction of terms ∃z. z ∧ (⊤ ∧ (z ∈ t ∧ z ∈ u)) against t ∧ u (andTerms_everyH, cutAnd_body) and a disjunction of terms against t ∨ u (orTerms_everyH, cutOr_body). The other shapes (an \\exists beside a term or under an application, two binders, a \\ceil or \\not conjunct, a binder in an alternative, more than two alternatives) have their right-side equalities in KcoreSpec/TieExClause.lean and test/TieExClauseShapes.lean, and the sentences of the fixtures tied there their ties for every H, in test/TieExClauseShapes.lean (one namespace per fixture) and test/TieE3EqExistsPartialMl131.lean; the read sentences of e3-eq-exists-ml-in-or-float, e3-eq-exists-nested-ml, e3-eq-exists-noens-ml, hw-ex-bool-subsort and e3-eq-exists-unheld-ml's q have no tie file. The values, for every H: a hand-built clause g1x() => ?B ensures ?B with post ?B ∈ false has no value (g1x_noValue_everyH); on e3-eq-exists-twice-ml's text p(b) is notBool(b) (test/TieE3EqExistsTwiceMl.lean); where the instances disagree, the function's elements in every model of Γ are the instances' (test/TieCeDisagreeValues.lean). The companion: the same clause read without its right-side predicate has the value true under every H (g1x_reached_everyH), so the predicate decides the value. The clauses on the fixtures' texts and the dispatch on hand-written equations are the reader tests'; a clause whose existential variable is neither confined nor fixed is refused existentialEquation (clauseRefusal, Semantics.clausePlainEx)" }

  | .existsBindsNothing =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.CeGuard.innermost_everyH, .decl ``KCore.Guards.CeGuard.unheld_everyH,
        .decl ``KCore.Guards.CeGuard.kept_everyH, .decl ``KCore.Guards.CeGuard.innermost_body,
        .decl ``KCore.Guards.CeGuard.vac_body, .decl ``KCore.Guards.CeGuard.kept_body,
        .decl ``KCore.Guards.CeGuard.ceilVar_body,
        .test "test/TieExClauseShapes.lean" "Twice.ex_from_text164", .test "test/TieExClauseShapes.lean" "Twice.ex_entailed_c164",
        .test "test/TieExClauseShapes.lean" "UnheldArg.ex_from_text252", .test "test/TieExClauseShapes.lean" "UnheldArg.ex_entailed_c252",
        .test "test/ExClauseReader.lean" "ceRead_binders", .test "test/ExClauseReader.lean" "ceBinders_notes",
        .decl ``KCore.Parse.ceBinders, .decl ``KCore.Parse.clauseRefusal],
      companion := [.decl ``KCore.Guards.CeGuard.empty_everyH, .decl ``KCore.Guards.CeGuard.empty_body],
      invariant := [``KoreAML.sExists, ``KoreAML.TieFR.guardsOf, ``KCore.TieExClause.exS_iff],
      note := "an equation's right side under \\exists one of whose binders binds nothing, read by a sentence equal to the text's (Parse.ceBinders, in Parse.ceRead). For every semantics with coreOK and every H, the two equation sentences hold in the same interpretations with the signature's facts of c.withHooks H, so Γ (c.withHooks H) entails either where it entails the other, in each of the three cases: of several binders of one variable the innermost alone, ∃x:s. ∃ȳ. ∃x:s. φ against ∃ȳ. ∃x:s. φ at every sort s, empty or not (innermost_everyH, innermost_body: the inner binder's witness is an element of s; e3-eq-exists-twice-ml); a binder whose variable is not free in the body, left out where an argument pattern holds a variable y of its sort s, ∃x:s. B against B, the guard y ∈ ⟦s⟧ of the sentence giving s an element at every valuation it is stated under (unheld_everyH, vac_body; e3-eq-exists-unheld-arg-ml, e3-eq-exists-unheld-ml's q); otherwise kept with ⌈x⌉ beside the body, ∃x:s. B against ∃x:s. (B ∧ ⌈x⌉{s,S}) at every sort s (kept_everyH, kept_body; ceilVar_body for ⌈x⌉ under the whole chain of kept binders, where ceBinders writes it), the clause then refused existentialEquation where x's sort is neither confined nor fixed (e3-eq-exists-unheld-ml's p, clauseRefusal). The fixtures' sentences against Γ's items, for every H: test/TieExClauseShapes.lean (Twice, UnheldArg). The companion, in the form of a hypothesis (no such interpretation is constructed here): the binder dropped as a rule's existsDropped drops it, also where no argument holds its sort, which is no equality: in an interpretation with the signature's facts where s has no element the text's right side ∃x:s. B holds nothing whatever B holds (empty_everyH, empty_body), so the text states the application empty there and the dropped reading states it is B. The sort separates the readings, not an H: no function of the interpretation is at the point. The clauses on hand-written equations are the reader test's, in the kernel" }

def inertReason : InertReason → GuardEntry
  | .import =>
    { status := .readerTest,
      guard := [.test "test/imp-account.expected" "import"],
      note := "no value is at stake: an import states no axiom; kompile writes the sentences of the imported modules into the user module, where each is classified by its own form, and K's prelude is read as a whole (the account's first line says whether it agrees); imp's account counts the import apart" }
  | .claim =>
    { status := .readerTest,
      guard := [.test "test/constructs/rows.toml" "Sentence:kw:claim"],
      note := "C1's class use (R-1): a claim is a statement to prove, a use of the definition and no axiom of its theory, so Γ holds nothing for it; kompile refuses a claim in a definition (fixture e1-claim), so no kompiled text holds one" }
  | .simplification =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.ProjK.inverse_holds, .test "test/TieEns.lean" "lib166",
        .test "test/C3SimpEnsTrue.lean" "ens_entailed"],
      invariant := [``KCore.Semantics.coreOK, ``KCore.Faithful.ΓDomains],
      note := "the class claims Γ ⊧ tr s, owed per text: the reader does not decide it, and the tie on each text (C14) proves it or fails (a text with a refuted user lemma has no model and is not tied); the account's line for a user sentence of the class says so. Shown at values, for every H, on three texts: a user's simplification with an ensures (c3-simp-ens-true, ens_entailed); the selector-inverse lemma of krust's projapp text holds at Eval's values (G4, inverse_holds); ens's sentence 166, I -Int 0 = I, is satisfied at every value of Int in every model of Γ (lib166). One lemma per text, not every simplification of the library: the class's claim (a lemma follows from the other sentences) is checked where a row lists the sentence. No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H (at values, on the three texts named), so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }
  | .distinctCtors =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertCons_everyH, .test "test/TieEns.lean" "cons_entailed"],
      invariant := [``KCore.Faithful.consItemsK, ``KCore.Faithful.tieConsB],
      note := "for every semantics with coreOK and every H, Γ entails a no-confusion sentence of two generators that tieConsB accepts (the items Cons-Fun of both and Cons-Dist); the fixture sentences are ens's distinctness sentences among the 30 of TieEns.cons_entailed, each accepted by decision (cons_checked) and translated without its declarations (cons_trS). No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H, so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }
  | .injectivity =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertCons_everyH, .test "test/TieEns.lean" "cons_entailed"],
      invariant := [``KCore.Faithful.consItemsK, ``KCore.Faithful.tieConsB],
      note := "as distinctCtors, for the no-confusion sentence of one generator (the items Cons-Fun and Cons-Inj); the fixture sentences are ens's injectivity sentences among the 30 of TieEns.cons_entailed. No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H, so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }
  | .noJunk =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertNoJunk_everyH, .test "test/TieEns.lean" "nojunk_items",
        .test "test/TieEns.lean" "nojunk_trivial_entailed", .test "test/TieEns.lean" "nojunk_kitem_entailed"],
      invariant := [``KCore.Faithful.consItemsK, ``KCore.Semantics.gens],
      note := "for every semantics and every H, Γ entails the no-junk item of a constructor sort over its generators; on ens the sentences of the sorts with generators are those items (116 to 120, 122, 123: nojunk_items), KItem's is the item with its disjuncts in the text's order and is entailed (125), and those of the sorts without a generator are valid (115, 121, 124). No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H, so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }
  | .collectionLaw =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertListLaw_everyH, .test "test/InertEvFixtures.lean" "list_laws_ens"],
      invariant := [``KCore.Semantics.coreOK, ``KCore.Faithful.ΓDomains],
      note := "at values, for every semantics with coreOK and shapesOK and every H: the associativity and the two unit sentences of _List_ hold in every model of Γ at the valuations sending their variables to values, each side's value being hook's (_List_ is total on lists and has no silent point); the fixture sentences are ens's 53, 54, 55 (list_laws_ens). Not stated: the laws of _Map_ and _Set_ (ens 57 to 60, 62, 63), whose concatenation has no value at a common key or member, and those of a cell collection's or a range map's concatenation. No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H (at values, for _List_'s three laws only: GATE-R2's limit L7), so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }
  | .parametricFunctional =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertIteFunctional_everyH, .test "test/InertEvFixtures.lean" "ite_int_lazy"],
      invariant := [``KCore.Semantics.coreOK, ``KCore.Faithful.ΓDomains],
      note := "at values and at an instance, for every semantics with coreOK and shapesOK and every H: the functional sentence of a parameter ite{S} implemented by kIte holds in every model of Γ at the valuations sending its variables to values, from the graph ΓDomains states of the parameter. The text's sentence is over a sort variable, which no value has for its sort, so it is not stated at values; the fixture is lazy's sentence 39 at SortInt{} (ax39_text, ite_instance, ite_int_lazy). Not stated: an instance of a symbol of the library's parametric sorts, or of a user's sort-parametric function declared total, whose totality where it has no equation is a condition on H (ParamPres.total). No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H (at values, at an instance), so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }
  | .vacuousLeft =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertVacuousLeft_everyH, .test "test/InertEvFixtures.lean" "vacuous_lhs_bottom",
        .test "test/Connectives.lean" "vacuousLeft"],
      invariant := [``KCore.Parse.vacuous],
      note := "for every semantics and every H, Γ entails a rewrite axiom whose left side Parse.vacuous accepts: the left side's translation holds of no element (InertEv.vacuous_none, by recursion on the pattern), so the axiom holds in every interpretation with definedness; the proof reads no hook. Translated without aliases: an alias application is not expanded, and a text with an alias declaration is refused (aliasDeclaration). The fixture is the rule of e3-ml-rule-lhs-bottom (vacuous_lhs_bottom). No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H, so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }
  | .vacuousLeftAtBool =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertVacuousLeftAtBool_everyH, .test "test/InertEvFixtures.lean" "vacuous_lhs_floor",
        .test "test/Connectives.lean" "vacuousLeftAtBool"],
      invariant := [``KCore.Parse.vacuousAtBool, ``KCore.Faithful.ΓDomains],
      note := "for every semantics with coreOK and every H, Γ entails a rewrite axiom whose left side Parse.vacuousAtBool accepts (a floor of an element variable at the registry Bool sort, under applications and conjunctions): registry Bool is one sort with the two elements true and false in every model of ΓSig and ΓDomains (TieReqBool.boolTwoAt, its den hypotheses for every semantics by InertEv.den_boolLit), so the \\floor is empty (InertEv.floorVar_none) and with it the left side (InertEv.vacuousAtBool_none). Entailed by Γ, not valid: a model of matching logic with one element of Bool makes the left side non-empty, and a text that does not state the two literals apart may have such a model. The fixture is the rule of e3-ml-rule-lhs-floor (vacuous_lhs_floor). No companion (DONE-0 C6, amended 2026-11-21): the reading is that the sentence is not read, Γ already giving it for every H, so no unguarded reading has a value that an H could separate and there is no point a companion could show reached; that the guard is not vacuous is carried by the fixture sentences this entry names and by Consistent of that fixture (C14 closure (a))" }

def unreadReason : UnreadReason → GuardEntry
  | .erratum .cellCollectionNoJunk =>
    { status := .readerTest, guard := [.test "test/CellCollectionForm.lean" "exactForm"],
      note := "t446 excludes the written two-disjunct form at a declared cell collection" }
  | .cellCollectionInjection =>
    { status := .readerTest,
      guard := [.test "test/CellCollection.lean" "#guard_msgs"],
      note := "which sentences are part of the reading; a read sentence applying the injection is refused (REVIEW-RN RN9)" }
  | .macroUnused =>
    { status := .readerTest,
      guard := [.test "test/MacroUnused.lean" "#guard_msgs"],
      note := "which sentences are part of the reading: the four macro and alias declarations of e2-macro's text, which applies none of them (kompile has expanded them), and their four functional axioms are not read, and the text is read with nothing unaccounted; an application would be refused at the applying sentence (macroSymbol)" }
  | .parametricUnused =>
    { status := .readerTest,
      guard := [.test "test/ParametricUnused.lean" "#guard_msgs"],
      note := "the declaration is read only through the instances a sentence applies (REVIEW-RN RN9)" }
  | .setIdempotence =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.setIdem_gamma, .decl ``KCore.Guards.setIdem_everyH,
        .decl ``KCore.Guards.setIdem_bot],
      companion := [.test "test/TieEns.lean" "idem_refuted", .decl ``KCore.Guards.setIdem_reached],
      invariant := [``KCore.silentKey_fixed, ``KCore.Faithful.ΓDomains],
      note := "G7: in every semantics and under every H, Γ holds _Set_(S1, S2) = ⊥ where hook gives the concatenation no value (setIdem_gamma; at {1} {1}, setIdem_everyH), so the idempotence axiom, which gives _Set_(K, K) the value K, is no part of the reading: Γ with it has no model, for every H (idem_refuted, on ens's sentence 61); the point is reached (setIdem_reached): were _Set_ a key of silentTable, its value at a common member would be the interpretation's" }
  | .overloadConfusion =>
    { status := .readerTest,
      guard := [.test "test/Overloads.lean" "overloadConfusion"],
      note := "the kernel states the distinctness at uncovered arguments only (KoreAML.Cons.distUncItem); the account lists the axioms not read" }
  | .noSortPredicate =>
    { status := .readerTest,
      guard := [.test "test/RangeMap.lean" "isNoPredName"],
      note := "the theory has no symbol isX for a sort the registry gives no predicate; the sixth of the six UnreadReason constructors GUARD.unread counts" }
open KCore.Guards.Fam in
/-- **The families table**: each piece of `Γc` and `Γstep` (`GammaFamily`, split by
`families_cover`), with what `Γ` adds there and why it is what K means, and its guard. A piece the
translation of the text holds as well is `stated`; every other piece is guarded. -/
def gammaFamily : GammaFamily → GuardEntry
  | .sigEncoding =>
    { status := .stated,
      guard := [.decl ``KCore.Guards.Fam.encoding_in_text],
      invariant := [``KCore.Faithful.sigItems, ``KoreAML.Theory.ofDefinition],
      note := "definedness (its item, and the definedness premise at every variable of each list part), the arity of the definedness symbols and their definedness: the encoding of sorted matching logic in applicative matching logic, read from no sentence; the translation of every text holds the same three items (encoding_in_text), so no sentence's direction rests on them" }
  | .sigOwn =>
    { status := .stated,
      guard := [.test "test/TieKimpSig.lean" "sig_origin", .test "test/TieBase.lean" "sig_origin_but_next",
        .test "test/TieKkSig.lean" "sig_origin"],
      invariant := [``KCore.Faithful.kernelSorts, ``KCore.Faithful.kernelSyms, ``KCore.Faithful.symArityItem],
      note := "the sort constant of each sort and the arity of each symbol numbered past the registry: per text, each is the item of a declaration of the text in its translation's signature (sig_origin per text, with next's arity apart where the text has no rule: sig_origin_but_next; kernel-checked, not pinned)" }
  | .sigRegistry =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.registry_everyH, .decl ``KCore.registry_withHooks_of_decided,
        .decl ``KCore.detachedB_withHooks, .decl ``KCore.registry_conservative,
        .decl ``KCore.exact_own, .decl ``KCore.detached_of_decided,
        .test "test/TieEnsRegistry.lean" "ens_registry_everyH", .test "test/TieKimpRegistry.lean" "kimp_registry_everyH",
        .test "test/TieKkRegistry.lean" "kk_registry_everyH"],
      companion := [.test "test/TieEnsRegistry.lean" "registry_detached", .test "test/TieKimpRegistry.lean" "registry_detached",
        .test "test/TieKkRegistry.lean" "registry_detached", .test "test/TieKimpSig.lean" "surplusItem"],
      invariant := [``KCore.Faithful.kernelSorts, ``KCore.Faithful.kernelSyms, ``KCore.detachedB],
      note := "the sort constants of the registry's sorts and the arities of its symbols: K's interpreted builtin library is part of every theory, whether or not the text imports its module. Where the text declares the name the item is the declaration's (sig_origin); where it does not (surplusItem) it is a premise of the registry family, with, at those names, the hooks' graphs (domHookGraph), the silent points (fallbackSilent), the value items and distinctness (domValElem, domDistinctLib) and the library collections' no-junk and axioms (domCollNoJunk, collAxioms). For every H, at the names the decided check detachedB passes, the family is conservative: a model of the theory without the premises naming them extends to a model of the whole theory, and the steps at values are the same with and without them (registry_everyH, for coreOK, FnHyp and clausesPreTop). detachedB reads no interpretation (detachedB_withHooks), so its decision at a text's parsed semantics is the decision at c.withHooks H for every H (registry_withHooks_of_decided). The point is reached on ens, kimp and kore.k, whose texts do not declare those names: detachedB is decided on each (registry_detached), and for every H the family is conservative there (ens_registry_everyH, kimp_registry_everyH, each with FnHyp at every H from the text's empty obligations; kk_registry_everyH under FnHyp (c.withHooks H), which kore.k's open function obligations leave a hypothesis); kimp lists its surplus items (surplusItem)" }
  | .sigNext =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Guards.Fam.nextless_everyH,
        .decl ``KCore.Faithful.Model.sat_nextArity],
      companion := [.test "test/TieBase.lean" "text_nextless", .test "test/TieBase.lean" "sig_origin_but_next"],
      invariant := [``KoreAML.nextArityItem, ``KCore.Faithful.Γstep],
      note := "next's arity at the configuration sort: what has a configuration as its successor is a configuration. The translation states it at each sort of the text's rewrites, so where the text has a rule it is a declaration's item; Γ states it always. Where the text has no rule (text_nextless: sig_origin_but_next names it as the one item no declaration gives) no value is at stake: for every H the definition has no step (nextless_everyH), and the value model of c.withHooks H, whose next is the step, satisfies it (family_model_everyH). The item reads no interpretation, so no H separates the readings with and without it" }
  | .sigDv =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Faithful.Model.sat_dvArity,
        .decl ``KCore.Guards.Fam.dv_in_text],
      invariant := [``KoreAML.dvArityAll, ``KoreAML.dvArityItem],
      note := "the arity of a domain value at every literal: KORE's domain value of sort s is a pattern of sort s. The translation states it at the literals the text writes (dv_in_text), Γ at every literal, since a configuration may carry a literal the text does not write. For every H it holds in the value model of c.withHooks H, where a domain value is a value of its sort (family_model_everyH). No companion: the item reads no interpretation, so no H separates the readings; a model of Γ without it, in which a literal the text does not write denotes an element outside its sort, is not built" }
  | .consItems =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Guards.inertCons_everyH,
        .decl ``KCore.Guards.inertNoJunk_everyH, .test "test/TieEns.lean" "cons_entailed"],
      companion := [.decl ``KCore.Faithful.noJunk_omitted_refuted, .test "test/TokKItem.lean" "tok_refuted"],
      invariant := [``KCore.Faithful.consItemsK, ``KCore.Semantics.gens],
      note := "K's constructors are free: per constructor sort each generator that is no open generator is total and injective, distinct generators are apart, and the sort holds only what its generators build; injections compose along the subsort closure; each overload equation; each open generator's law sentence as the text writes it. The text's constructor sentences are entailed by these items, for every H (inertCons_everyH, inertNoJunk_everyH; cons_entailed per text). The items no sentence of a text states (coherence triangles of the closure, distinctness of injections with a common lower bound, the items at uncovered arguments of a function-overloaded symbol: ReadingNote.overloadFunction; KItem's no-junk with an added injection: ReadingNote.tokKItem) hold in the value model of c.withHooks H for every H where the interpretation meets the open generators' laws (family_model_everyH). Which items a given text states is not enumerated by a theorem (per text the converse puts ΓCons whole among the families, gamma_origin). The point is reached at KItem's no-junk: the text's sentence that leaves out an injection from a sort with a value has no model with Γ, for every H (noJunk_omitted_refuted; tok_refuted on hashsort's text)" }
  | .domHookGraph =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.setIdem_gamma, .decl ``KCore.Guards.setIdem_everyH,
        .decl ``KCore.Guards.Fam.family_model_everyH, .test "test/HooksInt.lean" "vals_gamma"],
      companion := [.decl ``KCore.Guards.setIdem_reached, .test "test/TieEns.lean" "idem_refuted"],
      invariant := [``KCore.hook, ``KCore.silent, ``KCore.Faithful.ΓDomains],
      note := "the graph of each interpreted hooked symbol at values of its argument sorts, ⊥ where hook gives no value off a silent point: the builtin files' prose for each hook, which no sentence of the text states (trusted base (4)); each supported hook's graph is checked against its prose by test/Hooks*.lean (vals_gamma for INT). For every H, Γ holds _Set_ = ⊥ at sets with a common member (setIdem_gamma, G7), and the value model of c.withHooks H satisfies every graph (family_model_everyH). The graph reads the interpretation only through which argument lists are values of the argument sorts (c.sortsOf, where an open generator's application is a value exactly where H leaves it raw), so where no parameter is an open generator no H separates the readings (Semantics.sortOf_withHooks); no companion is built at an argument list holding an open generator's application (one is constructible: setIn at a set holding plus(.E, .E) on c3-ctor-assoc); the point is reached at _Set_: were it silent there, its value would be the interpretation's (setIdem_reached), and the text's idempotence sentence is refuted by the graph (idem_refuted)" }
  | .domParamGraph =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.fnRest_nil_eq_paramVal_everyH, .decl ``KCore.Guards.DevRefl.conf_value],
      companion := [.decl ``KCore.ParamSchema.param_undetermined, .decl ``KCore.Guards.DevRefl.go_step_Hk],
      invariant := [``KCore.Semantics.paramVal],
      note := "the graph of each parameter symbol at values under the interpretation (paramVal reads c.hooks, which is H): a parameter is a symbol the text declares without equations that no registry hook interprets, so the text gives it no value and its value is the interpretation's. For every H a function with no clause and a parameter of its name and signature have one value (fnRest_nil_eq_paramVal_everyH, G6; conf_value on e6-configuration's text); the point is reached: over all H, Γ entails neither ⊥ nor a value at a parameter no hook implements (param_undetermined), and under Hk go steps where under HookParams.none it does not (go_step_Hk)" }
  | .domValElem =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Faithful.Model.sat_valElem,
        .decl ``KCore.Semantics.sortOf_withHooks_rawFree, .decl ``KCore.Semantics.sortOf_withHooks],
      companion := [.test "test/GuardOpenGen.lean" "valElem_open_reached"],
      invariant := [``KCore.Faithful.ΓDomains, ``KCore.Semantics.sortOf, ``KCore.Semantics.keepsRaw],
      note := "every value of a sort denotes exactly one element of that sort: K's values are elements of their sorts. For a constructor term the constructors' functionality gives it; for a collection and a domain value nothing else does. For every H it holds in the value model of c.withHooks H (family_model_everyH). It reads the interpretation only through which terms are values (c.sortOf): a term that applies no open generator is a value of the same sort at every H (Semantics.sortOf_withHooks_rawFree), so where no parameter is an open generator no H separates the readings (Semantics.sortOf_withHooks); an open generator's application is a value exactly where H leaves it raw (keepsRaw), and there the point is reached, on c3-ctor-assoc (valElem_open_reached): under the associative normal form, where Γ has a model, plus(.E, .E) is a value of Exp and its value item is a premise of Γ; under an H that answers no value of Exp at plus, where Γ has a model, it is no value and no model of Γ satisfies that item, so the item stated at every application whatever H would leave Γ without a model there. That H gives plus no value, so it does not meet OpenTotal, the text's owed functional sentence of plus (not_total_bot), and at the application's own value item no H that gives the application a value separates: under the H answering .E the application is no value either and Γ entails that item, from the parameter's graph and the item of .E (valItem_entailed_E, kernel-checked at that H, argued for every such H). That is not claimed of the piece: at a set holding the application and its value (.set Set [inj(.E), inj(plus(.E, .E))], a value under the normal form) the H answering .E does separate, since Γ there holds _Set_({.E}, {.E}) = ⊥; no companion is built for it. A model of Γ without the piece, in which a collection value denotes no element, is not built" }
  | .domDistinctLit =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Faithful.Model.sat_distinct,
        .test "test/GuardOpenGen.lean" "litSort_everyH", .test "test/GuardOpenGen.lean" "lit_c3"],
      invariant := [``KCore.Faithful.distinctSorts, ``KCore.Guards.Fam.litDistinctSorts, ``KCore.Semantics.litSort],
      note := "distinct values of Int, Bool, KConfigVar, Float, String and Bytes denote distinct elements: the builtin prose gives these sorts their literals as values, and K's values are distinct where they differ; no sentence of the text states it. For every H it holds in the value model of c.withHooks H (family_model_everyH). It reads the interpretation only through which terms are values of the sort (c.sortOf). Where the sort holds only literals (Semantics.litSort, decided on the data: no constructor, overloading symbol, injection or open generator ends at it, and it is no token, byte, collection or carrier sort), a value of it is a domain value and is one at every H (litSort_everyH, for every semantics), so there no H separates the readings and no open generator's application is a value of the sort; the six sorts are such on c3-ctor-assoc, which has an open generator (lit_c3). Where one of the six does not hold only literals, no H separates the readings where no parameter is an open generator (Semantics.sortOf_withHooks), and nothing is stated here otherwise. No companion: a model of Γ without the piece, in which two literals denote one element, is not built" }
  | .domDistinctLib =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Faithful.Model.sat_distinct,
        .decl ``KCore.Semantics.sortOf_withHooks_rawFree, .decl ``KCore.Semantics.sortOf_withHooks],
      companion := [.test "test/GuardOpenGen.lean" "distinct_open_reached"],
      invariant := [``KCore.Faithful.distinctSorts, ``KCore.Semantics.sortOf, ``KCore.Semantics.keepsRaw],
      note := "distinct values of one sort denote distinct elements at the library's token and byte sorts, every collection sort and the sorts hooked to a library carrier (the rest of distinctSorts): a token's value is its literal, a collection's its entries or elements, a carrier's its carrier's value, by the builtin prose; no sentence of the text states it. For every H it holds in the value model of c.withHooks H (family_model_everyH). It reads the interpretation only through which terms are values of the sort (c.sortOf): a term that applies no open generator is a value of the same sort at every H (Semantics.sortOf_withHooks_rawFree), so where no parameter is an open generator no H separates the readings (Semantics.sortOf_withHooks); a collection one of whose elements applies an open generator is a value exactly where H leaves that application raw, and there the point is reached, on c3-ctor-assoc (distinct_open_reached): under the associative normal form, where Γ has a model, ListItem(inj(plus(.E, .E))) is a value of List and its distinctness from ListItem(inj(.E)) is a premise of Γ; under an H that answers .E at plus, where Γ has a model, it is no value and no model of Γ satisfies that item (the two lists denote one element), so the item stated whatever H would leave Γ without a model there; that H gives plus a value at every argument list (total_E). A model of Γ without the piece is not built" }
  | .domCollNoJunk =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Faithful.Model.sat_collNoJunk],
      invariant := [``KCore.Faithful.collNoJunk, ``KCore.Semantics.allColls],
      note := "every element of a collection sort (the library's Map, Set and List, and the definition's own) is built from its unit by adding elements one at a time: the builtin prose of the collections (a map a finite map, a list a finite sequence, a set a finite set), which no sentence of the text states (a cell collection's no-junk sentence applies a head Γ lacks). For every H it holds in the value model of c.withHooks H (family_model_everyH). No companion: it reads no interpretation; a model of Γ without it, with a collection element no value denotes, is not built" }
  | .collAxioms =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.family_model_everyH, .decl ``KCore.Faithful.Model.satCollsGoal,
        .decl ``KCore.Faithful.setColl_idem_refuted_text],
      companion := [.test "test/SetIdemColl.lean" "own_idem_refuted_99"],
      invariant := [``KCore.Faithful.collAxioms, ``KCore.Faithful.ΓColls],
      note := "four map, five list and four set axioms per collection sort, the definition's own included: what the unit, element and concatenation symbols are on elements that need not be values' elements, written from the builtin prose of the collections, not read from the text's axioms; they make a map pattern hold of a value only where it matches it (FaithfulColl.lean, step_sound_stage4). For every H they hold in the value model of c.withHooks H (family_model_everyH). The point is reached at a definition's own set collection: for every H, Γ's set items refute the idempotence sentence kompile writes for it (setColl_idem_refuted_text; own_idem_refuted_99 on starinit's sentence 99). The model of the other parts in which a map pattern holds of a map it does not match is described in FaithfulColl.lean, not built" }
  | .fallbackSilent =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.silent_undetermined, .decl ``KCore.Guards.Fam.gamma_silent_everyH],
      companion := [.test "test/HooksBytes.lean" "undetermined", .test "test/HooksInt.lean" "undetermined"],
      invariant := [``KCore.Semantics.fallback, ``KCore.silent],
      note := "at a silent point of an interpreted symbol, where the builtin prose gives no value (silent), the interpretation's value of the result sort, ⊥ where it gives none: the text says nothing there, so the value is the interpretation's. For every H, Γ holds that graph (gamma_silent_everyH), and over all H it entails neither ⊥ nor a value there (silent_undetermined, every semantics with coreOK; per hook in test/Hooks*.lean)" }
  | .fallbackRest =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.rest_undetermined, .decl ``KCore.Guards.gamma_rest],
      companion := [.decl ``KCore.Guards.RestOpen.F0_undetermined],
      invariant := [``KCore.Semantics.fnRest, ``KCore.Fails],
      note := "at values of a function's argument sorts where every clause fails, the function's rest, from the interpretation, ⊥ where it is undefined: the text states no value there (a function with no applying equation is undetermined at that point). Γ holds it under the guard that no clause applies in the model (gamma_rest, fallbackEquation), and at a function without clauses, where the guard always holds, over all H it entails neither ⊥ nor a value there (rest_undetermined, every semantics with coreOK); the point is reached at a function with no clause (F0_undetermined)" }
  | .fnEquations =>
    { status := .stated,
      guard := [.test "test/TieEns.lean" "fns_from_text", .test "test/TieKimp.lean" "fns_from_text",
        .test "test/TieKkFns.lean" "fns_from_text", .test "test/TieKkOwise.lean" "ow_from_text",
        .test "test/TieKkFns.lean" "fns_positions"],
      invariant := [``KCore.Faithful.fnItems, ``KCore.Faithful.prioEquation],
      note := "the function equations, each clause under the negations of the clauses of a smaller priority: per text each item is a consequence of the translated sentence at its index (fns_from_text; on kore.k fns_from_text at 295 of the 302 positions and ow_from_text at the 7 others, the two lists being all 302 by fns_positions), kernel-checked, not pinned. The negations are the readings equationPriority and owiseAsPriority of the reading table" }
  | .ruleAxioms =>
    { status := .stated,
      guard := [.test "test/TieKimpRules.lean" "rules_from_text", .test "test/TieKkRules.lean" "rules_from_text",
        .test "test/TieEns.lean" "rule_from_text"],
      invariant := [``KCore.Faithful.ruleItems, ``KCore.Faithful.prioRuleK],
      note := "the rule axioms, each with the premise that its right side with the ensures is defined and the negations of the rules of a smaller priority: per text each is a consequence of the rule sentence at its index (rules_from_text). The premise is the reading ruleRightDefined of the reading table; the negations rest on the priority prose of the K manual" }
  | .boolClosed =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevExCases.exCases_everyH, .decl ``KCore.Guards.Fam.family_model_everyH,
        .decl ``KCore.boolClosed_modelCl],
      companion := [.decl ``KCore.Guards.DevExCases.exCases_first_Ht],
      invariant := [``KCore.Faithful.boolClosed, ``KCore.Faithful.Γcl],
      note := "every element of Bool is true or false, for a definition that reads a confined sort and whose Bool holds only its literals: the builtin prose gives Bool the two values, which no sentence states (the text's no-junk sentence of Bool is about the sort's values, not its elements). For every H it holds in the value model of c.withHooks H (family_model_everyH), and the readings existsAsCases and notAsCondition rest on it: f(b) is notBool(b) (exCases_everyH); the point is reached: with the binder read at its first instance alone, f(true) is the interpretation's (exCases_first_Ht)" }
  | .stepClosure =>
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.stepClosure_everyH, .decl ``KCore.Faithful.step_iff_model],
      companion := [.test "test/TieEns.lean" "run_neg4"],
      invariant := [``KCore.Faithful.stepClosureItem, ``KCore.Faithful.prioRuleK],
      note := "a configuration has a successor only by a rule whose left side, with its priority read, matches it, the successor in its right side: K's transition relation is the rules' and no other. Not part of Γ: soundness does not read it, and completeness and the existence of a model state it beside Γ. For every H, in every model of Γ with it, a configuration has a successor exactly where Step has one (stepClosure_everyH, from step_iff_model). The point is reached on ens: with it run(-4) has no successor (run_neg4); Γ alone states each rule's instances as successors, not that there are no others (no model of Γ with another successor is built here)" }

open KCore.Guards.Fam in
/-- **The tie classes whose direction is not the default** (neither `entailed` nor `equal`, the
directions that need no note: `Γ` entails the sentence, or its item is the sentence's
translation), each with its note or the hypothesis that stands for one, and its guard. The list
is the classes of `tieClassesOvl` in its order (`tieClassRows_exhaustive`). -/
def tieClassRows : List (String × GuardEntry) :=
  [("rewrite rule",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.ruleRightDefined_everyH, .test "test/TieEns.lean" "rule_from_text"],
      companion := [.decl ``KCore.Faithful.UndefRhsWitness.not_model_text],
      note := "weaker: ReadingNote.ruleRightDefined (the reading table's entry), Γ's item a consequence of the sentence for every H" }),
   ("priority equation",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.DevPrio.prio_gamma_of_text, .decl ``KCore.Guards.DevOwise.owise_values,
        .test "test/TieC3EqPrioNonexec.lean" "w1"],
      companion := [.decl ``KCore.Faithful.PrioTextWitness.not_model_text],
      note := "weaker: ReadingNote.equationPriority and ReadingNote.owiseAsPriority (the reading table's entries); on c3-eq-prio-nonexec's account the sentence of priority 60 entails Γ's item (w1)" }),
   ("function functional",
    { status := .guarded,
      guard := [.decl ``KCore.LibEv.fnFun_evC_withHooks, .decl ``KCore.Guards.total_of_restTotal,
        .test "test/TieBase.lean" "fnFun_at_values"],
      note := "hypothesis, no reading note: the functional sentence of a function of the semantics is owed as FnHyp, the hypothesis of sound_hyp and complete_hyp, which stands for the note. For every H where FnHyp holds it holds at values in every model of Γc (fnFun_evC_withHooks); under RestTotal a total function is total (total_of_restTotal, G5); the accounts state the sort predicates' at values (fnFun_at_values)" }),
   ("hooked functional",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.hookedFunctional_everyH, .test "test/TieKimpAtValues.lean" "fun_entailed"],
      note := "at values, no reading note: the reader reads the sentence as the library's text and Γ states the symbol's graph (the piece domHookGraph); for every H the sentence holds at values in every model of Γ (hookedFunctional_everyH); for a symbol the text declares total that has silent points (totalSilentKeys), for every H meeting silentTotal (the theorem's second disjunct), and at an H that does not meet it the sentence can fail (test/TieKkCountEmpty.lean s202_none_refuted); at values because the graph speaks of values only. On kimp's account the 47 sentences of the class are entailed so (fun_entailed)" }),
   ("collection law",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.inertListLaw_everyH, .test "test/TieKimpAtValues.lean" "laws_entailed"],
      note := "at values: InertReason.collectionLaw (the reading table's entry); on kimp's account the nine sentences of the class are entailed at values (laws_entailed)" }),
   ("library",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.library_everyH, .test "test/TieKimpAtValues.lean" "lib_entailed",
        .test "test/TieEns.lean" "lib166"],
      note := "at values, no reading note: an equation or a lemma of the builtin library over symbols Γ interprets, read as the library's text; where its sides have equal values it holds at values in every model of Γ, for every H (library_everyH). On kimp's account the 82 sentences of the class are entailed so (lib_entailed); ens's 166 (lib166)" }),
   ("set idempotence",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.setIdem_gamma, .decl ``KCore.Guards.setIdem_everyH],
      companion := [.test "test/TieEns.lean" "idem_refuted"],
      note := "refuted: UnreadReason.setIdempotence (the reading table's entry, G7); a known case of trusted base (4): the builtin prose's sets are nilpotent" }),
   ("set-variable lemma",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.setVarLemma_everyH, .test "test/LibSetVarCeil.lean" "ceil126_at"],
      companion := [.test "test/LibEvCeilEns.lean" "refuted"],
      note := "refuted, no reading note: a definedness lemma of K's builtin files over set variables, which contradicts the hooks' graphs at a set of two values (for every H, setVarLemma_everyH; ens's 126, ceil126_at) and holds at sets of at most one value; a known case of trusted base (4), recorded, not a failing tie" }),
   ("function law",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.fnLaws_everyH, .test "test/TieE2FnAssoc.lean" "law_account"],
      note := "hypothesis, no reading note: a law sentence of a function is read as a law of the function at values and owed as FnLaws, which stands for the note; for every H meeting it, the value model satisfies Γc, the step's closure and each law's sentence (fnLaws_everyH). On e2-fn-assoc's account (law_account)" }),
   ("open generator functional",
    { status := .guarded,
      guard := [.decl ``KCore.open_undetermined, .test "test/TieC3CtorAssoc.lean" "open_functional_not_item"],
      note := "hypothesis, no reading note: the functional sentence of an open generator is owed as OpenTotal, which stands for the note: its value is the interpretation's, and over all H Γ entails neither ⊥ nor a value at an open generator's application (open_undetermined). On c3-ctor-assoc's account (open_functional_not_item)" }),
   ("parameter functional",
    { status := .guarded,
      guard := [.decl ``KCore.fnHyp_withHooks, .decl ``KCore.ParamSchema.param_undetermined,
        .test "test/TieC3HookOnlyParamTotal.lean" "paramfunctional_account"],
      note := "hypothesis, no reading note: the functional sentence of a parameter the text declares total is read as that declaration and owed as ParamsTotal, which stands for the note: under ParamsTotal at H, FnHyp holds at c.withHooks H (fnHyp_withHooks); over all H Γ entails neither ⊥ nor a value at the parameter (param_undetermined). On c3-hook-only-param-total's account (paramfunctional_account)" }),
   ("parameter lemma",
    { status := .guarded,
      guard := [.decl ``KCore.ParamSchema.param_undetermined, .decl ``KCore.Guards.rest_undetermined,
        .test "test/TieE6ParamInt.lean" "paramlemma_account"],
      note := "hypothesis: InertReason.simplification (the reading table's entry): a lemma whose truth at values reads a value the interpretation gives (a parameter's, a function's rest, a hook's open point), owed as a hypothesis on H at values; over all H Γ determines none of those values (param_undetermined, rest_undetermined). On e6-param-int's account (paramlemma_account)" }),
   ("user lemma at values",
    { status := .guarded,
      guard := [.decl ``KCore.Guards.Fam.library_everyH, .decl ``KCore.Guards.ProjK.inverse_holds],
      note := "at values: InertReason.simplification (the reading table's entry): a user's lemma that rests on an interpreted symbol's graph, shown at values as a library equation is (library_everyH). No account of a tie file lists a sentence of the class" }),
   ("no direction",
    { status := .readerTest,
      guard := [.test "test/TieBase.lean" "absent_closed", .test "test/TieEns.lean" "absent_proj_below"],
      note := "a sentence that applies a symbol Γ does not have: the reading leaves it out (UnreadReason's reasons where one applies, or the class itself), and the account decides that the class holds exactly the sentences applying a head Γ lacks (account_absent, absent_closed); no value of Γ is at stake" })]

/-- The classes of `tieClassesOvl` whose direction is neither `entailed` nor `equal`. -/
def nonDefaultClasses : List String :=
  (tieClassesOvl.filter fun p => !(p.2 == .entailed || p.2 == .equal)).map (·.1)

/-- The class table has one row per non-default class, in `tieClassesOvl`'s order: a class added
to `tieClassesOvl` with another direction, or a row for a default class, fails this file. -/
theorem tieClassRows_exhaustive : tieClassRows.map (·.1) = nonDefaultClasses := by decide
-- table:end

def readingNotes : List ReadingNote :=
  [.reflectionAsOwn, .streamRule, .ruleRightDefined, .projectionDomainAsClause, .orSplit, .topAsVariable,
   .existsAsVariable, .andAsEnsures, .andTermsWeaker, .andTermsCut, .bottomAsEnsures, .orBottom, .orAsCases, .existsAsCases, .predicateAtBool, .andAtBool,
   .requiresOrSplit, .setVarInDropped, .keyFunctionAsMember, .equationPriority, .owiseAsPriority,
   .owiseDisjunctNarrower, .identityAlias, .existsRenamedApart, .existsDropped,
   .overloadFunction, .tokKItem,
   .notAsCondition, .andUnderAppCut, .connectiveCut, .lhsAndCut, .existentialClause,
   .existsBindsNothing]

def inertReasons : List InertReason :=
  [.import, .claim, .simplification, .distinctCtors, .injectivity, .noJunk, .collectionLaw,
   .parametricFunctional, .vacuousLeft, .vacuousLeftAtBool]

def unreadReasons : List UnreadReason :=
  [.erratum .cellCollectionNoJunk, .cellCollectionInjection, .macroUnused, .parametricUnused, .setIdempotence, .overloadConfusion,
   .noSortPredicate]

/-- REVIEW-RN finding 7's readings without a note, and the constructor each has now. -/
def unnoted : List (String × ReadingNote) :=
  [("the rule axiom's premise ⌈rhs ∧ ens⌉", .ruleRightDefined),
   ("a key function read as a requires", .keyFunctionAsMember),
   ("the priority form of a function's equations", .equationPriority),
   ("[owise] as priority 200", .owiseAsPriority)]

open KCore.Guards.Fam in
def gammaFamilies : List GammaFamily :=
  [.sigEncoding, .sigOwn, .sigRegistry, .sigNext, .sigDv, .consItems, .domHookGraph, .domParamGraph,
   .domValElem, .domDistinctLit, .domDistinctLib, .domCollNoJunk, .collAxioms, .fallbackSilent,
   .fallbackRest, .fnEquations, .ruleAxioms, .boolClosed, .stepClosure]

example : readingNotes.Nodup ∧ inertReasons.Nodup ∧ unreadReasons.Nodup ∧ gammaFamilies.Nodup := by decide

-- The three lists hold every constructor (with `Nodup`, each once), so the printed table is the
-- whole of each `match`.
run_cmd do
  let env ← getEnv
  for (ind, n) in [(``ReadingNote, readingNotes.length), (``InertReason, inertReasons.length),
      (``UnreadReason, unreadReasons.length), (``KCore.Guards.Fam.GammaFamily, gammaFamilies.length)] do
    let some (.inductInfo i) := env.find? ind | throwError "guards: no inductive {ind}"
    unless i.ctors.length == n do
      throwError "guards: {ind} has {i.ctors.length} constructors, its list {n}"

/-- A type with a binder of type `HookParams` (an `∀ H`, possibly after other binders). -/
def hasHookBinder : Expr → Bool
  | .forallE _ t b _ => t.isConstOf ``KCore.HookParams || hasHookBinder b
  | _ => false

-- C6's literal form: an entry is `guarded` only where one of its guards is a declaration whose type
-- quantifies over `H : HookParams` and states something about `Semantics.withHooks` (a statement
-- about `c.withHooks H` for every H). A pointer into another test file is not checked here, so it
-- never makes an entry guarded alone.
run_cmd do
  let env ← getEnv
  let everyH := fun (n : Name) => match env.find? n with
    | some ci => hasHookBinder ci.type && (ci.type.find? (·.isConstOf ``KCore.Semantics.withHooks)).isSome
    | none => false
  let entries : List (String × GuardEntry) :=
    readingNotes.map (fun r => (reprStr r, readingNote r)) ++
    inertReasons.map (fun r => (reprStr r, inertReason r)) ++
    unreadReasons.map (fun r => (reprStr r, unreadReason r))
  let more : List (String × GuardEntry) :=
    gammaFamilies.map (fun f => (reprStr f, gammaFamily f)) ++ tieClassRows
  for (ctor, e) in entries ++ more do
    if let .guarded := e.status then
      unless e.guard.any (fun | .decl n => everyH n | .test _ _ => false) do
        throwError "guards: {ctor} is marked guarded, but no guard of it is a declaration stated about c.withHooks H for every H : HookParams"
  -- the families table and the class table have no pending entry, and a stated piece names the
  -- theorems that say the translation holds it
  for (ctor, e) in more do
    if let .pending _ := e.status then
      throwError "guards: {ctor} is pending; the families and class tables admit no pending entry"
    if let .stated := e.status then
      if e.guard.isEmpty then throwError "guards: {ctor} is stated with no pointer"

/-- REVIEW-RN section 3's minimum (DONE-0 C6, "Minimum content"), each with its guards: declarations
of this file stated about `c.withHooks H` for every `H : HookParams` (the `run_cmd` below checks each
one's form). G3 is not void: krust's text holds the selector-domain axiom (`ProjK`), K 7.1.337's
does not (`Proj.projInt_dotk_open`). G4 is per inert class (`inertReason`). -/
def minimum : List (String × List Name) :=
  [("G1", [``KCore.Guards.Ens.half_neg4_none, ``KCore.Guards.Ens.half_neg4_gamma,
      ``KCore.Guards.G1Ex.g1x_noValue_everyH, ``KCore.Guards.G1Ex.g1x_reached_everyH]),
   ("G2", [``KCore.Guards.EnsOwise.half_neg4_none, ``KCore.Guards.EnsOwise.half_neg4_gamma]),
   ("G3", [``KCore.Guards.ProjK.projInt_none_off, ``KCore.Guards.ProjK.projInt_off_gamma]),
   ("G5", [``KCore.Guards.total_of_restTotal]),
   ("G6", [``KCore.Guards.fnRest_nil_eq_paramVal_everyH]),
   ("G7", [``KCore.Guards.setIdem_gamma, ``KCore.Guards.setIdem_everyH]),
   ("rest_undetermined", [``KCore.Guards.rest_undetermined])]

run_cmd do
  let env ← getEnv
  for (g, ns) in minimum do
    for n in ns do
      let some ci := env.find? n | throwError "guards: minimum {g}: no declaration {n}"
      unless hasHookBinder ci.type && (ci.type.find? (·.isConstOf ``KCore.Semantics.withHooks)).isSome do
        throwError "guards: minimum {g}: {n} is not stated about c.withHooks H for every H : HookParams"

#eval show IO Unit from do
  for (g, ns) in minimum do IO.println s!"GUARD-MINIMUM|{g}|{";".intercalate (ns.map toString)}"

#eval show IO Unit from do
  let short := fun (s : String) => (s.splitOn "Parse.").getLast!
  for r in readingNotes do IO.println ((readingNote r).line (short (reprStr r)))
  for r in inertReasons do IO.println ((inertReason r).line (short (reprStr r)))
  for r in unreadReasons do IO.println ((unreadReason r).line (short (reprStr r)))
  for (w, r) in unnoted do IO.println s!"GUARD-UNNOTED|{w}|{short (reprStr r)}"
  for f in gammaFamilies do
    IO.println ((gammaFamily f).lineAs "GUARD-FAMILY" ((reprStr f).splitOn "GammaFamily.").getLast!)
  for (n, e) in tieClassRows do
    let dir := match tieClassesOvl.find? (·.1 == n) with
      | some (_, d) => (reprStr d).replace "KCore.TieDir." ""
      | none => "?"
    IO.println (e.lineAs "GUARD-CLASS" s!"{n} ({dir})")

end KCore.Guards.Table

-- DONE-0 C10.4 uses the native KK definition of this text.
open Lean Elab Command in
run_cmd do
  let c ← KCore.semanticsOfFile "examples/ref-kimp/RefKimp/definition.kore"
  if (KCore.KK.encDef c).isNone then
    throwError "guards: KK.encDef is none for ref-kimp"
