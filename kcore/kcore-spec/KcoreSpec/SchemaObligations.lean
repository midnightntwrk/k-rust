import KcoreSpec.TieCheck
import KcoreSpec.TieUnion
import KcoreSpec.ModelEmptyInhabited
import KcoreSpec.FallbackScalar

/-!
# Which schema premises follow from the text?

`theory` (TieCheck.lean:765) is the union of `specFull` (SpecConv.lean:1652) and the chosen readings (SpecConv.lean:1716).
`EntailsOwn` (TieCheck.lean:822) quantifies over all interpretations and drops patterns that mention a detached name.
The following classifications concern the full denotation of each remaining AML pattern.
C denotes a sufficient decidable condition, E an unconditional case, and N a missing entailment.

| Kind | Class | Sentence or obstruction |
| --- | --- | --- |
| Literal arity (Kore/Gamma.lean:176) | E | The encoding in `specFull` contains G-dv-arity at every spelling. |
| Hook graph (Faithful.lean:353–359) | C on scalar literal tuples | See the per-head classification below. |
| Parameter graph (Faithful.lean:360–365) | N | The arity of the declaration (Kore/Translate.lean:359) bounds the result. At an unimplemented non-raw parameter, `paramVal` reads the supplied interpretation (Evaluation.lean:237). No theory member assigns that interpretation to the parameter. |
| Value item (Faithful.lean:366–367) | C | At every Int, String and Bool spelling for which t405 states singleton denotation. Bytes alone need not have any literal singleton. |
| Distinctness (Faithful.lean:368–371) | C | At every pair distinguished by the Int, Bool or String sentences (Spec.lean:621,655,771). Bytes alone need not distinguish even two different byte strings. |
| Silent hook (Faithful.lean:758–762) | C | A detached head has no own graph. A retained head total on well-sorted inputs has no silent fallback instance. At a retained silent point the literal hook convention emits nothing (Spec.lean:924–934). The hook reading at foreign and cell sorts supplies only the specified nilpotence (Spec.lean:569,919). |
| Fallback equation (Faithful.lean:763–765) | C | Generated sort predicates have a clause which cannot fail (E, ModelEmptyInhabited.lean:854). For user functions, check a catch-all clause or coverage by typed pattern rows, normalized injections, integer comparison regions, or both Boolean arguments. Otherwise the priority equations (SpecConv.lean:1522,1642) leave uncovered calls open. |

## Discharged obligations

* `schemaDvArity` gives `SchemaDvArity` for every text and every spelling.
* `graph_of_literalGraphCheck` gives a positive hook or parameter graph at the checked tuple.
  `literalGraphCheck` checks the applied head's arity, the sorted equation for the proposed result, and the declared argument and result sorts.
  The equation may come from an in-reach hook declaration or a finite theory sentence. The theorem applies when the proposed result is the one returned by `hook` or `paramVal`.
* `graph_of_literalUndefinedCheck` proves the bottom graph from a written sorted undefinedness sentence and the application arity.
* `value_of_domainLiteral` and `distinct_of_domainLiterals` discharge t405 (3) at the hooked declaration, independently of written occurrences.
  `value_of_statedLiteral` and `distinct_of_statedLiterals` also apply where the text supplies the corresponding sorted sentence, including at Float and Bytes.
  `hookSpec` contains no general singleton or apartness family at Float or Bytes.
* `silentHook_not_own` eliminates the silent disjunct under `silentHooksDetached`.
  `exists_not_fails_of_functionsCovered` eliminates the equation disjunct under `functionsCovered`, using `EmptyInh.sortPreds_noFail` for generated predicates.
  `schemaFallback_of_coverage` also admits a retained head where `hook_total` rules out a missing result.
  The checks run beside the tie and inspect declarations and clause syntax.
  The in-reach FLOAT.abs countermodel in `test/SchemaFallback.lean` refutes a general discharge at silent points.

## Not entailed, and why (the claim lists these; owner, 2026-11-25)

* For `Srt.kconfigVar` and each sort in `c.lib.tokenSorts`, Γ takes one element per token and distinct elements for distinct texts under `kk:t440-hookless-token-dv#distinct-elements` (FaithOK.lean:100-102, Value.lean:169/182).
  The literal convention in kk:t405-hook-attribute (3) requires a hook attribute, so `specFull` supplies neither property at these hookless sorts.
* Value items and distinctness at Float and Bytes literals where the text writes no literal
  sentence (t405 (3) gives Float's only at literals whose values K's text states, Bytes' none).
* The parameter graph of a symbol whose hook no registry interprets (`impl = none`): no catalogue
  entry rules it yet.
* At an uncovered function call Γ writes a fallback equation (t13). A total function must have
  a value even where no clause fixes one (t14). At a silent hook call the parsed parameter selects bottom,
  even at unit bases where t202/t208 select an integer and at points without a decided row.
  See `designs/schema-fallback-silent-points.md` for every silent head and each ruling's scope. Non-literal strings at Int or Bool and non-canonical spellings are
  never named by Γ (`den` writes each value's own literal), so nothing here concerns them.

## Consistency under the census readings (L32)

The L30b census read 163 of 194 files and accepted 83, down from 88 at `fba531dee` and 84 at `d64dfa389`.
The L31 guarded census read 170 of 201 files and accepted 89 at both `13d9c2072` and L31.
L31 changed the reading named by t344’s refusal.
At L31's head `ce1a752ba` and at L32 the guarded census read 170 of the same 201 files and accepted 89.
Every sound verdict and rejection also agreed.
All 89 accepted texts now certify SortK's one-step no junk under `kk:t396-ctor-attribute-alone#constructors-for-sort`.
The table follows the original 88.

| Class and theory | Among the original 88 | Outside the original 194 files |
| --- | --- | --- |
| (i) Contradiction derived in `Spec.specFull` | 4, unsupported: kk:t190-eq-ens-total, kk:t191-eq-rhs-unbound-var, kk:t340-hook-eq-values, kk:t351-unbound-empty-sort | kk:t398-hooked-algebraic-attribute, checked on a separate kompilation |
| no model under kk:t397-functional-attribute-alone#functional-axiom | 1, unsupported: kk:t344-pred-user-equation-false, with constructors-for-sort on or off | |
| (ii) Model of `Spec.specFull` constructed | 0 | The inline identity equation `f(X) = X`, by `SingletonFunctionModel.identity_model` |
| (iii) Consistency not shown | 83, all still accepted | |

**tieCheck acceptance does not certify a model of `specFull ∪ readings` (K2 pending).** The no-model
detection (`NoModelCheck.conflictScope?`) recognises the contradictions above by their shape and is
incomplete: test/K2RiskBottom.lean appends `axiom{} \bottom{S}()` to t105's text, proves that theory
has no model under any readings (`bottom_noModel`), and shows `conflictScope?` clear on it
(`bottom_conflict_clear`); the reader refuses the text (`axiomShape`, `bottom_reader_tie_refused`),
but `tieCheck` given the original semantics returns true. test/K2RiskCellSet.lean proves
kk:t207-hook-result-sort's dedup and hook-carries contradict at any realized cell singleton
(`noModel_of_singleton`); tieCheck does not take the hook readings, so nothing excludes choosing
both. An accepted text in class (iii) may therefore have no model, and its claims are then vacuous.
At main 1f71ac473 the census accepts 91 of 201 (171 read); the table above is L32's.

`NoModelCheck.contradiction_noModel` proves the specFull rejections sound. For t190 the
written functional axiom demands a value of f even at −1, where the ensures
condition is false. For t191 the function bound conflicts with two distinct
constructor images. For t340 the hook and the equation disagree at (0, 1).
For t351 the universal equation identifies a constructor image with a disjoint
constructor. In t398 idempotency gives 1 at (1, 1) and subtraction gives 0.

For kk:t344-pred-user-equation-false, the functional-axiom reading supplies the functionality of `dotk` and `kseq`.
This gives an element of `kseq(inj(pair(x,y)), dotk())` at which the generated predicate equation requires true and the user equation requires false.
`NoModelTexts.predicateSequence_noModel` proves the fixture contradiction for every theory choosing that reading.

## Positive hook graphs at literal tuples

For every row marked proved, `graph_of_scalarHook` applies at **every** correctly typed literal tuple where `hook` returns a value.
The declaration must match the executor's symbol and signature, be in t405's reach and translate as a symbol.
`scalarHookHead` checks these facts, the nullary sorts and the declaration's AML arity once for the head.
The spelling of each argument and of the result is unrestricted.
`Spec.hookLitAxiom?` (Spec.lean:534) builds the equation, and `hook_sorted` applied in the fixed signature ensures that a successful answer is representable at its scalar result sort.
The families below enumerate `hookTable` (Hooks.lean:830) by their entries in `regHookNames` (FixedSignature.lean:700).

| Heads | Positive literal graph from hookSpec |
| --- | --- |
| All registered BOOL.*, INT.*, FLOAT.* and STRING.* attributes | Proved |
| All registered BYTES.* except bytes2int and int2bytes | Proved, including the nullary empty byte string |
| BYTES.bytes2int, BYTES.int2bytes | Endianness or Signedness is a constructor argument outside the literal signature |
| freshInt, floatIsInfinite, floatSqrt, floatNe, string2Bool, bool2String | No corresponding attribute in `regHookNames`; a library equation has a different source |
| KEQUAL.eq, KEQUAL.ne | Arguments have sort K |
| All MAP.*, SET.*, LIST.*, RANGEMAP.* | The arguments or result include a collection or another nonliteral sort. SET.concat nilpotence and collection conventions state only particular laws |
| KEQUAL.ite | `iteBranch_of_decl` and `iteBranch_at` give both sorted branches. This parametric head has no fixed `hookSigs` entry |

## Why the head and parameter check cannot imply SchemaDomains

Take empty readings and the text `[] module M hooked-sort SortBytes{} [hook{}("BYTES.Bytes")] endmodule []`.
Use the fixed registry with empty library, user declarations and parameters.
Every fixed hook head is detached. Bytes is retained, admits the tokens "" and "a", and belongs to `distinctSorts`.
The value and apartness patterns mention only the retained sort and encoding symbols.
Neither is a collection no-junk pattern.

Use a one-element AML universe with the total application relation.
Interpret every encoding symbol as the full singleton except next and every literal tag, which denote the empty set.
The sort code, Bytes code and inhabitant may coincide. The sort fixed point is the singleton, the carrier is nonempty, and definedness and sorted ceil are total.
Every literal arity holds. Empty next satisfies the step items, next arity and the no-rule closure.
There are no written axioms, symbol declarations, other domain conventions or selected readings.
In particular `bytesDomain` (Spec.lean:835–863) contributes no sentence.
The empty byte string denotes nothing, falsifying its value item.
Alternatively give all literal tags the full singleton. The same theory holds, and "" and "a" overlap, falsifying distinctness.
Thus `domainHeadsCovered` measures the requested syntactic condition, while `SchemaDomains` remains a hypothesis.

## Historical countermodel for the finite literal encoding

The interpretation below witnesses the L29 gaps before universal arity entered `specFull`.
The extra element ω now violates G-dv-arity at "4" and "5".
Removing ω from the literal denotations preserves the parameter and fallback counterexamples.

Take empty reading lists and the following module, with no axioms, aliases or other declarations.

```kore
[]
module M
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol Lbl'UndsXor-'Int'Unds'{}(SortInt{},SortInt{}) : SortInt{} [hook{}("INT.pow")]
  hooked-symbol p{}() : SortInt{} [hook{}("USER.p")]
  symbol f{}() : SortInt{} [function{}()]
endmodule []
```

Use the fixed registry names, ordinary Int literals, a nullary non-raw parameter `p` with no implementation,
a nullary Int function `f` with no clauses, and `HookParams.none`.
These specify the fields used by the witnesses. For example take the empty library, user sorts, subsorts,
constructors and rules, number `f,p` consecutively from `nRegSyms`, and use K as the program sort.
By TieCheck.lean:72–86 the power head and Int sort are retained. The names of `p` and `f` are fresh.
The arity pattern mentions only encoding symbols. None of the domain witnesses is a collection no-junk pattern.

Use distinct AML elements for the Sort code, the Int code, every integer, a further element ω, and the operator tags and their proper partial applications.
The inhabitants operation sends the Sort code to the singleton Int code and the Int code to the integers.
Interpret the AML definedness tag applied to any element as the whole universe.
The sorted ceil at (Int, Int) sends each integer to the integer carrier. Next is empty.
Each literal tag applied to Int denotes its parsed integer if there is one, and the empty set otherwise,
with one addition: the spellings "4" and "5" each also denote ω.
Interpret power on integers as integer exponentiation at nonnegative exponents and as 0 at negative exponents.
Give it empty output on other inputs. Both nullary symbols denote 0.
Represent each curried operation by its own tag and fresh partial applications, with the indicated sets at saturation.
All other symbol denotations and application triples are empty.

G-sort, G-nonempty and G-sorts hold since Int is the only sort and has inhabitants.
The three declared arities hold on their argument carriers. G-ceil and definedness hold by construction.
There are no written literals for G-dv-arity. Empty next satisfies the sorted step, its arity and the empty-rule closure (SpecConv.lean:928,1594,1628).
There is no addition or subtraction declaration for the Int fixed point (Spec.lean:651,756).
The remaining Int sentences compare only the integer parts of literal denotations, including at alternative spellings.
At every tuple the positive power equation likewise compares the integer parts, and the extra argument ω produces no result.
Negative exponents are silent (Hooks.lean:202,992). This accounts for `hookSpec`, the finite conventions and the readings.

* **Arity, value, distinctness.** At Int the literal "4" contains ω and has two elements. The distinct values 4 and 5 overlap at ω.
* **Hook graph.** The AML left side at (2, 2) contains just 4. Its required right side also contains ω.
* **Parameter graph.** `paramVal p [] = none` requires the empty set, while `p` denotes 0.
* **Silent hook.** At (2, −1) the chosen fallback is empty, while the model gives 0.
* **Fallback equation.** At the empty tuple all clauses of `f` fail vacuously. Instantiate the sentence at result-sort variable Int.
  The negated empty disjunction and the argument premise both hold, and the required equality of 0 with sorted bottom fails.

These are counterexamples to entailment from the stated theory. They require no claim about acceptance by the finite tie checker.
-/

set_option autoImplicit false

namespace KCore.TieCheck

open ML Faithful KoreAML

variable {Rs : List Spec.ReadingId} {Cs : List Spec.ConvReading} {Hs : List Spec.HookReadingId}
    {k : Kore.Definition} {c : Semantics}

private theorem theory_signature {it : Item} (h : it ∈ (Theory.ofDefinition k).signature) :
    theory Rs Cs Hs k it.pat :=
  .inl (specFull_of_mem (List.mem_append_left _ (List.mem_append_left _ h)))

private theorem theory_hookSpec {φ : P} (h : Spec.hookSpec k φ) : theory Rs Cs Hs k φ :=
  .inl (.inr (.inl h))

private theorem theory_ceilDef (k : Kore.Definition) : theory Rs Cs Hs k ceilDefItem.pat := by
  apply theory_signature
  simp only [Theory.ofDefinition, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact .inl (.inl (.inr (.inr trivial)))

/-- The signature collects literals before the theory filters the written axioms. -/
def writtenLiteral (k : Kore.Definition) (lit : String) : Bool :=
  k.axiomDecls.any fun ad => (dvLitsOf ad.ax.pattern).contains lit

/-- At a written literal the arity is itself a premise, for every choice of readings. -/
theorem dvArity_of_writtenLiteral {lit : String} (h : writtenLiteral k lit = true) :
    theory Rs Cs Hs k (dvArityItem lit).pat := by
  apply theory_signature
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨lit, List.mem_eraseDups.mpr ?_, rfl⟩
  simpa [writtenLiteral, List.any_eq_true, List.mem_flatMap] using h

/-- The encoding bounds every spelling in every model of the text. -/
theorem schemaDvArity : SchemaDvArity Rs Cs Hs k c := by
  intro M _ I hI φ hφ _
  exact hI φ (.inl (.inr (.inr (.inr (.inl hφ)))))

/-- Every fixed hook capable of a silent point has a detached head in this text. -/
def silentHooksDetached (k : Kore.Definition) : Bool :=
  let ds := detSyms k
  hookSigs.all fun sig => !silentKey sig.name || ds.contains sig.name

private theorem hookGraph_not_own {sig : CtorSig} (hs : sig ∈ hookSigs)
    (hd : sig.name ∈ detSyms k) (vs : List GroundTerm) (rhs : P) :
    own k c (KoreAML.den (symApp c sig.name (GroundTerm.koreList c vs)) ≡ rhs) = false := by
  have hn : DetachedB.isName c (detSorts k) (detSyms k) (.symbol (c.symName sig.name)) = true :=
    DetachedB.isName_iff.mpr (.inr ⟨sig.name, hd, rfl⟩)
  unfold own
  rw [DetachedB.clean_eq, symApp_noInst (hook_noInst_irs hs)]
  change (DetachedB.clean c _ _ (KoreAML.den (KoreAML.ap _ _)) && _) = false
  rw [DetachedB.clean_ap, hn]
  rfl

/-- Under the head check, the left side of a silent graph already mentions a detached name. -/
theorem silentHook_not_own (h : silentHooksDetached k = true) {sig : CtorSig} (hs : sig ∈ hookSigs)
    {vs : List GroundTerm} (hp : silent sig.name vs = true) (rhs : P) :
    own k c (KoreAML.den (symApp c sig.name (GroundTerm.koreList c vs)) ≡ rhs) = false := by
  have hd : sig.name ∈ detSyms k := by
    simpa [silentKey_of_silent hp] using List.all_eq_true.mp h sig hs
  exact hookGraph_not_own hs hd vs rhs

/-- A retained silent key needs no fallback if the fixed hook returns a value on every
well-sorted tuple. In particular this covers Bytes2Int at the checked BYTES enum shapes. -/
def silentHooksCovered (k : Kore.Definition) (c : Semantics) : Bool :=
  let ds := detSyms k
  let shapes := c.shapesOK
  hookSigs.all fun sig =>
    !silentKey sig.name || ds.contains sig.name || (shapes && !partialHooks.contains sig.name)

/-- Detect an own bottom graph of the silent disjunct at these exact arguments.
A missing hook answer alone does not suffice: the parameter can give a sorted value. -/
def silentBottomAt (k : Kore.Definition) (c : Semantics) (f : KCore.Sym) (vs : List GroundTerm) : Bool :=
  (lookupSig hookSigs f).any (fun sig => c.sortsOf vs == some sig.args) &&
    hook f vs == some none && silent f vs && (c.fallback f vs).isNone &&
    own k c (KoreAML.den (symApp c f (GroundTerm.koreList c vs)) ≡ ⊥)

/-- A single model of the text giving the application an element refutes the schema
when the parsed semantics claims an own bottom graph at the same point. -/
theorem not_schemaFallback_of_silentValue {f : KCore.Sym} {vs : List GroundTerm}
    (h : silentBottomAt k c f vs = true) {M : Type} [Inhabited M]
    {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    {e : Valuation M} {a : M} (hv : (KoreAML.den (symApp c f (GroundTerm.koreList c vs))).interpret I e a) :
    ¬ SchemaFallback Rs Cs Hs k c := by
  obtain ⟨⟨⟨⟨hs, hn⟩, hp⟩, hfb⟩, ho⟩ := (by simpa only [silentBottomAt, Bool.and_eq_true,
    Option.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using h)
  obtain ⟨sig, hk, hvs⟩ := hs
  obtain ⟨hmem, rfl⟩ := lookupSig_spec hk
  intro hschema
  have hitem : ΓFallback c (KoreAML.den (symApp c sig.name (GroundTerm.koreList c vs)) ≡ ⊥) :=
    .inl ⟨sig, vs, hmem, hvs, hn, hp, by rw [hfb]⟩
  have empty := hschema M inferInstance I hI _ hitem (fun s hs hd => DetachedB.clean_spec ho ⟨s, hs, hd⟩)
  exact ((interp_equal (defOK_of (sat_definedness hI))).mp (empty e a) a).mp hv

/-- A nullary unconditional clause, or an unconditional clause with the sole argument X of its sort. -/
def coversFnArgs (fn : Fn) (cl : Clause) : Bool :=
  cl.req.isNone && cl.pre.isTop &&
    match fn.args, cl.pats with
    | [], [] => cl.leftVars.isEmpty
    | [s], [.var 0] => cl.vars == [s]
    | _, _ => false

/-- Unconditional, well-sorted pattern rows with distinct variables.
Only the variables of the left side need a binding to rule out failure. -/
def fallbackRows (c : Semantics) (fn : Fn) : List (List Term) :=
  (fn.clauses.filter fun cl =>
    cl.req.isNone && cl.pre.isTop &&
    sortsOfTerms c.patCtxAll cl.vars cl.pats == some fn.args &&
    nodup (varOccsList cl.pats)).map (·.pats)

private theorem mem_fallbackRows {fn : Fn} {r : List Term} (h : r ∈ fallbackRows c fn) :
    ∃ cl ∈ fn.clauses, cl.req = none ∧ cl.pre = .top ∧
      sortsOfTerms c.patCtxAll cl.vars cl.pats = some fn.args ∧
      (varOccsList cl.pats).Nodup ∧ cl.pats = r := by
  obtain ⟨cl, hc, rfl⟩ := List.mem_map.mp h
  obtain ⟨hm, hrow⟩ := List.mem_filter.mp hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hrow
  obtain ⟨⟨⟨hr, hp⟩, ht⟩, hn⟩ := hrow
  exact ⟨cl, hm, hr, Cond.eq_top_of_isTop hp, ht, nodup_of_eq_true hn, rfl⟩

private theorem exists_not_fails_of_row {fn : Fn} {r : List Term} {vs : List GroundTerm}
    (hr : r ∈ fallbackRows c fn) (hm : RowMatches c r vs) (hvs : c.sortsOf vs = some fn.args) :
    ∃ cl ∈ fn.clauses, ¬ Fails c vs cl := by
  obtain ⟨cl, hc, hreq, hpre, hp, hn, rfl⟩ := mem_fallbackRows hr
  obtain ⟨σ, hkeys, hm, hs⟩ := rowMatches_subst hm hp hvs hn
  refine ⟨cl, hc, EmptyInh.not_fails_of hreq hpre (σ := σ) ?_ hm⟩
  intro i hi s hiSort
  have hiKey : i ∈ σ.map (·.1) := by
    simpa [hkeys, Clause.leftVars, Clause.condVars, hreq, hpre, varOccsCond] using hi
  obtain ⟨v, hv, hmem⟩ := lookup_of_mem_keys σ hiKey
  obtain ⟨_, hsort, hvSort⟩ := hs _ hmem
  exact ⟨v, hv, Option.some.inj (hsort.symm.trans hiSort) ▸ hvSort⟩

/-- An injected variable at an intermediate sort also matches injections from below it. -/
private def injectedVar (c : Semantics) (a b : Srt) (cl : Clause) : Bool :=
  cl.req.isNone && cl.pre.isTop && cl.vars.any fun d =>
    cl.vars == [d] && c.subsorts.contains (d, b) && (a == d || c.subsorts.contains (a, d)) &&
      Term.beqList cl.pats [.inj d b (.var 0)]

private theorem injectedVar_sound {a b : Srt} {cl : Clause} {w : GroundTerm}
    (hr : injectedVar c a b cl = true) (hw : c.sortOf w = some a) (hi : w.isInj = false) :
    ¬ Fails c [.inj a b w] cl := by
  simp only [injectedVar, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, List.contains_iff_mem] at hr
  obtain ⟨⟨hreq, hpre⟩, d, _, ⟨⟨hd, _⟩, hsub⟩, hp⟩ := hr
  have bind (v : GroundTerm) (hv : c.sortOf v = some d)
      (he : injNormal d b v = .inj a b w) : ¬ Fails c [.inj a b w] cl := by
    refine EmptyInh.not_fails_of hreq (Cond.eq_top_of_isTop hpre) (σ := [(0, v)]) ?_ ?_
    · intro i _ t ht
      rw [hd] at ht
      cases i with
      | zero => cases ht; exact ⟨v, rfl, hv⟩
      | succ => simp at ht
    · rw [Det.Term.beqList_sound hp, ← he]
      exact .cons (.inj (.var rfl)) .nil
  rcases hsub with rfl | hsub
  · exact bind w hw (injNormal_of_not_inj hi)
  · exact bind (.inj a d w) (sortOf_inj.mpr ⟨hsub, hi, hw, rfl⟩) rfl

private def injectedCtor (a b : Srt) (k : CtorSig) : List Term :=
  [.inj a b (.app k.name ((List.range k.args.length).map Term.var))]

private theorem varsMatch (is : List Nat) (ws : List GroundTerm) (h : is.length = ws.length) :
    RowMatches c (is.map Term.var) ws := by
  induction is generalizing ws with
  | nil => cases ws <;> simp_all; exact .nil
  | cons i is ih =>
    cases ws with
    | nil => simp at h
    | cons w ws => exact .cons .var (ih _ (by simpa using h))

/-- At a sort generated only by injections the injected core is never another injection.
Cover it with a variable at an intermediate sort or with rows for all its constructors. -/
def injectionsCovered (c : Semantics) (fn : Fn) : Bool :=
  fn.args.any fun b => fn.args == [b] && c.enumerable b && c.ctorSigs.all (·.result != b) &&
    c.subsorts.all fun (a, t) => t != b || fn.clauses.any (injectedVar c a b) ||
      (c.enumerable a && c.ctorSigs.all fun k => k.result != a ||
        (fallbackRows c fn).any (Term.beqList (injectedCtor a b k)))

theorem injectionsCovered_sound {fn : Fn} {vs : List GroundTerm} (h : injectionsCovered c fn = true)
    (hvs : c.sortsOf vs = some fn.args) : ∃ cl ∈ fn.clauses, ¬ Fails c vs cl := by
  simp only [injectionsCovered, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨b, _, ⟨⟨ha, he⟩, hct⟩, hall⟩ := h
  obtain ⟨v, rfl, hv⟩ := EmptyInh.sortsOf_single (ha ▸ hvs)
  rcases enumerable_value he hv with ⟨f, ws, k, _, hk, hr, _⟩ | ⟨a, w, rfl, hab, hw, hi⟩
  · exact (hct k (lookupSig_spec hk).1 hr).elim
  rcases hall (a,b) hab with (hne | ⟨cl, hc, hrow⟩) | ⟨hea, hctors⟩
  · exact (hne rfl).elim
  · exact ⟨cl, hc, injectedVar_sound hrow hw hi⟩
  rcases enumerable_value hea hw with ⟨f, ws, k, rfl, hk, hr, hws⟩ | ⟨_, _, rfl, _⟩
  · obtain ⟨km, rfl⟩ := lookupSig_spec hk
    obtain ⟨r, hr', hpat⟩ := (hctors k km).resolve_left (not_not_intro hr)
    rw [← Det.Term.beqList_sound hpat] at hr'
    apply exists_not_fails_of_row hr' _ hvs
    exact .cons (.inj (.ctor (by simp [Semantics.isCtor, hk])
      (varsMatch _ _ (by simpa using (sortsOf_length hws).symm)))) .nil
  · cases hi

/-- A single catch-all clause, exhaustive constructor/injection rows, or exhaustive unary scalar guards. -/
def functionArgsCovered (c : Semantics) (fn : Fn) : Bool :=
  fn.clauses.any (coversFnArgs fn) || c.covers (Semantics.coverFuel fn) fn.args (fallbackRows c fn) ||
    (injectionsCovered c fn || FallbackScalar.intCovered c fn || FallbackScalar.boolCovered c fn)

/-- User functions have covering clauses. Generated predicates are covered by construction. -/
def functionsCovered (c : Semantics) : Bool :=
  c.fns.all (functionArgsCovered c)

private theorem exists_not_fails_of_catchAll {fn : Fn} {vs : List GroundTerm}
    (hvs : c.sortsOf vs = some fn.args) (h : fn.clauses.any (coversFnArgs fn) = true) :
    ∃ cl ∈ fn.clauses, ¬ Fails c vs cl := by
  obtain ⟨cl, hc, hcover⟩ := List.any_eq_true.mp h
  refine ⟨cl, hc, ?_⟩
  simp only [coversFnArgs, Bool.and_eq_true, Option.isNone_iff_eq_none] at hcover
  obtain ⟨⟨hr, ht⟩, hargs⟩ := hcover
  have hpre := Cond.eq_top_of_isTop ht
  split at hargs
  · next ha hp =>
    rw [ha] at hvs
    rw [EmptyInh.sortsOf_nil_of hvs]
    exact EmptyInh.not_fails_nil hp (List.isEmpty_iff.mp hargs) hr hpre
  · next s ha hp =>
    rw [ha] at hvs
    obtain ⟨v, rfl, hv⟩ := EmptyInh.sortsOf_single hvs
    exact EmptyInh.not_fails_var (beq_iff_eq.mp hargs) hp hr hpre hv
  · contradiction

/-- At every well-sorted tuple there is a clause that cannot fail, so the equation disjunct has no witness. -/
theorem exists_not_fails_of_functionsCovered (h : functionsCovered c = true)
    {fn : Fn} (hf : fn ∈ c.allFns) {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args) :
    ∃ cl ∈ fn.clauses, ¬ Fails c vs cl := by
  rcases List.mem_append.mp hf with hu | hg
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h fn hu) with hpat | hscalar
    case inr =>
      rcases Bool.or_eq_true_iff.mp hscalar with hj | hb
      · rcases Bool.or_eq_true_iff.mp hj with hj | hi
        · exact injectionsCovered_sound hj hvs
        · exact FallbackScalar.intCovered_sound hi hvs
      · exact FallbackScalar.boolCovered_sound hb hvs
    rcases Bool.or_eq_true_iff.mp hpat with hcl | hrows
    · exact exists_not_fails_of_catchAll hvs hcl
    · have ht : ∀ r ∈ fallbackRows c fn, ∃ vars, RowTyped c vars fn.args r := by
        intro r hr
        obtain ⟨cl, _, _, _, hp, _, rfl⟩ := mem_fallbackRows hr
        exact ⟨_, rowTyped_of_sorts hp⟩
      obtain ⟨r, hr, hm⟩ := covers_sound _ _ _ hrows ht vs hvs
      exact exists_not_fails_of_row hr hm hvs
  · exact EmptyInh.sortPreds_noFail fn hg vs hvs

/-- Both checks beside the tie discharge its fallback hypothesis at this pair. -/
theorem schemaFallback_of_checks (hh : silentHooksDetached k = true) (hf : functionsCovered c = true) :
    SchemaFallback Rs Cs Hs k c := by
  rintro M _ I _ φ (⟨sig, vs, hs, _, _, hp, rfl⟩ | ⟨fn, vs, hfn, hvs, hall, _⟩) hown
  · have h := own_of_clean hown
    rw [silentHook_not_own hh hs hp] at h
    contradiction
  · obtain ⟨cl, hc, hn⟩ := exists_not_fails_of_functionsCovered hf hfn hvs
    exact (hn (hall cl hc)).elim

/-- Discharge fallback without detaching a retained total hook. At its well-sorted tuples
the fixed hook has an answer, contradicting the silent disjunct's missing answer. -/
theorem schemaFallback_of_coverage (hh : silentHooksCovered k c = true) (hf : functionsCovered c = true) :
    SchemaFallback Rs Cs Hs k c := by
  rintro M _ I _ φ (⟨sig, vs, hs, hvs, hnone, hp, rfl⟩ | ⟨fn, vs, hfn, hvs, hall, _⟩) hown
  · have hc := List.all_eq_true.mp hh sig hs
    simp only [silentKey_of_silent hp, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hd | ⟨hshape, htotal⟩
    · exact Bool.noConfusion ((own_of_clean hown).symm.trans (hookGraph_not_own hs hd vs _))
    · obtain ⟨v, hv⟩ := hook_total hshape sig hs htotal vs hvs
      rw [hnone] at hv
      cases hv
  · obtain ⟨cl, hc, hn⟩ := exists_not_fails_of_functionsCovered hf hfn hvs
    exact (hn (hall cl hc)).elim

/-- The schema goals left by the forward tie. Literal arity is proved for every input.
The fallback goal remains only where the two sufficient coverage checks do not both pass. -/
inductive SchemaGoal where
  | domains
  | fallback
  deriving DecidableEq, Repr

def schemaGoals (k : Kore.Definition) (c : Semantics) : List SchemaGoal :=
  .domains :: (if silentHooksCovered k c && functionsCovered c then [] else [.fallback])

/-- The exact entailment that discharges a reported goal under the selected readings. -/
def SchemaGoal.Holds (goal : SchemaGoal) (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (Hs : List Spec.HookReadingId) (k : Kore.Definition) (c : Semantics) : Prop :=
  match goal with
  | .domains => SchemaDomains Rs Cs Hs k c
  | .fallback => SchemaFallback Rs Cs Hs k c

/-- Discharging the listed goals supplies the three hypotheses of the existing forward theorem. -/
theorem schemas_of_goals
    (h : ∀ g ∈ schemaGoals k c, g.Holds Rs Cs Hs k c) :
    SchemaDvArity Rs Cs Hs k c ∧ SchemaDomains Rs Cs Hs k c ∧ SchemaFallback Rs Cs Hs k c := by
  refine ⟨schemaDvArity, h .domains List.mem_cons_self, ?_⟩
  by_cases hc : (silentHooksCovered k c && functionsCovered c) = true
  · exact schemaFallback_of_coverage (Bool.and_eq_true_iff.mp hc).1 (Bool.and_eq_true_iff.mp hc).2
  · exact h .fallback (by simp [schemaGoals, hc])

/-- The signature declares the literal's nullary sort. -/
def literalSortDeclared (k : Kore.Definition) (N : String) : Bool :=
  k.sortDecls.any fun d => d.name == "Sort" ++ N && d.params.isEmpty

private theorem literal_in_sort {N : String} (l : String) (h : literalSortDeclared k N = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    ∃ σ, IsSort I σ ∧ (∀ a, I.evalSymb (.sort ("Sort" ++ N)) a ↔ a = σ) ∧
      (∃ a, Inh I σ a) ∧ ∀ (e : Valuation M) a, (ClosedEntail.dvPat l N).interpret I e a → Inh I σ a := by
  simp only [literalSortDeclared, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨_, _, b⟩, hd, rfl, rfl⟩ := h
  have hD := defOK_of (sat_definedness hI)
  have hs : I ⊧ᴵ (sortConstantItem ⟨"Sort" ++ N, [], b⟩).pat := by
    apply hI _ (theory_signature ?_)
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩))))))
  have hn : I ⊧ᴵ (nonemptyItem ⟨"Sort" ++ N, [], b⟩).pat := by
    apply hI _ (theory_signature ?_)
    simp only [Theory.ofDefinition, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, hd, rfl⟩)))))
  obtain ⟨σ, hS, hσ⟩ := sortConst_of hD hs
  obtain ⟨n, hn⟩ := nonempty_of hD hn (e := val0)
  refine ⟨σ, hσ, hS, ⟨n, (interp_inhOf_of hS).mp hn⟩, ?_⟩
  intro e a ha
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have ar := hI _ (.inl (.inr (.inr (.inr (.inl ⟨l, rfl⟩))))) u a
  have inc := ar (show (sortGuard ⟨1⟩).interpret I u a from
    (interp_member hD).mpr (interp_sortsDomain.mpr hσ))
  obtain ⟨tag, s, ht, hs, happ⟩ := interp_app.mp ha
  have hmem := (interp_included hD).mp inc a (interp_app.mpr ⟨tag, σ, ht, rfl, (hS s).mp hs ▸ happ⟩)
  exact (interp_inhOf_of (σ := σ) (fun _ => Iff.rfl)).mp hmem

/-- The AML image of the sorted singleton sentence, with R at index 1 and its bound X at 2. -/
private def literalOnePrem (N l : String) : P :=
  let S := KCore.sortP N
  let R : P := .evar ⟨1⟩
  guarded [sortGuard ⟨1⟩] (sExists ⟨2⟩ S (sEquals S R (.evar ⟨2⟩) (ClosedEntail.dvPat l N)) ≡ inhOf R)

/-- The AML image of sorted disjointness of two literals. -/
private def literalApartPrem (N l r : String) : P :=
  let S := KCore.sortP N
  conjList [] ⇒ (sNot S (ClosedEntail.dvPat l N ⋀ ClosedEntail.dvPat r N) ≡ inhOf S)

private theorem translate_literalOne (k : Kore.Definition) (N l : String) :
    (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvOneAx (srt N) l)).pat = literalOnePrem N l := by
  let X := evarKey (Spec.evarK "X" (srt N))
  let R := sortVarKey Spec.sortR
  have hRX : (R == X) = false := rfl
  have hXR : (X == R) = false := rfl
  have htab : [R, R, X, R, X].eraseDups = [R, X] := by
    simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, hRX, hXR]
  have hfree : ([X].contains X) = true := by simp
  have hidx : VarTable.ev [R,X] X = ⟨2⟩ := by
    simp [VarTable.ev, VarTable.index, List.idxOf, List.findIdx_cons, hRX]
  let tbl := [R,R,X,R,X].eraseDups
  let free := ([R] ++ ((if [X].contains X then [] else [X]) ++ [])).eraseDups
  let S := KCore.sortP N
  let v : P := .evar (VarTable.ev tbl R)
  change conjList (free.map (guardOf tbl)) ⇒ (sExists (VarTable.ev tbl X) S
    (sEquals S v (.evar (VarTable.ev tbl X)) (ClosedEntail.dvPat l N)) ≡ inhOf v) = _
  dsimp only [v, free, tbl]
  rw [htab, hfree, hidx]
  rfl

private theorem translate_literalApart (k : Kore.Definition) (N l r : String) :
    (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvApartAx (srt N) l r)).pat = literalApartPrem N l r := by
  rfl

private def hasLiteralSort (sorts : List Kore.KSort) (S : Kore.KSort) : Bool :=
  sorts.any fun T => decide (T = S)

private theorem hasLiteralSort_iff {sorts : List Kore.KSort} {S : Kore.KSort} :
    hasLiteralSort sorts S = true ↔ S ∈ sorts := by simp [hasLiteralSort, List.any_eq_true]

/-- Finite sentences (including Bool's conventions) can witness the sorted singleton.
At a hooked Int or String the corresponding infinite schema supplies it directly. -/
def literalOneCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (N l : String) : Bool :=
  let S := srt N
  literalSortDeclared k N &&
    ((hasLiteralSort (Spec.hookedSorts k "STRING.String") S ||
      hasLiteralSort (Spec.intSorts k) S && (Spec.intTok? l).isSome) &&
      (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvOneAx S l)).pat == literalOnePrem N l ||
      certify1 (textSentences Rs Cs k) (literalOnePrem N l))

/-- A sorted singleton sentence suffices at every spelling of a declared literal sort. -/
theorem value_of_statedLiteral {s : Srt} {l : Lit}
    (hsort : literalSortDeclared k (c.sortName s) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hst : I ⊧ᴵ (Spec.readingItem k "kk:t405-hook-attribute"
      (Spec.dvOneAx (srt (c.sortName s)) l.text)).pat) :
    I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c (.dv s l) ≡ .evar ⟨1⟩) := by
  let N := c.sortName s
  obtain ⟨σ, hσ, hS, ⟨n, hn⟩, hin⟩ := literal_in_sort l.text hsort hI
  rw [translate_literalOne] at hst
  have hD := defOK_of (sat_definedness hI)
  have hc := hI _ (theory_ceilDef k)
  intro e m
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hs := hst u n ((interp_member hD).mpr (interp_sortsDomain.mpr hσ))
  obtain ⟨x, hx, hq⟩ := interp_sExists.mp (((interp_equal hD).mp hs n).mpr
    ((interp_inhOf_of (σ := σ) (fun _ => Iff.rfl)).mpr hn))
  have hxS : Inh I σ x := (interp_inhOf_of hS).mp (by simpa using (interp_member hD).mp hx)
  have heq := ((interp_sEquals (S := KCore.sortP N) (S' := .evar ⟨1⟩) (e := ⟨Function.update u.evalEvar ⟨2⟩ x, u.evalSvar⟩) hD hc hS (σ' := σ) (fun _ => Iff.rfl) hσ hσ n).mp hq).2
  apply interp_sExists.mpr
  refine ⟨x, (interp_member hD).mpr (by simpa using (interp_inhOf_of hS).mpr hxS), (interp_equal hD).mpr ?_⟩
  intro a
  change (ClosedEntail.dvPat l.text N).interpret I _ a ↔ a = x
  constructor
  · intro ha
    exact (heq a (hin _ a ha)).mpr ha
  · intro ha
    subst a
    exact (heq x hxS).mp rfl

/-- A checked literal denotes one element of its sort, as required by the value disjunct. -/
theorem value_of_literalOneCheck {s : Srt} {l : Lit}
    (h : literalOneCheck Rs Cs k (c.sortName s) l.text = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c (.dv s l) ≡ .evar ⟨1⟩) := by
  let N := c.sortName s
  simp only [literalOneCheck, Bool.and_eq_true, Bool.or_eq_true, hasLiteralSort_iff,
    Option.isSome_iff_exists, beq_iff_eq] at h
  have hone : I ⊧ᴵ literalOnePrem N l.text := by
    rcases h.2 with ⟨hdom, he⟩ | hf
    · rw [← he]
      rcases hdom with hs | ⟨hs, i, hi⟩
      · exact hI _ (theory_hookSpec (.inr (.inr (.inl ⟨_, hs, l.text, l.text, .inl rfl⟩))))
      · exact hI _ (theory_hookSpec (.inr (.inl ⟨_, hs, l.text, l.text, i, i, hi, hi, .inl rfl⟩)))
    · exact certify1_sound hf (sat_textSentences hI)
  exact value_of_statedLiteral h.1 hI (by rwa [translate_literalOne])

/-- A sorted apartness sentence and arity for the first literal exclude an AML overlap.
The finite tie checker can also supply the sorted sentence. -/
def literalApartCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (N l r : String) : Bool :=
  let S := srt N
  literalSortDeclared k N &&
    (((hasLiteralSort (Spec.hookedSorts k "STRING.String") S && l != r) ||
       hasLiteralSort (Spec.intSorts k) S && (Spec.intTok? l).isSome && (Spec.intTok? r).isSome &&
          Spec.intTok? l != Spec.intTok? r) &&
      (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvApartAx S l r)).pat == literalApartPrem N l r ||
      certify1 (textSentences Rs Cs k) (literalApartPrem N l r))

/-- A sorted apartness sentence excludes overlap of the literals throughout the AML universe. -/
theorem distinct_of_statedLiterals {s : Srt} {l r : Lit}
    (hsort : literalSortDeclared k (c.sortName s) = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k)
    (hst : I ⊧ᴵ (Spec.readingItem k "kk:t405-hook-attribute"
      (Spec.dvApartAx (srt (c.sortName s)) l.text r.text)).pat) :
    I ⊧ᴵ ∼(KCore.den c (.dv s l) ⋀ KCore.den c (.dv s r)) := by
  obtain ⟨_, _, hS, _, hin⟩ := literal_in_sort l.text hsort hI
  rw [translate_literalApart] at hst
  intro e a
  rw [interpret_neg, interpret_conj]
  intro ⟨hl, hr⟩
  have heq := (interp_equal (defOK_of (sat_definedness hI))).mp (hst e a ClosedEntail.interp_top)
  exact (interp_sNot.mp ((heq a).mpr ((interp_inhOf_of hS).mpr (hin e a hl)))).1
    (interpret_conj.mpr ⟨hl, hr⟩)

/-- Checked literal distinctness holds at every AML element, including those outside the sort. -/
theorem distinct_of_literalApartCheck {s : Srt} {l r : Lit}
    (h : literalApartCheck Rs Cs k (c.sortName s) l.text r.text = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ ∼(KCore.den c (.dv s l) ⋀ KCore.den c (.dv s r)) := by
  simp only [literalApartCheck, Bool.and_eq_true, Bool.or_eq_true, hasLiteralSort_iff,
    Option.isSome_iff_exists, bne_iff_ne, beq_iff_eq] at h
  have hap : I ⊧ᴵ literalApartPrem (c.sortName s) l.text r.text := by
    rcases h.2 with ⟨hdom, he⟩ | hf
    · rw [← he]
      rcases hdom with ⟨hs, hne⟩ | ⟨⟨⟨hs, i, hi⟩, j, hj⟩, hne⟩
      · exact hI _ (theory_hookSpec (.inr (.inr (.inl ⟨_, hs, _, _, .inr ⟨hne, rfl⟩⟩))))
      · exact hI _ (theory_hookSpec (.inr (.inl ⟨_, hs, _, _, i, j, hi, hj,
          .inr (.inl ⟨fun he => hne (hi.trans (he ▸ hj.symm)), rfl⟩)⟩)))
    · exact certify1_sound hf (sat_textSentences hI)
  exact distinct_of_statedLiterals h.1 hI (by rwa [translate_literalApart])

private theorem declared_of_hooked {N H : String} (h : srt N ∈ Spec.hookedSorts k H) :
    literalSortDeclared k N = true := by
  unfold Spec.hookedSorts at h
  obtain ⟨m, hm, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨sn, hsn, h⟩ := List.mem_filterMap.mp hs
  apply List.any_eq_true.mpr
  cases sn <;> simp [srt] at h
  all_goals
    refine ⟨_, List.mem_flatMap.mpr ⟨m, hm, List.mem_filterMap.mpr ⟨_, hsn, rfl⟩⟩, ?_⟩
    simp [h.1.1, h.2]

private theorem theory_boolAx {S : Kore.KSort} (hs : S ∈ Spec.hookedSorts k "BOOL.Bool")
    {ax : Kore.Axiom} (ha : ax ∈ Spec.boolAxioms S) :
    theory Rs Cs Hs k (Spec.readingItem k "kk:t405-hook-attribute" ax).pat := by
  apply Or.inl (specFull_of_mem (List.mem_append_right _ ?_))
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨("kk:t405-hook-attribute", ax), ?_, rfl⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨S, hs, List.mem_map.mpr ⟨ax, ha, rfl⟩⟩))

/-- The t405 Int grammar assigns the executor's canonical spelling its integer. -/
@[simp] theorem intTok?_intRepr (i : Int) : Spec.intTok? (intRepr i) = some i := by
  have digits (n : Nat) :
      (Nat.toDigits 10 n).all Char.isDigit = true :=
    List.all_eq_true.mpr fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  have fold (n : Nat) : (Nat.toDigits 10 n).foldl (fun a c => 10 * a + (c.toNat - 48)) 0 = n :=
    Nat.ofDigitChars_toDigits (by decide) (by decide)
  cases i with
  | ofNat n =>
    obtain ⟨d, ds, he, _, hm⟩ := toDigits_head n
    have hd := digits n
    have hf := fold n
    rw [he] at hd hf
    have hp : d ≠ '+' := by
      rintro rfl
      exact Bool.noConfusion (Bool.and_eq_true_iff.mp hd).1
    simp only [Spec.intTok?, intRepr, Nat.toList_repr, he]
    split
    · rename_i eq
      exact (hp (List.cons.inj eq).1).elim
    · rename_i eq
      exact (hm (List.cons.inj eq).1).elim
    · simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, hd, ite_true, hf, Option.map_some]
  | negSucc n =>
    obtain ⟨d, ds, he, _, _⟩ := toDigits_head (n+1)
    have hd := digits (n+1)
    have hf := fold (n+1)
    rw [he] at hd hf
    simp only [Spec.intTok?, intRepr, String.toList_append, Nat.toList_repr, he]
    simp only [show "-".toList = ['-'] from rfl, List.cons_append, List.nil_append, List.isEmpty_cons,
      Bool.not_false, Bool.true_and, hd, ite_true, hf]
    rfl

/-- Singleton denotation at each spelling covered by t405 (3), at its declared sort name. -/
theorem value_of_domainLiteral {s : Srt} {l : Lit}
    (h : (srt (c.sortName s) ∈ Spec.intSorts k ∧ (Spec.intTok? l.text).isSome) ∨
      srt (c.sortName s) ∈ Spec.hookedSorts k "STRING.String" ∨
      (srt (c.sortName s) ∈ Spec.hookedSorts k "BOOL.Bool" ∧ (l.text = "true" ∨ l.text = "false")))
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c (.dv s l) ≡ .evar ⟨1⟩) := by
  rcases h with ⟨hs, hi⟩ | hs | ⟨hs, hb⟩
  all_goals apply value_of_statedLiteral (declared_of_hooked hs) hI
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hi
    exact hI _ (theory_hookSpec (.inr (.inl ⟨_, hs, _, _, i, i, hi, hi, .inl rfl⟩)))
  · exact hI _ (theory_hookSpec (.inr (.inr (.inl ⟨_, hs, _, l.text, .inl rfl⟩))))
  · apply hI _ (theory_boolAx hs ?_)
    rcases hb with h | h <;> simp [Spec.boolAxioms, h]

/-- Apartness at each pair distinguished by t405 (3), in either order. -/
theorem distinct_of_domainLiterals {s : Srt} {l r : Lit}
    (h : (srt (c.sortName s) ∈ Spec.intSorts k ∧
        ∃ i j, Spec.intTok? l.text = some i ∧ Spec.intTok? r.text = some j ∧ i ≠ j) ∨
      (srt (c.sortName s) ∈ Spec.hookedSorts k "STRING.String" ∧ l.text ≠ r.text) ∨
      (srt (c.sortName s) ∈ Spec.hookedSorts k "BOOL.Bool" ∧
        ((l.text = "true" ∧ r.text = "false") ∨ (l.text = "false" ∧ r.text = "true"))))
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ ∼(KCore.den c (.dv s l) ⋀ KCore.den c (.dv s r)) := by
  rcases h with ⟨hs, i, j, hi, hj, hn⟩ | ⟨hs, hn⟩ | ⟨hs, hb⟩
  · apply distinct_of_statedLiterals (declared_of_hooked hs) hI
    exact hI _ (theory_hookSpec (.inr (.inl ⟨_, hs, _, _, i, j, hi, hj, .inr (.inl ⟨hn, rfl⟩)⟩)))
  · apply distinct_of_statedLiterals (declared_of_hooked hs) hI
    exact hI _ (theory_hookSpec (.inr (.inr (.inl ⟨_, hs, _, _, .inr ⟨hn, rfl⟩⟩))))
  · have apart {a b : Lit} (ha : a.text = "true") (hb : b.text = "false") :
        I ⊧ᴵ ∼(KCore.den c (.dv s a) ⋀ KCore.den c (.dv s b)) := by
      apply distinct_of_statedLiterals (declared_of_hooked hs) hI
      apply hI _ (theory_boolAx hs ?_)
      simp [Spec.boolAxioms, ha, hb]
    rcases hb with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact apart hl hr
    · intro e m
      simpa only [interpret_neg, interpret_conj, and_comm] using apart hr hl e m

private def literalApp (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) : P :=
  appList (symHead c f) (xs.map fun (s, l) => ClosedEntail.dvPat l.text (c.sortName s))

private def literalAppArity (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) (s : Srt) : P :=
  appList (symHead c f) (xs.map fun x => inhOf (KCore.sortP (c.sortName x.1))) ⊆⊆ inhOf (KCore.sortP (c.sortName s))

private def literalEqPrem (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) (s : Srt) (l : Lit) : P :=
  let R : P := .evar ⟨1⟩
  guarded [sortGuard ⟨1⟩] (sEquals (KCore.sortP (c.sortName s)) R (literalApp c f xs)
    (ClosedEntail.dvPat l.text (c.sortName s)) ≡ inhOf R)

/-- At a tuple of literal arguments, check the arity at the applied head and the sorted equation
with the proposed literal result. Its source can be a written equation or the in-reach hook schema. -/
def literalGraphCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) (s : Srt) (l : Lit) : Bool :=
  let sentences := textSentences Rs Cs k
  let eqn := literalEqPrem c f xs s l
  literalSortDeclared k (c.sortName s) &&
    (xs.all fun (t, _) => literalSortDeclared k (c.sortName t)) &&
    certify1 sentences (literalAppArity c f xs s) &&
    ((Spec.symDecls k).any (fun d => decide (Spec.hookReach? k d = some .spec) &&
      (Spec.hookLitAxiom? d (xs.map (·.2))).any fun ax =>
        (Spec.readingItem k "kk:t405-hook-attribute" ax).pat == eqn) || certify1 sentences eqn)

private theorem literalApp_in_sort {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP theory Rs Cs Hs k) {xs : List (Srt × Lit)} {f : KCore.Sym} {s : Srt}
    (hx : xs.all (fun (t, _) => literalSortDeclared k (c.sortName t)) = true)
    (har : I ⊧ᴵ literalAppArity c f xs s) (e : Valuation M) {a : M} (ha : (literalApp c f xs).interpret I e a) :
    (inhOf (KCore.sortP (c.sortName s))).interpret I e a := by
  obtain ⟨head, hh, bs, hbs, happ⟩ := (interp_appList _ _ _).mp ha
  apply (interp_included (defOK_of (sat_definedness hI))).mp (har e a) a
  apply (interp_appList _ _ _).mpr
  refine ⟨head, hh, bs, ?_, happ⟩
  clear har happ ha
  induction xs generalizing bs with
  | nil => exact hbs
  | cons x xs ih =>
    rcases x with ⟨t, v⟩
    simp only [List.all_cons, Bool.and_eq_true] at hx
    cases hbs with
    | cons hb ht =>
      obtain ⟨_, _, hS, _, hin⟩ := literal_in_sort v.text hx.1 hI
      refine .cons ((interp_inhOf_of hS).mpr (hin e _ hb)) ?_
      apply ih <;> first | exact hx.2 | exact ht

/-- The checked AML graph. Taking the literal result from either `hook` or `paramVal` gives
the corresponding positive domain graph, also for a declaration at a user-chosen name. -/
theorem graph_of_literalGraphCheck {f : KCore.Sym} {xs : List (Srt × Lit)} {s : Srt} {l : Lit}
    (h : literalGraphCheck Rs Cs k c f xs s l = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ (KoreAML.den (symApp c f (GroundTerm.koreList c (xs.map fun (t, v) => .dv t v))) ≡
      KCore.den c (.dv s l)) := by
  simp only [literalGraphCheck, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hx⟩, har⟩, hsrc⟩ := h
  have hD := defOK_of (sat_definedness hI)
  have hEq : I ⊧ᴵ literalEqPrem c f xs s l := by
    rcases hsrc with ⟨d, hd, hreach, ax, hax, he⟩ | hf
    · exact he ▸ hI _ (theory_hookSpec (.inl ⟨d, hd, hreach, .inl ⟨rfl, _, ax, hax, rfl⟩⟩))
    · exact certify1_sound hf (sat_textSentences hI)
  obtain ⟨σ, hσ, hS, ⟨n, hn⟩, hin⟩ := literal_in_sort l.text hw hI
  have hc := hI _ (theory_ceilDef k)
  have hclosed : Closed (literalApp c f xs) := (symHead_closed f).appList (by
    intro p hp
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hp
    exact (Closed.sym _).app (Closed.sym _))
  change I ⊧ᴵ (tr ⟨[], []⟩ _ ≡ _)
  rw [tr_symApp, trArgs_appList, DetachedB.koreList_map]
  simp only [List.map_map]
  change I ⊧ᴵ (literalApp c f xs ≡ ClosedEntail.dvPat l.text (c.sortName s))
  intro e m
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have he := hEq u n ((interp_member hD).mpr (interp_sortsDomain.mpr hσ))
  have hs := ((interp_equal hD).mp he n).mpr ((interp_inhOf_of (σ := σ) (fun _ => Iff.rfl)).mpr hn)
  have hag := ((interp_sEquals (S := KCore.sortP (c.sortName s)) (S' := .evar ⟨1⟩) (e := u)
    hD hc hS (σ' := σ) (fun _ => Iff.rfl) hσ hσ n).mp hs).2
  apply (interp_equal hD).mpr
  intro a
  rw [hclosed.interp e u a]
  constructor
  · intro ha
    have ht := literalApp_in_sort hI hx (certify1_sound har (sat_textSentences hI)) u ha
    exact (hag a ((interp_inhOf_of hS).mp ht)).mp ha
  · intro ha
    exact (hag a (hin e a ha)).mpr ha

/-- The sorted sentence saying that an application at these literal arguments is undefined. -/
private def literalUndefinedPrem (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) (s : Srt) : P :=
  let R : P := .evar ⟨1⟩
  guarded [sortGuard ⟨1⟩] (sNot R (sCeil (KCore.sortP (c.sortName s)) R (literalApp c f xs)) ≡ inhOf R)

/-- Check the text's undefinedness sentence and the arity that bounds its application.
Silence alone supplies neither a sentence nor this certificate. -/
def literalUndefinedCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) (f : KCore.Sym) (xs : List (Srt × Lit)) (s : Srt) : Bool :=
  let sentences := textSentences Rs Cs k
  literalSortDeclared k (c.sortName s) &&
    xs.all (fun (t, _) => literalSortDeclared k (c.sortName t)) &&
    certify1 sentences (literalAppArity c f xs s) &&
    certify1 sentences (literalUndefinedPrem c f xs s)

/-- The text entails the full AML bottom graph where it states sorted undefinedness.
This discharges an actual silent graph with empty fallback whenever the check passes. -/
theorem graph_of_literalUndefinedCheck {f : KCore.Sym} {xs : List (Srt × Lit)} {s : Srt}
    (h : literalUndefinedCheck Rs Cs k c f xs s = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ (KoreAML.den (symApp c f (GroundTerm.koreList c (xs.map fun (t, v) => .dv t v))) ≡ ⊥) := by
  obtain ⟨⟨⟨hr, hx⟩, har⟩, hn⟩ := (by simpa only [literalUndefinedCheck, Bool.and_eq_true] using h)
  obtain ⟨σ, hσ, hS, ⟨n, hnS⟩, _⟩ := literal_in_sort "" hr hI
  have hD := defOK_of (sat_definedness hI)
  have hc := hI _ (theory_ceilDef k)
  have hclosed : Closed (literalApp c f xs) := (symHead_closed f).appList (by
    intro p hp
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hp
    exact (Closed.sym _).app (Closed.sym _))
  change I ⊧ᴵ (tr ⟨[], []⟩ _ ≡ ⊥)
  rw [tr_symApp, trArgs_appList, DetachedB.koreList_map]
  simp only [List.map_map]
  change I ⊧ᴵ (literalApp c f xs ≡ ⊥)
  intro e m
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hR : ∀ a, (Pattern.evar ⟨1⟩ : P).interpret I u a ↔ a = σ := fun _ => Iff.rfl
  have law := certify1_sound hn (sat_textSentences hI) u n
    ((interp_member hD).mpr (interp_sortsDomain.mpr hσ))
  have hneg := (interp_sNot.mp (((interp_equal hD).mp law n).mpr ((interp_inhOf_of hR).mpr hnS))).1
  have htyped := fun a (ha : (literalApp c f xs).interpret I u a) =>
    (interp_inhOf_of hS).mp (literalApp_in_sort hI hx (certify1_sound har (sat_textSentences hI)) u ha)
  apply (interp_equal hD).mpr
  intro a
  refine ⟨fun ha => ?_, False.elim⟩
  exact hneg ((interp_sCeil (S := KCore.sortP (c.sortName s)) (S' := .evar ⟨1⟩) (e := u)
    hD hc hS hR hσ hσ htyped n).mpr ⟨⟨a, (hclosed.interp e u a).mp ha⟩, hnS⟩)

/-- A fixed declaration at which t405 supplies the graph on scalar literals.
The head, argument and result sorts agree with the application used by the executor. -/
def scalarHookHead (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading) (k : Kore.Definition)
    (c : Semantics) (sig : CtorSig) : Bool :=
  let sorts := sig.result :: sig.args
  let head := c.symName sig.name
  sorts.all Spec.litSorts.contains && sorts.all (fun s => literalSortDeclared k (c.sortName s)) &&
    !k.aliasNames.contains head &&
    (Spec.symDecls k).any (fun d => d.name == head &&
      decide (Spec.hookOf? d = some (sig.name, sig)) && decide (Spec.hookReach? k d = some .spec) &&
      decide (d.args = sig.args.map (srtOf c)) && decide (d.result = srtOf c sig.result)) &&
    certify1 (textSentences Rs Cs k) (appList (symHead c sig.name)
      (sig.args.map fun s => inhOf (KCore.sortP (c.sortName s))) ⊆⊆ inhOf (KCore.sortP (c.sortName sig.result)))

/-- The head and parameter condition from the census. Literal value obligations still apply. -/
def domainHeadsCovered (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (c : Semantics) : Bool :=
  (hookSigs.all fun sig => (detSyms k).contains sig.name || scalarHookHead Rs Cs k c sig) &&
    c.params.all (·.impl.isSome)

/-- The head check supplies the positive literal graph certificate at every retained fixed head. -/
theorem scalarHookHead_of_domainHeadsCovered (h : domainHeadsCovered Rs Cs k c = true)
    {sig : CtorSig} (hreg : sig ∈ hookSigs) (retained : sig.name ∉ detSyms k) :
    scalarHookHead Rs Cs k c sig = true := by
  have heads := (Bool.and_eq_true_iff.mp h).1
  simpa [retained] using List.all_eq_true.mp heads sig hreg

private def literalPats (c : Semantics) (xs : List (Srt × Lit)) : List Kore.Pattern :=
  xs.map fun (s,l) => .dv (srtOf c s) l.text

private theorem literalPats_vars (c : Semantics) (xs : List (Srt × Lit)) :
    varsOfList (literalPats c xs) = [] ∧ freeOfList [] (literalPats c xs) = [] := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rcases x with ⟨s,l⟩
    simpa only [literalPats, List.map_cons, varsOfList, freeOfList, varsOf, freeOf,
      srtOf, srt, sortVarsOf, sortVarsOfList, List.nil_append] using ih

private theorem translate_hookEq {xs : List (Srt × Lit)} {sig : CtorSig} (hreg : sig ∈ hookSigs)
    (ha : k.aliasNames.contains (c.symName sig.name) = false) (w : Lit) :
    (Spec.readingItem k "kk:t405-hook-attribute" ⟨[Spec.sortR],
      .equals (srtOf c sig.result) (.var Spec.sortR)
        (.app ⟨⟨c.symName sig.name⟩⟩ [] (literalPats c xs)) (.dv (srtOf c sig.result) w.text), []⟩).pat =
      literalEqPrem c sig.name xs sig.result w := by
  obtain ⟨hv, hf⟩ := literalPats_vars c xs
  simp only [Spec.readingItem, Spec.axiomItem, trAxiom, tableOf, varsOf, freeOf, sortOf,
    srtOf, srt, sortVarsOf, sortVarsOfList, hv, hf, tr, ha, Bool.false_eq_true, ite_false,
    trArgs_appList, literalEqPrem, literalApp, symHead, hook_noInst_irs hreg,
    List.nil_append, List.append_nil]
  simp only [literalPats, List.map_map]
  rfl

set_option maxHeartbeats 800000 in
/-- At a checked declaration every correctly typed tuple with a literal answer passes the graph check. -/
private theorem check_of_scalarHook {sig : CtorSig} (hreg : sig ∈ hookSigs)
    (head : scalarHookHead Rs Cs k c sig = true)
    {xs : List (Srt × Lit)} (args : xs.map Prod.fst = sig.args)
    (typed : xs.all (fun (s,l) => Spec.litOf s l) = true) {w : Lit}
    (answer : hook sig.name (xs.map (fun (s,l) => .dv s l)) = some (some (.dv sig.result w)))
    (result : Spec.litOf sig.result w = true) :
    literalGraphCheck Rs Cs k c sig.name xs sig.result w = true := by
  simp only [scalarHookHead, Bool.and_eq_true, List.all_cons, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq, decide_eq_true_eq] at head
  obtain ⟨⟨⟨⟨hlit, hres, hargs⟩, ha⟩, d, hd, ⟨⟨⟨⟨hn, hsig⟩, hr⟩, hdargs⟩, hdres⟩⟩, har⟩ := head
  rw [← args, List.all_map] at hargs
  rw [← args, List.map_map] at har
  simp only [literalGraphCheck, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    Option.any_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨hres, hargs⟩, har⟩, .inl ⟨d, hd, hr, ?_⟩⟩
  let ax : Kore.Axiom := ⟨[Spec.sortR], .equals (srtOf c sig.result) (.var Spec.sortR)
    (.app ⟨⟨c.symName sig.name⟩⟩ [] (literalPats c xs)) (.dv (srtOf c sig.result) w.text), []⟩
  refine ⟨ax, ?_, translate_hookEq hreg ha w⟩
  have hz : sig.args.zip (xs.map Prod.snd) = xs := by rw [← args, List.zip_map']; simp
  have hlen : (xs.map Prod.snd).length = d.args.length := by simp [hdargs, ← args]
  have hpats : ((d.args.zip (xs.map Prod.snd)).map fun (S,l) => Kore.Pattern.dv S l.text) =
      literalPats c xs := by
    rw [hdargs, ← args, List.map_map, List.zip_map', List.map_map]
    rfl
  have hguard : ((sig.result :: sig.args).all Spec.litSorts.contains) = true := by simpa only [List.all_cons, Bool.and_eq_true] using hlit
  simp only [Spec.hookLitAxiom?, hsig, hlen, hguard, typed, guard, pure, bind, Option.bind, hn, hpats, hdres, Spec.litRhs?,
    Spec.litVals, hz, answer, result, ite_true]
  rfl

/-- Typing a registry hook needs only the fixed signature. In that signature the five scalar
sorts have literal inhabitants only, so subject reduction also gives representability of the answer. -/
private def fixedSem : Semantics :=
  { lib := {}, sortNames := [], symNames := [], userSorts := [], ctors := [], fns := [],
    userSubsorts := [], pgmSort := Srt.k, rules := [] }

private theorem fixed_dvOK {s : Srt} (hs : s ∈ Spec.litSorts) (l : Lit) :
    dvOK fixedSem.lib s l = Spec.litOf s l := by
  simp only [Spec.litSorts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> cases l <;> rfl

private theorem fixed_scalar {s : Srt} (hs : s ∈ Spec.litSorts) {v : GroundTerm}
    (hv : fixedSem.sortOf v = some s) : ∃ l, v = .dv s l ∧ Spec.litOf s l = true := by
  have hc : ∀ t ∈ Spec.litSorts, fixedSem.collOf t = none := by decide
  cases v with
  | dv t l =>
    obtain ⟨h, rfl⟩ := sortOf_dv.mp hv
    exact ⟨_, rfl, (fixed_dvOK hs _).symm.trans h⟩
  | ctor f ts =>
    obtain ⟨k, hk, _, rfl⟩ := (sortOf_ctor (c := fixedSem) rfl).mp hv
    have h : ∀ k ∈ fixedSem.ctorSigs, k.result ∉ Spec.litSorts := by decide
    exact (h k (lookupSig_spec hk).1 hs).elim
  | inj a b t =>
    obtain ⟨h, _, _, rfl⟩ := sortOf_inj.mp hv
    have hsub : ∀ p ∈ fixedSem.subsorts, p.2 ∉ Spec.litSorts := by decide
    exact (hsub _ h hs).elim
  | map t es =>
    obtain ⟨k, _, h, _, _, _, _, rfl⟩ := sortOf_mapS_fwd hv
    rw [hc _ hs] at h
    contradiction
  | list t es =>
    obtain ⟨k, h, _, _, rfl⟩ := sortOf_listS.mp hv
    rw [hc _ hs] at h
    contradiction
  | set t es =>
    obtain ⟨k, h, _, _, _, rfl⟩ := sortOf_setS.mp hv
    rw [hc _ hs] at h
    contradiction

private theorem fixed_tuple (xs : List (Srt × Lit))
    (h : xs.all (fun (s,l) => Spec.litSorts.contains s && Spec.litOf s l) = true) :
    fixedSem.sortsOf (xs.map fun (s,l) => .dv s l) = some (xs.map Prod.fst) := by
  induction xs with
  | nil => exact sortsOf_nil
  | cons x xs ih =>
    obtain ⟨s,l⟩ := x
    simp only [List.all_cons, Bool.and_eq_true, List.contains_iff_mem] at h
    exact sortsOf_cons.mpr ⟨s, _, sortOf_dv.mpr ⟨(fixed_dvOK h.1.1 l).trans h.1.2, rfl⟩,
      ih h.2, rfl⟩

/-- The actual positive graph on every tuple of literals of a checked fixed hook. -/
theorem graph_of_scalarHook {sig : CtorSig} (hreg : sig ∈ hookSigs)
    (head : scalarHookHead Rs Cs k c sig = true)
    {xs : List (Srt × Lit)} (args : xs.map Prod.fst = sig.args)
    (typed : xs.all (fun (s,l) => Spec.litOf s l) = true) {v : GroundTerm}
    (answer : hook sig.name (xs.map fun (s,l) => .dv s l) = some (some v))
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ (KoreAML.den (symApp c sig.name (GroundTerm.koreList c (xs.map fun (s,l) => .dv s l))) ≡
      KCore.den c v) := by
  have hlit := head
  simp only [scalarHookHead, Bool.and_eq_true, List.all_cons] at hlit
  obtain ⟨⟨⟨⟨⟨hs, hargs⟩, _⟩, _⟩, _⟩, _⟩ := hlit
  have lookup : ∀ sig ∈ hookSigs, lookupSig hookSigs sig.name = some sig := by decide +kernel
  have hr : ∀ sig ∈ hookSigs, sig.name = rmKeys → sig.result ∉ Spec.litSorts := by decide +kernel
  have hin := List.contains_iff_mem.mp hs
  have ht := fixed_tuple xs (List.all_eq_true.mpr (fun x hx => Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mp hargs _ (args ▸ List.mem_map_of_mem (f := Prod.fst) hx), List.all_eq_true.mp typed _ hx⟩))
  obtain ⟨w, rfl, hw⟩ := fixed_scalar hin (hook_sorted (fun eq => (hr _ hreg eq hin).elim)
    (lookup _ hreg) (ht.trans (congrArg some args)) answer)
  exact graph_of_literalGraphCheck (check_of_scalarHook hreg head args typed answer hw) hI

end KCore.TieCheck
