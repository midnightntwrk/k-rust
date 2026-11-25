import KcoreSpec.TieCheck
import KcoreSpec.TieUnion
import KcoreSpec.ModelEmptyInhabited

/-!
# Which schema premises follow from the text?

`theory` (TieCheck.lean:765) is the union of `specFull` (SpecConv.lean:1652) and the chosen readings (SpecConv.lean:1716).
`EntailsOwn` (TieCheck.lean:822) quantifies over all interpretations and drops patterns that mention a detached name.
The following classifications concern the full denotation of each remaining AML pattern.
C denotes a sufficient decidable condition, E an unconditional case, and N a missing entailment.

| Kind | Class | Sentence or obstruction |
| --- | --- | --- |
| Literal arity (Kore/Gamma.lean:176) | C | G-dv-arity occurs at each literal in an axiom of the text, even a dropped axiom (Kore/Translate.lean:452–461, Spec.lean:363). G-sorts (Kore/Translate.lean:352) entails the whole schema if every sort constructor takes a parameter. With a ground sort, a fresh literal can escape its carrier. |
| Hook graph (Faithful.lean:353–359) | N | The literal equations and negative ceils in reach (Spec.lean:526–543,569–572), SET nilpotence and the sorted conditional branches (Spec.lean:894–903) cover particular operations and inputs. Even a successful literal equation compares its sides only inside its result sort (FaithfulTr.lean:279). |
| Parameter graph (Faithful.lean:360–365) | N | The arity of the declaration (Kore/Translate.lean:359) bounds the result. At an unimplemented non-raw parameter, `paramVal` reads the supplied interpretation (Evaluation.lean:237). No theory member assigns that interpretation to the parameter. |
| Value item (Faithful.lean:366–367) | N | Int, Bool and String have sorted singleton sentences (Spec.lean:604,621,655,771). Neither those nor constructor functionality (Spec.lean:456, SpecConv.lean:1692) ensure that every ground value denotes a singleton in the AML universe. |
| Distinctness (Faithful.lean:368–371) | N | Int, Bool, String and collection sentences (Spec.lean:610,621,655,771,832) assert apartness or a criterion for equality within the carrier. An overlap outside the carrier falsifies the AML negation. |
| Silent hook (Faithful.lean:758–762) | C | If every registry head with a silent key is detached, no such graph is own. At a retained silent point the literal hook convention emits nothing (Spec.lean:924–934). The hook reading at foreign and cell sorts supplies only the specified nilpotence (Spec.lean:569,919). |
| Fallback equation (Faithful.lean:763–765) | C | Generated sort predicates have a clause which cannot fail (E, ModelEmptyInhabited.lean:854). Check that each user function also has an unconditional nullary or unary variable clause matching its argument sorts. Otherwise the priority equations (SpecConv.lean:1522,1642) leave uncovered calls open. |

## Discharged obligations

* `dvArity_of_writtenLiteral` puts each checked spelling directly in the theory.
  `schemaDvArity_of_noGroundSorts` gives `SchemaDvArity` for **all** spellings under `noGroundSorts`.
* `graph_of_literalGraphCheck` gives a positive hook or parameter graph at the checked tuple.
  `literalGraphCheck` checks the applied head's arity, the sorted equation for the proposed result, and arity for every argument and result literal at its declared sort.
  The equation may come from an in-reach hook declaration or a finite theory sentence. The theorem applies when the proposed result is the one returned by `hook` or `paramVal`.
* `value_of_literalOneCheck` uses a sorted singleton sentence and the written spelling's arity.
  `distinct_of_literalApartCheck` needs the sorted apartness sentence and arity for just one of the two spellings.
  The checks `literalOneCheck` and `literalApartCheck` use the Int and String schemas or a finite sentence, including the Bool conventions.
  These are C instances of the four general N domain obligations. The countermodel below still requires retaining `SchemaDomains`.
* `silentHook_not_own` eliminates the silent disjunct under `silentHooksDetached`.
  `exists_not_fails_of_functionsCovered` eliminates the equation disjunct under `functionsCovered`, using `EmptyInh.sortPreds_noFail` for generated predicates.
  Together `schemaFallback_of_checks` gives the entire `SchemaFallback`. Both checks run beside the tie and inspect declarations and clause syntax.

## One text and model witnessing the gaps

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

/-- Without a nullary sort constructor, the empty set is closed under every sort constructor. -/
def noGroundSorts (k : Kore.Definition) : Bool :=
  k.sortDecls.all fun d => !d.params.isEmpty

/-- G-sorts then makes the guard of every literal arity false. -/
theorem schemaDvArity_of_noGroundSorts (h : noGroundSorts k = true) :
    SchemaDvArity Rs Cs Hs k c := by
  rintro M _ I hI _ ⟨lit, rfl⟩ _ e m
  have hD : DefOK I := defOK_of (sat_definedness hI)
  have hs : I ⊧ᴵ (sortsItem k.sortDecls).pat := by
    apply hI _ (theory_signature ?_)
    simp only [Theory.ofDefinition, List.mem_append, List.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr trivial))))
  intro hg
  have hσ := (interp_member hD).mp (show (sortGuard ⟨1⟩).interpret I e m from hg)
  have hmu := ((interp_equal hD).mp (hs e m) _).mp hσ
  apply False.elim
  apply hmu (fun _ => False)
  intro a ha
  obtain ⟨_, hφ, hφa⟩ := TieUnion.interp_disjList.mp ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ
  obtain ⟨_, _, _, hargs, _⟩ := (interp_appList _ _ _).mp hφa
  have hp := List.all_eq_true.mp h d hd
  cases he : d.params with
  | nil => simp [he] at hp
  | cons x xs =>
    rw [he, List.map_cons] at hargs
    cases hargs with
    | cons hfirst _ => exact hfirst

/-- Every fixed hook capable of a silent point has a detached head in this text. -/
def silentHooksDetached (k : Kore.Definition) : Bool :=
  let ds := detSyms k
  hookSigs.all fun sig => !silentKey sig.name || ds.contains sig.name

/-- Under the head check, the left side of a silent graph already mentions a detached name. -/
theorem silentHook_not_own (h : silentHooksDetached k = true) {sig : CtorSig} (hs : sig ∈ hookSigs)
    {vs : List GroundTerm} (hp : silent sig.name vs = true) (rhs : P) :
    own k c (KoreAML.den (symApp c sig.name (GroundTerm.koreList c vs)) ≡ rhs) = false := by
  have hd : sig.name ∈ detSyms k := by
    simpa [silentKey_of_silent hp] using List.all_eq_true.mp h sig hs
  have hn : DetachedB.isName c (detSorts k) (detSyms k) (.symbol (c.symName sig.name)) = true :=
    DetachedB.isName_iff.mpr (.inr ⟨sig.name, hd, rfl⟩)
  unfold own
  rw [DetachedB.clean_eq, symApp_noInst (hook_noInst_irs hs)]
  change (DetachedB.clean c _ _ (KoreAML.den (KoreAML.ap _ _)) && _) = false
  rw [DetachedB.clean_ap, hn]
  rfl

/-- A nullary unconditional clause, or an unconditional clause with the sole argument X of its sort. -/
def coversFnArgs (fn : Fn) (cl : Clause) : Bool :=
  cl.req.isNone && cl.pre.isTop &&
    match fn.args, cl.pats with
    | [], [] => cl.leftVars.isEmpty
    | [s], [.var 0] => cl.vars == [s]
    | _, _ => false

/-- User functions have a checked covering clause. Generated predicates are covered by construction. -/
def functionsCovered (c : Semantics) : Bool :=
  c.fns.all fun fn => fn.clauses.any (coversFnArgs fn)

/-- At every well-sorted tuple there is a clause that cannot fail, so the equation disjunct has no witness. -/
theorem exists_not_fails_of_functionsCovered (h : functionsCovered c = true)
    {fn : Fn} (hf : fn ∈ c.allFns) {vs : List GroundTerm} (hvs : c.sortsOf vs = some fn.args) :
    ∃ cl ∈ fn.clauses, ¬ Fails c vs cl := by
  rcases List.mem_append.mp hf with hu | hg
  · obtain ⟨cl, hc, hcover⟩ := List.any_eq_true.mp (List.all_eq_true.mp h fn hu)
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

/-- A named nullary sort and a spelling for which the signature contains G-dv-arity. -/
def writtenLiteralAt (k : Kore.Definition) (N l : String) : Bool :=
  writtenLiteral k l && k.sortDecls.any fun d => d.name == "Sort" ++ N && d.params.isEmpty

private theorem writtenLiteralAt_sound {N l : String} (h : writtenLiteralAt k N l = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    ∃ σ, IsSort I σ ∧ (∀ a, I.evalSymb (.sort ("Sort" ++ N)) a ↔ a = σ) ∧
      (∃ a, Inh I σ a) ∧ ∀ (e : Valuation M) a, (ClosedEntail.dvPat l N).interpret I e a → Inh I σ a := by
  simp only [writtenLiteralAt, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨hw, ⟨_, _, b⟩, hd, rfl, rfl⟩ := h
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
  have ar := hI _ (dvArity_of_writtenLiteral hw) u a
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

private def hasLiteralSort (sorts : List Kore.KSort) (S : Kore.KSort) : Bool :=
  sorts.any fun T => decide (T = S)

private theorem hasLiteralSort_iff {sorts : List Kore.KSort} {S : Kore.KSort} :
    hasLiteralSort sorts S = true ↔ S ∈ sorts := by simp [hasLiteralSort, List.any_eq_true]

/-- Finite sentences (including Bool's conventions) can witness the sorted singleton.
At a hooked Int or String the corresponding infinite schema supplies it directly. -/
def literalOneCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (N l : String) : Bool :=
  let S := srt N
  writtenLiteralAt k N l &&
    ((hasLiteralSort (Spec.hookedSorts k "STRING.String") S ||
      hasLiteralSort (Spec.intSorts k) S && (Spec.intTok? l).isSome) &&
      (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvOneAx S l)).pat == literalOnePrem N l ||
      certify1 (textSentences Rs Cs k) (literalOnePrem N l))

/-- A checked literal denotes one element of its sort, as required by the value disjunct. -/
theorem value_of_literalOneCheck {s : Srt} {l : Lit}
    (h : literalOneCheck Rs Cs k (c.sortName s) l.text = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ sExists ⟨1⟩ (KCore.sortP (c.sortName s)) (KCore.den c (.dv s l) ≡ .evar ⟨1⟩) := by
  let N := c.sortName s
  simp only [literalOneCheck, Bool.and_eq_true, Bool.or_eq_true, hasLiteralSort_iff,
    Option.isSome_iff_exists, beq_iff_eq] at h
  obtain ⟨σ, hσ, hS, ⟨n, hn⟩, hin⟩ := writtenLiteralAt_sound h.1 hI
  have hone : I ⊧ᴵ literalOnePrem N l.text := by
    rcases h.2 with ⟨hdom, he⟩ | hf
    · rw [← he]
      rcases hdom with hs | ⟨hs, i, hi⟩
      · exact hI _ (theory_hookSpec (.inr (.inr (.inl ⟨_, hs, l.text, l.text, .inl rfl⟩))))
      · exact hI _ (theory_hookSpec (.inr (.inl ⟨_, hs, l.text, l.text, i, i, hi, hi, .inl rfl⟩)))
    · exact certify1_sound hf (sat_textSentences hI)
  have hD := defOK_of (sat_definedness hI)
  have hc := hI _ (theory_ceilDef k)
  intro e m
  let u : Valuation M := ⟨fun _ => σ, e.evalSvar⟩
  have hs := hone u n ((interp_member hD).mpr (interp_sortsDomain.mpr hσ))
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

/-- A sorted apartness sentence and arity for the first literal exclude an AML overlap.
Swapping the literals suffices when only the other spelling is written. -/
def literalApartCheck (Rs : List Spec.ReadingId) (Cs : List Spec.ConvReading)
    (k : Kore.Definition) (N l r : String) : Bool :=
  let S := srt N
  writtenLiteralAt k N l &&
    (((hasLiteralSort (Spec.hookedSorts k "STRING.String") S && l != r) ||
       hasLiteralSort (Spec.intSorts k) S && (Spec.intTok? l).isSome && (Spec.intTok? r).isSome &&
          Spec.intTok? l != Spec.intTok? r) &&
      (Spec.readingItem k "kk:t405-hook-attribute" (Spec.dvApartAx S l r)).pat == literalApartPrem N l r ||
      certify1 (textSentences Rs Cs k) (literalApartPrem N l r))

/-- Checked literal distinctness holds at every AML element, including those outside the sort. -/
theorem distinct_of_literalApartCheck {s : Srt} {l r : Lit}
    (h : literalApartCheck Rs Cs k (c.sortName s) l.text r.text = true)
    {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M} (hI : I ⊧ᴵP theory Rs Cs Hs k) :
    I ⊧ᴵ ∼(KCore.den c (.dv s l) ⋀ KCore.den c (.dv s r)) := by
  simp only [literalApartCheck, Bool.and_eq_true, Bool.or_eq_true, hasLiteralSort_iff,
    Option.isSome_iff_exists, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨_, _, hS, _, hin⟩ := writtenLiteralAt_sound h.1 hI
  have hap : I ⊧ᴵ literalApartPrem (c.sortName s) l.text r.text := by
    rcases h.2 with ⟨hdom, he⟩ | hf
    · rw [← he]
      rcases hdom with ⟨hs, hne⟩ | ⟨⟨⟨hs, i, hi⟩, j, hj⟩, hne⟩
      · exact hI _ (theory_hookSpec (.inr (.inr (.inl ⟨_, hs, _, _, .inr ⟨hne, rfl⟩⟩))))
      · exact hI _ (theory_hookSpec (.inr (.inl ⟨_, hs, _, _, i, j, hi, hj,
          .inr (.inl ⟨fun he => hne (hi.trans (he ▸ hj.symm)), rfl⟩)⟩)))
    · exact certify1_sound hf (sat_textSentences hI)
  intro e a
  rw [interpret_neg, interpret_conj]
  intro ⟨hl, hr⟩
  have heq := (interp_equal (defOK_of (sat_definedness hI))).mp (hap e a ClosedEntail.interp_top)
  exact (interp_sNot.mp ((heq a).mpr ((interp_inhOf_of hS).mpr (hin e a hl)))).1
    (interpret_conj.mpr ⟨hl, hr⟩)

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
  writtenLiteralAt k (c.sortName s) l.text &&
    (xs.all fun (t, v) => writtenLiteralAt k (c.sortName t) v.text) &&
    certify1 sentences (literalAppArity c f xs s) &&
    ((Spec.symDecls k).any (fun d => decide (Spec.hookReach? k d = some .spec) &&
      (Spec.hookLitAxiom? d (xs.map (·.2))).any fun ax =>
        (Spec.readingItem k "kk:t405-hook-attribute" ax).pat == eqn) || certify1 sentences eqn)

private theorem literalApp_in_sort {M : Type} [Inhabited M] {I : Interpretation KoreAML.Sym M}
    (hI : I ⊧ᴵP theory Rs Cs Hs k) {xs : List (Srt × Lit)} {f : KCore.Sym} {s : Srt}
    (hx : xs.all (fun (t, v) => writtenLiteralAt k (c.sortName t) v.text) = true)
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
      obtain ⟨_, _, hS, _, hin⟩ := writtenLiteralAt_sound hx.1 hI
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
  obtain ⟨σ, hσ, hS, ⟨n, hn⟩, hin⟩ := writtenLiteralAt_sound hw hI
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

end KCore.TieCheck
