import KcoreSpec.TieCheck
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
| Parameter graph (Faithful.lean:360–365) | N | The arity of the declaration (Kore/Translate.lean:358) bounds the result. At an unimplemented non-raw parameter, `paramVal` reads the supplied interpretation (Evaluation.lean:237). No theory member assigns that interpretation to the parameter. |
| Value item (Faithful.lean:366–367) | N | Int, Bool and String have sorted singleton sentences (Spec.lean:604,621,655,771). Neither those nor constructor functionality (Spec.lean:456, SpecConv.lean:1692) ensure that every ground value denotes a singleton in the AML universe. |
| Distinctness (Faithful.lean:368–371) | N | Int, Bool, String and collection sentences (Spec.lean:610,621,655,771,832) assert apartness or a criterion for equality within the carrier. An overlap outside the carrier falsifies the AML negation. |
| Silent hook (Faithful.lean:758–762) | C | If every registry head with a silent key is detached, no such graph is own. At a retained silent point the literal hook convention emits nothing (Spec.lean:924–934). The hook reading at foreign and cell sorts supplies only the specified nilpotence (Spec.lean:569,919). |
| Fallback equation (Faithful.lean:763–765) | C | Generated sort predicates have a clause which cannot fail (E, ModelEmptyInhabited.lean:854). Check that each user function also has an unconditional nullary or unary variable clause matching its argument sorts. Otherwise the priority equations (SpecConv.lean:1522,1642) leave uncovered calls open. |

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
