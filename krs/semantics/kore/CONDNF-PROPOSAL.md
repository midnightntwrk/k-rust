Superseded by SCHEMA.md 2.3, "The normal form of a conditioned end" (k-rust-a8's ruling, 2026-11-28, which adopts absorption, Q1, and drops W4); this file is the proposal as written.

# CONDNF: the normal form of a conditioned end (a proposal)

A design proposal for k-rust-a8 to rule (node CONDNF, graph v101), and for e1 to implement in k-rust-kore's canonical form (`crates/k-rust-kore/src/kore/canonical.rs`), the one place ends are compared.
It is not a ruling, and SCHEMA.md is unchanged.
SCHEMA.md 2.3 ("The patterns") says the normal form of a conditioned pattern (operand order, `\ceil` against `\equals`) "is ruled when the first executor emits one"; kore.k now emits them, so that trigger is met.
Until a8 rules, expect.ts's `CONDITIONED_END_WAITS` keeps every program with a conditioned end unwritten.

Each choice below gives its reason from the semantics of matching logic and the KORE patterns.
A line reference "tex:N" is `haskell-backend/docs/introduction-to-matching-logic.tex` (K 7.1.337), as `kk:t423-unstated-fact-conditional-end` quotes it.
No reference implementation's normal form is the reason for any choice.

## 0. What an end denotes, and what the canonical form may do

- **The finals list.** A `finals` end states that, in each model, the final states reachable from the start are exactly the states the patterns denote (SCHEMA.md 2.3, the `finals` row): the list denotes the union of its patterns' denotations.
- **The connectives.** In a model M under a valuation ρ: `\and` is intersection and `\not` is complement in the carrier of its sort (tex:732-736); `\ceil{S1,S2}(φ)` is the whole carrier of S2 where φ denotes a non-empty set and empty otherwise (tex:836-845); `\equals{S1,S2}(φ, ψ)` is the whole carrier where φ and ψ denote one set and empty otherwise (KORE defines it as `\floor(\iff(φ, ψ))`). So `\ceil`, `\floor`, `\equals`, `\in`, `\top` and `\bottom`, and `\not`, `\and`, `\or` of them, are predicates: each denotes the whole carrier or nothing.
- **A symbol's application** is its interpretation, a function from tuples of elements to sets of elements (tex:704-713), extended to sets pointwise; a symbol is a relation unless axioms constrain it (tex:955-959).
- **What the canonical form may do.** It rewrites how an end is written, never what it denotes, so that two ends equal in meaning by its laws get one spelling. Its soundness condition, which every law below meets: the two sides of a law denote the same set at every valuation in every model of matching logic over the signature, whatever the text's axioms. That is stronger than "in every model of the text's theory", on purpose (section 8). Because each law is an identity of denotations at every valuation, it may be applied at any depth, under any connective or binder.

## 1. The shape of a conditioned end

Amended in SCHEMA.md 2.3, "The shape" (a8, 2026-11-28, from e1's implementation): a condition is a predicate, or `\not{S}(L)` where L is a term or `\exists` binders over a term, W1's own spelling (section 9), which the bullets below, as proposed, did not admit; nothing else widens.

**Proposal.** A final pattern is either a term T (an application of symbols to terms, an element variable or a domain value: the class expect.ts's `CONDITIONED_END_WAITS` and canonical.rs's `is_term` already name), or a conjunction `\and{S}(T, C1, ..., Cn)`, n ≥ 1, with exactly one term operand T, the state, and each Ci a condition. A condition is one of:

- a predicate (`\ceil`, `\equals` and the others of section 0, or `\not`, `\and`, `\or` of them): a fact about terms other than the state (c11's `\ceil(half(3))`, c42's `\equals(even(3), true)` and its `\not`, t423's `\ceil(\and(a, b))`);
- the complement of a term, `\not{S}(L)`, a "term fact": it cuts L's elements out of the state's (c13, c24 and t423's `\not(d)` and `\not(a)`).

**Why.** `\and{S}(T, C)` denotes T's elements where C is a predicate that holds, and nothing where it fails; it denotes T's elements outside L where C is `\not(L)`. Either way the pattern denotes a subset of T's denotation, chosen per model, which is SCHEMA.md 2.3's "condition": the list is the same in every model while the elements it denotes vary (`kk:t423-unstated-fact-conditional-end` (5)).
The two kinds of condition are not interchangeable spellings of one another (section 5): a condition on the state itself can be an intersection with a term's complement, and a condition on another term (the start, in t423's second pattern, when the state is the successor c; half(3) inside c11's state; even(3) in c42's guard) can only be a predicate, since intersecting with that term would cut the state's own elements.

**Where the predicate part sits.** After the term, as a consequence of the operand order (section 2), not by a positional rule of its own: in the order, an application and an element variable rank before every connective, so in every end whose state is an application (every configuration, and each of the five cases' terms) or a variable, the term is the first operand. A state that is a bare domain value ranks after `\ceil` and `\equals` and would be written last; nothing is lost by that (any fixed order is sound), and it avoids a rule that must first pick "the" term operand, which is not defined where an `\and` has two term operands (t423's inner `\and{SortS{}}(Lbla{}(), Lblb{}())`).

The shape is what an end writer states. The canonical form (section 4) is defined on every pattern, conditioned or not, and does not check the shape; a check of the shape, if a8 wants one, belongs to expect.ts beside `CONDITIONED_END_WAITS` (question Q5).

## 2. Operand order inside `\and`

**Proposal.** The operands of every `\and` (and `\or`), at every depth, are ordered by the one total order SCHEMA.md 2.3 states for Set and Map operands ("The normal form of a library collection", items 1-5: the variant's rank, its fields, sorts, children, their count), which is `Pattern`'s order in `ast.rs` and the key `order_collections` sorts by. The key is the operand's own canonical form with its variables renamed by first occurrence, as canonical.rs's `order_operands` and `order_collections` already do, so the order does not depend on variable names; operands with one key keep their written order.

**Why.** `\and` is intersection, so it is associative and commutative at every valuation (tex:736); a spelling that differs only in operand order denotes the same set, and any fixed total order picks one representative. Using the collections' order, and not a second one, gives the canonical form one comparator for every associative-commutative operator it orders, a comparator SCHEMA.md already states and e1 already has.

What it gives here: the rank order puts application (2) before `\top` (3), `\bottom` (4), `\and` (5), `\or` (6), `\not` (7), `\ceil` (16), `\floor` (17), `\equals` (18), `\in` (19) and the domain value (20). So the conditions follow the term, `\not` conditions first, then `\ceil`, then `\equals`.

Relation to `orderCollections` today: `order_collections` orders only the operands of a hooked SET or MAP concatenation; it leaves every `\and` as written, and it returns at once when the text has no collection hook (canonical.rs:720), as the hand-written texts of t423, c13 and c24 have none. canonical.rs's `order_connective_operands` flattens and orders `\and` and `\or`, but only inside sentences, and no end comparison calls it. So today `\and(f(c), \not(d))` and `\and(\not(d), f(c))` compare apart. Section 4 says what e1 changes.

## 3. `\ceil` against `\equals`

**Proposal.** `\ceil{S1,S2}(t)` and `\equals{S1,S2}(t, t)` are not normalised to one form, because they are not equivalent in every model. What is normalised: `\equals{S1,S2}(t, t)`, its two sides one pattern after their own canonical form, becomes `\top{S2}()` (reflexivity); and the two sides of every `\equals` are ordered by the order of section 2 (symmetry).

**Exactly when they are equivalent.** `\equals(t, t)` is the whole carrier at every valuation in every model ("an equality of a pattern with itself is the whole carrier at every valuation", `kk:t13-fn-no-equation` reason (6)): `\iff(t, t)` is `\top`, and `\floor(\top)` is `\top`. `\ceil(t)` is the whole carrier exactly where t denotes a non-empty set (tex:836-845). So the two agree at every valuation of every model exactly where t is defined at every valuation of every model of matching logic over the signature. That holds for an element variable (it denotes one element), for `\top` (carriers are non-empty, tex:704-713) and for patterns whose non-emptiness follows from those by the connectives alone. It holds for no application of a symbol (a model may interpret any symbol as the empty relation, tex:955-959) and for no domain value (what a `\dv` denotes is the text's own matter; at a sort with no hook it is `kk:t440-hookless-token-dv`'s open point). Every `\ceil` an end needs is of an application (c11's half(3), t423's `\and(a, b)`), where the two differ: in c11, `\equals(half(3), half(3))` holds where half(3) is nothing, `\ceil(half(3))` does not.

**Why reflexivity and symmetry are in.** Both are laws of `\equals` itself, at every valuation of every model, decided by syntactic equality of the operands, with no search. Symmetry matters for executors: a guard read from a requires may be written `\equals(even(3), true)` or `\equals(true, even(3))`.

**Related equivalences that stay out.** `\ceil(\and(a, b))` and `\equals(a, b)` agree where a and b each denote exactly one element (t423's axioms :8-10), and part where both denote nothing (then the first fails and the second holds). `\ceil(t)` and `\exists x. \equals(x, t)` agree where t denotes at most one element. Both rest on facts of the text's theory, so neither is normalised (section 8).

## 4. Flattening and ordering the predicates: the laws for e1

**Proposal.** The canonical form of an end pattern is one bottom-up pass. At each node, after its children are in canonical form:

| law | rewrite | every-model reason |
| --- | --- | --- |
| C | a hooked collection's concatenation: `order_collections`, unchanged (SCHEMA.md 2.3) | the collection laws, keyed on hooks (already ruled, D1-SORT) |
| A1 associativity | an operand of `\and{S}` that is `\and{S}` is replaced by its operands; the same for `\or{S}` | ∩ and ∪ are associative |
| A2 unit | `\top{S}()` operands of `\and{S}` are dropped; `\bottom{S}()` operands of `\or{S}` | M_s ∩ X = X, ∅ ∪ X = X |
| A3 annihilator | `\and{S}` with a `\bottom{S}()` operand is `\bottom{S}()`; `\or{S}` with a `\top{S}()` operand is `\top{S}()` | ∅ ∩ X = ∅, M_s ∪ X = M_s |
| A4 order | the operands are ordered (section 2) | ∩ and ∪ commute |
| A5 idempotence | an operand equal, exactly and with its variable names, to an earlier operand is dropped | X ∩ X = X, X ∪ X = X |
| A6 arity | `\and{S}` with no operand left is `\top{S}()`, with one is that operand; `\or{S}` with none is `\bottom{S}()`, with one is that operand | the empty intersection is M_s, the empty union ∅ |
| N1 negation | `\not{S}(\not{S}(φ))` is φ; `\not{S}(\top{S}())` is `\bottom{S}()`; `\not{S}(\bottom{S}())` is `\top{S}()` | complement is an involution, and swaps M_s and ∅ |
| E1 equality | the two sides of `\equals` are ordered (section 2); where they are one pattern, `\equals{S1,S2}(t, t)` is `\top{S2}()` | `\equals` is symmetric and reflexive (section 3) |

- A5 is not SET's case. A Set never merges a repeated element, because SET.concat is a theory symbol whose law the text states and which is nilpotent, not idempotent (`kk:t35-set-concat-overlap`). `\and` is matching logic's own intersection, idempotent at every valuation. A5 compares whole patterns exactly: two operands with one key under renaming but different free variables (`P(x)`, `P(y)`) are kept.
- One pass suffices: each law produces either a node its parent's laws read (a `\top`, a `\bottom`, an operand to flatten) or a node in canonical form. e1 should still test that the form is a fixed point of itself.
- **For e1, where.** The connective laws must run wherever an end is compared: the binding's `KoreDefinition.orderCollections`, which expect.ts's `ENDS_AGREE` and `--canonical` (`CANONICAL_FIXED_POINT`) read, and every other caller of `order_collections` that compares ends (e1 to list them). They must not sit behind `order_collections`'s early return for a text with no collection laws. C and the connective laws should be one bottom-up walk, so that a Set element's order is taken after its own connectives are in form (a connective inside a collection element is rare, but two passes in sequence need not reach a fixed point). The rest of the end form (alpha-normalisation of free variables, adjacent `\exists`) is unchanged.
- **Flattening across sorts.** A1 flattens an `\and` only at its own sort. A well-sorted `\and{S}`'s operands are all of sort S, so a nested `\and` of another sort is never a direct operand; one inside a predicate (t423's `\and{SortS{}}(a, b)` under `\ceil`) is ordered on its own, at its own sort.

## 5. `\not` of a term fact stays as written

**Proposal.** `\not{S}(L)` conjoined with a term is kept as written. It is not normalised to `\not(\equals(T, L))`, to `\not(\ceil(\and(T, L)))`, or to any predicate form; and `\not` of a predicate (c42's `\not(\equals(even(3), true))`) is not rewritten either (no De Morgan, no `\equals(even(3), false)`). Only N1 applies.

**Why.**

- `\and(T, \not(L))` denotes T's elements outside L. `\and(T, \not(\ceil(\and(T, L))))` denotes all of T where T and L share no element, and nothing otherwise. They agree where T denotes at most one element, and part where T denotes two elements one of which is in L. `\and(T, \not(\equals(T, L)))` agrees with the first where T denotes at most one element and L exactly one. Those are facts of the text's theory (`function{}()`'s bound, a one-value axiom, the residual's rest reading), not of matching logic, so the canonical form may not use them (section 8).
- `\not(L)` is also the exact condition the executor's step produces. A rewrite axiom applies at the states in its left side L (tex:1965-1970), so the states of T where it does not apply are T's elements outside L: `\and(T, \not(L))`, which is what kore.k's residual step writes at c13 and c24 and what t423 writes for b.
- `\equals(even(3), false)` in place of `\not(\equals(even(3), true))` needs Bool's carrier to be exactly {true, false} with the two apart, a fact of the text (c42's [ruling.kore] writes the `\not` "so that no fact of Bool's carrier is read"). De Morgan's laws are valid in every model, but they pick no smaller form, and adopting one direction would make the form a choice among several equally sized spellings for no comparison any case needs; the canonical form takes laws that order or shrink, not ones that redistribute.

## 6. Disjunctions of finals

**Proposal.** A finals list is a disjunction already: it denotes the union of its patterns (section 0). So:

- A final pattern that is an `\or` at the end's sort is split into its disjuncts, after its canonical form (A1-A6 give a flat `\or` with no `\bottom`), and the list is read as a set of patterns.
- After that, a final that is exactly `\bottom{S}()` is dropped, and two finals one pattern after their canonical form are one (the list's own A2 and A5).
- The list's order does not count, as `ENDS_AGREE` already reads it.
- A condition is never distributed: `\and(T, \or(C1, C2))` stays one final and is not split into `\and(T, C1)` and `\and(T, C2)`, though the two denote the same union. Distribution is valid in every model, but it is a choice among spellings that can grow the pattern exponentially, and no case needs it (question Q3).

**Why.** Each step keeps the union: `[\or(P1, P2)]` and `[P1, P2]` denote P1 ∪ P2, `[P, \bottom]` denotes P, `[P, P]` denotes P. Today `ENDS_AGREE` matches lists one to one, so `[P, P]` and `[P]` compare apart, which the meaning does not support. Merging duplicates hides an executor that reports one state twice; whether that should stay visible as a separate check is question Q2.

## 7. Sorts

**Proposal.** The canonical form changes no sort parameter.

**Why.** In a well-sorted end every sort parameter is determined: `\and{S}` and `\not{S}` take S, the term's sort, which is the end's sort, the sort of the start (`SortGeneratedTopCell{}` at a kompiled case, the text's own sort at a hand-written one); `\ceil{S1,S2}` and `\equals{S1,S2}` take S1 from their operands and S2 = S from the `\and` they stand in; an `\and` inside a predicate takes its operands' sort. A predicate means the same at every result sort (the whole carrier or nothing), but only the one of sort S can stand as an operand of `\and{S}`, so there is no second spelling to identify. An end at another sort (the state lifted through `inj` to `SortKItem{}`) is another end, not another spelling. An ill-sorted end is no pattern of the theory, and a reader should refuse it, never repair it (question Q4). The sorts still enter the order through their fields (SCHEMA.md 2.3 order, item 2: a `\ceil` compares its operand sort, then its result sort).

## 8. What stays out of scope: the principle

**Principle.** The canonical form applies a law only where both hold:

1. **Every model.** Its two sides denote the same set at every valuation in every model of matching logic over the signature, independent of the text's axioms. The one exception is the collection laws, which the text states through hook attributes and which SCHEMA.md 2.3 already rules.
2. **No search.** It is decided by the syntax of the node and its children in canonical form (an operand is literally `\top` or `\bottom`, two operands are one pattern, an order), never by deciding whether a condition is satisfiable, valid, or implied by another. Deciding equivalence of conditions, even propositionally over opaque atoms, is a satisfiability problem, which is a solver's work.

Anything needing a solver, or a fact of the text's theory, to decide equivalence is not normalised. Two ends equivalent only so compare apart. That is a spelling disagreement between the executor and the end's writer, settled by a writing convention (section 9) or by the executor, never by the comparator. A spurious mismatch is visible and costs a look; a spurious match would hide a wrong answer, and would make the comparator a second, unruled implementation of the semantics.

Out of scope, by the principle:

- **Theory facts.** One-element facts (`\ceil(\and(a, b))` against `\equals(a, b)` in t423; `\not(d)` against `\not(\equals(f(c), d))` in c13), apartness of constructors, a hooked operation's values (`\equals(\dv{SortInt{}}("3"), \dv{SortInt{}}("4"))` is not made `\bottom`), a function's equations, Bool's carrier (c42).
- **Satisfiability.** A final whose condition contradicts itself (`\and(T, C, \not(C))`) is not dropped; a condition implied by others is not dropped. (The complement law `\and(C, \not(C)) = \bottom` is valid in every model and syntactic, but it starts deciding unsatisfiability; it is left out so that the line is one an implementer cannot drift across.)
- **Absorption by the term.** `\and(C[t], \ceil(t))`, where t occurs in the term C[t] under applications only, equals C[t] in every model: an application with an argument that denotes nothing denotes nothing (pointwise extension, tex:704-713). It is valid in every model and decided by a subterm check, so the principle does not bar it, but it reads into the state's structure and would erase c11's written condition: c11's bare P and its conditioned end would get one form. It is not proposed; question Q1.
- **Distribution and De Morgan**: valid, but choices among spellings, not orders or shrinkings (sections 5 and 6).
- **`\ceil` of an element variable** is `\top` in every model; ground ends hold no variable, and the end form of a final with free variables is not ruled here.

## 9. A writing convention for conditions (for a8 to rule or not)

Because section 8 leaves theory-equivalent conditions apart, an executor and a hand-written end must spell a condition alike to match. The five cases already agree on one spelling, each the condition the semantics of the step gives directly:

- **W1, a match the theory leaves undecided, not taken.** The state T stays, cut by the left side L of the rule or equation it may meet: `\and{S}(T, \not{S}(L))`, L with its variables bound by `\exists` inside the `\not` where it has any (t423's b, c13, c24).
- **W2, the same match taken.** The successor T', under the predicate that the start meets L: `\and{S}(T', \ceil{S, S}(\and{S}(L, Start)))` (t423's c). `\ceil(\and(L, Start))` is exactly "the start has an element in L", where the axiom applies (tex:1965-1970); `\equals(L, Start)` says more, and coincides with it only under one-element facts.
- **W3, a requires or guard the theory leaves undecided.** The axiom's own predicate, instantiated, and its `\not` (c42's `\equals(even(3), true)` and `\not(\equals(even(3), true))`), at the end's sort.
- **W4, a residual's definedness.** `\ceil{S', S}(t)` for the residual application t the state holds (c11). Semantically redundant (section 8, absorption); written for the reader.

## 10. The five cases in the proposed normal form

Each is the end as its entry or control states it. Under the laws of section 4 each is its own normal form: every `\and` already has its application first and its conditions after, the inner `\and` of t423 has a before b, and c42's `\equals` has the application before the domain value. So the `--canonical` fixed-point check holds of them, and no end must be rewritten.

**t423-unstated-fact-conditional-end** (`[ruling.kore].end`, two finals):

```
\and{SortS{}}(Lblb{}(), \not{SortS{}}(Lbla{}()))
\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lbla{}(), Lblb{}())))
```

**c13-t13-uncovered** (the default's end its argument derives; its `[[end]]` states kore.k's `KK-EQ-SILENT` today):

```
\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(Lbld{}()))
```

**c24-self-equation** (as c13):

```
\and{SortS{}}(Lblf{}(Lbla{}()), \not{SortS{}}(Lbld{}()))
```

**c11-fn-no-equation** (`[ruling.kore.default_end]`, one final):

```
\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(Lblb'LParUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Int{}(Lblhalf'LParUndsRParUnds'CASE-SYNTAX'Unds'Int'Unds'Int{}(\dv{SortInt{}}("3")))),dotk{}())),Lbl'-LT-'generatedCounter'-GT-'{}(\dv{SortInt{}}("0"))), \ceil{SortInt{}, SortGeneratedTopCell{}}(Lblhalf'LParUndsRParUnds'CASE-SYNTAX'Unds'Int'Unds'Int{}(\dv{SortInt{}}("3"))))
```

**c42-total-no-equation** (`[ruling.kore.default_end]`, two finals):

```
\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(Lblyes'LParUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Int{}(\dv{SortInt{}}("3"))),dotk{}())),Lbl'-LT-'generatedCounter'-GT-'{}(\dv{SortInt{}}("0"))), \equals{SortBool{}, SortGeneratedTopCell{}}(Lbleven'LParUndsRParUnds'CASE-SYNTAX'Unds'Bool'Unds'Int{}(\dv{SortInt{}}("3")), \dv{SortBool{}}("true")))
\and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(Lblno'LParUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Int{}(\dv{SortInt{}}("3"))),dotk{}())),Lbl'-LT-'generatedCounter'-GT-'{}(\dv{SortInt{}}("0"))), \not{SortGeneratedTopCell{}}(\equals{SortBool{}, SortGeneratedTopCell{}}(Lbleven'LParUndsRParUnds'CASE-SYNTAX'Unds'Bool'Unds'Int{}(\dv{SortInt{}}("3")), \dv{SortBool{}}("true"))))
```

### Spellings the laws identify with them

Each left pattern has the right one as its normal form (by the laws named).

- `\and{SortS{}}(\not{SortS{}}(Lbld{}()), Lblf{}(Lblc{}()))` is c13's (A4).
- `\and{SortS{}}(\and{SortS{}}(Lblf{}(Lblc{}()), \top{SortS{}}()), \not{SortS{}}(Lbld{}()))` is c13's (A1, A2).
- `\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(Lbld{}()), \not{SortS{}}(Lbld{}()))` is c13's (A5).
- `\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(\not{SortS{}}(\not{SortS{}}(Lbld{}()))))` is c13's (N1).
- `\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblb{}(), Lbla{}())))` is t423's second (A4 inside `\ceil`).
- `\and{SortS{}}(Lblb{}(), \equals{SortS{}, SortS{}}(Lbla{}(), Lbla{}()))` is `Lblb{}()` (E1, A2, A6).
- c42's first final with its `\equals` sides swapped, `\equals{SortBool{}, SortGeneratedTopCell{}}(\dv{SortBool{}}("true"), Lbleven'LParUndsRParUnds'CASE-SYNTAX'Unds'Bool'Unds'Int{}(\dv{SortInt{}}("3")))`, is c42's first (E1).

### Spellings that stay apart from them (section 8)

- `\and{SortS{}}(Lblc{}(), \equals{SortS{}, SortS{}}(Lbla{}(), Lblb{}()))` against t423's second: equal only under t423's one-element axioms.
- `\and{SortS{}}(Lblf{}(Lblc{}()), \not{SortS{}}(\equals{SortS{}, SortS{}}(Lblf{}(Lblc{}()), Lbld{}())))` against c13's: equal only where f(c) denotes at most one element and d exactly one.
- c11's bare state P against c11's end: equal in every model by absorption, which is not proposed (Q1).
- c42's second final with `\equals(even(3), \dv{SortBool{}}("false"))` in place of the `\not`: equal only under Bool's carrier facts.

## 11. Open questions for a8

- **Q1, absorption.** Adopt `\and(C[t], \ceil(t)) = C[t]` (t under applications only in the state)? It is valid in every model and syntactic, and would let an executor that does not write W4's condition match c11; but c11's end would then move under `--canonical` and have to be written as the bare P, losing the condition a reader sees. Proposed: no.
- **Q2, duplicate finals.** Merge finals one after their canonical form (section 6), or keep `ENDS_AGREE`'s one-to-one match and report a duplicate as its own fault? The meaning supports merging; merging hides an executor that reports a state twice.
- **Q3, distribution.** Confirm that a disjunctive condition stays one final (no DNF).
- **Q4, sort check.** Should the end reader refuse an ill-sorted end (a predicate whose result sort is not its `\and`'s), and which tool does: expect.ts through the binding, or k-rust-kore's pattern reader?
- **Q5, shape check.** Should SCHEMA.md 2.3 state the shape of section 1 (one term operand, conditions of the two kinds) as a rule that expect.ts checks, or only describe it?
- **Q6, writing convention.** Rule W1-W4 (section 9) into SCHEMA.md 2.3, so that kore.k's end writer and hand-written ends spell conditions alike, or leave the spelling to each end with its argument?
- **Q7, after the ruling.** `CONDITIONED_END_WAITS` is to go once e1's form is in the binding; c13's and c24's `[[end]]` then state the conditioned end, and c11's and c42's documents are written from their `default_end` (DEFAULT_MODE_DOCUMENT).

## 12. Parse check

Every pattern written out in section 10 (the seven case finals, the seven identified spellings and the two apart spellings written in full) was read by the binding's `parseKore` (the debug binding check-documents.sh builds, `binding/dist/index.js` under its target directory) on 2026-11-28, by a Bun script that only calls `parseKore` on each string of a hand-written TOML data file and reports ok or the error. Result: 16 ok, 0 error; a truncated pattern given as a negative control was refused ("expected an identifier, found end of input"). The three-operand `\and` (A5's example) parses, as kore-syntax.k's `KorePatterns` and kore-syntax.md's `<patterns>` admit. Parsing checks syntax only: no pattern was sort-checked against its text, and no normal form was computed, since e1's laws do not exist yet.
