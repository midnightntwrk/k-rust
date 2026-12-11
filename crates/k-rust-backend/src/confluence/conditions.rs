//! What the check reads from the conditions of a pair, after the simplifier has simplified their
//! conjunction with every claim withheld, and, where that leaves them open, as written ("guards
//! as written", below).
//!
//! The simplifier refutes a conjunction it evaluates to `\bottom`. Two propositional facts it does
//! not use are decided here, on the conjuncts it leaves. A conjunct states a Boolean literal when
//! it requires a term equal to a domain value of a sort whose domain kind is the Booleans
//! (`\equals(b, true)`), its negation, or a Bool-sorted term itself. A sort of that kind
//! (a sort hooked `BOOL.Bool`, whatever its name; `DomainKind::of_declared_sort`, which reads
//! the hook and never the name, so a `SortBool` declared without it is not one) has exactly the
//! domain values `true` and `false`, so a term of it equal to neither is no value, and the two
//! requirements on one term are complementary. A domain value of any other sort is never read as
//! a Boolean, whatever its spelling: a token or a `String` spelled `"true"` is one value of its
//! sort among others.
//!
//! - **complementary literals**: a Boolean atom required true by one conjunct and false by another
//!   (`N >Int M` beside `N <=Int M`, `notBool B` beside `B`). Comparisons are read up to their
//!   arithmetic identities (`a >Int b` is `b <Int a`, `a <=Int b` is `notBool (b <Int a)`,
//!   `a =/=Int b` is `notBool (a ==Int b)`), so the conjunction holds on no instance. Two such
//!   literals both under `\not` (`\not(P)` beside `\not(notBool P)`) state only that the term is
//!   not exactly `true` and not exactly `false`, which a term of several elements holds: they are
//!   complements only where the term denotes at most one element, read as for `A ==K A` below;
//! - **atoms true on every instance where they are defined**: `K in keys(M)` (`SET.in` of
//!   `MAP.keys`, or `MAP.in_keys`) where `K` is the key of an entry of the map term `M`, and
//!   `A ==K A`. Required false, such an atom makes the conjunction false wherever it is defined,
//!   and undefined elsewhere: a condition holds only where it is defined and true. Under `\not`
//!   it is refuted only where the term it reads twice denotes at most one element: application
//!   is pointwise (kk:t32-keq-ite for `==K`), so over a term of several elements the atom is
//!   `true` and `false` both, which is not `true`. That rests on kk:t400-ctor-functional's
//!   `one-value` at a constructor and on kk:t440-hookless-token-dv's sentence (b) at a hookless
//!   literal, which the check, taking no reading, does not take;
//! - **integer bounds**: the conjuncts that compare one integer term, the *key*, up to literal
//!   offsets (`key +Int c`, `c +Int key`, `key -Int c`, nested), with an integer literal state
//!   that the key lies in an interval with optional ends minus finitely many points. `Int` is the
//!   unbounded integers and `INT.lt`, `le`, `gt`, `ge`, `eq`, `ne` are total and exact, and
//!   `+Int` and `-Int` are total, so `key +Int c` is defined exactly where the key is and the set
//!   is exact; over the integers it is empty exactly when the interval is empty, or finite with
//!   every point excluded. The conjunction is refuted when one key's set is empty. Keys are
//!   decided independently, and a comparison of two non-literal terms bounds neither: sound, not
//!   complete for related keys (`X <Int Y` beside `Y <Int X` is not refuted). An integer
//!   literal is a domain value of a sort whose domain kind is the integers (`SortInt`, or a sort
//!   hooked `INT.Int`), read as the integer it denotes: the `INT` hooks interpret their operands
//!   as integers whatever the sort is named.
//!
//! Definedness of a key: a conjunct requiring a comparison atom true or false (`\equals(b, true)`,
//! `\equals(b, false)`, or `b` itself) holds only where `b` is defined, hence where the key is;
//! so does an ML `\equals(t, c)` with an integer literal `c`. A `\not(...)` of such a conjunct
//! also holds where the key is undefined, so its bound is used only when the key is `ceil_free`
//! or another conjunct shows it defined; ignoring a conjunct only weakens the conjunction.
//! After simplification the definedness of a partial key often arrives as a sibling conjunct
//! that no syntactic rule links to the key (`Y =/=Int 0` for `X /Int Y`), so
//! `notBool (X /Int Y >Int 5)` beside `notBool (X /Int Y <Int 6)` is not refuted: a known
//! non-refutation, sound.
//!
//! - **linear integer arithmetic**: each comparison of integer terms (and each ML `\equals`
//!   between them) is read as a linear form `Σ c·a + k` over *atoms*, the maximal integer
//!   subterms that are not `+Int`, `-Int`, `*Int` by a literal or an integer literal (all total
//!   and exact on the unbounded integers, so the form denotes the comparison exactly where its
//!   atoms are defined), compared with 0. A constant form decides its conjunct; a form `a + k`,
//!   `-a + k` or `a - b + k` is a difference constraint `x - y <= w` (strict comparisons tighten
//!   by 1 over the integers); any other form (`a + b + k`, say) bounds its *key* `Σ c·a`, the
//!   same key for forms equal up to the sign of every coefficient (`size(L) +Int I <Int 0` and
//!   `0 <=Int I +Int size(L)`), and after the closure each key is also bounded by the closed
//!   bounds of its atoms (`Σ c·b`, `b` the lower bound of `a` for a positive `c`, the upper for
//!   a negative one), and, where those pin all of its atoms but two that enter as `c·x - c·y`,
//!   by the pinned atoms' sum plus `c` times the closed bounds of `x - y`: a key left no
//!   integer refutes the conjunction (`I >=Int 0` and a size at least 0 leave `size(L) +Int I`
//!   no value below 0; `N` pinned to 0 and `I <=Int L` leave `I +Int N -Int L` none above 0).
//!   The atoms' range facts, theorems of their
//!   hooks wherever the atom is defined, are added: `STRING.length`, `BYTES.length`, `LIST.size`,
//!   `MAP.size`, `SET.size` and `INT.abs` are at least 0, `INT.abs(x)` and `INT.max(x, y)` at
//!   least each operand of the form `atom + k` or a literal `k`, `INT.min(x, y)` at most each
//!   (`maxInt(N, 0) >=Int 0`). Difference
//!   constraints over the integers have a solution exactly when their graph has no negative cycle
//!   (Floyd and Warshall), and a disequality `x - y =/= k` fails where the closure forces
//!   `x - y = k`; then the conjunction is refuted. A conjunct is used only when it shows its atoms
//!   defined (a comparison required true or false, or an `\equals` with a `ceil_free` side), or
//!   every atom it mentions is `ceil_free` or shown defined by another conjunct: a `\not` holds
//!   also where an atom is undefined. A positive ML `\equals(a, b)` states that `a` and `b`
//!   denote one set, not that one valuation of their atoms makes them equal: application is
//!   pointwise, so `\equals(A +Int 1, B)` beside `\equals(B, A)` holds where `A` and `B` are all
//!   of Int, or both empty. Its form is read, as a `\not` is, only where every atom on both
//!   sides has exactly one element (at most one asked last, below, and defined as above), in the
//!   bounds too, or where it is the linear arithmetic's lone witness (below). An atom a positive `\equals(t, c)` forces to one element, `c` an integer literal
//!   or an element variable and the atom entering `t` with a nonzero coefficient through `+Int`,
//!   `-Int` and `*Int` by a literal, needs no such test in any conjunct ([`one_element_atoms`]):
//!   `t` is then `{c}`, and a sum of nonempty sets is a singleton only if each summand is. The
//!   equality classes below and the substitution of an element variable
//!   (`\equals(X, t)`, `X` one element, so `t` is that element) read it as set equality and need
//!   no element. Two variables the closure forces equal are an equality the join may apply. The
//!   bounds above are the special case of one atom; they are kept for their excluded points;
//! - **literals under `\not`**: a `\not` of a literal holds also where its term is undefined, so
//!   it is read as the negated literal only where the term is defined on every instance where the
//!   conjunction holds: it is `ceil_free`, another conjunct requires the same atom, or its only
//!   partial subterms are integer quotients and remainders by divisors another conjunct states
//!   nonzero (`X /Int Y` beside `\not(\equals(Y, 0))`, the definedness the simplifier states for
//!   a condition as a sibling conjunct). Defined is not one element: a `\not` of a literal whose
//!   term denotes several elements holds as well (the term is not exactly `true`), and the
//!   negated literal read of it is then a claim about one of them. The complementary literals
//!   and the atoms true wherever defined above ask the term's one element, and so do the integer
//!   bounds, the linear integer arithmetic and the membership literals, which read a `\not`
//!   literal as the negated literal of one valuation of its terms (its key, every atom its form
//!   mentions, each membership item): `\not(A <Int 5)` beside `\not(A >=Int 5)` holds of an `A` of two
//!   elements, 4 and 5, and `\not(f(c) ==Int f(c))` of an `f(c)` of two (the form `a - a`
//!   cancels). A literal not under `\not` holds of every element of its terms, so it is read as
//!   it is. The element is asked last ([`refuted_asking_last`]); where a term holds a
//!   constructor resting on kk:t400-ctor-functional's `one-value` or a hookless literal
//!   (kk:t440-hookless-token-dv's sentence (b)), a scope withholding the readings reads the
//!   `\not` literal as nothing. One valuation thus needs exactly one element, both halves: at
//!   most one element ([`Term::at_most_one_element_read`]) admits the empty term, over which
//!   `\not(A <Int 5)` and `\not(A >=Int 5)` both hold (`A <Int 5` is then empty, not `true`),
//!   and it asks only the hookless literals and the constructors, so a partial function's
//!   application, at most one element by `function{}()`, may still be empty. The definedness
//!   above is the other half; `ceil_free` is a variable or a term each of whose symbols has a
//!   written existence fact (`function{}()` beside `total{}()`, or a one-value sentence), and
//!   a sibling conjunct not under `\not` holds only where its terms are nonempty. A partial
//!   `p(c)` with neither is read under `\not` by no rule, in any mode. An application of a
//!   symbol written `functional{}()` with no written existence fact is defined where its
//!   arguments are only under kk:t397-functional-attribute-alone's `functional-axiom`; the
//!   complementary literals and the membership literals ask that reading last too
//!   ([`refuted_reading_last`]), so it is recorded only where a refutation rests on it.
//!   The element is not asked of a *lone witness* ([`lone_witness_terms`], a8 2026-12-03): an
//!   integer reader's or the membership reader's one `\not` (a *lone negative*; for the integer
//!   bounds, one per key, which they decide each on its own conjuncts; for the membership
//!   reader, naming each item once among its literals, [`memberships_contradictory`]), or for
//!   the linear arithmetic one positive
//!   ML `\equals(t, u)` instead, over terms that may denote several elements, every other
//!   conjunct it reads holding of every element (a comparison required true or false, or a
//!   statement over terms of one element), its terms shown defined, and, for the linear
//!   arithmetic, each atom of several elements named once in both sides of the comparison under
//!   the `\not`, or of the `\equals`, together (the operands of an atom a range fact relates to
//!   it, `INT.abs`, `INT.min` or `INT.max`, counted too; distinct atoms may share subterms: each
//!   occurrence ranges on its own). The `\not` then
//!   fails at one element, the value of one valuation; the `\equals`, two equal nonempty sets,
//!   meets at one element, the value of `t` at one valuation of its atoms and of `u` at one of
//!   its own, over different atoms, so of both at their union. Every other
//!   conjunct holds there, so a refutation of one valuation refutes the conjunction over any
//!   number of elements: `\not(K <Int 5)` beside `K <Int 3` required true, and `\equals(K, L)`
//!   beside `L <Int K` required true (what `K ==Int L` required true simplifies to);
//! - **disjunctions**: a conjunct `\or(d1, ..., dk)`, `a orBool b` or `a orElseBool b` required
//!   true, or `a andBool b` or `a andThenBool b` required false (through `notBool`, not under
//!   `\not`), holds only where one of its disjuncts holds (`a` or `b` true, respectively false).
//!   Both 1-level splitting and breadth-first recursive flattening (up to 16 leaves per conjunct)
//!   are tried, and each chosen branch is checked as it is and with [`with_conjunction_operands`]
//!   (so DNF branches such as `(c >= 48 && c <= 57) || (c >= 65 && c <= 90)` unpack their inner
//!   conjunctions). The conjunction is refuted when, for every choice of one disjunct per such
//!   conjunct, the choices with the other conjuncts are refuted by the rules above; at most three
//!   such conjuncts and 16 choices are split, beyond that the disjunctions are not read;
//! - **nested conjunctions**: a conjunct requiring `a andBool b` or `a andThenBool b` true, or
//!   `a orBool b` or `a orElseBool b` false (through `notBool`, not under `\not`), holds only
//!   where both operands are defined and have that value (the strict connectives are total on
//!   defined operands; the short-circuit ones reach that value only through both operands), so
//!   it states `a` and `b` with that value, and each of those states its own operands in turn:
//!   a conjunction implies each of its operands at every depth. The conjuncts are read as they
//!   are and, when this adds conjuncts, with them too ([`with_conjunction_operands`]); an added
//!   disjunction may push the cases past 16, and the conjuncts as they are keep every refutation
//!   they have. `(notBool C andBool D) andBool E` required true thus states `C` false beside a
//!   conjunct requiring `C` true, however the connectives nest;
//! - **equality classes**: the terms the conjuncts require equal form classes: the operands of an
//!   equality atom (`INT.eq`, `KEQUAL.eq`, `BOOL.eq`, `STRING.eq`, or a negated `ne`) required
//!   true, and the two sides of an ML `\equals(t, u)` neither of which is a Boolean literal. Such
//!   an atom holds only where both operands are defined, and then exactly when they are the same
//!   value (each hook is equality on its domain), and `\equals` is equality of patterns; equality
//!   is an equivalence relation. A class holding two different domain values of one sort (two
//!   different elements: the unifier reads them as a clash too) holds on no instance, nor does a
//!   class two of whose members a negative equality (the atom required false, or `\not` of the
//!   `\equals`) relates. The operands of `KEQUAL.eq` are compared as whole sequences: comparing
//!   one-element sequences of injections from one sort by their items is not done yet
//!   ([`sequence_item`] gives no item), which only leaves classes coarser.
//!   A class with exactly one domain value gives each of its other members that value on every
//!   instance where the conjuncts hold, so each conjunct with the members replaced by the value
//!   holds there too (symbols denote functions: congruence); `Context::conditions` simplifies the
//!   rewritten conjunction once more and refutes it when that gives `\bottom` or a contradiction
//!   (`substring(S, I, I +Int 1) ==String "t"` beside `findChar(HEX, substring(S, I, I +Int 1), 0)
//!   =/=Int -1` becomes `findChar(HEX, "t", 0) =/=Int -1`, which evaluates to false);
//! - **membership literals**: a symbol `p` is the *membership predicate* of a sort `S` when its
//!   executable equations are exactly `p(kseq(inj{S, KItem}(V:S), dotk)) = true` in its highest
//!   priority group and `p(X) = false`, `X` of the argument's sort, in a lower one, both
//!   unconditional, without `ensures`, `concrete` or `symbolic`, with `p` unhooked and in no
//!   overload relation, and no executable equation is indexed at a bare variable or a
//!   conjunction (such an equation is offered at every index). This is read from the equations,
//!   never from the name (`isS` is what K generates), once per check ([`memberships`]). A conjunct
//!   states a membership literal of an item `u` when its Boolean literal is
//!   `p(kseq(inj{T, KItem}(u), dotk))` (exactly a `dotk` tail: `p` is false at a longer sequence
//!   whatever its first item) with a polarity, read through `notBool`, through `==Bool` and
//!   `=/=Bool` against a Boolean literal (each holds only where its operands are defined, and a
//!   Boolean sort has two values), and through `andBool` or `andThenBool` required true and
//!   `orBool` or `orElseBool` required false, which state both operands. The K equalities `==K`
//!   and `=/=K` against a one-element sequence of a Boolean literal are not read yet: the reader
//!   asks [`sequence_item`] for their operands' items, which never gives one, so such a conjunct
//!   states no literal (a literal not read only makes fewer conjunctions refuted). A
//!   literal under `\not` holds also where its term is undefined, so it is read only where its
//!   whole term is shown defined; `p`, `kseq` and the injection are total, so a membership atom is
//!   defined where its item is: `ceil_free`, shown by the definedness rules above, or the item of
//!   a literal not under `\not`. For each item, `L` is the set of maximal common lower bounds of
//!   `T` and the sorts the item is required to lie in (from the sort graph; a sort variable or an
//!   unknown sort decides nothing). The conjunction is refuted when `L` is empty, or when a sort
//!   the item is required not to lie in is above every member of `L`.
//!
//!   This holds in every model of the definition's axioms that also satisfies two axioms of the
//!   matching theory which are no KORE axioms: injection composition,
//!   `inj{B, A}(inj{C, B}(x)) = inj{C, A}(x)`, and no confusion, `inj{A, K}(x) = inj{B, K}(y)`
//!   only through a common subsort of `A` and `B`. Where `p(...) = true` and the item lay in no
//!   image of `S`, the `false` equation, read with the priority antecedent, would give `false`; so
//!   the item lies in `S`'s image (`kseq` and `inj` are injective). By no confusion, the images of
//!   incomparable sorts meet only in the images of their common subsorts, so the item lies in the
//!   image of a sort below every sort required, hence below a member of `L` (the order is finite),
//!   and no such sort exists when `L` is empty. When every member `l` of `L` is below a sort `S'`
//!   required false, the item is `inj{l, KItem}(w) = inj{S', KItem}(inj{l, S'}(w))` by
//!   composition, where the `true` equation, which has no antecedent, gives `true`. No sort's
//!   emptiness is used: a common subsort with no constructor blocks the refutation, since
//!   carriers are nonempty. That class is the one every reader of the verdicts reads: the
//!   evaluator matches modulo both axioms, so on ground instances the rule decides what
//!   evaluation decides; the data judgement reads normal forms modulo them; and the normal-form
//!   model that follows from the pairs when evaluation terminates (the premise kink reads)
//!   satisfies composition (`Term::injection` composes chains), no confusion and the overload
//!   axioms (lowest forms are unique). Composition and no confusion are conventions whose scope
//!   leaves out a definition that declares several `sortInjection{}()` symbols
//!   (kk:t399-inj-coherence-convention [ruling.kore] (4), kk:t841-several-sort-injections
//!   [ruling] (4)), and so is the injectivity of `inj` read above: there the membership literals
//!   refute nothing.
//! - **collection memberships**: a conjunct requiring `LIST.in(e, l)`, `SET.in(e, s)` or
//!   `MAP.in_keys(e, m)` true or false (not under `\not`, through `notBool`) is read against the
//!   collection's *members* when the collection is a list term without middle, a set or map term
//!   without rest, or `MAP.values(m)` (for `LIST.in`) or `MAP.keys(m)` (for `SET.in`) of a map
//!   term `m` without rest. The members are built as the hooks build them: a list's or set's
//!   elements as held, a map's keys (`in_keys`), and `m`'s values or keys converted to the element
//!   sort of the list or set the applied `values` or `keys` symbol declares, as those hooks
//!   convert them. `e` is read at the element sort as the membership hooks read it
//!   (`collection_item::read`), and only an item read as an element is used. Required true, the
//!   conjunct adds `\equals(e, x)` for its one member `x`, the disjunction of the `\equals(e, x_i)`
//!   for several members, and is refuted for none; required false, it adds
//!   `\not(\equals(e, x_i))` for each member. Two injections from one sort into one sort are
//!   compared by their operands (`inj` is injective). The conjunct holds only where `e` and the
//!   collection are defined, hence their members, and then the hook is true exactly when `e`
//!   equals a member: a defined list is the sequence of its elements, a defined set or map (its
//!   elements or keys pairwise distinct, none in its rest) the finite set or map of its elements
//!   or bindings, and `values` and `keys` list each binding's value or key once, in an order not
//!   read here (only the multiset is). So every added conjunct holds wherever the conjunction
//!   does. Not read: a list with a middle or a collection with a rest, which may hold `e`, and a
//!   `\not` of a membership, which also holds where an operand is undefined. The conjunction is
//!   refuted when it is contradictory as it is or with the added conjuncts: an added disjunction
//!   may push the cases past 16, and the conjunction as it is keeps every refutation it has. The
//!   added conjuncts serve only this decision; the equalities the join may apply and the
//!   literals of the equality classes are read from the conjuncts as they are.
//!
//! **Guards as written.** Where the simplified conjunction would leave the pair open (or the
//! simplifier fails or stops on it), the conditions are also read as written: each equation's
//! `requires` instantiated by the pair's unifier, with its definedness stated, before the
//! simplifier rewrites their conjunction ([`complementary_as_written`]). Only the literal rules
//! above are applied to them (complementary literals, and atoms true or false on every instance
//! where they are defined), to the guards with the operands of their nested conjunctions (the
//! rule above), with the same reading of `notBool` and the same caveat for `\not`;
//! stating definedness keeps a guard `\equals(C, true)` as written (its side `true` is defined)
//! and adds conjuncts beside it. The two guards of a function split on a condition `C` and its
//! negation (`requires C` beside `requires notBool C`) are then one written term `C` required
//! true and false. Each conjunct holds only where `C` is defined and has the value it requires,
//! so `C ∧ ¬C` holds on no instance whatever `C` unfolds to: the reading needs no evaluation of
//! `C`, so it is sound in every model where the simplified reading is. The two sides are
//! comparable because they are instances of written terms by the one unifier and by nothing else:
//! a term written identically in both guards is one term after instantiation, whatever its
//! function symbols' equations make of it. After simplification they need not be, which is why
//! this reading is kept beside the one above: the simplifier rewrites `C` and `notBool C` each
//! into its own Boolean normal form (a negation pushed inward, a conjunction of the unfolded
//! function's tests), and its disjunctions may be more than the cases above split: the guard
//! `L orBool F(X, Y)` with `F(X, Y) = a(X) andBool a(Y) andBool (u(X) ==K c1 orBool u(X) ==K c2
//! orBool u(X) ==K c3) andBool (the same of Y)` beside its negation simplifies to `a(X)`, `a(Y)`,
//! `L` false, a disjunction of three equalities for each of `X` and `Y`, and the disjunction of
//! the two ways the negation fails, which is 3 · 3 · 2 = 18 cases, more than [`DISJUNCT_CASES`],
//! though each case is refuted (with two equalities each, 8 cases, they are split and refuted).
//! The reading as written only turns conjunctions the simplified reading leaves open into
//! refuted ones, wherever the check asks (a pair's conditions, and those the join asks about);
//! every other answer is the simplified reading's.
//!
//! Every remaining conjunct `X = t` (a variable equal to a term without `X`) is an equality every
//! instance satisfying the conditions has, which the join may apply (`confluence.rs`).

use std::{collections::BTreeSet, sync::Arc};

use num_bigint::BigInt;
use rustc_hash::FxHashMap;

use crate::{
    builtin::{CollectionOperand, ResultCollection, read_collection_item},
    definition::BackendDefinition,
    matching::SortGraph,
    rule::{Concreteness, Predicate, RewriteRule, RuleRhs, TermIndex},
    substitution::{Substitution, substitute},
    term::{DomainKind, Name, Sort, Term, TermKind},
};

/// The ordered domain of a strict-order atom (`<Int` or `<String`).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum OrderDomain {
    Int,
    String,
}

/// A Boolean atom up to the arithmetic and string-order identities above.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Atom {
    /// `left <Int right` or `left <String right`.
    Less(OrderDomain, Term, Term),
    /// `left == right` (`INT.eq`, `KEQUAL.eq`, `BOOL.eq`, `STRING.eq`), arguments in term order.
    Equal(Term, Term),
    Other(Term),
}

/// Whether the conjuncts are contradictory by the rules of the module documentation, the domain
/// kinds of their sorts and the membership predicates read in `definition`.
#[cfg(test)]
/// ```toml algorithm-site
/// id = "backend.confluence.critical_pairs"
/// role = "part"
/// sites = ["contradictory", "contradictory_in", "contradictory_without_cases", "memberships", "literal_values", "equalities_with_bounds", "impl Classes", "impl Differences"]
/// ```
pub(super) fn contradictory(definition: &BackendDefinition, conjuncts: &[Predicate]) -> bool {
    contradictory_in(definition, &memberships(definition), conjuncts)
}

/// [`contradictory`] with the definition's membership predicates already read ([`memberships`]).
/// The conjuncts are tried as they are and, when their collection memberships add conjuncts
/// ([`collection_memberships`]), with those too: an added disjunction may push the cases past
/// [`DISJUNCT_CASES`], so the conjuncts as they are keep every refutation they have.
pub(super) fn contradictory_in(
    definition: &BackendDefinition,
    memberships: &Memberships,
    conjuncts: &[Predicate],
) -> bool {
    let contradictory = |conjuncts: &[Predicate]| {
        contradictory_without_cases(definition, memberships, conjuncts)
            || cases_contradictory(definition, memberships, conjuncts)
    };
    let memberships_read =
        |conjuncts: &[Predicate]| match collection_memberships(definition, conjuncts) {
            Expansion::Refuted => true,
            Expansion::Unchanged => contradictory(conjuncts),
            Expansion::Added(expanded) => contradictory(conjuncts) || contradictory(&expanded),
        };
    // The conjuncts as they are first, then with the operands their conjunctions state (module
    // documentation, "nested conjunctions"): an added disjunction may push the cases past
    // [`DISJUNCT_CASES`], so the conjuncts as they are keep every refutation they have.
    memberships_read(conjuncts)
        || with_conjunction_operands(definition, conjuncts)
            .is_some_and(|expanded| memberships_read(&expanded))
}

/// What the collection memberships among the conjuncts add (module documentation, "collection
/// memberships").
enum Expansion {
    /// No membership is read.
    Unchanged,
    /// A membership is required true in a collection without members.
    Refuted,
    /// The conjuncts, then the conjuncts the memberships imply.
    Added(Vec<Predicate>),
}

/// The conjuncts each collection membership implies about its item and the collection's members
/// (module documentation, "collection memberships").
fn collection_memberships(definition: &BackendDefinition, conjuncts: &[Predicate]) -> Expansion {
    let open = super::switches::active().collection_membership_reads_open;
    let sorts = Some(definition.sort_graph());
    let mut added = Vec::new();
    for conjunct in conjuncts {
        if matches!(conjunct, Predicate::Not(_)) {
            continue;
        }
        let Some((term, polarity)) = literal(definition, conjunct) else {
            continue;
        };
        let (Atom::Other(term), polarity) = atom(&term, polarity) else {
            continue;
        };
        let Some((hook, [item, collection])) = hooked(&term) else {
            continue;
        };
        let Some((element_sort, members)) = collection_members(sorts, hook, collection, open)
        else {
            continue;
        };
        let item = match read_collection_item(sorts, item, &element_sort) {
            CollectionOperand::Element(item) => item.into_owned(),
            CollectionOperand::Wider { .. } | CollectionOperand::Unrelated => continue,
        };
        let equal = |member: &Term| {
            let several = definition.sort_graph().several_sort_injections();
            let (left, right) = peel_injections(several, &item, member);
            Predicate::Equals(left, right)
        };
        if polarity {
            match members.as_slice() {
                [] => return Expansion::Refuted,
                [member] => added.push(equal(member)),
                _ => added.push(Predicate::Or(members.iter().map(equal).collect())),
            }
        } else {
            added.extend(
                members
                    .iter()
                    .map(|member| Predicate::Not(Arc::new(equal(member)))),
            );
        }
    }
    if added.is_empty() {
        return Expansion::Unchanged;
    }
    let mut expanded = conjuncts.to_vec();
    expanded.extend(added);
    Expansion::Added(expanded)
}

/// The element sort of the collection a membership hook (`LIST.in`, `SET.in`, `MAP.in_keys`)
/// reads, and its members as the hooks hold them: the elements of a list term without middle or
/// of a set term without rest, the keys of a map term without rest, and the values (`LIST.in` of
/// `MAP.values`) or keys (`SET.in` of `MAP.keys`) of a map term without rest, converted to the
/// element sort of the list or set the applied symbol declares, as `MAP.values` and `MAP.keys`
/// build them. `open` (a defect switch) also takes the known members of a list with a middle or
/// of a collection with a rest.
fn collection_members(
    sorts: Option<&SortGraph>,
    hook: &str,
    collection: &Term,
    open: bool,
) -> Option<(Sort, Vec<Term>)> {
    match (hook, collection.kind()) {
        (
            "LIST.in",
            TermKind::List {
                definition,
                heads,
                rest,
            },
        ) => {
            let mut members = heads.iter().cloned().collect::<Vec<_>>();
            match rest {
                None => {}
                Some((_, tails)) if open => members.extend(tails.iter().cloned()),
                Some(_) => return None,
            }
            Some((definition.element_sort, members))
        }
        (
            "SET.in",
            TermKind::Set {
                definition,
                elements,
                rest,
            },
        ) if rest.is_none() || open => {
            Some((definition.element_sort, elements.iter().cloned().collect()))
        }
        (
            "MAP.in_keys",
            TermKind::Map {
                definition,
                entries,
                rest,
            },
        ) if rest.is_none() || open => Some((
            definition.key_sort,
            entries.iter().map(|(key, _)| key.clone()).collect(),
        )),
        (
            "LIST.in" | "SET.in",
            TermKind::Application {
                symbol, arguments, ..
            },
        ) => {
            let [map] = arguments.as_slice() else {
                return None;
            };
            let TermKind::Map {
                definition,
                entries,
                rest,
            } = map.kind()
            else {
                return None;
            };
            if rest.is_some() && !open {
                return None;
            }
            let result =
                ResultCollection::declared(symbol.attributes.result_collection.as_ref(), sorts);
            match (hook, symbol.attributes.hook.as_deref()) {
                ("LIST.in", Some("MAP.values")) => result.list_elements(
                    entries.iter().map(|(_, value)| value.clone()).collect(),
                    &definition.value_sort,
                ),
                ("SET.in", Some("MAP.keys")) => result.set_elements(
                    entries.iter().map(|(key, _)| key.clone()).collect(),
                    &definition.key_sort,
                ),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Two injections from one sort into one sort, compared by their operands (`inj` is injective);
/// any other two terms as they are. Injectivity is a convention whose scope leaves out a
/// definition that declares several `sortInjection{}()` symbols (`several`;
/// kk:t399-inj-coherence-convention [ruling.kore] (4)): there two injections are compared as
/// they are.
fn peel_injections(several: bool, left: &Term, right: &Term) -> (Term, Term) {
    if several {
        return (left.clone(), right.clone());
    }
    match (left.kind(), right.kind()) {
        (
            TermKind::Injection {
                source: left_source,
                target: left_target,
                term: left_term,
            },
            TermKind::Injection {
                source: right_source,
                target: right_target,
                term: right_term,
            },
        ) if left_source == right_source && left_target == right_target => {
            (left_term.clone(), right_term.clone())
        }
        _ => (left.clone(), right.clone()),
    }
}

/// The most disjunctive conjuncts, and the most combinations of their disjuncts, that
/// [`cases_contradictory`] splits on.
const DISJUNCTIONS: usize = 3;
const DISJUNCT_CASES: usize = 16;

/// One step of splitting a disjunctive conjunct: an ML `\or`, or a connective required true or
/// false not under `\not` (`a orBool b` or `a orElseBool b` required true holds only where `a` or
/// `b` is `true`; `a andBool b` or `a andThenBool b` required false, also written
/// `notBool (a andBool b)`, only where one is `false`).
fn split_disjunction_once(
    definition: &BackendDefinition,
    conjunct: &Predicate,
) -> Option<Vec<Predicate>> {
    if let Predicate::Or(items) = conjunct {
        return Some(items.to_vec());
    }
    if matches!(conjunct, Predicate::Not(_)) {
        return None;
    }
    let (mut term, mut polarity) = literal(definition, conjunct)?;
    while let Some(("BOOL.not", [inner])) = hooked(&term) {
        let inner = inner.clone();
        term = inner;
        polarity = !polarity;
    }
    let (value, [left, right]) = (match hooked(&term)? {
        ("BOOL.or" | "BOOL.orElse", operands) if polarity => Some((true, operands)),
        ("BOOL.and" | "BOOL.andThen", operands) if !polarity => Some((false, operands)),
        _ => None,
    })?
    else {
        return None;
    };
    let side = |operand: &Term| {
        let literal = definition
            .domain_value(operand.sort(), if value { "true" } else { "false" })
            .ok()?;
        Some(Predicate::Equals(operand.clone(), literal))
    };
    Some(vec![side(left)?, side(right)?])
}

/// Breadth-first recursive flattening of a 1-level disjunction's leaves up to [`DISJUNCT_CASES`].
/// Whenever flattening a child would exceed [`DISJUNCT_CASES`], that child is kept un-split as a
/// single leaf.
fn flatten_disjuncts(definition: &BackendDefinition, initial: Vec<Predicate>) -> Vec<Predicate> {
    let mut queue = std::collections::VecDeque::from(initial);
    let mut leaves = Vec::new();
    while let Some(item) = queue.pop_front() {
        let Some(children) = split_disjunction_once(definition, &item) else {
            leaves.push(item);
            continue;
        };
        if leaves.len() + queue.len() + children.len() <= DISJUNCT_CASES {
            queue.extend(children);
        } else {
            leaves.push(item);
        }
    }
    leaves
}

/// The operands a conjunct states by itself: for `a andBool b` or `a andThenBool b` required true,
/// or `a orBool b` or `a orElseBool b` required false (read through `notBool`, not under `\not`),
/// each operand required that value, and the operands each of those states in turn (module
/// documentation, "nested conjunctions"). Nothing for any other conjunct.
///
/// What `andBool`, `orBool` and `notBool` compute on two Bool values is what K's text states
/// plainly beside their productions (crates/k-rust/builtin/domains.md:1104-1124, "AND two
/// boolean values", `hook(BOOL.and)`, `hook(BOOL.or)`, `hook(BOOL.not)`), which a production
/// declared with the hook is by kk:t405-hook-attribute (A), the attribute's meaning being K's
/// by its (2): conjunction, disjunction and negation. Only an operand that may be undefined
/// leaves anything open there (whether the connective short-circuits past it), and this reading
/// states each operand with its value only where the conjunct holds, which needs both operands
/// to have one.
fn conjunction_operands(
    definition: &BackendDefinition,
    conjunct: &Predicate,
    into: &mut Vec<Predicate>,
) {
    if matches!(conjunct, Predicate::Not(_)) {
        return;
    }
    let Some((mut term, mut polarity)) = literal(definition, conjunct) else {
        return;
    };
    while let Some(("BOOL.not", [inner])) = hooked(&term) {
        let inner = inner.clone();
        term = inner;
        polarity = !polarity;
    }
    let operands = match hooked(&term) {
        Some(("BOOL.and" | "BOOL.andThen", operands)) if polarity => operands,
        Some(("BOOL.or" | "BOOL.orElse", operands)) if !polarity => operands,
        _ => return,
    };
    let [left, right] = operands else {
        return;
    };
    let value = if polarity { "true" } else { "false" };
    for operand in [left, right] {
        let Ok(literal) = definition.domain_value(operand.sort(), value) else {
            continue;
        };
        let stated = Predicate::Equals(operand.clone(), literal);
        conjunction_operands(definition, &stated, into);
        into.push(stated);
    }
}

/// The conjuncts, then the operands their conjunctions state at every depth
/// ([`conjunction_operands`]) that are not among them already; `None` when there is none. Each
/// added conjunct holds wherever the conjunct it is read from does, so the conjunction with them
/// holds exactly where the conjuncts do.
fn with_conjunction_operands(
    definition: &BackendDefinition,
    conjuncts: &[Predicate],
) -> Option<Vec<Predicate>> {
    let mut operands = Vec::new();
    for conjunct in conjuncts {
        conjunction_operands(definition, conjunct, &mut operands);
    }
    let mut expanded = conjuncts.to_vec();
    for operand in operands {
        if !expanded.contains(&operand) {
            expanded.push(operand);
        }
    }
    (expanded.len() > conjuncts.len()).then_some(expanded)
}

/// The comparisons a conjunct `a andBool b` required true states, where it is equivalent to
/// them: each operand, at every depth, is an `andBool` of such operands or an integer
/// comparison (`INT.lt`, `INT.le`, `INT.gt`, `INT.ge`, `INT.eq`, `INT.ne`) of two operands each
/// an element variable of a sort whose domain kind is the integers or an integer literal, and the
/// result is each comparison required true. Every leaf has exactly one value (an element variable
/// denotes one element, a literal one integer, kk:t405-hook-attribute (3), and each comparison is
/// a total operation on two integers, K's text, domains.md), so every operand is defined, and on
/// two Bool values `andBool` is conjunction as K's text states it plainly
/// (crates/k-rust/builtin/domains.md:1104-1121, "AND two boolean values", `hook(BOOL.and)`;
/// kk:t405-hook-attribute (A), the attribute's meaning being K's by its (2)): the conjunct holds
/// exactly where every comparison does, in both directions. No short-circuit question arises,
/// since no operand may be undefined. `None` for any other conjunct, an `andThenBool`, and a
/// conjunction with any operand that may be undefined (an application of another symbol, a set
/// variable, a term of another sort): that one is not split, whole or in part.
pub(crate) fn defined_comparison_conjuncts(
    definition: &BackendDefinition,
    conjunct: &Predicate,
) -> Option<Vec<Predicate>> {
    fn leaves<'a>(
        definition: &BackendDefinition,
        term: &'a Term,
        into: &mut Vec<&'a Term>,
    ) -> bool {
        let integer = |operand: &Term| match operand.kind() {
            TermKind::Variable(variable) => {
                variable.kind == crate::term::VariableKind::Element
                    && definition.domain_kind(&operand.sort()) == Some(DomainKind::Int)
            }
            TermKind::DomainValue { sort, .. } => {
                definition.domain_kind(sort) == Some(DomainKind::Int)
            }
            _ => false,
        };
        match hooked(term) {
            Some(("BOOL.and", [left, right])) => {
                leaves(definition, left, into) && leaves(definition, right, into)
            }
            Some((
                "INT.lt" | "INT.le" | "INT.gt" | "INT.ge" | "INT.eq" | "INT.ne",
                [left, right],
            )) if integer(left) && integer(right) => {
                into.push(term);
                true
            }
            _ => false,
        }
    }
    if matches!(conjunct, Predicate::Not(_)) {
        return None;
    }
    let (term, true) = literal(definition, conjunct)? else {
        return None;
    };
    if !matches!(hooked(&term), Some(("BOOL.and", _))) {
        return None;
    }
    let mut comparisons = Vec::new();
    if !leaves(definition, &term, &mut comparisons) {
        return None;
    }
    comparisons
        .into_iter()
        .map(|comparison| {
            let literal = definition.domain_value(comparison.sort(), "true").ok()?;
            Some(Predicate::Equals(comparison.clone(), literal))
        })
        .collect()
}

/// Whether the conjuncts are contradictory by cases: for at most [`DISJUNCTIONS`] disjunctive
/// conjuncts and [`DISJUNCT_CASES`] combinations of their disjuncts, every combination with the
/// other conjuncts is contradictory ([`contradictory_without_cases`], or with its nested
/// conjunctions expanded via [`with_conjunction_operands`]). A disjunctive conjunct holds only
/// where one of its disjuncts does, so the conjunction holds only where one of the combinations
/// does. Tries 1-level [`split_disjunction_once`] first (ensuring strict monotonicity: a large
/// sub-disjunction contradicted as a whole beside `\not(...)` is never lost to deeper splitting),
/// then falls back to recursively flattened [`flatten_disjuncts`] when flattening deepens at least
/// one disjunctive conjunct.
fn cases_contradictory(
    definition: &BackendDefinition,
    memberships: &Memberships,
    conjuncts: &[Predicate],
) -> bool {
    let mut shallow = Vec::new();
    let mut rest = Vec::new();
    for conjunct in conjuncts {
        if shallow.len() < DISJUNCTIONS
            && let Some(items) = split_disjunction_once(definition, conjunct)
        {
            shallow.push(items);
        } else {
            rest.push(conjunct.clone());
        }
    }
    if shallow.is_empty() {
        return false;
    }
    if cases_refuted(definition, memberships, &shallow, &rest) {
        return true;
    }
    let deep = shallow
        .iter()
        .map(|items| flatten_disjuncts(definition, items.clone()))
        .collect::<Vec<_>>();
    deep != shallow && cases_refuted(definition, memberships, &deep, &rest)
}

fn cases_refuted(
    definition: &BackendDefinition,
    memberships: &Memberships,
    split: &[Vec<Predicate>],
    rest: &[Predicate],
) -> bool {
    let Some(cases) = split
        .iter()
        .try_fold(1_usize, |acc, items| acc.checked_mul(items.len()))
    else {
        return false;
    };
    if split.is_empty() || cases > DISJUNCT_CASES {
        return false;
    }
    let misread = super::switches::active().misread_disjunction;
    let mut refuted = 0;
    for case in 0..cases {
        let mut conjunction = rest.to_vec();
        let mut index = case;
        for disjuncts in split {
            let mut chosen = BTreeSet::new();
            super::flatten(disjuncts[index % disjuncts.len()].clone(), &mut chosen);
            conjunction.extend(chosen);
            index /= disjuncts.len();
        }
        let refuted_case = conjunction.contains(&Predicate::False)
            || contradictory_without_cases(definition, memberships, &conjunction)
            || with_conjunction_operands(definition, &conjunction).is_some_and(|expanded| {
                contradictory_without_cases(definition, memberships, &expanded)
            });
        if refuted_case {
            refuted += 1;
            if misread {
                return true;
            }
        } else if !misread {
            return false;
        }
    }
    refuted == cases
}

/// [`contradictory`] without splitting disjunctions.
fn contradictory_without_cases(
    definition: &BackendDefinition,
    memberships: &Memberships,
    conjuncts: &[Predicate],
) -> bool {
    let facts = Definedness::of(definition, conjuncts);
    let literals = |functional, admit: Admit<'_>| {
        literals_contradictory(definition, &facts, conjuncts, functional, admit)
    };
    let members = |functional, admit: Admit<'_>| {
        memberships_contradictory(
            definition,
            memberships,
            &facts,
            conjuncts,
            functional,
            admit,
        )
    };
    let integers = IntegerReaders::of(definition, conjuncts);
    let bounds = |admit: Admit<'_>| integers.bounds(admit);
    let differences = |admit: Admit<'_>| integers.differences(admit);
    // Every reader asking nothing first (a8 2026-12-03, Q9): a refutation one reader makes
    // asking nothing rests on no reading, though another reader, tried first, would make it
    // resting on one (the complementary literals over `fa(X)`, defined only under
    // `functional-axiom`, beside a comparison that shows `fa(X)` defined to the integer bounds).
    let nothing: Admit<'_> = &one_element_asking_nothing;
    if literals(false, nothing)
        || bounds(nothing)
        || differences(nothing)
        || members(false, nothing)
    {
        return true;
    }
    refuted_reading_last(&literals)
        || Classes::of(
            definition,
            conjuncts,
            super::switches::active().misread_literal_classes,
        )
        .is_none()
        || refuted_asking_last(&bounds)
        || refuted_asking_last(&differences)
        || refuted_reading_last(&members)
}

/// The two integer readers over one conjunction, the integer bounds and the linear integer
/// arithmetic (module documentation), each with the terms of its lone witness, which it reads as
/// one valuation asking nothing ([`lone_witness_terms`]). Only the refutations take the lone
/// witness, never the equalities the join applies ([`equalities_with_bounds`]).
struct IntegerReaders<'a> {
    definition: &'a BackendDefinition,
    conjuncts: &'a [Predicate],
    lone_key: BTreeSet<Term>,
    lone_atoms: BTreeSet<Term>,
}

impl<'a> IntegerReaders<'a> {
    fn of(definition: &'a BackendDefinition, conjuncts: &'a [Predicate]) -> Self {
        let lone_key = lone_witness_terms(
            definition,
            conjuncts,
            &|conjunct| integer_constraint(definition, conjunct).map(|(key, ..)| vec![key]),
            false,
        );
        let lone_atoms = lone_witness_terms(
            definition,
            conjuncts,
            &|conjunct| {
                linear_constraint(definition, conjunct)
                    .map(|(form, ..)| form.mentioned.into_iter().collect())
            },
            true,
        );
        Self {
            definition,
            conjuncts,
            lone_key,
            lone_atoms,
        }
    }

    /// Whether the integer bounds leave some key no integer, reading a `\not` constraint where
    /// `admit` holds of its key or it is a lone witness's.
    fn bounds(&self, admit: Admit<'_>) -> bool {
        integer_bounds_empty(self.definition, self.conjuncts, &|key: &Term| {
            self.lone_key.contains(key) || admit(key)
        })
    }

    /// Whether the linear integer arithmetic leaves the conjunction no valuation, reading a
    /// `\not` constraint where `admit` holds of each atom it mentions or they are a lone
    /// witness's.
    fn differences(&self, admit: Admit<'_>) -> bool {
        Differences::of(self.definition, self.conjuncts, &|atom: &Term| {
            self.lone_atoms.contains(atom) || admit(atom)
        })
        .is_none()
    }
}

/// Whether `known`, predicates that hold on every instance considered, imply `obligation` there,
/// by the integer readers alone: the integer bounds or the linear integer arithmetic refute
/// `known` beside the obligation's negation, asking nothing (a `\not` read as one valuation only
/// of terms that denote one element asking nothing, [`one_element_asking_nothing`], or of a lone
/// witness, [`lone_witness_terms`]). An instance where `known` holds and `obligation` does not
/// would satisfy that conjunction, and the readers show none does. An `\or` obligation is
/// implied where one of its disjuncts is, an `\and` where each conjunct is
/// ([`implied_by_integers_flat`]): the domain an open power states, `E >=Int 0` or the deferred
/// definedness of the application (`definedness::power_domain_in_every_reading`), is implied
/// where its stated region is.
///
/// The negation is `\not(obligation)`, which holds also where the obligation's terms are
/// undefined, so the readers read it only where they show its terms defined, as every `\not`
/// (module documentation, "literals under `\not`"). Where the obligation is a Boolean literal
/// (its term `t` required `b`, [`literal`]) whose term is `ceil_free` and denotes one element
/// asking nothing, `t` has exactly one value at every valuation, `true` or `false` (a Boolean
/// sort has those two), so the obligation fails exactly where `t` is `not b`: the negation is
/// that literal, read as it is, and with the operands its conjunctions state (module
/// documentation, "nested conjunctions"; `a orBool c` false states `a` false and `c` false).
///
/// Neither reader takes a reading or records one: the integer hooks they read are total and
/// exact on the unbounded integers (`Int`), and asking nothing admits no term whose one element
/// rests on kk:t400-ctor-functional or kk:t440-hookless-token-dv. So `0 <=Int E`,
/// `notBool (E <Int 0)` and `E >=Int 0`, each required true, imply `\equals(E >=Int 0, true)`
/// and `\equals(E >=Int 0 orBool B ==Int 1, true)`; `E >=Int -1` does not, nor does a bound on
/// another variable.
#[must_use]
pub fn implied_by_integers(
    definition: &BackendDefinition,
    known: &[Predicate],
    obligation: &Predicate,
) -> bool {
    let mut conjuncts = BTreeSet::new();
    for predicate in known {
        super::flatten(predicate.clone(), &mut conjuncts);
    }
    if conjuncts.contains(&Predicate::False) {
        return true;
    }
    let known = conjuncts.into_iter().collect::<Vec<_>>();
    implied_by_integers_flat(definition, &known, obligation)
}

/// [`implied_by_integers`] over `known` flattened. A disjunction is implied where one of its
/// disjuncts is, a conjunction where each of its conjuncts is: each disjunct implies the
/// disjunction, and a conjunction holds where all of its conjuncts do.
fn implied_by_integers_flat(
    definition: &BackendDefinition,
    known: &[Predicate],
    obligation: &Predicate,
) -> bool {
    match obligation {
        Predicate::True => return true,
        Predicate::Or(disjuncts) => {
            return disjuncts
                .iter()
                .any(|disjunct| implied_by_integers_flat(definition, known, disjunct));
        }
        Predicate::And(conjuncts) => {
            return conjuncts
                .iter()
                .all(|conjunct| implied_by_integers_flat(definition, known, conjunct));
        }
        _ => {}
    }
    let mut conjuncts = known.iter().cloned().collect::<BTreeSet<_>>();
    let negation = literal(definition, obligation)
        .filter(|(term, _)| term.ceil_free() && one_element_asking_nothing(term))
        .and_then(|(term, polarity)| {
            let value = if polarity { "false" } else { "true" };
            let literal = definition.domain_value(term.sort(), value).ok()?;
            Some(Predicate::Equals(term, literal))
        })
        .unwrap_or_else(|| match obligation {
            // A predicate is `\top` or `\bottom`, so `\not(\not(P))` is `P`: the negation of a
            // `\not` obligation is what it negates, read as known conjuncts (the span outside
            // which `builtin::DomainAtom::OutsideOpenSpan` holds, `low <= x < high`, is refuted
            // beside the facts as its two bounds).
            Predicate::Not(negated) => (**negated).clone(),
            _ => Predicate::Not(Arc::new(obligation.clone())),
        });
    super::flatten(negation, &mut conjuncts);
    let conjuncts = conjuncts.into_iter().collect::<Vec<_>>();
    refuted_by_integers_flat(definition, &conjuncts)
}

/// Whether `predicate` is built of integer comparisons alone: a comparison the linear integer
/// arithmetic reads ([`integer_comparison`]: an `Int` hook's comparison required true or false,
/// or an `\equals` of two `Int` terms), or `\and`, `\or` or `\not` of such predicates. These are
/// the integer atoms [`implied_by_integers`] can show implied; anything else it is not asked
/// about by the conjunction simplifier.
#[must_use]
pub(crate) fn integer_atoms_only(definition: &BackendDefinition, predicate: &Predicate) -> bool {
    match predicate {
        Predicate::And(inner) | Predicate::Or(inner) => {
            !inner.is_empty()
                && inner
                    .iter()
                    .all(|inner| integer_atoms_only(definition, inner))
        }
        Predicate::Not(inner) if matches!(**inner, Predicate::And(_) | Predicate::Or(_)) => {
            integer_atoms_only(definition, inner)
        }
        _ => integer_comparison(definition, predicate).is_some(),
    }
}

/// Whether the integer readers alone refute `known`, predicates that hold on every instance
/// considered, asking nothing, as [`implied_by_integers`] refutes its facts beside an
/// obligation's negation: no instance satisfies every one of them. `\bottom` among them is
/// refuted.
#[must_use]
pub fn refuted_by_integers(definition: &BackendDefinition, known: &[Predicate]) -> bool {
    let mut conjuncts = BTreeSet::new();
    for predicate in known {
        super::flatten(predicate.clone(), &mut conjuncts);
    }
    conjuncts.contains(&Predicate::False)
        || refuted_by_integers_flat(definition, &conjuncts.into_iter().collect::<Vec<_>>())
}

/// [`refuted_by_integers`] over flattened conjuncts: the integer bounds or the linear integer
/// arithmetic refute them as they are, or with the operands their conjunctions state (module
/// documentation, "nested conjunctions").
fn refuted_by_integers_flat(definition: &BackendDefinition, conjuncts: &[Predicate]) -> bool {
    let refuted = |conjuncts: &[Predicate]| {
        let integers = IntegerReaders::of(definition, conjuncts);
        let nothing: Admit<'_> = &one_element_asking_nothing;
        integers.bounds(nothing) || integers.differences(nothing)
    };
    refuted(conjuncts)
        || with_conjunction_operands(definition, conjuncts)
            .is_some_and(|expanded| refuted(&expanded))
}

/// The Boolean term a predicate requires and whether it requires it true, for a predicate not
/// under `\not` (`\equals` of the term with a Boolean literal, or the term itself); `None`
/// otherwise. Such a predicate holds only where the term is defined and has exactly that value.
pub(crate) fn required_boolean(
    definition: &BackendDefinition,
    predicate: &Predicate,
) -> Option<(Term, bool)> {
    if matches!(predicate, Predicate::Not(_)) {
        return None;
    }
    literal(definition, predicate)
}

/// The value of the Boolean term `leaf` where the predicate `assumed` holds, read from the
/// literal `assumed` states (not under `\not`, [`required_boolean`]) when its term is `leaf` up
/// to `notBool`, the comparison identities and the negation `=/=` of each equality `==`
/// (`INT.ne`, `STRING.ne`, `KEQUAL.ne`, `BOOL.ne`; module documentation, "complementary
/// literals"): the two are one atom, required with the polarity the literal gives it. `None`
/// where `assumed` states no literal of `leaf`'s atom. The literal states its term defined, so
/// `leaf` is defined there too: each hook named is total on the values of its sort, and the
/// two terms hold the same operands.
pub(crate) fn literal_value_of(
    definition: &BackendDefinition,
    assumed: &Predicate,
    leaf: &Term,
) -> Option<bool> {
    let (term, polarity) = required_boolean(definition, assumed)?;
    let (stated, stated_polarity) = atom(&term, polarity);
    let (asked, asked_polarity) = atom(leaf, true);
    (stated == asked).then_some(stated_polarity == asked_polarity)
}

/// The value of the Boolean term `leaf` on every instance where it is defined and denotes one
/// element, read from its atom alone: an equality of a term with itself is true and a strict
/// comparison of a term with itself false ([`holds_where_defined`], [`fails_where_defined`]); an
/// equality of two domain values of one sort whose domain kind is the integers, the strings or
/// the Booleans is true exactly when they are one value (each hook is equality on its domain,
/// and the canonical text of each value is one: `DomainKind`), and `<Int` / `<String` of two
/// literals of that domain is their order. `None` for any other atom.
pub(crate) fn ground_value_of(definition: &BackendDefinition, leaf: &Term) -> Option<bool> {
    if !one_element_asking_nothing(leaf) {
        return None;
    }
    let (atom, polarity) = atom(leaf, true);
    let value = if holds_where_defined(&atom) {
        true
    } else if fails_where_defined(&atom) {
        false
    } else {
        match &atom {
            Atom::Less(OrderDomain::Int, left, right) => {
                integer(definition, left)? < integer(definition, right)?
            }
            Atom::Less(OrderDomain::String, left, right) => {
                string_value(definition, left)? < string_value(definition, right)?
            }
            Atom::Equal(left, right) => match (left.kind(), right.kind()) {
                (
                    TermKind::DomainValue {
                        sort: left_sort,
                        value: left_value,
                    },
                    TermKind::DomainValue {
                        sort: right_sort,
                        value: right_value,
                    },
                ) if left_sort == right_sort => match definition.domain_kind(left_sort)? {
                    DomainKind::Int => integer(definition, left)? == integer(definition, right)?,
                    DomainKind::String | DomainKind::Bool => left_value == right_value,
                    _ => return None,
                },
                _ => return None,
            },
            Atom::Other(_) => return None,
        }
    };
    Some(value == polarity)
}

/// Whether `term` denotes at most one element with no reading taken
/// ([`one_element_asking_nothing`]).
pub(crate) fn one_element_without_reading(term: &Term) -> bool {
    one_element_asking_nothing(term)
}

/// Whether `refuted` refutes the conjuncts with both readings the definedness and the one
/// element of a `\not` literal's terms may rest on asked last, so that the answer records exactly
/// the readings it rests on. `refuted` takes whether a symbol whose one value rests on kk:t397's
/// `functional-axiom` alone ([`one_value_counted`]) shows an application of it defined, and the
/// terms it reads as one element (as in [`refuted_asking_last`]). Without the reading, the
/// element is asked last as there. Otherwise the reading is asked only where counting it refutes,
/// first with no term that rests on another reading, then with every term the readings admit,
/// asking it before the element, and only where counting it is what makes the refutation
/// admitting every term possible: where that refutation needs the element alone and the element
/// was not taken, `functional-axiom` would be asked for a refutation it does not rest on. A
/// refutation needing both readings where the count without `functional-axiom` already refutes
/// admitting every term is thus given up: sound, not complete. Where both readings are needed and the element is not taken,
/// `functional-axiom` is still asked for a refutation not made, which only a scope taking one
/// reading and withholding the other can see. Counting more symbols, or admitting more terms,
/// reads more literals and never refutes fewer conjunctions, so the earlier passes only decide
/// sooner.
fn refuted_reading_last(refuted: &dyn Fn(bool, Admit<'_>) -> bool) -> bool {
    if refuted_asking_last(&|admit| refuted(false, admit)) {
        return true;
    }
    if refuted(true, &one_element_asking_nothing) {
        return crate::open_point::rests_on_functional_axiom();
    }
    !refuted(false, &|_| true)
        && refuted(true, &|_| true)
        && crate::open_point::rests_on_functional_axiom()
        && refuted(true, &Term::at_most_one_element_read)
}

/// Whether the definedness rules count an application of `symbol` as having exactly one value
/// wherever its arguments do: its attributes or a written sentence state it, asking nothing
/// ([`crate::term::SymbolAttributes::exactly_one_value`]), or, where `functional` holds, its one
/// value rests on `functional{}()` alone, which kk:t397-functional-attribute-alone's reading
/// `functional-axiom` states and [`refuted_reading_last`] asks where a refutation rests on it.
fn one_value_counted(symbol: &crate::term::Symbol, functional: bool) -> bool {
    let ok = symbol.attributes.exactly_one_value()
        || (functional && symbol.attributes.one_value_rests_on_functional_axiom());
    if ok {
        symbol.note_definedness_trusted();
    }
    ok
}

/// Which `\not` literals a reader reads: one is read as the negated literal of one valuation of
/// the terms it names only where `admit` holds of each of them.
type Admit<'a> = &'a dyn Fn(&Term) -> bool;

/// Whether `refuted` refutes the conjuncts reading a `\not` literal (or a positive ML `\equals`,
/// [`reads_one_valuation`]) only where each term it reads
/// as one valuation denotes at most one element (module documentation, "literals under `\not`").
/// The element is asked last ([`Term::at_most_one_element_read`]), as for the complementary
/// literals: only where the refutation reading every `\not` literal is made, and only where the
/// one reading no term that rests on a reading does not suffice, so a refutation not made, or
/// made without them, rests on no reading. Fewer literals read never refute more, so the first
/// two passes only decide earlier what the last would.
fn refuted_asking_last(refuted: &dyn Fn(Admit<'_>) -> bool) -> bool {
    refuted(&|_| true)
        && (refuted(&one_element_asking_nothing) || refuted(&Term::at_most_one_element_read))
}

/// Whether `term` denotes at most one element with no reading taken: it holds neither a hookless
/// literal nor a constructor whose one value rests on kk:t400-ctor-functional's `one-value`, the
/// two places [`Term::at_most_one_element_read`] asks a reading; elsewhere that answers yes
/// asking nothing.
fn one_element_asking_nothing(term: &Term) -> bool {
    !term.holds_hookless_literal() && term.constructor_resting_on_one_value().is_none()
}

/// The terms an integer reader reads its *lone witness* over, which it then reads as one
/// valuation asking nothing (module documentation, "literals under `\not`"); empty where there
/// is none. `terms` gives the terms the reader reads a conjunct over, `None` for a conjunct it
/// does not read. The lone witness is the one conjunct the reader reads as one valuation
/// ([`reads_one_valuation`]) over a term that may denote several elements asking nothing (one
/// neither [`one_element_atoms`] forces nor [`one_element_asking_nothing`] admits), where that
/// conjunct is a `\not` (a *lone negative*, a8 2026-12-03) or, where `pointwise` holds, a
/// positive ML `\equals(t, u)` (a8 2026-12-03, KEQUAL-9):
/// - (a) one: two `\not` literals over several elements can fail at different elements, two
///   positive `\equals` can meet at different elements (`\equals(A +Int 1, B)` beside
///   `\equals(B, A)` holds at `A` and `B` all of Int), and a positive `\equals` beside a `\not`
///   can each pick its own (`\equals(A, B)` beside `\not(A <Int B +Int 1)` holds at
///   `A` = `B` = {0, 1}, its literal false at `A` = 1, `B` = 0). Where `pointwise` does not
///   hold (the integer bounds) it is one per key (a8 2026-12-03, Q10): the bounds refute the
///   conjunction by the conjuncts over one key alone, and refuting part of a conjunction refutes
///   it, so `\not(K <Int 5)` beside `K <Int 3` required true is refuted beside a `\not` over
///   another key;
/// - (b) every other conjunct the reader reads is a comparison required true or false, which
///   holds of every element of its terms, or reads its terms as one element asking nothing; a
///   positive ML `\equals` over a term of several elements is equality of sets, not a statement
///   of each element (`\equals(K +Int 1, K)` holds at `K` = all of Int);
/// - (c) where `pointwise` holds, the two sides it relates (the comparison's under a `\not`, the
///   `\equals`'s for a positive witness) together name each *atom* that may denote several
///   elements at most once ([`atoms_named_once`]; a8 2026-12-03, Q19, for the `\equals`, and
///   2026-12-04, Q21, for the `\not`), so that each element of the comparison is the value of
///   one valuation of those atoms: application is pointwise, each occurrence ranging on its own
///   (`\not(K ==Int K +Int 0)` holds of a `K` of two elements, `K - K` of one valuation is 0).
///   The atoms are the refuter's variables, so a valuation of one side's atoms and one of the
///   other's combine into one; distinct atoms sharing a subterm (`h(f(c))` and
///   `h(f(c) +Int 1)`) are two independent choices, as each occurrence of a subterm of several
///   elements is. Two atoms a reader fact relates ([`relating_fact`]) are counted as one group
///   of occurrences, under both witnesses alike. The integer bounds read
///   one key, named once by its comparison, and need no such test; they take no `\equals` as
///   witness (a8's approval is for the linear reader; they read an `\equals` only against an
///   integer literal, which forces its key to one element anyway);
/// - (d) the reader reads it only where its terms are shown defined, as every `\not`; for an
///   `\equals`, a `ceil_free` side or every atom shown defined, either of which makes both sides
///   nonempty (equal sets, one of them nonempty). Where neither side is known nonempty both may
///   be empty, where `\equals` holds of no element at all.
///
/// Then, wherever the conjunction holds, the `\not` fails its literal at some element of its
/// terms, the value of one valuation of them; a positive `\equals(t, u)` has `t` and `u` the
/// same nonempty set, so some element `w` of it is `t` at one valuation of `t`'s subterms and
/// `u` at one of `u`'s, which combine into one valuation at which `t = u`. Every other conjunct
/// holds at that valuation (every term the reader reads is defined, so the valuation extends to
/// them): a single valuation satisfying every literal the reader reads. Where the reader leaves
/// no such valuation, no instance satisfies the conjunction, asking nothing. Not a statement
/// about every element, so not for the equalities the join applies.
fn lone_witness_terms(
    definition: &BackendDefinition,
    conjuncts: &[Predicate],
    terms: &dyn Fn(&Predicate) -> Option<Vec<Term>>,
    pointwise: bool,
) -> BTreeSet<Term> {
    let forced = one_element_atoms(definition, conjuncts);
    let one = |term: &Term| forced.contains(term) || one_element_asking_nothing(term);
    let needing = conjuncts
        .iter()
        .filter_map(|conjunct| {
            if !reads_one_valuation(definition, conjunct) {
                return None;
            }
            let terms = terms(conjunct)?;
            (!terms.iter().all(one)).then_some((conjunct, terms))
        })
        .collect::<Vec<_>>();
    if !pointwise {
        // The integer bounds decide each key on the conjuncts over it alone, so (a) is counted
        // per key (a8 2026-12-03, Q10): a key whose one such conjunct is a `\not` is its lone
        // witness, whatever other keys hold.
        let mut by_key = FxHashMap::<&Term, Vec<&Predicate>>::default();
        for (conjunct, terms) in &needing {
            for key in terms {
                by_key.entry(key).or_default().push(conjunct);
            }
        }
        return by_key
            .into_iter()
            .filter(|(_, witnesses)| matches!(witnesses.as_slice(), [Predicate::Not(_)]))
            .map(|(key, _)| key.clone())
            .collect();
    }
    let [(witness, terms)] = needing.as_slice() else {
        return BTreeSet::new();
    };
    // A `\not` over a comparison, or a positive `\equals`, alike: the two sides it relates.
    let named_once = integer_comparison(definition, witness)
        .is_some_and(|(left, right, ..)| atoms_named_once(definition, &[&left, &right], &one));
    if !named_once {
        return BTreeSet::new();
    }
    terms.iter().cloned().collect()
}

/// Whether the integer terms `sides` together name each atom of their linear forms ([`linear`])
/// that `one` does not hold of at most once, counting an occurrence wherever the linear reader
/// reads one, before coefficients add up or cancel (`f(c) +Int 1` beside `f(c)`, or `K +Int K
/// *Int -1`, name `f(c)` and `K` twice). This is the one count of both lone witnesses, the
/// `\not` and the positive `\equals` ([`lone_witness_terms`]; a8 2026-12-03, Q19, and
/// 2026-12-04, Q21).
///
/// The atoms are the refuter's variables: a fact the linear reader takes about an atom is read
/// from the conjuncts, which hold at every element where a lone witness is read, or it is a fact
/// the reader adds of the atom itself, [`relating_fact`] (today the range facts,
/// [`Differences::range_facts`]). Such a fact relating an atom to its operands' atoms holds of
/// one valuation only where they are read at related elements, so the operands it names are
/// counted as occurrences too (`maxInt(S, R)` beside `S -Int 1` names `S` twice). Two distinct
/// atoms are otherwise independent, whatever subterms they share: application is pointwise per
/// argument, so each occurrence of a subterm of several elements ranges on its own, and
/// `g(s) +Int h(s)` is `{x + y : x in g(s), y in h(s)}`.
fn atoms_named_once(
    definition: &BackendDefinition,
    sides: &[&Term],
    one: &dyn Fn(&Term) -> bool,
) -> bool {
    fn count(definition: &BackendDefinition, term: &Term, counts: &mut FxHashMap<Term, usize>) {
        if integer(definition, term).is_some() {
            return;
        }
        let atom = |counts: &mut FxHashMap<Term, usize>| {
            *counts.entry(term.clone()).or_default() += 1;
            for operand in relating_fact(term).iter().flat_map(RelatingFact::related) {
                count(definition, operand, counts);
            }
        };
        match hooked(term) {
            Some(("INT.add" | "INT.sub", [left, right])) => {
                count(definition, left, counts);
                count(definition, right, counts);
            }
            Some(("INT.mul", [left, right]))
                if linear(definition, left).mentioned.is_empty()
                    || linear(definition, right).mentioned.is_empty() =>
            {
                count(definition, left, counts);
                count(definition, right, counts);
            }
            _ => atom(counts),
        }
    }
    let mut counts = FxHashMap::default();
    for side in sides {
        count(definition, side, &mut counts);
    }
    counts
        .into_iter()
        .all(|(atom, occurrences)| occurrences == 1 || one(&atom))
}

/// The facts the linear reader adds of an integer atom itself, beyond what the conjuncts state:
/// the range facts (module documentation, "linear integer arithmetic"), each a theorem of the
/// atom's hook that holds wherever the atom is defined. [`Differences::range_facts`] records
/// exactly these, and [`atoms_named_once`] counts every operand one relates the atom to as an
/// occurrence. A new fact the reader adds of an atom is registered here, and only here, so that
/// both read it from this one description.
struct RelatingFact<'a> {
    /// The atom is at least 0.
    nonnegative: bool,
    /// The operands `o` with `o <= atom`.
    below: &'a [Term],
    /// The operands `o` with `atom <= o`.
    above: &'a [Term],
}

impl RelatingFact<'_> {
    /// The operands whose atoms the fact relates the atom to.
    fn related(&self) -> impl Iterator<Item = &Term> {
        self.below.iter().chain(self.above)
    }
}

/// The fact the linear reader adds of the atom `term` ([`RelatingFact`]), if any:
/// `STRING.length`, `BYTES.length`, `LIST.size`, `MAP.size` and `SET.size` are at least 0,
/// `INT.abs` is at least 0 and at least its operand, `INT.max` at least and `INT.min` at most
/// each of its operands. The defect switch `misread_min_max` swaps the last two directions.
fn relating_fact(term: &Term) -> Option<RelatingFact<'_>> {
    let none: &[Term] = &[];
    let flipped = super::switches::active().misread_min_max;
    let fact = match hooked(term)? {
        ("STRING.length" | "BYTES.length" | "LIST.size" | "MAP.size" | "SET.size", _) => {
            RelatingFact {
                nonnegative: true,
                below: none,
                above: none,
            }
        }
        ("INT.abs", operands @ [_]) => RelatingFact {
            nonnegative: true,
            below: operands,
            above: none,
        },
        ("INT.max", operands @ [_, _]) if !flipped => RelatingFact {
            nonnegative: false,
            below: operands,
            above: none,
        },
        ("INT.min", operands @ [_, _]) if flipped => RelatingFact {
            nonnegative: false,
            below: operands,
            above: none,
        },
        ("INT.min" | "INT.max", operands @ [_, _]) => RelatingFact {
            nonnegative: false,
            below: none,
            above: operands,
        },
        _ => return None,
    };
    Some(fact)
}

/// Whether the conditions of a pair as written, each instantiated by the pair's unifier and with
/// its definedness stated, before the simplifier rewrites their conjunction, hold complementary
/// literals (module documentation, "guards as written").
pub(super) fn complementary_as_written(
    definition: &BackendDefinition,
    conjuncts: &[Predicate],
) -> bool {
    if super::switches::active().drop_guards_as_written {
        return false;
    }
    // A written guard is read with the operands its conjunctions state at every depth: more
    // conjuncts only give more literals to contradict, so nothing refuted without them is lost.
    let expanded = with_conjunction_operands(definition, conjuncts);
    let conjuncts = expanded.as_deref().unwrap_or(conjuncts);
    let facts = Definedness::of(definition, conjuncts);
    refuted_reading_last(&|functional, admit| {
        literals_contradictory(definition, &facts, conjuncts, functional, admit)
    })
}

/// Whether the Boolean literals of the conjuncts are contradictory: an atom required true and
/// false, false where it is true wherever defined, or true where it is false wherever defined
/// (module documentation, "complementary literals" and "atoms true on every instance where they
/// are defined").
///
/// Definedness counts a symbol whose one value rests on kk:t397's `functional-axiom` alone only
/// where `functional` holds, and a `\not` literal's term is read as one element only where
/// `admit` holds of it; [`refuted_reading_last`] asks both last.
fn literals_contradictory(
    definition: &BackendDefinition,
    facts: &Definedness,
    conjuncts: &[Predicate],
    functional: bool,
    admit: Admit<'_>,
) -> bool {
    // Each atom with each polarity it is required with, and whether a literal not under `\not`
    // requires it so.
    let mut seen = FxHashMap::<(Atom, bool), bool>::default();
    // A literal under `\not` holds also where its term is undefined: it is read only where the
    // term is shown defined wherever the conjunction holds (`Definedness`), or a literal not
    // under `\not` requires the same atom.
    let read = conjuncts
        .iter()
        .filter_map(|conjunct| {
            let (term, polarity) = literal(definition, conjunct)?;
            let negated = matches!(conjunct, Predicate::Not(_));
            let defined = !negated || facts.defined(&term, functional);
            let (atom, polarity) = atom(&term, polarity);
            Some((term, atom, polarity, defined, negated))
        })
        .collect::<Vec<_>>();
    let shown = read
        .iter()
        .filter(|(_, _, _, defined, _)| *defined)
        .map(|(_, atom, _, _, _)| atom.clone())
        .collect::<rustc_hash::FxHashSet<_>>();
    for (term, atom, polarity, defined, negated) in read {
        if !defined && !shown.contains(&atom) {
            continue;
        }
        // Asked last, where the literal is otherwise refuted: a refutation not made rests on no
        // reading.
        if !polarity && holds_where_defined(&atom) && (!negated || identity_read(&atom, admit)) {
            return true;
        }
        if polarity && fails_where_defined(&atom) && (!negated || admit(&term)) {
            return true;
        }
        // A literal not under `\not` states its term exactly `true` or exactly `false`, so with
        // the other polarity required by any literal it is refuted. Two literals under `\not`
        // state only that the term is not exactly `true` and not exactly `false`, which a term
        // denoting both holds (application is pointwise, so an operand of several elements gives
        // one): they are complements only where the term denotes at most one element, asked
        // last as above. The two terms differ at most in a negation or the comparison identities
        // ([`atom`]), so they hold the same operands and one is asked for both.
        if let Some(plain) = seen.get(&(atom.clone(), !polarity))
            && (*plain || !negated || admit(&term))
        {
            return true;
        }
        // Strict orders (`<Int`, `<String`) are asymmetric: `a < b` and `b < a` cannot both hold.
        if polarity
            && let Atom::Less(domain, left, right) = &atom
            && let Some(plain) = seen.get(&(Atom::Less(*domain, right.clone(), left.clone()), true))
            && (*plain || !negated || admit(&term))
        {
            return true;
        }
        *seen.entry((atom, polarity)).or_default() |= !negated;
    }
    false
}

/// The membership predicates of a definition, each with its sort (module documentation,
/// "membership literals").
pub(super) type Memberships = FxHashMap<Name, Sort>;

/// The membership predicates of `definition`: each symbol `p` whose executable equations are
/// exactly `p(kseq(inj{S, KItem}(V:S), dotk)) = true` in its highest priority group and `p(X) =
/// false` in a lower one, with `X` of the argument's sort, both unconditional, without `ensures`,
/// `concrete` or `symbolic`, with `p` unhooked and in no overload relation, mapped to `S`. None
/// when some executable equation is indexed at a bare variable or a conjunction, since such an
/// equation is offered at every index. The meaning is read from the equations, never from the
/// symbol's name.
pub(super) fn memberships(definition: &BackendDefinition) -> Memberships {
    if super::switches::active().loose_membership_recognition {
        return loose_memberships(definition);
    }
    let theory = definition.function_theory();
    let offered_everywhere = [TermIndex::Variable, TermIndex::And].iter().any(|index| {
        theory
            .get(index)
            .is_some_and(|groups| groups.values().any(|group| !group.is_empty()))
    });
    if offered_everywhere {
        return Memberships::default();
    }
    theory
        .iter()
        .filter_map(|(index, groups)| {
            let TermIndex::Symbol(name) = index else {
                return None;
            };
            membership_sort(definition, name, groups).map(|sort| (name.clone(), sort))
        })
        .collect()
}

/// The sort `S` of which `name`, with the equations `groups` by priority, is the membership
/// predicate ([`memberships`]).
fn membership_sort(
    definition: &BackendDefinition,
    name: &Name,
    groups: &std::collections::BTreeMap<u64, Vec<std::sync::Arc<RewriteRule>>>,
) -> Option<Sort> {
    if definition.overloads().is_overloaded(name) {
        return None;
    }
    let mut groups = groups.values();
    let (Some(high), Some(low), None) = (groups.next(), groups.next(), groups.next()) else {
        return None;
    };
    let ([high], [low]) = (high.as_slice(), low.as_slice()) else {
        return None;
    };
    let value = |rule: &RewriteRule| match &rule.rhs {
        RuleRhs::Term(term)
            if rule.requires.is_empty()
                && rule.ensures.is_empty()
                && rule.existentials.is_empty()
                && rule.attributes.executable
                && !rule.attributes.simplification
                && matches!(rule.attributes.concreteness, Concreteness::Unconstrained) =>
        {
            boolean(definition, term)
        }
        _ => None,
    };
    if value(high) != Some(true) || value(low) != Some(false) {
        return None;
    }
    let argument = |rule: &RewriteRule| match rule.lhs.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } if symbol.name == *name && symbol.attributes.hook.is_none() => match arguments.as_slice()
        {
            [argument] => Some(argument.clone()),
            _ => None,
        },
        _ => None,
    };
    // The two rows read here hold no domain value but the Booleans of their results (an
    // argument that is a variable or `kseq(inj(V), dotk)`, no condition), so no literal whose
    // element the definition leaves open (`crate::literal`) can decide what they state.
    let (high, low) = (argument(high)?, argument(low)?);
    if !matches!(low.kind(), TermKind::Variable(_)) || low.sort() != high.sort() {
        return None;
    }
    let item = crate::builtin::k_sequence_item(&high)?;
    matches!(item.kind(), TermKind::Variable(_)).then(|| item.sort())
}

/// A defect switch's recognition: the sort of the first equation of each symbol whose result is
/// `true` and whose argument is a sequence starting with an injection, whatever its other
/// equations, conditions, priorities, tail and injected pattern.
fn loose_memberships(definition: &BackendDefinition) -> Memberships {
    let mut memberships = Memberships::default();
    for (index, groups) in definition.function_theory() {
        let TermIndex::Symbol(name) = index else {
            continue;
        };
        let sort = groups.values().flatten().find_map(|rule| {
            let RuleRhs::Term(result) = &rule.rhs else {
                return None;
            };
            if boolean(definition, result) != Some(true) {
                return None;
            }
            let TermKind::Application { arguments, .. } = rule.lhs.kind() else {
                return None;
            };
            let TermKind::Application {
                arguments: sequence,
                ..
            } = arguments.first()?.kind()
            else {
                return None;
            };
            match sequence.first()?.kind() {
                TermKind::Injection { term, .. } => Some(term.sort()),
                _ => None,
            }
        });
        if let Some(sort) = sort {
            memberships.insert(name.clone(), sort);
        }
    }
    memberships
}

/// The item `u` and sort `S` of a membership atom `p(kseq(inj{T, KItem}(u), dotk))`, `p` the
/// membership predicate of `S`.
fn membership_atom(memberships: &Memberships, term: &Term) -> Option<(Term, Sort)> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    let [argument] = arguments.as_slice() else {
        return None;
    };
    if symbol.attributes.hook.is_some() {
        return None;
    }
    let sort = *memberships.get(&symbol.name)?;
    Some((crate::builtin::k_sequence_item(argument)?.clone(), sort))
}

/// The membership literals of the Boolean term `term` required with `polarity`: `(u, S, b)`
/// says that `u` lies in `S` when `b`, and does not when not `b`. The term is read through
/// `notBool`, `==Bool` and `=/=Bool` against a Boolean literal (each holds only where its
/// operands are defined, so the operand is the literal or its complement there), `andBool` and
/// `andThenBool` required true and `orBool` and `orElseBool` required false (both operands hold,
/// respectively fail). `==K` and `=/=K` are not read yet (module documentation): their branch
/// below gets no operands from [`sequence_item`].
fn membership_literals(
    definition: &BackendDefinition,
    memberships: &Memberships,
    term: &Term,
    polarity: bool,
    literals: &mut Vec<(Term, Sort, bool)>,
) {
    let both = |left: &Term, right: &Term, literals: &mut Vec<_>| {
        membership_literals(definition, memberships, left, polarity, literals);
        membership_literals(definition, memberships, right, polarity, literals);
    };
    match hooked(term) {
        Some(("BOOL.not", [inner])) => {
            membership_literals(definition, memberships, inner, !polarity, literals);
        }
        Some(("BOOL.and" | "BOOL.andThen", [left, right])) if polarity => {
            both(left, right, literals);
        }
        Some(("BOOL.or" | "BOOL.orElse", [left, right])) if !polarity => {
            both(left, right, literals);
        }
        Some((hook @ ("BOOL.eq" | "BOOL.ne" | "KEQUAL.eq" | "KEQUAL.ne"), [left, right])) => {
            // Not read yet for `KEQUAL`: `sequence_item` asks for an injection under the item
            // `k_sequence_item` already returns, so it gives `None` and this branch returns.
            let (left, right) = if hook.starts_with("KEQUAL") {
                match (sequence_item(left), sequence_item(right)) {
                    (Some(left), Some(right)) => (left, right),
                    _ => return,
                }
            } else {
                (left.clone(), right.clone())
            };
            if left.sort() != right.sort() {
                return;
            }
            let (operand, value) = match (boolean(definition, &left), boolean(definition, &right)) {
                (None, Some(value)) => (left, value),
                (Some(value), None) => (right, value),
                _ => return,
            };
            // `operand == value` required true gives the operand `value`, required false its
            // complement (a Boolean sort has the two values); `=/=` the other way round.
            let equal = hook.ends_with(".eq");
            membership_literals(
                definition,
                memberships,
                &operand,
                (value == polarity) == equal,
                literals,
            );
        }
        _ => {
            if let Some((item, sort)) = membership_atom(memberships, term) {
                literals.push((item, sort, polarity));
            }
        }
    }
}

/// Whether the Boolean term `term` is defined on every instance where the conjuncts hold: a
/// membership atom whose item is (its predicate, `kseq` and the injection are total), or an
/// application of a total symbol or a constructor, or an injection, of such terms, or a term
/// [`Definedness::defined`] shows defined. A symbol whose one value rests on kk:t397's
/// `functional-axiom` alone counts only where `functional` holds ([`one_value_counted`]).
fn membership_defined(
    memberships: &Memberships,
    facts: &Definedness,
    items: &rustc_hash::FxHashSet<Term>,
    term: &Term,
    functional: bool,
) -> bool {
    if let Some((item, _)) = membership_atom(memberships, term) {
        return items.contains(&item) || facts.defined(&item, functional);
    }
    if facts.defined(term, functional) {
        return true;
    }
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            symbol.attributes.collection.is_none()
                && one_value_counted(symbol, functional)
                && arguments.iter().all(|argument| {
                    membership_defined(memberships, facts, items, argument, functional)
                })
        }
        TermKind::Injection { term, .. } => {
            membership_defined(memberships, facts, items, term, functional)
        }
        _ => false,
    }
}

/// Whether the membership literals of the conjuncts are contradictory (module documentation,
/// "membership literals"): for some item, the sorts it is required to lie in, with its own sort,
/// have no common lower bound, or one it is required not to lie in is above each of their
/// maximal common lower bounds.
fn memberships_contradictory(
    definition: &BackendDefinition,
    memberships: &Memberships,
    facts: &Definedness,
    conjuncts: &[Predicate],
    functional: bool,
    admit: Admit<'_>,
) -> bool {
    if memberships.is_empty() || definition.sort_graph().several_sort_injections() {
        return false;
    }
    let unguarded = super::switches::active().membership_not_without_definedness;
    let disjoint = super::switches::active().disjoint_incomparable_memberships;
    let mut read = Vec::new();
    for conjunct in conjuncts {
        let Some((term, polarity)) = literal(definition, conjunct) else {
            continue;
        };
        let mut literals = Vec::new();
        membership_literals(definition, memberships, &term, polarity, &mut literals);
        if !literals.is_empty() {
            read.push((term, matches!(conjunct, Predicate::Not(_)), literals));
        }
    }
    // A literal not under `\not` holds only where its term is defined, hence where its items
    // are; one under `\not` holds also where its term is undefined, so it is read only where its
    // whole term is shown defined.
    let defined_items = read
        .iter()
        .filter(|(_, under_not, _)| !under_not)
        .flat_map(|(_, _, literals)| literals.iter().map(|(item, _, _)| item.clone()))
        .collect::<rustc_hash::FxHashSet<_>>();
    // The lone negative (a8 2026-12-03, Q11): the one `\not` literal over items that may denote
    // several elements asking nothing, each such item named by one of its membership literals
    // only. Its term, defined (the guard below) and not exactly `true` or `false`, has the
    // other value at one valuation of its items, at which each of its literals holds; every
    // other literal read is not under `\not` and holds of every element of its items, or reads
    // items of one element. So one element per item satisfies every literal read, and a
    // refutation of those elements refutes the conjunction over any number of elements. Two
    // literals of the witness over one item (`\not(notBool p(u) orBool notBool q(u))`) may hold
    // at different elements of it, as two `\not` literals may.
    let needing = read
        .iter()
        .enumerate()
        .filter(|(_, (_, under_not, literals))| {
            *under_not
                && !literals
                    .iter()
                    .all(|(item, _, _)| one_element_asking_nothing(item))
        })
        .collect::<Vec<_>>();
    let lone = match needing.as_slice() {
        [(index, (_, _, literals))] => {
            let mut items = rustc_hash::FxHashSet::default();
            literals
                .iter()
                .filter(|(item, _, _)| !one_element_asking_nothing(item))
                .all(|(item, _, _)| items.insert(item))
                .then_some(*index)
        }
        _ => None,
    };
    let mut by_item = FxHashMap::<Term, (Vec<Sort>, Vec<Sort>)>::default();
    for (index, (term, under_not, literals)) in read.into_iter().enumerate() {
        if under_not
            && !unguarded
            && !membership_defined(memberships, facts, &defined_items, &term, functional)
        {
            continue;
        }
        // A literal under `\not` states only that its term is not exactly the value it is
        // compared with: over an item of several elements, some in the sort and some outside,
        // the membership is `true` and `false` both, so two such literals need not hold of one
        // element. It is read as the items' memberships where each item is one element. The
        // item is what the read takes as one valuation: the predicate's equations give
        // `p(kseq(inj(V), dotk))` one value at each element `V`, whatever the elements the
        // `kseq` wrapper denotes.
        if under_not && lone != Some(index) && !literals.iter().all(|(item, _, _)| admit(item)) {
            continue;
        }
        for (item, sort, member) in literals {
            let entry = by_item.entry(item).or_default();
            if member {
                entry.0.push(sort);
            } else {
                entry.1.push(sort);
            }
        }
    }
    let graph = definition.sort_graph();
    let below = |sub: &Sort, sup: &Sort| matches!(graph.check_subsort(sub, sup), Ok(true));
    'items: for (item, (inside, outside)) in by_item {
        // The maximal common lower bounds of the item's sort and the sorts it lies in: every
        // common lower bound is below one of them (a finite order).
        let mut bounds = vec![item.sort()];
        for sort in &inside {
            let mut next = Vec::new();
            for bound in &bounds {
                if below(bound, sort) {
                    next.push(*bound);
                } else if below(sort, bound) {
                    next.push(*sort);
                } else if !disjoint {
                    let Some(common) = graph.maximal_common_subsorts(bound, sort) else {
                        // A sort variable or an unknown sort: the order does not decide it.
                        continue 'items;
                    };
                    next.extend(common);
                }
            }
            next.sort();
            next.dedup();
            bounds = next;
        }
        if bounds.is_empty() {
            return true;
        }
        if outside
            .iter()
            .any(|sort| bounds.iter().all(|bound| below(bound, sort)))
        {
            return true;
        }
    }
    false
}

/// What the conjuncts show about the definedness of terms, wherever they hold: the integer terms
/// they require nonzero (`d =/=Int 0` required true, or `\not(\equals(d, 0))`, which also holds
/// where `d` is undefined: [`Self::defined`] asks `d` defined too), and the keys they require
/// absent from a map (`MAP.in_keys(k, m)` or `k in keys(m)` required false, under `\not` only
/// when the atom is `ceil_free`, or a `Predicate::Absent`).
struct Definedness {
    nonzero: BTreeSet<Term>,
    absent: BTreeSet<(Term, Term)>,
}

impl Definedness {
    fn of(definition: &BackendDefinition, conjuncts: &[Predicate]) -> Self {
        let zero = |term: &Term| integer(definition, term) == Some(BigInt::from(0));
        let mut facts = Self {
            nonzero: BTreeSet::new(),
            absent: BTreeSet::new(),
        };
        for conjunct in conjuncts {
            if let Predicate::Absent(absence) = conjunct
                && matches!(absence.collection(), crate::rule::KeyedCollection::Map(_))
            {
                facts
                    .absent
                    .insert((absence.key().clone(), absence.rest().clone()));
                continue;
            }
            if let Predicate::Not(inner) = conjunct
                && let Predicate::Equals(left, right) = &**inner
            {
                if zero(right) {
                    facts.nonzero.insert(left.clone());
                    continue;
                }
                if zero(left) {
                    facts.nonzero.insert(right.clone());
                    continue;
                }
            }
            let Some((term, polarity)) = literal(definition, conjunct) else {
                continue;
            };
            let under_not = matches!(conjunct, Predicate::Not(_));
            match atom(&term, polarity) {
                (Atom::Equal(left, right), false) if !under_not => {
                    if zero(&right) {
                        facts.nonzero.insert(left);
                    } else if zero(&left) {
                        facts.nonzero.insert(right);
                    }
                }
                (Atom::Other(term), false) if !under_not || term.ceil_free() => {
                    match hooked(&term) {
                        Some(("MAP.in_keys", [key, map])) => {
                            facts.absent.insert((key.clone(), map.clone()));
                        }
                        Some(("SET.in", [key, set])) => {
                            if let Some(("MAP.keys", [map])) = hooked(set) {
                                facts.absent.insert((key.clone(), map.clone()));
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        facts
    }

    /// Whether `term` is defined on every instance where the conjuncts hold: it is `ceil_free`;
    /// an application of a total symbol (or a constructor) to such terms; an integer quotient or
    /// remainder (`INT.tdiv`, `tmod`, `ediv`, `emod`, each defined exactly where its divisor is
    /// nonzero) of such terms by a nonzero divisor; or a map of such keys and values with one
    /// entry whose key is absent from its rest, or with distinct domain values as keys and no
    /// rest (a map is defined exactly where its keys are pairwise distinct and absent from its
    /// rest). A symbol whose one value rests on kk:t397's `functional-axiom` alone counts only
    /// where `functional` holds ([`one_value_counted`]).
    fn defined(&self, term: &Term, functional: bool) -> bool {
        if term.ceil_free() {
            return true;
        }
        let defined = |term: &Term| self.defined(term, functional);
        match term.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => {
                let arguments_defined = || arguments.iter().all(defined);
                match (symbol.attributes.hook.as_deref(), arguments.as_slice()) {
                    (Some("INT.tdiv" | "INT.tmod" | "INT.ediv" | "INT.emod"), [_, divisor]) => {
                        self.nonzero.contains(divisor) && arguments_defined()
                    }
                    _ => {
                        symbol.attributes.collection.is_none()
                            && one_value_counted(symbol, functional)
                            && arguments_defined()
                    }
                }
            }
            TermKind::Injection { term, .. } => defined(term),
            TermKind::Map { entries, rest, .. } => {
                let parts = entries
                    .iter()
                    .all(|(key, value)| defined(key) && defined(value))
                    && rest.as_ref().is_none_or(defined);
                let entries = entries.iter().cloned().collect::<Vec<_>>();
                let distinct = match (entries.as_slice(), rest) {
                    ([(key, _)], Some(rest)) => self.absent.contains(&(key.clone(), rest.clone())),
                    (_, None) => entries.iter().enumerate().all(|(index, (key, _))| {
                        matches!(key.kind(), TermKind::DomainValue { .. })
                            && entries[index + 1..].iter().all(|(other, _)| {
                                matches!(other.kind(), TermKind::DomainValue { .. }) && other != key
                            })
                    }),
                    _ => false,
                };
                parts && distinct
            }
            _ => false,
        }
    }
}

/// The classes of the terms the conjuncts require equal (module documentation, "equality
/// classes"), with a union-find over the terms.
struct Classes {
    index: FxHashMap<Term, usize>,
    terms: Vec<Term>,
    parent: Vec<usize>,
}

impl Classes {
    fn node(&mut self, term: &Term) -> usize {
        if let Some(index) = self.index.get(term) {
            return *index;
        }
        let index = self.terms.len();
        self.index.insert(term.clone(), index);
        self.terms.push(term.clone());
        self.parent.push(index);
        index
    }

    fn find(&mut self, mut index: usize) -> usize {
        while self.parent[index] != index {
            self.parent[index] = self.parent[self.parent[index]];
            index = self.parent[index];
        }
        index
    }

    fn union(&mut self, left: &Term, right: &Term) {
        let (left, right) = (self.node(left), self.node(right));
        let (left, right) = (self.find(left), self.find(right));
        self.parent[left] = right;
    }

    /// The classes of the positive equalities among `conjuncts`, or `None` when the conjuncts
    /// are contradictory by them: a class holds two different domain values of one sort, or a
    /// negative equality relates two members of one class. `merging` also merges the operands
    /// of each negative equality (a defect switch).
    fn of(definition: &BackendDefinition, conjuncts: &[Predicate], merging: bool) -> Option<Self> {
        let mut classes = Self {
            index: FxHashMap::default(),
            terms: Vec::new(),
            parent: Vec::new(),
        };
        let mut apart = Vec::new();
        for conjunct in conjuncts {
            let Some((left, right, positive)) = equality(definition, conjunct) else {
                continue;
            };
            if positive || merging {
                classes.union(&left, &right);
            } else {
                apart.push((left, right));
            }
        }
        for (left, right) in apart {
            let (left, right) = (classes.node(&left), classes.node(&right));
            if classes.find(left) == classes.find(right) {
                return None;
            }
        }
        let mut literals = FxHashMap::<usize, Vec<Term>>::default();
        for index in 0..classes.terms.len() {
            if matches!(classes.terms[index].kind(), TermKind::DomainValue { .. }) {
                let root = classes.find(index);
                literals
                    .entry(root)
                    .or_default()
                    .push(classes.terms[index].clone());
            }
        }
        let clash = literals.values().any(|values| {
            values.iter().enumerate().any(|(position, value)| {
                values[position + 1..]
                    .iter()
                    .any(|other| other.sort() == value.sort() && other != value)
            })
        });
        (!clash).then_some(classes)
    }
}

/// The equality or disequality a conjunct states between two terms, and whether it is positive:
/// an equality atom (`INT.eq`, `KEQUAL.eq`, `BOOL.eq`, `STRING.eq` and their negations) required
/// true or false (not under `\not`), an ML `\equals(t, u)` neither of whose sides is a Boolean
/// literal, or its `\not`. The operands of `KEQUAL.eq` are kept as whole sequences: reading
/// one-element sequences by their injected items is not done yet ([`sequence_item`] gives none).
fn equality(definition: &BackendDefinition, conjunct: &Predicate) -> Option<(Term, Term, bool)> {
    let plain = |predicate: &Predicate| match predicate {
        Predicate::Equals(left, right)
            if boolean(definition, left).is_none() && boolean(definition, right).is_none() =>
        {
            Some((left.clone(), right.clone()))
        }
        _ => None,
    };
    if let Some((left, right)) = plain(conjunct) {
        return Some((left, right, true));
    }
    if let Predicate::Not(inner) = conjunct
        && let Some((left, right)) = plain(inner)
    {
        return Some((left, right, false));
    }
    // An atom required true or false holds only where its operands are defined; a `\not` of
    // such a requirement holds also where one is undefined, which no class describes.
    if matches!(conjunct, Predicate::Not(_)) {
        return None;
    }
    let (term, polarity) = literal(definition, conjunct)?;
    let (Atom::Equal(left, right), polarity) = atom(&term, polarity) else {
        return None;
    };
    let (left, right) = match (sequence_item(&left), sequence_item(&right)) {
        (Some(left), Some(right)) if left.sort() == right.sort() => (left, right),
        _ => (left, right),
    };
    Some((left, right, polarity))
}

/// Meant as the item of a one-element `K` sequence `kseq(inj{S, KItem}(item), dotk)`, but
/// `k_sequence_item` already returns the item under the injection and this asks for a second
/// injection, so it gives `None` unless the item is itself an injection, which `Term::injection`
/// composes away. The K-equality readers above therefore read no items yet.
fn sequence_item(term: &Term) -> Option<Term> {
    let item = crate::builtin::k_sequence_item(term)?;
    match item.kind() {
        TermKind::Injection { term, .. } => Some(term.clone()),
        _ => None,
    }
}

/// The values the conjuncts give terms: each member of an equality class that holds exactly one
/// domain value, other than that value, with the value (module documentation, "equality
/// classes"). Empty when the conjuncts are contradictory by their classes.
pub(super) fn literal_values(
    definition: &BackendDefinition,
    conjuncts: &[Predicate],
) -> Vec<(Term, Term)> {
    let merging = super::switches::active().substitute_without_class;
    let Some(mut classes) = Classes::of(definition, conjuncts, merging) else {
        return Vec::new();
    };
    let mut literal_of = FxHashMap::<usize, Option<Term>>::default();
    for index in 0..classes.terms.len() {
        let term = classes.terms[index].clone();
        if matches!(term.kind(), TermKind::DomainValue { .. }) {
            let root = classes.find(index);
            let entry = literal_of.entry(root).or_insert(Some(term.clone()));
            if entry.as_ref() != Some(&term) {
                *entry = None;
            }
        }
    }
    let mut values = Vec::new();
    for index in 0..classes.terms.len() {
        let root = classes.find(index);
        let term = &classes.terms[index];
        if let Some(Some(literal)) = literal_of.get(&root)
            && term != literal
            && term.sort() == literal.sort()
        {
            values.push((term.clone(), literal.clone()));
        }
    }
    values.sort_by(|left, right| left.0.cmp(&right.0));
    if super::switches::active().misplace_class_literal {
        let literals = values
            .iter()
            .map(|(_, literal)| literal.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        for (_, literal) in &mut values {
            let position = literals
                .iter()
                .position(|known| known == literal)
                .unwrap_or(0);
            *literal = literals[(position + 1) % literals.len()].clone();
        }
    }
    values
}

/// Whether the conjuncts are refuted once each member of an equality class with one literal is
/// replaced by that literal and the rewritten conjunction is simplified again by `simplify`
/// (module documentation, "equality classes").
pub(super) fn refuted_by_literals(
    definition: &BackendDefinition,
    memberships: &Memberships,
    conjuncts: &[Predicate],
    simplify: &mut dyn FnMut(Predicate) -> Option<Predicate>,
) -> bool {
    let values = literal_values(definition, conjuncts);
    let Some(rewritten) = substituted(&values, conjuncts) else {
        return false;
    };
    let Some(simplified) = simplify(Predicate::And(rewritten.into())) else {
        return false;
    };
    let mut again = BTreeSet::new();
    super::flatten(simplified, &mut again);
    let again = again.into_iter().collect::<Vec<_>>();
    again.contains(&Predicate::False) || contradictory_in(definition, memberships, &again)
}

/// `conjuncts` with every innermost occurrence of a term of `values` replaced by its value, outside
/// quantifiers; `None` when nothing is replaced.
pub(super) fn substituted(
    values: &[(Term, Term)],
    conjuncts: &[Predicate],
) -> Option<Vec<Predicate>> {
    if values.is_empty() {
        return None;
    }
    let map = values.iter().cloned().collect::<FxHashMap<_, _>>();
    let mut changed = false;
    let rewritten = conjuncts
        .iter()
        .map(|conjunct| replace_in_predicate(conjunct, &map, &mut changed))
        .collect();
    changed.then_some(rewritten)
}

/// `term` with the innermost occurrences of the terms of `map` replaced by their values: a member
/// that holds another member keeps its own structure with the inner one replaced, which says
/// more (`lengthString(S +String T)` with `S +String T = "ab"` becomes `lengthString("ab")`, not
/// the literal its own class gives it). Each replaced occurrence has its value wherever the
/// conjuncts hold, so either choice is sound.
fn replace_in_term(term: &Term, map: &FxHashMap<Term, Term>, changed: &mut bool) -> Term {
    let mut local = false;
    let replaced = super::children(term)
        .iter()
        .map(|child| replace_in_term(child, map, &mut local))
        .collect();
    if local {
        *changed = true;
        return super::with_children(term, replaced);
    }
    if let Some(value) = map.get(term) {
        *changed = true;
        return value.clone();
    }
    term.clone()
}

fn replace_in_predicate(
    predicate: &Predicate,
    map: &FxHashMap<Term, Term>,
    changed: &mut bool,
) -> Predicate {
    let term = |term: &Term, changed: &mut bool| replace_in_term(term, map, changed);
    let arc = |inner: &std::sync::Arc<Predicate>, changed: &mut bool| {
        std::sync::Arc::new(replace_in_predicate(inner, map, changed))
    };
    match predicate {
        Predicate::Term(inner) => Predicate::Term(term(inner, changed)),
        Predicate::Equals(left, right) => {
            Predicate::Equals(term(left, changed), term(right, changed))
        }
        Predicate::Ceil(inner) => Predicate::Ceil(term(inner, changed)),
        Predicate::Floor(inner) => Predicate::Floor(term(inner, changed)),
        Predicate::Defined(inner) => Predicate::Defined(term(inner, changed)),
        Predicate::In(left, right) => Predicate::In(term(left, changed), term(right, changed)),
        Predicate::Not(inner) => Predicate::Not(arc(inner, changed)),
        Predicate::Implies(left, right) => {
            Predicate::Implies(arc(left, changed), arc(right, changed))
        }
        Predicate::Iff(left, right) => Predicate::Iff(arc(left, changed), arc(right, changed)),
        Predicate::And(items) => Predicate::And(
            items
                .iter()
                .map(|item| replace_in_predicate(item, map, changed))
                .collect(),
        ),
        Predicate::Or(items) => Predicate::Or(
            items
                .iter()
                .map(|item| replace_in_predicate(item, map, changed))
                .collect(),
        ),
        // Under a binder a member may mention the bound variable; leaving it as written only
        // decides less.
        Predicate::True
        | Predicate::False
        | Predicate::Exists(..)
        | Predicate::Forall(..)
        | Predicate::Absent(_) => predicate.clone(),
    }
}

/// The integers a key may take under the conjuncts that compare it with literals: an interval
/// with optional ends, minus finitely many excluded points.
#[derive(Default)]
struct Bounds {
    lower: Option<BigInt>,
    upper: Option<BigInt>,
    excluded: BTreeSet<BigInt>,
}

impl Bounds {
    fn constrain(&mut self, relation: Relation, value: BigInt) {
        let at_least = |bounds: &mut Self, value: BigInt| {
            if bounds.lower.as_ref().is_none_or(|lower| *lower < value) {
                bounds.lower = Some(value);
            }
        };
        let at_most = |bounds: &mut Self, value: BigInt| {
            if bounds.upper.as_ref().is_none_or(|upper| *upper > value) {
                bounds.upper = Some(value);
            }
        };
        match relation {
            Relation::Less => at_most(self, value - 1),
            Relation::LessEqual => at_most(self, value),
            Relation::Greater => at_least(self, value + 1),
            Relation::GreaterEqual => at_least(self, value),
            Relation::Equal => {
                at_least(self, value.clone());
                at_most(self, value);
            }
            Relation::NotEqual => {
                self.excluded.insert(value);
            }
        }
    }

    /// Whether no integer is within the bounds: the interval is empty, or finite with each of its
    /// points excluded. The walk over the points runs only when the interval has at most as many
    /// points as are excluded.
    fn empty(&self) -> bool {
        let (Some(lower), Some(upper)) = (&self.lower, &self.upper) else {
            return false;
        };
        if lower > upper {
            return true;
        }
        if BigInt::from(self.excluded.len()) < upper - lower + 1 {
            return false;
        }
        let mut point = lower.clone();
        while &point <= upper {
            if !self.excluded.contains(&point) {
                return false;
            }
            point += 1;
        }
        true
    }
}

/// `key <relation> literal`.
#[derive(Clone, Copy, Debug)]
enum Relation {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
    NotEqual,
}

impl Relation {
    /// The relation that holds exactly where this one fails, on defined operands.
    fn negated(self) -> Self {
        match self {
            Self::Less => Self::GreaterEqual,
            Self::LessEqual => Self::Greater,
            Self::Greater => Self::LessEqual,
            Self::GreaterEqual => Self::Less,
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
        }
    }

    /// The relation with its operands swapped: `a < b` is `b > a`.
    fn mirrored(self) -> Self {
        match self {
            Self::Less => Self::Greater,
            Self::LessEqual => Self::GreaterEqual,
            Self::Greater => Self::Less,
            Self::GreaterEqual => Self::LessEqual,
            Self::Equal | Self::NotEqual => self,
        }
    }
}

/// The integer an integer literal denotes: a domain value of a sort whose domain kind in
/// `definition` is the integers, whose canonical text is its decimal (`DomainKind::Int`).
fn integer(definition: &BackendDefinition, term: &Term) -> Option<BigInt> {
    match term.kind() {
        TermKind::DomainValue { sort, value }
            if definition.domain_kind(sort) == Some(DomainKind::Int) =>
        {
            value.as_utf8().ok()?.parse().ok()
        }
        _ => None,
    }
}

/// `term` as `key + offset`, peeling `+Int` with an integer literal on either side and `-Int`
/// with one on the right (both total, so the sum is defined exactly where `key` is); `None` for
/// an integer literal, which has no key.
fn shifted(definition: &BackendDefinition, term: &Term) -> Option<(Term, BigInt)> {
    if integer(definition, term).is_some() {
        return None;
    }
    let peeled = match hooked(term) {
        Some(("INT.add", [left, right])) => {
            match (integer(definition, left), integer(definition, right)) {
                (None, Some(value)) => Some((left, value)),
                (Some(value), None) => Some((right, value)),
                _ => None,
            }
        }
        Some(("INT.sub", [left, right])) => integer(definition, right).map(|value| (left, -value)),
        _ => None,
    };
    match peeled {
        Some((inner, offset)) => {
            let (key, inner_offset) = shifted(definition, inner)?;
            Some((key, inner_offset + offset))
        }
        None => Some((term.clone(), BigInt::from(0))),
    }
}

/// `left <relation> right` as `key <relation'> literal`, when one side is an integer literal and
/// the other a shifted key; `None` when both or neither are literals.
fn compared(
    definition: &BackendDefinition,
    left: &Term,
    relation: Relation,
    right: &Term,
) -> Option<(Term, Relation, BigInt)> {
    match (integer(definition, left), integer(definition, right)) {
        (None, Some(value)) => {
            let (key, offset) = shifted(definition, left)?;
            Some((key, relation, value - offset))
        }
        (Some(value), None) => {
            let (key, offset) = shifted(definition, right)?;
            Some((key, relation.mirrored(), value - offset))
        }
        _ => None,
    }
}

/// The integer constraint `key <relation> literal` a conjunct states, and whether the conjunct
/// holding shows its key defined (module documentation, "Definedness of a key").
fn integer_constraint(
    definition: &BackendDefinition,
    conjunct: &Predicate,
) -> Option<(Term, Relation, BigInt, bool)> {
    let (mut term, mut polarity) = match conjunct {
        Predicate::Not(inner) => {
            let (key, relation, value, _) = integer_constraint(definition, inner)?;
            return Some((key, relation.negated(), value, false));
        }
        Predicate::Equals(left, right) => {
            match (boolean(definition, left), boolean(definition, right)) {
                (Some(value), None) => (right.clone(), value),
                (None, Some(value)) => (left.clone(), value),
                (None, None) => {
                    let (key, relation, value) =
                        compared(definition, left, Relation::Equal, right)?;
                    return Some((key, relation, value, true));
                }
                (Some(_), Some(_)) => return None,
            }
        }
        Predicate::Term(term) => (term.clone(), true),
        _ => return None,
    };
    while let Some(("BOOL.not", [inner])) = hooked(&term) {
        let inner = inner.clone();
        term = inner;
        polarity = !polarity;
    }
    let Some((hook, [left, right])) = hooked(&term) else {
        return None;
    };
    let relation = match hook {
        "INT.lt" if super::switches::active().misread_interval_bound => Relation::LessEqual,
        "INT.lt" => Relation::Less,
        "INT.le" => Relation::LessEqual,
        "INT.gt" => Relation::Greater,
        "INT.ge" => Relation::GreaterEqual,
        "INT.eq" => Relation::Equal,
        "INT.ne" => Relation::NotEqual,
        _ => return None,
    };
    let relation = if polarity {
        relation
    } else {
        relation.negated()
    };
    let (key, relation, value) = compared(definition, left, relation, right)?;
    Some((key, relation, value, true))
}

/// Whether the conjuncts that compare one integer key with integer literals leave that key no
/// integer value (module documentation, "integer bounds"). A key's constraints are used only
/// when some conjunct shows it defined or it is `ceil_free`: otherwise a `\not` constraint also
/// holds where the key is undefined, which no interval describes. A `\not` constraint is read
/// only where `admit` holds of its key ([`refuted_asking_last`]): over a key of several elements,
/// `\not(A <Int 5)` states only that some element is not below 5, and beside `\not(A >=Int 5)`
/// both hold of a key holding 4 and 5. So is a positive ML `\equals(key, c)`, equality of sets
/// ([`reads_one_valuation`]). A comparison required true or false holds of every element.
fn integer_bounds_empty(
    definition: &BackendDefinition,
    conjuncts: &[Predicate],
    admit: Admit<'_>,
) -> bool {
    let forced = one_element_atoms(definition, conjuncts);
    let admit = |key: &Term| forced.contains(key) || admit(key);
    let mut constraints = FxHashMap::<Term, (bool, Vec<(Relation, BigInt)>)>::default();
    for conjunct in conjuncts {
        let Some((key, relation, value, shows_defined)) = integer_constraint(definition, conjunct)
        else {
            continue;
        };
        if reads_one_valuation(definition, conjunct) && !admit(&key) {
            continue;
        }
        let entry = constraints.entry(key).or_default();
        entry.0 |= shows_defined;
        entry.1.push((relation, value));
    }
    constraints
        .into_iter()
        .any(|(key, (shown_defined, found))| {
            if !shown_defined && !key.ceil_free() {
                return false;
            }
            let mut bounds = Bounds::default();
            for (relation, value) in found {
                bounds.constrain(relation, value);
            }
            bounds.empty()
        })
}

/// Whether the integer readers read `conjunct` as a statement about one valuation of the terms
/// it names, so only where each of them has exactly one element ([`refuted_asking_last`] asks
/// the at most one, the readers' definedness guards the nonempty): a `\not` (module
/// documentation, "literals under `\not`"), or a positive ML `\equals` between two terms neither
/// of which is a Boolean literal. `\equals(a, b)` states that `a` and `b` denote the same set,
/// and application is pointwise, so `\equals(A +Int 1, B)` beside `\equals(B, A)` holds where
/// `A` and `B` are all of Int, or both empty, though `A + 1 - B = 0` and `B - A = 0` of one
/// valuation are contradictory. A comparison required `true` or `false` (`\equals(b, true)`,
/// or `b` itself) states its term exactly that value, which holds of every element of its
/// operands, so it is read as it is.
fn reads_one_valuation(definition: &BackendDefinition, conjunct: &Predicate) -> bool {
    match conjunct {
        Predicate::Not(_) => true,
        Predicate::Equals(left, right) => {
            boolean(definition, left).is_none() && boolean(definition, right).is_none()
        }
        _ => false,
    }
}

/// The integer atoms that denote exactly one element on every valuation where the conjuncts
/// hold, so that the integer readers read a statement about them as one valuation asking
/// nothing (a8 2026-12-03, singleton-forcing equalities). A positive ML `\equals(t, c)`, `c` an
/// integer literal or an element variable (one element in every valuation), holds exactly where
/// `t` denotes the one element `c` does: `\equals` is equality of the sets its sides denote, and
/// it is two-valued, true or false of a valuation as a whole. `t` a singleton does not make each
/// atom of `t` one: application is pointwise, so `A *Int 0` is `{0}` for any nonempty `A`. It
/// carries over to an atom only through `+Int`, `-Int` and `*Int` by a nonzero literal: a sum
/// of nonempty sets of integers is a singleton only if each summand is (two elements of one
/// summand give two sums), and multiplication by a nonzero integer is injective. These are the
/// atoms of `t`'s linear form ([`linear`]) with a nonzero coefficient, for a net nonzero
/// coefficient comes from some occurrence entering `t` through those operations alone; an atom
/// whose coefficients cancel (`A -Int A`) is left out, which only asks more. An atom under any
/// other operation (`*Int` of two atoms, `/Int`, `%Int`, a function symbol) is not reached: the
/// atom read is the whole application, and its operands are asked as before. Never a `\not`:
/// `\not(\equals(t, c))` holds of every `t` other than `{c}`, a set of several elements
/// included. Not a Boolean literal (`\equals(b, true)`): the integer readers read its term as
/// it is ([`reads_one_valuation`]).
fn one_element_atoms(definition: &BackendDefinition, conjuncts: &[Predicate]) -> BTreeSet<Term> {
    let is_int = |term: &Term| definition.domain_kind(&term.sort()) == Some(DomainKind::Int);
    let one_element = |term: &Term| {
        integer(definition, term).is_some()
            || matches!(
                term.kind(),
                TermKind::Variable(variable) if variable.kind == crate::term::VariableKind::Element
            )
    };
    let mut atoms = BTreeSet::new();
    for conjunct in conjuncts {
        let Predicate::Equals(left, right) = conjunct else {
            continue;
        };
        if !reads_one_valuation(definition, conjunct) || !is_int(left) || !is_int(right) {
            continue;
        }
        for (side, other) in [(left, right), (right, left)] {
            if one_element(other) {
                atoms.extend(linear(definition, side).atoms.into_keys());
            }
        }
    }
    atoms
}

/// A linear integer form `constant + Σ coefficient · atom` over atoms, the maximal subterms of
/// integer kind that are not `+Int`, `-Int`, `*Int` by a literal, or an integer literal.
#[derive(Clone, Debug, Default)]
struct Linear {
    constant: BigInt,
    atoms: std::collections::BTreeMap<Term, BigInt>,
    /// Every atom the terms mention, also those whose coefficients cancel: the form denotes the
    /// terms only where all of them are defined.
    mentioned: BTreeSet<Term>,
}

impl Linear {
    fn atom(term: &Term) -> Self {
        Self {
            constant: BigInt::from(0),
            atoms: [(term.clone(), BigInt::from(1))].into(),
            mentioned: [term.clone()].into(),
        }
    }

    fn add(mut self, other: Self, sign: i32) -> Self {
        self.mentioned.extend(other.mentioned);
        self.constant += BigInt::from(sign) * other.constant;
        for (atom, coefficient) in other.atoms {
            *self.atoms.entry(atom).or_default() += BigInt::from(sign) * coefficient;
        }
        self.atoms
            .retain(|_, coefficient| *coefficient != BigInt::from(0));
        self
    }

    fn scale(mut self, factor: &BigInt) -> Self {
        self.constant *= factor;
        for coefficient in self.atoms.values_mut() {
            *coefficient *= factor;
        }
        self.atoms
            .retain(|_, coefficient| *coefficient != BigInt::from(0));
        self
    }
}

/// `term`, of integer kind, as a linear form: `+Int`, `-Int` and `*Int` by an integer literal
/// are total and exact on the unbounded integers, so the form denotes the term exactly where its
/// atoms are defined.
fn linear(definition: &BackendDefinition, term: &Term) -> Linear {
    if let Some(value) = integer(definition, term) {
        return Linear {
            constant: value,
            ..Linear::default()
        };
    }
    match hooked(term) {
        Some(("INT.add", [left, right])) => {
            linear(definition, left).add(linear(definition, right), 1)
        }
        Some(("INT.sub", [left, right])) => {
            linear(definition, left).add(linear(definition, right), -1)
        }
        Some(("INT.mul", [left, right])) => {
            let (left, right) = (linear(definition, left), linear(definition, right));
            if left.mentioned.is_empty() {
                right.scale(&left.constant)
            } else if right.mentioned.is_empty() {
                left.scale(&right.constant)
            } else {
                Linear::atom(term)
            }
        }
        _ => Linear::atom(term),
    }
}

/// The linear constraint `form <relation> 0` a conjunct states between two integer terms, and
/// whether the conjunct holding shows its atoms defined: a comparison required true or false (or
/// written as a term), and an ML `\equals` with a `ceil_free` side; a `\not` of either holds also
/// where an atom is undefined.
fn linear_constraint(
    definition: &BackendDefinition,
    conjunct: &Predicate,
) -> Option<(Linear, Relation, bool)> {
    let (left, right, relation, shows) = integer_comparison(definition, conjunct)?;
    let form = linear(definition, &left).add(linear(definition, &right), -1);
    Some((form, relation, shows))
}

/// The one value of an element variable of `open` that `conjunct`, an equality between integer
/// terms, admits, and that variable: `conjunct` compares `left` and `right` with relation `=`
/// ([`integer_comparison`]), and `left - right` is the linear form `c · X + k` ([`linear`])
/// with `X` the variable of `open`, `c` either `1` or `-1`, and no other atom, so `X = -c · k`.
///
/// The equivalence of `conjunct` and `X = -c · k` rests on the integer hooks alone
/// (kk:t405-hook-attribute (A), the value K's text states for each hooked operation, and (D), Int
/// the integers): `+Int`, `-Int` and `*Int` by a literal are total and exact on the unbounded
/// integers, so the form
/// denotes `left - right` wherever its atoms are defined, and its one atom `X`, an element
/// variable, denotes exactly one integer in every valuation. `left` and `right` are then one
/// integer each, so the ML `\equals` of them, and an `Int` comparison required true or false or
/// the `\not` of one (two-valued on single integers), hold exactly where they are equal, which is
/// `c · X + k = 0`,
/// whose one solution for `c = ±1` is `-c · k`. Nothing is read beyond those hooks, so the value
/// is the unique model value and records no reading.
///
/// A `\not` holds also where what it negates has no value: `\not(\equals(X =/=Int 2, true))`
/// holds where `X =/=Int 2` is `false` and where it is `\bottom`. So it is read as `X = 2` only
/// where the comparison it negates is shown to have a value at every argument
/// ([`negated_comparison_defined`]): its hook's row of `builtin::HOST_HOOK_DOMAINS` is
/// `HookDomain::Every` at the symbol's signature, and its arguments, linear forms over `X` alone,
/// are defined in every valuation by the argument above. Elsewhere (a `BOOL.not` between the
/// `\not` and the comparison, whose definedness no row states, or a comparison of no `Every` row)
/// the `\not` form binds nothing. A comparison required true or false, and an ML `\equals`, hold
/// only where their sides have values, so they need no such showing.
///
/// The value is a domain value, built by `definition.domain_value` and by no symbol of the
/// definition: the form has `X` as its one atom, so `-c · k` is ground. An extension to forms with
/// other atoms, whose solution would be a term over them, must also require every one of those
/// atoms to denote exactly one element in every valuation (defined and one-valued): a binding to
/// a term that may be undefined or denote several elements is no single value of `X`.
///
/// `None` otherwise, leaving `conjunct` as it is: a relation other than `=`; an atom other than
/// `X` that mentions a variable of `open` (a second open variable, or `X` under an operation the
/// form does not read, which is not linear in it); a coefficient other than `±1` (dividing by it
/// would need its divisibility as a side condition); a variable of a sort whose domain is not
/// the integers; an atom mentioned whose coefficients cancel (`X -Int X`), where the form no
/// longer states the definedness of what it mentions; and any atom besides `X`, whose value
/// would be a term over that atom, built with a symbol of the definition this function does not
/// choose.
pub(crate) fn solved_unit_linear_equality(
    definition: &BackendDefinition,
    conjunct: &Predicate,
    open: &BTreeSet<crate::term::Variable>,
) -> Option<(crate::term::Variable, Term)> {
    let (left, right, relation, _) = integer_comparison(definition, conjunct)?;
    if !matches!(relation, Relation::Equal) {
        return None;
    }
    if matches!(conjunct, Predicate::Not(_)) && !negated_comparison_defined(definition, conjunct) {
        return None;
    }
    let form = linear(definition, &left).add(linear(definition, &right), -1);
    let [(atom, coefficient)] = form.atoms.iter().collect::<Vec<_>>()[..] else {
        return None;
    };
    if form.mentioned.len() != 1 {
        return None;
    }
    let TermKind::Variable(variable) = atom.kind() else {
        return None;
    };
    if variable.kind != crate::term::VariableKind::Element
        || !open.contains(variable)
        || definition.domain_kind(&variable.sort) != Some(DomainKind::Int)
    {
        return None;
    }
    let value = if *coefficient == BigInt::from(1) {
        -form.constant
    } else if *coefficient == BigInt::from(-1) {
        form.constant
    } else {
        return None;
    };
    let value = definition
        .domain_value(variable.sort, value.to_string())
        .ok()?;
    Some((variable.clone(), value))
}

/// Whether `conjunct`, a `\not` that [`integer_comparison`] reads, negates something that has a
/// value wherever its arguments do, so that it holds exactly where the comparison it negates is
/// false: a comparison required true or false, or written as a term, directly under the `\not`,
/// whose hook's row is `HookDomain::Every` at the symbol's signature
/// (`builtin::defined_on_every_argument`); or a `\not` of a `\not` of a form that shows its
/// definedness by holding (`\not\not P` is `P`). `false` for a `BOOL.not` between the `\not` and
/// the comparison, for a comparison of no such row, and for an ML `\equals` under one `\not`
/// (which states a disequality, and holds where a side has no value). Any other conjunct holds
/// only where what it compares has a value, and is `true`.
fn negated_comparison_defined(definition: &BackendDefinition, conjunct: &Predicate) -> bool {
    let Predicate::Not(inner) = conjunct else {
        return true;
    };
    let comparison = |term: &Term| crate::builtin::defined_on_every_argument(definition, term);
    match inner.as_ref() {
        Predicate::Not(positive) => negated_comparison_defined(definition, positive),
        Predicate::Equals(left, right) => {
            match (boolean(definition, left), boolean(definition, right)) {
                (Some(_), None) => comparison(right),
                (None, Some(_)) => comparison(left),
                _ => false,
            }
        }
        Predicate::Term(term) => comparison(term),
        _ => false,
    }
}

/// The two integer terms `left` and `right` a conjunct compares, as [`linear_constraint`] reads
/// it, with the relation `left - right <relation> 0` it states and whether the conjunct holding
/// shows their atoms defined.
fn integer_comparison(
    definition: &BackendDefinition,
    conjunct: &Predicate,
) -> Option<(Term, Term, Relation, bool)> {
    let is_int = |term: &Term| definition.domain_kind(&term.sort()) == Some(DomainKind::Int);
    let (mut term, mut polarity) = match conjunct {
        Predicate::Not(inner) => {
            let (left, right, relation, _) = integer_comparison(definition, inner)?;
            return Some((left, right, relation.negated(), false));
        }
        Predicate::Equals(left, right) => {
            match (boolean(definition, left), boolean(definition, right)) {
                (Some(value), None) => (right.clone(), value),
                (None, Some(value)) => (left.clone(), value),
                (None, None) if is_int(left) && is_int(right) => {
                    let shows = left.ceil_free()
                        || right.ceil_free()
                        || super::switches::active().misread_equals_definedness;
                    return Some((left.clone(), right.clone(), Relation::Equal, shows));
                }
                _ => return None,
            }
        }
        Predicate::Term(term) => (term.clone(), true),
        _ => return None,
    };
    while let Some(("BOOL.not", [inner])) = hooked(&term) {
        let inner = inner.clone();
        term = inner;
        polarity = !polarity;
    }
    let (hook, [left, right]) = hooked(&term)? else {
        return None;
    };
    let relation = match hook {
        "INT.lt" => Relation::Less,
        "INT.le" => Relation::LessEqual,
        "INT.gt" => Relation::Greater,
        "INT.ge" => Relation::GreaterEqual,
        "INT.eq" => Relation::Equal,
        "INT.ne" => Relation::NotEqual,
        _ => return None,
    };
    let relation = if polarity {
        relation
    } else {
        relation.negated()
    };
    Some((left.clone(), right.clone(), relation, true))
}

/// The difference constraints `x - y <= w` between the atoms of the conjuncts' linear
/// constraints (and a zero node), closed by Floyd and Warshall (module documentation, "linear
/// integer arithmetic").
struct Differences {
    atoms: Vec<Term>,
    /// `bound[i][j]`: an upper bound of `atom i - atom j` (index 0 is the constant 0).
    bound: Vec<Vec<Option<BigInt>>>,
}

impl Differences {
    fn index(&mut self, atom: &Term) -> usize {
        if let Some(position) = self.atoms.iter().position(|known| known == atom) {
            return position + 1;
        }
        self.atoms.push(atom.clone());
        for row in &mut self.bound {
            row.push(None);
        }
        self.bound.push(vec![None; self.atoms.len() + 1]);
        self.atoms.len()
    }

    /// Record `x - y <= weight`.
    fn edge(&mut self, x: usize, y: usize, weight: BigInt) {
        let cell = &mut self.bound[x][y];
        if cell.as_ref().is_none_or(|known| *known > weight) {
            *cell = Some(weight);
        }
    }

    /// The node and sign of a unit term of a form: `None` for any other coefficient.
    fn unit(&mut self, atom: &Term, coefficient: &BigInt) -> Option<(usize, bool)> {
        let positive = *coefficient == BigInt::from(1);
        (positive || *coefficient == BigInt::from(-1)).then(|| (self.index(atom), positive))
    }

    /// The nodes `(x, y)` and constant `k` with `form = x - y + k`, when the form is a unit or a
    /// difference form (`y` or `x` the zero node for a unit form).
    fn difference(&mut self, form: &Linear) -> Option<(usize, usize, BigInt)> {
        let terms = form.atoms.iter().collect::<Vec<_>>();
        let (x, y) = match terms.as_slice() {
            [(atom, coefficient)] => {
                let (node, positive) = self.unit(atom, coefficient)?;
                if positive { (node, 0) } else { (0, node) }
            }
            [(first, a), (second, b)] => {
                let (first, first_positive) = self.unit(first, a)?;
                let (second, second_positive) = self.unit(second, b)?;
                match (first_positive, second_positive) {
                    (true, false) => (first, second),
                    (false, true) => (second, first),
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some((x, y, form.constant.clone()))
    }

    /// The closure of the conjuncts' difference constraints, with the range facts of their atoms;
    /// `None` when they leave no integer valuation: a constant form false, a negative cycle, or a
    /// disequality the closure forces to fail. A `\not` constraint is read only where `admit`
    /// holds of every atom its form mentions, cancelled ones included ([`refuted_asking_last`]):
    /// over an atom of several elements `\not(f(c) ==Int f(c))` holds (`f(c) ==Int f(c)` is
    /// `true` and `false` both), though `f(c) - f(c)` cancels to 0. So is a positive ML `\equals`
    /// between integer terms, equality of the sets they denote ([`reads_one_valuation`]).
    fn of(
        definition: &BackendDefinition,
        conjuncts: &[Predicate],
        admit: Admit<'_>,
    ) -> Option<Self> {
        let forced = one_element_atoms(definition, conjuncts);
        let constraints = conjuncts
            .iter()
            .filter_map(|conjunct| {
                let constraint = linear_constraint(definition, conjunct)?;
                let read = !reads_one_valuation(definition, conjunct)
                    || constraint
                        .0
                        .mentioned
                        .iter()
                        .all(|atom| forced.contains(atom) || admit(atom));
                read.then_some(constraint)
            })
            .collect::<Vec<_>>();
        // An atom is defined on every instance where the conjunction holds when a conjunct that
        // shows its atoms defined mentions it, or it is `ceil_free`.
        let mut defined = BTreeSet::new();
        for (form, _, shows) in &constraints {
            if *shows {
                defined.extend(form.mentioned.iter().cloned());
            }
        }
        let guard = !super::switches::active().drop_dbm_definedness_guard;
        let mut differences = Self {
            atoms: Vec::new(),
            bound: vec![vec![None]],
        };
        let mut apart = Vec::new();
        // The usable constraints whose forms are no difference form: a sum of two atoms, more
        // than two atoms, or a coefficient other than 1 and -1.
        let mut forms = Vec::new();
        for (form, relation, shows) in constraints {
            let usable = shows
                || !guard
                || form
                    .mentioned
                    .iter()
                    .all(|atom| defined.contains(atom) || atom.ceil_free());
            if !usable {
                continue;
            }
            if form.atoms.is_empty() {
                let zero = BigInt::from(0);
                let holds = match relation {
                    Relation::Less => form.constant < zero,
                    Relation::LessEqual => form.constant <= zero,
                    Relation::Greater => form.constant > zero,
                    Relation::GreaterEqual => form.constant >= zero,
                    Relation::Equal => form.constant == zero,
                    Relation::NotEqual => form.constant != zero,
                };
                if !holds {
                    return None;
                }
                continue;
            }
            let Some((x, y, k)) = differences.difference(&form) else {
                // Its atoms take part in the closure, with their range facts, so that their
                // bounds bound the form after it ([`Self::forms_empty`]).
                for atom in form.atoms.keys() {
                    differences.index(atom);
                }
                forms.push((form, relation));
                continue;
            };
            // x - y + k <relation> 0.
            match relation {
                Relation::Less => differences.edge(x, y, -k - 1),
                Relation::LessEqual => differences.edge(x, y, -k),
                Relation::Greater => differences.edge(y, x, k - 1),
                Relation::GreaterEqual => differences.edge(y, x, k),
                Relation::Equal => {
                    differences.edge(x, y, -k.clone());
                    differences.edge(y, x, k);
                }
                Relation::NotEqual => apart.push((x, y, -k)),
            }
        }
        differences.range_facts(definition);
        let nodes = differences.bound.len();
        for via in 0..nodes {
            for from in 0..nodes {
                let Some(first) = differences.bound[from][via].clone() else {
                    continue;
                };
                for to in 0..nodes {
                    if let Some(second) = differences.bound[via][to].clone() {
                        differences.edge(from, to, first.clone() + second);
                    }
                }
            }
        }
        if (0..nodes).any(|node| {
            differences.bound[node][node]
                .as_ref()
                .is_some_and(|weight| *weight < BigInt::from(0))
        }) {
            return None;
        }
        for (x, y, value) in apart {
            let at_most = differences.bound[x][y].as_ref() == Some(&value);
            let at_least = differences.bound[y][x].as_ref() == Some(&-value.clone());
            if at_most && at_least {
                return None;
            }
        }
        if differences.forms_empty(forms) {
            return None;
        }
        Some(differences)
    }

    /// Whether the constraints `form <relation> 0` that are no difference constraints leave some
    /// form no integer value (module documentation, "linear integer arithmetic"). The forms with
    /// the same atoms and coefficients, up to the sign of all of them, are one key `Σ c·a`, an
    /// integer wherever its atoms are defined. Each constraint bounds the key by its negated
    /// constant, and the closed bounds of the atoms bound it by `Σ c·b`, with `b` the lower bound
    /// of `a` for a positive `c` and the upper bound for a negative one (that side of the key is
    /// unbounded unless every such `b` is known). Each bound holds wherever the conjunction does,
    /// so a key left no integer refutes it.
    fn forms_empty(&self, forms: Vec<(Linear, Relation)>) -> bool {
        let zero = BigInt::from(0);
        let mut keys = std::collections::BTreeMap::<Vec<(Term, BigInt)>, Bounds>::new();
        for (form, relation) in forms {
            let negative = form
                .atoms
                .values()
                .next()
                .is_some_and(|coefficient| *coefficient < zero);
            let sign = BigInt::from(if negative { -1 } else { 1 });
            let key = form
                .atoms
                .iter()
                .map(|(atom, coefficient)| (atom.clone(), &sign * coefficient))
                .collect::<Vec<_>>();
            // `sign·key + constant <relation> 0`: `key <relation> -constant`, the relation
            // mirrored when `sign` is -1 (both sides negated).
            let relation = if negative {
                relation.mirrored()
            } else {
                relation
            };
            let value = -(&sign * &form.constant);
            keys.entry(key)
                .or_insert_with_key(|key| self.bounds(key))
                .constrain(relation, value);
        }
        keys.values().any(Bounds::empty)
    }

    /// The bounds of the key `Σ c·a` that the closed bounds of its atoms give: `a <= w` from the
    /// edge of `a` to the zero node, `a >= -w` from the edge of the zero node to `a`.
    ///
    /// Where the closed bounds pin every atom of the key but two to one value each, and those
    /// two enter with opposite coefficients `c` and `-c` (`c > 0`), the key is also bounded
    /// through the closed difference of the two: the key is `p + c·(x - y)`, `p` the pinned
    /// atoms' sum, and `x - y <= w` is the edge of `x` to `y`, `y - x <= v` the edge back
    /// (`I +Int N -Int L` with `N` pinned to 0 by `N <=Int 0` beside a length's range fact, and
    /// `I <=Int L`, is at most 0). Every closed bound holds wherever the conjunction does, so
    /// this bound does too, and it only intersects the one above.
    fn bounds(&self, key: &[(Term, BigInt)]) -> Bounds {
        let zero = BigInt::from(0);
        let mut lower = Some(zero.clone());
        let mut upper = Some(zero.clone());
        // The pinned atoms' sum, and the nodes and coefficients of the others.
        let mut pinned = zero.clone();
        let mut free = Vec::new();
        for (atom, coefficient) in key {
            let Some(position) = self.atoms.iter().position(|known| known == atom) else {
                return Bounds::default();
            };
            let node = position + 1;
            let at_most = self.bound[node][0].clone();
            let at_least = self.bound[0][node].clone().map(|weight| -weight);
            match (&at_least, &at_most) {
                (Some(low), Some(high)) if low == high => pinned += coefficient * low,
                _ => free.push((node, coefficient)),
            }
            let (low, high) = if *coefficient > zero {
                (at_least, at_most)
            } else {
                (at_most, at_least)
            };
            lower = lower.zip(low).map(|(sum, low)| sum + coefficient * low);
            upper = upper.zip(high).map(|(sum, high)| sum + coefficient * high);
        }
        let mut bounds = Bounds::default();
        if let Some(lower) = lower {
            bounds.constrain(Relation::GreaterEqual, lower);
        }
        if let Some(upper) = upper {
            bounds.constrain(Relation::LessEqual, upper);
        }
        if let [(first, a), (second, b)] = free.as_slice()
            && *a + *b == zero
        {
            // `c·(x - y)`, `x` the atom with the positive coefficient `c`.
            let (x, y, c) = if **a > zero {
                (*first, *second, *a)
            } else {
                (*second, *first, *b)
            };
            if let Some(w) = &self.bound[x][y] {
                bounds.constrain(Relation::LessEqual, &pinned + c * w);
            }
            if let Some(v) = &self.bound[y][x] {
                bounds.constrain(Relation::GreaterEqual, &pinned - c * v);
            }
        }
        bounds
    }

    /// The range facts of the atoms (module documentation): each holds wherever its atom is
    /// defined, and every atom here occurs in a constraint that holds only where it is defined.
    /// They are the facts [`relating_fact`] describes, and only those, so that a lone witness
    /// counts the atoms each relates as occurrences ([`atoms_named_once`]).
    fn range_facts(&mut self, definition: &BackendDefinition) {
        let misread = super::switches::active().misread_range_fact;
        let lowest = BigInt::from(if misread { 1 } else { 0 });
        let mut index = 0;
        while index < self.atoms.len() {
            let atom = self.atoms[index].clone();
            let node = index + 1;
            index += 1;
            let Some(fact) = relating_fact(&atom) else {
                continue;
            };
            if fact.nonnegative {
                self.edge(0, node, -lowest.clone());
            }
            for operand in fact.below {
                self.below(definition, node, operand);
            }
            for operand in fact.above {
                self.above(definition, node, operand);
            }
        }
    }

    /// Record `operand <= atom node`, when the operand is a unit form or a literal.
    fn below(&mut self, definition: &BackendDefinition, node: usize, operand: &Term) {
        let form = linear(definition, operand);
        // A literal operand `k <= node`: 0 - node <= -k, node 0 standing for the integer 0.
        if form.atoms.is_empty() {
            self.edge(0, node, -form.constant.clone());
            return;
        }
        // operand = x + k (a positive unit form) <= node: x - node <= -k. A negative unit form
        // `k - y <= node` bounds a sum, which is no difference constraint.
        if let Some((x, 0, k)) = self.difference(&form)
            && x != 0
        {
            self.edge(x, node, -k);
        }
    }

    /// Record `atom node <= operand`, when the operand is a unit form or a literal.
    fn above(&mut self, definition: &BackendDefinition, node: usize, operand: &Term) {
        let form = linear(definition, operand);
        // A literal operand `node <= k`: node - 0 <= k.
        if form.atoms.is_empty() {
            self.edge(node, 0, form.constant.clone());
            return;
        }
        // node <= x + k: node - x <= k.
        if let Some((x, 0, k)) = self.difference(&form)
            && x != 0
        {
            self.edge(node, x, k);
        }
    }

    /// The pairs of atoms that are variables the closure forces equal.
    fn forced_equal(&self) -> Vec<(Term, Term)> {
        let mut pairs = Vec::new();
        for (i, left) in self.atoms.iter().enumerate() {
            for (j, right) in self.atoms.iter().enumerate().skip(i + 1) {
                let zero = Some(BigInt::from(0));
                if matches!(left.kind(), TermKind::Variable(_))
                    && matches!(right.kind(), TermKind::Variable(_))
                    && self.bound[i + 1][j + 1] == zero
                    && self.bound[j + 1][i + 1] == zero
                {
                    pairs.push((left.clone(), right.clone()));
                }
            }
        }
        pairs
    }
}

/// [`equalities`] of the conjuncts and of the equalities between variables their difference
/// constraints force (`X <=Int Y` beside `Y <=Int X`). The `\not` constraints and the positive ML
/// `\equals` ([`reads_one_valuation`]) are read as in
/// [`refuted_asking_last`], the element asked last: only where reading them all forces more
/// equalities than reading those over terms that rest on no reading.
pub(super) fn equalities_with_bounds(
    definition: &BackendDefinition,
    conjuncts: &[Predicate],
) -> Substitution {
    let forced = |admit: Admit<'_>| {
        Differences::of(definition, conjuncts, admit)
            .map(|differences| differences.forced_equal())
            .unwrap_or_default()
    };
    let mut pairs = forced(&|_| true);
    if !pairs.is_empty() {
        let plain = forced(&one_element_asking_nothing);
        pairs = if plain == pairs {
            plain
        } else {
            forced(&Term::at_most_one_element_read)
        };
    }
    let mut all = conjuncts.to_vec();
    all.extend(
        pairs
            .into_iter()
            .map(|(left, right)| Predicate::Equals(left, right)),
    );
    equalities(&all)
}

/// The equalities `X = t` among the conjuncts, as one idempotent substitution: each conjunct
/// `\equals(X, t)` (either orientation) with `X` not in `t`, applied to the ones found before.
pub(super) fn equalities(conjuncts: &[Predicate]) -> Substitution {
    let mut substitution = Substitution::new();
    for conjunct in conjuncts {
        let Predicate::Equals(left, right) = conjunct else {
            continue;
        };
        let (left, right) = (
            substitute(left, &substitution),
            substitute(right, &substitution),
        );
        let (variable, value) = match (left.kind(), right.kind()) {
            (TermKind::Variable(variable), _) => (variable.clone(), right.clone()),
            (_, TermKind::Variable(variable)) => (variable.clone(), left.clone()),
            _ => continue,
        };
        if value.attributes().variables.contains(&variable) {
            continue;
        }
        let single = Substitution::from([(variable.clone(), value.clone())]);
        for bound in substitution.values_mut() {
            *bound = substitute(bound, &single);
        }
        substitution.insert(variable, value);
    }
    substitution
}

/// The Boolean term a conjunct requires, and whether it requires it true.
fn literal(definition: &BackendDefinition, conjunct: &Predicate) -> Option<(Term, bool)> {
    match conjunct {
        Predicate::Equals(left, right) => {
            match (boolean(definition, left), boolean(definition, right)) {
                (Some(value), None) => Some((right.clone(), value)),
                (None, Some(value)) => Some((left.clone(), value)),
                _ => None,
            }
        }
        Predicate::Term(term) => Some((term.clone(), true)),
        Predicate::Not(inner) => {
            literal(definition, inner).map(|(term, polarity)| (term, !polarity))
        }
        _ => None,
    }
}

/// The value of a Boolean literal: a domain value of a sort whose domain kind in `definition` is
/// [`DomainKind::Bool`], which has exactly the values `true` and `false`. A domain value of any
/// other sort is one value of that sort whatever its spelling (a token or a `String` may read
/// `"true"`), so it is not a literal, and a conjunct comparing a term with it states no Boolean.
fn boolean(definition: &BackendDefinition, term: &Term) -> Option<bool> {
    match term.kind() {
        TermKind::DomainValue { sort, value }
            if definition.domain_kind(sort) == Some(DomainKind::Bool) =>
        {
            match value.as_bytes() {
                b"true" => Some(true),
                b"false" => Some(false),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The UTF-8 text of a `String` domain value in `definition`, or `None` for any other term or
/// non-UTF-8 payload.
fn string_value<'a>(definition: &BackendDefinition, term: &'a Term) -> Option<&'a str> {
    match term.kind() {
        TermKind::DomainValue { sort, value }
            if definition.domain_kind(sort) == Some(DomainKind::String) =>
        {
            value.as_utf8().ok()
        }
        _ => None,
    }
}

/// The hook of an application's symbol, and its arguments.
fn hooked(term: &Term) -> Option<(&str, &[Term])> {
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => symbol
            .attributes
            .hook
            .as_deref()
            .map(|hook| (hook, arguments.as_slice())),
        _ => None,
    }
}

/// The atom of `term` required with `polarity`, up to negation and the comparison identities.
fn atom(term: &Term, polarity: bool) -> (Atom, bool) {
    let ordered = |left: &Term, right: &Term| {
        if left <= right {
            (left.clone(), right.clone())
        } else {
            (right.clone(), left.clone())
        }
    };
    match hooked(term) {
        Some(("BOOL.not", [inner])) => atom(inner, !polarity),
        Some(("INT.lt", [left, right])) => {
            (Atom::Less(OrderDomain::Int, left.clone(), right.clone()), polarity)
        }
        Some(("INT.gt", [left, right])) => {
            (Atom::Less(OrderDomain::Int, right.clone(), left.clone()), polarity)
        }
        Some(("INT.le", [left, right])) if super::switches::active().misread_int_le => {
            (Atom::Less(OrderDomain::Int, left.clone(), right.clone()), !polarity)
        }
        Some(("INT.le", [left, right])) => {
            (Atom::Less(OrderDomain::Int, right.clone(), left.clone()), !polarity)
        }
        Some(("INT.ge", [left, right])) => {
            (Atom::Less(OrderDomain::Int, left.clone(), right.clone()), !polarity)
        }
        Some(("STRING.lt", [left, right])) => {
            (Atom::Less(OrderDomain::String, left.clone(), right.clone()), polarity)
        }
        Some(("STRING.gt", [left, right])) => {
            (Atom::Less(OrderDomain::String, right.clone(), left.clone()), polarity)
        }
        Some(("STRING.le", [left, right])) => {
            (Atom::Less(OrderDomain::String, right.clone(), left.clone()), !polarity)
        }
        Some(("STRING.ge", [left, right])) => {
            (Atom::Less(OrderDomain::String, left.clone(), right.clone()), !polarity)
        }
        Some(("INT.eq" | "KEQUAL.eq" | "BOOL.eq" | "STRING.eq", [left, right])) => {
            let (left, right) = ordered(left, right);
            (Atom::Equal(left, right), polarity)
        }
        Some(("INT.ne" | "KEQUAL.ne" | "BOOL.ne" | "STRING.ne", [left, right])) => {
            let (left, right) = ordered(left, right);
            (Atom::Equal(left, right), !polarity)
        }
        _ => (Atom::Other(term.clone()), polarity),
    }
}

/// Whether the atom is true on every instance where it is defined, at least: `true` is among its
/// values wherever it has one. Each such atom reads one term twice (`A` in `A == A`, `K` in `K in
/// keys(K |-> V M)`), and a symbol applied to a set of elements is the union of its applications
/// to each (introduction-to-matching-logic.tex:704-715), so where that term denotes several
/// elements the atom denotes `true` and `false` both ([`identity_read`]). Its being false
/// (`\equals(a, false)`, or `notBool a` true) is refuted either way: `{false}` is never its
/// value. Only its not being true (`\not(a)`) needs it to be exactly `true`.
fn holds_where_defined(atom: &Atom) -> bool {
    match atom {
        Atom::Equal(left, right) => left == right,
        Atom::Less(..) => false,
        Atom::Other(term) => match hooked(term) {
            Some(("SET.in", [key, set])) => {
                matches!(hooked(set), Some(("MAP.keys", [map])) if has_key(map, key))
            }
            Some(("MAP.in_keys", [key, map])) => has_key(map, key),
            _ => false,
        },
    }
}

/// Whether an atom [`holds_where_defined`] is exactly `true` wherever it is defined, asking the
/// readings that state where it rests on them: the term it reads twice denotes at most one
/// element (`Term::at_most_one_element_read`), which rests on kk:t400-ctor-functional's
/// `one-value` at a constructor no written sentence states one value of and on
/// kk:t440-hookless-token-dv's sentence (b) at a hookless literal (a8 2026-12-02 KEQUAL: `==K`
/// is pointwise, kk:t32-keq-ite). The check runs in a withholding scope
/// (`ReadingScope::withholding_outside_runs`), so there a term holding either answers no and the
/// `\not` of the atom is not refuted, which holds in every reading. The term is read through
/// `admit` ([`refuted_reading_last`]), which asks it last.
fn identity_read(atom: &Atom, admit: Admit<'_>) -> bool {
    match atom {
        Atom::Equal(term, _) => admit(term),
        Atom::Other(term) => match hooked(term) {
            Some(("SET.in" | "MAP.in_keys", [key, _])) => admit(key),
            _ => true,
        },
        Atom::Less(..) => true,
    }
}

/// Whether the atom is false on every instance where it is defined. `A <Int A` and `A <String A`
/// are: whatever elements `A` denotes, the pair of one element with itself is `false`, so `true`
/// alone is never its value (and a negated literal additionally asks `admit(&term)` so
/// multi-valued operands are not refuted unsoundly).
fn fails_where_defined(atom: &Atom) -> bool {
    matches!(atom, Atom::Less(_, left, right) if left == right)
}

/// Whether the map term `map` has an entry with the key `key`.
fn has_key(map: &Term, key: &Term) -> bool {
    matches!(map.kind(), TermKind::Map { entries, .. } if entries.iter().any(|(entry, _)| entry == key))
}

#[cfg(test)]
mod collection_membership_tests;
#[cfg(test)]
mod membership_tests;
#[cfg(test)]
mod string_tests;
#[cfg(test)]
mod tests;
