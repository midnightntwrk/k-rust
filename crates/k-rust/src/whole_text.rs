//! The sentences of a text's own that could leave the text no model and that krust does not
//! decide: a whole-text question (k-rust-a8's rule of 2026-12-02, lane NMREFUSE).
//!
//! A theory with no model has no final configuration in any model (kk:t340-hook-eq-values
//! [ruling] (6)), so finals computed from a text one of whose sentences may deny it every model
//! are supported by nothing unless that sentence is decided. A sentence is decided where krust
//! shows it true of every model it runs in, or reads the absence of a model from it (the answer
//! is then `nomodel`). Where neither holds, a run's finals are unsound and the answer is a
//! refusal naming the sentence ([`UndecidedForm::ticket`]), whatever the run applies: the
//! sentence bears on every model, not only on the steps that reach its symbols.
//!
//! [`undecided_sentences`] finds the sentences of five forms krust does not decide; each form
//! is split by what krust reads, so that the forms refused ([`UndecidedForm::refuses`]) are a
//! choice among measured ones, not a rewrite of the detector.
//!
//! - **A hook's own sentence** (kk:t340-hook-eq-values, kk:t237-hook-eq-owed (4),
//!   kk:t193-hook-eq-user (3)). The evaluator computes an application of an evaluated hook by its
//!   builtin before any equation (`builtin::evaluated`), so an executable equation at a hooked
//!   symbol is an axiom about the builtin's values, which the run never consults. krust decides it
//!   true only where the critical-pair check pairs it with the hook's written meaning and every
//!   pair joins or is refuted (`confluence/hooks.rs`: truth and coverage of the meaning), so the
//!   equation agrees with the builtin wherever the builtin gives a value. A pair not shown to join
//!   ([`UndecidedForm::HookNotJoined`]) or a hook with no written meaning
//!   ([`UndecidedForm::HookUnmodelled`]) leaves it undecided: false of the hook at some argument,
//!   it states two values of one application, and the text has no model. A pair the join left
//!   at its budget ([`UndecidedForm::HookJoinBudget`]), or whose sides differ under a condition
//!   neither refuted nor shown to hold ([`UndecidedForm::HookConditionOpen`]), is not shown either
//!   way: no load refusal and never decided false, yet the equation is not shown to hold, so it
//!   bears on every answer that presumes a model as the others do (k-rust-a8's rulings of
//!   2026-12-03). A simplification or ceil equation at a hooked symbol is paired by no check
//!   ([`UndecidedForm::HookNeverPaired`]); a simplification equation is decided where the hooks'
//!   values alone show it true or false (`never_paired`).
//! - **A collection law of the text's own** (kk:t34-collection-values [ruling.kore] (2)(b)). An
//!   equation carrying `assoc{}()`, `comm{}()`, `idem{}()` or `unit{}()` is not read by the load
//!   (`rule::algebraic_axiom_roots`): at a LIST, SET or MAP concatenation the laws the hook gives
//!   hold whatever it states, so it is decided exactly where it is one of (2)(b)'s sentences, each
//!   true of the hook: the left and right unit sentences, associativity, and commutativity of SET
//!   and MAP, each with its variables at the places the law names. Any other such sentence at a
//!   concatenation ([`UndecidedForm::CollectionLaw`]) is a sentence about the hook's values krust
//!   does not read; one at another hooked symbol is a sentence of the theory like any other
//!   (kk:t398-hooked-algebraic-attribute (1)), decided true where it is a law the hook's
//!   operation satisfies, and otherwise [`UndecidedForm::HookAlgebraic`]. A sentence
//!   an erratum's ruling leaves out of the theory (`kore::errata`) is decided by that ruling:
//!   kk:t35-set-concat-overlap's idempotency sentence at the library's Set sort among them. The
//!   same sentence at a cell Set collection's concatenation is no erratum (t35's form leaves it
//!   out) and is not decided: it is kk:t207-hook-result-sort [ruling.kore] (3)'s held-open
//!   sentence, whose truth rests on t207's open point (5)
//!   ([`UndecidedForm::CellSetIdempotence`], k-rust-a8's corrected ruling (2) of 2026-12-02).
//! - **A no-junk sentence that counts** (introduction-to-matching-logic.tex:732-741: a
//!   disjunction denotes the union of its operands). `\or{D}(g1, .., gn, \bottom{D}())` carrying
//!   `constructor{}()` states that every element of `D` is a generator's.
//!   A symbol `c` at `D` that is neither a generator nor a function (nor hooked) then denotes a
//!   generator's element; written apart from every generator, it denotes none, and the text has
//!   no model. The narrow form names a symbol written apart from each generator at every
//!   argument ([`UndecidedForm::NoJunkApart`]; `\not(\and(c(..), g(..)))` at pairwise distinct
//!   element variables, WAPART). A symbol each generator meets in some written
//!   `\not(\and(c(..), g(..)))`, one of them short of that shape (a ground argument, a shared
//!   variable), is refused ([`UndecidedForm::NoJunkApartUnread`]); the broad one any other such
//!   symbol ([`UndecidedForm::NoJunkUnlisted`]), but for a constructor, which
//!   kk:t396-ctor-attribute-alone may part from each listed constructor and each other
//!   constructor of the sort, and kk:t401-inj-ctor-distinct from a listed injection, where no
//!   written sentence does: refused ([`UndecidedForm::NoJunkUnlistedConstructor`], WTONTO-K;
//!   NJMIXED for mixed generators).
//!   A function symbol is read only where its written
//!   one-value sentence and the apart sentences decide it false (NJWRONG), but a constructor
//!   among the hooked, anywhere and function symbols is refused all the same (NJMIXED-2). A written subsort pair
//!   `F < S` whose injection the sentence at `S` does not list puts `F`'s elements in `S` beyond
//!   the listed generators', a count krust does not make: refused
//!   ([`UndecidedForm::NoJunkInjectionUnlisted`]). A sentence whose generators confine its sort
//!   finitely, through their at-most parts, bounds that sort and a hooked collection's over it
//!   (kk:t34-collection-values), a count krust does not make where a symbol at either sort that
//!   no generator or collection hook gives is applied: refused ([`UndecidedForm::NoJunkBound`]).
//!   Where equations' argument patterns, or rewrite rules' left sides, cover every generator at
//!   one argument position, the sentence decides what a symbol at `D` that no evaluation computes
//!   gives there, which the run, matching as written, does not read: refused
//!   ([`UndecidedForm::NoJunkCoverage`], lane NJCOV). A sentence at a sort declared
//!   `hasDomainValues{}()` with no sort hook that lists no domain value makes each of the sort's
//!   domain values a generator's element, which nothing states apart from them: refused
//!   ([`UndecidedForm::NoJunkDomainValues`], AUDIT396-2).
//!
//! Every sentence of the text is judged, and one the checks cannot read is not judged
//! consistent: so the fourth form, **a ceil axiom no check reads** (k-rust-a8's rulings Q-M6 and
//! CONDAXTICKET-2 of 2026-12-04). `\ceil(l) = C` with no `simplification` attribute is a sentence
//! of the theory, true in every model (no claim, which the definedness gate validates or
//! withholds), so the text may still have no model by it. The claim check and the definedness
//! walk read a ceil equation only where it is unconditional, binds every variable of its right
//! side and has a predicate there (`definedness::may_state_defined`); one failing a clause is
//! never read, neither shown consistent with the text's other sentences nor refuted by them
//! ([`UndecidedForm::CeilAxiomUnread`], its reason the clause it fails,
//! `definedness::ceil_equation_unread`). So is one whose left side holds an injection at a pair
//! the text writes no subsort for, which the load keeps no rule of: the text states nothing of
//! that injection (kk:t413-inj-no-subsort-pair [ruling] (2)), so the axiom still constrains its
//! head. The text is valid (KORE's validity names no attribute,
//! kk:t396-ctor-attribute-alone (1)): it is not refused at load, and every answer that presumes a
//! model refuses, naming it, until the checks read such an axiom.
//!
//! On the same principle, **a law a convention adds and no written axiom states**
//! (kk:t406-ctor-algebraic-attribute [ruling.kore] (5), lane T406CONV-2): `assoc{}()`, `comm{}()`
//! or `idem{}()` at an unhooked symbol's declaration adds its law to the theory, whatever axioms
//! the text writes. The load reads it only as the symbol's heading an equation, so it is no free
//! constructor (`SymbolAttributes::constructor_equated`); no check meets the law with the text's
//! other sentences, so beside a written injectivity or no-confusion sentence of the symbol it may
//! leave the text no model ([`UndecidedForm::ConventionLawUnread`]). Kompile writes each such law
//! as an axiom beside the declaration, so only written KORE holds this form. A law written as
//! such an axiom is read the same way, so where the symbol is declared `constructor{}()`
//! ([`UndecidedForm::ConstructorLawUnread`]), or where written no-confusion sentences meet the
//! law ([`UndecidedForm::WrittenLawMeetsNoConfusion`]: the symbol written one way beside two
//! valued symbols written apart, or, for idem, the symbol written apart from a valued one), the
//! answer refuses too. Kompile writes no no-confusion sentence of a symbol whose law it writes.
//! So does a written assoc or comm law beside a sentence the load reads as written, which the
//! law's other spellings may contradict ([`UndecidedForm::WrittenLawMeetsSpelling`], lane
//! ACNOMODEL): an equation whose left side applies the symbol (kompile writes these), a
//! sentence stating it one way, or `injective{}()` at it. Rewrite rules and configurations over
//! the symbol are no such sentence: the backend decides its pairs by identity, leaving pairs of
//! two spellings undecided, which a run halts or branches at.
//! So does an equation whose argument pattern applies a symbol that is no free generator (tied
//! by an equation or a convention law, or a function), beside a sibling of its number
//! ([`UndecidedForm::EquationArgumentEquated`], lanes OVLAP and OVLAP-2): the pattern holds at
//! arguments of other spellings, where the two may overlap at two values
//! (kk:t836-written-facts-no-denotation (a)), and no check decides it.
//! So does an equation that is not left-linear, its argument patterns repeating a variable,
//! beside a sibling of its number that a syntactic unification of their argument patterns
//! neither separates nor shows to state one term where they meet
//! ([`UndecidedForm::EquationNonLeftLinear`], lanes KLOPREF and KLOPREF-2): where they meet they
//! may state two values (t836 (a)), and a unifier such as `X = g(X)` is not decided. Where the
//! only separation is two domain values of a hookless sort, apart under
//! kk:t440-hookless-token-dv's sentence (a) alone, the answer rests on that point
//! ([`UndecidedForm::EquationNonLeftLinearHookless`], lane KLOPREF-3): a default run records
//! `distinct-elements`, a strict run stops open there.
//! So does a function equation that, composed with the equations it reaches, states
//! `f(T) = C[f(T)]` for a non-empty constructor context `C` at the same arguments `T`, where
//! some function on the chain has a value at every argument
//! ([`UndecidedForm::EquationValueCycle`], lanes TARGETCYC, TARGETCYC-2 and TARGETCYC-2b): under
//! kk:t710-ctor-terms-finite's default `generated` that value would be a term that is its own
//! proper subterm, and the text has no model, which a run that never applies `f` does not see.
//! So does one closing at other arguments `V` (`f(X) = s(f(s(X)))`) where no well-founded
//! measure decides the chains end (lane TARGETCYC-4a: a fixed argument position, or a
//! lexicographic tuple of them, decreasing structurally on every cycle; an edge no equation may
//! take at its call's arguments left out). The context is any but a bare call's: through a
//! function or hook (`f(X) = f(X) +Int 1`, `f(X) = g(f(X))`) the chain asks a fixed point not
//! decided; and the chains go on through every equation that may apply, pattern arguments
//! included (lane TARGETCYC-4c, k-rust-a8's rulings (a) and (c) of 2026-12-05). Such a cycle at
//! a hooked symbol that no registry row of the hook rules is an unruled hooked-equation cycle
//! ([`UndecidedForm::HookedEquationCycleUnruled`], lanes TARGETCYC-4d and HOOKCYC), its own
//! ticket.
//!
//! [`read_sentences`] also decides some of the sentences found false of every model
//! ([`FalseSentence`], lane KRUST-NOMODEL), each from written sentences and hook attributes alone,
//! so under every reading: the answer is then `nomodel` naming the entry, in both modes. The
//! routes whose answer presumes a model (a run's or a search's finals, an implication's
//! countermodel, a predicate's model, a claim's counterexample) answer "no model" by such a
//! sentence before they refuse at one not decided (`backend::execution::TextAnswer`).
//!
//! Where a form below "names t400" beside its entry, an element only kk:t400-ctor-functional's
//! reader's test gives is an ingredient of the no model: since t836's naming line (KCore with
//! k-rust-a8, 2026-12-05; a8's OVLTOP-4d ruling 2) that entry, supplying only a value count, is
//! recorded and not named ([`FalseSentence::value_count_recorded`]): the default end names the
//! other entries and records t400's `one-value`, and the strict end is open on t400.
//!
//! - A hook's own equation whose pair with the hook's written meaning reaches two values the
//!   backend proves different at an instance where both equations surely apply (entry
//!   kk:t340-hook-eq-values): the text states two values of one application there
//!   ([`hook_pair_false`]).
//! - A collection sentence at a LIST concatenation whose two sides are two lists at a valuation of
//!   its variables at short lists of fresh items (kk:t34-collection-values [ruling.kore] (2)(c);
//!   entry kk:t340-hook-eq-values, its point (3)): by their lengths, or by the order of items
//!   valued at two literals of the item sort the backend proves different ([`list_sentence_false`]).
//!   A SET or MAP concatenation is partial (kk:t35-set-concat-overlap), and is not decided here,
//!   but for idempotency at the library's Map sort, false at a map of one binding
//!   ([`map_idempotence_false`]).
//! - An algebraic sentence at a hooked symbol of no collection whose two sides, at a valuation of
//!   its variables at literals, have two values every model gives them
//!   (kk:t398-hooked-algebraic-attribute (3); [`hooked_sentence_false`]).
//! - A no-junk sentence beside a symbol whose existence sentence is written and which is written
//!   apart from every generator at every argument (entry kk:t836-written-facts-no-denotation: the
//!   written facts demand, at one application, a subset no subset is): its element is a
//!   generator's and no generator's ([`no_junk_false`]). Where the existence sentence is not
//!   written but kk:t400-ctor-functional's reader's test selects the symbol, the element is that
//!   entry's shared at-least part, and the answer names t400 beside t836; where it is not written
//!   and the symbol carries `function{}()` with `total{}()`, the element is
//!   kk:t465-total-with-function's at-least part, and the answer names t465 beside t836.
//! - The same where a generator is an injection `inj{S', S}` and the symbol is apart from it by
//!   kk:t401-inj-ctor-distinct's convention, which puts its sentence in the theory beside the
//!   written ones ([ruling.kore] (6)), and the text then has no model by its (7) and by
//!   kk:t836-written-facts-no-denotation's clause (i), whose (6i) names t401 beside t836 as the
//!   entry supplying the apartness ([`no_junk_injection_sentences`],
//!   [`UndecidedForm::NoJunkInjectionApart`], [`UndecidedForm::convention`]). Where the symbol's
//!   existence sentence is not written but kk:t400-ctor-functional's reader's test selects it,
//!   each of that entry's readings states its element, and the answer names t400 beside t836 and
//!   t401 ([`FalseSentence::ingredient`]).
//! - An equation at a symbol whose existence sentence is written whose evaluation, at a ground
//!   instance of its left side, gives an application of such a symbol no value (entry
//!   kk:t190-eq-ens-total): the two sentences cannot both hold there, and every model has the
//!   instance ([`existence_sentences`], [`UndecidedForm::ExistenceNoValue`]).
//! - A unit law, `c(K, e()) = K = c(e(), K)` at a symbol declared with `unit{}(e())`, that meets
//!   the written facts of the theory's symbols and their existence in one of the ways that leave
//!   the theory no model (entry kk:t100-ctor-unit [ruling.kore] (2), (3);
//!   `k_rust_kore::kore::unit_law::unit_law_no_model`), where the meeting rests on no reading
//!   ([`unit_law_sentences`], [`UndecidedForm::UnitLaw`]); where it uses an element only
//!   kk:t400-ctor-functional's existence gives, the answer names t400 beside t100. A sentence of
//!   t100 (4)'s erratum form written with sort parameters its pattern does not use is no erratum
//!   and states its fact (kk:t833-erratum-parametric-variant (2), (3)); at (4)(a)'s form, with an
//!   element of the other symbol's application, or at (4)(b)'s, with an element of the law's sort
//!   written apart from the unit, it leaves the theory no model beside the law, named by t833
//!   ((5); [`unit_law_variant_sentences`]). A meeting that reads a fact of
//!   `constructor{}()` or kk:t400's `one-value` holds under some readings only, so it is no
//!   whole-text fact; a run reads it by its mode and named readings (`direct_answer`). Law by
//!   law: outside the fragments where krust knows the theory has a model, a law with no meeting
//!   of its own is refused ([`UndecidedForm::UnitLawUnread`]) before any meeting at another law.
//! - A written equality of two applications with no premise, as an overload axiom
//!   `g(.., inj(K), ..) = s(K0, ..)`, beside the written no-confusion of `g` and `s` at every
//!   argument and `s`'s written one-value sentence (entry kk:t836-written-facts-no-denotation,
//!   its clause (f)): the one set is not empty and shares no element with itself
//!   ([`written_equality_sentences`], [`UndecidedForm::WrittenEqualityApart`]).
//! - An equation axiom that applies at every valuation and equates an application of a symbol
//!   kk:t401-inj-ctor-distinct's convention holds apart from an injection, its one-value sentence
//!   written, with an element of that injection (entry kk:t401-inj-ctor-distinct, its (7)): the
//!   element is the injection's and not ([`equated_injection_sentences`],
//!   [`UndecidedForm::EquatedInjectionApart`]). The no model is also t836's construct, its
//!   clause (f), so t836 is named beside t401 (c5110's end; a8's OVLTOP-4d ruling 2 (b)). As
//!   above, a symbol kk:t400-ctor-functional's reader's test selects has its element with no
//!   written sentence, t400 recorded and not named.
//! - Two equation axioms of one function symbol, of one number with no equation axiom of the
//!   symbol of a smaller one, that both apply at one argument by written memberships and state
//!   there two values written one element each and written apart (entry
//!   kk:t836-written-facts-no-denotation, its clause (a); with kk:t210-eq-several-owise where
//!   both are `owise` equations): the application is two sets that are one, wherever the tie
//!   sits, applied by the run or not, and whether a member carries `non-executable{}()` or not
//!   ([`equation_tie_sentences`], [`UndecidedForm::EquationTieApart`]).
//! - A written equality with no premise, `k(T1, .., Tn) = R` as an overload axiom, beside `k`'s
//!   written injectivity sentence, where two valuations of its variables at literals give `R` one
//!   value with an element, by the text's equations and the hooks' values, while some `Ti` takes
//!   two values apart (entry kk:t836-written-facts-no-denotation, its clause (g)): the element is
//!   in `k` applied to the empty set ([`written_injectivity_sentences`],
//!   [`UndecidedForm::WrittenInjectivityShared`]). The two values are apart by
//!   kk:t405-hook-attribute's domain values, and by kk:t399-inj-coherence-convention's one-to-one
//!   injection where they are injected, and the answer names those entries beside t836
//!   ([`FalseSentence::apartness`]).
//! - A written sentence that is no claim and gives an application no value, `c(T1, .., Tn) =
//!   \bottom` or `\not(\ceil(c(T1, .., Tn)))`, where `c` and each `Ti` have an element at every
//!   valuation by written one-value sentences or kk:t400-ctor-functional's reader's test (entry
//!   kk:t836-written-facts-no-denotation, its (4a'): an empty value beside an element). A
//!   constructor's term over arguments with values has at least one value under every reading of
//!   t400, so the sentence leaves the text no model; where an element is t400's, the answer names
//!   it beside t836 ([`no_value_sentences`], [`UndecidedForm::WrittenNoValue`]; a8's ruling of
//!   2026-12-05, OVLTOP-4d).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::{Arc, Mutex};

use k_rust_backend::confluence::{UnjoinedPair, UnjoinedReason, ValueClaims};
use k_rust_backend::definedness::{CeilEquationUnread, ValueNotShown, ceil_equation_unread};
use k_rust_backend::definition::{AttributeApartness, BackendDefinition};
use k_rust_backend::open_point::{
    NamedReadings, OpenPoints, Parameter, ParameterReading, ReadingMode, ReadingScope,
};
// The written equations of hooked symbols whose cycles registry rows rule are the registry's own
// table (lane HOOKCYC): one source of ruled points, which `value_cycle_sentences` reads.
use k_rust_backend::registry_rows::{CycleShape, HOOKED_CYCLE_RULINGS, HookedCycleRuling};
use k_rust_backend::rule::{
    ClassifiedAxiom, Concreteness, Predicate, RewriteRule, RuleAttributes, RuleRhs,
};
use k_rust_backend::simplify::ContradictedTotal;
use k_rust_backend::substitution::{Substitution, substitute};
use k_rust_backend::term::{
    Sort as BackendSort, SortNode, Term, TermKind, Variable as BackendVariable,
};
use k_rust_kore::kore::ast::{
    Attributes, Definition, Module, Pattern, Sentence, Sort, Symbol, Variable, VariableKind,
};
use k_rust_kore::kore::canonical::CollectionLaws;
use k_rust_kore::kore::errata;
use k_rust_kore::kore::no_base;
use k_rust_kore::kore::printer::Printer;
use k_rust_kore::kore::query::{
    applied_symbols, attribute, attribute_string, cell_collection_sort, library_collection_sort,
};
use k_rust_kore::kore::stated_facts::{StatedFacts, stated_facts_of};
use k_rust_kore::kore::unit_law;
use k_rust_kore::names::{
    DEFAULT_RULE_PRIORITY, KoreAttribute, OWISE_RULE_PRIORITY, WellKnownSymbol,
};

mod finite_carrier;
mod never_paired;

/// The entry whose ruling a hook's own sentence, or a collection sentence, false of the hook's
/// values at some argument leaves the text no model by (settled, form no-model).
const HOOK_SENTENCE_ENTRY: &str = "kk:t340-hook-eq-values";

/// The entry whose ruling a no-junk sentence leaves the text no model by where a symbol of its
/// sort denotes an element apart from every generator's: the written facts demand, at one
/// application, a subset no subset is (settled, its (3); KCore's ruling of 2026-12-04). The
/// one-value sentence puts an element in the symbol's set, the no-junk sentence, a union
/// (introduction-to-matching-logic.tex:732-741), puts it in some generator's, and the apart
/// sentences put it in none, every carrier being non-empty (tex:704-713).
const NO_JUNK_ENTRY: &str = "kk:t836-written-facts-no-denotation";

/// The entry whose convention holds a symbol its scope test selects apart from an injection into
/// the symbol's result sort ([ruling.kore] (6)), and by whose (7) a written sentence that
/// contradicts the convention's sentence leaves the text no model (settled).
const INJECTION_APART_ENTRY: &str = "kk:t401-inj-ctor-distinct";

/// The entry whose reader's test selects a symbol whose application, under each of its readings,
/// denotes at least one element at every argument ([ruling.kore] (3), (4)). Where that element
/// is an ingredient of a no model that the deciding entry's clauses do not admit, the entry is
/// named beside it ([`FalseSentence::ingredient`]).
const VALUE_COUNT_ENTRY: &str = "kk:t400-ctor-functional";

/// The entry whose ruling an equation whose `ensures` gives an application of a symbol whose
/// existence sentence is written no value leaves the text no model by (settled, form no-model),
/// named beside [`WRITTEN_FACTS_ENTRY`]'s (c) for that sentence. Any other no value (a `\bottom`
/// right side, an undefined term the result reaches) against the sentence is t836's alone.
const EXISTENCE_ENTRY: &str = "kk:t190-eq-ens-total";

/// The entry whose ruling written sentences that make two applications one set, beside a written
/// sentence that makes them share no element and a written one-value sentence of one of them,
/// leave the text no model by (its clause (f), settled, form no-model).
const WRITTEN_FACTS_ENTRY: &str = "kk:t836-written-facts-no-denotation";

/// The entries named beside a convention's entry where its no model is
/// [`WRITTEN_FACTS_ENTRY`]'s construct, a tie of apart values ([`FalseSentence::apartness`]).
const TIE_OF_APART_VALUES: &[&str] = &[WRITTEN_FACTS_ENTRY];

/// The open point a cell Set collection's idempotency sentence rests on
/// ([`UndecidedForm::CellSetIdempotence`]): two instances in common at a Set collection.
const CELL_SET_IDEMPOTENCE_POINT: &str = "kk:t207-hook-result-sort (5)";

/// The readings the at-most parts of a no-junk sentence's generators rest on, where its bound is
/// a count through them ([`UndecidedForm::value_count_readings`]): kk:t400-ctor-functional's
/// `one-value` at a generator that entry's reader's test selects, and
/// kk:t397-functional-attribute-alone's `functional-axiom` at a generator declared
/// `functional{}()` (selected or not: under `functional-axiom` the attribute states the one
/// value as a written sentence would, so the at-most part holds under it too). Neither: every
/// at-most part is stated whole, under every reading.
///
/// Beside a reading-resting at-most part, kk:t493-injective-attribute-alone's `unique-output` at
/// a generator declaring `injective{}()` within that entry's scope ((9): not `function{}()`, or
/// `anywhere{}()`): that reading states the one value too, so a strict run's open set names its
/// point (NJONE-4, KCore). The default reading, `injectivity-unless-equated`, states no value
/// count, so a default run records nothing of it.
///
/// Where `unique-output` is some generator's only at-most ground (`unique_output_only`; KCore Q2,
/// NJONE-5 item 4), the sort is confined under that reading alone: a strict run opens t493's
/// point, and a default run, whose reading `injectivity-unless-equated` states no value count,
/// has no bound there and answers, recording that reading.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ValueCountReadings {
    /// Some at-most part rests on kk:t400-ctor-functional's `one-value`.
    pub one_value: bool,
    /// Some at-most part rests on kk:t397-functional-attribute-alone's `functional-axiom`.
    pub functional_axiom: bool,
    /// Some reading-resting at-most part is of a generator under
    /// kk:t493-injective-attribute-alone's `unique-output` too: a strict run's open point only.
    pub unique_output: bool,
    /// Some generator's only at-most ground is kk:t493-injective-attribute-alone's
    /// `unique-output`: under the default `injectivity-unless-equated` the sort has no bound.
    pub unique_output_only: bool,
}

impl ValueCountReadings {
    /// Both readings: a no-junk sentence beside an unlisted injection
    /// ([`UndecidedForm::NoJunkInjectionUnlisted`]), whose generators' at-most parts KCore's
    /// ruling on c4500 reads through both.
    pub const BOTH: Self = Self {
        one_value: true,
        functional_axiom: true,
        unique_output: false,
        unique_output_only: false,
    };

    /// No reading: every at-most part is stated whole.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        !self.one_value && !self.functional_axiom && !self.unique_output
    }

    /// The readings of both.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self {
            one_value: self.one_value || other.one_value,
            functional_axiom: self.functional_axiom || other.functional_axiom,
            unique_output: self.unique_output || other.unique_output,
            unique_output_only: self.unique_output_only || other.unique_output_only,
        }
    }
}

/// What a sentence krust does not decide is, by what krust reads of it (module documentation).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum UndecidedForm {
    /// An executable equation at an evaluated hook, one of whose pairs with the hook's written
    /// meaning is not shown to join.
    HookNotJoined,
    /// [`Self::HookNotJoined`] at an equation ranked below another equation of its symbol (a
    /// greater priority number): its sentence holds only where no equation of a smaller number
    /// applies (kk:t12-eq-priority-owise [ruling.kore]). The hook pair reads that restriction
    /// where a sibling surely applies at every instance of an overlap, and refutes the overlap
    /// there (`confluence`, `Candidate::restricted_by`), as at c1994; an overlap where a sibling
    /// may apply at some instances only is still read against the written form, so an unjoined
    /// pair of this form is never decided false. Its restricted sentence is not shown to hold
    /// either, so it bears on the text's model and refuses ([`Self::refuses`]).
    HookNotJoinedRanked,
    /// An executable equation at an evaluated hook one of whose pairs with the hook's written
    /// meaning the join left at its step or case budget (`UnjoinedReason::JoinBudget`, the
    /// check's fixed limits). The budget ending shows nothing about the hook's values: the pair
    /// is not shown, not shown apart, so this finding is no load refusal and is never decided
    /// false (k-rust-a8's ruling of 2026-12-03 on load findings). Not shown to hold, the
    /// equation bears on the text's model, so every answer that presumes one refuses
    /// ([`Self::refuses`], a8's ruling of 2026-12-03, lane HOOKTICKET). Another pair of the same
    /// equation is found on its own, by its own reason.
    HookJoinBudget,
    /// An executable equation at an evaluated hook one of whose pairs with the hook's written
    /// meaning reaches two sides that differ under a condition of the pair the check neither
    /// refutes nor shows to hold (`UnjoinedReason::ConditionOpen`). Where the condition holds at
    /// no instance the pair is no peak, and where it holds the sides may still be equal values:
    /// the pair is not shown either way, so this finding is no load refusal and is never decided
    /// false (k-rust-a8's ruling of 2026-12-03 on CLIREDS-3's question 1). Not shown to hold, the
    /// equation bears on the text's model, as [`Self::HookJoinBudget`]'s does ([`Self::refuses`]).
    HookConditionOpen,
    /// An executable equation at an evaluated hook with no written meaning in the text.
    HookUnmodelled,
    /// A simplification or ceil equation at a hooked symbol: paired by no check. A
    /// simplification equation the hooks' values show true is not found; one they show false
    /// leaves the text no model (`never_paired`).
    HookNeverPaired,
    /// An algebraic sentence at a LIST, SET or MAP concatenation that is none of
    /// kk:t34-collection-values [ruling.kore] (2)(b)'s sentences.
    CollectionLaw,
    /// `concat(A, A) = A` at a commutative concatenation that is neither t35's erratum at the
    /// library's Set sort nor [`Self::CellSetIdempotence`]: at a MAP's, or at a SET concatenation
    /// at a sort that is neither the library's Set nor a cell Set collection's
    /// (kk:t207-hook-result-sort (7)). Measured, not refused.
    ///
    /// At a MAP concatenation the sentence is false of the nilpotent hook wherever `A` is not
    /// empty (kk:t35-set-concat-overlap (4): K's text gives `_Map_` no `idem`), so a text that
    /// writes it there is one whose absence of a model is decidable from the hook attributes
    /// alone: a case of it would be answered `nomodel`, not refused (k-rust-a8, 2026-12-02,
    /// (826)). No catalogue text writes one. It is decided false at the library's Map sort
    /// (`map_idempotence_false`); at another sort it stays measured.
    CollectionIdempotence,
    /// kk:t207-hook-result-sort [ruling.kore] (3)'s held-open sentence: `concat(K, K) = K` at the
    /// concatenation hooked `SET.concat` of a cell Set collection's sort (kk:t405-hook-attribute
    /// [ruling.kore] (5)'s test), the form kk:t35-set-concat-overlap's erratum leaves out
    /// (`kore::errata`). Whether K's text states it is t207's open point (5): under dedup it
    /// holds and is added back, under hook-carries and rest it is held out of the theory. So it is
    /// neither decided false nor a refusal (k-rust-a8's corrected ruling (2) of 2026-12-02,
    /// (826)): the default takes t207's default reading, and a strict run opens on t207 (5) at the
    /// step that depends on it ([`Self::rests_on`]). Measured, not refused.
    CellSetIdempotence,
    /// An algebraic sentence at a hooked symbol that is no collection concatenation, not shown
    /// true of the hook's values (`hooked_law_holds`, which drops it): decided false where a
    /// valuation at literals gives its two sides two values (`hooked_sentence_false`), and
    /// otherwise refused (kk:t398-hooked-algebraic-attribute (1)-(3)).
    HookAlgebraic,
    /// A no-junk sentence at a sort with a symbol, no generator, written apart from every
    /// generator at every argument (`\not(\and(f(X̄), g(Ȳ)))`, the whole axiom, at pairwise
    /// distinct element variables none shared across the two sides: WAPART, a8's ruling of
    /// 2026-12-05): no function, or a function decided false by its written one-value sentence or
    /// by `function{}()` with `total{}()` (kk:t465-total-with-function).
    NoJunkApart,
    /// A no-junk sentence at a sort with a symbol, no generator and no function, that every
    /// generator meets in some written `\not(\and(f(..), g(..)))`, but not every generator in a
    /// sentence of the theory of [`Self::NoJunkApart`]'s shape (WAPART): a ground argument parts
    /// `f` from those applications of `g` only (`\not(\and(n(), c(b())))`), a variable shared
    /// across the two sides parts them only on the diagonal (`\not(\and(f(X), g(X)))`), and a
    /// sentence an erratum's ruling leaves out of the theory states nothing. Such sentences may
    /// together part `f` from every generator's element (two ground sentences covering a
    /// two-element argument sort, say), leaving no model, or leave a model; krust decides
    /// neither, so the text is refused in both modes, never the run's finals.
    NoJunkApartUnread,
    /// kk:t396-ctor-attribute-alone's default no junk at a sort with `constructor{}()` symbols and
    /// no written no-junk sentence, beside a symbol at that sort, no generator, with an element at
    /// every argument and written apart from every generator
    /// ([`default_no_junk_apart_sentences`], NJAPART396). Under the readings of t396 that state
    /// the no junk (the default `constructors-unless-equated` among them) the text has no model
    /// (kk:t836-written-facts-no-denotation's construct); under those that state none it may have
    /// one. Not decided under every reading, so never decided false: refused in both modes, a
    /// sound answer, until the reading-resting no model is wired.
    NoJunkDefaultApart,
    /// A no-junk sentence at a sort with a symbol that is no generator and no function, where
    /// [`Self::NoJunkUnlistedConstructor`] is not the form.
    NoJunkUnlisted,
    /// A no-junk sentence, in the theory, at a sort, beside a symbol at the sort that carries
    /// `constructor{}()`, is no generator, and is not written apart from every generator (or,
    /// hooked, anywhere or a function, is not read for that apartness and is not decided false
    /// by it: NJMIXED-2, a8's soundness ruling of 2026-12-05; a `constructor{}()` symbol is a
    /// constructor whatever else it carries, and an anywhere constructor's apartness t396 leaves
    /// unstated, so its finals are not shown either) (lane WTONTO-K, k-rust-a8's ruling of 2026-12-05, for
    /// generators that all carry `constructor{}()`; lane NJMIXED, a8's ruling (1) of 2026-12-05,
    /// whatever the generators carry). The no-junk sentence states
    /// that every element of the sort is a generator's (introduction-to-matching-logic.tex:732-741).
    /// kk:t396-ctor-attribute-alone states, under every reading, that the symbol's term has at
    /// least one element at its arguments ((5)'s lower bound, beside a written sentence that
    /// gives it none, where its readings part), and that no element is both the symbol's and
    /// another constructor's of the sort where no sentence equates their terms ((4)); where one
    /// does, its readings part (stated-laws-only states no distinctness of that pair). So
    /// wherever t396 parts the symbol from every generator its element is a generator's and no
    /// generator's, and the text has no model, while a reading that leaves a pair unparted may
    /// keep one. A generator without the attribute is one t396 states nothing of ((6)), and a
    /// listed injection is apart from the symbol only by kk:t401-inj-ctor-distinct's convention,
    /// where its scope covers the symbol; yet t396 still parts the symbol from every other
    /// constructor of the sort, listed or not (c5376: two unlisted constructors beside a listed
    /// symbol without the attribute leave no model), so whether a model keeps the run's finals is
    /// not shown under every reading either way (a8's NJMIXED ruling (1): refuse whether or not
    /// t401's scope covers the symbol). krust reads no apartness t396 supplies at the no-junk
    /// sentence, so it can neither answer the run's finals nor the no model: refused in both
    /// modes. Where t401's convention and written sentences part the symbol from every generator,
    /// the no model is decided ([`Self::NoJunkInjectionApart`]) and this form is not found. A
    /// symbol without the attribute stays [`Self::NoJunkUnlisted`]. Deciding the no model where
    /// every reading parts the pairs is a later precision step.
    NoJunkUnlistedConstructor,
    /// A no-junk sentence at a sort `S`, at least one of whose generators is the text's one sort
    /// injection at `{S', S}`, beside a symbol at `S` with an element at every argument (its
    /// one-value sentence written, or kk:t400-ctor-functional's reader's test selecting it) and
    /// which is apart from every generator: from each injection by kk:t401-inj-ctor-distinct's
    /// convention ([ruling.kore] (6)), from each other generator by a written sentence
    /// ([`no_junk_injection_sentences`]). Found only where decided false: no refusal names it.
    NoJunkInjectionApart,
    /// A no-junk sentence at a sort `S` beside a written subsort pair `F < S` whose injection
    /// `inj{F, S}` it does not list, at no listed injection's source reachable from `F` along
    /// the written pairs ([`no_junk_unlisted_injection_sentences`]). The subsort sentence gives
    /// `inj{F, S}` an element of `S` at each element of `F`, and kk:t399-inj-coherence-convention
    /// keeps them apart where `F`'s are: the sentence holds only where `S`'s generators supply as
    /// many elements as `F` has, a count krust does not make (NJWRONG, c4500; KCore's ruling of
    /// 2026-12-04: the upper side goes through the at-most parts of the generators' one-value
    /// sentences, so the no model rests on kk:t400-ctor-functional's and
    /// kk:t397-functional-attribute-alone's readings). Refused in both modes, never a final; the
    /// direct record spells a strict run's refusal as the stop at those two points
    /// (`direct_answer`).
    NoJunkInjectionUnlisted,
    /// A no-junk sentence that confines its sort `E` finitely ([`no_junk_bound_sentences`]),
    /// beside a symbol that is no generator, at `E` or at a sort `C` hooked `LIST.List`,
    /// `SET.Set` or `MAP.Map` whose element symbol takes `E` (no hook of the collection's domain
    /// giving it), applied by a sentence other than its own one-value sentence (LISTHOLE,
    /// MULTISORT2; lanes NJONE, NJONE-2). Every element of `E` is a generator's, and each
    /// generator, at the finitely many elements of its argument sorts, gives at most one element
    /// by its at-most part, so `E` has at most as many elements as the generators' applications;
    /// `C`'s elements are the collections over `E`'s (kk:t34-collection-values [ruling.kore] (2),
    /// (3)), so the sentence bounds `C` too. The symbol's values are then among few, and its
    /// sentences may state two values of one application: under kk:t400-ctor-functional's
    /// `one-value` a lone constant makes `E` one element, every two lists of one length one list
    /// (c4503, c4581), and two values of a hooked function at `E` one element (c4570). Whether
    /// the text has a model is a count krust does not make: refused.
    ///
    /// The payload names the readings the at-most parts rest on ([`ValueCountReadings`]). Where
    /// it names some (a generator t400's reader's test selects; kk:t397's `functional-axiom`
    /// beside it where such a generator declares `functional{}()`), the count is
    /// reading-dependent (under `at-least-one` `E` may be larger and the text has a model): the
    /// direct record and a strict `kore-exec` or `krun` spell a strict run's refusal as the stop
    /// at those points, a default run's as withholding them (k-rust-a8's ruling with e5 and
    /// KCore, NJONE; KCore Q-N2). Where it names none (every generator's at-most part stated
    /// whole, no reader selecting it), the bound holds under every reading and the refusal is
    /// the same in both modes, with no open set (KCore Q-N3 (b)).
    NoJunkBound(ValueCountReadings),
    /// [`Self::NoJunkBound`]'s sentence at a sort whose finite bound rests on
    /// kk:t396-ctor-attribute-alone's default no junk somewhere ([`no_junk_bound_sentences`],
    /// AUDIT396-2, a8's ruling G1 of 2026-12-05): the sort has constructors, and t396's default
    /// `constructors-unless-equated` states its no junk over its generators (its constructors,
    /// those heading an equation included, and the injections from the sorts below it along the
    /// written subsorts, t396 (14)), which confine it finitely, beside any no-junk sentence
    /// written there (under the default both hold); or a written no-junk sentence confines its
    /// sort finitely only through such a sort. The written sentences alone confine neither, so the
    /// decision the bound bears on was read on a reduced generator set, a missed refusal. Refused
    /// in both modes, whatever readings the generators' at-most parts rest on: recording t396's
    /// reading, and the others, is a later precision step.
    NoJunkDefaultBound,
    /// A no-junk sentence whose generators build infinitely many terms (some generator takes a
    /// sort no sentence confines finitely, its own sort where it is recursive), some of them not
    /// free ([`free_generators`], per instance) and a `constructor{}()` symbol (k-rust-a8,
    /// NJONE-8 (a)), beside a symbol at its sort, no generator and not determined
    /// ([`determined_symbols`]), that a sentence or the start applies
    /// ([`no_junk_bound_sentences`]; NJONE-7, KCore's ruling A, its t396 bullet). Where a
    /// generator is not free its terms may be one element with others, so how many elements the
    /// sort keeps, and which the symbol's value is among, rests on what
    /// kk:t396-ctor-attribute-alone's `constructor-attribute-meaning` states of the no confusion
    /// at the tied generators. Never refused by itself: a default run answers, recording the
    /// registry's `constructors-unless-equated`; a strict run that names no reading of the point
    /// stops open there ([`constructor_open_sentence`]).
    NoJunkUnfree,
    /// A written no-junk sentence at a sort declared `hasDomainValues{}()` with no sort hook,
    /// whose generators are applications only, no domain value among them
    /// ([`no_junk_domain_value_sentences`]; AUDIT396-2, a8's ruling G2 of 2026-12-05). The sort's
    /// domain values are elements of it (kk:t396-ctor-attribute-alone (14): what each denotes is
    /// kk:t440-hookless-token-dv's point), so the sentence holds only where each is some listed
    /// generator's element. Nothing makes a constructor apart from a domain value (t396 (13)), so
    /// a domain value may be a generator's term, and with a recursive generator the text may have a
    /// model; neither the model nor its absence is decided. Refused in both modes, never answered
    /// `nomodel`.
    NoJunkDomainValues,
    /// An equation (a function's or an `anywhere` one) at a symbol whose existence sentence is
    /// written, `\exists Val. Val = f(V1, .., Vk)`, that may give an application of it no value:
    /// its right side may be undefined, or its `ensures` false, at an instance where it applies
    /// (kk:t190-eq-ens-total). Found only where decided false ([`existence_sentences`]): an
    /// equation of this form not decided is not yet found, since krust does not decide the
    /// definedness of a right side, or the truth of an `ensures`, at every instance of a
    /// `requires` (the missing decision of lane NMWHOLE, 2026-12-03). So no refusal names it.
    /// Also, where the symbol is hooked, the written sentence itself, or the one value
    /// `function{}()` with `total{}()` states, where the hook's settled value at some ground
    /// argument is none ([`hooked_existence_sentences`]).
    ExistenceNoValue,
    /// An unconditional ceil axiom, `\ceil(l) = C` with no `requires` and no `simplification`,
    /// that a run refutes at a ground instance where `C` holds ([`refuted_ceil_axiom`]): an
    /// equation of the text or a hook reduces to `\bottom` an instance of `l` the axiom states
    /// defined. Found only where decided false, and only by a run's claim check, at the instances
    /// the run reaches; the load does not judge such an axiom against the text's other sentences,
    /// so one no run refutes is neither found nor refused (an open question of the load's
    /// reading). So no refusal names it.
    CeilAxiomRefuted,
    /// A unit law (kk:t100-ctor-unit [ruling.kore] (2)) that meets the written facts and the
    /// symbols' existence in a way that leaves the theory no model ((3)), resting on no reading
    /// ([`unit_law_sentences`]). Also a unit law beside a parametric variant of kk:t100's erratum
    /// form, by kk:t833-erratum-parametric-variant's steps (5), named by that entry
    /// ([`unit_law_variant_sentences`]). Found only where decided false: a meeting found nowhere
    /// says nothing of whether the theory has a model, and one that rests on a reading is a run's
    /// (`direct_answer`). So no refusal names it.
    UnitLaw,
    /// A written equality of two applications, `g(T1, .., Tn) = s(V1, .., Vk)` with no premise,
    /// beside `s`'s written one-value sentence and the written no-confusion of `g` and `s` at
    /// every argument (kk:t836-written-facts-no-denotation (f); [`written_equality_sentences`]):
    /// an overload axiom beside the no-confusion of its two symbols, as kompile writes both. Also
    /// a class of constants, at any sort, that written equalities or unranked equation axioms
    /// with a `\top` premise make one set, two of whose members (or one, with itself) are written
    /// apart, beside an element of a member: its written one-value sentence, a literal at a sort
    /// with a builtin domain's hook (kk:t405-hook-attribute D, named beside t836),
    /// `function{}()` beside `total{}()` (kk:t465-total-with-function, named beside t836), or
    /// kk:t400-ctor-functional's reader's (named beside t836); and such a class holding two
    /// literals D gives different values, with no written apartness (t405 named beside t836)
    /// (`finite_carrier::written_class_apart_sentences`). One whose element rests on
    /// `functional{}()` alone, or whose two literals are Float zeros of two signs, rests on a
    /// reading and is a run's ([`written_class_apart_resting`]).
    /// Found only where decided false: an equality not decided says nothing of the model. So no
    /// refusal names it.
    WrittenEqualityApart,
    /// An equation axiom that applies at every valuation, `c(X1, .., Xk) = inj{S', S}(T)`, of a
    /// symbol `c` with an element at every argument (its one-value sentence written, or
    /// kk:t400-ctor-functional's reader's test selecting it) and which kk:t401-inj-ctor-distinct's
    /// convention holds apart from the text's one sort injection at `S'` ([ruling.kore] (6)), `T`
    /// one element by written sentences: `c`'s element is the injection's and not, so the text
    /// has no model by t401's (7) ([`equated_injection_sentences`]). Found only where decided
    /// false: no refusal names it.
    EquatedInjectionApart,
    /// Two equation axioms of one function symbol, of one number and none of its equation axioms
    /// of a smaller one, that both apply at one argument by written sentences and state there two
    /// values written one element each and written apart (kk:t836-written-facts-no-denotation,
    /// its clause (a); [`equation_tie_sentences`]), wherever the tie sits: the run need not apply
    /// the symbol. A member carrying `non-executable{}()` is a sentence of the theory like the
    /// other. Found only where decided false: a pair not decided says nothing of the model. So
    /// no refusal names it.
    EquationTieApart,
    /// A written equality with no premise, `k(T1, .., Tn) = R` as an overload axiom, beside `k`'s
    /// written injectivity sentence, where two valuations of its variables at literals give `R`
    /// one value with an element while some `Ti` takes two values apart
    /// (kk:t836-written-facts-no-denotation (g); [`written_injectivity_sentences`]). Found only
    /// where decided false: a probe that finds no such pair says nothing of the model. So no
    /// refusal names it.
    WrittenInjectivityShared,
    /// A ceil axiom, `\ceil(l) = C` carrying no `simplification` (module documentation), that the
    /// claim check and the definedness walk do not read, with the first of their clauses it fails
    /// (`definedness::ceil_equation_unread`): a `requires`, a variable of its right side its left
    /// side does not bind, or a right side that is no predicate; or an injection on its left side
    /// at a pair the text writes no subsort for, of which the load keeps no rule (CONDAXTICKET-3).
    /// It is never decided here: a refutation (under its `requires`, where it has one) would
    /// leave the text no model, and a
    /// decision that it is consistent would drop it, neither of which krust computes yet
    /// (k-rust-a8's rulings Q-M6 and CONDAXTICKET-2 of 2026-12-04: every unread ceil axiom, one
    /// form whatever the clause). Last in form order, so a text with another refusing sentence
    /// names that one as before.
    CeilAxiomUnread(CeilEquationUnread),
    /// A law a convention adds to the theory, keyed on `assoc{}()`, `comm{}()` or `idem{}()` at
    /// an unhooked symbol's declaration, where no written axiom states it
    /// (kk:t406-ctor-algebraic-attribute [ruling.kore] (5); [`convention_laws`]). The law is a
    /// sentence of the theory, which the load reads only as the symbol's heading an equation
    /// (no free constructor, no decomposition); no check meets it with the text's other
    /// sentences, a written injectivity or no-confusion sentence among them, so it is neither
    /// shown consistent with them nor refuted by them. Never decided here: the meetings that
    /// leave such a theory no model are not computed yet. Last in form order, so a text with
    /// another refusing sentence names that one as before.
    ConventionLawUnread(ConventionLaw),
    /// A written axiom tagged with an algebraic law (`assoc{}()`, `comm{}()`, `idem{}()` or
    /// `unit{}()`) at an unhooked symbol declared `constructor{}()` ([`convention_laws`]). The
    /// load reads it, as it reads [`Self::ConventionLawUnread`]'s law, only as the symbol's
    /// heading an equation (kk:t396-ctor-attribute-alone's default `constructors-unless-equated`
    /// then states no no confusion of it, so the constructor loads, equated), and no check meets
    /// it with the text's other sentences: beside a written injectivity or no-confusion sentence
    /// it may leave the text no model. Never decided here. Kompile drops `constructor{}()` at a
    /// production whose law it writes (kk:t406 [ruling.kore] (1)), so only written KORE holds it.
    ConstructorLawUnread(ConventionLaw),
    /// A written axiom tagged `assoc{}()`, `comm{}()` or `idem{}()` at an unhooked symbol `c`
    /// no `constructor{}()` marks, beside written no-confusion sentences it meets
    /// ([`written_law_meets_no_confusion`]): for assoc or comm, `c` written one way (form F3)
    /// and two symbols at `c`'s argument sort, each written one value (F1), written apart (F2) or
    /// two free constructors `constructor{}()` states apart under every reading
    /// (kk:t396-ctor-attribute-alone (4)); for idem, `c` written apart from a symbol at its sort written one value. Where `c` has a
    /// value there, the law equates elements those sentences hold different (`c(a, b) =
    /// c(b, a)` with one way gives `a = b`; `c(a, a) = a` puts `a`'s element in `c`'s image), so
    /// the text may have no model; the load reads the law only as `c`'s heading an equation, and
    /// no check meets it with them. Never decided here. Kompile writes no no-confusion sentence
    /// of a symbol whose assoc, comm or idem law it writes (kk:t406 [ruling.kore] (1)-(2)), so
    /// only written KORE holds it.
    WrittenLawMeetsNoConfusion(ConventionLaw),
    /// Constants of no argument at a sort hooked `BOOL.Bool`, each written one element, written
    /// apart from one another (`finite_carrier`): the sort is exactly true and false
    /// (kk:t405-hook-attribute D), so where the apart pairs close a cycle of odd length no two
    /// values meet them and the text has no model (decided false, naming t405). A pair written
    /// apart and merged by written equalities is decided at any sort by t836 (f)
    /// ([`Self::WrittenEqualityApart`]), not here. Where the two literals are merged with no
    /// written apartness inside their class, or a constant of a 2-colourable component heads a
    /// sentence of the shapes read that is not read, krust does not establish that a model
    /// exists, and every answer that presumes one refuses with
    /// [`crate::direct_answer::tickets::FINITE_APART`] (k-rust-a8's ruling, lane FINCARRIER: a
    /// sound fallback, not a complete solver). So does a class, at any sort, that merges two
    /// literals whose identity K's text does not state in every reading (two NaNs, an
    /// above-range Float, MInt literals, a sort with no builtin hook's `\dv`s; KCore,
    /// 2026-12-04, lane FINCARRIER-4). Last in form order.
    FiniteCarrierApart,
    /// A unit law, `c(K, e()) = K = c(e(), K)` at an unhooked symbol declared with `unit{}(e())`
    /// (kk:t100-ctor-unit [ruling.kore] (2)), or an unhooked `unit{}(..)` in no law's shape (an
    /// open point there), in a theory that lies in neither fragment where krust knows the theory
    /// has a model (`k_rust_kore::kore::unit_law::unit_law_fragment`) and where the no-model
    /// check finds no meeting at that law of its own (`unit_law_meetings`, law by law; a meeting
    /// at another law does not read it; [`unit_law_unread`]). The law is a sentence
    /// of the theory a convention adds; the load does not read it, so a sentence the fragments do
    /// not read (an equation of the law's symbol, a hand-written negation of the law, a sentence
    /// at t100's sort-parameter silence) is met with it by no check, and beside it the text may
    /// have no model (t100 (3), (4): "A sentence of another form that states the negation of the
    /// law ... stays in the theory, and the text has no model there"). Never decided here, and
    /// found before any meeting at another law, which then answers nothing. A theory where every
    /// law has its own meeting is answered by them: decided false where a meeting rests on no
    /// reading ([`Self::UnitLaw`], one sentence per law), by a run's reading otherwise
    /// (`direct_answer`).
    /// Last in form order, so a text with another refusing sentence names that one as before.
    UnitLawUnread,
    /// A written assoc or comm law at an unhooked symbol `c` no `constructor{}()` marks, beside a
    /// sentence the load reads as written that the law's other spellings may contradict
    /// ([`LawSpelling`]; [`law_meets_spelling`]): an equation whose left side applies `c`, a
    /// written sentence stating `c` one way, or `injective{}()` at `c`'s declaration.
    ///
    /// The law equates an application of `c` with the same operands rearranged
    /// (kk:t406-ctor-algebraic-attribute [ruling] (2)). The backend decides a pair rooted at `c`
    /// by identity alone, which is sound for runs: identical terms are equal, and a pair of
    /// different spellings is left undecided (a match halts or branches, never fails), never held
    /// apart. A sentence read as written is not: an equation applies at the spelling its left side
    /// writes, though the law gives the same element other spellings at which the equation may
    /// state another value (`first(c(X, B)) = X` with comm: `first(c(a, b))` is both `a` and `b`),
    /// and one way at `c` holds two of its spellings apart where their operands differ. No check
    /// meets the law with such a sentence, so the text may have no model: every answer that
    /// presumes one refuses (KCore's ruling of 2026-12-04, lane ACNOMODEL). Not found where the
    /// symbol stands only in rewrite rules, in a right side, or in configurations, where the
    /// identity reading is sound. Kompile writes `c` one way and `injective{}()` at no symbol
    /// whose law it writes (kk:t406 [ruling.kore] (1)), so of a kompiled text only the equation
    /// holds this form. Last in form order, so a text with another refusing sentence names that
    /// one as before.
    WrittenLawMeetsSpelling(ConventionLaw, LawSpelling),
    /// An equation axiom of a symbol `f`, no simplification, whose argument patterns (its head's
    /// arguments, and the patterns its memberships `\in(Xi, Pi)` put an argument in) apply a
    /// symbol `g` that is no free generator, beside another equation axiom of `f` of the same
    /// number (kk:t12-eq-priority-owise [ruling.kore]'s key; or a number not read)
    /// ([`equated_argument_sentences`], lanes OVLAP, OVLAP-2 and OVLAP-3). `g` is no free
    /// generator where it is in the tie class (a tied generator, equated on either side with a
    /// term not headed by a function, or a symbol heading the left side of an equation, or one a
    /// convention law or an overload names; [`tie_class`]) or is declared `function{}()`.
    ///
    /// A tie makes an application of `g` one set with another term: `a() = b()` makes
    /// `\in(X, a())` hold exactly where `\in(X, b())` does. A function's application denotes its
    /// value, which no sentence need spell: where it is `b`'s, the same. So the axiom applies at
    /// arguments its pattern does not spell, and there its sibling may apply too and state
    /// another value, which leaves the text no model (kk:t836-written-facts-no-denotation, its
    /// clause (a), the ordinary overlap of two equations of one number). The run matches a
    /// pattern as written: against an argument of another spelling, `g`'s application is neither
    /// matched nor refuted, so the matched axiom applies alone and its value is given as if the
    /// text had a model. No check meets the pattern with `g`'s ties or value, so the overlap is
    /// not decided either way. Refused in both modes (k-rust-a8's rulings of 2026-12-04, OVLAP:
    /// interim refusal is right; OVLAP-2: trigger by the tie closure and at function roots). Last
    /// in form order, so a text with another refusing sentence names that one as before.
    EquationArgumentEquated,
    /// A written sentence that is no claim and gives an application no value, `c(T1, .., Tn) =
    /// \bottom` (either side) or `\not(\ceil(c(T1, .., Tn)))` under `\forall` binders alone, where
    /// `c` has an element at every argument and each `Ti` an element at every valuation: by a
    /// written one-value sentence, or by kk:t400-ctor-functional's reader's test, whose readings
    /// each state that element ([`no_value_sentences`], kk:t836-written-facts-no-denotation's
    /// construct, a8's ruling of 2026-12-05 on OVLTOP-4d). Found only where decided false: no
    /// refusal names it.
    WrittenNoValue,
    /// A sentence of [`Self::WrittenNoValue`]'s form whose term's element would rest, at some
    /// symbol, on `constructor{}()` alone where kk:t400-ctor-functional's reader's test does not
    /// select it (`kseq`/`dotk` at `SortK`, an `anywhere{}()` symbol, a sort-parametric symbol,
    /// an injection), on an injection's or a sort-parametric symbol's written one-value
    /// sentence, or on a domain value, every other symbol having an element. Such a symbol's
    /// at-least part is kk:t396-ctor-attribute-alone's (5), which under that entry's
    /// `stated-laws-only` yields to a written sentence giving its term no value (its (7)), so
    /// whether the text has a model is not decided here, and the sentence is refused in both
    /// modes (a8's ruling 1 of 2026-12-05, OVLTOP-4d) rather than taken as surely nonempty.
    WrittenNoValueResidue,
    /// A written sentence giving a term no value in a spelling [`Self::WrittenNoValue`] does
    /// not read (`no_value_shapes`): under a premise (`\implies(P, \equals(c(..), \bottom))`,
    /// `P` an `\in` or a `\top` among others, or `\implies(P, \not(\ceil(c(..))))`), as an
    /// `\and`'s operand, or as `\equals(\ceil(c(..)), \bottom)`, where the term has an element by
    /// the form's reading or rests on a residue symbol, and its head is no `function{}()`
    /// symbol (a function's term may be empty, kk:t128-eq-rhs-bottom's matter). Whether the
    /// premise holds anywhere, and how kk:t12-eq-priority-owise restricts an equation, are not
    /// decided here, so the sentence is refused in both modes rather than left loaded and unread
    /// (a8's ruling 3 of 2026-12-05, OVLTOP-4d).
    WrittenNoValueUnread,
    /// A no-junk sentence at a sort `D` beside a symbol at `D` whose application no evaluation
    /// computes (no generator, no hook, no function or one with no equation axiom), where the
    /// patterns of the equation axioms' arguments, or of the rewrite axioms' left sides, cover
    /// every generator of `D` at one argument position ([`no_junk_coverage_sentences`], lane
    /// NJCOV).
    ///
    /// The sentence makes the symbol's application a generator's element, at which the covering
    /// equations state a value or a covering rule applies; the run matches the patterns as
    /// written, against the application neither matched nor refuted, and answers as if it could
    /// be junk: a final the equations empty, or one a rule steps from (KCore's ruling of
    /// 2026-12-05: a wrong value, no reading yields it). Refused in both modes, before
    /// [`Self::EquationNonLeftLinear`] in form order. Here the no junk is a written no-junk
    /// sentence, a sentence of the theory under every reading.
    NoJunkCoverage,
    /// [`Self::NoJunkCoverage`] where the no junk is the one kk:t396-ctor-attribute-alone's
    /// default reading constructors-unless-equated states at `D` over its full generator set (every
    /// `constructor{}()` symbol at `D` and the injections from the sorts below), only where no
    /// no-junk sentence is written at `D` (k-rust-a8's ruling (B): a written one is the
    /// confinement on its own). It rests on that reading: a default run
    /// refuses recording it, a strict run naming no reading of the point stops open there, and a
    /// run naming another reading refuses as well (refusing is sound; precision only).
    NoJunkCoverageByConstructors,
    /// [`Self::NoJunkCoverage`] where the patterns cover every generator of the written no-junk
    /// sentence krust counts, and whether they cover the rest is not decided: an injection's
    /// forms at a sort below whose generators krust does not count (a sort with domain values
    /// beside its constructors, or every sort where a constructor's result sort is a sort
    /// variable). The no junk makes the symbol's application a generator's element, which the
    /// patterns may all match, so an answer would rest on a coverage not checked: refused in both
    /// modes (k-rust-a8's ruling of 2026-12-05, NJCOV-2c: never answer unchecked). Where the no
    /// junk is t396's default reading's, the same is [`Self::NoJunkCoverageByConstructors`],
    /// resting on that reading as it does, its sentence naming what is not decided; so it is
    /// where the question left open rests on that reading below a written no junk: a sort below
    /// that no sentence is written at, whose generators krust does not count or which t396's
    /// default confines, or a part covered only by that default (lane STRICTREST: the strict
    /// stop is keyed on what the decision rests on, not on the confinement's own form).
    NoJunkCoverageUndecided,
    /// An equation axiom of a symbol `f`, no simplification, that is not left-linear: its
    /// argument patterns (its head's arguments, and the patterns its memberships `\in(Xi, Pi)`
    /// put an argument in) repeat an element variable, beside another equation axiom of `f` of
    /// the same number (kk:t12-eq-priority-owise [ruling.kore]'s key; or a number not read) that
    /// it is neither separated from nor shown to agree with ([`non_left_linear_sentences`], lanes
    /// KLOPREF and KLOPREF-2).
    ///
    /// The axiom applies where the arguments at the repeated variable's positions are one
    /// element. Its sibling applies where its own patterns hold. The two meet at an argument
    /// tuple where both hold, and there each states its value, two values of one application
    /// where they differ: the text has no model (kk:t836-written-facts-no-denotation, its clause
    /// (a)). Whether they meet turns on the unification the repetition asks for: Klop's
    /// `f(X, X) = a()` beside `f(X, g(X)) = b()` meet exactly where some element `u` is
    /// `g(u)`, which a written `k() = g(k())` gives, and then `a = b` against their written
    /// apartness. The run matches a repeated variable by the spellings of its arguments, so it
    /// does not decide the meeting.
    ///
    /// k-rust-a8's ruling of 2026-12-05 (KLOPREF-2): the two argument patterns are unified
    /// syntactically over the free constructors, named apart ([`Separators::unify`]).
    /// - Separated, they never both apply: two different free constructors at one position
    ///   (kk:t396-ctor-attribute-alone (4)), a hooked collection's unit against a collection
    ///   holding an item (kk:t34-collection-values), or two injections from sorts with no
    ///   common lower sort where the text declares one sort injection (kk:t401-inj-ctor-distinct
    ///   (2), kk:t841-several-sort-injections (4)), an injection `inj{A, S}` against a free
    ///   constructor of `S`, not `anywhere{}()`, where the text declares one sort injection
    ///   (kk:t401-inj-ctor-distinct (1)), or two domain values of one builtin-hooked sort of
    ///   different canonical texts (kk:t405-hook-attribute (D)). Not found.
    /// - Unified, they meet exactly at the unifier's instances (two domain values of one
    ///   canonical text, `1.0` and `1.00`, are one value and meet): where the two right sides are
    ///   one term there, they state one value wherever both apply, and it is not found;
    ///   otherwise found.
    /// - Failing by the occurs check alone (`X = g(X)`), or at a pair no rule above decides (a
    ///   tied generator, a function, an injection outside that scope, a constructor against a
    ///   domain value, a domain value whose canonical text is not read): the meeting is
    ///   undecided, found.
    /// - Separated only by two domain values of a hookless sort of different decoded strings,
    ///   apart under kk:t440-hookless-token-dv's sentence (a) alone (KLOPREF-3): found as
    ///   [`Self::EquationNonLeftLinearHookless`] where every meeting is so, and as this form
    ///   beside a meeting undecided under every reading.
    ///
    /// Refused in both modes. After the forms before it in form order, so a text with another
    /// refusing sentence names that one as before.
    EquationNonLeftLinear,
    /// A ceil axiom the checks read, `\ceil(f(Ī)) = D` with no `simplification`, whose `D` is not
    /// `\top`, at a head `f` of exactly one value at every argument (a total function, a written
    /// one-value sentence, a constructor, or `functional{}()` alone on kk:t397's reading
    /// `functional-axiom`): outside `D` it gives `f` no value, which the head's
    /// fact contradicts, so the text has a model only where `D` holds everywhere, which is not
    /// decided here ([`proper_domains_at_one_value_heads`]). Refused in both modes (a8's ruling
    /// (b) of 2026-12-05, OVLTOP-4d item 1). After the forms before it in form order, so a text
    /// with another refusing sentence names that one as before.
    CeilDomainAtOneValueHead,
    /// A sentence of [`Self::EquationNonLeftLinear`]'s shape each of whose meetings with a
    /// sibling the unification separates only by a pair of two domain values of one sort
    /// declared `hasDomainValues{}()` with no `hook{}()`, of different decoded strings (lane
    /// KLOPREF-3, KCore's correction to KLOPREF-2: kk:t405-hook-attribute (D) holds only at a
    /// hooked sort). Whether two such values share an element is kk:t440-hookless-token-dv's
    /// point `hookless-token-literal`: its sentence (a), held by `distinct-texts` and
    /// `distinct-elements`, states them apart, so the two equations never both apply; under
    /// `unconstrained` and `every-string-one-element` they may be one element, and there the two
    /// may state two values (kk:t836-written-facts-no-denotation (a)), not decided.
    ///
    /// Not refused by itself ([`hookless_open_sentence`]): a default run naming no reading of the
    /// point answers, recording the registry's `distinct-elements`; a strict run naming none stops
    /// open there; a run naming `distinct-texts` or `distinct-elements` answers under it; a run
    /// naming another reading refuses, as at [`Self::EquationNonLeftLinear`].
    EquationNonLeftLinearHookless,
    /// An equation axiom `f(T) = C[g(U)]`, its premise not decided false, where `C` is any
    /// context (empty only for a bare call, under `\and` operands alone; otherwise constructors,
    /// functions, hooked symbols or other connectives, lane TARGETCYC-4c) and `g`'s equation
    /// axioms, pattern arguments included, close the chain back to `f`, some context on the way
    /// non-empty, some
    /// function on the chain has a value at every argument (`functional{}()`, `total{}()`, or
    /// its written one-value sentence), and no well-founded measure decides that the chains end:
    /// no lexicographic tuple of fixed argument positions of `f` decreases as a proper subterm
    /// through symbols Layer 1 keeps apart and injective on every such cycle, edges no equation
    /// may take at its call's arguments left out ([`value_cycle_sentences`], lanes TARGETCYC,
    /// TARGETCYC-2, TARGETCYC-2b, TARGETCYC-3 and TARGETCYC-4a).
    ///
    /// At the same arguments, the equations state `f(T) = C'[f(T)]`, `C'` a non-empty
    /// constructor context: a value of `f(T)` is a constructor term that is its own proper
    /// subterm; at other arguments with no measure, the values may be terms each a proper subterm
    /// of the one before, without end. Through a function or hook context (`f(X) = f(X) +Int 1`,
    /// `f(X) = g(f(X))`) the chain states a fixed point of that context, which is not decided
    /// (none in `Int`; for `g`, one only where `g` has one): refused alike unless a measure
    /// decides the chains end (k-rust-a8's ruling (a) of 2026-12-05). Under
    /// kk:t710-ctor-terms-finite's default `generated` (every element the value of a finite term
    /// of its constructors) no element is: the text has no model, though a run that never
    /// applies `f` answers as if it had one. With at most one value only, `f(T) = \bottom`
    /// satisfies the chain, and it is not found. Refused in both modes, recording no reading
    /// (k-rust-a8's ruling of 2026-12-05, TARGETCYC): refusing needs nothing of the
    /// constructors; a `nomodel` decision would need them apart and injective, which is not built.
    /// After the forms before it in form order, so a text with another refusing sentence names
    /// that one as before.
    ///
    /// Measures over integers, hooked collections and overload members are not read yet
    /// (TARGETCYC-4b): a cycle needing one is found, which refuses texts with models (integer
    /// countdowns, list cons, hooked list concatenation) but is never unsound.
    ///
    /// At a hooked symbol the written equations count, and a cycle there is of
    /// [`Self::HookedEquationCycleUnruled`] instead.
    EquationValueCycle,
    /// A cycle of [`Self::EquationValueCycle`] at a hooked symbol (`f` declares `hook{}(..)`)
    /// that no registry row of the hook rules: the written equations count, and a cycle whose
    /// every point that may fail to descend a row of the hook rules
    /// (`k_rust_backend::registry_rows::HOOKED_CYCLE_RULINGS`) is decided by the hook and that
    /// row, and not found (the prelude's `countAllOccurrences` at count-empty-needle). Any other
    /// is found naming the hook, an unruled hooked-equation cycle, a ticket for KCore: false of
    /// the hook's value, it would leave the text no model (lane TARGETCYC-4d, k-rust-a8's ruling
    /// of 2026-12-05). Refused in both modes, recording no reading, with its own ticket so the
    /// instances reach KCore apart (lane HOOKCYC, k-rust-a8's ruling of 2026-12-05). Right after
    /// [`Self::EquationValueCycle`] in form order, so a hook form found at the same equation (the
    /// equation not shown true of the hook) names the refusal first, as before.
    HookedEquationCycleUnruled,
    /// A term a state the run visited holds, an application of an overload axiom's greater
    /// production that the axiom's left side may meet, at a position the run's step does not
    /// decide: an injection's application beside the one the axiom writes, or an application of
    /// a symbol that is neither an injection nor a function, where the text declares several
    /// `sortInjection{}()` symbols (kk:t841-several-sort-injections (3), (4)), and a rewrite
    /// rule's left side applies the lesser production ([`OverloadMeet`], lanes OVLCOV, OVLALIGN,
    /// k-rust-a8's ruling of 2026-12-05). The axiom holds as written, so the term may be the
    /// lesser's element and the rule may apply where the step found none: whether the state has
    /// a successor there is not decided. Found only where the run meets such a term, at any
    /// state it visits ([`CoverageWatch::state_symbols`], [`state_watch`]). Refused in both
    /// modes. After the forms before it in form order, so a text with another refusing sentence
    /// names that one as before.
    OverloadAxiomMeetUndecided,
    /// An axiom carrying `constructor{}()` that the load sets aside
    /// (`k_rust_backend::rule::constructor_axiom_set_aside`) and that no reader of the text reads
    /// ([`unread_constructor_axioms`], lane NJUNREAD). The load builds no rule from such an
    /// axiom, so what it states is met with the text's other sentences only where a whole-text
    /// reader takes it; elsewhere nothing reads it, and a run's finals would stand beside a
    /// sentence that may leave the text no model (control c5326: `\or(a, \exists X. f(X, X))`,
    /// which with the one-value sentences of `a` and `f` and kk:t396-ctor-attribute-alone's
    /// apartness and one way has none, and was dropped silently). Refused in both modes. Last
    /// in form order, so a text with another refusing sentence names that one as before.
    ConstructorAxiomUnread,
    /// A function equation axiom, no simplification, `f(Ī) = R` ensuring `E`, whose `E` is not
    /// decided true (some atom of it is neither `\top` nor an atom of the `requires`), at a head
    /// `f` the text gives a value at every argument (a total function, a written one-value
    /// sentence, a constructor, or `functional{}()` alone on kk:t397's reading
    /// `functional-axiom`; [`ensures_at_one_value_heads`]).
    ///
    /// The ensures is asserted: the equation states that `f(Ī)` is `R` and `E` holds, and where
    /// `E` fails it states that `f(Ī)` denotes nothing. The head's fact gives `f(Ī)` a value
    /// wherever the equation applies, so every model satisfies `E` there, whether or not a run
    /// ever meets `f` (k-rust-a8's ruling, KCore agreeing: the ensures is part of the head's
    /// existence sentence). Where `E` is false in every model the text has none: `e() = inj{A,
    /// P}(a1())` ensuring `inj{A, P}(a1()) = inj{A, P}(a2())` beside A's written no-junk listing
    /// of a1 and a2 makes a1 and a2 one (injection injectivity) and apart (kk:t396) at once.
    /// krust does not decide `E`, so the sentence is refused in both modes rather than passed
    /// into a run that never meets `f` (a wrong value). Deciding it false, a no model recording
    /// t397's `functional-axiom` where the one value rests on it, is later precision (INJNOMODEL).
    /// Last in form order, so a text with another refusing sentence resting on no reading names
    /// that one as before; beside a refusal resting on readings only, this one, resting on none,
    /// is named first ([`refusing_sentence`]). Where the existence check decides the ensures
    /// false under readings, a strict run's stop at their points stands over this refusal
    /// (`direct_answer`).
    EnsuresAtOneValueHead,
}

/// A sentence read as written that a written assoc or comm law may contradict at another
/// spelling ([`UndecidedForm::WrittenLawMeetsSpelling`]), in the order they are asked.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum LawSpelling {
    /// `injective{}()` at the symbol's declaration: under kk:t493-injective-attribute-alone's
    /// reading injectivity-axiom it states the symbol one way, so `c(a, b) = c(b, a)` gives
    /// `a = b`, and the text has no model where the symbol has a value at two apart operands;
    /// under its other readings it states no injectivity there (the law is an equation headed by
    /// the symbol, which injectivity-unless-equated reads as narrowing it). The readings part
    /// whether the text has a model, and the whole-text forms record no reading yet.
    Injective,
    /// A written sentence stating the symbol one way (form F3): the law's two sides at different
    /// operands are one element, which one way puts in the symbol's application to the meets of
    /// the operands, empty where they are apart (a domain value injected into the sort among
    /// them, which [`UndecidedForm::WrittenLawMeetsNoConfusion`] does not read).
    OneWay,
    /// An equation, no simplification, whose left side (its head's arguments, or the patterns its
    /// memberships bind) applies the symbol: matched as written, it applies at one spelling of an
    /// element the law gives other spellings, at which another instance of the equation, or
    /// another equation, may state another value.
    Equation,
}

impl LawSpelling {
    /// The spelling's name in a form's sentence.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Injective => "injective",
            Self::OneWay => "one-way",
            Self::Equation => "equation",
        }
    }
}

/// An algebraic law of a symbol `c : S, S -> S`. The first three are what a convention keyed on
/// the attribute adds (kk:t406-ctor-algebraic-attribute [ruling.kore] (5)): `c(c(K1, K2), K3) =
/// c(K1, c(K2, K3))`, `c(K1, K2) = c(K2, K1)`, `\ceil(c(K, K)) -> c(K, K) = K`. `Unit` is only
/// a written axiom's tag here ([`UndecidedForm::ConstructorLawUnread`]): the unit law of a
/// declaration's `unit{}(e())` is kk:t100-ctor-unit's, read by [`UndecidedForm::UnitLaw`].
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ConventionLaw {
    Assoc,
    Comm,
    Idem,
    Unit,
}

impl ConventionLaw {
    /// The laws a convention keyed on a declaration's attribute adds, in the order a symbol's
    /// laws are listed.
    pub const ALL: [Self; 3] = [Self::Assoc, Self::Comm, Self::Idem];

    /// Every law a written axiom's tag names.
    pub const TAGGED: [Self; 4] = [Self::Assoc, Self::Comm, Self::Idem, Self::Unit];

    /// The attribute the convention is keyed on, and the tag a written axiom stating the law
    /// carries.
    #[must_use]
    pub const fn key(self) -> &'static str {
        match self {
            Self::Assoc => "assoc",
            Self::Comm => "comm",
            Self::Idem => "idem",
            Self::Unit => "unit",
        }
    }
}

impl UndecidedForm {
    /// Whether every answer that presumes a model refuses, naming [`Self::ticket`], where the text
    /// holds a sentence of this form not decided false: the forms whose sentence bears on the
    /// text's model. The refusal is per text and at every route (the library's answer, the CLI's
    /// and the RPC's refusal), whatever the run applies, since the sentence bears on every model.
    ///
    /// An executable equation at an evaluated hook that the pair check does not show to agree
    /// with the hook's written meaning is such a sentence, whatever kept the check from showing
    /// it (two reducts apart, the join's budget, a condition left open, a rank below a sibling,
    /// no meaning written): false of the hook at some valuation, it states two values of one
    /// application there, and the text has no model (kk:t340-hook-eq-values [ruling] (6);
    /// k-rust-a8's ruling of 2026-12-03, lane HOOKTICKET). So are a collection sentence of no
    /// law's form, an algebraic sentence at a hooked symbol that is no concatenation and that
    /// krust neither shows true of the hook's values nor decides false
    /// (kk:t398-hooked-algebraic-attribute (1), (3); a8's principle of 2026-12-03, lane
    /// HOOKTICKET-2), a no-junk sentence beside a symbol written apart from its generators, and
    /// one beside a written subsort pair whose injection it does not list
    /// ([`Self::NoJunkInjectionUnlisted`], NJWRONG), and one that confines its sort finitely
    /// beside a symbol at that sort, or at a hooked collection's over it, no generator and no
    /// hook of the collection gives ([`Self::NoJunkBound`], NJONE, NJONE-2).
    /// So is a ceil axiom no check reads ([`Self::CeilAxiomUnread`], whatever the clause it
    /// fails): an answer beside it would claim it judged consistent, which nothing did (a8's
    /// rulings Q-M6 and CONDAXTICKET-2 of 2026-12-04). So is a law a convention adds where no
    /// written axiom states it ([`Self::ConventionLawUnread`]), and a written law at a
    /// constructor ([`Self::ConstructorLawUnread`]): sentences of the theory no check meets with
    /// the others, on the same principle (lane T406CONV-2, item 5; a8 2026-12-04: the load's
    /// lift lands only with these forms). So is a written law at another symbol beside written
    /// no-confusion sentences it meets ([`Self::WrittenLawMeetsNoConfusion`], lane T406CONV-3,
    /// a8 2026-12-04: the run alone answered a final no model supports). So is a no-junk
    /// sentence beside an unlisted constructor no written sentence parts from every generator
    /// ([`Self::NoJunkUnlistedConstructor`], a8's rulings of 2026-12-05, lanes WTONTO-K and
    /// NJMIXED: where kk:t396-ctor-attribute-alone and kk:t401-inj-ctor-distinct part it from
    /// what may hold its element the text has no model).
    ///
    /// The others are found and measured, each for its own reason: a simplification or ceil
    /// equation at a hooked symbol and the broad no-junk form (beside a symbol t396 states
    /// nothing of) are off by a8's ruling of 2026-12-02 (NMREFUSE, its (3)); a cell Set collection's idempotency sentence rests on an
    /// open point ([`Self::rests_on`]), on which a strict run opens at the step that depends on
    /// it; idempotency at a MAP or at a SET concatenation of another sort stays measured (a8's
    /// corrected ruling of 2026-12-02), except where it is decided false.
    #[must_use]
    pub const fn refuses(self) -> bool {
        match self {
            Self::HookNotJoined
            | Self::HookNotJoinedRanked
            | Self::HookJoinBudget
            | Self::HookConditionOpen
            | Self::HookUnmodelled
            | Self::CollectionLaw
            | Self::HookAlgebraic
            | Self::NoJunkApart
            | Self::NoJunkApartUnread
            | Self::NoJunkDefaultApart
            | Self::NoJunkUnlistedConstructor
            | Self::NoJunkInjectionUnlisted
            | Self::CeilAxiomUnread(_)
            | Self::ConventionLawUnread(_)
            | Self::ConstructorLawUnread(_)
            | Self::WrittenLawMeetsNoConfusion(_)
            | Self::FiniteCarrierApart
            | Self::UnitLawUnread
            | Self::WrittenLawMeetsSpelling(..)
            | Self::EquationArgumentEquated
            | Self::WrittenNoValueResidue
            | Self::WrittenNoValueUnread
            | Self::NoJunkDefaultBound
            | Self::NoJunkDomainValues
            | Self::NoJunkCoverage
            | Self::NoJunkCoverageByConstructors
            | Self::NoJunkCoverageUndecided
            | Self::EquationNonLeftLinear
            | Self::CeilDomainAtOneValueHead
            | Self::EquationValueCycle
            | Self::HookedEquationCycleUnruled
            | Self::OverloadAxiomMeetUndecided
            | Self::ConstructorAxiomUnread
            | Self::EnsuresAtOneValueHead => true,
            // Where t493's unique-output is a generator's only ground, the default has no bound:
            // only a strict run, or one naming unique-output, opens it ([`strict_open_sentence`]).
            Self::NoJunkBound(readings) => !readings.unique_output_only,
            Self::HookNeverPaired
            | Self::CollectionIdempotence
            | Self::CellSetIdempotence
            | Self::NoJunkUnlisted
            | Self::NoJunkInjectionApart
            | Self::ExistenceNoValue
            | Self::CeilAxiomRefuted
            | Self::UnitLaw
            | Self::WrittenEqualityApart
            | Self::EquatedInjectionApart
            | Self::EquationTieApart
            | Self::WrittenInjectivityShared
            | Self::WrittenNoValue
            // A strict run's open point only ([`constructor_open_sentence`]).
            | Self::NoJunkUnfree
            // Refused only where the run takes no reading holding t440's sentence (a)
            // ([`hookless_open_sentence`]).
            | Self::EquationNonLeftLinearHookless => false,
        }
    }

    /// The readings whose at-most parts the no model a sentence of this form may give goes
    /// through, where it is such a count and they are some: kk:t400-ctor-functional's
    /// `one-value`, and kk:t397-functional-attribute-alone's `functional-axiom` where a generator
    /// declares `functional{}()` (KCore's ruling of 2026-12-04 on c4500, and Q-N2; k-rust-a8's
    /// NJONE ruling). These forms refuse in both modes, and the direct record spells the refusal
    /// by those readings (`direct_answer`), a strict run's as the stop at their points. `None`
    /// elsewhere, a [`Self::NoJunkBound`] whose bound rests on no reading included: its refusal
    /// is the same in both modes.
    #[must_use]
    pub const fn value_count_readings(self) -> Option<ValueCountReadings> {
        match self {
            Self::NoJunkInjectionUnlisted => Some(ValueCountReadings::BOTH),
            Self::NoJunkBound(readings) if !readings.is_empty() => Some(readings),
            _ => None,
        }
    }

    /// The open point whose readings decide a sentence of this form, where one does: the form is
    /// then reading-dependent, neither decided nor refused at the whole text.
    #[must_use]
    pub const fn rests_on(self) -> Option<&'static str> {
        match self {
            Self::CellSetIdempotence => Some(CELL_SET_IDEMPOTENCE_POINT),
            _ => None,
        }
    }

    /// The ticket a refusal for a sentence of this form names (`direct_answer::tickets`).
    #[must_use]
    pub const fn ticket(self) -> &'static str {
        match self {
            Self::HookNotJoined
            | Self::HookNotJoinedRanked
            | Self::HookJoinBudget
            | Self::HookConditionOpen
            | Self::HookUnmodelled
            | Self::HookNeverPaired => crate::direct_answer::tickets::HOOK_SENTENCE,
            Self::CollectionLaw
            | Self::CollectionIdempotence
            | Self::CellSetIdempotence
            | Self::HookAlgebraic => crate::direct_answer::tickets::COLLECTION_SENTENCE,
            Self::NoJunkApart
            | Self::NoJunkApartUnread
            | Self::NoJunkDefaultApart
            | Self::NoJunkUnlisted
            | Self::NoJunkUnlistedConstructor
            | Self::NoJunkInjectionUnlisted
            | Self::NoJunkBound(_)
            | Self::NoJunkDefaultBound
            | Self::NoJunkUnfree => crate::direct_answer::tickets::NOJUNK_COUNT,
            Self::NoJunkDomainValues => crate::direct_answer::tickets::NOJUNK_DOMAIN_VALUES,
            // Found only where decided false ([`Self::NoJunkInjectionApart`]): no refusal names
            // it; the ticket of its family is the no-junk count's.
            Self::NoJunkInjectionApart => crate::direct_answer::tickets::NOJUNK_COUNT,
            // Found only where decided false ([`Self::ExistenceNoValue`]): no refusal names it,
            // and it has no ticket of its own yet.
            Self::ExistenceNoValue => crate::direct_answer::tickets::UNDECIDED,
            // Found only where decided false ([`Self::CeilAxiomRefuted`]): no refusal names it,
            // and it has no ticket of its own.
            Self::CeilAxiomRefuted => crate::direct_answer::tickets::UNDECIDED,
            // Found only where decided false ([`Self::UnitLaw`]): no refusal names it; the
            // ticket of the unit law's sites is the one a run refusing an unread law names.
            Self::UnitLaw => crate::direct_answer::tickets::DECLARATION,
            // Found only where decided false ([`Self::WrittenEqualityApart`]): no refusal names
            // it, and it has no ticket of its own.
            Self::WrittenEqualityApart => crate::direct_answer::tickets::UNDECIDED,
            // Found only where decided false ([`Self::EquatedInjectionApart`]): no refusal names
            // it, and it has no ticket of its own.
            Self::EquatedInjectionApart => crate::direct_answer::tickets::UNDECIDED,
            // Found only where decided false ([`Self::EquationTieApart`]): no refusal names it,
            // and it has no ticket of its own.
            Self::EquationTieApart => crate::direct_answer::tickets::UNDECIDED,
            // Found only where decided false ([`Self::WrittenInjectivityShared`]): no refusal
            // names it, and it has no ticket of its own.
            Self::WrittenInjectivityShared => crate::direct_answer::tickets::UNDECIDED,
            // Found only where decided false ([`Self::WrittenNoValue`]): no refusal names it,
            // and it has no ticket of its own.
            Self::WrittenNoValue => crate::direct_answer::tickets::UNDECIDED,
            Self::CeilAxiomUnread(_) | Self::CeilDomainAtOneValueHead => {
                crate::direct_answer::tickets::UNREAD_CEIL_AXIOM
            }
            Self::ConventionLawUnread(_)
            | Self::ConstructorLawUnread(_)
            | Self::WrittenLawMeetsNoConfusion(_)
            | Self::WrittenLawMeetsSpelling(..) => {
                crate::direct_answer::tickets::UNREAD_CONVENTION_LAW
            }
            Self::FiniteCarrierApart => crate::direct_answer::tickets::FINITE_APART,
            // The ticket a run refusing a unit law it does not read names
            // (`direct_answer::unread_unit_law`), so both refusals of one text name one ticket.
            Self::UnitLawUnread => crate::direct_answer::tickets::DECLARATION,
            // The match of the pattern against an argument of another spelling, which the run
            // leaves undecided, is the step krust does not decide: of the class UNDECIDED, named
            // on its own so that step is counted apart (OVLAP-2).
            Self::EquationArgumentEquated => crate::direct_answer::tickets::EQ_ARG_EQUATED,
            // Whether the term has an element is the open matter, of the class UNDECIDED; no
            // ticket of its own is proposed.
            Self::WrittenNoValueResidue | Self::WrittenNoValueUnread => {
                crate::direct_answer::tickets::UNDECIDED
            }
            Self::NoJunkCoverage
            | Self::NoJunkCoverageByConstructors
            | Self::NoJunkCoverageUndecided => crate::direct_answer::tickets::NOJUNK_COVERAGE,
            // The meeting of a non-left-linear pattern with its sibling's, which turns on a
            // unifier krust does not solve, named on its own so that step is counted apart.
            Self::EquationNonLeftLinear | Self::EquationNonLeftLinearHookless => {
                crate::direct_answer::tickets::EQ_NON_LEFT_LINEAR
            }
            // The occurs check over the composed equations, which no check meets with the
            // value facts, named on its own so the deciding step is counted apart.
            Self::EquationValueCycle => crate::direct_answer::tickets::EQ_VALUE_CYCLE,
            // The same cycle at a hooked symbol, which no registry row of the hook rules: a
            // ticket of its own, so the instances reach KCore apart.
            Self::HookedEquationCycleUnruled => crate::direct_answer::tickets::HOOK_CYCLE_UNRULED,
            // Whether a rule applies to a term the axiom may meet is the step krust does not
            // decide: of the class UNDECIDED, no ticket of its own proposed.
            Self::OverloadAxiomMeetUndecided => crate::direct_answer::tickets::UNDECIDED,
            Self::ConstructorAxiomUnread => crate::direct_answer::tickets::UNREAD_CONSTRUCTOR_AXIOM,
            // Whether the ensures holds at every instance is the open matter, of the class
            // UNDECIDED; no ticket of its own is proposed.
            Self::EnsuresAtOneValueHead => crate::direct_answer::tickets::UNDECIDED,
        }
    }

    /// The entry whose convention supplies the no junk or the apartness of a no model of this
    /// form, named beside the entry of the clause that states the no model
    /// (kk:t836-written-facts-no-denotation (6i), narrowed; k-rust-a8's NOMODELSET id rule):
    /// kk:t401-inj-ctor-distinct for [`Self::NoJunkInjectionApart`], whose apartness of a symbol
    /// and an injection's image is that entry's convention, settled. `None` for every other form.
    #[must_use]
    pub const fn convention(self) -> Option<&'static str> {
        match self {
            Self::NoJunkInjectionApart => Some(INJECTION_APART_ENTRY),
            _ => None,
        }
    }

    /// The form's name in a cause or a table.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::HookNotJoined => "hook-not-joined",
            Self::HookNotJoinedRanked => "hook-not-joined-ranked",
            Self::HookJoinBudget => "hook-join-budget",
            Self::HookConditionOpen => "hook-condition-open",
            Self::HookUnmodelled => "hook-unmodelled",
            Self::HookNeverPaired => "hook-never-paired",
            Self::CollectionLaw => "collection-law",
            Self::CollectionIdempotence => "collection-idempotence",
            Self::CellSetIdempotence => "cell-set-idempotence",
            Self::HookAlgebraic => "hook-algebraic",
            Self::NoJunkApart => "nojunk-apart",
            Self::NoJunkApartUnread => "nojunk-apart-unread",
            Self::NoJunkDefaultApart => "nojunk-default-apart",
            Self::NoJunkUnlisted => "nojunk-unlisted",
            Self::NoJunkUnlistedConstructor => "nojunk-unlisted-constructor",
            Self::NoJunkInjectionApart => "nojunk-injection-apart",
            Self::NoJunkInjectionUnlisted => "nojunk-injection-unlisted",
            Self::NoJunkBound(_) => "nojunk-bound",
            Self::NoJunkDefaultBound => "nojunk-default-bound",
            Self::NoJunkUnfree => "nojunk-unfree",
            Self::NoJunkDomainValues => "nojunk-domain-values",
            Self::ExistenceNoValue => "existence-no-value",
            Self::CeilAxiomRefuted => "ceil-axiom-refuted",
            Self::UnitLaw => "unit-law",
            Self::WrittenEqualityApart => "written-equality-apart",
            Self::EquatedInjectionApart => "equated-injection-apart",
            Self::EquationTieApart => "equation-tie-apart",
            Self::WrittenInjectivityShared => "written-injectivity-shared",
            Self::CeilAxiomUnread(_) => "ceil-axiom-unread",
            Self::ConventionLawUnread(_) => "convention-law-unread",
            Self::ConstructorLawUnread(_) => "constructor-law-unread",
            Self::WrittenLawMeetsNoConfusion(_) => "written-law-meets-no-confusion",
            Self::FiniteCarrierApart => "finite-carrier-apart",
            Self::UnitLawUnread => "unit-law-unread",
            Self::WrittenLawMeetsSpelling(..) => "written-law-meets-spelling",
            Self::EquationArgumentEquated => "equation-argument-equated",
            Self::WrittenNoValue => "written-no-value",
            Self::WrittenNoValueResidue => "written-no-value-residue",
            Self::WrittenNoValueUnread => "written-no-value-unread",
            Self::NoJunkCoverage => "nojunk-coverage",
            Self::NoJunkCoverageByConstructors => "nojunk-coverage-constructors",
            Self::NoJunkCoverageUndecided => "nojunk-coverage-undecided",
            Self::EquationNonLeftLinear => "equation-non-left-linear",
            Self::CeilDomainAtOneValueHead => "ceil-domain-at-one-value-head",
            Self::EquationNonLeftLinearHookless => "equation-non-left-linear-hookless",
            Self::EquationValueCycle => "equation-value-cycle",
            Self::HookedEquationCycleUnruled => "hooked-equation-cycle-unruled",
            Self::OverloadAxiomMeetUndecided => "overload-axiom-meet-undecided",
            Self::ConstructorAxiomUnread => "constructor-axiom-unread",
            Self::EnsuresAtOneValueHead => "ensures-at-one-value-head",
        }
    }
}

/// A sentence of the text's own krust does not decide: its form and what it is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndecidedSentence {
    pub form: UndecidedForm,
    pub sentence: String,
}

impl fmt::Display for UndecidedSentence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{} ({})", self.sentence, self.form.name())
    }
}

/// The sentence a refusal of a text whose sentences not decided are `found` names: the first
/// whose form refuses ([`UndecidedForm::refuses`]) and whose refusal rests on no reading
/// ([`UndecidedForm::value_count_readings`]), else the first whose form refuses. A refusal
/// resting on no reading is the same in both modes, so a strict run that meets one refuses as a
/// default run does, whatever readings another sentence's count rests on (NJONE-2). A coverage
/// whose no junk is t396's default reading's ([`UndecidedForm::NoJunkCoverageByConstructors`])
/// rests on that reading likewise.
#[must_use]
pub fn refusing_sentence(found: &[UndecidedSentence]) -> Option<&UndecidedSentence> {
    let refusing = || found.iter().filter(|found| found.form.refuses());
    refusing()
        .find(|found| {
            found.form.value_count_readings().is_none()
                && found.form != UndecidedForm::NoJunkCoverageByConstructors
        })
        .or_else(|| refusing().next())
}

/// The first of `found` that refuses only where a run takes kk:t493-injective-attribute-alone's
/// `unique-output`: a no-junk bound some generator of which has that reading as its only at-most
/// ground ([`ValueCountReadings::unique_output_only`], KCore Q2). A strict run that names no
/// reading of `injective-attribute-meaning` stops open there; a run naming `unique-output` keeps
/// the bound and refuses as at [`refusing_sentence`]; a default run answers, recording
/// `injectivity-unless-equated`.
#[must_use]
pub fn strict_open_sentence(found: &[UndecidedSentence]) -> Option<&UndecidedSentence> {
    found.iter().find(|found| {
        matches!(found.form, UndecidedForm::NoJunkBound(readings) if readings.unique_output_only)
    })
}

/// The first of `found` that opens kk:t396-ctor-attribute-alone's `constructor-attribute-meaning`
/// in a strict run ([`UndecidedForm::NoJunkUnfree`], NJONE-7): a strict run that names no reading
/// of the point stops open there; a default run answers, recording `constructors-unless-equated`;
/// a run naming a reading answers under it.
#[must_use]
pub fn constructor_open_sentence(found: &[UndecidedSentence]) -> Option<&UndecidedSentence> {
    found
        .iter()
        .find(|found| found.form == UndecidedForm::NoJunkUnfree)
}

/// The first of `found` whose answer rests on kk:t440-hookless-token-dv's
/// `hookless-token-literal` ([`UndecidedForm::EquationNonLeftLinearHookless`], KLOPREF-3): a
/// strict run that names no reading of the point stops open there; a default run naming none
/// answers, recording the registry's `distinct-elements`; a run naming a reading that holds the
/// point's sentence (a) answers under it ([`hookless_reading_separates`]); a run naming another
/// refuses.
#[must_use]
pub fn hookless_open_sentence(found: &[UndecidedSentence]) -> Option<&UndecidedSentence> {
    found
        .iter()
        .find(|found| found.form == UndecidedForm::EquationNonLeftLinearHookless)
}

/// Whether `reading` of kk:t440-hookless-token-dv's `hookless-token-literal` holds its sentence
/// (a), two domain values of a hookless sort of different decoded strings sharing no element:
/// `distinct-texts` (a alone) and `distinct-elements` (both sentences); `unconstrained` and
/// `every-string-one-element` do not.
#[must_use]
pub fn hookless_reading_separates(reading: &str) -> bool {
    [
        crate::direct_answer::HOOKLESS_DISTINCT_TEXTS,
        crate::direct_answer::HOOKLESS_DISTINCT_ELEMENTS,
    ]
    .iter()
    .any(|separating| separating.reading == reading)
}

/// A sentence of the text's own that krust decides false of every model (module documentation):
/// the form the detector finds it in, the entry whose ruling leaves the text no model by it, the
/// entry of an ingredient that ruling does not admit (where there is one), the sentence, and the
/// valuation at which it is false.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FalseSentence {
    pub form: UndecidedForm,
    pub entry: &'static str,
    /// An entry whose convention states an ingredient of the no model that no clause of
    /// `entry`'s admits (ruling a8 NOMODELSET (ii)): kk:t400-ctor-functional where a symbol's
    /// element is its reader's rather than a written sentence's, kk:t465-total-with-function or
    /// kk:t405-hook-attribute where theirs. `None` where `entry`'s ruling and the written
    /// sentences give every ingredient. Named beside `entry` in the answer's set, but for
    /// kk:t400-ctor-functional, an entry that supplies only a value count: it is recorded, not
    /// named (t836's naming line, KCore with k-rust-a8, 2026-12-05; a8's OVLTOP-4d ruling 2 of
    /// 2026-12-05): a default run records its default `one-value` beside the no model, and a
    /// strict run naming no reading of its point stops open there
    /// ([`Self::value_count_recorded`]; `direct_answer::whole_text_record`).
    pub ingredient: Option<&'static str>,
    /// The entries whose conventions state the apartness this sentence's witness uses, beyond
    /// the form's own ([`UndecidedForm::convention`]), each named beside `entry` (t836's naming
    /// line, KCore with k-rust-a8, 2026-12-05: an entry that supplies an apartness the no model
    /// uses is named): for [`UndecidedForm::WrittenInjectivityShared`],
    /// kk:t405-hook-attribute where the witness's two arguments are two domain values of a
    /// hooked sort, and kk:t399-inj-coherence-convention where they are such values under an
    /// injection. Where `entry` is a convention's (a law's or an apartness's) and the no model is
    /// kk:t836-written-facts-no-denotation's construct, a tie of apart values, that entry too
    /// ([`TIE_OF_APART_VALUES`]): [`UndecidedForm::UnitLaw`] at kk:t100-ctor-unit and
    /// [`UndecidedForm::EquatedInjectionApart`] (a8's OVLTOP-4d ruling 2 (b), KCore's ruling of
    /// 2026-12-05). Empty where the written sentences and `entry`'s ruling give every apartness.
    pub apartness: &'static [&'static str],
    pub sentence: String,
    pub witness: String,
}

impl fmt::Display for FalseSentence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "{} ({}), false {}: no model ({}",
            self.sentence,
            self.form.name(),
            self.witness,
            self.entry
        )?;
        for beside in self.entries().skip(1) {
            write!(formatter, ", with {beside}")?;
        }
        write!(formatter, ")")
    }
}

impl FalseSentence {
    /// The entries the answer names for this sentence: `entry`, then the entry whose convention
    /// supplies its no junk or apartness ([`UndecidedForm::convention`]), then those that supply
    /// its witness's apartness ([`Self::apartness`]), then its ingredient's
    /// ([`Self::ingredient`]), each where there is one and is named: kk:t400-ctor-functional, a
    /// value count's supplier, is recorded and not named ([`Self::value_count_recorded`]).
    pub fn entries(&self) -> impl Iterator<Item = &'static str> {
        std::iter::once(self.entry)
            .chain(self.form.convention())
            .chain(self.apartness.iter().copied())
            .chain(self.ingredient.filter(|_| !self.value_count_recorded()))
    }

    /// Whether this sentence's no model uses an element only kk:t400-ctor-functional's reader's
    /// test gives ([`Self::ingredient`]): its at-least part, which both of that entry's readings
    /// state, so the no model holds under each. The entry supplies only that value count, so it
    /// is recorded, not named (t836's naming line, 2026-12-05): the default end records its
    /// decided default `one-value` (registry row constructor-term-value-count), and the strict
    /// end is open on it, the entry being unsettled; a run that names a reading of the point
    /// takes the no model under it (the controls c5101-c5103's ends, T400UNNAME).
    #[must_use]
    pub fn value_count_recorded(&self) -> bool {
        self.ingredient == Some(VALUE_COUNT_ENTRY)
    }
}

/// The whole-text sentences of a theory: those krust decides false of every model, and those
/// it does not decide.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TextSentences {
    /// The sentences decided false, in form order.
    pub decided_false: Vec<FalseSentence>,
    /// The sentences found and not decided false, in form order.
    pub undecided: Vec<UndecidedSentence>,
    /// The collection sorts declared with no `unit{}()` key and no one symbol hooked with the
    /// unit hook, in the sorts' order ([`UnitKeyAbsent`]). No sentence: a declaration the routes
    /// do not run.
    pub unit_key_absent: Vec<UnitKeyAbsent>,
    /// The no-junk bounds that bear on a symbol only where the run meets an application of it
    /// ([`no_junk_bound_sentences`]'s demand route, (2)): found by [`Self::met_by`] once the run
    /// is done, never before.
    pub run_met: Vec<RunMet>,
    /// The no-junk coverages that bear on a symbol the run may compute only where the run meets
    /// an application of it it left unevaluated at a covered position ([`CoverageWatch`]): found
    /// by [`Self::coverage_met_in`] once the run is done, never before.
    pub coverage_met: Vec<CoverageWatch>,
    /// Whether any check read while computing this report stopped due to a host-dependent stack or
    /// hook stop (load discharge stack stops, critical-pair condition stack stops, or any host
    /// stack/hook stop observed during `read_sentences_with_cancel`): such a report may depend on
    /// the host's stack budget or hook runtime limits and must not be persisted to a disk memo.
    pub had_stack_stop: bool,
}

/// A no-junk coverage ([`UndecidedForm::NoJunkCoverage`],
/// [`UndecidedForm::NoJunkCoverageByConstructors`]) at symbols of the confined sort `D` that the
/// run may compute: a function with equation axioms, a hooked symbol, or one rewritten or expanded
/// at its application (k-rust-a8, NJCOV-2 (1)). Found lazily, by the demand route of NJONE-9 (2)
/// ([`RunMet`]): where a state the run reached (its end, or a leaf) holds an application of such a
/// symbol at a position the patterns cover, the run left it unevaluated there, and matched the
/// covering patterns against it as written, neither matching nor refuting a generator's form; the
/// no junk makes it one, so the answer is given as if it could be junk, the same wrong value the
/// static form refuses ([`no_junk_coverage_sentences`]). Where the run computes every such
/// application, or never reaches one at a covered position, nothing is found.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoverageWatch {
    /// The form found: the confinement's ground.
    pub form: UndecidedForm,
    /// What states the no junk.
    pub confinement: String,
    /// The covered positions: the patterns' kind, the path from the covering pattern's head
    /// down (each step a symbol and the argument taken), and the symbols the patterns write at
    /// the position, matched as written there.
    pub covers: Vec<WatchedCover>,
    /// The symbols at `D` watched, by their KORE names.
    pub symbols: BTreeSet<String>,
    /// Where set, the watch is of the terms the run holds at every confinement's positions
    /// instead ([`CoverageTerms`], k-rust-a8's ruling 2 of 2026-12-05), and the fields above are
    /// empty: the sentence it finds carries its own form.
    pub terms: Option<std::sync::Arc<CoverageTerms>>,
    /// Where set, the watch is of the terms the run holds that an overload axiom's left side may
    /// meet instead ([`OverloadMeet`], lane OVLCOV), and the fields above are empty: no no-junk
    /// sentence, the sentence it finds carries its own form.
    pub overload: Option<std::sync::Arc<OverloadMeet>>,
}

/// A covered position of a [`CoverageWatch`]: the patterns' kind, the path from the covering
/// pattern's head down (each step a symbol and the argument taken), and the symbols the patterns
/// write at the position.
pub type WatchedCover = (&'static str, Vec<(Symbol, usize)>, BTreeSet<String>);

/// An item of [`CoverageWatch::met_in`]'s walk: a node with the step that reaches it, or (`None`)
/// the end of a step's subtree.
type WatchItem<'p> = Option<(&'p Pattern, Option<(&'p Symbol, usize)>)>;

impl CoverageWatch {
    /// The sentence found where one of `states` holds an application of a watched symbol at a
    /// covered position not written with that symbol; `None` elsewhere. The connectives of a
    /// state (its constraints' `\equals`, `\and`, ..) are passed through, so an application under
    /// one is read at the position of the nearest application above it: more is met, never less.
    #[must_use]
    pub fn met_in<'p>(
        &self,
        states: impl IntoIterator<Item = &'p Pattern>,
    ) -> Option<UndecidedSentence> {
        if let Some(terms) = &self.terms {
            return terms.met_in(states);
        }
        if let Some(overload) = &self.overload {
            return overload.met_in(states);
        }
        // The work: a node with the step that reaches it, or the end of a step's subtree.
        let mut work: Vec<WatchItem<'_>> = states
            .into_iter()
            .map(|state| Some((state, None)))
            .collect();
        let mut chain: Vec<(&Symbol, usize)> = Vec::new();
        while let Some(item) = work.pop() {
            let Some((node, step)) = item else {
                chain.pop();
                continue;
            };
            if let Some(step) = step {
                chain.push(step);
                work.push(None);
            }
            let Pattern::Application { symbol, arguments } = node else {
                work.extend(
                    k_rust_kore::kore::walk::children(node)
                        .into_iter()
                        .map(|child| Some((child, None))),
                );
                continue;
            };
            if self.symbols.contains(&symbol.name) {
                let at = self.covers.iter().find(|(_, path, written)| {
                    !written.contains(&symbol.name)
                        && chain.len() >= path.len()
                        && chain[chain.len() - path.len()..].iter().zip(path).all(
                            |((context, position), (covered, at))| {
                                *context == covered && position == at
                            },
                        )
                });
                if let Some((cover, path, _)) = at {
                    let position = path
                        .iter()
                        .rev()
                        .map(|(context, position)| {
                            format!("the argument {position} of {}", context.name)
                        })
                        .collect::<Vec<_>>()
                        .join(" within ");
                    return Some(UndecidedSentence {
                        form: self.form,
                        sentence: format!(
                            "{}, beside {}, whose application the run reached unevaluated at \
                             {position}, where {cover} cover every generator",
                            self.confinement, symbol.name
                        ),
                    });
                }
            }
            work.extend(
                arguments
                    .iter()
                    .enumerate()
                    .map(|(position, argument)| Some((argument, Some((symbol, position))))),
            );
        }
        None
    }

    /// The symbols, by their KORE names, an application of which in a state the run visits has
    /// [`state_watch`] read that state against the watches (NJCOV-3): a no-junk watch's
    /// [`Self::symbols`], and an [`OverloadMeet`]'s greater productions (lane OVLCOV: a step
    /// missed mid-run is the same hole as at a final). One feed of visited states serves both.
    #[must_use]
    pub fn state_symbols(&self) -> BTreeSet<String> {
        self.symbols
            .iter()
            .cloned()
            .chain(
                self.overload
                    .iter()
                    .flat_map(|overload| &overload.axioms)
                    .map(|axiom| axiom.greater.name.clone()),
            )
            .collect()
    }
}

/// An overload axiom `g(W1, .., Wn) = l(K..)` ([`OverloadMeet`]) as written: the greater
/// production `g` at its sort arguments, the lesser production's name, and the left side's
/// arguments, each a variable or a `sortInjection{}()` symbol's application to a variable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OverloadLeft {
    pub greater: Symbol,
    pub lesser: String,
    pub arguments: Vec<Pattern>,
}

/// The overload axioms of a text that declares several `sortInjection{}()` symbols, each beside
/// a rewrite rule whose left side applies its lesser production (lane OVLCOV, k-rust-a8's ruling
/// of 2026-12-05).
///
/// An overload axiom is a written equation and holds as written (kk:t401-inj-ctor-distinct
/// [ruling.kore] (4)): `g(K0, inj(K1)) = l(K0, K1)` states that each element of its left side is
/// the lesser production's element, so wherever the left side may meet a term the run holds,
/// that term may be the lesser's element, and a rule written on the lesser may apply to it.
/// Where the text declares one injection symbol, the run's own step reads the axiom: it lifts the
/// rule's lesser to the greater through the axiom (`inj` alone; `matching::resolve_overloads`)
/// and compares the injections, and kk:t401-inj-ctor-distinct parts a constructor from them.
/// Where it declares several, which of them share elements is unstated
/// (kk:t841-several-sort-injections (3)) and t401's convention adds no sentence (its [ruling]
/// (4)), so a term holding at a position the axiom writes `J(K)` an application of another
/// injection, or of `J` at other sorts, or of an injection the run's lift does not write (any but
/// `inj`), may be the lesser's element while the step reads it as apart. So may a term holding
/// there an application of a symbol that is neither an injection nor a function (a constructor,
/// an `anywhere` head; lane OVLALIGN): which `sortInjection{}()` symbol t401's convention parts a
/// constructor from is unstated beside several (kk:t841-several-sort-injections (4)), so it parts
/// none, and no written sentence the watch reads parts that application from `J(K)`, which
/// denotes, at some `K`, any element of `J`'s image: the two may share an element. Whether no rule
/// applies there is then not decided: found as [`UndecidedForm::OverloadAxiomMeetUndecided`],
/// refused in both modes. At every state the run visits, not only its finals ([`state_watch`],
/// through [`CoverageWatch::state_symbols`]).
///
/// Not found where the run's step decides the meeting itself: `inj` at the axiom's own sorts (a
/// decided meeting the step's lift applies), a variable or a function's application (which the
/// step leaves to its conditions). An axiom whose left side writes another shape is not watched.
/// A written sentence parting a constructor from `J(K)` (`\not(\and(c(..), J{S, T}(X)))`) is not
/// read: such a meeting is found undecided, which refuses where the text may decide it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OverloadMeet {
    pub axioms: Vec<OverloadLeft>,
    /// The symbols declared `sortInjection{}()`, two or more.
    pub injections: BTreeSet<String>,
    /// The symbols declared `function{}()`, whose applications the run's step leaves to its
    /// conditions; every other application at an injection's position may meet it.
    pub functions: BTreeSet<String>,
}

/// The injection symbol whose application the run's step reads as an injection term
/// (`k_rust_backend`'s internalization).
const RUN_INJECTION: &str = "inj";

impl OverloadMeet {
    /// The sentence found where one of `states` holds an application of an axiom's greater
    /// production its left side may meet, at a position the step does not decide ([`Self`]);
    /// `None` elsewhere. The connectives of a state are passed through.
    fn met_in<'p>(
        &self,
        states: impl IntoIterator<Item = &'p Pattern>,
    ) -> Option<UndecidedSentence> {
        let mut work: Vec<&Pattern> = states.into_iter().collect();
        while let Some(node) = work.pop() {
            work.extend(k_rust_kore::kore::walk::children(node));
            let Pattern::Application { symbol, arguments } = node else {
                continue;
            };
            for axiom in &self.axioms {
                if !symbol_instance(&axiom.greater, symbol)
                    || axiom.arguments.len() != arguments.len()
                {
                    continue;
                }
                if let Some(position) = self.undecided_meeting(axiom, arguments) {
                    let printer = Printer::compact();
                    let held = match &arguments[position] {
                        Pattern::Application { symbol, .. }
                            if self.injections.contains(&symbol.name) =>
                        {
                            "an injection's application that may share an element with the \
                             axiom's (kk:t841 (3))"
                        }
                        _ => {
                            "an application of neither an injection nor a function, which no \
                             sentence parts from the axiom's injection (kk:t841 (4))"
                        }
                    };
                    return Some(UndecidedSentence {
                        form: UndecidedForm::OverloadAxiomMeetUndecided,
                        sentence: format!(
                            "the overload axiom {}({}) = {}(..) may meet {}, which the run \
                             reached: at its argument {position} {held}, so the term may be {}'s \
                             element and a rule on it may apply",
                            axiom.greater.name,
                            axiom
                                .arguments
                                .iter()
                                .map(|argument| printer.print_pattern(argument))
                                .collect::<Vec<_>>()
                                .join(", "),
                            axiom.lesser,
                            printer.print_pattern(node),
                            axiom.lesser,
                        ),
                    });
                }
            }
        }
        None
    }

    /// The position at which `axiom`'s left side may meet the greater production's application
    /// to `held` and the run's step does not decide the meeting, where at every other position
    /// it may meet too; `None` where the step decides some position (a variable, a connective or
    /// a function's application held there), or every one. No position is decided not to meet:
    /// beside several `sortInjection{}()` symbols nothing the watch reads parts an application
    /// from an injection's ([`OverloadMeet`]).
    fn undecided_meeting(&self, axiom: &OverloadLeft, held: &[Pattern]) -> Option<usize> {
        let mut undecided = None;
        for (position, (written, held)) in axiom.arguments.iter().zip(held).enumerate() {
            let Pattern::Application {
                symbol: written, ..
            } = written
            else {
                // A variable meets every term.
                continue;
            };
            let Pattern::Application { symbol: held, .. } = held else {
                // A variable, or a connective: the step's own matching decides it.
                return None;
            };
            if self.functions.contains(&held.name) {
                // A function's application the step leaves to its conditions.
                return None;
            }
            // Another injection's application, or `J`'s at other sorts, may share an element
            // with `J(K)` (kk:t841 (3)); a constructor's or another non-function's may too, since
            // nothing the watch reads parts it from an injection beside several (kk:t841 (4)).
            // Only `inj` at the axiom's own sorts is a meeting the step's lift decides.
            if !(written.name == RUN_INJECTION && written == held) {
                undecided.get_or_insert(position);
            }
        }
        undecided
    }
}

/// The watch of [`OverloadMeet`] over the text `modules`, where it declares several
/// `sortInjection{}()` symbols and some overload axiom's lesser production is applied in a
/// rewrite rule's left side; none elsewhere.
fn overload_meet_watch(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> Option<CoverageWatch> {
    let injections: BTreeSet<String> = declarations
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
        .map(|(name, _)| (*name).to_owned())
        .collect();
    if injections.len() < 2 {
        return None;
    }
    let theory = || {
        modules
            .iter()
            .flat_map(|module| &module.sentences)
            .filter(|sentence| errata::matching_in(errata_declarations, sentence).is_none())
    };
    // The heads every rewrite rule's left side applies.
    let mut rule_heads: BTreeSet<&str> = BTreeSet::new();
    for sentence in theory() {
        let Sentence::Axiom { pattern, .. } = sentence else {
            continue;
        };
        let mut work = vec![pattern.as_ref()];
        while let Some(node) = work.pop() {
            if let Pattern::Rewrites { left, .. } = node {
                rule_heads.extend(applied_symbols(left));
            } else {
                work.extend(k_rust_kore::kore::walk::children(node));
            }
        }
    }
    let mut axioms = Vec::new();
    for sentence in theory() {
        let Sentence::Axiom {
            pattern,
            attributes,
            ..
        } = sentence
        else {
            continue;
        };
        let Some(Pattern::Application {
            arguments: named, ..
        }) = attribute(attributes, "symbol-overload").or_else(|| attribute(attributes, "overload"))
        else {
            continue;
        };
        let [_, Pattern::Application { symbol: lesser, .. }] = named.as_slice() else {
            continue;
        };
        let Some((Pattern::Application { symbol, arguments }, _)) = equation_sides(pattern) else {
            continue;
        };
        let written = |argument: &Pattern| match argument {
            Pattern::Variable(_) => true,
            Pattern::Application { symbol, arguments } => {
                injections.contains(&symbol.name)
                    && matches!(arguments.as_slice(), [Pattern::Variable(_)])
            }
            _ => false,
        };
        if rule_heads.contains(lesser.name.as_str())
            && arguments.iter().all(written)
            && arguments
                .iter()
                .any(|argument| !matches!(argument, Pattern::Variable(_)))
        {
            axioms.push(OverloadLeft {
                greater: symbol.clone(),
                lesser: lesser.name.clone(),
                arguments: arguments.clone(),
            });
        }
    }
    let functions = declarations
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "function"))
        .map(|(name, _)| (*name).to_owned())
        .collect();
    (!axioms.is_empty()).then(|| CoverageWatch {
        form: UndecidedForm::OverloadAxiomMeetUndecided,
        confinement: String::new(),
        covers: Vec::new(),
        symbols: BTreeSet::new(),
        terms: None,
        overload: Some(std::sync::Arc::new(OverloadMeet {
            axioms,
            injections,
            functions,
        })),
    })
}

/// The first coverage a watch over a run's states found ([`state_watch`]): the index of its
/// watch among those watched, and the sentence found.
pub type WatchFound = std::rc::Rc<std::cell::RefCell<Option<(usize, UndecidedSentence)>>>;

/// A watch of every state a run visits against the coverages `watches` (NJCOV-3; a8's ruling of
/// 2026-12-05: the coverage is checked at every state the run visits, not only at its ends), for
/// `k_rust_backend::rewrite::state_watch::watching`, with the record of what it found.
///
/// A junk-suspect application met at an intermediate state is no generator a rule's pattern
/// matches as written, yet every model makes it one: a rule that would fire on that generator
/// does not fire on it, so the run may take a branch no model takes, and a covered end does not
/// repair that. So the first state that holds an application of a watched symbol at a covered
/// position ([`CoverageWatch::met_in`], over the state's term and its constraints' terms as KORE
/// patterns, a deferred definedness atom's excepted, [`coverage_reads`]) is recorded and ends its path; every state after it ends its path too, since the
/// run is refused whatever else it reaches. A state applying no watched symbol is passed by its
/// symbols alone, before anything is externalized.
///
/// The same feed reads an overload watch ([`OverloadMeet`], lane OVLCOV): a state applying an
/// axiom's greater production is read against the watches as one applying a no-junk watch's
/// symbol is ([`CoverageWatch::state_symbols`]), and the first term the axiom's left side may
/// meet undecided ends its path and refuses the run alike.
///
/// Known gaps (NJCOV-3): the watch sees a state only once its normalization settled it, so an
/// application at a covered position that arises and is consumed inside one normalization is
/// never seen. The kore-rpc server's `execute` (`rpc`) and the direct route, which calls the
/// facade's search inside its own watch, are watched (lane RPCWATCH pins the server: a coverage
/// met mid-run in default mode, where a strict run stops before it, and an overload meet in both
/// modes). So are the facade's own execute and search requests (`backend::Backend::execute_kore`,
/// `search_kore`, their path and pattern forms and their JSON forms, which the JavaScript hosts
/// call) over a session holding the text, which refuse where the watch finds a state (lane
/// FACADEWATCH, k-rust-a8's ruling (A) of 2026-12-05); a session holding no text (the fuzzer,
/// wasm's ordered route) reads nothing, and its responses say so (`Backend::checks_runs`). The
/// text's own refusal, read before any run, stays the host's there
/// (`backend::Backend::text_sentences`).
#[must_use]
pub fn state_watch(
    watches: Vec<CoverageWatch>,
) -> (k_rust_backend::rewrite::state_watch::StateWatch, WatchFound) {
    let symbols: BTreeSet<String> = watches
        .iter()
        .flat_map(CoverageWatch::state_symbols)
        .collect();
    let found: WatchFound = std::rc::Rc::default();
    let record = std::rc::Rc::clone(&found);
    let watch = move |state: &k_rust_backend::rewrite::Pattern| {
        if record.borrow().is_some() {
            return true;
        }
        // No watched symbol: no state applies, so none is walked.
        if symbols.is_empty() {
            return false;
        }
        let mut applies = false;
        let mut visit = |symbol: &k_rust_backend::term::Symbol| {
            applies = applies || symbols.contains(&*symbol.name);
        };
        state.term.visit_symbols(&mut visit);
        for predicate in state.constraints.iter().filter(|p| coverage_reads(p)) {
            predicate.visit_terms(&mut |term| term.visit_symbols(&mut visit));
        }
        if !applies {
            return false;
        }
        let mut externalized = vec![k_rust_backend::externalize::term(&state.term)];
        for predicate in state.constraints.iter().filter(|p| coverage_reads(p)) {
            predicate.visit_terms(&mut |term| {
                externalized.push(k_rust_backend::externalize::term(term));
            });
        }
        let met = watches
            .iter()
            .enumerate()
            .find_map(|(index, watch)| watch.met_in(&externalized).map(|found| (index, found)));
        let halts = met.is_some();
        *record.borrow_mut() = met;
        halts
    };
    (std::rc::Rc::new(watch), found)
}

/// Whether a coverage watch reads the terms of `predicate`, a constraint of a state the run reached
/// ([`state_watch`], `backend::execution::met_in`): every constraint but a deferred definedness
/// atom `Defined(t)` and its negation.
///
/// The coverage's hazard is a branch: an application left unevaluated at a covered position is
/// no generator a pattern matches as written, yet every model makes it one, so a rule or an
/// equation whose pattern would match that generator does not fire, and the run may go where no
/// model goes. A deferred atom (`k_rust_backend::deferred`) states only that the operand a short
/// circuit discarded is defined. No rule reads it. Deciding it proves it from the equations or
/// leaves it open, and a pattern that fails to match there proves nothing: matching does not
/// refute an unevaluated application, so no equation's `owise` branch is taken past it. So an
/// application inside its subject takes no branch, whatever a model makes of it. An atom left open
/// is the run's own undecided reading of the short circuit, which it reports as such. The state's
/// term and every other constraint (an `\equals` a rule's side condition left, a substitution)
/// stay read.
pub(crate) fn coverage_reads(predicate: &k_rust_backend::rule::Predicate) -> bool {
    use k_rust_backend::rule::Predicate;
    match predicate {
        Predicate::Defined(_) => false,
        Predicate::Not(negated) => !matches!(&**negated, Predicate::Defined(_)),
        _ => true,
    }
}

/// A no-junk bound that bears on `symbol` only where the run meets one of its applications
/// (KCore's demand route of 2026-12-05, its clause (2); [`no_junk_bound_sentences`]): the symbol is
/// no generator at a sort the bound confines, not determined, and no sentence and no start demands
/// a value of it, so its applications feed the bound only where a state the run reaches holds one
/// it left unevaluated, at an argument where nothing determines it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunMet {
    /// The symbol, by its KORE name.
    pub symbol: String,
    /// The bound's sentence, found where the run meets the symbol.
    pub found: UndecidedSentence,
}

/// A `LIST.List`, `SET.Set` or `MAP.Map` sort whose declaration names its element and
/// concatenation and carries no `unit{}()` key, and at which no one symbol carries the domain's
/// unit hook (none, or several), read from the loaded declarations and symbols
/// (`BackendDefinition::collection_sorts_without_a_unit`). Where one symbol carries the hook it is
/// the unit and the sort is not found: the key states nothing (kk:t794-collection-sort-keys).
/// Here the text is valid and loads, the sort with no collection, and krust answers no run over
/// it, naming [`crate::direct_answer::tickets::COLLECTION_UNIT`] (k-rust-a8's rulings A(i) and
/// CLIREDS-9 of 2026-12-04). Not a sentence that could leave the text no model.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitKeyAbsent {
    /// The collection sort, by its KORE name.
    pub sort: String,
    /// The domain's unit hook, as `LIST.unit`.
    pub hook: String,
    /// The symbols at the sort hooked `hook`: none, or more than one.
    pub hooked: Vec<String>,
}

impl fmt::Display for UnitKeyAbsent {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "the collection sort {} names its element and concatenation and no unit{{}}(), and ",
            self.sort
        )?;
        if self.hooked.is_empty() {
            write!(formatter, "no symbol at it is hooked {}", self.hook)
        } else {
            write!(
                formatter,
                "{} symbols at it are hooked {} ({}), so none is its one unit",
                self.hooked.len(),
                self.hook,
                self.hooked.join(", ")
            )
        }
    }
}

impl TextSentences {
    /// The entries the sentences decided false leave the text no model by, each with the entries
    /// named beside it where it names some ([`FalseSentence::entries`]): empty where none is.
    #[must_use]
    pub fn no_model_entries(&self) -> BTreeSet<&'static str> {
        self.decided_false
            .iter()
            .flat_map(FalseSentence::entries)
            .collect()
    }

    /// These sentences without those whose no model records kk:t400-ctor-functional's value
    /// count ([`FalseSentence::value_count_recorded`]): what a strict run naming no reading of
    /// constructor-term-value-count takes, its end being open on that entry at those.
    #[must_use]
    pub fn without_value_count(&self) -> Vec<FalseSentence> {
        self.decided_false
            .iter()
            .filter(|sentence| !sentence.value_count_recorded())
            .cloned()
            .collect()
    }

    /// These sentences once the run is done, where the states it reached apply the symbols `met`
    /// holds of: each bound that bears on such a symbol only where the run meets it
    /// ([`Self::run_met`]) is found, in form order, beside those found before the run.
    #[must_use]
    pub fn met_by(mut self, met: impl Fn(&str) -> bool) -> Self {
        let found: Vec<UndecidedSentence> = self
            .run_met
            .iter()
            .filter(|watched| met(&watched.symbol))
            .map(|watched| watched.found.clone())
            .collect();
        if !found.is_empty() {
            self.undecided.extend(found);
            sort_found(&mut self.undecided);
            self.undecided.dedup();
        }
        self
    }

    /// These sentences once the run reached `states`: each coverage the run meets
    /// ([`Self::coverage_met`], [`CoverageWatch::met_in`]) is found, in form order, beside those
    /// found before the run.
    #[must_use]
    pub fn coverage_met_in(mut self, states: &[&Pattern]) -> Self {
        let found: Vec<UndecidedSentence> = self
            .coverage_met
            .iter()
            .filter_map(|watch| watch.met_in(states.iter().copied()))
            .collect();
        if !found.is_empty() {
            self.undecided.extend(found);
            sort_found(&mut self.undecided);
            self.undecided.dedup();
        }
        self
    }

    /// These sentences with `found`, a coverage a watch over the run's states found
    /// ([`state_watch`]), in form order beside those found before.
    #[must_use]
    pub fn with_found(mut self, found: UndecidedSentence) -> Self {
        self.undecided.push(found);
        sort_found(&mut self.undecided);
        self.undecided.dedup();
        self
    }
}

/// The symbols the patterns `patterns` apply, for [`TextSentences::met_by`]: the states a run
/// reached, as the direct route reports them.
#[must_use]
pub fn applied_in<'p>(patterns: impl IntoIterator<Item = &'p Pattern>) -> BTreeSet<&'p str> {
    patterns.into_iter().flat_map(applied_symbols).collect()
}

/// The sentence of the text's own a run's contradicted claim `claim` decides false of every
/// model, where it is a ground record of an unconditional ceil axiom
/// ([`UndecidedForm::CeilAxiomRefuted`]); `None` for every other record.
///
/// The axiom carries no `simplification`, so it is no claim but a sentence of the theory, true in
/// every model (`k_rust_backend::path_facts::ContradictedCeilEquation::axiom`, the mark the
/// definedness gate gives it from the loaded rule). The record's `application` is an instance of
/// its left side, and the run reduced it to `\bottom` by an equation of the text or a hook, each
/// an axiom that holds in every model. A ground record is that reduction at a variable-free input
/// under no assumption, so the instance exists in every model and the two axioms disagree there:
/// no model holds both, and the text has none (kk:t217-simp-ens [ruling.kore]: read without the
/// attribute, the ceil sentence and the equations are axioms of one theory, with no common model
/// where they disagree). A non-ground record rests on the path's condition, which no fact shows
/// satisfiable, so it decides nothing of the text (`backend::execution::claim_answer`).
#[must_use]
pub fn refuted_ceil_axiom(
    claim: &k_rust_backend::path_facts::ContradictedClaim,
) -> Option<FalseSentence> {
    let ceil = claim
        .ceil_equation()
        .filter(|ceil| ceil.axiom && !ceil.withheld_claim && claim.ground)?;
    let head = match ceil.application.kind() {
        TermKind::Application { symbol, .. } => format!(" at {}", symbol.name),
        _ => String::new(),
    };
    let label = ceil
        .label
        .as_deref()
        .map(|label| format!(" ({label})"))
        .unwrap_or_default();
    let print =
        |term: &Term| Printer::compact().print_pattern(&k_rust_backend::externalize::term(term));
    let observed = match (&claim.rule, claim.observed_in) {
        (_, k_rust_backend::path_facts::ObservedIn::Load) => {
            ", observed when the definition was loaded".to_owned()
        }
        (Some(rule), k_rust_backend::path_facts::ObservedIn::Run) => format!(
            ", observed by rule {}",
            rule.label.as_deref().unwrap_or(&rule.unique_id)
        ),
        (None, k_rust_backend::path_facts::ObservedIn::Run) => String::new(),
    };
    Some(FalseSentence {
        form: UndecidedForm::CeilAxiomRefuted,
        entry: crate::direct_answer::CEIL_AXIOM_REFUTED,
        ingredient: None,
        apartness: &[],
        sentence: format!("the ceil axiom {}{label}{head}", ceil.rule_id),
        witness: format!(
            "at {}, which the text's equations and hooks reduce to bottom (undefined at {}){observed}",
            print(&ceil.application),
            print(&ceil.undefined_term)
        ),
    })
}

/// Every sentence of the theory of `module` in `definition`, as `loaded` reads it, that could
/// leave the text no model and that krust does not show true (module documentation), in form
/// order: the detector. A sentence found here may still be one [`read_sentences`] decides false,
/// which the routes that answer read apart (`backend::execution::TextAnswer`); this list measures
/// the forms found.
#[must_use]
pub fn undecided_sentences(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
) -> Vec<UndecidedSentence> {
    let mut sentences = read_sentences(definition, module, loaded);
    let mut found: Vec<UndecidedSentence> = sentences
        .decided_false
        .drain(..)
        .map(|sentence| UndecidedSentence {
            form: sentence.form,
            sentence: sentence.sentence,
        })
        .collect();
    found.append(&mut sentences.undecided);
    sort_found(&mut found);
    found
}

/// The sentences of the theory of `module` in `definition`, as `loaded` reads it, that could
/// leave the text no model and that krust does not show true, split into those it decides false
/// of every model and the others (module documentation). No start is read: a route that runs from
/// a start reads it with [`read_sentences_from`].
#[must_use]
pub fn read_sentences(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
) -> TextSentences {
    read_sentences_from(definition, module, loaded, None)
}

/// [`read_sentences`], where a run starts from `start`: the start states that its pattern denotes
/// the run's first state, so a symbol it applies is applied as an axiom applies it, and where the
/// symbol is no generator at a finitely confined sort, the no-junk bound bears on it as on one a
/// sentence applies ([`no_junk_bound_sentences`]).
#[must_use]
pub fn read_sentences_from(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
    start: Option<&Pattern>,
) -> TextSentences {
    read_sentences_with_cancel(definition, module, loaded, start, false)
        .expect("reading without cancellation is not cancellable")
}

/// The watch data a backend's execute/search requests need for one module: the static coverage
/// and overload watches, the static run-met bounds (before removing symbols applied by a
/// request's start), and the unfree-generator open-point status (`UndecidedForm::NoJunkUnfree`),
/// built from only the three watch-producing passes (`no_junk_coverage_sentences`,
/// `overload_meet_watch`, `no_junk_bound_sentences`).
pub(crate) struct CompiledRunWatch {
    coverage_met: Vec<CoverageWatch>,
    static_run_met: Vec<RunMet>,
    static_unfree: Option<UndecidedSentence>,
    start_unfree: Vec<(String, UndecidedSentence)>,
}

impl CompiledRunWatch {
    pub(crate) fn build(
        definition: &Definition,
        module: &str,
        loaded: &BackendDefinition,
    ) -> Result<Self, k_rust_backend::stop::StopCause> {
        check_text_cancel()?;
        let modules = closure(definition, module);
        let declarations = declarations(&modules);
        let errata_declarations = errata::Declarations::indexed(definition);
        let shared = SharedText::build(definition, &errata_declarations, &modules, &declarations);
        check_text_cancel()?;
        let (_, mut coverage_met) =
            no_junk_coverage_sentences(&errata_declarations, &modules, &declarations, &shared);
        coverage_met.extend(overload_meet_watch(
            &errata_declarations,
            &modules,
            &declarations,
        ));
        check_text_cancel()?;
        let mut start_unfree = Vec::new();
        let (bounds, static_run_met) = no_junk_bound_sentences_inner(
            &errata_declarations,
            loaded,
            &modules,
            &declarations,
            &shared,
            None,
            Some(&mut start_unfree),
        );
        let static_unfree = bounds
            .into_iter()
            .find(|sentence| sentence.form == UndecidedForm::NoJunkUnfree);
        if static_unfree.is_some() {
            start_unfree.clear();
        }
        check_text_cancel()?;
        Ok(Self {
            coverage_met,
            static_run_met,
            static_unfree,
            start_unfree,
        })
    }

    /// Specialize this module's static run watch to a request starting from `start` in
    /// O(|start| + |static_run_met|).
    pub(crate) fn for_start(&self, start: &Pattern) -> TextSentences {
        let started = applied_symbols(start);
        let mut undecided = Vec::new();
        if let Some(unfree) = &self.static_unfree {
            undecided.push(unfree.clone());
        } else if let Some((_, unfree)) = self
            .start_unfree
            .iter()
            .find(|(symbol, _)| started.contains(symbol.as_str()))
        {
            undecided.push(unfree.clone());
        }
        let run_met = self
            .static_run_met
            .iter()
            .filter(|entry| !started.contains(entry.symbol.as_str()))
            .cloned()
            .collect();
        TextSentences {
            coverage_met: self.coverage_met.clone(),
            run_met,
            undecided,
            ..TextSentences::default()
        }
    }
}

/// Completed per-module compiled run watches within one backend (or shared across worker
/// backends loaded from the same immutable KORE definition).
/// The backend replaces this cache after a successful change to its source text.
#[derive(Default)]
pub struct RunWatchCache(Mutex<BTreeMap<String, Arc<CompiledRunWatch>>>);

impl std::fmt::Debug for RunWatchCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RunWatchCache").finish_non_exhaustive()
    }
}

impl RunWatchCache {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn read(
        &self,
        module: &str,
        compute: impl FnOnce() -> Result<CompiledRunWatch, k_rust_backend::stop::StopCause>,
    ) -> Result<Arc<CompiledRunWatch>, k_rust_backend::stop::StopCause> {
        check_text_cancel()?;
        let cached = self
            .0
            .lock()
            .expect("run watch cache")
            .get(module)
            .cloned();
        if let Some(cached) = cached {
            return Ok(cached);
        }
        let computed = Arc::new(compute()?);
        check_text_cancel()?;
        Ok(self
            .0
            .lock()
            .expect("run watch cache")
            .entry(module.to_owned())
            .or_insert(computed)
            .clone())
    }
}

fn check_text_cancel() -> Result<(), k_rust_backend::stop::StopCause> {
    if k_rust_backend::stop::request_cancelled() {
        Err(k_rust_backend::stop::StopCause::Cancelled)
    } else {
        Ok(())
    }
}

/// Shared per-module indices built once and reused across the whole-text passes so the module
/// closure is scanned once per structure rather than rebuilt in each pass.
struct SharedText<'m> {
    theory: Vec<&'m Pattern>,
    existence_heads_monomorphic: BTreeSet<&'m str>,
    existence_heads_any: BTreeSet<&'m str>,
    apart_everywhere_pairs: BTreeSet<(&'m str, &'m str)>,
    apart_loosely_pairs: BTreeSet<(&'m str, &'m str)>,
    written_meets_pairs: BTreeSet<(&'m str, &'m str)>,
    equations: BTreeMap<&'m str, Vec<EquationAxiom<'m>>>,
    generators: BTreeSet<&'m str>,
    separators: Separators<'m>,
    tied_generators: Ties<'m>,
    defaults: Vec<DefaultNoJunk<'m>>,
    bearing_defaults: Vec<DefaultNoJunk<'m>>,
    declarations_by_result_sort: BTreeMap<&'m Sort, Vec<&'m str>>,
    variable_result_constructors: Vec<&'m str>,
}

fn canonical_pair<'a>(one: &'a str, other: &'a str) -> (&'a str, &'a str) {
    if one <= other {
        (one, other)
    } else {
        (other, one)
    }
}

fn apart_everywhere_pair(axiom: &Pattern) -> Option<(&str, &str)> {
    let Pattern::Not { argument, .. } = axiom else {
        return None;
    };
    let Pattern::And { arguments, .. } = argument.as_ref() else {
        return None;
    };
    let [first, second] = arguments.as_slice() else {
        return None;
    };
    let (
        Pattern::Application {
            symbol: first,
            arguments: first_arguments,
        },
        Pattern::Application {
            symbol: second,
            arguments: second_arguments,
        },
    ) = (first, second)
    else {
        return None;
    };
    let mut seen = BTreeSet::new();
    (first.sort_parameters.is_empty()
        && second.sort_parameters.is_empty()
        && distinct_variables(first_arguments, &mut seen)
        && distinct_variables(second_arguments, &mut seen))
    .then(|| canonical_pair(first.name.as_str(), second.name.as_str()))
}

fn apart_loosely_pair(axiom: &Pattern) -> Option<(&str, &str)> {
    let Pattern::Not { argument, .. } = axiom else {
        return None;
    };
    let Pattern::And { arguments, .. } = argument.as_ref() else {
        return None;
    };
    let [
        Pattern::Application { symbol: first, .. },
        Pattern::Application { symbol: second, .. },
    ] = arguments.as_slice()
    else {
        return None;
    };
    Some(canonical_pair(first.name.as_str(), second.name.as_str()))
}

fn written_meets_pair(axiom: &Pattern) -> Option<(&str, &str)> {
    let Pattern::Not { argument, .. } = axiom else {
        return None;
    };
    let Pattern::And { arguments, .. } = argument.as_ref() else {
        return None;
    };
    let mut first = None;
    let mut second = None;
    for argument in arguments {
        if let Pattern::Application { symbol, .. } = argument {
            if first.is_none() {
                first = Some(symbol.name.as_str());
            } else if second.is_none() {
                second = Some(symbol.name.as_str());
            } else {
                return None;
            }
        }
    }
    Some(canonical_pair(first?, second?))
}

impl<'m> SharedText<'m> {
    fn build(
        definition: &Definition,
        errata_declarations: &errata::Declarations<'_>,
        modules: &[&'m Module],
        declarations: &BTreeMap<&'m str, Declared<'m>>,
    ) -> Self {
        let mut theory = Vec::new();
        let mut existence_heads_monomorphic = BTreeSet::new();
        let mut existence_heads_any = BTreeSet::new();
        let mut apart_everywhere_pairs = BTreeSet::new();
        let mut apart_loosely_pairs = BTreeSet::new();
        let mut written_meets_pairs = BTreeSet::new();
        let mut written_no_junk_sorts: BTreeSet<&'m Sort> = BTreeSet::new();
        for module in modules {
            for sentence in &module.sentences {
                let Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } = sentence
                else {
                    continue;
                };
                if let Some(pair) = written_meets_pair(pattern) {
                    written_meets_pairs.insert(pair);
                }
                if errata::matching_in(errata_declarations, sentence).is_some() {
                    continue;
                }
                theory.push(pattern.as_ref());
                if let Some(head) = existence_head(pattern) {
                    existence_heads_any.insert(head.name.as_str());
                    if head.sort_parameters.is_empty() {
                        existence_heads_monomorphic.insert(head.name.as_str());
                    }
                }
                if let Some(pair) = apart_everywhere_pair(pattern) {
                    apart_everywhere_pairs.insert(pair);
                }
                if let Some(pair) = apart_loosely_pair(pattern) {
                    apart_loosely_pairs.insert(pair);
                }
                if let Some((sort, _)) = no_junk_heads(pattern, attributes) {
                    written_no_junk_sorts.insert(sort);
                }
            }
        }
        let equations = equation_axioms(errata_declarations, modules);
        let generators = generators(errata_declarations, modules);
        let separators = Separators::of(definition, errata_declarations, modules, declarations);
        let tied_generators = tied_generators_with(
            errata_declarations,
            modules,
            declarations,
            &generators,
            &equations,
            &separators,
        );
        let defaults = default_no_junks(errata_declarations, modules);
        let bearing_defaults = defaults
            .iter()
            .filter(|default| !written_no_junk_sorts.contains(&default.sort))
            .cloned()
            .collect();
        let mut declarations_by_result_sort: BTreeMap<&'m Sort, Vec<&'m str>> = BTreeMap::new();
        let mut variable_result_constructors = Vec::new();
        for (&name, declared) in declarations {
            declarations_by_result_sort
                .entry(declared.result_sort)
                .or_default()
                .push(name);
            if matches!(declared.result_sort, Sort::Variable(_))
                && has_attribute(declared.attributes, "constructor")
            {
                variable_result_constructors.push(name);
            }
        }
        Self {
            theory,
            existence_heads_monomorphic,
            existence_heads_any,
            apart_everywhere_pairs,
            apart_loosely_pairs,
            written_meets_pairs,
            equations,
            generators,
            separators,
            tied_generators,
            defaults,
            bearing_defaults,
            declarations_by_result_sort,
            variable_result_constructors,
        }
    }

    fn apart(&self) -> &Apart<'m> {
        &self.separators.apart
    }

    fn has_written_existence(&self, symbol: &str) -> bool {
        self.existence_heads_monomorphic.contains(symbol)
    }

    fn apart_everywhere(&self, one: &str, other: &str) -> bool {
        self.apart_everywhere_pairs
            .contains(&canonical_pair(one, other))
    }

    fn apart_loosely(&self, one: &str, other: &str) -> bool {
        self.apart_loosely_pairs
            .contains(&canonical_pair(one, other))
    }

    fn written_meets(&self, one: &str, other: &str) -> bool {
        self.written_meets_pairs
            .contains(&canonical_pair(one, other))
    }

    fn element_by(&self, name: &str, parametric: bool, selected: bool) -> Option<Option<&'static str>> {
        if self.has_written_existence(name) {
            Some(None)
        } else if selected && !parametric {
            Some(Some(VALUE_COUNT_ENTRY))
        } else {
            None
        }
    }

    fn written_one_element(&self, pattern: &Pattern) -> bool {
        match pattern {
            Pattern::Variable(variable) => variable.kind == VariableKind::Element,
            Pattern::Application { symbol, arguments } => {
                symbol.sort_parameters.is_empty()
                    && self.has_written_existence(&symbol.name)
                    && arguments
                        .iter()
                        .all(|argument| self.written_one_element(argument))
            }
            _ => false,
        }
    }

    fn declarations_at_sort(&self, sort: &Sort) -> &[&'m str] {
        self.declarations_by_result_sort
            .get(sort)
            .map_or(&[], Vec::as_slice)
    }
}

pub(crate) fn read_sentences_with_cancel(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
    start: Option<&Pattern>,
    cancellable: bool,
) -> Result<TextSentences, k_rust_backend::stop::StopCause> {
    let (result, observed_host_stop) = k_rust_backend::stop::observing_host_stops(|| {
        read_sentences_inner(definition, module, loaded, start, cancellable)
    });
    let mut sentences = result?;
    sentences.had_stack_stop |= observed_host_stop;
    Ok(sentences)
}

fn read_sentences_inner(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
    start: Option<&Pattern>,
    cancellable: bool,
) -> Result<TextSentences, k_rust_backend::stop::StopCause> {
    let checkpoint = || {
        if cancellable {
            check_text_cancel()
        } else {
            Ok(())
        }
    };
    checkpoint()?;
    let modules = closure(definition, module);
    let declarations = declarations(&modules);
    let laws = CollectionLaws::of(definition);
    let errata_declarations = errata::Declarations::indexed(definition);
    let shared = SharedText::build(definition, &errata_declarations, &modules, &declarations);
    checkpoint()?;
    let claims = claim_ids(loaded);
    let apart_every = apart_every_reading(loaded);
    let unread_unit = unit_law::unread_unit_laws(definition, module, &apart_every);
    let hooked_unread_unit = unit_law::hooked_unit_laws_unread(definition, module);
    checkpoint()?;
    let (merged_literals, written_class_apart) =
        finite_carrier::read_classes(&errata_declarations, loaded, &modules);
    checkpoint()?;
    let mut sentences = TextSentences {
        unit_key_absent: loaded
            .collection_sorts_without_a_unit()
            .into_iter()
            .map(|(sort, unresolved)| UnitKeyAbsent {
                sort: sort.to_string(),
                hook: unresolved.hook,
                hooked: unresolved.hooked.iter().map(ToString::to_string).collect(),
            })
            .collect(),
        ..TextSentences::default()
    };
    let (coverage, coverage_met) =
        no_junk_coverage_sentences(&errata_declarations, &modules, &declarations, &shared);
    sentences.coverage_met = coverage_met;
    sentences.coverage_met.extend(overload_meet_watch(
        &errata_declarations,
        &modules,
        &declarations,
    ));
    checkpoint()?;
    let cycles = value_cycle_sentences(&declarations, &shared, checkpoint)?;
    checkpoint()?;
    let mut batch: Vec<Found> = Vec::new();
    let (hook_found, hook_stack_stop) = hook_sentences(loaded, &declarations, &claims);
    sentences.had_stack_stop = hook_stack_stop
        || loaded.discharge_counts().stack_stops > 0
        || loaded.value_claims().counts().condition_stack_stops > 0;
    batch.extend(hook_found);
    checkpoint()?;
    batch.extend(algebraic_sentences(
        definition,
        &laws,
        &errata_declarations,
        loaded,
        &modules,
        &declarations,
        &claims,
    ));
    checkpoint()?;
    batch.extend(existence_sentences(loaded, &shared));
    checkpoint()?;
    batch.extend(hooked_existence_sentences(loaded, &shared));
    checkpoint()?;
    batch.extend(written_equality_sentences(
        &errata_declarations,
        &modules,
        &shared,
    ));
    batch.extend(equation_tie_sentences(&shared));
    batch.extend(unread_ceil_axioms(loaded));
    batch.extend(proper_domains_at_one_value_heads(loaded));
    batch.extend(convention_laws(
        loaded,
        &errata_declarations,
        &modules,
        &declarations,
    ));
    batch.extend(finite_carrier::finite_carrier_sentences(
        &errata_declarations,
        &modules,
    ));
    batch.extend(merged_literals);
    batch.extend(unit_law_unread(definition, module, unread_unit.as_ref()));
    batch.extend(hooked_unit_law_unread(&hooked_unread_unit));
    checkpoint()?;
    batch.extend(equated_argument_sentences(
        &errata_declarations,
        &modules,
        &declarations,
        &shared,
    ));
    batch.extend(coverage);
    batch.extend(non_left_linear_sentences(&shared));
    batch.extend(cycles);
    batch.extend(unread_constructor_axioms(
        &errata_declarations,
        &modules,
        &declarations,
        true,
    ));
    batch.extend(ensures_at_one_value_heads(loaded));
    checkpoint()?;
    for (found, verdict) in batch {
        match verdict {
            Some((entry, witness)) => sentences.decided_false.push(FalseSentence {
                form: found.form,
                entry,
                ingredient: None,
                apartness: &[],
                sentence: found.sentence,
                witness,
            }),
            None => sentences.undecided.push(found),
        }
    }
    // The no-junk form, whose verdict may name an ingredient's entry.
    for (found, verdict) in no_junk_sentences(
        loaded,
        &errata_declarations,
        &modules,
        &declarations,
        &shared,
    ) {
        match verdict {
            Some((witness, ingredient)) => sentences.decided_false.push(FalseSentence {
                form: found.form,
                entry: NO_JUNK_ENTRY,
                ingredient,
                apartness: &[],
                sentence: found.sentence,
                witness,
            }),
            None => sentences.undecided.push(found),
        }
    }
    sentences.undecided.extend(default_no_junk_apart_sentences(
        loaded,
        &modules,
        &declarations,
        &shared,
    ));
    sentences
        .undecided
        .extend(no_junk_unlisted_injection_sentences(
            &errata_declarations,
            &modules,
            &declarations,
        ));
    checkpoint()?;
    let (bounds, run_met) = no_junk_bound_sentences(
        &errata_declarations,
        loaded,
        &modules,
        &declarations,
        &shared,
        start,
    );
    sentences.undecided.extend(bounds);
    sentences.run_met = run_met;
    // A written no-junk sentence at a hookless sort with domain values (AUDIT396-2, G2): last,
    // so a text with another refusing sentence names that one as before.
    sentences.undecided.extend(no_junk_domain_value_sentences(
        &errata_declarations,
        &modules,
    ));
    checkpoint()?;
    // The forms found only where decided false, some naming an ingredient's entry.
    sentences.decided_false.extend(unit_law_sentences(
        definition,
        module,
        unread_unit.is_some(),
        !hooked_unread_unit.is_empty(),
    ));
    sentences.decided_false.extend(unit_law_variant_sentences(
        definition,
        module,
        loaded,
        !hooked_unread_unit.is_empty(),
    ));
    sentences.decided_false.extend(no_junk_injection_sentences(
        &errata_declarations,
        loaded,
        &modules,
        &declarations,
        &shared,
    ));
    sentences.decided_false.extend(equated_injection_sentences(
        loaded,
        &declarations,
        &shared,
    ));
    let (no_value, no_value_residue) =
        no_value_sentences(&errata_declarations, loaded, &modules, &declarations, &shared);
    sentences.decided_false.extend(no_value);
    sentences.undecided.extend(no_value_residue);
    sentences
        .decided_false
        .extend(written_injectivity_sentences(
            &errata_declarations,
            loaded,
            &modules,
            &shared,
            &claims,
        ));
    sentences.decided_false.extend(written_class_apart);
    sentences
        .decided_false
        .sort_by(|left, right| (left.form, &left.sentence).cmp(&(right.form, &right.sentence)));
    sentences.decided_false.dedup();
    // A sentence found by several pairs (a hook equation paired with each equation of the hook's
    // meaning) is decided false where one of them decides it.
    let decided: BTreeSet<(UndecidedForm, &str)> = sentences
        .decided_false
        .iter()
        .map(|sentence| (sentence.form, sentence.sentence.as_str()))
        .collect();
    sentences
        .undecided
        .retain(|found| !decided.contains(&(found.form, found.sentence.as_str())));
    sort_found(&mut sentences.undecided);
    checkpoint()?;
    Ok(sentences)
}

fn sort_found(found: &mut Vec<UndecidedSentence>) {
    found.sort_by(|left, right| (left.form, &left.sentence).cmp(&(right.form, &right.sentence)));
    found.dedup();
}

/// A sentence found, with the entry and the valuation by which krust decides it false of every
/// model, where it does.
type Found = (UndecidedSentence, Option<(&'static str, String)>);

/// The modules of the theory of `module`: it and every module it imports, transitively.
fn closure<'a>(definition: &'a Definition, module: &str) -> Vec<&'a Module> {
    let by_name: BTreeMap<&str, &Module> = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let mut reached = BTreeSet::new();
    let mut pending = vec![module];
    let mut found = Vec::new();
    while let Some(name) = pending.pop() {
        let Some(&module) = by_name.get(name) else {
            continue;
        };
        if !reached.insert(name) {
            continue;
        }
        found.push(module);
        pending.extend(
            module
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::Import { module, .. } => Some(module.as_str()),
                    _ => None,
                }),
        );
    }
    found
}

/// A symbol's written declaration, as the forms read it.
pub(crate) struct Declared<'a> {
    hooked: bool,
    parametric: bool,
    /// How many sort parameters the symbol is declared with.
    sort_parameters: usize,
    argument_sorts: &'a [Sort],
    result_sort: &'a Sort,
    attributes: &'a Attributes,
}

fn declarations<'a>(modules: &[&'a Module]) -> BTreeMap<&'a str, Declared<'a>> {
    modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked,
                symbol,
                argument_sorts,
                result_sort,
                attributes,
            } => Some((
                symbol.name.as_str(),
                Declared {
                    hooked: *hooked
                        || attributes.0.iter().any(|attribute| {
                            matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "hook")
                        }),
                    parametric: !symbol.sort_parameters.is_empty(),
                    sort_parameters: symbol.sort_parameters.len(),
                    argument_sorts,
                    result_sort,
                    attributes,
                },
            )),
            _ => None,
        })
        .collect()
}

fn has_attribute(attributes: &Attributes, key: &str) -> bool {
    attributes.0.iter().any(
        |attribute| matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == key),
    )
}

/// The form of an unjoined pair of the load's critical-pair check, of `reason`, where `hooked`
/// says it is a pair with a hook's written meaning and `ranked` that its equation is ranked
/// below another of its symbol; `None` for a pair that is no hook's sentence.
///
/// A budget's end shows nothing about the hook's values ([`UndecidedForm::HookJoinBudget`]):
/// not a load refusal and never decided false (k-rust-a8's ruling of 2026-12-03 on load
/// findings). Nor does a condition of the pair that the check neither refutes nor shows to hold
/// ([`UndecidedForm::HookConditionOpen`], a8's ruling of 2026-12-03 on CLIREDS-3's question 1).
/// Each still leaves the equation not shown to hold, so a run refuses at it as at any hook form
/// ([`UndecidedForm::refuses`]). A pair resting on a
/// reading the load does not take (`OpenLiteral`, `AxiomReading`) describes one equation and is
/// paired with no hook meaning, so it never reaches this with `hooked`, and is no hook form. An
/// uninhabited overlap is classed by why it does not join there.
pub fn unjoined_hook_form(
    reason: &UnjoinedReason,
    hooked: bool,
    ranked: bool,
) -> Option<UndecidedForm> {
    let inner = match reason {
        UnjoinedReason::UninhabitedSort { reason, .. } => reason.as_ref(),
        reason => reason,
    };
    Some(match inner {
        UnjoinedReason::JoinBudget if hooked => UndecidedForm::HookJoinBudget,
        UnjoinedReason::ConditionOpen if hooked => UndecidedForm::HookConditionOpen,
        _ if hooked && ranked => UndecidedForm::HookNotJoinedRanked,
        _ if hooked => UndecidedForm::HookNotJoined,
        _ if matches!(reason, UnjoinedReason::UnmodelledHook(_)) => UndecidedForm::HookUnmodelled,
        _ => return None,
    })
}

/// The hook form: executable equations at evaluated hooks that the critical-pair check, over
/// every candidate pair, does not show to agree with the hook's written meaning, and the
/// simplification and ceil equations at hooked symbols, which no check pairs.
fn hook_sentences(
    loaded: &BackendDefinition,
    declarations: &BTreeMap<&str, Declared<'_>>,
    claims: &BTreeSet<&str>,
) -> (Vec<Found>, bool) {
    let mut found = Vec::new();
    // The least priority number among the function equations of each symbol.
    let mut least_number = BTreeMap::<&str, u64>::new();
    for axiom in loaded.classified_axioms() {
        if let ClassifiedAxiom::Function {
            lhs, attributes, ..
        } = axiom
            && let Some(symbol) = root_symbol(lhs)
        {
            let least = least_number.entry(symbol).or_insert(attributes.priority);
            *least = (*least).min(attributes.priority);
        }
    }
    let value_claims: ValueClaims = loaded.hook_value_claims();
    let had_stack_stop = value_claims.counts().condition_stack_stops > 0;
    for pair in value_claims.unjoined() {
        let symbol = match pair.first.lhs.kind() {
            TermKind::Application { symbol, .. } => symbol.name.to_string(),
            _ => "?".to_owned(),
        };
        let ranked = least_number
            .get(symbol.as_str())
            .is_some_and(|least| *least < pair.first.attributes.priority);
        // Why the pair is not shown to join, past the sort an uninhabited overlap names.
        let Some(form) = unjoined_hook_form(&pair.reason, pair.hook.is_some(), ranked) else {
            continue;
        };
        let hook = match &pair.reason {
            UnjoinedReason::UnmodelledHook(hook) => hook.to_string(),
            _ => pair
                .hook
                .as_ref()
                .map(ToString::to_string)
                .unwrap_or_default(),
        };
        let verdict = (form == UndecidedForm::HookNotJoined)
            .then(|| hook_pair_false(loaded, pair))
            .flatten()
            .map(|witness| (HOOK_SENTENCE_ENTRY, witness));
        found.push((
            UndecidedSentence {
                form,
                sentence: format!(
                    "the equation {} at {symbol}, hooked {hook}",
                    axiom_name(&pair.first.attributes)
                ),
            },
            verdict,
        ));
    }
    for axiom in loaded.classified_axioms() {
        let (lhs, attributes, kind) = match axiom {
            ClassifiedAxiom::Simplification {
                lhs, attributes, ..
            } => (lhs, attributes, "simplification"),
            ClassifiedAxiom::Ceil {
                lhs, attributes, ..
            } => (lhs, attributes, "ceil"),
            ClassifiedAxiom::Rewrite { .. } | ClassifiedAxiom::Function { .. } => continue,
        };
        let Some(symbol) = root_symbol(lhs) else {
            continue;
        };
        if let Some(declared) = declarations.get(symbol).filter(|declared| declared.hooked) {
            // A simplification equation decided by the hooks' values (`never_paired`): true, it
            // adds nothing; false, the text has no model. A ceil equation is not decided.
            let verdict = match axiom {
                ClassifiedAxiom::Simplification {
                    sort_parameters,
                    requires,
                    rhs,
                    ..
                } => {
                    match never_paired::decide(
                        loaded,
                        claims,
                        sort_parameters,
                        requires,
                        lhs,
                        rhs,
                        attributes,
                    ) {
                        never_paired::NeverPaired::Holds => continue,
                        never_paired::NeverPaired::False(witness) => {
                            Some((HOOK_SENTENCE_ENTRY, witness))
                        }
                        never_paired::NeverPaired::Open => None,
                    }
                }
                _ => None,
            };
            // The head and its hook, so that a report counts these sentences by head.
            let hook = attribute_string(declared.attributes, "hook")
                .map(|hook| format!(", hooked {hook}"))
                .unwrap_or_default();
            found.push((
                UndecidedSentence {
                    form: UndecidedForm::HookNeverPaired,
                    sentence: format!(
                        "the {kind} equation {} at the hooked symbol {symbol}{hook}",
                        axiom_name(attributes)
                    ),
                },
                verdict,
            ));
        }
    }
    (found, had_stack_stop)
}

/// The ceil axioms no check reads ([`UndecidedForm::CeilAxiomUnread`]): the ceil equations of the
/// loaded theory with no `simplification` attribute that fail a clause of the claim check and the
/// definedness walk (`definedness::may_state_defined`, which `ceil_theory_instance` selects by),
/// each with the first clause it fails (`definedness::ceil_equation_unread`). The reason is that
/// clause negated on the rule as they read it, not on the written pattern. One with
/// `simplification` is a claim, which the definedness gate validates or withholds
/// (`definedness::ceil_claim_gate`), never a sentence of the theory the answer rests on unread.
/// Each is named by its unique id, its label where it has one apart from that id, and its head.
/// So is each ceil axiom the load keeps no rule of, its left side holding an injection at a pair
/// the text writes no subsort for (`BackendDefinition::unlicensed_ceil_axioms`), with the same
/// filter: the text states nothing of that injection (kk:t413-inj-no-subsort-pair [ruling] (2)),
/// so its application may denote any element of its target sort and the axiom constrains its head
/// there, unread. None is decided false.
fn unread_ceil_axioms(loaded: &BackendDefinition) -> Vec<Found> {
    let read_rules = loaded
        .ceil_theory()
        .values()
        .flat_map(BTreeMap::values)
        .flatten()
        .filter(|rule| !rule.attributes.simplification)
        .filter_map(|rule| unread_ceil_axiom(rule));
    let unlicensed = loaded
        .unlicensed_ceil_axioms()
        .iter()
        .filter(|axiom| !axiom.attributes.simplification)
        .map(|axiom| UndecidedSentence {
            form: UndecidedForm::CeilAxiomUnread(CeilEquationUnread::UnlicensedInjection),
            sentence: format!(
                "the ceil axiom {}{}{}, whose left side holds inj{{{}, {}}}, an injection at a pair the text writes no subsort for, which no check reads",
                axiom_name(&axiom.attributes),
                distinct_label(&axiom.attributes),
                axiom
                    .head
                    .as_ref()
                    .map(|head| format!(" at {head}"))
                    .unwrap_or_default(),
                axiom.source,
                axiom.target,
            ),
        });
    read_rules
        .chain(unlicensed)
        .map(|found| (found, None))
        .collect()
}

/// The ceil axioms that state a proper domain at a head of one value everywhere
/// ([`UndecidedForm::CeilDomainAtOneValueHead`]): a ceil equation `\ceil(f(Ī)) = D` of the loaded
/// theory with no `simplification` attribute, one the claim check and the definedness walk read
/// (`definedness::ceil_equation_unread` gives no clause; the others are
/// [`unread_ceil_axioms`]'), whose right side `D` is not `\top`, at a symbol `f` with exactly one
/// value at every argument (`SymbolAttributes::exactly_one_value`): `function{}()` beside
/// `total{}()` (kk:t465-total-with-function's at-least part), a written one-value sentence, or a
/// constructor (kk:t400-ctor-functional's at-least part, which its readings share), hooked or
/// not. A ceil equation at a hooked symbol is [`UndecidedForm::HookNeverPaired`]'s too, which
/// refuses nothing: without this form a run past a proper domain at a hooked total head gave
/// its finals in default mode, so ruling (b) applies there as well (a8's corrected ruling (2) of
/// 2026-12-05, OVLTOP-4d item 1), and both forms are found. Seen too: a
/// head whose one value rests on `functional{}()` alone
/// (`SymbolAttributes::one_value_rests_on_functional_axiom`). Under kk:t397's reading
/// `functional-axiom` that head has one value everywhere and the domain meets it as above; under
/// its other reading the head has no stated value count and the domain is read. Which reading
/// holds is not opened here: the sentence is refused in both modes, as at a total head (a8's
/// ruling (3) of 2026-12-05, OVLTOP-4d item 1; a strict opening at kk:t397 is later precision).
///
/// The sentence holds exactly where `\ceil(f(Ī))` and `D` denote one set: at an argument where
/// `D` fails, `f` has no value there. The head's fact gives `f` a value at every argument. So the
/// text has a model only where `D` holds at every argument in it, and where some argument lies
/// outside `D` (`\exists K. I = c(K)` beside another constructor of the sort), the written facts
/// leave `f`'s application there no allowed denotation (kk:t836-written-facts-no-denotation,
/// beside the entry of the head's fact). Whether `D` is `\top` in every model is not decided
/// here, so the sentence is refused in both modes rather than read only as where `f` is defined
/// (a8's ruling (b) of 2026-12-05, OVLTOP-4d item 1: the whole text must see a proper domain at
/// a total or one-value head, not only leave its overload family unclean). Beside a head of at
/// most one value (`function{}()` alone) a proper `D` states only where it has a value, and is
/// read.
fn proper_domains_at_one_value_heads(loaded: &BackendDefinition) -> Vec<Found> {
    loaded
        .ceil_theory()
        .values()
        .flat_map(BTreeMap::values)
        .flatten()
        .filter(|rule| !rule.attributes.simplification && ceil_equation_unread(rule).is_none())
        .filter_map(|rule| {
            let TermKind::Application { symbol, .. } = rule.lhs.kind() else {
                return None;
            };
            let declared = loaded.symbols().get(&symbol.name)?;
            let proper = match &rule.rhs {
                RuleRhs::Top => false,
                RuleRhs::Predicates(predicates) => predicates
                    .iter()
                    .any(|predicate| *predicate != Predicate::True),
                // `\ceil(c(..)) = \bottom` at a head no function is
                // [`UndecidedForm::WrittenNoValueUnread`]'s, refused there.
                RuleRhs::Bottom => declared.attributes.is_computed(),
                _ => true,
            };
            // At a hooked symbol too: [`UndecidedForm::HookNeverPaired`] finds the same equation
            // and only measures it (a8's NMREFUSE (3)), which leaves the run's answer standing
            // (a8's corrected ruling (2) of 2026-12-05).
            if !proper
                || !(declared.attributes.exactly_one_value()
                    || declared.attributes.one_value_rests_on_functional_axiom())
            {
                return None;
            }
            Some((
                UndecidedSentence {
                    form: UndecidedForm::CeilDomainAtOneValueHead,
                    sentence: format!(
                        "the ceil axiom {}{} at {}, whose right side is no \\top beside {}'s one value at every argument, which no check meets",
                        axiom_name(&rule.attributes),
                        distinct_label(&rule.attributes),
                        symbol.name,
                        symbol.name,
                    ),
                },
                None,
            ))
        })
        .collect()
}

/// The function equations whose asserted `ensures` is not decided beside a head of one value at
/// every argument ([`UndecidedForm::EnsuresAtOneValueHead`]): an equation of the loaded function
/// theory with no `simplification` attribute, at a symbol `f` with exactly one value at every
/// argument of the left side's instance (`SymbolAttributes::exactly_one_value_at`) or whose one
/// value rests on `functional{}()` alone
/// (`SymbolAttributes::one_value_rests_on_functional_axiom`), one of whose `ensures` atoms is
/// neither `\top` nor an atom of its `requires`.
///
/// The equation states, wherever it applies, that `f`'s application is its right side and that
/// its `ensures` holds: where the `ensures` fails, the application denotes nothing there. The
/// head's fact gives the application a value at every argument, so the text has a model only
/// where the `ensures` holds wherever the equation applies, which a run decides only at the
/// applications it meets, and the whole text must judge whether or not a run meets `f`. An
/// `ensures` each of whose atoms is `\top` or one of the `requires`' atoms holds wherever the
/// equation applies, and states nothing more. Any other is not decided here, so the sentence is
/// refused in both modes (k-rust-a8's ruling of 2026-12-05, KCore agreeing; lane INJVAL). Under
/// kk:t397's other reading a head declared `functional{}()` alone has at most one value, and the
/// ensures states only where it has one; which reading holds is not opened here, as at
/// [`proper_domains_at_one_value_heads`]. Each axiom is named once, whatever alternatives the
/// load builds from it.
fn ensures_at_one_value_heads(loaded: &BackendDefinition) -> Vec<Found> {
    fn atoms<'p>(predicate: &'p Predicate, output: &mut Vec<&'p Predicate>) {
        match predicate {
            Predicate::And(members) => {
                for member in members.iter() {
                    atoms(member, output);
                }
            }
            _ => output.push(predicate),
        }
    }
    loaded
        .function_theory()
        .values()
        .flat_map(BTreeMap::values)
        .flatten()
        .filter(|rule| !rule.attributes.simplification)
        .filter_map(|rule| {
            let TermKind::Application {
                symbol,
                sort_arguments,
                ..
            } = rule.lhs.kind()
            else {
                return None;
            };
            let declared = loaded.symbols().get(&symbol.name)?;
            if !(declared.attributes.exactly_one_value_at(sort_arguments)
                || declared.attributes.one_value_rests_on_functional_axiom())
            {
                return None;
            }
            let mut required = Vec::new();
            for predicate in rule.requires.iter() {
                atoms(predicate, &mut required);
            }
            let mut ensured = Vec::new();
            for predicate in rule.ensures.iter() {
                atoms(predicate, &mut ensured);
            }
            if ensured
                .iter()
                .all(|atom| **atom == Predicate::True || required.contains(atom))
            {
                return None;
            }
            Some((
                UndecidedSentence {
                    form: UndecidedForm::EnsuresAtOneValueHead,
                    sentence: format!(
                        "the equation {}{} at {}, whose ensures is not decided beside {}'s one value at every argument, which states it wherever the equation applies",
                        axiom_name(&rule.attributes),
                        distinct_label(&rule.attributes),
                        symbol.name,
                        symbol.name,
                    ),
                },
                None,
            ))
        })
        .collect()
}

/// The label of the axiom `attributes` name, written ` labelled L`, where it has one apart from
/// its unique id; empty otherwise.
fn distinct_label(attributes: &RuleAttributes) -> String {
    attributes
        .label
        .as_ref()
        .filter(|label| **label != attributes.unique_id)
        .map(|label| format!(" labelled {label}"))
        .unwrap_or_default()
}

/// The [`UndecidedForm::CeilAxiomUnread`] sentence of `rule`, a loaded ceil equation, where the
/// claim check and the definedness walk do not read it: its form carries the first clause it
/// fails (`definedness::ceil_equation_unread`), and its text names the axiom (unique id, label
/// where it has one apart from that id, head) and that clause. `None` where they read it. Whether
/// it carries `simplification`, which makes it a claim and no sentence of the theory, is the
/// caller's to judge.
#[must_use]
pub fn unread_ceil_axiom(rule: &RewriteRule) -> Option<UndecidedSentence> {
    let reason = ceil_equation_unread(rule)?;
    let label = distinct_label(&rule.attributes);
    let symbol = match rule.lhs.kind() {
        TermKind::Application { symbol, .. } => format!(" at {}", symbol.name),
        _ => String::new(),
    };
    let why = match reason {
        CeilEquationUnread::Conditional => "whose requires no check reads".to_owned(),
        CeilEquationUnread::UnboundResultVariables => format!(
            "whose right side holds {}, which its left side does not bind and no check reads",
            rule.computed_attributes.unbound_result_variables.join(", ")
        ),
        CeilEquationUnread::RightSideNotPredicate => {
            "whose right side is no predicate, which no check reads".to_owned()
        }
        // The load keeps no rule of such an axiom, so `ceil_equation_unread` never gives it.
        CeilEquationUnread::UnlicensedInjection => return None,
    };
    Some(UndecidedSentence {
        form: UndecidedForm::CeilAxiomUnread(reason),
        sentence: format!(
            "the ceil axiom {}{label}{symbol}, {why}",
            axiom_name(&rule.attributes)
        ),
    })
}

/// The laws conventions add where no written axiom states them
/// ([`UndecidedForm::ConventionLawUnread`]): at each unhooked symbol declaration carrying
/// `assoc{}()`, `comm{}()` or `idem{}()`, the law of each such attribute that no axiom of the
/// theory writes. An axiom writes it where it is an equation tagged with the same attribute, no
/// overload equation (the load reads an overload equation as executable, not as a law) and no
/// compiler erratum (out of the theory, `kore::errata`), one of whose sides is an application of
/// the symbol: the tag is the axiom's own claim to be that law, as the load reads it
/// (`rule::algebraic_axiom_roots`), and kompile writes every such law as one beside the
/// declaration. A hooked symbol's laws are the hook's (kk:t34-collection-values,
/// kk:t398-hooked-algebraic-attribute) and are left to the forms above. Also each law such an
/// axiom writes at an unhooked symbol declared `constructor{}()`
/// ([`UndecidedForm::ConstructorLawUnread`]), which the load accepted only with these forms
/// (a8, 2026-12-04). And each assoc, comm or idem law such an axiom writes at another unhooked
/// symbol, where written no-confusion sentences meet it ([`written_law_meets_no_confusion`],
/// [`UndecidedForm::WrittenLawMeetsNoConfusion`]), and otherwise each assoc or comm law such an
/// axiom writes there beside a sentence read as written that its other spellings may contradict
/// ([`law_meets_spelling`], [`UndecidedForm::WrittenLawMeetsSpelling`]). None is decided false.
fn convention_laws(
    loaded: &BackendDefinition,
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> Vec<Found> {
    let written_axioms: Vec<(&Pattern, &Pattern, &Attributes)> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } if !has_attribute(attributes, "symbol-overload")
                && !has_attribute(attributes, "overload")
                && errata::matching_in(errata_declarations, sentence).is_none() =>
            {
                match pattern.as_ref() {
                    Pattern::Equals { left, right, .. } => {
                        Some((left.as_ref(), right.as_ref(), attributes))
                    }
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    let applies = |side: &Pattern, name: &str| matches!(side, Pattern::Application { symbol, .. } if symbol.name == name);
    let facts = stated_facts_of(errata_declarations, modules.iter().copied()).facts;
    let mut found = Vec::new();
    for (&name, declared) in declarations {
        if declared.hooked {
            continue;
        }
        let constructor = has_attribute(declared.attributes, "constructor");
        for law in ConventionLaw::TAGGED {
            let key = law.key();
            let written = written_axioms.iter().any(|(left, right, attributes)| {
                has_attribute(attributes, key) && (applies(left, name) || applies(right, name))
            });
            let convention =
                ConventionLaw::ALL.contains(&law) && has_attribute(declared.attributes, key);
            let (form, sentence) = if convention && !written {
                (
                    UndecidedForm::ConventionLawUnread(law),
                    format!(
                        "the {key} law of {name}, which its declaration's {key}{{}}() adds \
                         (kk:t406-ctor-algebraic-attribute (5)) and no written axiom states, \
                         met with the text's other sentences by no check"
                    ),
                )
            } else if written && constructor {
                (
                    UndecidedForm::ConstructorLawUnread(law),
                    format!(
                        "the written {key} law of the constructor {name}, met with the text's \
                         other sentences by no check"
                    ),
                )
            } else if let Some(meeting) = written
                .then(|| {
                    written_law_meets_no_confusion(
                        law,
                        name,
                        declared,
                        declarations,
                        &facts,
                        loaded,
                    )
                })
                .flatten()
            {
                (
                    UndecidedForm::WrittenLawMeetsNoConfusion(law),
                    format!("the written {key} law of {name}, met by no check with {meeting}"),
                )
            } else if let Some((spelling, sentence)) = written
                .then(|| law_meets_spelling(law, name, declared, &facts, loaded))
                .flatten()
            {
                (
                    UndecidedForm::WrittenLawMeetsSpelling(law, spelling),
                    format!(
                        "the written {key} law of {name}, which gives an application of it other \
                         spellings, met by no check with {sentence}, read as written"
                    ),
                )
            } else {
                continue;
            };
            found.push((UndecidedSentence { form, sentence }, None));
        }
    }
    found
}

/// The written no-confusion sentences the written `law` of the unhooked symbol `name`
/// (`declared`) meets, where they may leave the text no model with it
/// ([`UndecidedForm::WrittenLawMeetsNoConfusion`]), read from the facts `facts` the theory's
/// sentences state by their forms (`kore::stated_facts`, no attribute read). `name` is declared
/// without sort parameters at two arguments of one sort `S`, and:
/// - assoc or comm: a sentence states `name` one way (F3), and two symbols declared at result
///   sort `S` without sort parameters, each stated one value (F1), are apart: stated apart (F2),
///   or, where no such pair is, two free constructors `constructor{}()` states apart under every
///   reading of kk:t396-ctor-attribute-alone, no sentence equating either's terms with another
///   term (its reason (4), "Where no sentence stands against it, it holds", and (11); the load's
///   own clash ground, [`BackendDefinition::constructors_apart_by_attribute`], which also leaves
///   out an overload family's member, of which no reading states the no confusion). The written
///   pair is asked first, so a text with one names it. A pair the attribute states apart only
///   under t396's default `constructors-unless-equated` (a constructor a sentence equates with a
///   variable of its sort) is not read: it rests on that reading, which a default run would
///   record and a strict one not take, and the whole-text forms carry no reading yet (left).
///   Assoc also needs `name`'s result sort `S`. Commutativity gives `c(a, b) = c(b, a)` and one
///   way puts that element in `c(a ∧ b, b ∧ a)`, which is empty as `a` and `b` are apart;
///   associativity gives `c(c(a, b), b) = c(a, c(b, b))`, so `c(a, b) = a`, and `c(c(a, a), b)
///   = c(a, c(a, b))`, so `b = c(a, b)`. Either is a contradiction where `c` has a value at
///   those arguments.
/// - idem: `name`'s result sort is `S` too and a sentence states `name` apart (F2) from a
///   symbol at `S` stated one value: `c(a, a) = a` puts `a`'s element in `c`'s image wherever
///   `c(a, a)` has one.
///
/// `name`'s own value is not asked for: a model where `c` has none at those arguments is not
/// excluded, so this finds where the law may meet them, never that it does. Only symbols at `S`
/// itself are read, not ones injected into it from a subsort, a named limit (lane T406MEET):
/// a value reached through a subsort injection, `inj{A, S}(a)` written apart from another term
/// of `S` (or apart from it by kk:t401-inj-ctor-distinct), could meet the law too, and is not
/// found here. The unit law is [`UndecidedForm::UnitLaw`]'s, not this one's.
fn written_law_meets_no_confusion(
    law: ConventionLaw,
    name: &str,
    declared: &Declared<'_>,
    declarations: &BTreeMap<&str, Declared<'_>>,
    facts: &StatedFacts,
    loaded: &BackendDefinition,
) -> Option<String> {
    let [first, second] = declared.argument_sorts else {
        return None;
    };
    if declared.parametric || first != second {
        return None;
    }
    let sort = first;
    let valued: Vec<&str> = declarations
        .iter()
        .filter(|(other, other_declared)| {
            !other_declared.parametric
                && other_declared.result_sort == sort
                && facts.one_value(other)
        })
        .map(|(other, _)| *other)
        .collect();
    match law {
        ConventionLaw::Assoc | ConventionLaw::Comm => {
            if !facts.one_way(name) || (law == ConventionLaw::Assoc && declared.result_sort != sort)
            {
                return None;
            }
            let pair = |apart: &dyn Fn(&str, &str) -> bool| {
                valued.iter().enumerate().find_map(|(index, a)| {
                    valued[index + 1..]
                        .iter()
                        .find(|b| apart(a, b))
                        .map(|b| (*a, *b))
                })
            };
            if let Some((a, b)) = pair(&|a, b| facts.apart(a, b)) {
                return Some(format!(
                    "{name} written one way and {a} and {b} written apart, each written one value"
                ));
            }
            pair(&|a, b| {
                loaded.constructors_apart_by_attribute(a, b)
                    == Some(AttributeApartness::EveryReading)
            })
            .map(|(a, b)| {
                format!(
                    "{name} written one way and {a} and {b} apart by constructor{{}}() under \
                     every reading (kk:t396-ctor-attribute-alone (4)), each written one value"
                )
            })
        }
        ConventionLaw::Idem => (declared.result_sort == sort)
            .then(|| {
                valued
                    .iter()
                    .find(|a| facts.apart(name, a))
                    .map(|a| format!("{name} written apart from {a}, written one value"))
            })
            .flatten(),
        ConventionLaw::Unit => None,
    }
}

/// The first sentence read as written that the written assoc or comm `law` of the unhooked
/// symbol `name` (`declared`), no constructor, may contradict at another spelling
/// ([`UndecidedForm::WrittenLawMeetsSpelling`]), with its description: `injective{}()` at the
/// declaration, a written sentence stating `name` one way (form F3, read from `facts`), or an
/// equation `loaded` classifies as a function's (`ClassifiedAxiom::Function`: no simplification
/// and no ceil axiom, which are claims or read apart) whose left side, or a pattern one of its memberships
/// binds, applies `name`. Idempotency and the unit law equate an application with an operand
/// and are other forms' ([`UndecidedForm::ConventionLawUnread`], [`UndecidedForm::UnitLaw`],
/// [`UndecidedForm::UnitLawUnread`]).
///
/// What is not asked, and why the identity reading is sound there: the symbol in a rewrite rule
/// (an undecided match at a rule halts or branches the run), on a right side (an equation
/// states a value of its left side, whatever term spells it), in a `requires` (evaluated at each
/// application, undecided where it compares two spellings), or in a configuration; a written
/// no-confusion sentence (form F2) between `name` and another symbol, which the law, relating
/// `name`'s applications only to applications of `name`, does not reach.
fn law_meets_spelling(
    law: ConventionLaw,
    name: &str,
    declared: &Declared<'_>,
    facts: &StatedFacts,
    loaded: &BackendDefinition,
) -> Option<(LawSpelling, String)> {
    if !matches!(law, ConventionLaw::Assoc | ConventionLaw::Comm) {
        return None;
    }
    if has_attribute(declared.attributes, "injective") {
        return Some((
            LawSpelling::Injective,
            format!(
                "injective{{}}() at {name}'s declaration, which under \
                 kk:t493-injective-attribute-alone's reading injectivity-axiom states {name} one \
                 way"
            ),
        ));
    }
    if facts.one_way(name) {
        return Some((
            LawSpelling::OneWay,
            format!("a written sentence stating {name} one way"),
        ));
    }
    let applies = |pattern: &Pattern| {
        let mut applies = false;
        k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
            if let Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } = node
            {
                applies |= symbol.name == name;
            }
        });
        applies
    };
    let equations: Vec<&RuleAttributes> = loaded
        .classified_axioms()
        .iter()
        .filter_map(|axiom| match axiom {
            ClassifiedAxiom::Function {
                lhs,
                binders,
                attributes,
                ..
            } if applies(lhs) || binders.iter().any(|binder| applies(&binder.pattern)) => {
                Some(attributes)
            }
            _ => None,
        })
        .collect();
    let first = equations.first()?;
    let others = match equations.len() {
        1 => String::new(),
        2 => " and one other".to_owned(),
        count => format!(" and {} others", count - 1),
    };
    Some((
        LawSpelling::Equation,
        format!(
            "the equation {}{}{others} whose left side applies {name}",
            axiom_name(first),
            distinct_label(first)
        ),
    ))
}

/// Where the hook pair `pair` shows its equation false of the hook's values: the overlap and the
/// two values reached, where
/// - the pair is a hook pair whose reason is [`UnjoinedReason::DifferentResults`] with
///   conditions [`Predicate::True`]: the conjunction of both equations' `requires` and of the
///   overlap's definedness holds at every instance of the overlap in every model, simplified with
///   no assumption, no solver and every reading withheld;
/// - the equation's `requires` reads no row (its `\top` would rest on the load's reading of an
///   encoding), it has no `ensures` and no `concrete` or `symbolic` mark, and its right side is a
///   term;
/// - every variable of the overlap and of the two sides reached is of a sort hooked with a
///   builtin domain, so that no added constant of the check's model `M+` and no witness equation
///   (which reads a variable of a sort with no normal form) reaches it, and at some valuation of
///   them at two literals of their hooks ([`hook_literals`]) the two sides are terms the
///   backend's decider proves different values
///   ([`Term::structurally_distinct_after_normalization`]).
///
/// Each join step applies an axiom: an equation of the text or of the hook's written meaning,
/// which a symbol hooked H satisfies (kk:t405-hook-attribute A). So in every model, at that
/// valuation, the overlap's application has both values, and a function application has at most
/// one (kk:t340-hook-eq-values [ruling] (2), kk:t10-fn-innermost): the text has no model
/// (kk:t340-hook-eq-values, settled, form no-model). The caller asks this only of an equation of
/// the least priority number of its symbol, whose sentence holds wherever its premise does.
fn hook_pair_false(loaded: &BackendDefinition, pair: &UnjoinedPair) -> Option<String> {
    let rule = &pair.first;
    if pair.hook.is_none()
        || pair.reason != UnjoinedReason::DifferentResults
        || pair.conditions != Some(Predicate::True)
        || rule.computed_attributes.requires_reads.any()
        || !rule.ensures.is_empty()
        || rule.attributes.concreteness != Concreteness::Unconstrained
        || !matches!(rule.rhs, RuleRhs::Term(_))
    {
        return None;
    }
    let overlap = pair.overlap.as_ref()?;
    let (Some(left), Some(right)) = pair.reached.as_ref()? else {
        return None;
    };
    // The variables of the overlap and of what was reached, each with the two literals of its
    // sort's hook it is valued at.
    let mut variables: Vec<(BackendVariable, [Term; 2])> = Vec::new();
    for variable in overlap
        .attributes()
        .variables
        .union(&left.attributes().variables)
        .union(&right.attributes().variables)
        .iter()
    {
        variables.push((variable.clone(), hook_literals(loaded, &variable.sort)?));
    }
    if variables.len() > HOOK_VARIABLES {
        return None;
    }
    let print =
        |term: &Term| Printer::compact().print_pattern(&k_rust_backend::externalize::term(term));
    (0..1_u32 << variables.len()).find_map(|bits| {
        let valuation: Substitution = variables
            .iter()
            .enumerate()
            .map(|(index, (variable, literals))| {
                (
                    variable.clone(),
                    literals[usize::from((bits >> index) & 1 == 1)].clone(),
                )
            })
            .collect();
        let (left, right) = (substitute(left, &valuation), substitute(right, &valuation));
        left.structurally_distinct_after_normalization(&right)
            .then(|| {
                format!(
                    "at {}, where it gives {} and the hook's meaning {}",
                    print(&substitute(overlap, &valuation)),
                    print(&left),
                    print(&right)
                )
            })
    })
}

/// The most variables [`hook_pair_false`] values, trying every valuation at two literals each.
const HOOK_VARIABLES: usize = 6;

/// The unit law form decided false ([`UndecidedForm::UnitLaw`]): a unit law of the theory of
/// `module` that meets its facts in a way that leaves it no model, where the meeting rests on no
/// reading (`k_rust_kore::kore::unit_law::UnitNoModel::rests_on_no_reading`).
///
/// At a symbol `c` declared with `unit{}(e())` the theory holds `c(K, e()) = K` and
/// `c(e(), K) = K` (kk:t100-ctor-unit [ruling.kore] (2)), a sentence of the text's own like any
/// written axiom. `unit_law_no_model` derives, from that law, matching logic's semantics, and the
/// written sentences' facts and the existence kk:t400's reader's test gives under both its
/// readings, that the theory has no model ((3)). Where it reads nothing else, every fact it
/// reads holds under every reading, so the text has no model under every reading, whichever
/// program a run is given: a whole-text fact, as the other forms decided false are. The law is
/// the sentence, the meeting its witness, and kk:t100-ctor-unit the entry. The meeting is a tie of
/// apart values, kk:t836-written-facts-no-denotation's construct with the law among its sentences,
/// so t836 is named beside t100 (`UnitNoModel::construct`; KCore's ruling of 2026-12-05, a8's
/// OVLTOP-4d ruling 2 (b)). Where the meeting uses an element only kk:t400's existence gives, a
/// symbol its reader's test selects with no written one-value sentence, that entry is its
/// ingredient (`UnitNoModel::ingredient`; KCore's ruling of 2026-12-04): the at-least part both
/// readings share, a value count, recorded and not named
/// ([`FalseSentence::value_count_recorded`]). The elements the law supplies itself (`e()` not
/// empty, `c(a, e())` an element) rest on no entry.
///
/// Law by law (`unit_law::unit_law_top_meetings`): each law whose own meeting rests on no reading
/// is a sentence decided false, so where several are, the no model names the union of their
/// entries; a meeting resting on a reading beside them ranks below and adds no id (the same-rank
/// union, KCore R3, 2026-12-04), on this route and the direct one alike.
/// None is found where a unit law is unread (`unit_law::unread_unit_laws`, [`unit_law_unread`]):
/// a meeting at one law says nothing of another, and the answer without the unread law would be
/// one about a different theory, so the refusal stands before it. A hooked law beside a sentence
/// read without it ([`hooked_unit_law_unread`]) is unread in the same way.
fn unit_law_sentences(
    definition: &Definition,
    module: &str,
    has_unread_unit: bool,
    has_hooked_unread_unit: bool,
) -> Vec<FalseSentence> {
    if has_unread_unit || has_hooked_unread_unit {
        return Vec::new();
    }
    // The same-rank union (KCore R3): the meetings resting on no reading, one id set with the
    // direct route's (`direct_answer::run_record` reads the same `unit_law_top_meetings`).
    let unit_law::TopMeetings::ReadingFree(top) =
        unit_law::unit_law_top_meetings(definition, module)
    else {
        return Vec::new();
    };
    top.into_iter()
        .map(|found| {
            let unit_law::UnitLaw { symbol, unit, .. } = found.law;
            let ingredient = found.ingredient();
            FalseSentence {
                form: UndecidedForm::UnitLaw,
                entry: unit_law::UNIT_LAW_ENTRY,
                ingredient,
                // The meeting is t836's construct, a tie of apart values, the law among its
                // sentences (KCore's ruling of 2026-12-05; a8's OVLTOP-4d ruling 2 (b)).
                apartness: found.construct(),
                sentence: format!("the unit law of {symbol} with {unit}"),
                witness: format!(
                    "where it meets {}{}",
                    found.meeting(),
                    if ingredient.is_some() {
                        ", an element of which kk:t400-ctor-functional's readings each state, no \
                         sentence of it written"
                    } else {
                        ""
                    }
                ),
            }
        })
        .collect()
}

/// A unit law decided false beside a parametric variant of kk:t100-ctor-unit [ruling.kore] (4)'s
/// erratum form ([`UndecidedForm::UnitLaw`], named by kk:t833-erratum-parametric-variant): a
/// sentence of that form written with sort parameters its pattern does not use states its pattern
/// and stays in the theory as that fact (t833 (2), (3)), and where t833 (5)'s steps have an
/// element to start from, the fact and the law leave the theory no model
/// (`unit_law::variant_no_model`, which reads only what t833 rules). The steps read the law, the
/// variant and the element's sentence, each a sentence of the theory under every reading, so the
/// no model is a whole-text fact, beside [`unit_law_sentences`]' own where both are found: each
/// stands without the other, and the answer's set is their union (`no_model_entries`). Where the
/// element is only kk:t400-ctor-functional's existence, that entry is named beside t833, as
/// beside t100 there. None is found beside a hooked law read without a sentence that may
/// contradict it ([`hooked_unit_law_unread`]): the variant's no model is a meeting at another
/// law, which reads nothing of the hooked one (KCore, 2026-12-04: law by law).
///
/// (4)(b)'s variant is read beside a constructor that `constructor{}()` states apart from the
/// unit under every reading of kk:t396-ctor-attribute-alone, as `loaded` classifies the pair's
/// clash (`unit_law::VariantCase::OneWayConstructor`), at its instance at the law's sort where
/// its result sort is a sort variable (VARUNIT, c5562: before, no such constructor was read, and
/// a default run answered past the no model). The element is t396 reason (5)'s, every
/// reading's, so t833 is named alone.
fn unit_law_variant_sentences(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
    has_hooked_unread_unit: bool,
) -> Option<FalseSentence> {
    if has_hooked_unread_unit {
        return None;
    }
    let found =
        unit_law::variant_no_model_by_attribute(definition, module, &apart_every_reading(loaded))?;
    let ingredient = found.ingredient();
    let (other, apart_from_unit) = match found.case {
        unit_law::VariantCase::Apart { other } => (other, String::new()),
        unit_law::VariantCase::OneWay { other }
        | unit_law::VariantCase::OneWayConstructor { other, .. } => {
            (other, format!(", none of {}()'s", found.law.unit))
        }
    };
    Some(FalseSentence {
        form: UndecidedForm::UnitLaw,
        entry: unit_law::PARAMETRIC_VARIANT_ENTRY,
        ingredient,
        apartness: &[],
        sentence: found.to_string(),
        witness: format!(
            "where an application of {other} has an element{apart_from_unit}{}",
            if ingredient.is_some() {
                ", which kk:t400-ctor-functional's readings each state, no sentence of it written"
            } else {
                ""
            }
        ),
    })
}

/// Whether `loaded` classifies the clash of two symbols as `constructor{}()`'s apartness under
/// every reading of kk:t396-ctor-attribute-alone, the unit-law readers' test
/// (`unit_law::variant_no_model_by_attribute`, `unit_law::unread_unit_laws`).
pub(crate) fn apart_every_reading(loaded: &BackendDefinition) -> impl Fn(&str, &str) -> bool {
    |other, unit| {
        loaded.constructors_apart_by_attribute(other, unit)
            == Some(AttributeApartness::EveryReading)
    }
}

/// The unit-law form not decided ([`UndecidedForm::UnitLawUnread`]): a theory that carries an
/// unhooked `unit{}(..)`, lies in neither of `unit_law::UnitFragment`'s fragments, and holds a
/// unit law at which `unit_law_meetings` finds no meeting of its own, or a `unit{}(..)` in no
/// law's shape (`unit_law::unread_unit_laws`).
///
/// Where the theory lies in a fragment, it has a model with the laws (each fragment's argument),
/// so the laws leave it one and nothing is found here; whether a route's run meets the law is the
/// route's question (`direct_answer::unit_law_run`), not the text's. Where every law has its own
/// meeting, the theory has no model under the facts each reads: decided false where they hold
/// under every reading ([`unit_law_sentences`]), a run's reading otherwise. Elsewhere a law
/// without a meeting is a sentence of the theory that no check meets with the sentences outside
/// the fragments, and a written sentence among them may contradict it (kk:t100-ctor-unit
/// [ruling.kore] (4), its last point: a hand-written negation of the law stays in the theory, and
/// the text has no model by (3)'s principle), so the text's model is not established. A meeting
/// at another law does not read it: that no model names the other law's entries without what
/// this one adds, an answer about the theory without this sentence (KCore, 2026-12-04: law by
/// law, the refusal before any meeting at another law, whether it rests on a reading or on none).
/// An unhooked `unit{}(..)` in no law's shape, or naming a symbol declared nowhere, is outside
/// the fragments too: what it states is open ((2)), no meeting is found at it, and nothing
/// establishes the model either. A parametric variant of the erratum's form that leaves the
/// theory no model by kk:t833-erratum-parametric-variant's steps is its law's meeting
/// (`unit_law::unread_unit_laws`), decided false ([`unit_law_variant_sentences`]); one the reader
/// does not decide (no element to start from, a pattern using a sort variable, an alias head)
/// stands at the silence the fragments do not read, and its law is found here unless it meets
/// otherwise.
fn unit_law_unread(
    definition: &Definition,
    module: &str,
    unread: Option<&unit_law::UnreadUnitLaws>,
) -> Option<Found> {
    let unit_law::UnreadUnitLaws {
        outside,
        unmet,
        shapeless,
    } = unread?;
    let laws = unmet
        .iter()
        .map(|law| format!("{} with {}", law.symbol, law.unit))
        .collect::<Vec<_>>();
    // A law that meets beside it is named, so the refusal says what it stands before.
    let met = unit_law::unit_laws(definition, module)
        .into_iter()
        .filter(|law| !unmet.contains(law))
        .map(|law| law.symbol)
        .collect::<Vec<_>>();
    let mut also = String::new();
    if !laws.is_empty() && !shapeless.is_empty() {
        also = format!(
            ", and the unhooked unit{{}}(..) of {}",
            shapeless.join(", ")
        );
    }
    if !met.is_empty() {
        also = format!(
            "{also}; a meeting found at the unit law{} of {} reads no other law",
            if met.len() == 1 { "" } else { "s" },
            met.join(", ")
        );
    }
    let named = match &outside {
        unit_law::Outside::UndeclaredUnit { .. } => " (the catalogue's KK-UNIT-UNDECLARED)",
        unit_law::Outside::Silence(_) => " (the catalogue's KK-ERRATUM-PARAMETRIC)",
        unit_law::Outside::Other(_) => "",
    };
    Some((
        UndecidedSentence {
            form: UndecidedForm::UnitLawUnread,
            sentence: format!(
                "the unit law{} {} ({}), in a theory that lies in neither fragment where krust \
                 knows it has a model: {outside}{named}{also}",
                if laws.len() == 1 { "" } else { "s" },
                if laws.is_empty() {
                    "an unhooked unit{}(..) attribute states".to_owned()
                } else {
                    format!("of {}", laws.join(", "))
                },
                unit_law::UNIT_LAW_ENTRY
            ),
        },
        None,
    ))
}

/// The unit-law form not decided at a hooked symbol ([`UndecidedForm::UnitLawUnread`]): a unit
/// law whose symbol is hooked, beside a written sentence that krust reads without it and that
/// applies the law's symbol or its unit (`unit_law::hooked_unit_laws_unread`), one found per law.
///
/// kk:t100-ctor-unit [ruling.kore] (2) states the law at a hooked symbol too (KCore's Q-T3 of
/// 2026-12-04), and krust reads it only through the hook's computation, which the run's rules
/// meet. A parametric variant of (4)'s erratum form, or a written fact of apartness or one way,
/// is read as no rule: it stays in the theory beside the law, which may leave the theory no
/// model ((4), its last point), and no check meets the two. A run's finals would be an answer
/// about the theory without the law, so the text is refused. Deciding the meeting
/// (kk:t405-hook-attribute (D) for the hook's values) is precision not taken here.
fn hooked_unit_law_unread(unread: &[unit_law::HookedUnitUnread<'_>]) -> Vec<Found> {
    unread
        .iter()
        .map(|found| {
            let unit_law::UnitLaw { symbol, unit, .. } = &found.law;
            let beside = match &found.silence {
                Some(silence) => format!(
                    "a sentence at the silence {silence} (the catalogue's KK-ERRATUM-PARAMETRIC)"
                ),
                None => "a written fact of apartness or one way, read without the law".to_owned(),
            };
            (
                UndecidedSentence {
                    form: UndecidedForm::UnitLawUnread,
                    sentence: format!(
                        "the unit law of {symbol} with {unit} ({}), {symbol} hooked and its law \
                         read only through the hook's computation, beside the axiom {} of the \
                         module {}: {beside}",
                        unit_law::UNIT_LAW_ENTRY,
                        Printer::compact().print_pattern(found.pattern),
                        found.module
                    ),
                },
                None,
            )
        })
        .collect()
}

/// The existence form decided false ([`UndecidedForm::ExistenceNoValue`]): an equation whose
/// head's existence sentence is written and whose evaluation, at a ground instance of its left
/// side, gives an application of a symbol whose existence sentence is written no value.
///
/// A written existence sentence `\exists Val. Val = f(V1, .., Vk)` states that `f` has exactly
/// one element at every argument, and every model applies `f` at every element of its argument
/// sorts (kk:t190-eq-ens-total [ruling] (2)-(3)). The equation is an axiom of the same text:
/// where its right side has no value at an instance where it applies, or its `ensures` is false
/// there, it states that the application denotes nothing (kk:t15-eq-ensures [ruling] (2)). No
/// model satisfies both at that instance, and every model has the instance, so the text has no
/// model at all, whichever program a run is given (kk:t190-eq-ens-total, settled, form
/// no-model). The run decides the same at an application on its path; this decides it from the
/// text alone.
///
/// The evaluation decides it: [`BackendDefinition::ground_total_refutations`] evaluates the
/// instance in `Proof` mode with no reading, under no assumption, and reports the `total` claims
/// it refutes at a ground input. Its record is the witness; the equation's applicability,
/// priority and `requires` at the instance are the evaluator's, as at any application. Where the
/// instances come from is only a search: each variable of the left side is valued at two
/// literals of its sort's hook ([`hook_literals`]), every combination of at most
/// [`HOOK_VARIABLES`] variables. An equation with a variable of another sort, or whose instances
/// refute nothing, is not decided here. Only equations whose right side holds a partial symbol,
/// or which carry an `ensures` or a right side that is no term, are evaluated: an equation whose
/// right side is a term of total symbols with no `ensures` gives every instance a value.
fn existence_sentences(loaded: &BackendDefinition, shared: &SharedText<'_>) -> Vec<Found> {
    existence_sentences_with_causes(loaded, &shared.existence_heads_monomorphic, false)
        .into_iter()
        .map(|(found, _)| found)
        .collect()
}

/// The existence-form sentences of the theory of `module` in `definition`, as `loaded` reads it,
/// that are not decided false, each with why the load does not show its equation gives every
/// instance a value ([`BackendDefinition::equation_value_not_shown`]), in the order found: a
/// report of what is left undischarged for a measure, which decides nothing.
#[must_use]
pub fn undecided_existence_causes(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
) -> Vec<(UndecidedSentence, ValueNotShown)> {
    let modules = closure(definition, module);
    let errata_declarations = errata::Declarations::indexed(definition);
    let existence_heads: BTreeSet<&str> = theory_axioms(&errata_declarations, &modules)
        .into_iter()
        .filter_map(existence_head)
        .filter(|head| head.sort_parameters.is_empty())
        .map(|head| head.name.as_str())
        .collect();
    existence_sentences_with_causes(loaded, &existence_heads, true)
        .into_iter()
        .filter_map(|((sentence, verdict), cause)| match (verdict, cause) {
            (None, Some(cause)) => Some((sentence, cause)),
            _ => None,
        })
        .collect()
}

/// The axioms of the theory of `modules`: those no erratum's ruling leaves out of it.
fn theory_axioms<'d>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'d Module],
) -> Vec<&'d Pattern> {
    modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom { pattern, .. }
                if errata::matching_in(errata_declarations, sentence).is_none() =>
            {
                Some(pattern.as_ref())
            }
            _ => None,
        })
        .collect()
}

/// The function equations of `loaded` whose existence [`existence_sentences`] decides, each with
/// its left side's head: those at a symbol whose existence sentence is written (`exists`), unless
/// the equation's right side is a term defined wherever its left side is (no partial symbol, no
/// `ensures`).
fn existence_equations<'l>(
    loaded: &'l BackendDefinition,
    exists: &dyn Fn(&str) -> bool,
) -> Vec<(&'l RewriteRule, String)> {
    let mut equations = Vec::new();
    for rule in loaded
        .function_theory()
        .values()
        .flat_map(BTreeMap::values)
        .flatten()
    {
        // A `preserves-definedness` declaration clears the rule's partial symbols
        // (`ComputedRuleAttributes::undefined_symbols`); it is the author's claim, no sentence of
        // the text, so such an equation is judged by its terms.
        if rule.ensures.is_empty()
            && rule.computed_attributes.undefined_symbols.is_empty()
            && !rule.attributes.preserves_definedness
            && matches!(rule.rhs, RuleRhs::Term(_))
        {
            continue;
        }
        let TermKind::Application { symbol, .. } = rule.lhs.kind() else {
            continue;
        };
        if exists(&symbol.name) {
            equations.push((rule.as_ref(), symbol.name.to_string()));
        }
    }
    equations
}

/// The function equations whose existence the existence sentences of the theory of `module` in
/// `definition` decide, as `loaded` reads them ([`existence_equations`]). For a diagnostic of
/// what those decisions rest on; it decides nothing.
#[doc(hidden)]
#[must_use]
pub fn existence_equation_rules<'l>(
    definition: &Definition,
    module: &str,
    loaded: &'l BackendDefinition,
) -> Vec<&'l RewriteRule> {
    let modules = closure(definition, module);
    let errata_declarations = errata::Declarations::indexed(definition);
    let theory = theory_axioms(&errata_declarations, &modules);
    let exists = |symbol: &str| theory.iter().any(|axiom| written_existence(axiom, symbol));
    existence_equations(loaded, &exists)
        .into_iter()
        .map(|(rule, _)| rule)
        .collect()
}

/// What the existence decision of one equation ([`BackendDefinition::equation_gives_a_value`])
/// rests on, in one reading mode ([`existence_decision`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExistenceDecision {
    /// Shown to give every instance where it applies a value, resting on no reading of KCore's
    /// parameters: so in every reading.
    Decided,
    /// Shown, resting on these readings, which the mode took (a default-mode scope takes a
    /// decided parameter's default and records it), sorted, each once: so under these readings.
    DecidedOn(Vec<ParameterReading>),
    /// Not shown: the first cause ([`BackendDefinition::equation_value_not_shown`]), and the
    /// points the decision stopped at taking no reading of them (a strict-mode scope), where it
    /// stopped at one.
    Undecided(ValueNotShown, Option<OpenPoints>),
}

/// The existence decision of `rule` in a reading scope of `mode` opened for it alone, with the
/// ids of the equations its walk applied. The decision asks the readings it rests on in its
/// caller's scope, at the one step that depends on each (kk:t397's `functional-axiom` at an
/// application whose one value rests on `functional{}()` alone, a ceil claim's instance, a
/// split's no junk): a default-mode scope takes and records each, a strict one stops at its point,
/// and with no scope open each is withheld, which leaves the decision not shown. The scope is
/// this decision's own, so the readings it records are this equation's and nothing reaches an
/// enclosing scope's record but through it.
///
/// For a census of what the decisions rest on ([`existence_census`]); it is no answer of a run.
/// The whole-text reading of the existence form ([`existence_sentences`]) opens no scope: an
/// existence equation not decided there is measured and refuses nothing
/// ([`UndecidedForm::refuses`]), and decided false only by a witness that rests on no reading.
#[doc(hidden)]
#[must_use]
pub fn existence_decision(
    loaded: &BackendDefinition,
    rule: &RewriteRule,
    mode: ReadingMode,
) -> (ExistenceDecision, BTreeSet<String>) {
    let scope = ReadingScope::enter(mode);
    let (cause, applied) = loaded.equation_value_not_shown_with_applied(rule);
    let readings = scope.readings();
    let opened = scope.opened();
    drop(scope);
    let decision = match cause {
        Some(cause) => ExistenceDecision::Undecided(cause, opened),
        None if readings.is_empty() => ExistenceDecision::Decided,
        None => ExistenceDecision::DecidedOn(readings),
    };
    (decision, applied)
}

/// The existence decisions of the equations the existence sentences of a theory decide
/// ([`existence_equation_rules`]), each in a scope of its own in one reading mode
/// ([`existence_decision`]), counted three ways. Each equation is named as the whole-text
/// sentences name it, and each reading by its id ([`Parameter::reading_id`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ExistenceCensus {
    /// The equations decided resting on no reading.
    pub decided: Vec<String>,
    /// The equations decided resting on readings, each with the ids of the readings it rests on.
    pub decided_on: Vec<(String, Vec<String>)>,
    /// The equations not decided, each with its cause.
    pub undecided: Vec<(String, ValueNotShown)>,
}

impl ExistenceCensus {
    /// Each reading [`Self::decided_on`] names, by id, with the equations resting on it.
    #[must_use]
    pub fn by_reading(&self) -> BTreeMap<&str, Vec<&str>> {
        let mut readings = BTreeMap::<&str, Vec<&str>>::new();
        for (equation, ids) in &self.decided_on {
            for id in ids {
                readings.entry(id).or_default().push(equation);
            }
        }
        readings
    }
}

/// The census of the existence decisions of the theory of `module` in `definition`, as `loaded`
/// reads it, in reading mode `mode` ([`ExistenceCensus`]). A diagnostic count in default mode
/// (a8's ruling (2) on CEILCLAIM-5); it decides nothing.
#[doc(hidden)]
#[must_use]
pub fn existence_census(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
    mode: ReadingMode,
) -> ExistenceCensus {
    let mut census = ExistenceCensus::default();
    for rule in existence_equation_rules(definition, module, loaded) {
        let name = axiom_name(&rule.attributes);
        match existence_decision(loaded, rule, mode).0 {
            ExistenceDecision::Decided => census.decided.push(name),
            ExistenceDecision::DecidedOn(readings) => census
                .decided_on
                .push((name, readings.iter().map(reading_id).collect())),
            ExistenceDecision::Undecided(cause, _) => census.undecided.push((name, cause)),
        }
    }
    census
}

/// The id of `reading` (`kk:<dir>[/<point>]#<reading>`, [`Parameter::reading_id`]), or
/// `parameter#reading` for a parameter the registry does not list.
#[doc(hidden)]
#[must_use]
pub fn reading_id(reading: &ParameterReading) -> String {
    Parameter::listed(reading.parameter).map_or_else(
        || format!("{}#{}", reading.parameter, reading.reading),
        |parameter| parameter.reading_id(reading.reading),
    )
}

/// [`existence_sentences`], each sentence not decided false with why its equation is not shown
/// to give every instance a value where `causes` holds (a report's further walks,
/// [`BackendDefinition::equation_value_not_shown`]); where it does not, the decision alone
/// ([`BackendDefinition::equation_gives_a_value`]) and no cause.
fn existence_sentences_with_causes(
    loaded: &BackendDefinition,
    existence_heads: &BTreeSet<&str>,
    causes: bool,
) -> Vec<(Found, Option<ValueNotShown>)> {
    let exists = |symbol: &str| existence_heads.contains(symbol);
    let mut evaluated = BTreeSet::<Term>::new();
    let mut found = Vec::new();
    for (rule, symbol) in existence_equations(loaded, &exists) {
        let sentence = UndecidedSentence {
            form: UndecidedForm::ExistenceNoValue,
            sentence: format!(
                "the equation {} at {}",
                axiom_name(&rule.attributes),
                symbol
            ),
        };
        let mut variables: Vec<(BackendVariable, [Term; 2])> = Vec::new();
        let mut valued = true;
        for variable in rule.lhs.attributes().variables.iter() {
            match hook_literals(loaded, &variable.sort) {
                Some(literals) => variables.push((variable.clone(), literals)),
                None => valued = false,
            }
        }
        let reading_free =
            |instance: &Term| (loaded.ground_total_refutations(instance), Vec::new());
        let witness = (valued && variables.len() <= HOOK_VARIABLES)
            .then(|| existence_witness(rule, &variables, &exists, &reading_free, &mut evaluated))
            .flatten();
        match witness {
            // The written existence sentence and the no value no set satisfies together: t836
            // (c); and t190 beside it where the no value is an equation's `ensures` refuted
            // (KCore's NOMODELSET rulings of 2026-12-04). One finding per entry.
            Some((witness, by_condition, _)) => {
                if by_condition {
                    found.push((
                        (sentence.clone(), Some((EXISTENCE_ENTRY, witness.clone()))),
                        None,
                    ));
                }
                found.push(((sentence, Some((WRITTEN_FACTS_ENTRY, witness))), None));
            }
            // Not refuted at the instances searched: the equation gives every instance a value
            // where the load shows its right side defined and its `ensures` true wherever its
            // `requires` holds ([`BackendDefinition::equation_gives_a_value`]); elsewhere it is
            // not decided. It opens no scope, and its callers read the whole text outside every
            // run's scope: a decision resting on a reading is withheld, so not decided. That
            // feeds no answer (an undecided existence equation refuses nothing,
            // [`UndecidedForm::refuses`]); a refutation resting on readings is a run's, in its
            // mode ([`existence_no_model_resting`]), and the census in a reading mode is
            // [`existence_census`].
            None if causes => {
                if let Some(cause) = loaded.equation_value_not_shown(rule) {
                    found.push(((sentence, None), Some(cause)));
                }
            }
            None if loaded.equation_gives_a_value(rule) => {}
            None => found.push(((sentence, None), None)),
        }
    }
    found
}

/// The written one-value sentences of hooked symbols decided false, and the one value
/// `function{}()` with `total{}()` states of them
/// ([`UndecidedForm::ExistenceNoValue`]): a hooked symbol `f`, with no sort parameter, whose
/// one-value sentence `\exists Val. Val = f(V1, .., Vk)` is written at pairwise distinct
/// variables, and whose hook gives some ground application of it no value with no reading taken.
///
/// The sentence quantifies over every argument: it states that `f` has exactly one element at
/// each tuple of its argument sorts' elements (introduction-to-matching-logic.tex:960-964), and
/// every carrier holds the domain values of its sort's hook (kk:t405-hook-attribute (3)). Where
/// the hook's row at a tuple is settled no value (a sentence of K's text states the absence, as
/// kk:t203-int-powmod's zero modulus or kk:t177-bytes-valid-index's invalid end of
/// `replaceAtBytes`), `f` there is the empty set (kk:t405-hook-attribute [ruling] (B)) and one
/// element: no subset is both, so the text has no model, whatever a run reaches
/// (kk:t836-written-facts-no-denotation's clause (c), in its hook form; KCore's ruling via a8,
/// 2026-12-05, lane KONEVAL). A row a reading decides, an open point, is no such fact: a
/// reading-free evaluation takes no reading and refutes nothing there
/// ([`BackendDefinition::ground_total_refutations`]), so what a run reads of it stands.
///
/// `function{}()` beside `total{}()` on the declaration states the same one value at every
/// argument (kk:t465-total-with-function, its statement and reason (5)), with no sentence written
/// and no reading: the same no value meets it whatever a run reaches, and the text has no model
/// by t465 (beside t836 (c) where the sentence is written too). Before (lane KONEVAL-REG step 0,
/// 2026-12-05), such a symbol with no written sentence was not read here, and a run that did not
/// reach the no value answered a value (INT.powmod declared so, its run at `pm(2, 3, 5)`, gave
/// `{c(3)}` by default), a wrong value: the text has none.
///
/// The hook's registry decides first ([`HOOK_NO_VALUE_ROWS`], lane KONEVAL-REG step 1, a8's
/// ruling of 2026-12-05): a settled no-value row of the symbol's hook whose points meet the
/// carriers of the symbol's argument sorts in every model decides the sentence false, one such
/// point sufficing by meaning, whether or not any evaluation is searched. The row's
/// representative is evaluated as the witness; where that evaluation does not refute it, the
/// bounded search below looks for another, and where none is found the record says the point is
/// the registry's, without an instance. Before, only the search decided, so a settled no value
/// outside its tuples, or at an argument sort of no generated value (a map, `MAP.lookup` at a key
/// it does not bind), was not found, and a run that did not reach it answered a value.
///
/// Where no row of the registry meets the symbol's arguments, the search is still the one route:
/// each argument ranges over the first values the hook-law checker generates for its sort
/// (`k_rust_backend::hook_laws::generated_values`, the edges of a builtin domain), fewer the more
/// arguments, at most [`HOOKED_EXISTENCE_TUPLES`] tuples, and a no value it finds by a reading-free
/// evaluation is a decision. A hook the registry does not rule, its settled no value outside the
/// tuples, is not found: the registry's gap, which the rows close hook by hook.
fn hooked_existence_sentences(loaded: &BackendDefinition, shared: &SharedText<'_>) -> Vec<Found> {
    loaded
        .symbols()
        .values()
        .filter(|symbol| symbol.attributes.hook.is_some() && symbol.sort_variables.is_empty())
        .flat_map(|symbol| {
            let written = shared.has_written_existence(symbol.name.as_ref());
            let total = symbol.attributes.total_declared_with_function();
            if !written && !total {
                return Vec::new();
            }
            let hook = symbol.attributes.hook.as_deref().unwrap_or_default();
            let reading_free =
                |application: &Term| (loaded.ground_total_refutations(application), Vec::new());
            // Where the no value is: the registry's row, its point evaluated or another found by
            // the search, or the search's alone where no row meets the arguments.
            let point = match registry_no_value(loaded, symbol, hook) {
                Some((row, representative)) => {
                    let refuted = representative.as_ref().is_some_and(|application| {
                        refutes_symbol(&reading_free(application).0, symbol)
                    });
                    let instance = representative
                        .filter(|_| refuted)
                        .map(|application| print_backend_term(&application))
                        .or_else(|| {
                            hooked_no_value_witness(loaded, symbol, &reading_free).map(|(at, _)| at)
                        });
                    match instance {
                        Some(at) => format!(
                            "at {at}, which its hook gives no value by the settled row {}",
                            row.entry
                        ),
                        None => format!(
                            "where the settled row {} of its hook gives no value, at a point that \
                             meets its argument sorts in every model (decided by the hook's \
                             registry, without an instance)",
                            row.entry
                        ),
                    }
                }
                None => match hooked_no_value_witness(loaded, symbol, &reading_free) {
                    Some((at, _)) => format!("at {at}, which its hook gives no value"),
                    None => return Vec::new(),
                },
            };
            let sentence = UndecidedSentence {
                form: UndecidedForm::ExistenceNoValue,
                sentence: if written {
                    format!(
                        "the written one-value sentence of {}, hooked {hook}",
                        symbol.name
                    )
                } else {
                    format!(
                        "the one value function{{}}() with total{{}}() states of {}, hooked {hook}",
                        symbol.name
                    )
                },
            };
            // Where `function{}()` beside `total{}()` states the one value too, each fact meets
            // the no value by itself: both entries name the no model, one finding each (KCore's
            // naming ruling Q-K2, a8 2026-12-05).
            written
                .then_some(WRITTEN_FACTS_ENTRY)
                .into_iter()
                .chain(total.then_some(TOTAL_FUNCTION_ENTRY))
                .map(|entry| {
                    let one_value = if entry == TOTAL_FUNCTION_ENTRY {
                        "the one value that function{}() and total{}() state"
                    } else {
                        "the written one-value sentence"
                    };
                    (
                        sentence.clone(),
                        Some((entry, format!("{point}, against {one_value}"))),
                    )
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

/// The most ground applications [`hooked_no_value_witness`] evaluates of one symbol.
const HOOKED_EXISTENCE_TUPLES: usize = 81;

/// Whether `refutations` give `symbol` itself no value.
fn refutes_symbol(
    refutations: &[ContradictedTotal],
    symbol: &k_rust_backend::term::Symbol,
) -> bool {
    refutations
        .iter()
        .any(|refuted| refuted.symbol() == symbol.name.as_ref())
}

/// `term` printed as KORE, compactly.
fn print_backend_term(term: &Term) -> String {
    Printer::compact().print_pattern(&k_rust_backend::externalize::term(term))
}

/// A settled row of a hook's registry at whose points the hook has no value, whatever reading is
/// taken (a sentence of K's text states the absence), with one point of it
/// ([`HOOK_NO_VALUE_ROWS`]).
struct HookNoValueRow {
    /// The hook, as the symbol's `hook{}()` attribute names it.
    hook: &'static str,
    /// The catalogue entry whose settled ruling states the no value.
    entry: &'static str,
    /// One point of the row, an argument each.
    representative: &'static [RowArgument],
}

/// An argument of a [`HookNoValueRow`]'s representative. Each but [`RowArgument::Any`] names the
/// sort hook the argument's sort must carry: the carrier of a sort so hooked holds every value
/// of the hook's domain (kk:t405-hook-attribute D), so the point lies in it in every model.
enum RowArgument {
    /// A domain value of a sort hooked with the first, written with the second.
    Literal(&'static str, &'static str),
    /// The empty collection of a sort hooked with the first, the application of the symbol
    /// hooked with the second (the collection's unit hook) of that sort.
    Unit(&'static str, &'static str),
    /// Any element of the argument's sort: the row's points are at every one. The first value
    /// the hook-law checker generates for the sort, a constructor term or a domain value, is
    /// one; where it generates none, the row is not shown to meet the sort.
    Any,
}

/// The hook's registry, its settled no-value rows: each states, at every point of a domain the
/// row's [`RowArgument`]s give one of, that the hook has no value, whatever reading is taken, so
/// a one-value statement of a symbol so hooked, at argument sorts that carry the domain, is false
/// at that point ([`hooked_existence_sentences`]). A hook absent here, or a row of it not listed,
/// is not decided by the registry, and the bounded search is its only route (lane KONEVAL-REG
/// step 1: the rows of the hooks already pinned, and `MAP.lookup`'s; the rest is the registry's
/// gap).
const HOOK_NO_VALUE_ROWS: &[HookNoValueRow] = &[
    // `A ^%Int B 0` has no value, whatever A and B.
    HookNoValueRow {
        hook: "INT.powmod",
        entry: "kk:t203-int-powmod",
        representative: &[
            RowArgument::Literal("INT.Int", "0"),
            RowArgument::Literal("INT.Int", "0"),
            RowArgument::Literal("INT.Int", "0"),
        ],
    },
    // `replaceAtBytes(B, I, R)` at an end `I + length(R)` past `B`: no valid index.
    HookNoValueRow {
        hook: "BYTES.replaceAt",
        entry: "kk:t177-bytes-valid-index",
        representative: &[
            RowArgument::Literal("BYTES.Bytes", ""),
            RowArgument::Literal("INT.Int", "0"),
            RowArgument::Literal("BYTES.Bytes", "a"),
        ],
    },
    // An encoding none of the five listed names.
    HookNoValueRow {
        hook: "BYTES.decodeBytes",
        entry: "kk:t540-bytes-encoding-unlisted-name",
        representative: &[
            RowArgument::Literal("STRING.String", "x"),
            RowArgument::Literal("BYTES.Bytes", ""),
        ],
    },
    HookNoValueRow {
        hook: "BYTES.encodeBytes",
        entry: "kk:t540-bytes-encoding-unlisted-name",
        representative: &[
            RowArgument::Literal("STRING.String", "x"),
            RowArgument::Literal("STRING.String", ""),
        ],
    },
    // `chrChar(-1)` and `ordChar("ab")`.
    HookNoValueRow {
        hook: "STRING.chr",
        entry: "kk:t174-chr-off-range",
        representative: &[RowArgument::Literal("INT.Int", "-1")],
    },
    HookNoValueRow {
        hook: "STRING.ord",
        entry: "kk:t174-chr-off-range",
        representative: &[RowArgument::Literal("STRING.String", "ab")],
    },
    // `.Map [K]`, whatever K.
    HookNoValueRow {
        hook: "MAP.lookup",
        entry: "kk:t37-map-lookup-missing",
        representative: &[RowArgument::Unit("MAP.Map", "MAP.unit"), RowArgument::Any],
    },
];

/// The settled no-value row of `hook`'s registry ([`HOOK_NO_VALUE_ROWS`]) whose point meets the
/// carriers of `symbol`'s argument sorts in every model, with that point as an application of
/// `symbol` where every argument is built: `None` where no row of the hook meets them. An
/// argument sort that does not carry the hook's domain (a sort named `SortInt` with no hook,
/// kk:t405-hook-attribute (2)) meets no row: the hook states nothing there.
fn registry_no_value(
    loaded: &BackendDefinition,
    symbol: &std::sync::Arc<k_rust_backend::term::Symbol>,
    hook: &str,
) -> Option<(&'static HookNoValueRow, Option<Term>)> {
    let sort_hook = |sort: &BackendSort| match sort.node() {
        SortNode::Application { name, arguments } if arguments.is_empty() => {
            loaded.sorts().get(name)?.hook.as_deref().map(str::to_owned)
        }
        SortNode::Application { .. } | SortNode::Variable(_) => None,
    };
    HOOK_NO_VALUE_ROWS
        .iter()
        .filter(|row| row.hook == hook && row.representative.len() == symbol.argument_sorts.len())
        .find_map(|row| {
            let mut arguments = Vec::new();
            for (argument, sort) in row.representative.iter().zip(&symbol.argument_sorts) {
                let built = match argument {
                    RowArgument::Literal(domain, text) => {
                        if sort_hook(sort).as_deref() != Some(*domain) {
                            return None;
                        }
                        loaded.domain_value(*sort, *text).ok()
                    }
                    RowArgument::Unit(domain, unit) => {
                        if sort_hook(sort).as_deref() != Some(*domain) {
                            return None;
                        }
                        loaded
                            .symbols()
                            .values()
                            .find(|candidate| {
                                candidate.attributes.hook.as_deref() == Some(*unit)
                                    && candidate.argument_sorts.is_empty()
                                    && candidate.sort_variables.is_empty()
                                    && candidate.result_sort == *sort
                            })
                            .map(|unit| {
                                Term::application(unit.clone(), Vec::<BackendSort>::new(), vec![])
                            })
                    }
                    // Not shown to meet without an element of the sort.
                    RowArgument::Any => Some(
                        k_rust_backend::hook_laws::generated_values(loaded, *sort)?
                            .first()?
                            .clone(),
                    ),
                };
                arguments.push(built);
            }
            let application = arguments
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .map(|arguments| {
                    Term::application(symbol.clone(), Vec::<BackendSort>::new(), arguments)
                });
            Some((row, application))
        })
}

/// The first ground application of the hooked `symbol`, its arguments among the generated values
/// of their sorts ([`hooked_existence_sentences`]), whose evaluation `refute` finds giving that
/// application no value, printed, with the readings the refutation rests on; `None` where none
/// is found among the tuples searched.
fn hooked_no_value_witness(
    loaded: &BackendDefinition,
    symbol: &std::sync::Arc<k_rust_backend::term::Symbol>,
    refute: &dyn Fn(&Term) -> Refutations,
) -> Option<(String, Vec<ParameterReading>)> {
    let arity = symbol.argument_sorts.len();
    // The values per argument, so that their product stays within the bound: 8, 8, 6, 4, 3, 2, 2.
    let per_argument = match arity {
        0 | 1 => 8,
        2 => 6,
        3 => 4,
        4 => 3,
        5 | 6 => 2,
        _ => return None,
    };
    let candidates: Vec<Vec<Term>> = symbol
        .argument_sorts
        .iter()
        .map(|sort| {
            k_rust_backend::hook_laws::generated_values(loaded, *sort)
                .map(|values| values.iter().take(per_argument).cloned().collect())
        })
        .collect::<Option<_>>()?;
    let mut indices = vec![0_usize; arity];
    for _ in 0..HOOKED_EXISTENCE_TUPLES {
        let arguments = indices
            .iter()
            .zip(&candidates)
            .map(|(index, values)| values[*index].clone())
            .collect();
        let application = Term::application(symbol.clone(), Vec::<BackendSort>::new(), arguments);
        let (refutations, readings) = refute(&application);
        if refutes_symbol(&refutations, symbol) {
            return Some((print_backend_term(&application), readings));
        }
        // The next tuple, the last argument fastest; past the last one the search ends.
        let mut position = arity;
        loop {
            let at = position.checked_sub(1)?;
            position = at;
            indices[at] += 1;
            if indices[at] < candidates[at].len() {
                break;
            }
            indices[at] = 0;
        }
    }
    None
}

/// The `total` claims the evaluation of a ground instance refutes, with the readings the
/// evaluation took ([`existence_witness`]'s `refute`).
type Refutations = (Vec<ContradictedTotal>, Vec<ParameterReading>);

/// The witness at which the evaluation of an instance of `rule`'s left side, each variable at
/// one of its two `literals`, gives an application of a symbol whose existence sentence is
/// written (`exists`) no value, where one does ([`existence_sentences`]), with whether that no
/// value is an equation's `ensures` refuted (`NoValueSource::EquationCondition`), and the readings
/// the refutation rests on. `refute` gives an instance's refutations and the readings they rest
/// on: [`BackendDefinition::ground_total_refutations`], resting on none, for the whole text's
/// reading ([`existence_sentences`]); a run's mode for [`existence_no_model_resting`].
fn existence_witness(
    rule: &k_rust_backend::rule::RewriteRule,
    variables: &[(BackendVariable, [Term; 2])],
    exists: &dyn Fn(&str) -> bool,
    refute: &dyn Fn(&Term) -> Refutations,
    evaluated: &mut BTreeSet<Term>,
) -> Option<(String, bool, Vec<ParameterReading>)> {
    let print =
        |term: &Term| Printer::compact().print_pattern(&k_rust_backend::externalize::term(term));
    (0..1_u32 << variables.len()).find_map(|bits| {
        let valuation: Substitution = variables
            .iter()
            .enumerate()
            .map(|(index, (variable, literals))| {
                (
                    variable.clone(),
                    literals[usize::from((bits >> index) & 1 == 1)].clone(),
                )
            })
            .collect();
        let instance = substitute(&rule.lhs, &valuation);
        if !evaluated.insert(instance.clone()) {
            return None;
        }
        let (refutations, readings) = refute(&instance);
        refutations
            .into_iter()
            .find(|refuted| exists(refuted.symbol()))
            .map(|refuted| {
                (
                    format!(
                        "at {}, whose evaluation gives {} no value by {} against {}'s existence \
                         sentence",
                        print(&instance),
                        print(&refuted.application),
                        refuted.rule_id,
                        refuted.symbol()
                    ),
                    refuted.source == k_rust_backend::simplify::NoValueSource::EquationCondition,
                    readings,
                )
            })
    })
}

/// An existence sentence of the text's own decided false only under readings of KCore's
/// parameters ([`existence_no_model_resting`]): the theory has no model under them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExistenceResting {
    /// The sentence and its witness, as the whole text's answer names a sentence decided false,
    /// one finding per entry as there ([`existence_sentences`]): kk:t836-written-facts-no-denotation
    /// (c), and kk:t190-eq-ens-total beside it where the no value is an `ensures` refuted.
    pub sentences: Vec<FalseSentence>,
    /// The readings the witness rests on, sorted, each once; never empty.
    pub readings: Vec<ParameterReading>,
}

impl ExistenceResting {
    /// The entries of the no model: each finding's.
    #[must_use]
    pub fn entries(&self) -> BTreeSet<&'static str> {
        self.sentences
            .iter()
            .flat_map(FalseSentence::entries)
            .collect()
    }
}

impl fmt::Display for ExistenceResting {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, sentence) in self.sentences.iter().enumerate() {
            if index > 0 {
                write!(formatter, "; ")?;
            }
            write!(formatter, "{sentence}")?;
        }
        Ok(())
    }
}

/// The first existence sentence of the theory of `module` in `definition`, as `loaded` reads it,
/// that the evaluation of an instance decides false only under readings: the instance is
/// searched as [`existence_sentences`] searches it, and evaluated reading KCore's parameters as a
/// default-mode run under `named` reads them
/// ([`BackendDefinition::total_refutations_by_default`]). The witness rests on the readings that
/// evaluation took, so a run under them answers the theory's no model, and a strict run that
/// names them not stops at their points (`crate::direct_answer::theory_no_model`).
///
/// `None` where no instance is refuted so, and where some instance of an existence equation is
/// refuted resting on no reading: that no model is the whole text's under every reading
/// ([`read_sentences`]), not one resting on a reading. An `ensures` refuted by a clash that only
/// `constructor{}()` states, at a constructor the `ensures` equates
/// (`definition::ensures_side_heads`), is found here, resting on kk:t396's
/// `constructors-unless-equated`.
#[must_use]
pub fn existence_no_model_resting(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
    named: &NamedReadings,
) -> Option<ExistenceResting> {
    let modules = closure(definition, module);
    let errata_declarations = errata::Declarations::indexed(definition);
    let theory = theory_axioms(&errata_declarations, &modules);
    let exists = |symbol: &str| theory.iter().any(|axiom| written_existence(axiom, symbol));
    let refute = |instance: &Term| {
        let free = loaded.ground_total_refutations(instance);
        if free.iter().any(|refuted| exists(refuted.symbol())) {
            return (free, Vec::new());
        }
        loaded.total_refutations_by_default(instance, named.clone())
    };
    let mut evaluated = BTreeSet::<Term>::new();
    let mut resting = None;
    for (rule, symbol) in existence_equations(loaded, &exists) {
        let variables: Option<Vec<(BackendVariable, [Term; 2])>> = rule
            .lhs
            .attributes()
            .variables
            .iter()
            .map(|variable| Some((variable.clone(), hook_literals(loaded, &variable.sort)?)))
            .collect();
        let Some(variables) = variables.filter(|variables| variables.len() <= HOOK_VARIABLES)
        else {
            continue;
        };
        let Some((witness, by_condition, readings)) =
            existence_witness(rule, &variables, &exists, &refute, &mut evaluated)
        else {
            continue;
        };
        // A refutation resting on no reading is the whole text's no model.
        if readings.is_empty() {
            return None;
        }
        if resting.is_some() {
            continue;
        }
        let sentence = format!(
            "the equation {} at {}",
            axiom_name(&rule.attributes),
            symbol
        );
        let finding = |entry| FalseSentence {
            form: UndecidedForm::ExistenceNoValue,
            entry,
            ingredient: None,
            apartness: &[],
            sentence: sentence.clone(),
            witness: witness.clone(),
        };
        resting = Some(ExistenceResting {
            sentences: by_condition
                .then(|| finding(EXISTENCE_ENTRY))
                .into_iter()
                .chain([finding(WRITTEN_FACTS_ENTRY)])
                .collect(),
            readings,
        });
    }
    resting
}

/// Two literals of `sort`, a sort declared with a builtin domain's hook, that the backend proves
/// different values ([`APART_LITERALS`]): elements of the sort by its hook (kk:t405-hook-attribute
/// D, [ruling.kore] (3)).
fn hook_literals(loaded: &BackendDefinition, sort: &BackendSort) -> Option<[Term; 2]> {
    let SortNode::Application { name, .. } = sort.node() else {
        return None;
    };
    let hook = loaded.sorts().get(name)?.hook.as_deref()?;
    let [one, other] = APART_LITERALS.iter().find(|(domain, _)| *domain == hook)?.1;
    let (Ok(first), Ok(second)) = (
        loaded.domain_value(*sort, one),
        loaded.domain_value(*sort, other),
    ) else {
        return None;
    };
    first
        .structurally_distinct_after_normalization(&second)
        .then_some([first, second])
}

/// How a report names an axiom (k-rust-a8's rule (b) of 2026-12-03): by its unique id where it
/// carries one that picks it out alone ([`RuleAttributes::identifier`]); otherwise by `UNKNOWN`
/// beside what the text fixes of its first sentence, its written position where the sentence
/// carries one and its module and sentence index. A definition's `UNIQUE_ID`s and labels each
/// name one axiom, and no two sentences share a module and an index, so no two axioms a report
/// names share a name.
fn axiom_name(attributes: &RuleAttributes) -> String {
    if let Some(id) = attributes.identifier() {
        return id.to_owned();
    }
    let origin = attributes.origins.first();
    let position = origin.and_then(|origin| origin.written_position());
    let sentence = origin
        .and_then(|origin| origin.sentence.as_ref())
        .map(|(module, index)| format!("sentence {index} of module {module}"));
    match (position, sentence) {
        (Some(position), Some(sentence)) => {
            format!("{} (at {position}, {sentence})", attributes.unique_id)
        }
        (Some(position), None) => format!("{} (at {position})", attributes.unique_id),
        (None, Some(sentence)) => format!("{} ({sentence})", attributes.unique_id),
        (None, None) => attributes.unique_id.clone(),
    }
}

/// The symbol a pattern applies at its root, under the `\and` with `\top` and the `\equals`
/// a written left side may carry.
fn root_symbol(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
        Pattern::And { arguments, .. } => arguments.iter().find_map(root_symbol),
        _ => None,
    }
}

/// The collection form: the equations carrying an algebraic attribute, which the load does not
/// read, rooted at a hooked symbol, that are none of kk:t34-collection-values [ruling.kore]
/// (2)(b)'s sentences and that no erratum's ruling leaves out.
fn algebraic_sentences(
    definition: &Definition,
    laws: &CollectionLaws,
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    claims: &BTreeSet<&str>,
) -> Vec<Found> {
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if !["assoc", "comm", "idem", "unit"]
                .iter()
                .any(|key| has_attribute(attributes, key))
            {
                continue;
            }
            let Pattern::Equals { left, right, .. } = pattern.as_ref() else {
                continue;
            };
            let roots: Vec<&str> = [left.as_ref(), right.as_ref()]
                .into_iter()
                .filter_map(|side| match side {
                    Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
                    _ => None,
                })
                .collect();
            let hooked = roots.iter().copied().find(|root| {
                declarations
                    .get(root)
                    .is_some_and(|declared| declared.hooked)
            });
            let Some(root) = hooked else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            let form = match laws.concatenation_commutes(root) {
                Some(commutes) => {
                    if is_collection_law(laws, root, commutes, left, right)
                        || is_collection_law(laws, root, commutes, right, left)
                    {
                        continue;
                    }
                    // Idempotency at a cell Set collection's concatenation: t207 [ruling.kore]
                    // (3)'s held-open sentence, resting on t207 (5) (k-rust-a8's corrected ruling
                    // (2) of 2026-12-02). At the library's Set sort it is t35's erratum, left out
                    // above; at any other sort it is measured below.
                    let cell_set =
                        errata::set_concatenation_idempotency(errata_declarations, sentence)
                            .is_some_and(|sort| cell_collection_sort(definition, sort));
                    if cell_set {
                        UndecidedForm::CellSetIdempotence
                    } else if commutes && is_idempotence(root, left, right) {
                        UndecidedForm::CollectionIdempotence
                    } else {
                        UndecidedForm::CollectionLaw
                    }
                }
                None => {
                    // A sentence of the theory like any other, whatever its attribute is read to
                    // say (kk:t398-hooked-algebraic-attribute (1)): true of the hook's values at
                    // every argument, it adds nothing (its (2)).
                    if hooked_law_holds(loaded, claims, root, left, right) {
                        continue;
                    }
                    UndecidedForm::HookAlgebraic
                }
            };
            let verdict = match form {
                UndecidedForm::CollectionLaw
                    if laws.concatenation_commutes(root) == Some(false) =>
                {
                    list_sentence_false(laws, loaded, modules, root, left, right)
                }
                UndecidedForm::HookAlgebraic => hooked_sentence_false(loaded, claims, left, right),
                UndecidedForm::CollectionIdempotence => {
                    map_idempotence_false(definition, laws, declarations, root)
                }
                _ => None,
            }
            .map(|witness| (HOOK_SENTENCE_ENTRY, witness));
            found.push((
                UndecidedSentence {
                    form,
                    sentence: format!(
                        "the axiom {} of the module {}",
                        Printer::compact().print_pattern(pattern),
                        module.name
                    ),
                },
                verdict,
            ));
        }
    }
    found
}

/// An algebraic law by its form: what a sentence `left = right` at a symbol `f` states, with its
/// variables distinct element variables, each at the place the law names.
enum AlgebraicLaw<'a> {
    /// `f(f(A, B), C) = f(A, f(B, C))`.
    Associativity,
    /// `f(A, B) = f(B, A)`.
    Commutativity,
    /// `f(A, A) = A`.
    Idempotency,
    /// `f(u, A) = A` or `f(A, u) = A`, `u` a constant. Every identity of [`HOOK_LAWS`] is one on
    /// both sides, so the side is not kept.
    Unit(&'a Pattern),
}

impl<'a> AlgebraicLaw<'a> {
    /// The law `left = right` states at `symbol`, read in either orientation; `None` where it is
    /// of no law's form. The form alone is read, never the sentence's attribute: the sentence is
    /// what the theory holds (kk:t398-hooked-algebraic-attribute (1)).
    fn of(symbol: &str, left: &'a Pattern, right: &'a Pattern) -> Option<Self> {
        Self::oriented(symbol, left, right).or_else(|| Self::oriented(symbol, right, left))
    }

    fn oriented(symbol: &str, left: &'a Pattern, right: &'a Pattern) -> Option<Self> {
        let operands = |pattern: &'a Pattern| match pattern {
            Pattern::Application {
                symbol: applied,
                arguments,
            } if applied.name == symbol && applied.sort_parameters.is_empty() => {
                match arguments.as_slice() {
                    [first, second] => Some((first, second)),
                    _ => None,
                }
            }
            _ => None,
        };
        let variable = |pattern: &'a Pattern| match pattern {
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => Some(variable),
            _ => None,
        };
        let (first, second) = operands(left)?;
        if let Some(only) = variable(right) {
            if variable(first) == Some(only) && variable(second) == Some(only) {
                return Some(Self::Idempotency);
            }
            let constant = |pattern: &'a Pattern| {
                matches!(pattern, Pattern::Application { symbol, arguments }
                    if arguments.is_empty() && symbol.sort_parameters.is_empty())
                .then_some(pattern)
            };
            if variable(second) == Some(only)
                && let Some(unit) = constant(first)
            {
                return Some(Self::Unit(unit));
            }
            if variable(first) == Some(only)
                && let Some(unit) = constant(second)
            {
                return Some(Self::Unit(unit));
            }
            return None;
        }
        let (third, fourth) = operands(right)?;
        let (a, b) = (variable(first), variable(second));
        if let (Some(a), Some(b)) = (a, b) {
            return (a != b && variable(third) == Some(b) && variable(fourth) == Some(a))
                .then_some(Self::Commutativity);
        }
        // f(f(A, B), C) = f(A, f(B, C)).
        let (inner_first, inner_second) = operands(first)?;
        let (outer_second, outer_third) = operands(fourth)?;
        let names = [
            variable(inner_first)?,
            variable(inner_second)?,
            variable(second)?,
        ];
        (names[0] != names[1]
            && names[1] != names[2]
            && names[0] != names[2]
            && variable(third) == Some(names[0])
            && variable(outer_second) == Some(names[1])
            && variable(outer_third) == Some(names[2]))
        .then_some(Self::Associativity)
    }
}

/// The hooks whose operation satisfies algebraic laws at every argument, each with the sort hook
/// of its domain, whether it is associative, commutative and idempotent, and its identity element
/// as a literal of that domain, where it has one. Each row is a fact of the operation the hook
/// names alone (kk:t193-hook-eq-user, kk:t405-hook-attribute A): the sum and the product of
/// integers are associative and commutative, with identities 0 and 1; the maximum and the
/// minimum are associative, commutative and idempotent, with no identity among the integers;
/// conjunction and disjunction of truth values are associative, commutative and idempotent, with
/// identities true and false; the concatenation of strings is associative, with the empty string
/// as its identity on both sides, and does not commute. The bitwise and of integers
/// (kk:t452-int-bitwise-twos-complement, settled) is associative, commutative and idempotent,
/// with identity -1: t452 defines X &Int Y as the integer whose bit k is the and of bit k of X
/// and bit k of Y, for every k, with no width; bit k of (X&Y)&Z is (x_k∧y_k)∧z_k = x_k∧(y_k∧z_k),
/// so the law holds at every argument. By the same bitwise line x_k∧y_k = y_k∧x_k and
/// x_k∧x_k = x_k, and two integers with the same bits are one (t452 reason (4)). A negative X has
/// bit 1 at every k with 2^k >= -X (t452's statement), so -1 has bit 1 at every k >= 0, and bit k
/// of -1 &Int Y is 1∧y_k = y_k: the identity on both sides, by commutativity (t452's point
/// -1 &Int 2^70 = 2^70). That identity has no pin: a unit law's constant is a nullary symbol
/// (`AlgebraicLaw`), and no text at hand writes one evaluating to -1 (a8 2026-12-04: record the
/// law without a pin). A hook not listed decides no law true.
const HOOK_LAWS: [HookLaws; 8] = [
    HookLaws::new("INT.add", "INT.Int", [true, true, false], Some("0")),
    HookLaws::new("INT.mul", "INT.Int", [true, true, false], Some("1")),
    HookLaws::new("INT.max", "INT.Int", [true, true, true], None),
    HookLaws::new("INT.min", "INT.Int", [true, true, true], None),
    HookLaws::new("INT.and", "INT.Int", [true, true, true], Some("-1")),
    HookLaws::new("BOOL.and", "BOOL.Bool", [true, true, true], Some("true")),
    HookLaws::new("BOOL.or", "BOOL.Bool", [true, true, true], Some("false")),
    HookLaws::new(
        "STRING.concat",
        "STRING.String",
        [true, false, false],
        Some(""),
    ),
];

/// A row of [`HOOK_LAWS`].
struct HookLaws {
    hook: &'static str,
    domain: &'static str,
    associative: bool,
    commutative: bool,
    idempotent: bool,
    identity: Option<&'static str>,
}

impl HookLaws {
    /// The row of `hook`, of the domain whose sort hook is `domain`, with whether it is
    /// associative, commutative and idempotent, in that order, and its identity.
    const fn new(
        hook: &'static str,
        domain: &'static str,
        [associative, commutative, idempotent]: [bool; 3],
        identity: Option<&'static str>,
    ) -> Self {
        Self {
            hook,
            domain,
            associative,
            commutative,
            idempotent,
            identity,
        }
    }
}

/// Whether `left = right`, an algebraic sentence at the hooked symbol `symbol` of no collection,
/// is true of the hook's values at every argument: it is one of [`AlgebraicLaw`]'s forms, and the
/// hook's operation satisfies that law ([`HOOK_LAWS`]) at the signature at which the hook gives
/// `symbol` its values (`symbol` without sort parameters, at `(S, S) : S` with `S` declared with
/// the sort hook of the hook's domain: kk:t405-hook-attribute [ruling.kore] (2)'s test). For a
/// unit law, the constant evaluates, by the text's equations and hooks and no claim, to the
/// operation's identity. Such a sentence is true of the values and adds nothing
/// (kk:t398-hooked-algebraic-attribute (2)).
fn hooked_law_holds(
    loaded: &BackendDefinition,
    claims: &BTreeSet<&str>,
    symbol: &str,
    left: &Pattern,
    right: &Pattern,
) -> bool {
    let Some(law) = AlgebraicLaw::of(symbol, left, right) else {
        return false;
    };
    let Some(declared) = loaded.symbols().get(symbol) else {
        return false;
    };
    let Some(hook) = declared.attributes.hook.as_deref() else {
        return false;
    };
    let Some(laws) = HOOK_LAWS.iter().find(|laws| laws.hook == hook) else {
        return false;
    };
    let sort = declared.result_sort;
    let SortNode::Application { name, .. } = sort.node() else {
        return false;
    };
    if !declared.sort_variables.is_empty()
        || declared.argument_sorts.as_slice() != [sort, sort]
        || loaded
            .sorts()
            .get(name)
            .and_then(|info| info.hook.as_deref())
            != Some(laws.domain)
    {
        return false;
    }
    match law {
        AlgebraicLaw::Associativity => laws.associative,
        AlgebraicLaw::Commutativity => laws.commutative,
        AlgebraicLaw::Idempotency => laws.idempotent,
        AlgebraicLaw::Unit(unit) => {
            let Some(identity) = laws.identity else {
                return false;
            };
            let (Ok(expected), Ok(unit)) = (
                loaded.domain_value(sort, identity),
                loaded.admit_unverified(unit, &[]).internalize_term(),
            ) else {
                return false;
            };
            ground_value(loaded, claims, &unit).is_some_and(|value| value == expected)
        }
    }
}

/// The value laws of integer hooks that hold where a premise over their arguments does, each a
/// fact of the operation the hook names (kk:t405-hook-attribute A) stated by the settled entry it
/// cites; a sibling of [`HOOK_LAWS`], whose laws hold at every argument. The domain table
/// (`builtin::HOST_HOOK_DOMAINS`) states where an application has a value; this one states which
/// value it has there, two kinds of fact in two tables.
///
/// - `A modInt B = A` and `A %Int B = A` where `0 <= A` and `A < B`: then `B > 0`, so `B` is not
///   0 and `|B| = B`. The Euclidean remainder is the one `r` in `0 .. |B| - 1` with `A = q B + r`
///   (kk:t31-int-division), and `q = 0`, `r = A` is such a pair; the truncated quotient `A /Int B`
///   is 0, as `0 <= A / B < 1`, so `A %Int B = A -Int B *Int 0 = A` (t31).
/// - `X <<Int 0 = X` and `X >>Int 0 = X`, with no premise: at the count 0, which is `>= 0`, the
///   shifts are `X` times `2^0` and the floor of `X / 2^0` (kk:t200-int-shift-log2).
/// - `0 <<Int N = 0` and `0 >>Int N = 0` where `N >= 0`: `0` times `2^N` and the floor of
///   `0 / 2^N` (t200).
const CONDITIONAL_VALUE_LAWS: [ConditionalValueLaw; 6] = [
    ConditionalValueLaw::new(
        "INT.emod",
        ValueLawForm::BelowDivisor,
        "kk:t31-int-division",
    ),
    ConditionalValueLaw::new(
        "INT.tmod",
        ValueLawForm::BelowDivisor,
        "kk:t31-int-division",
    ),
    ConditionalValueLaw::new("INT.shl", ValueLawForm::CountZero, "kk:t200-int-shift-log2"),
    ConditionalValueLaw::new("INT.shr", ValueLawForm::CountZero, "kk:t200-int-shift-log2"),
    ConditionalValueLaw::new(
        "INT.shl",
        ValueLawForm::ZeroShifted,
        "kk:t200-int-shift-log2",
    ),
    ConditionalValueLaw::new(
        "INT.shr",
        ValueLawForm::ZeroShifted,
        "kk:t200-int-shift-log2",
    ),
];

/// A row of [`CONDITIONAL_VALUE_LAWS`]: a hook of the integers, its law, and the entry that
/// states it.
struct ConditionalValueLaw {
    hook: &'static str,
    form: ValueLawForm,
    entry: &'static str,
}

impl ConditionalValueLaw {
    const fn new(hook: &'static str, form: ValueLawForm, entry: &'static str) -> Self {
        Self { hook, form, entry }
    }
}

/// The form of a value law of [`CONDITIONAL_VALUE_LAWS`] at a symbol `f`, its variables distinct
/// element variables and `0` the integer zero, with its premise.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ValueLawForm {
    /// `f(A, B) = A` where `0 <= A` and `A < B`.
    BelowDivisor,
    /// `f(A, 0) = A`, no premise.
    CountZero,
    /// `f(0, B) = 0` where `0 <= B`.
    ZeroShifted,
}

/// The entry stating the law, where the simplification equation `left = right requires requires`,
/// at a symbol hooked with an integer hook of [`CONDITIONAL_VALUE_LAWS`], is one of that hook's
/// value laws whose premise `requires` implies: `left` the application of a symbol without sort parameters at
/// `(S, S) : S`, `S` declared with the sort hook `INT.Int` (the signature at which the hook gives
/// the symbol its values, as [`hooked_law_holds`] checks it), of the law's form, and each
/// conjunct of the premise shown by the integer readers from `requires`
/// (`confluence::conditions::implied_by_integers`, which take no reading). At every valuation at
/// which `requires` holds, the premise holds, and the law gives both sides one value: the
/// equation is true of the hook's values there and adds nothing. A premise not shown leaves the
/// equation to the other deciders. `requires` is read under the axiom's `sort_parameters`, which
/// it may name.
fn conditional_value_law_holds(
    loaded: &BackendDefinition,
    sort_parameters: &[k_rust_backend::term::Name],
    requires: &Pattern,
    left: &Term,
    right: &Term,
) -> Option<&'static str> {
    let TermKind::Application {
        symbol, arguments, ..
    } = left.kind()
    else {
        return None;
    };
    let hook = symbol.attributes.hook.as_deref()?;
    let sort = symbol.result_sort;
    let SortNode::Application { name, .. } = sort.node() else {
        return None;
    };
    if !symbol.sort_variables.is_empty()
        || symbol.argument_sorts.as_slice() != [sort, sort]
        || loaded
            .sorts()
            .get(name)
            .and_then(|info| info.hook.as_deref())
            != Some("INT.Int")
    {
        return None;
    }
    let [first, second] = arguments.as_slice() else {
        return None;
    };
    let variable = |term: &Term| match term.kind() {
        TermKind::Variable(variable)
            if variable.kind == k_rust_backend::term::VariableKind::Element =>
        {
            Some(variable.clone())
        }
        _ => None,
    };
    let zero = |term: &Term| {
        matches!(term.kind(), TermKind::DomainValue { sort: at, value }
            if *at == sort
                && value
                    .as_utf8()
                    .ok()
                    .and_then(never_paired::integer)
                    .is_some_and(|value| value == num_bigint::BigInt::default()))
    };
    let compare = |hook: &str, left: &Term, right: &Term| {
        k_rust_backend::definedness::int_comparison(loaded, hook, left, right)
    };
    CONDITIONAL_VALUE_LAWS
        .iter()
        .filter(|law| law.hook == hook)
        .find_map(|law| {
            let premise = match law.form {
                ValueLawForm::BelowDivisor => {
                    let (a, b) = (variable(first)?, variable(second)?);
                    if a == b || variable(right) != Some(a) {
                        return None;
                    }
                    let zero = loaded.domain_value(sort, "0").ok()?;
                    vec![
                        compare("INT.le", &zero, first)?,
                        compare("INT.lt", first, second)?,
                    ]
                }
                ValueLawForm::CountZero => {
                    let a = variable(first)?;
                    if !zero(second) || variable(right) != Some(a) {
                        return None;
                    }
                    Vec::new()
                }
                ValueLawForm::ZeroShifted => {
                    variable(second)?;
                    if !zero(first) || !zero(right) {
                        return None;
                    }
                    let zero = loaded.domain_value(sort, "0").ok()?;
                    vec![compare("INT.le", &zero, second)?]
                }
            };
            if premise.is_empty() {
                return Some(law.entry);
            }
            let (known, _) = loaded
                .admit_unverified(requires, sort_parameters)
                .internalize_predicate()
                .ok()?;
            premise
                .iter()
                .all(|conjunct| {
                    k_rust_backend::confluence::conditions::implied_by_integers(
                        loaded,
                        std::slice::from_ref(&known),
                        conjunct,
                    )
                })
                .then_some(law.entry)
        })
}

/// The value laws of hooks that hold at every argument and are of no algebraic law's form, each a
/// fact of the operation the hook names (kk:t405-hook-attribute A) stated by the settled entry it
/// cites; a sibling of [`HOOK_LAWS`] and [`CONDITIONAL_VALUE_LAWS`]. The table implements those
/// entries and is no authority of its own: a hook value is read here only where an entry states it.
///
/// - `IO.log` and `IO.traceTerm` have the value `.K` at every argument
///   (kk:t740-io-logtofile-trace-unit, settled, form hook-value): "#logToFile(N, V) is .K at every
///   two strings N and V, the empty string included. #trace(I) is .K at every KItem I. #traceK(K)
///   is .K at every K: at one item, at .K and at a sequence of several items." The writing to a
///   file and the printing are effects, not values (t740 (2)), so the value is `.K` whatever they
///   are. The law is read at distinct variables only: at each valuation a variable denotes an
///   element of its sort, an argument t740 gives the value `.K`; an argument that may have no
///   value is kk:t30-hooks-strict's point (t740 (6)), not this law's.
/// - `c *Int K ==Int c *Int K' = K ==Int K'` for an integer literal `c` other than 0, `*Int` hooked
///   `INT.mul` and `==Int` hooked `INT.eq`: `*Int` is the product of two integers
///   (kk:t237-hook-eq-owed (3), domains.md:1232, settled), on the unbounded integers (t405 D), and
///   `==Int` is their equality. The integers form an integral domain: `c k = c k'` gives
///   `c (k - k') = 0`, and with `c != 0` that gives `k - k' = 0`, so `k = k'`; conversely `k = k'`
///   gives `c k = c k'`. So the two `==Int` have one truth value at every valuation. The product
///   commutes (`HOOK_LAWS`), so `c` is read on either side of each product. A `c` that may be 0
///   is no case of the law: at `c = 0` the left side is true at every `K` and `K'`.
const HOOK_VALUE_LAWS: [HookValueLaw; 3] = [
    HookValueLaw::new(
        "IO.log",
        HookValueForm::UnitValue,
        "kk:t740-io-logtofile-trace-unit",
    ),
    HookValueLaw::new(
        "IO.traceTerm",
        HookValueForm::UnitValue,
        "kk:t740-io-logtofile-trace-unit",
    ),
    HookValueLaw::new(
        "INT.eq",
        HookValueForm::ProductCancellation,
        "kk:t237-hook-eq-owed",
    ),
];

/// A row of [`HOOK_VALUE_LAWS`]: the hook of the equation's head, its law, and the entry that
/// states it.
struct HookValueLaw {
    hook: &'static str,
    form: HookValueForm,
    entry: &'static str,
}

impl HookValueLaw {
    const fn new(hook: &'static str, form: HookValueForm, entry: &'static str) -> Self {
        Self { hook, form, entry }
    }
}

/// The form of a value law of [`HOOK_VALUE_LAWS`] at a head `f`, its variables distinct element
/// variables.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum HookValueForm {
    /// `f(X1, ..., Xn) = .K`, `f` at the library's sorts: `(S, S) : K` with `S` hooked
    /// `STRING.String` for `IO.log`, `(KItem) : K` or `(K) : K` for `IO.traceTerm`.
    UnitValue,
    /// `f(c * K, c * K') = f(K, K')`, `f` at `(S, S) : B`, `*` hooked `INT.mul` at `(S, S) : S`,
    /// `S` hooked `INT.Int`, `c` one integer literal other than 0 in both products, on either side.
    ProductCancellation,
}

/// The entry stating the law, where the simplification equation `left = right` is one of the
/// value laws of [`HOOK_VALUE_LAWS`] at its head's hook. Each holds at every valuation of its
/// variables, so the equation is true of the hooks' values whatever its `requires` narrows, and
/// adds nothing.
fn hook_value_law_holds(
    loaded: &BackendDefinition,
    left: &Term,
    right: &Term,
) -> Option<&'static str> {
    let TermKind::Application {
        symbol, arguments, ..
    } = left.kind()
    else {
        return None;
    };
    if !symbol.sort_variables.is_empty() {
        return None;
    }
    let hook = symbol.attributes.hook.as_deref()?;
    let sort_hook = |sort: &k_rust_backend::term::Sort| match sort.node() {
        SortNode::Application { name, .. } => loaded
            .sorts()
            .get(name)
            .and_then(|info| info.hook.as_deref()),
        SortNode::Variable(_) => None,
    };
    let sort_named = |sort: &k_rust_backend::term::Sort, wanted: &str| matches!(sort.node(), SortNode::Application { name, .. } if &**name == wanted);
    let variable = |term: &Term| match term.kind() {
        TermKind::Variable(variable)
            if variable.kind == k_rust_backend::term::VariableKind::Element =>
        {
            Some(variable.clone())
        }
        _ => None,
    };
    let distinct_variables = |terms: &[Term]| {
        let variables: Option<Vec<_>> = terms.iter().map(variable).collect();
        variables.is_some_and(|variables| {
            variables
                .iter()
                .enumerate()
                .all(|(at, one)| variables[..at].iter().all(|other| other != one))
        })
    };
    let law = HOOK_VALUE_LAWS.iter().find(|law| law.hook == hook)?;
    let holds = match law.form {
        HookValueForm::UnitValue => {
            let result = symbol.result_sort;
            let at_library_sorts = sort_named(&result, "SortK")
                && match hook {
                    "IO.log" => {
                        symbol.argument_sorts.len() == 2
                            && symbol
                                .argument_sorts
                                .iter()
                                .all(|sort| sort_hook(sort) == Some("STRING.String"))
                    }
                    _ => {
                        matches!(symbol.argument_sorts.as_slice(), [only]
                            if *only == result || sort_named(only, "SortKItem"))
                    }
                };
            let unit = matches!(right.kind(), TermKind::Application {
                    symbol: unit, arguments: none, ..
                } if &*unit.name == "dotk" && none.is_empty() && unit.result_sort == result);
            at_library_sorts && unit && distinct_variables(arguments)
        }
        HookValueForm::ProductCancellation => {
            let [first, second] = arguments.as_slice() else {
                return None;
            };
            let [domain, domain_again] = symbol.argument_sorts.as_slice() else {
                return None;
            };
            if domain != domain_again || sort_hook(domain) != Some("INT.Int") {
                return None;
            }
            let domain = *domain;
            // The literal and the variable of a product `c * K` or `K * c`.
            let product = |term: &Term| {
                let TermKind::Application {
                    symbol: times,
                    arguments,
                    ..
                } = term.kind()
                else {
                    return None;
                };
                if times.attributes.hook.as_deref() != Some("INT.mul")
                    || !times.sort_variables.is_empty()
                    || times.argument_sorts.as_slice() != [domain, domain]
                    || times.result_sort != domain
                {
                    return None;
                }
                let literal = |term: &Term| match term.kind() {
                    TermKind::DomainValue { sort, value } if *sort == domain => {
                        value.as_utf8().ok().and_then(never_paired::integer)
                    }
                    _ => None,
                };
                match arguments.as_slice() {
                    [factor, operand] | [operand, factor] if literal(factor).is_some() => {
                        Some((literal(factor)?, operand.clone()))
                    }
                    _ => None,
                }
            };
            let (Some((c, k)), Some((c_again, k_again))) = (product(first), product(second)) else {
                return None;
            };
            let cancelled = matches!(right.kind(), TermKind::Application {
                    symbol: equal, arguments, ..
                } if equal.name == symbol.name
                    && (arguments.as_slice() == [k.clone(), k_again.clone()]
                        || arguments.as_slice() == [k_again.clone(), k.clone()]));
            c == c_again
                && c != num_bigint::BigInt::default()
                && distinct_variables(&[k.clone(), k_again.clone()])
                && cancelled
        }
    };
    holds.then_some(law.entry)
}

/// The value every model gives the ground `term`: the evaluation's result where it reaches a
/// domain value by the text's equations and hooks and applies no claim
/// ([`BackendDefinition::ground_evaluation`]). Each step it took is then an axiom of the text or
/// the value a hook gives (kk:t405-hook-attribute A), so `term` denotes that value in every model.
fn ground_value(loaded: &BackendDefinition, claims: &BTreeSet<&str>, term: &Term) -> Option<Term> {
    let (value, applied) = loaded.ground_evaluation(term)?;
    (matches!(value.kind(), TermKind::DomainValue { .. })
        && applied.iter().all(|id| !claims.contains(id.as_str())))
    .then_some(value)
}

/// Where `left = right`, an algebraic sentence at a hooked symbol of no collection, is false of
/// the hook's values: a valuation of its variables at two literals of their sorts' hooks each
/// ([`hook_literals`], at most [`HOOK_VARIABLES`] variables) at which both sides have a value
/// every model gives them ([`ground_value`]) and the backend proves the two values different.
///
/// The sentence is a sentence of the theory (kk:t398-hooked-algebraic-attribute (1)). At that
/// valuation each side denotes its one value in every model, so the equality fails there, and a
/// symbol is interpreted at every element of its argument sorts: the text has no model (its (3),
/// kk:t340-hook-eq-values, settled, form no-model).
fn hooked_sentence_false(
    loaded: &BackendDefinition,
    claims: &BTreeSet<&str>,
    left: &Pattern,
    right: &Pattern,
) -> Option<String> {
    let (Ok(left), Ok(right)) = (
        loaded.admit_unverified(left, &[]).internalize_term(),
        loaded.admit_unverified(right, &[]).internalize_term(),
    ) else {
        return None;
    };
    let mut variables: Vec<(BackendVariable, [Term; 2])> = Vec::new();
    for variable in left
        .attributes()
        .variables
        .union(&right.attributes().variables)
        .iter()
    {
        variables.push((variable.clone(), hook_literals(loaded, &variable.sort)?));
    }
    if variables.len() > HOOK_VARIABLES {
        return None;
    }
    let print =
        |term: &Term| Printer::compact().print_pattern(&k_rust_backend::externalize::term(term));
    (0..1_u32 << variables.len()).find_map(|bits| {
        let valuation: Substitution = variables
            .iter()
            .enumerate()
            .map(|(index, (variable, literals))| {
                (
                    variable.clone(),
                    literals[usize::from((bits >> index) & 1 == 1)].clone(),
                )
            })
            .collect();
        let (left, right) = (
            substitute(&left, &valuation),
            substitute(&right, &valuation),
        );
        let left_value = ground_value(loaded, claims, &left)?;
        let right_value = ground_value(loaded, claims, &right)?;
        left_value
            .structurally_distinct_after_normalization(&right_value)
            .then(|| {
                format!(
                    "at {}, whose value is {}, and {}, whose value is {}",
                    print(&left),
                    print(&left_value),
                    print(&right),
                    print(&right_value)
                )
            })
    })
}

/// Where `concat(A, A) = A` at the concatenation `concat` is false of the hook's values: `concat`
/// is hooked `MAP.concat` at the library's Map sort (kk:t405-hook-attribute [ruling.kore] (2)'s
/// test, [`library_collection_sort`]), whose element symbol, hooked `MAP.element`, the laws name.
///
/// K's text gives `_Map_` no `idem` (kk:t35-set-concat-overlap [ruling.kore] (4)), so the sentence
/// is no erratum and stays in the theory. Every carrier has an element, and the element symbol
/// gives a map of one binding at every key and value (kk:t405-hook-attribute A, D): at `A` such a
/// map, the two operands of `concat(A, A)` share its key, so it has no value
/// (kk:t35-set-concat-overlap; kk:t398-hooked-algebraic-attribute [ruling.kore] (3)), while `A`
/// has one. The equality fails there, and the text has no model. A cell Map collection's sort is
/// not read here: two collections with an instance in common are kk:t207-hook-result-sort (5)'s
/// open point.
fn map_idempotence_false(
    definition: &Definition,
    laws: &CollectionLaws,
    declarations: &BTreeMap<&str, Declared<'_>>,
    concat: &str,
) -> Option<String> {
    let declared = declarations.get(concat)?;
    if attribute_string(declared.attributes, "hook") != Some("MAP.concat") {
        return None;
    }
    let Sort::Application { name, .. } = declared.result_sort else {
        return None;
    };
    let sort = library_collection_sort(definition, name)?;
    let Sentence::SymbolDeclaration { symbol, .. } = sort.element else {
        return None;
    };
    (sort.hook == "MAP.Map" && laws.is_element_of(concat, &symbol.name)).then(|| {
        format!(
            "at A = {}(K, V) for any key K and value V: the operands of {concat}(A, A) share the \
             key K, so it has no value, and A is a map of one binding",
            symbol.name
        )
    })
}

/// A side of a LIST sentence as [`list_sentence_false`] reads it: built from the concatenation,
/// a unit of its sort, an element symbol of its sort at an element variable, and element
/// variables of the list sort.
enum ListSide<'a> {
    Unit,
    Item(&'a str),
    List(&'a str),
    Concat(Box<ListSide<'a>>, Box<ListSide<'a>>),
}

impl<'a> ListSide<'a> {
    /// `pattern` as such a side at the concatenation `concat`, with the sort of its items; `None`
    /// where it holds anything else.
    fn read(
        laws: &CollectionLaws,
        concat: &str,
        pattern: &'a Pattern,
        item_sort: &mut Option<&'a Sort>,
    ) -> Option<Self> {
        match pattern {
            Pattern::Variable(Variable {
                kind: VariableKind::Element,
                name,
                ..
            }) => Some(Self::List(name)),
            Pattern::Application { symbol, arguments } if symbol.sort_parameters.is_empty() => {
                match arguments.as_slice() {
                    [] if laws.is_unit_of(concat, &symbol.name) => Some(Self::Unit),
                    [
                        Pattern::Variable(Variable {
                            kind: VariableKind::Element,
                            name,
                            sort,
                        }),
                    ] if laws.is_element_of(concat, &symbol.name) => {
                        if item_sort.is_some_and(|known| known != sort) {
                            return None;
                        }
                        *item_sort = Some(sort);
                        Some(Self::Item(name))
                    }
                    [first, second] if symbol.name == concat => Some(Self::Concat(
                        Box::new(Self::read(laws, concat, first, item_sort)?),
                        Box::new(Self::read(laws, concat, second, item_sort)?),
                    )),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn list_variables(&self, output: &mut BTreeSet<&'a str>) {
        match self {
            Self::List(name) => {
                output.insert(name);
            }
            Self::Concat(first, second) => {
                first.list_variables(output);
                second.list_variables(output);
            }
            Self::Unit | Self::Item(_) => {}
        }
    }

    /// The sequence of items the side denotes where each list variable denotes the items
    /// `lists` gives it and each item variable the item `items` gives it.
    fn items(
        &self,
        lists: &BTreeMap<&str, Vec<usize>>,
        items: &BTreeMap<&str, usize>,
        output: &mut Vec<usize>,
    ) {
        match self {
            Self::Unit => {}
            Self::Item(name) => output.push(items[name]),
            Self::List(name) => output.extend(&lists[name]),
            Self::Concat(first, second) => {
                first.items(lists, items, output);
                second.items(lists, items, output);
            }
        }
    }

    fn item_variables(&self, output: &mut BTreeSet<&'a str>) {
        match self {
            Self::Item(name) => {
                output.insert(name);
            }
            Self::Concat(first, second) => {
                first.item_variables(output);
                second.item_variables(output);
            }
            Self::Unit | Self::List(_) => {}
        }
    }
}

/// The most list variables [`list_sentence_false`] values: it tries three lengths for each.
const LIST_VARIABLES: usize = 4;

/// The most fresh items [`list_sentence_false`] values at two literals, trying every valuation.
const FRESH_ITEMS: usize = 12;

/// Two literals of the domain a sort hook names, by the hook's meaning two different elements
/// (kk:t405-hook-attribute D): the items a LIST sentence's order is read at.
const APART_LITERALS: [(&str, [&str; 2]); 3] = [
    ("INT.Int", ["0", "1"]),
    ("BOOL.Bool", ["true", "false"]),
    ("STRING.String", ["a", "b"]),
];

/// Where `left = right`, an unconditional sentence at the LIST concatenation `concat`, is false
/// of the hook's values: a valuation at which its two sides are two lists.
///
/// By the hook attributes the list sort's elements are the finite sequences of items, the unit
/// the empty one, the element the one of one item and the concatenation theirs, total
/// (kk:t34-collection-values [ruling] (3), [ruling.kore] (2)-(3); kk:t405-hook-attribute A, D).
/// The sentence holds at every valuation of its variables (introduction-to-matching-logic.tex:
/// 767-768), so at each valuation of every list variable at a sequence of at most two fresh
/// items and of every item variable at a fresh item, each side denotes the sequence the laws
/// compute. Two sequences of different lengths are two lists whatever the items
/// ([ruling.kore] (2)(c), P is `\bottom` where n and m differ; every carrier has an element). Two
/// of one length are two lists where the items at some position are two elements, so the fresh
/// items are valued at two literals of the item sort's hook that the backend proves different
/// values ([`APART_LITERALS`]); an item sort with no such pair leaves the order unread (a
/// permuted sentence holds where the item sort has one element). At such a valuation the
/// sentence denotes nothing, and the text states two values of one application of the
/// concatenation: no model (kk:t340-hook-eq-values, its point (3)).
fn list_sentence_false(
    laws: &CollectionLaws,
    loaded: &BackendDefinition,
    modules: &[&Module],
    concat: &str,
    left: &Pattern,
    right: &Pattern,
) -> Option<String> {
    let mut item_sort = None;
    let left = ListSide::read(laws, concat, left, &mut item_sort)?;
    let right = ListSide::read(laws, concat, right, &mut item_sort)?;
    let mut list_variables = BTreeSet::new();
    left.list_variables(&mut list_variables);
    right.list_variables(&mut list_variables);
    let mut item_variables = BTreeSet::new();
    left.item_variables(&mut item_variables);
    right.item_variables(&mut item_variables);
    let list_variables: Vec<&str> = list_variables.into_iter().collect();
    if list_variables.len() > LIST_VARIABLES
        || list_variables
            .iter()
            .any(|name| item_variables.contains(name))
    {
        return None;
    }
    // The items' sort: that of the sentence's item variables, or, where it has none, the
    // argument sort of an element symbol of the concatenation's sort.
    let apart = match item_sort {
        Some(sort) => apart_literals(loaded, modules, sort),
        None => modules
            .iter()
            .flat_map(|module| &module.sentences)
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    symbol,
                    argument_sorts,
                    ..
                } if laws.is_element_of(concat, &symbol.name) => match argument_sorts.as_slice() {
                    [sort] => apart_literals(loaded, modules, sort),
                    _ => None,
                },
                _ => None,
            }),
    };
    let mut lengths = vec![0_usize; list_variables.len()];
    let mut order_witness = None;
    loop {
        let mut fresh = 0;
        let mut lists = BTreeMap::new();
        for (name, length) in list_variables.iter().zip(&lengths) {
            lists.insert(*name, (fresh..fresh + length).collect::<Vec<usize>>());
            fresh += length;
        }
        let mut items = BTreeMap::new();
        for name in &item_variables {
            items.insert(*name, fresh);
            fresh += 1;
        }
        let (mut left_items, mut right_items) = (Vec::new(), Vec::new());
        left.items(&lists, &items, &mut left_items);
        right.items(&lists, &items, &mut right_items);
        let valuation = |value: &dyn Fn(usize) -> String| {
            list_variables
                .iter()
                .map(|name| {
                    let list: Vec<String> = lists[name].iter().map(|item| value(*item)).collect();
                    format!("{name} = [{}]", list.join(", "))
                })
                .chain(
                    items
                        .iter()
                        .map(|(name, item)| format!("{name} = {}", value(*item))),
                )
                .collect::<Vec<_>>()
                .join(", ")
        };
        if left_items.len() != right_items.len() {
            return Some(format!(
                "at {}, where its sides are lists of {} and {} items",
                valuation(&|item| format!("i{item}")),
                left_items.len(),
                right_items.len()
            ));
        }
        if order_witness.is_none()
            && fresh <= FRESH_ITEMS
            && let Some(literals) = &apart
        {
            // The fresh items valued at the two literals, by the bits of a number: the first
            // valuation at which an item of the left side and the one at its position on the
            // right are different literals.
            let differ = (0..1_u64 << fresh).find(|bits| {
                left_items
                    .iter()
                    .zip(&right_items)
                    .any(|(one, other)| (bits >> one) & 1 != (bits >> other) & 1)
            });
            if let Some(bits) = differ {
                order_witness = Some(format!(
                    "at {}, where its sides hold different items at one position",
                    valuation(&|item| literals[usize::from((bits >> item) & 1 == 1)].to_owned())
                ));
            }
        }
        // The next valuation of the lengths, as a number in base three.
        let Some(position) = lengths.iter().position(|length| *length < 2) else {
            break;
        };
        for length in &mut lengths[..position] {
            *length = 0;
        }
        lengths[position] += 1;
    }
    order_witness
}

/// Two literals of the item sort `sort` that the backend proves different values: of its sort
/// declaration's hook ([`APART_LITERALS`]), each read as a domain value of the definition.
fn apart_literals(
    loaded: &BackendDefinition,
    modules: &[&Module],
    sort: &Sort,
) -> Option<[String; 2]> {
    let Sort::Application { name, arguments } = sort else {
        return None;
    };
    if !arguments.is_empty() {
        return None;
    }
    let hook = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .find_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name: declared,
                attributes,
                ..
            } if declared == name => attribute_string(attributes, "hook"),
            _ => None,
        })?;
    let [one, other] = APART_LITERALS.iter().find(|(domain, _)| *domain == hook)?.1;
    let value =
        |text: &str| loaded.domain_value(BackendSort::application(name.as_str(), vec![]), text);
    let (Ok(first), Ok(second)) = (value(one), value(other)) else {
        return None;
    };
    first
        .structurally_distinct_after_normalization(&second)
        .then(|| [one.to_owned(), other.to_owned()])
}

/// Whether `left = right` is `concat(A, A) = A`, in either orientation, `A` one element variable.
fn is_idempotence(concat: &str, left: &Pattern, right: &Pattern) -> bool {
    let one = |application: &Pattern, variable: &Pattern| {
        let Pattern::Variable(variable) = variable else {
            return false;
        };
        matches!(application, Pattern::Application { symbol, arguments }
            if symbol.name == concat
                && matches!(arguments.as_slice(), [Pattern::Variable(a), Pattern::Variable(b)]
                    if a == variable && b == variable))
    };
    one(left, right) || one(right, left)
}

/// Whether `left = right` is one of kk:t34-collection-values [ruling.kore] (2)(b)'s sentences at
/// the concatenation `concat`: `concat(u, A) = A`, `concat(A, u) = A` with `u` a unit of its
/// sort, `concat(concat(A, B), C) = concat(A, concat(B, C))`, and, where it commutes,
/// `concat(A, B) = concat(B, A)`, with `A`, `B` and `C` distinct element variables, each at
/// the place the law names.
fn is_collection_law(
    laws: &CollectionLaws,
    concat: &str,
    commutes: bool,
    left: &Pattern,
    right: &Pattern,
) -> bool {
    let operands = |pattern: &'_ Pattern| -> Option<(Pattern, Pattern)> {
        match pattern {
            Pattern::Application { symbol, arguments }
                if symbol.name == concat && symbol.sort_parameters.is_empty() =>
            {
                match arguments.as_slice() {
                    [first, second] => Some((first.clone(), second.clone())),
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let variable = |pattern: &Pattern| match pattern {
        Pattern::Variable(variable)
            if variable.kind == k_rust_kore::kore::ast::VariableKind::Element =>
        {
            Some(variable.name.clone())
        }
        _ => None,
    };
    let is_unit = |pattern: &Pattern| {
        matches!(pattern, Pattern::Application { symbol, arguments }
            if arguments.is_empty() && symbol.sort_parameters.is_empty()
                && laws.is_unit_of(concat, &symbol.name))
    };
    let Some((first, second)) = operands(left) else {
        return false;
    };
    // The unit sentences: the other side is the operand that is no unit, a variable.
    if let Some(name) = variable(right) {
        return (is_unit(&first) && variable(&second).as_ref() == Some(&name))
            || (is_unit(&second) && variable(&first).as_ref() == Some(&name));
    }
    let Some((right_first, right_second)) = operands(right) else {
        return false;
    };
    // Commutativity: concat(A, B) = concat(B, A).
    if commutes
        && let (Some(a), Some(b), Some(b2), Some(a2)) = (
            variable(&first),
            variable(&second),
            variable(&right_first),
            variable(&right_second),
        )
        && a != b
        && a == a2
        && b == b2
    {
        return true;
    }
    // Associativity: concat(concat(A, B), C) = concat(A, concat(B, C)).
    let (Some((a, b)), Some(c)) = (operands(&first), variable(&second)) else {
        return false;
    };
    let Some((b2, c2)) = operands(&right_second) else {
        return false;
    };
    let (Some(a), Some(b), Some(a2), Some(b2), Some(c2)) = (
        variable(&a),
        variable(&b),
        variable(&right_first),
        variable(&b2),
        variable(&c2),
    ) else {
        return false;
    };
    a != b && b != c && a != c && a == a2 && b == b2 && c == c2
}

/// A no-junk sentence's verdict where decided false ([`no_junk_false`]): the witness, and the
/// entry of the symbol's element where it is no written sentence's ([`element_by`]).
type NoJunkVerdict = (String, Option<&'static str>);

/// The no-junk form: a sentence `\or{D}(g1, .., gn)` ([`no_junk_heads`]: a `\bottom{D}()` operand
/// or `constructor{}()` written or not), each `gi` a generator listing,
/// beside a symbol declared at `D` that is no sort injection, not hooked and no anywhere symbol
/// unless written apart from every generator or met by every generator in a written `\not\and`
/// (NJMIXED-2), and no function symbol unless decided false by its written one-value sentence or
/// by `function{}()` with `total{}()`, and that is no generator: one without sort parameters no
/// `gi` applies, or one with sort parameters some instance of which no `gi` applies
/// ([`unlisted_instances`]; NJINST-K, never decided false). Each is found with its verdict where
/// decided false
/// ([`no_junk_false`]): the witness, and the entry of the symbol's element where
/// kk:t400-ctor-functional's readings or kk:t465-total-with-function's `total{}()` state it. A
/// symbol the theory writes apart from every generator at every argument ([`apart_everywhere`])
/// is found as [`UndecidedForm::NoJunkApart`]; else one every generator meets in a written
/// `\not\and` of some other shape ([`written_meets`]) as [`UndecidedForm::NoJunkApartUnread`];
/// else a constructor, at a sentence no erratum leaves out, whatever the generators carry, as
/// [`UndecidedForm::NoJunkUnlistedConstructor`], but where [`injection_apart`] decides the pair
/// ([`UndecidedForm::NoJunkInjectionApart`]'s, which answers); else as
/// [`UndecidedForm::NoJunkUnlisted`]. A hooked or anywhere symbol, or a function not decided
/// false, carrying `constructor{}()` is found as [`UndecidedForm::NoJunkUnlistedConstructor`] all
/// the same, on the same terms (NJMIXED-2): no skip leaves an unlisted constructor unchecked.
fn no_junk_sentences(
    loaded: &BackendDefinition,
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
) -> Vec<(UndecidedSentence, Option<NoJunkVerdict>)> {
    // The text's sorts, over which a sort-parametric symbol's instances range; `None` where a sort
    // is declared with sort parameters, whose instances are unbounded.
    let sorts: Option<Vec<Sort>> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name, parameters, ..
            } => Some(parameters.is_empty().then(|| Sort::Application {
                name: name.clone(),
                arguments: Vec::new(),
            })),
            _ => None,
        })
        .collect();
    // The text's `sortInjection{}()` symbols: [`injection_apart`] reads the one, as
    // [`no_junk_injection_sentences`] does.
    let injections: Vec<&str> = declarations
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
        .map(|(&name, _)| name)
        .collect();
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            let Some((sort, heads)) = no_junk_heads(pattern, attributes) else {
                continue;
            };
            let generators: BTreeSet<&str> = heads.iter().map(|head| head.name.as_str()).collect();
            let candidates = shared
                .declarations_at_sort(sort)
                .iter()
                .copied()
                .chain(
                    shared
                        .variable_result_constructors
                        .iter()
                        .copied()
                        .filter(|&name| declarations[name].result_sort != sort),
                );
            for name in candidates {
                let declared = &declarations[name];
                // A constructor whose result sort is a sort variable has an instance at `sort`, a
                // constructor of `sort` as one declared there is (VARCTOR; t396 (14), per
                // instance): beside the sentence where no head names it, and else read as any
                // sort-parametric symbol, at every instance it does not list, those at other
                // sorts too (more refused, never less). Never decided false, as any
                // sort-parametric symbol.
                let variable_result = matches!(declared.result_sort, Sort::Variable(_))
                    && has_attribute(declared.attributes, "constructor");
                if has_attribute(declared.attributes, "sortInjection") {
                    continue;
                }
                // A sort-parametric symbol is listed at the instances the sentence names, each
                // its own generator (NJINST-K): one it lists at every instance is no symbol
                // beside the sentence, and one instance it omits is.
                let unlisted = if variable_result && !heads.iter().any(|head| head.name == name) {
                    Some(format!(
                        "{name}'s instance at {sort}, its result a sort variable"
                    ))
                } else if declared.parametric || variable_result {
                    match unlisted_instances(
                        name,
                        declared.sort_parameters,
                        &heads,
                        sorts.as_deref(),
                    ) {
                        Some(unlisted) => Some(unlisted),
                        None => continue,
                    }
                } else if generators.contains(name) {
                    continue;
                } else {
                    None
                };
                let function = has_attribute(declared.attributes, "function");
                let constructor = has_attribute(declared.attributes, "constructor");
                let in_theory = errata::matching_in(errata_declarations, sentence).is_none();
                // A hooked or anywhere symbol is read for the written apartness only, not for the
                // broad form.
                let unread = declared.hooked || has_attribute(declared.attributes, "anywhere");
                // Apart only at the linear shape, the whole axiom (WAPART, a8 2026-12-05): a
                // ground argument or a shared variable parts the two at some arguments only, and
                // reading it as heads apart could answer no model of a text with models.
                let apart = generators
                    .iter()
                    .all(|generator| shared.apart_everywhere(name, generator));
                let met = generators
                    .iter()
                    .all(|generator| shared.written_meets(name, generator));
                let selected = loaded
                    .symbols()
                    .get(name)
                    .is_some_and(|symbol| symbol.attributes.value_count_reader_selects());
                // Never decided false at a sort-parametric symbol: the apart sentences are read by
                // symbol, not by instance, so they do not show which instance they part.
                let verdict = (apart && unlisted.is_none() && in_theory)
                    .then(|| no_junk_false(shared, declarations, &generators, name, selected))
                    .flatten();
                // An unlisted constructor beside a no-junk sentence of the theory, whatever its
                // generators carry: kk:t396-ctor-attribute-alone gives it an element and may part
                // it from every listed constructor and every other constructor of the sort, and
                // kk:t401-inj-ctor-distinct's convention may part it from a listed injection, so
                // the text may have no model, and a final is not shown to hold in every model
                // (WTONTO-K for generators that are all constructors; a8's NJMIXED ruling (1) for
                // an injection or a generator without the attribute among them). An erratum's
                // sentence is out of the theory. Where the convention and written sentences part
                // it from every generator the no model is decided ([`injection_apart`]), and that
                // decided form answers, not this refusal. A symbol without the attribute is one
                // t396 states nothing of ((6)): it stays [`UndecidedForm::NoJunkUnlisted`].
                // Not at a sort-parametric symbol, as its verdict is not: [`injection_apart`] reads
                // the symbol, not the instance the sentence leaves out. A symbol without sort
                // parameters is here only beside the `\bottom` form, [`no_junk_heads`]'s.
                let decided_by_injection = || match injections.as_slice() {
                    [injection] if unlisted.is_none() => {
                        injection_apart(shared, loaded, injection, sort, &heads, name, declared)
                            .is_some()
                    }
                    _ => false,
                };
                let unlisted_constructor = constructor && in_theory && !decided_by_injection();
                // A function symbol is found only where decided false, its element by its written
                // one-value sentence or by function{}() with total{}(): beside a no-junk sentence
                // a function's value is commonly a generator's by its equations, so one not
                // decided says nothing of the model, while the derivation of [`no_junk_false`]
                // reads only what states the element, the no-junk sentence and the apart
                // sentences, none of which a function's equations can weaken (NJWRONG, c4883;
                // NJWRONG-2, t465's at-least part). A hooked or anywhere symbol written apart from
                // every generator is found as any other ([`UndecidedForm::NoJunkApart`], decided
                // false where [`no_junk_false`] decides it): that derivation reads only written
                // sentences and what states the element, none of which a hook or `anywhere{}()`
                // weakens (NJMIXED-2: before, such a symbol was skipped and the run's finals
                // answered). One every generator meets in a written `\not\and` of another shape
                // refuses as [`UndecidedForm::NoJunkApartUnread`], as a plain symbol does (WAPART):
                // a hook or `anywhere{}()` adds no model to what that sentence may leave none of.
                // One neither written apart nor met is not read for the broad form.
                // Neither skip leaves an unlisted constructor unchecked (NJMIXED-2, a8's soundness
                // ruling of 2026-12-05: a skipped sentence is an unchecked answer). A symbol
                // carrying `constructor{}()` is a constructor whatever else it carries (KCore's
                // member ruling), so t396 gives it an element ((5)) and parts it from every other
                // constructor of the sort where no sentence equates their terms ((4)); for an
                // anywhere constructor, whose apartness t396 leaves unstated, whether a model
                // keeps the run's finals is not shown either. So it refuses as the form above, in
                // both modes. A skipped symbol without `constructor{}()`, not written apart from
                // every generator, is no generator, of which t396 states nothing ((6)): beside it
                // the sentence is at most the measured broad form, which refuses nothing.
                if (unread && !apart && !met)
                    || (function
                        && !matches!(verdict, Some((_, None | Some(TOTAL_FUNCTION_ENTRY)))))
                {
                    if unlisted_constructor {
                        let carried = if declared.hooked {
                            "a hook"
                        } else if unread {
                            "anywhere{}()"
                        } else {
                            "function{}()"
                        };
                        found.push((
                            UndecidedSentence {
                                form: UndecidedForm::NoJunkUnlistedConstructor,
                                sentence: format!(
                                    "the no-junk axiom {} of the module {}, beside {name}, a \
                                     constructor carrying {carried}",
                                    Printer::compact().print_pattern(pattern),
                                    module.name
                                ),
                            },
                            None,
                        ));
                    }
                    continue;
                }
                found.push((
                    UndecidedSentence {
                        form: if apart {
                            UndecidedForm::NoJunkApart
                        } else if met {
                            UndecidedForm::NoJunkApartUnread
                        } else if unlisted_constructor {
                            UndecidedForm::NoJunkUnlistedConstructor
                        } else {
                            UndecidedForm::NoJunkUnlisted
                        },
                        sentence: format!(
                            "the no-junk axiom {} of the module {}, beside {}",
                            Printer::compact().print_pattern(pattern),
                            module.name,
                            unlisted.as_deref().unwrap_or(name)
                        ),
                    },
                    verdict,
                ));
            }
        }
    }
    found
}

/// Where a no-junk sentence of the generators `generators` at the sort of `symbol` leaves the
/// text no model by `symbol`, read from the axioms of the theory `theory`:
/// - `symbol` has an element at every argument ([`element_by`]): its existence sentence is
///   written, `\exists Val. \equals(Val, symbol(V1, .., Vk))`, the `Vi` distinct element
///   variables; or, with none written, kk:t400-ctor-functional's reader's test selects it
///   (`selected`), and each of that entry's readings states the element (its at-least part, which
///   both share; the at-most part is not used), so the entry is named beside t836 (KCore's rulings
///   of 2026-12-04); or, with none written, `function{}()` with `total{}()` ([`total_function`]),
///   whose `total{}()` states the element (kk:t465-total-with-function's at-least part; the
///   at-most part is not used), so t465 is named beside t836 (KCore's ruling Q-N1 of 2026-12-04,
///   NJWRONG-2). Where the sentence is written it is the source, and t836 alone is named.
///   `functional{}()` and `total{}()` without `function{}()` are not read as the source: their
///   entries (kk:t397, kk:t464) are not settled;
/// - for each generator, which has no sort parameter, an apart sentence
///   `\not(\and(symbol(..), generator(..)))`, in either order, whose arguments are pairwise
///   distinct element variables, so that it holds at every pair of arguments.
///
/// The no-junk sentence denotes the union of its operands, each existential the union over its
/// variables' elements (introduction-to-matching-logic.tex:732-741; kk:t745 (3)(a)), and an
/// axiom holds only where it denotes the whole carrier: every element of the sort is a
/// generator's at some argument. Every carrier is nonempty (tex:704-713), so `symbol` has an
/// argument and, by its existence sentence, an element there; by the apart sentences that element
/// is no generator's at any argument. The written facts demand, at that application, a subset no
/// subset is: no model, under every reading, since only written sentences, and t400's or t465's
/// at-least part where it gives the element, are read (kk:t836-written-facts-no-denotation (3),
/// KCore's rulings of 2026-12-04). No convention takes part: the no-junk and apart sentences are
/// written.
fn no_junk_false(
    shared: &SharedText<'_>,
    declarations: &BTreeMap<&str, Declared<'_>>,
    generators: &BTreeSet<&str>,
    symbol: &str,
    selected: bool,
) -> Option<NoJunkVerdict> {
    if generators.iter().any(|generator| {
        declarations
            .get(generator)
            .is_none_or(|declared| declared.parametric)
    }) {
        return None;
    }
    let declared = declarations.get(symbol);
    let parametric = declared.is_none_or(|declared| declared.parametric);
    let ingredient = shared.element_by(symbol, parametric, selected).or_else(|| {
        declared
            .is_some_and(|declared| total_function(declared))
            .then_some(Some(TOTAL_FUNCTION_ENTRY))
    })?;
    generators
        .iter()
        .all(|generator| shared.apart_everywhere(symbol, generator))
        .then(|| {
            (
                format!(
                    "at {symbol}'s element, which {} and which it writes apart from every \
                     generator ({}) at every argument",
                    element_stated_by(ingredient),
                    generators.iter().copied().collect::<Vec<_>>().join(", ")
                ),
                ingredient,
            )
        })
}

/// The sentences of kk:t396-ctor-attribute-alone's default no junk that leave the text no model
/// under the readings of t396 that state that no junk ([`UndecidedForm::NoJunkDefaultApart`],
/// NJAPART396), each found and refused in both modes.
///
/// t396's default `constructors-unless-equated` (and `constructors-for-sort`) states, at a sort
/// with `constructor{}()` symbols, the no junk over its generators (t396 (14)): the symbols of
/// that result sort carrying `constructor{}()`, those heading an equation included, the
/// injections along the written subsorts, the sort's domain values and the overload members. The
/// sorts and generators are those [`no_junk_bound_sentences`] reads
/// ([`bearing_default_no_junks`]): only where no written no-junk sentence decides the fact (t816
/// (3); a8's ruling (B) of AUDIT396-4), a written one being [`no_junk_sentences`]'s.
///
/// Found beside a symbol `f` at such a sort `S` where:
/// - `f` carries no `constructor{}()`, so it is no generator (a symbol carrying `function{}()` or
///   a hook and no `constructor{}()` is none; a `constructor{}()` symbol is one whatever else it
///   carries: KCore's member ruling), and has no sort parameter, no hook and no `anywhere{}()`;
/// - `f` has an element at every argument: its written existence sentence, kk:t400's reader's
///   test, or `function{}()` with `total{}()` ([`element_by`], [`total_function`]);
/// - for each generator, the theory writes `\not(\and(f(..), g(..)))` at pairwise distinct element
///   variables ([`apart_everywhere`]).
///
/// Every carrier is nonempty (introduction-to-matching-logic.tex:704-713), so `f` has an argument
/// and an element there; the no junk makes that element some generator's at some argument, and
/// the apart sentences make it none's: no model under each reading stating the no junk
/// (kk:t836-written-facts-no-denotation's construct), and a model may exist under those stating
/// none (`stated-laws-only`, `no-confusion`). So the sentence is not decided false.
///
/// Given up, nothing found, where the generators are not all symbols an apart sentence names:
/// where [`default_no_junks`] gives up (domain values, sort parameters), and further where
/// - a constructor of variable result sort, uncounted there ([`DefaultNoJunk::uncounted`]), is not
///   written apart from `f` in some form ([`apart_loosely`]): its instance at `S` may be `f`'s
///   element (VARCTOR); where it is, the instance is read as apart, which only refuses more;
/// - a written subsort sentence puts a sort below `S`: its injection is a generator;
/// - a constructor at `S` has sort parameters;
/// - a sentence carries `overload{}(..)` or `symbol-overload{}(..)`: its members are generators.
fn default_no_junk_apart_sentences(
    loaded: &BackendDefinition,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
) -> Vec<UndecidedSentence> {
    let sentences = || modules.iter().flat_map(|module| &module.sentences);
    if sentences().any(|sentence| {
        matches!(sentence, Sentence::Axiom { attributes, .. }
            if has_attribute(attributes, "overload") || has_attribute(attributes, "symbol-overload"))
    }) {
        return Vec::new();
    }
    let mut found = Vec::new();
    for default in &shared.bearing_defaults {
        let (sort, generators) = (&default.sort, &default.constructors);
        if !default.sources.is_empty()
            || generators
                .iter()
                .any(|generator| !generator.sort_parameters.is_empty())
        {
            continue;
        }
        for &symbol in shared.declarations_at_sort(sort) {
            let declared = &declarations[symbol];
            if declared.parametric
                || declared.hooked
                || has_attribute(declared.attributes, "constructor")
                || has_attribute(declared.attributes, "anywhere")
            {
                continue;
            }
            let selected = loaded
                .symbols()
                .get(symbol)
                .is_some_and(|loaded| loaded.attributes.value_count_reader_selects());
            let Some(ingredient) = shared
                .element_by(symbol, false, selected)
                .or_else(|| total_function(declared).then_some(Some(TOTAL_FUNCTION_ENTRY)))
            else {
                continue;
            };
            if !generators
                .iter()
                .all(|generator| shared.apart_everywhere(symbol, &generator.name))
            {
                continue;
            }
            // A constructor of variable result sort is a generator at `sort` too, at its instance
            // there, which krust does not count (VARCTOR): the no model needs `symbol` apart from
            // that instance as well. Where a written sentence states the two apart in some form,
            // read loosely ([`apart_loosely`]), the no model may stand, and the default is refused
            // as the counted case is; where none does, the instance may be the element, and
            // nothing is found.
            if !default
                .uncounted
                .iter()
                .all(|constructor| shared.apart_loosely(symbol, &constructor.name))
            {
                continue;
            }
            found.push(UndecidedSentence {
                form: UndecidedForm::NoJunkDefaultApart,
                sentence: format!(
                    "kk:t396-ctor-attribute-alone's default no junk at {sort}, no no-junk \
                     sentence written there, whose generators are its constructors ({}), beside \
                     {symbol}, no generator, whose element, which {}, the text writes apart from \
                     every generator at every argument",
                    generators
                        .iter()
                        .map(|generator| generator.name.clone())
                        .chain(default.uncounted.iter().map(|constructor| format!(
                            "{}{{{sort}}}, the instance of a constructor of variable result sort, \
                             which krust does not count",
                            constructor.name
                        )))
                        .collect::<Vec<_>>()
                        .join(", "),
                    element_stated_by(ingredient)
                ),
            });
        }
    }
    found
}

/// Whether `declared` carries `function{}()` and `total{}()`, each written with no argument, at
/// no sort parameter and no hook: kk:t465-total-with-function's shape, whose `total{}()` states
/// the lower bound, at least one value at every argument (its [ruling.kore]: the sentence
/// `\ceil(g(X))` at every element). `functional{}()` beside them is not asked: whatever
/// kk:t397-functional-attribute-alone reads it as only adds sentences, and no added sentence takes
/// away the at-least part (KCore's ruling Q-N1 of 2026-12-04). A `function` attribute written
/// with arguments is kk:t811-function-attribute-arguments's point, and is not read here.
fn total_function(declared: &Declared<'_>) -> bool {
    let bare = |key: &str| {
        declared.attributes.0.iter().any(|attribute| {
            matches!(attribute, Pattern::Application { symbol, arguments }
                if symbol.name == key && arguments.is_empty())
        })
    };
    !declared.parametric && !declared.hooked && bare("function") && bare("total")
}

/// What states a symbol's element, as [`no_junk_false`] or [`element_by`] found it, for a witness.
fn element_stated_by(ingredient: Option<&str>) -> &'static str {
    match ingredient {
        Some(TOTAL_FUNCTION_ENTRY) => {
            "its function{}() with total{}() states (kk:t465-total-with-function's at-least part), \
             no sentence of it written"
        }
        Some(_) => "kk:t400-ctor-functional's readings each state, no sentence of it written",
        None => "its existence sentence states",
    }
}

/// The no-junk sentences onto an injection's image that leave the text no model beside a symbol
/// kk:t401-inj-ctor-distinct's convention holds apart from that injection
/// ([`UndecidedForm::NoJunkInjectionApart`]), each decided false.
///
/// The no-junk sentence is a written axiom of the theory (no erratum's ruling leaves it out)
/// carrying `constructor{}()`, `\or{S}(g1, .., gn, \bottom{S}())` with each `gi` an application
/// under existential binders. Beside it, a symbol `c` declared at `S`, no generator, with:
/// - an element at every argument ([`element_by`]): `c`'s one-value sentence written, or else
///   kk:t400-ctor-functional's reader's test selecting `c`, each of whose readings states one;
/// - each generator either an application of the text's one symbol declared `sortInjection{}()`
///   at `{S', S}`, where the load holds `c` apart from `inj{S', S}` at `S'`
///   (`SymbolAttributes::apart_from_injection`: t401 [ruling.kore] (4)'s scope test, read from the
///   written text alone), or an application of a symbol without sort parameters written apart
///   from `c` at every argument ([`apart_everywhere`]);
/// - at least one generator of the first kind (with none, the form is [`no_junk_false`]'s).
///
/// The sentences have no common model. t401 [ruling.kore] (6) puts in the theory, at `c` and
/// each such `S' < S`, `\not(\and(c(X1, .., Xk), inj{S', S}(Y0)))`, its variables ranging over
/// every element: no element is both among those `c` gives at any argument and `inj{S', S}`'s at
/// any element of `S'`, with no premise on how many elements `c` gives. Every carrier is
/// non-empty, so `c` has an argument, and its one-value sentence, or t400's reading whichever it
/// is, gives it an element `e` of `S` there. The no-junk sentence holds only where it denotes the whole carrier of `S`: an `\or` is
/// the union of its operands, an existential the union over its variables' elements, `\bottom`
/// nothing (introduction-to-matching-logic.tex:728-741), and an injection applied to a set the union of its
/// applications to the set's elements; so `e` is a generator's element at some argument. Each
/// generator is apart from `c` at every argument, by the convention's sentence or a written one:
/// `e` is no generator's. No model, and that is t401's (7): a written sentence contradicting the
/// convention's leaves the text no model, the convention's sentence staying in the theory.
///
/// No reading takes part: the convention is settled and read from the written text alone, the
/// other sentences are written, and where `c`'s element is t400's every one of its readings states
/// it. So the answer is `nomodel` in both modes, and it records nothing. The no model is
/// kk:t836-written-facts-no-denotation's clause (i), its (6i)'s first form, the membership alone:
/// the no-junk sentence confines `S` to the generators' sets, and `c`, an application of `S` with
/// an element, is apart from each. Its entries are t836's, t401's beside it as the entry whose
/// convention supplies the apartness, settled (t836 (6i), narrowed: named in the end, not only
/// recorded; [`UndecidedForm::convention`]; the control c5080's end), and t400's where `c`'s
/// element is that entry's: an ingredient no clause of t836 admits (ruling a8 NOMODELSET (ii);
/// [`FalseSentence::ingredient`]).
/// Narrowed to one `sortInjection{}()` symbol in the text: with several, which of them the
/// convention and the no-junk sentence name is kk:t841-several-sort-injections's matter, and the
/// form is not read.
fn no_junk_injection_sentences(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
) -> Vec<FalseSentence> {
    let injections: Vec<&str> = declarations
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
        .map(|(&name, _)| name)
        .collect();
    let [injection] = injections.as_slice() else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            let Some((sort, heads)) = no_junk_heads(pattern, attributes) else {
                continue;
            };
            for &name in shared.declarations_at_sort(sort) {
                let declared = &declarations[name];
                let Some(InjectionApart {
                    ingredient,
                    by_convention,
                    written,
                }) = injection_apart(shared, loaded, injection, sort, &heads, name, declared)
                else {
                    continue;
                };
                let written = if written.is_empty() {
                    String::new()
                } else {
                    format!(
                        ", and which it writes apart from {} at every argument",
                        written.into_iter().collect::<Vec<_>>().join(", ")
                    )
                };
                found.push(FalseSentence {
                    form: UndecidedForm::NoJunkInjectionApart,
                    entry: NO_JUNK_ENTRY,
                    ingredient,
                    apartness: &[],
                    sentence: format!(
                        "the no-junk axiom {} of the module {}, beside {name}",
                        Printer::compact().print_pattern(pattern),
                        module.name
                    ),
                    witness: format!(
                        "at {name}'s element, which {}, which kk:t401-inj-ctor-distinct's \
                         convention holds apart from {injection} at every element of {}{written}",
                        element_stated_by(ingredient),
                        by_convention.into_iter().collect::<Vec<_>>().join(", ")
                    ),
                });
            }
        }
    }
    found
}

/// What [`injection_apart`] finds of a symbol beside a no-junk sentence's heads.
struct InjectionApart<'a> {
    /// What gives the symbol its element ([`element_by`]).
    ingredient: Option<&'static str>,
    /// The sources of the listed injections the convention holds the symbol apart from.
    by_convention: BTreeSet<String>,
    /// The listed heads, no injection, the text writes apart from the symbol at every argument.
    written: BTreeSet<&'a str>,
}

/// Where [`no_junk_injection_sentences`] decides the no-junk sentence of the heads `heads` at
/// `sort` false by the symbol `name`, declared `declared` and no head: `name` has an element
/// ([`element_by`]), each head is an application of `injection` at `{S', sort}` with the load
/// holding `name` apart from `inj{S', sort}` at `S'` (kk:t401-inj-ctor-distinct's convention), or
/// an application of a symbol without sort parameters written apart from `name` at every argument
/// ([`apart_everywhere`]), and at least one head is of the first kind. Read by
/// [`no_junk_sentences`] too, which leaves such a pair to this decided form (NJMIXED).
fn injection_apart<'a>(
    shared: &SharedText<'_>,
    loaded: &BackendDefinition,
    injection: &str,
    sort: &Sort,
    heads: &[&'a Symbol],
    name: &str,
    declared: &Declared<'_>,
) -> Option<InjectionApart<'a>> {
    if declared.result_sort != sort || heads.iter().any(|head| head.name == name) {
        return None;
    }
    let symbol = loaded.symbols().get(name)?;
    let ingredient = shared.element_by(
        name,
        declared.parametric,
        symbol.attributes.value_count_reader_selects(),
    )?;
    let apart_sources: BTreeSet<Sort> = symbol
        .attributes
        .injection_sources_apart()
        .iter()
        .map(k_rust_backend::externalize::sort)
        .collect();
    let mut by_convention = BTreeSet::new();
    let mut written = BTreeSet::new();
    let apart = heads.iter().all(|head| {
        if head.name == injection {
            match head.sort_parameters.as_slice() {
                [source, target] if target == sort && apart_sources.contains(source) => {
                    by_convention.insert(source.to_string());
                    true
                }
                _ => false,
            }
        } else {
            let apart =
                head.sort_parameters.is_empty() && shared.apart_everywhere(name, &head.name);
            written.insert(head.name.as_str());
            apart
        }
    });
    (apart && !by_convention.is_empty()).then_some(InjectionApart {
        ingredient,
        by_convention,
        written,
    })
}

/// The sort of the `\or` `pattern` and its operands, nested `\or`s at that sort flattened;
/// `None` where `pattern` is no `\or`.
fn or_operands(pattern: &Pattern) -> Option<(&Sort, Vec<&Pattern>)> {
    fn operands<'a>(pattern: &'a Pattern, sort: &Sort, output: &mut Vec<&'a Pattern>) {
        match pattern {
            Pattern::Or {
                sort: own,
                arguments,
            } if own == sort => {
                for argument in arguments {
                    operands(argument, sort, output);
                }
            }
            other => output.push(other),
        }
    }
    let Pattern::Or { sort, .. } = pattern else {
        return None;
    };
    let mut flat = Vec::new();
    operands(pattern, sort, &mut flat);
    Some((sort, flat))
}

/// The sort and the generators' heads (sort parameters kept, left to right) of the axiom
/// `pattern` carrying `attributes` where it is a no-junk sentence: the one predicate every
/// confinement reader, the load and the backend's overload-cleanliness exemption share
/// ([`k_rust_backend::rule::no_junk_listing`]; k-rust-a8's ruling (a) of 2026-12-05,
/// NOJUNKFORM-2), so no sentence is set aside or exempt there and left uncounted here. It is an
/// `\or` of `\bottom`s and generator listings, each `\exists X1. .. \exists Xk. g(Y1, .., Yk)`
/// over pairwise distinct element variables its binders bind, each once, which denotes `g`'s
/// whole image (introduction-to-matching-logic.tex:704-715). With or without a `\bottom`
/// operand, `\or`'s unit (:732-741), and with or without `constructor{}()`
/// (kk:t396-ctor-attribute-alone (3)), it states that every element of the sort is some listed
/// generator's. An axiom carrying `simplification{}()` is a claim (kk:t217) and never one.
/// A `constructor{}()` `\or` of another shape is refused ([`unread_constructor_axioms`]); an
/// attribute-less one at the load.
fn no_junk_heads<'p>(
    pattern: &'p Pattern,
    attributes: &Attributes,
) -> Option<(&'p Sort, Vec<&'p Symbol>)> {
    k_rust_backend::rule::no_junk_listing(pattern, attributes)
}

/// The written no-junk sentences at a sort declared `hasDomainValues{}()` with no sort hook
/// ([`UndecidedForm::NoJunkDomainValues`]), each found and not decided: axioms of the theory
/// no erratum's ruling leaving them out, of [`no_junk_heads`]'s form,
/// whose operands are applications only, so no domain value is listed.
///
/// Why it bears on the model. The sort has domain values, each an element of it
/// (kk:t396-ctor-attribute-alone (14); what each denotes is kk:t440-hookless-token-dv's point),
/// and the sentence holds only where every element of the sort is a listed generator's
/// (introduction-to-matching-logic.tex:732-741). No sentence states a constructor apart from a
/// domain value (t396 (13)), so the domain values may be generators' terms: with a recursive
/// generator there may be a model, with a lone constant the sort is one element. krust makes
/// neither count, so the sentence is not decided, and is never answered `nomodel` (k-rust-a8's
/// ruling G2, AUDIT396-2, 2026-12-05). The same sentence at a sort without `hasDomainValues{}()`
/// is read as before. A hooked sort's domain values are kk:t405-hook-attribute D's, read
/// elsewhere.
fn no_junk_domain_value_sentences(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
) -> Vec<UndecidedSentence> {
    // The sorts declared with domain values and no sort hook.
    let valued: BTreeSet<&str> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                hooked,
                name,
                attributes,
                ..
            } if !*hooked
                && attribute_string(attributes, "hook").is_none()
                && has_attribute(attributes, "hasDomainValues") =>
            {
                Some(name.as_str())
            }
            _ => None,
        })
        .collect();
    if valued.is_empty() {
        return Vec::new();
    }
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            let Some((sort @ Sort::Application { name, .. }, _)) =
                no_junk_heads(pattern, attributes)
            else {
                continue;
            };
            if !valued.contains(name.as_str()) {
                continue;
            }
            found.push(UndecidedSentence {
                form: UndecidedForm::NoJunkDomainValues,
                sentence: format!(
                    "the no-junk axiom {} of the module {}, at the sort {sort} declared \
                     hasDomainValues{{}}() with no sort hook, which lists no domain value though \
                     the sort's domain values are its elements and none is stated apart from a \
                     generator's term",
                    Printer::compact().print_pattern(pattern),
                    module.name
                ),
            });
        }
    }
    found
}

/// The no-junk sentences that confine their sort finitely beside a symbol at that sort, or at a
/// hooked collection's over it, that no generator and no hook of the collection gives
/// ([`UndecidedForm::NoJunkBound`]), each found and not decided.
///
/// The no-junk sentence is a written axiom of the theory (no erratum's ruling leaves it out)
/// carrying `constructor{}()`, `\or{E}(g1, .., gn, \bottom{E}())` ([`no_junk_heads`]), each `gi`
/// an application under existential binders.
///
/// Which sorts are confined finitely: the least set that holds every sort declared with no sort
/// parameter and hooked `BOOL.Bool` (exactly true and false, kk:t405-hook-attribute D, no reading
/// asked) and every sort `E` with such a sentence each of whose generators has an at-most part
/// and takes arguments only at confined sorts. A recursive generator (one that takes `E`, or a
/// sort confined only through `E`) never enters, so its sort is not confined. A generator's
/// at-most part, and what it rests on ([`ValueCountReadings`]):
/// - kk:t400-ctor-functional's reader's test selects it: `one-value`'s at-most part
///   ([ruling.kore] (1), (4); under `at-least-one` a written one-value sentence of it states its
///   at-least part alone), and, where it declares `functional{}()`, also
///   kk:t397-functional-attribute-alone's `functional-axiom`, under which the attribute states
///   the one value as a written sentence would;
/// - else the symbol's attributes or a written one-value sentence state at most one value
///   (`SymbolAttributes::at_most_one_value`: a function by its attribute's convention, a plain
///   symbol by its written sentence standing whole): no reading;
/// - else `functional{}()`: t397's `functional-axiom`;
/// - else none, and the sentence does not confine `E`.
///
/// A sort injection `inj{F, E}` among the generators embeds each element of `F` as one element
/// (its class, no reader selecting it), so it needs `F` confined and adds no reading. The
/// readings of a sentence are its generators' and its argument sorts' (the confining sentence's,
/// the first found).
///
/// A sort hooked `BOOL.Bool` is a base of the confinement only, never the sort `E` a found
/// sentence is at, even where a no-junk sentence of its own is written: its element count is the
/// hook's, two, and nothing about it rests on a reading or is left to a count (NJONE-3 (A), (B)).
///
/// Beside it, a symbol that is no generator, with no sort parameter, whose result sort is `E`,
/// or is a sort `C` hooked `LIST.List`, `SET.Set` or `MAP.Map` whose element symbol
/// (`element{}(..)`) takes `E` and the symbol is not hooked in the collection's own domain
/// (`LIST.`, `SET.`, `MAP.`), applied by an axiom of the theory other than its own one-value
/// sentence ([`existence_head`]), which states only that it has one value. Hooked or not, a
/// function or not: KCore's Q-N3 rule, refuse wherever such a sentence can confine its sort and
/// the count is not decided, at least where a symbol not a generator gives values at that sort
/// (NJONE-2).
///
/// A rewrite axiom counts, both sides (KCore, a8, NJONE-3): `\rewrites{P}(go(), f(h()))` states
/// that `go` steps to the element `f(h())` denotes, and where the narrowed model carries `h()`'s
/// value onto a generator's, `f` is read at that generator, where another sentence may state
/// `f`'s value empty (`f(a()) = \bottom`): the step's target is then nothing, a model the text
/// without the bound does not need. So a rewrite applying `h` tells `h`'s value apart as an
/// equation does, and the count bears on it.
///
/// Why it bears on the model. The sentence holds only where every element of `E` is a
/// generator's (introduction-to-matching-logic.tex:732-741), and each generator gives at most
/// one element at each of the finitely many elements of its argument sorts, so `E` is finite;
/// `C`'s elements are the collections over `E`'s (kk:t34-collection-values [ruling.kore] (2),
/// (3)), so it bounds `C` too. The model of the other sentences the whole text's checks presume
/// is one where `E` may hold more elements than the generators denote: it keeps the no-junk
/// sentence only where every symbol at `E` or `C` keeps its values among the few left. A hook of
/// the collection's domain computes its value from its arguments, so it does. The symbol found
/// need not: with one constant generator `E` is one element `e`, every list is `e^n`, two
/// concatenations of the symbol's values in two orders are one list (c4503, c4581), and two
/// values of a hooked function at `E` are one element (c4570), at which a sentence may state two
/// values (`nomodel` under `one-value`, a model and the end `d` under `at-least-one`, k-rust-a8's
/// ruling with e5 and KCore, NJONE; MULTISORT2). Whether the text has a model is a count over
/// those at-most parts, which krust does not make: the sentence is not decided, and every answer
/// that presumes a model refuses. Where the at-most parts rest on no reading the bound holds in
/// every reading, and answering a final is wrong in both modes (KCore Q-N3 (b)).
///
/// A symbol applied by no sentence but its one-value sentence is not found: no sentence tells
/// its values apart, so it takes them among the few left (c4580's world hook at List).
///
/// Nor is one whose value exempt sentences determine at every argument ([`determined_symbols`];
/// NJONE-6, KCore's ruling B of 2026-12-05, replacing NJONE-4 (C)). The hazard of the bound is
/// collapse: every application of a symbol that is no generator equals some generator's element,
/// and a decided count does not say which. Where the symbol's own sentences already say which, at
/// every argument, its applications add nothing the bound could collapse, wherever they stand.
/// Every other symbol at `E` counts at every application, its own equations' left sides
/// included.
///
/// The start of a run, `start` where the route has one, applies as an axiom does (NJONE-7, KCore
/// B "in the start"): it says the run's first state is the element its pattern denotes, so a
/// symbol at `E` it applies, no generator and not determined, is carried onto some generator's
/// element as one an axiom applies is, and the answer over that state rests on which. A symbol at
/// `E` applied only by the start is found; one the start applies and exempt sentences determine
/// is not.
///
/// The demand route (KCore, 2026-12-05, NJONE-9), replacing "every application counts": an
/// argument no equation covers is no fixed absence (kk:t13-fn-no-equation's default `rest`: the
/// application has none or one value, and under the bound one is some generator's). That collapse
/// bears on the models only where something demands a value of the application: (1) a sentence
/// of the theory other than the right side of an equation whose head has no one-value fact, read
/// per sentence by [`demanded_symbols`], or the start; or (2) a state the run reaches holding the
/// application unevaluated, which no sentence determined there. A symbol (1) finds is found here,
/// before the run; every other undetermined symbol at `E` or `C` is returned apart ([`RunMet`]),
/// to be found where the run meets it ([`TextSentences::met_by`]). The t396 bullet's point still
/// reads every application ([`UndecidedForm::NoJunkUnfree`]): it only opens a reading.
///
/// The written sentences are not the only no junk (AUDIT396-2, a8's ruling G1): at a sort with
/// constructors and no written no-junk sentence, kk:t396-ctor-attribute-alone's default states
/// one over its generators ([`default_no_junks`]). t396 bears only where no written sentence
/// decides the fact (t816 (3), KCore's clause in t396 (14)'s context; AUDIT396-4, a8's ruling
/// (B)): at a sort with a written no-junk sentence, that sentence alone is the confinement, its
/// listed generators included, and t396 states none there. Read after the written sentences
/// alone, the defaults confine further sorts, a written sentence's among them where its
/// generators take such a sort: each such sort fires as above, refused in both modes
/// ([`UndecidedForm::NoJunkDefaultBound`]). Its t396 bullet is not read: that point is the written
/// sentences'.
fn no_junk_bound_sentences(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
    start: Option<&Pattern>,
) -> (Vec<UndecidedSentence>, Vec<RunMet>) {
    no_junk_bound_sentences_inner(
        errata_declarations,
        loaded,
        modules,
        declarations,
        shared,
        start,
        None,
    )
}

fn no_junk_bound_sentences_inner(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
    start: Option<&Pattern>,
    mut start_unfree: Option<&mut Vec<(String, UndecidedSentence)>>,
) -> (Vec<UndecidedSentence>, Vec<RunMet>) {
    // The written no-junk sentences of the theory: the axiom, its sort, its generators' heads and
    // its module's name.
    let mut written: Vec<(&Pattern, &Sort, Vec<&Symbol>, &str)> = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            if let Some((sort, heads)) = no_junk_heads(pattern, attributes) {
                written.push((pattern, sort, heads, module.name.as_str()));
            }
        }
    }
    // kk:t396-ctor-attribute-alone's default no junk at the sorts with constructors and no written
    // no-junk sentence (AUDIT396-2 G1, AUDIT396-4, a8's ruling (B)), read after the written
    // sentences alone ([`default_no_junks`]).
    let defaults = &shared.bearing_defaults;
    // A sort-parametric generator member is a generator at each instance (t396 (14): the sort
    // variable names the member at every instance), which [`default_no_junks`] does not count:
    // reading the theory without those instances would weaken it (a no model read as a value).
    // Refused in both modes.
    if let Some(member) = parametric_member(modules) {
        return (
            vec![UndecidedSentence {
                form: UndecidedForm::NoJunkDefaultBound,
                sentence: format!(
                    "the sort-parametric overload member {member}: a generator of \
                     kk:t396-ctor-attribute-alone's default no junk at each of its instances, \
                     which krust does not count"
                ),
            }],
            Vec::new(),
        );
    }
    if written.is_empty() && defaults.is_empty() {
        return (Vec::new(), Vec::new());
    }
    // The sorts confined finitely, each with the readings its bound rests on: first those hooked
    // BOOL.Bool, then, to the least fixed point, those of a written sentence that confines them.
    let mut confined: BTreeMap<Sort, ValueCountReadings> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name,
                parameters,
                attributes,
                ..
            } if parameters.is_empty()
                && attribute_string(attributes, "hook") == Some("BOOL.Bool") =>
            {
                Some((
                    Sort::Application {
                        name: name.clone(),
                        arguments: Vec::new(),
                    },
                    ValueCountReadings::default(),
                ))
            }
            _ => None,
        })
        .collect();
    // Those whose element count the hook decides: no bound there rests on a reading, and none
    // fires, even beside a written no-junk sentence of their own (NJONE-3 (A), (B)).
    let decided: BTreeSet<Sort> = confined.keys().cloned().collect();
    // The readings the bound a sentence at `sort` of the generators `heads` states rests on, where
    // it confines `sort` given the sorts `confined` already.
    let bound = |sort: &Sort,
                 heads: &[&Symbol],
                 confined: &BTreeMap<Sort, ValueCountReadings>|
     -> Option<ValueCountReadings> {
        let mut readings = ValueCountReadings::default();
        for head in heads {
            let declared = declarations.get(head.name.as_str())?;
            if declared.parametric {
                // Only a sort injection into `sort`, which embeds each element of its source as
                // one element.
                let [source, target] = head.sort_parameters.as_slice() else {
                    return None;
                };
                if !has_attribute(declared.attributes, "sortInjection") || target != sort {
                    return None;
                }
                readings = readings.union(*confined.get(source)?);
                continue;
            }
            for argument in declared.argument_sorts {
                readings = readings.union(*confined.get(argument)?);
            }
            let symbol = loaded.symbols().get(head.name.as_str())?;
            let functional = has_attribute(declared.attributes, "functional");
            // t493's unique-output states the one value at a symbol of its scope ((9)).
            let unique_output = has_attribute(declared.attributes, "injective")
                && (!has_attribute(declared.attributes, "function")
                    || has_attribute(declared.attributes, "anywhere"));
            if symbol.attributes.value_count_reader_selects() {
                // t400's one-value states the at-most part, and so does t397's functional-axiom
                // where the generator declares functional{}() (KCore Q-N2; a8: dropping t397
                // there would be a missing point), and t493's unique-output where it declares
                // injective{}() (KCore, NJONE-4: a strict open point only).
                readings.one_value = true;
                readings.functional_axiom |= functional;
                readings.unique_output |= unique_output;
            } else if symbol.attributes.at_most_one_value() {
                // Stated whole: by the symbol's class or a written one-value sentence.
            } else if functional {
                readings.functional_axiom = true;
                readings.unique_output |= unique_output;
            } else if unique_output {
                // t493's unique-output its only ground (KCore Q2): confined under that reading.
                readings.unique_output = true;
                readings.unique_output_only = true;
            } else {
                return None;
            }
        }
        Some(readings)
    };
    loop {
        let mut grown = false;
        for (_, sort, heads, _) in &written {
            if confined.contains_key(*sort) {
                continue;
            }
            if let Some(readings) = bound(sort, heads, &confined) {
                confined.insert((*sort).clone(), readings);
                grown = true;
            }
        }
        if !grown {
            break;
        }
    }
    // The hooked collection sorts: the sort's name, its hook, the hook's domain and the argument
    // sorts of its element symbol.
    let collections: Vec<(&str, &str, &str, &[Sort])> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| {
            let Sentence::SortDeclaration {
                name,
                parameters,
                attributes,
                ..
            } = sentence
            else {
                return None;
            };
            if !parameters.is_empty() {
                return None;
            }
            let hook = attribute_string(attributes, "hook")?;
            let domain = match hook {
                "LIST.List" => "LIST.",
                "SET.Set" => "SET.",
                "MAP.Map" => "MAP.",
                _ => return None,
            };
            let Pattern::Application { arguments, .. } = attribute(attributes, "element")? else {
                return None;
            };
            let [Pattern::Application { symbol, .. }] = arguments.as_slice() else {
                return None;
            };
            let element = declarations.get(symbol.name.as_str())?;
            Some((name.as_str(), hook, domain, element.argument_sorts))
        })
        .collect();
    // The symbols an axiom of the theory applies, other than its own one-value sentence; rewrite
    // axioms included. A simplification is a claim, no sentence of the theory: it equates
    // nothing, so it applies nothing toward the bound (kk:t217-simp-ens, NJONE-5 (1)). A symbol
    // whose value exempt sentences determine at every argument is set apart below
    // ([`determined_symbols`], NJONE-6 (B)). The start applies as an axiom does (NJONE-7).
    // The written pass reads determinedness over the written no junks alone; the seeded pass,
    // whose confinements rest on t396's default somewhere, over those and the defaults too, so
    // that a symbol whose equations cover a default's generators is determined there as under a
    // written no junk (AUDIT396-3, a8's ruling G1).
    let determined = determined_symbols_with(
        errata_declarations,
        modules,
        declarations,
        &shared.generators,
        &shared.separators,
        &[],
    );
    let started: BTreeSet<&str> = start.map(applied_symbols).unwrap_or_default();
    let applied: BTreeSet<&str> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } if !has_attribute(attributes, "simplification")
                && errata::matching_in(errata_declarations, sentence).is_none() =>
            {
                Some(pattern.as_ref())
            }
            _ => None,
        })
        .flat_map(|axiom| {
            let own = existence_head(axiom).map(|head| head.name.as_str());
            applied_symbols(axiom)
                .into_iter()
                .filter(move |name| Some(*name) != own)
        })
        .filter(|name| !determined.contains(name))
        .collect();
    // What applies the symbol `name` toward the t396 bullet's point: an axiom first, else the
    // start.
    let applier = |name: &str| {
        if applied.contains(name) {
            Some("a sentence")
        } else if started.contains(name) && !determined.contains(name) {
            Some("the start")
        } else {
            None
        }
    };
    // The symbols a sentence of the theory demands a value of (KCore's demand route, NJONE-9
    // (1)), none determined: toward a finite bound only these, and those the start applies, count
    // before the run; the others count where the run meets them ((2), [`RunMet`]).
    let demanded: BTreeSet<&str> = demanded_symbols_with(
        errata_declarations,
        modules,
        declarations,
        &shared.generators,
        &shared.separators,
    );
    // What demands a value of the symbol `name`, not in `determined`, toward a finite bound
    // before the run: a sentence first, else the start.
    let demander = |name: &str, determined: &BTreeSet<&str>| {
        if determined.contains(name) {
            None
        } else if demanded.contains(name) {
            Some("a sentence demands a value of")
        } else if started.contains(name) {
            Some("the start applies")
        } else {
            None
        }
    };
    let mut run_met: Vec<RunMet> = Vec::new();
    let collection_sorts: Vec<(Sort, &str, &str, &str, &[Sort])> = collections
        .iter()
        .map(|&(collection, hook, domain, element_sorts)| {
            (
                Sort::Application {
                    name: collection.to_owned(),
                    arguments: Vec::new(),
                },
                collection,
                hook,
                domain,
                element_sorts,
            )
        })
        .collect();
    // The generators no sentence may make one element with another term (the t396 bullet).
    let free = Free {
        candidates: free_candidates(&shared.generators, declarations),
        ties: shared.tied_generators.clone(),
    };
    // Infinitely many terms are infinitely many elements in every model only where the
    // constructors are apart and injective there: Layer 1 ([`Apart`]), beside the free set.
    let apart = shared.apart();
    let unfree = |head: &Symbol| {
        !free.contains(head)
            || (declarations
                .get(head.name.as_str())
                .is_some_and(|declared| has_attribute(declared.attributes, "constructor"))
                && !apart.unequated(head))
    };
    // Whether the generators `heads` build infinitely many terms: some takes a sort not confined
    // finitely (its own, where it is recursive).
    let infinite = |heads: &[&Symbol]| {
        heads.iter().any(|head| {
            let Some(declared) = declarations.get(head.name.as_str()) else {
                return false;
            };
            if declared.parametric {
                head.sort_parameters
                    .first()
                    .is_some_and(|source| !confined.contains_key(source))
            } else {
                declared
                    .argument_sorts
                    .iter()
                    .any(|argument| !confined.contains_key(argument))
            }
        })
    };
    // The sentences at the sort `sort`, confined finitely by a no junk whose generators
    // `generator` tells and which `lead` names (up to "finitely"), of the form `form`: one beside
    // each symbol at `sort`, or at a hooked collection's over it no hook of the collection gives,
    // no generator and not in `determined`; found where a sentence or the start demands a value
    // of it, else kept for where the run meets it.
    let fire = |sort: &Sort,
                generator: &dyn Fn(&str) -> bool,
                determined: &BTreeSet<&str>,
                form: UndecidedForm,
                lead: &dyn Fn() -> String,
                found: &mut Vec<UndecidedSentence>,
                run_met: &mut Vec<RunMet>| {
        for &name in shared.declarations_at_sort(sort) {
            let declared = &declarations[name];
            if declared.parametric || generator(name) {
                continue;
            }
            if determined.contains(name) {
                continue;
            }
            let sentence = |by: &str| UndecidedSentence {
                form,
                sentence: format!(
                    "{}, beside {name} at {sort}, no generator, which {by}",
                    lead()
                ),
            };
            match demander(name, determined) {
                Some(by) => found.push(sentence(by)),
                None => run_met.push(RunMet {
                    symbol: name.to_owned(),
                    found: sentence("the run meets where nothing determines it"),
                }),
            }
        }
        for (collection_sort, collection, hook, domain, element_sorts) in &collection_sorts {
            if !element_sorts.contains(sort) {
                continue;
            }
            for &name in shared.declarations_at_sort(collection_sort) {
                let declared = &declarations[name];
                if declared.parametric
                    || attribute_string(declared.attributes, "hook")
                        .is_some_and(|own| own.starts_with(domain))
                {
                    continue;
                }
                if determined.contains(name) {
                    continue;
                }
                let sentence = |by: &str| UndecidedSentence {
                    form,
                    sentence: format!(
                        "{} and so the elements of the collection sort {collection}{{}} hooked \
                         {hook}, beside {name} at {collection}{{}}, which no hook of the \
                         collection gives and {by}",
                        lead()
                    ),
                };
                match demander(name, determined) {
                    Some(by) => found.push(sentence(by)),
                    None => run_met.push(RunMet {
                        symbol: name.to_owned(),
                        found: sentence("the run meets where nothing determines it"),
                    }),
                }
            }
        }
    };
    let mut found = Vec::new();
    for (pattern, sort, heads, module) in &written {
        if decided.contains(*sort) {
            continue;
        }
        let axiom = || Printer::compact().print_pattern(pattern);
        let Some(readings) = bound(sort, heads, &confined) else {
            // KCore's ruling A, its t396 bullet (NJONE-7): no finite bound, but where the
            // generators build infinitely many terms and some is not free, the elements the sort
            // keeps rest on t396's no confusion at the tied ones, and an application not
            // determined is among them: the point is open, never refused by itself.
            // The point is t396's only where a generator not free is a constructor{}() symbol
            // (k-rust-a8, NJONE-8 (a)): what constructor-attribute-meaning states is the no
            // confusion of those. A function generator is never free, and its terms are its
            // equations' values, of which t396 states nothing.
            let constructor = |head: &Symbol| {
                declarations
                    .get(head.name.as_str())
                    .is_some_and(|declared| {
                        has_attribute(declared.attributes, "constructor")
                            && !has_attribute(declared.attributes, "function")
                    })
            };
            if !infinite(heads) || !heads.iter().any(|head| unfree(head) && constructor(head)) {
                continue;
            }
            let mut tied_cache: Option<String> = None;
            for &name in shared.declarations_at_sort(sort) {
                let declared = &declarations[name];
                if declared.parametric || heads.iter().any(|head| head.name == name) {
                    continue;
                }
                if let Some(by) = applier(name) {
                    let tied = tied_cache.get_or_insert_with(|| {
                        heads
                            .iter()
                            .filter(|head| unfree(head))
                            .map(|head| instance_name(head))
                            .collect::<Vec<_>>()
                            .join(", ")
                    });
                    found.push(UndecidedSentence {
                        form: UndecidedForm::NoJunkUnfree,
                        sentence: format!(
                            "the no-junk axiom {} of the module {module}, whose generators build \
                             infinitely many terms of its sort {sort}, {tied} not free, beside \
                             {name} at {sort}, no generator and not determined, which {by} applies",
                            axiom()
                        ),
                    });
                    break;
                }
                if let Some(out) = start_unfree.as_deref_mut()
                    && !determined.contains(name)
                {
                    let tied = tied_cache.get_or_insert_with(|| {
                        heads
                            .iter()
                            .filter(|head| unfree(head))
                            .map(|head| instance_name(head))
                            .collect::<Vec<_>>()
                            .join(", ")
                    });
                    out.push((
                        name.to_owned(),
                        UndecidedSentence {
                            form: UndecidedForm::NoJunkUnfree,
                            sentence: format!(
                                "the no-junk axiom {} of the module {module}, whose generators \
                                 build infinitely many terms of its sort {sort}, {tied} not free, \
                                 beside {name} at {sort}, no generator and not determined, which \
                                 the start applies",
                                axiom()
                            ),
                        },
                    ));
                }
            }
            continue;
        };
        fire(
            sort,
            &|name| heads.iter().any(|head| head.name == name),
            &determined,
            UndecidedForm::NoJunkBound(readings),
            &|| {
                format!(
                    "the no-junk axiom {} of the module {module}, whose generators confine its \
                     sort {sort} finitely",
                    axiom()
                )
            },
            &mut found,
            &mut run_met,
        );
    }
    // kk:t396-ctor-attribute-alone's default no junk (AUDIT396-2, a8's ruling G1), at each sort
    // with constructors and no written no-junk sentence (a8's ruling (B)): the written ones hold as
    // written, and t396's where none is written, so a sort either confines finitely is confined.
    // The least fixed point is taken again over both, from the written sentences' alone, and a
    // sort it adds is one whose bound rests on t396's default somewhere: there every firing is
    // new (the written sentences' fired at none of those sorts), and is refused in both modes
    // ([`UndecidedForm::NoJunkDefaultBound`]). A seeding that confines no new sort moves nothing;
    // what the written sentences alone found above stands as found, their t396 bullet included.
    if defaults.is_empty() {
        return (found, run_met);
    }
    let firm: BTreeSet<Sort> = confined.keys().cloned().collect();
    let default_bound = |default: &DefaultNoJunk<'_>,
                         confined: &BTreeMap<Sort, ValueCountReadings>|
     -> Option<ValueCountReadings> {
        let mut readings = bound(&default.sort, &default.constructors, confined)?;
        for source in &default.sources {
            readings = readings.union(*confined.get(source)?);
        }
        Some(readings)
    };
    loop {
        let mut grown = false;
        for (_, sort, heads, _) in &written {
            if !confined.contains_key(*sort)
                && let Some(readings) = bound(sort, heads, &confined)
            {
                confined.insert((*sort).clone(), readings);
                grown = true;
            }
        }
        for default in defaults {
            if !confined.contains_key(&default.sort)
                && let Some(readings) = default_bound(default, &confined)
            {
                confined.insert(default.sort.clone(), readings);
                grown = true;
            }
        }
        if !grown {
            break;
        }
    }
    if confined.len() == firm.len() {
        return (found, run_met);
    }
    let seeded = |sort: &Sort| {
        confined.contains_key(sort) && !firm.contains(sort) && !decided.contains(sort)
    };
    // The constructors of variable result sort, whose instances no default here counts
    // (VARCTOR, [`DefaultNoJunk::uncounted`]). Read without them, a default's generators are
    // fewer, so it confines a sort wherever the full set does and more: each firing below is a
    // refusal in both modes, so firing over the fewer is sound, and every one names them.
    let uncounted: BTreeSet<&str> = defaults
        .iter()
        .flat_map(|default| &default.uncounted)
        .map(|symbol| symbol.name.as_str())
        .collect();
    let uncounted_note = || {
        if uncounted.is_empty() {
            String::new()
        } else {
            format!(
                ", the instance there of the constructor of variable result sort {} a generator \
                 krust does not count",
                uncounted.iter().copied().collect::<Vec<_>>().join(", ")
            )
        }
    };
    // Determined as read with the defaults' generators too: NJONE's notion of determined is the
    // same whichever no junk confines the sort. Not where a default misses its uncounted
    // generators: left sides covering the fewer would determine a symbol the full set leaves
    // undetermined, and keep a firing back; there the written sentences' alone are read.
    let determined = if uncounted.is_empty() {
        determined_symbols_with(
            errata_declarations,
            modules,
            declarations,
            &shared.generators,
            &shared.separators,
            defaults,
        )
    } else {
        determined.clone()
    };
    for (pattern, sort, heads, module) in &written {
        if !seeded(sort) || bound(sort, heads, &confined).is_none() {
            continue;
        }
        fire(
            sort,
            &|name| heads.iter().any(|head| head.name == name),
            &determined,
            UndecidedForm::NoJunkDefaultBound,
            &|| {
                format!(
                    "the no-junk axiom {} of the module {module}, whose generators confine its \
                     sort {sort} finitely given kk:t396-ctor-attribute-alone's default no junk at \
                     a sort they take{}",
                    Printer::compact().print_pattern(pattern),
                    uncounted_note()
                )
            },
            &mut found,
            &mut run_met,
        );
    }
    for default in defaults {
        if !seeded(&default.sort) {
            continue;
        }
        let sort = &default.sort;
        fire(
            sort,
            &|name| default.constructors.iter().any(|head| head.name == name),
            &determined,
            UndecidedForm::NoJunkDefaultBound,
            &|| {
                let generators = default
                    .constructors
                    .iter()
                    .map(|head| head.name.clone())
                    .chain(
                        default
                            .sources
                            .iter()
                            .map(|source| format!("inj{{{source}, {sort}}}")),
                    )
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "kk:t396-ctor-attribute-alone's default no junk at {sort}, whose generators \
                     {generators} confine its sort {sort} finitely{}",
                    uncounted_note()
                )
            },
            &mut found,
            &mut run_met,
        );
    }
    (found, run_met)
}

/// kk:t396-ctor-attribute-alone's default no junk at a sort with constructors
/// ([`default_no_junks`]): the sort and its generators.
#[derive(Clone)]
struct DefaultNoJunk<'m> {
    sort: Sort,
    /// The symbols of result sort `sort` that carry `constructor{}()`, those heading an equation
    /// and those with sort parameters included, then the generator members of result `sort` that
    /// carry none (t396 [ruling.kore], members bullet; [`no_base::generator_member`]): every
    /// generator but the injections.
    constructors: Vec<&'m Symbol>,
    /// The symbols carrying `constructor{}()` whose result sort is a sort variable: each builds an
    /// element at every sort, and its instance at `sort` is a generator there too (t396 (14), per
    /// instance), which `constructors` leaves out (VARCTOR). Where one is, the no junk is read
    /// over a set missing a generator: its consumers refuse where they would read it (each
    /// trigger needing every generator alike is necessary for the full set's), and never answer
    /// from it.
    uncounted: Vec<&'m Symbol>,
    /// The sorts below `sort` along the written subsort relation, closed under transitivity: each
    /// injection `inj{S', sort}` from one is a generator.
    sources: Vec<Sort>,
}

/// The default no junks of the theory of `modules` (AUDIT396-2, a8's ruling G1): at each sort
/// with constructors, the no junk
/// kk:t396-ctor-attribute-alone's default `constructors-unless-equated` states, over the
/// generators its reason (14) reads: every symbol of that result sort carrying
/// `constructor{}()`, those heading an equation included, every overload member of that result
/// sort carrying neither `function{}()` nor `hook{}(..)`, with or without `constructor{}()`
/// (t396 [ruling.kore], members bullet: "The no junk, where a reading states it, still counts
/// members among the sort's generators"; (14), narrowed by KCore 2026-12-05: kompile's written no
/// junk lists no function member; the test is [`no_base::generator_member`],
/// [`no_base::no_base_sort`]'s too), and the injections
/// `inj{S', S}` from the sorts below along the written subsort sentences (`subsort{S', S}()`,
/// closed under transitivity), no erratum's ruling leaving one out. Members alone state no no
/// junk: a sort where no symbol carries `constructor{}()` has none here. A sort with a written
/// no-junk sentence is
/// returned too, and its caller drops it (AUDIT396-4, a8's ruling (B): t396 bears only where no
/// written sentence decides the fact, t816 (3)).
///
/// Given up, and so no sort's here, where a sort's generators are not counted:
/// - a sort with domain values (a sort hook, or `hasDomainValues{}()`): its domain values are
///   generators too (t396 (13), (14)), of a number krust does not count;
/// - a sort with sort parameters, or one declared nowhere;
/// - every sort, where a generator member's result sort is a sort variable, which builds elements
///   at every sort. For such a member, and any sort-parametric generator member,
///   [`no_junk_bound_sentences`] refuses ([`parametric_member`]): its instances are counted
///   nowhere here, and reading the theory without them would weaken it.
///
/// A symbol carrying `constructor{}()` whose result sort is a sort variable (VARCTOR) builds an
/// element at every sort, and its instance there carries the attribute as a constructor of that
/// sort does: a generator at each sort (t396 (14), per instance), and a sort with no other
/// constructor has a default no junk too. Such a constructor is not counted: it is kept apart in
/// each default's `uncounted` ([`DefaultNoJunk::uncounted`]), where every consumer refuses rather
/// than read the default without it. Before VARCTOR every default was given up here, silently,
/// and each consumer read the theory without any, a no junk missing where t396 states one.
///
/// A constructor with sort parameters stays among its sort's generators, so its sort is never
/// confined ([`no_junk_bound_sentences`]'s `bound` reads no sort-parametric generator but an
/// injection).
fn default_no_junks<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
) -> Vec<DefaultNoJunk<'m>> {
    let sentences = || modules.iter().flat_map(|module| &module.sentences);
    // The sorts declared with no sort parameter, no sort hook and no domain values.
    let counted: BTreeSet<&str> = sentences()
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                hooked,
                name,
                parameters,
                attributes,
            } if !*hooked
                && parameters.is_empty()
                && attribute_string(attributes, "hook").is_none()
                && !has_attribute(attributes, "hasDomainValues") =>
            {
                Some(name.as_str())
            }
            _ => None,
        })
        .collect();
    // The overload members, generators of the no junk whether or not they carry
    // `constructor{}()` where they carry neither `function{}()` nor `hook{}(..)` (t396
    // [ruling.kore], members bullet; (14), narrowed), by the one generator-member test
    // ([`no_base::generator_member`]).
    let members = no_base::overload_members(sentences());
    let mut constructors: BTreeMap<Sort, Vec<&'m Symbol>> = BTreeMap::new();
    // The generator members that carry no `constructor{}()`, by result sort: generators only at a
    // sort with a symbol carrying the attribute, where the reading states the no junk.
    let mut member_generators: BTreeMap<&Sort, Vec<&'m Symbol>> = BTreeMap::new();
    // The constructors whose result sort is a sort variable, each one at every sort (VARCTOR).
    let mut uncounted: Vec<&'m Symbol> = Vec::new();
    for sentence in sentences() {
        let Sentence::SymbolDeclaration {
            symbol,
            result_sort,
            attributes,
            ..
        } = sentence
        else {
            continue;
        };
        let carries = has_attribute(attributes, "constructor");
        if (!carries && !no_base::generator_member(&members, symbol.name.as_str(), attributes))
            || has_attribute(attributes, "sortInjection")
        {
            continue;
        }
        if matches!(result_sort, Sort::Variable(_)) {
            if !carries {
                return Vec::new();
            }
            uncounted.push(symbol);
            continue;
        }
        if carries {
            constructors
                .entry(result_sort.clone())
                .or_default()
                .push(symbol);
        } else {
            member_generators
                .entry(result_sort)
                .or_default()
                .push(symbol);
        }
    }
    // A constructor at a sort variable is one at every sort: each counted sort has constructors,
    // and so a default no junk, its members among the generators.
    if !uncounted.is_empty() {
        for name in &counted {
            constructors
                .entry(Sort::Application {
                    name: (*name).to_owned(),
                    arguments: Vec::new(),
                })
                .or_default();
        }
    }
    for (sort, members) in member_generators {
        if let Some(found) = constructors.get_mut(sort) {
            found.extend(members);
        }
    }
    // The written subsort pairs, indexed by greater sort for O(reachable) reverse traversal.
    let mut lesser_of: BTreeMap<&Sort, Vec<&Sort>> = BTreeMap::new();
    for sentence in sentences() {
        if errata::matching_in(errata_declarations, sentence).is_some() {
            continue;
        }
        let Sentence::Axiom { attributes, .. } = sentence else {
            continue;
        };
        for attribute in &attributes.0 {
            if let Pattern::Application { symbol, arguments } = attribute
                && symbol.name == KoreAttribute::Subsort.as_str()
                && arguments.is_empty()
                && let [lesser, greater] = symbol.sort_parameters.as_slice()
            {
                lesser_of.entry(greater).or_default().push(lesser);
            }
        }
    }
    constructors
        .into_iter()
        .filter_map(|(sort, constructors)| {
            let Sort::Application { name, arguments } = &sort else {
                return None;
            };
            if !arguments.is_empty() || !counted.contains(name.as_str()) {
                return None;
            }
            let mut sources: BTreeSet<&Sort> = BTreeSet::new();
            let mut frontier = vec![&sort];
            while let Some(greater) = frontier.pop() {
                for &lesser in lesser_of.get(greater).into_iter().flatten() {
                    if *lesser != sort && sources.insert(lesser) {
                        frontier.push(lesser);
                    }
                }
            }
            let sources = sources.into_iter().cloned().collect();
            Some(DefaultNoJunk {
                sort,
                constructors,
                uncounted: uncounted.clone(),
                sources,
            })
        })
        .collect()
}

/// The first generator member of the theory of `modules` ([`no_base::generator_member`]) that
/// carries no `constructor{}()` and has sort parameters or a sort variable as result, where some
/// symbol other than a sort injection carries `constructor{}()` (so that t396's default states a
/// no junk somewhere, which the member widens at its instances): t396 (14) reads such a member at
/// each instance (a sort variable in a `symbol-overload{}(..)` argument names the member at every
/// instance), which [`default_no_junks`] does not count. At a variable result it gives up every
/// default; at a plain one it counts the member whole, which leaves its sort never confined.
/// Either reads a weaker theory than the default's.
fn parametric_member<'m>(modules: &[&'m Module]) -> Option<&'m str> {
    let sentences = || modules.iter().flat_map(|module| &module.sentences);
    let members = no_base::overload_members(sentences());
    let declarations = || {
        sentences().filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                result_sort,
                attributes,
                ..
            } if !has_attribute(attributes, "sortInjection") => {
                Some((symbol, result_sort, attributes))
            }
            _ => None,
        })
    };
    if !declarations().any(|(_, _, attributes)| has_attribute(attributes, "constructor")) {
        return None;
    }
    declarations()
        .find(|(symbol, result_sort, attributes)| {
            !has_attribute(attributes, "constructor")
                && no_base::generator_member(&members, symbol.name.as_str(), attributes)
                && (!symbol.sort_parameters.is_empty() || matches!(result_sort, Sort::Variable(_)))
        })
        .map(|(symbol, ..)| symbol.name.as_str())
}

/// The symbols a sentence of the theory of `modules` demands a value of (KCore's demand route,
/// NJONE-9 (1), 2026-12-05): under a no-junk bound, an application no sentence determines has
/// none or one value of its sort (kk:t13-fn-no-equation's default `rest`), and where it has one
/// that value is some generator's, which the bound does not say. That collapse bears on the text's
/// models only where a sentence asks something of the application. Read per sentence, every
/// axiom of the theory and every claim, no simplification (a claim of the run's, which equates
/// nothing of the theory: kk:t217-simp-ens, NJONE-5 (1)) and no erratum's:
/// - a symbol's own one-value sentence ([`existence_head`]) states only that it has one value,
///   at whatever element: it demands nothing of the symbol, and every other symbol it applies;
/// - a rewrite axiom `\rewrites(L, R)`: `L` and the conditions of `R` (its `\and` operands that are
///   no term, such as an ensures) demand; `R`'s terms are the state the run reaches, which demand
///   only where the run meets them ([`RunMet`], (2));
/// - an equation `\implies(P, \equals(f(t1, .., tn), R))` (an ensures beside the `\equals`, or a
///   bare `\equals` read with its first side as `f`'s) whose `f` is no generator: `P`, the ensures
///   and the `ti` demand. `R` demands only where `f` has a one-value fact (a written one-value
///   sentence, or `functional{}()`, `total{}()` or `constructor{}()`): there `f(t1, .., tn)` has a
///   value, and so `R` must; where `f` has none, `R` without a value leaves `f(t1, .., tn)`
///   without one, which no sentence denies. The application `f(t1, .., tn)` itself demands
///   nothing where the equation gives its value, its arguments (read through their memberships)
///   built from constructors and injections Layer 1 keeps apart and element variables
///   ([`Separators::apart_built`]: an apartness claim, so APART, never the free set) and no
///   sibling of its number giving another value there ([`conflicting`]); otherwise (an argument
///   a function or a constructor not kept apart builds, which another equation may make one with
///   another argument, or a sibling of one number) it demands;
/// - every other sentence (a written apartness or meet, a no-junk sentence, a claim, ...)
///   demands at every application it holds.
fn demanded_symbols_with<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    declarations: &BTreeMap<&'m str, Declared<'m>>,
    generators: &BTreeSet<&'m str>,
    separators: &Separators<'m>,
) -> BTreeSet<&'m str> {
    let read: Vec<(&'m Pattern, &'m Attributes, bool)> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } if !has_attribute(attributes, "simplification")
                && errata::matching_in(errata_declarations, sentence).is_none() =>
            {
                Some((pattern.as_ref(), attributes, true))
            }
            Sentence::Claim {
                pattern,
                attributes,
                ..
            } if !has_attribute(attributes, "simplification") => {
                Some((pattern.as_ref(), attributes, false))
            }
            _ => None,
        })
        .collect();
    // The symbols with a one-value fact: a written one-value sentence, or an attribute stating
    // a value at every argument.
    let mut one_value: BTreeSet<&str> = read
        .iter()
        .filter(|(_, _, axiom)| *axiom)
        .filter_map(|(pattern, _, _)| existence_head(pattern))
        .map(|head| head.name.as_str())
        .collect();
    one_value.extend(
        declarations
            .iter()
            .filter(|(_, declared)| {
                ["functional", "total", "constructor"]
                    .iter()
                    .any(|key| has_attribute(declared.attributes, key))
            })
            .map(|(&name, _)| name),
    );
    // The symbols two equations of one number may give two values at one argument.
    let mut equations: BTreeMap<&str, Vec<DefiningEquation<'m>>> = BTreeMap::new();
    for (pattern, attributes, axiom) in &read {
        if *axiom
            && let Some(equation) = defining_equation(pattern, attributes)
            && !generators.contains(equation.head.name.as_str())
        {
            equations
                .entry(equation.head.name.as_str())
                .or_default()
                .push(equation);
        }
    }
    let conflicted: BTreeSet<&str> = equations
        .iter()
        .filter(|(_, defined)| conflicting(defined, separators))
        .map(|(&name, _)| name)
        .collect();
    let mut demanded: BTreeSet<&'m str> = BTreeSet::new();
    for (pattern, attributes, axiom) in read {
        if !axiom {
            demanded.extend(applied_symbols(pattern));
            continue;
        }
        if let Some(own) = existence_head(pattern) {
            demanded.extend(
                applied_symbols(pattern)
                    .into_iter()
                    .filter(|name| *name != own.name),
            );
            continue;
        }
        if let Pattern::Rewrites { left, right, .. } = pattern {
            demanded.extend(applied_symbols(left));
            rewrite_conditions(right, &mut demanded);
            continue;
        }
        // Whether the equation gives its own head application's value ([`demanded_symbols`]).
        let gives_value = defining_equation(pattern, attributes).is_some_and(|equation| {
            !conflicted.contains(equation.head.name.as_str())
                && equation
                    .arguments
                    .iter()
                    .all(|argument| separators.apart_built(argument))
        });
        equation_demands(pattern, generators, &one_value, gives_value, &mut demanded);
    }
    demanded
}

/// The symbols the conditions of a rewrite axiom's right side `right` apply, into `demanded`:
/// its `\and` operands that are no term (an ensures, a membership), each whole. A term is the
/// state the run reaches, read where the run meets it ([`demanded_symbols`]).
fn rewrite_conditions<'p>(right: &'p Pattern, demanded: &mut BTreeSet<&'p str>) {
    match right {
        Pattern::And { arguments, .. } => {
            for argument in arguments {
                rewrite_conditions(argument, demanded);
            }
        }
        Pattern::Application { .. }
        | Pattern::AssociativeApplication { .. }
        | Pattern::Variable(_)
        | Pattern::DomainValue { .. }
        | Pattern::String(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => {}
        condition => demanded.extend(applied_symbols(condition)),
    }
}

/// The symbols the sentence `pattern`, read as an equation, demands a value of, into `demanded`
/// ([`demanded_symbols`]): `gives_value` says whether its head application's value is the one
/// the equation gives, and `one_value` holds the symbols with a one-value fact.
fn equation_demands<'p>(
    pattern: &'p Pattern,
    generators: &BTreeSet<&str>,
    one_value: &BTreeSet<&str>,
    gives_value: bool,
    demanded: &mut BTreeSet<&'p str>,
) {
    match pattern {
        Pattern::Implies { left, right, .. } => {
            demanded.extend(applied_symbols(left));
            equation_demands(right, generators, one_value, gives_value, demanded);
        }
        Pattern::And { arguments, .. }
            if matches!(arguments.first(), Some(Pattern::Equals { .. })) =>
        {
            for ensures in &arguments[1..] {
                demanded.extend(applied_symbols(ensures));
            }
            equation_demands(&arguments[0], generators, one_value, gives_value, demanded);
        }
        Pattern::Equals { left, right, .. } => match without_top(left) {
            Pattern::Application { symbol, arguments }
                if !generators.contains(symbol.name.as_str()) =>
            {
                for argument in arguments {
                    demanded.extend(applied_symbols(argument));
                }
                if !gives_value {
                    demanded.insert(symbol.name.as_str());
                }
                if one_value.contains(symbol.name.as_str()) {
                    demanded.extend(applied_symbols(right));
                }
            }
            _ => {
                demanded.extend(applied_symbols(left));
                demanded.extend(applied_symbols(right));
            }
        },
        other => demanded.extend(applied_symbols(other)),
    }
}

/// The free generators of the theory of `modules` (NJONE-4 (C), narrowed by k-rust-a8 for
/// NJONE-5 (2)), each instance apart ([`Ties`]).
pub(crate) struct Free<'m> {
    /// The generators ([`generators`]) declaring `constructor{}()` or `sortInjection{}()` and not
    /// `function{}()`.
    candidates: BTreeSet<&'m str>,
    /// The tied instances ([`tied_generators`]).
    ties: Ties<'m>,
}

impl Free<'_> {
    /// Whether the instance `symbol` (its name at its sort arguments) is a free generator.
    pub(crate) fn contains(&self, symbol: &Symbol) -> bool {
        self.candidates.contains(symbol.name.as_str()) && !self.ties.ties(symbol)
    }
}

/// The free generators of the theory of `modules`: the instances of the generators
/// ([`generators`]) that are not `function{}()` and not tied ([`tied_generators`]). A function
/// generator, `function{}()` listed in a no-junk sentence, is never free: its terms are values of
/// its equations, not elements it builds.
#[cfg(test)]
fn free_generators<'m>(
    definition: &Definition,
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    declarations: &BTreeMap<&'m str, Declared<'m>>,
) -> Free<'m> {
    Free {
        candidates: free_candidates(&generators(errata_declarations, modules), declarations),
        ties: tied_generators(definition, errata_declarations, modules, declarations),
    }
}

/// The generators among `generators` that may be free: declared `constructor{}()` or
/// `sortInjection{}()`, and not `function{}()`.
fn free_candidates<'m>(
    generators: &BTreeSet<&'m str>,
    declarations: &BTreeMap<&'m str, Declared<'m>>,
) -> BTreeSet<&'m str> {
    generators
        .iter()
        .copied()
        .filter(|name| {
            // Freeness rests on kk:t396-ctor-attribute-alone (constructors) and
            // kk:t401-inj-ctor-distinct (injections): a listed symbol declaring neither is not
            // free (an open question for a8, NJONE-5).
            declarations.get(name).is_some_and(|declared| {
                !has_attribute(declared.attributes, "function")
                    && (has_attribute(declared.attributes, "constructor")
                        || has_attribute(declared.attributes, "sortInjection"))
            })
        })
        .collect()
}

/// The convention laws whose attributes tie generators: a law equates its terms with others.
const LAWS: [&str; 6] = [
    "assoc",
    "comm",
    "idem",
    "unit",
    "overload",
    "symbol-overload",
];

/// The tied generators of the theory of `modules` by KCore's whitelist (2026-12-05, sound by
/// construction; k-rust-a8's rulings (ii-a) to (ii-c) of 2026-12-05 with KCore's riders): a
/// generator instance not tied by a convention law ([`law_ties`]) is free only where every
/// occurrence of it in a sentence of the theory (no `simplification{}()` claim,
/// kk:t217-simp-ens; no erratum) is one of:
/// - its own one-value sentence `\exists V. \equals(V, g(X1, .., Xn))` (a functional or a
///   subsort sentence, [`one_value_head`]);
/// - the no-junk `\or` ([`no_junk_heads`]);
/// - a written apartness `\not(\and(a(..), b(..)))` or injectivity
///   `\implies(\and(c(..), c(..)), c(..))` over variables ([`apartness_or_injectivity`]);
/// - a `\rewrites` axiom: by kk:t02 (2)/(3) a rule constrains only `\next`, restricted to the
///   instances whose result has a value, so it never makes two terms one element nor forces its
///   left side empty. A written `\next` (`\implies(P, \next(Q))` too) is no rule and not listed;
/// - in an equation of a function `f` ([`function_equation`]): an argument pattern of its left
///   side (a head argument, or `P` of a membership `\in(Xi, P)` of an argument variable on the
///   premise's `\and` spine); another premise conjunct where `f` is exempt
///   ([`Decided::exempt`]); its right side where `f` meets (d) ([`Decided::met`]) and the left
///   side is linear (INTERIM: a non-linear left side ties its right side's generators).
///
/// Any other occurrence ties the instance it writes ([`Ties::tie`]); an alias's body ties too.
///
/// (d) reads the separation of `f`'s equations ([`Separators::separated`]), which reads Layer 1's
/// apartness ([`Apart`], k-rust-a8's ruling (d) of 2026-12-05: t396 (4)'s clash gated by its own
/// syntactic precondition) and never the free set: one pass, no fixed point, and no generator
/// free on its own account.
#[cfg(test)]
pub(crate) fn tied_generators<'m>(
    definition: &Definition,
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    declarations: &BTreeMap<&'m str, Declared<'m>>,
) -> Ties<'m> {
    let generators = generators(errata_declarations, modules);
    let axioms = equation_axioms(errata_declarations, modules);
    // (d)'s separation reads Layer 1's apartness only ([`Apart`]), never the free set it
    // decides: one pass, no fixed point.
    let separators = Separators::of(definition, errata_declarations, modules, declarations);
    tied_generators_with(
        errata_declarations,
        modules,
        declarations,
        &generators,
        &axioms,
        &separators,
    )
}

fn tied_generators_with<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    declarations: &BTreeMap<&'m str, Declared<'m>>,
    generators: &BTreeSet<&'m str>,
    axioms: &BTreeMap<&'m str, Vec<EquationAxiom<'m>>>,
    separators: &Separators<'m>,
) -> Ties<'m> {
    let functions: BTreeSet<&'m str> = declarations
        .iter()
        .filter(|(name, declared)| {
            has_attribute(declared.attributes, "function") && !generators.contains(*name)
        })
        .map(|(name, _)| *name)
        .collect();
    let namings = Namings::of(errata_declarations, modules, declarations, &functions);
    let exempt = namings.exempt(&functions, axioms);
    let decided = Decided {
        met: namings.met(separators, &functions, axioms),
        exempt,
    };
    unlisted_ties(
        errata_declarations,
        modules,
        generators,
        &functions,
        &decided,
    )
}

/// The functions whose equations' premises and right sides the whitelist lists
/// ([`tied_generators`]).
struct Decided<'m> {
    /// The functions meeting (d): their equations pairwise separated
    /// ([`Separators::separated`]) and nothing else naming them ([`Namings`]).
    met: BTreeSet<&'m str>,
    /// The functions whose premises are exempt (k-rust-a8's ruling (ii-b), with KCore's rider
    /// that it rests on no freeness under decision): named nowhere else ([`Namings`]: opaque),
    /// every right side a domain value (one element, and two of different texts apart by
    /// kk:t405-hook-attribute (D)) with nothing but `\top` beside it, and any two equations of a
    /// number apart (kk:t12-eq-priority-owise [ruling.kore]) or of one right side. Then a model
    /// makes every claim `f(args) = t` true at every valuation, whatever the premises' generator
    /// terms denote, so a premise states nothing of them.
    exempt: BTreeSet<&'m str>,
}

/// Who names each function, read once (KCore's ruling Q-O11: every sentence a symbol occurs in
/// gives its values; (ii-c)): the functions some sentence names outside what (d) allows, and,
/// for each function, the functions of another group ([`Self::group`]) whose equation's right
/// side names it.
struct Namings<'m> {
    /// Named by a sentence that is neither its group's equation, its own one-value sentence, a
    /// `\rewrites` axiom (kk:t02: a rule states nothing of a function's values), nor the right
    /// side of a linear equation of another function; or carrying a `hook` or a convention law,
    /// or named by one, which gives it values beside its equations.
    blocked: BTreeSet<&'m str>,
    /// For each function, the functions outside its group whose linear equation's right side
    /// names it.
    callers: BTreeMap<&'m str, BTreeSet<&'m str>>,
    /// Each function's group: the strongly connected component of "occurs in an equation of"
    /// (KCore's rider on (ii-c): a mutually recursive group is one symbol under the
    /// self-recursion checks, and never admits its members on each other's account).
    group: BTreeMap<&'m str, usize>,
}

impl<'m> Namings<'m> {
    fn of(
        errata_declarations: &errata::Declarations<'_>,
        modules: &[&'m Module],
        declarations: &BTreeMap<&'m str, Declared<'m>>,
        functions: &BTreeSet<&'m str>,
    ) -> Self {
        let mut blocked: BTreeSet<&'m str> = functions
            .iter()
            .copied()
            .filter(|name| {
                declarations.get(name).is_some_and(|declared| {
                    attribute(declared.attributes, "hook").is_some()
                        || LAWS
                            .iter()
                            .any(|law| has_attribute(declared.attributes, law))
                })
            })
            .collect();
        // (callee, caller, only in the caller's right side, the caller's left side linear)
        let mut occurrences: Vec<(&'m str, &'m str, bool, bool)> = Vec::new();
        let mut edges: BTreeMap<&'m str, BTreeSet<&'m str>> = BTreeMap::new();
        let counts = |pattern: &'m Pattern| {
            let mut found: BTreeMap<&'m str, usize> = BTreeMap::new();
            for symbol in applied(pattern) {
                if functions.contains(symbol.name.as_str()) {
                    *found.entry(symbol.name.as_str()).or_default() += 1;
                }
            }
            found
        };
        for module in modules {
            for sentence in &module.sentences {
                let (pattern, attributes) = match sentence {
                    Sentence::Axiom {
                        pattern,
                        attributes,
                        ..
                    } => (pattern.as_ref(), attributes),
                    Sentence::AliasDeclaration { right, .. } => {
                        blocked.extend(counts(right).into_keys());
                        continue;
                    }
                    Sentence::SymbolDeclaration { attributes, .. } => {
                        for law in LAWS {
                            if let Some(named) = attribute(attributes, law) {
                                blocked.extend(
                                    applied_symbols(named)
                                        .into_iter()
                                        .filter(|name| functions.contains(name)),
                                );
                            }
                        }
                        continue;
                    }
                    _ => continue,
                };
                if has_attribute(attributes, "simplification")
                    || errata::matching_in(errata_declarations, sentence).is_some()
                {
                    continue;
                }
                let body = without_forall(pattern);
                if matches!(body, Pattern::Rewrites { .. }) || one_value_head(body).is_some() {
                    continue;
                }
                let Some(equation) = function_equation(body, functions) else {
                    blocked.extend(counts(body).into_keys());
                    continue;
                };
                let caller = equation.head.name.as_str();
                let linear = left_linear(equation.arguments, equation.premise);
                let in_right = counts(equation.right);
                let mut all = counts(body);
                if let Some(count) = all.get_mut(caller) {
                    *count -= 1;
                }
                for (callee, count) in all {
                    if callee == caller || count == 0 {
                        continue;
                    }
                    edges.entry(caller).or_default().insert(callee);
                    let only_right = in_right.get(callee).copied().unwrap_or(0) == count;
                    occurrences.push((callee, caller, only_right, linear));
                }
            }
        }
        let group = components(functions, &edges);
        let mut callers: BTreeMap<&'m str, BTreeSet<&'m str>> = BTreeMap::new();
        for (callee, caller, only_right, linear) in occurrences {
            if group.get(callee) == group.get(caller) {
                continue;
            }
            if only_right && linear {
                callers.entry(callee).or_default().insert(caller);
            } else {
                blocked.insert(callee);
            }
        }
        Namings {
            blocked,
            callers,
            group,
        }
    }

    /// The functions meeting (d) at `separators`: the least fixed point from none (KCore's rider
    /// on (ii-c)) of the groups whose members are not blocked, have their equations pairwise
    /// separated ([`Separators::separated`]), and are named outside the group only by right
    /// sides of functions already meeting (d).
    fn met(
        &self,
        separators: &Separators<'_>,
        functions: &BTreeSet<&'m str>,
        axioms: &BTreeMap<&'m str, Vec<EquationAxiom<'m>>>,
    ) -> BTreeSet<&'m str> {
        let mut members: BTreeMap<usize, Vec<&'m str>> = BTreeMap::new();
        for name in functions {
            members.entry(self.group[name]).or_default().push(name);
        }
        let candidates: Vec<&Vec<&'m str>> = members
            .values()
            .filter(|group| {
                group.iter().all(|name| {
                    !self.blocked.contains(name)
                        && axioms.get(name).is_none_or(|equations| {
                            equations.iter().enumerate().all(|(index, equation)| {
                                equations[index + 1..]
                                    .iter()
                                    .all(|sibling| separators.separated(equation, sibling))
                            })
                        })
                })
            })
            .collect();
        let mut met = BTreeSet::new();
        loop {
            let before = met.len();
            for group in &candidates {
                if met.contains(group[0]) {
                    continue;
                }
                let admitted = group.iter().all(|name| {
                    self.callers
                        .get(name)
                        .is_none_or(|callers| callers.iter().all(|caller| met.contains(caller)))
                });
                if admitted {
                    met.extend(group.iter().copied());
                }
            }
            if met.len() == before {
                return met;
            }
        }
    }

    /// The functions whose premises are exempt ([`Decided::exempt`]).
    fn exempt(
        &self,
        functions: &BTreeSet<&'m str>,
        axioms: &BTreeMap<&'m str, Vec<EquationAxiom<'m>>>,
    ) -> BTreeSet<&'m str> {
        functions
            .iter()
            .copied()
            .filter(|name| {
                !self.blocked.contains(name)
                    && !self.callers.contains_key(name)
                    && axioms.get(name).is_some_and(|equations| {
                        equations
                            .iter()
                            .all(|equation| domain_value_side(equation.value).is_some())
                            && equations.iter().enumerate().all(|(index, equation)| {
                                equations[index + 1..].iter().all(|sibling| {
                                    matches!(
                                        (equation.number(), sibling.number()),
                                        (Some(one), Some(other)) if one != other
                                    ) || domain_value_side(equation.value)
                                        == domain_value_side(sibling.value)
                                })
                            })
                    })
            })
            .collect()
    }
}

/// The domain value a right side states, alone or with `\top` conjuncts beside it.
fn domain_value_side(side: &Pattern) -> Option<&Pattern> {
    let one = match side {
        Pattern::And { arguments, .. } => {
            let mut rest = arguments
                .iter()
                .filter(|operand| !matches!(operand, Pattern::Top { .. }));
            match (rest.next(), rest.next()) {
                (Some(one), None) => one,
                _ => return None,
            }
        }
        _ => side,
    };
    matches!(one, Pattern::DomainValue { .. }).then_some(one)
}

/// The strongly connected components of the graph `edges` over `nodes`, each node's by number.
fn components<'m>(
    nodes: &BTreeSet<&'m str>,
    edges: &BTreeMap<&'m str, BTreeSet<&'m str>>,
) -> BTreeMap<&'m str, usize> {
    // Kosaraju: the nodes by finishing order, then the reversed graph from the last finished.
    let mut order: Vec<&'m str> = Vec::new();
    let mut seen: BTreeSet<&'m str> = BTreeSet::new();
    for &root in nodes {
        if !seen.insert(root) {
            continue;
        }
        let mut stack: Vec<(&'m str, Vec<&'m str>)> = vec![(
            root,
            edges.get(root).into_iter().flatten().copied().collect(),
        )];
        while let Some((node, pending)) = stack.last_mut() {
            if let Some(next) = pending.pop() {
                if nodes.contains(next) && seen.insert(next) {
                    let successors = edges.get(next).into_iter().flatten().copied().collect();
                    stack.push((next, successors));
                }
            } else {
                order.push(*node);
                stack.pop();
            }
        }
    }
    let mut reversed: BTreeMap<&'m str, Vec<&'m str>> = BTreeMap::new();
    for (from, targets) in edges {
        for to in targets {
            reversed.entry(to).or_default().push(from);
        }
    }
    let mut component: BTreeMap<&'m str, usize> = BTreeMap::new();
    for (number, &root) in order.iter().rev().enumerate() {
        if component.contains_key(root) {
            continue;
        }
        let mut stack = vec![root];
        component.insert(root, number);
        while let Some(node) = stack.pop() {
            for &from in reversed.get(node).into_iter().flatten() {
                if nodes.contains(from) && !component.contains_key(from) {
                    component.insert(from, number);
                    stack.push(from);
                }
            }
        }
    }
    component
}

/// An equation of a function as the whitelist reads it: `\implies(P, \equals(f(T1, .., Tn), Q))`
/// with `f` among `functions` (kk:t12-eq-priority-owise [ruling.kore]'s key form).
struct FunctionEquation<'m> {
    head: &'m Symbol,
    arguments: &'m [Pattern],
    premise: &'m Pattern,
    /// `Q` up to its `\top` conjuncts, or `Q`'s first operand where other conjuncts stand beside
    /// it (an ensures).
    right: &'m Pattern,
    /// The conjuncts of `Q` beside [`Self::right`] that are no `\top`.
    beside: Vec<&'m Pattern>,
}

/// The equation of a function [`FunctionEquation`] reads in `body`.
fn function_equation<'m>(
    body: &'m Pattern,
    functions: &BTreeSet<&str>,
) -> Option<FunctionEquation<'m>> {
    let Pattern::Implies {
        left: premise,
        right,
        ..
    } = body
    else {
        return None;
    };
    let Pattern::Equals {
        left: applied,
        right: value,
        ..
    } = right.as_ref()
    else {
        return None;
    };
    let Pattern::Application {
        symbol: head,
        arguments,
    } = applied.as_ref()
    else {
        return None;
    };
    if !functions.contains(head.name.as_str()) {
        return None;
    }
    let (right, beside) = match value.as_ref() {
        Pattern::And {
            arguments: parts, ..
        } if !parts.is_empty() => (
            &parts[0],
            parts[1..]
                .iter()
                .filter(|part| !matches!(part, Pattern::Top { .. }))
                .collect(),
        ),
        value => (value, Vec::new()),
    };
    Some(FunctionEquation {
        head,
        arguments,
        premise,
        right,
        beside,
    })
}

/// The conjuncts of `premise` read through nested `\and`s.
fn premise_conjuncts(premise: &Pattern) -> Vec<&Pattern> {
    let mut found = Vec::new();
    let mut pending = vec![premise];
    while let Some(conjunct) = pending.pop() {
        match conjunct {
            Pattern::And { arguments, .. } => pending.extend(arguments),
            other => found.push(other),
        }
    }
    found
}

/// The pattern `P` of a membership `\in(X, P)` whose `X` is one of `arguments`' variables: an
/// argument pattern of the equation's left side.
fn argument_membership<'p>(conjunct: &'p Pattern, arguments: &[Pattern]) -> Option<&'p Pattern> {
    match conjunct {
        Pattern::In { left, right, .. } if matches!(left.as_ref(), Pattern::Variable(member) if arguments.iter().any(|argument| matches!(argument, Pattern::Variable(own) if own == member))) => {
            Some(right)
        }
        _ => None,
    }
}

/// Whether an equation's left side, its head arguments with each argument variable read as the
/// patterns its premise's memberships put it in ([`argument_membership`]), repeats no element
/// variable.
fn left_linear(arguments: &[Pattern], premise: &Pattern) -> bool {
    let memberships: Vec<&Pattern> = premise_conjuncts(premise)
        .into_iter()
        .filter(|conjunct| argument_membership(conjunct, arguments).is_some())
        .collect();
    let mut sides: Vec<&Pattern> = Vec::new();
    for argument in arguments {
        let bound: Vec<&Pattern> = memberships
            .iter()
            .filter_map(|conjunct| match conjunct {
                Pattern::In { left, right, .. } if left.as_ref() == argument => {
                    Some(right.as_ref())
                }
                _ => None,
            })
            .collect();
        if bound.is_empty() {
            sides.push(argument);
        } else {
            sides.extend(bound);
        }
    }
    let mut seen = BTreeSet::new();
    let mut linear = true;
    for side in sides {
        k_rust_kore::kore::walk::for_each_post_order(side, |node| {
            if let Pattern::Variable(variable) = node
                && variable.kind == VariableKind::Element
                && !seen.insert(variable.name.clone())
            {
                linear = false;
            }
        });
    }
    linear
}

/// `pattern` past its top-level `\forall` binders.
fn without_forall(pattern: &Pattern) -> &Pattern {
    let mut body = pattern;
    while let Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    body
}

/// The head `g` of a one-value sentence `\exists V. \equals(V, g(X1, .., Xn))`, the `Xi`
/// pairwise distinct element variables other than `V` (either side order).
fn one_value_head(body: &Pattern) -> Option<&Symbol> {
    let Pattern::Exists { variable, body, .. } = body else {
        return None;
    };
    let Pattern::Equals { left, right, .. } = body.as_ref() else {
        return None;
    };
    let applied = match (left.as_ref(), right.as_ref()) {
        (Pattern::Variable(own), applied) | (applied, Pattern::Variable(own))
            if *own == **variable =>
        {
            applied
        }
        _ => return None,
    };
    let Pattern::Application { symbol, arguments } = applied else {
        return None;
    };
    let mut seen = BTreeSet::new();
    arguments
        .iter()
        .all(|argument| {
            matches!(argument, Pattern::Variable(own) if *own != **variable && own.kind == VariableKind::Element && seen.insert(own.name.as_str()))
        })
        .then_some(symbol)
}

/// Whether `body` is a written apartness `\not(\and(a(..), b(..)))` of two different symbols, or
/// an injectivity `\implies(\and(c(X1, ..), c(Y1, ..)), c(\and(X1, Y1), ..))`, each argument an
/// element variable (an `\and` of two in the injectivity's conclusion).
fn apartness_or_injectivity(body: &Pattern) -> bool {
    fn variables(arguments: &[Pattern]) -> bool {
        arguments
            .iter()
            .all(|argument| matches!(argument, Pattern::Variable(own) if own.kind == VariableKind::Element))
    }
    fn pair(pattern: &Pattern) -> Option<(&Symbol, &Symbol)> {
        match pattern {
            Pattern::And { arguments, .. } => match arguments.as_slice() {
                [
                    Pattern::Application {
                        symbol: one,
                        arguments: one_arguments,
                    },
                    Pattern::Application {
                        symbol: other,
                        arguments: other_arguments,
                    },
                ] if variables(one_arguments) && variables(other_arguments) => Some((one, other)),
                _ => None,
            },
            _ => None,
        }
    }
    match body {
        Pattern::Not { argument, .. } => pair(argument).is_some_and(|(one, other)| one != other),
        Pattern::Implies { left, right, .. } => match (pair(left), right.as_ref()) {
            (
                Some((one, other)),
                Pattern::Application {
                    symbol, arguments, ..
                },
            ) => {
                one == other
                    && symbol == one
                    && arguments.iter().all(|argument| match argument {
                        Pattern::And { arguments, .. } => variables(arguments),
                        _ => false,
                    })
            }
            _ => false,
        },
        _ => false,
    }
}

/// The applications in `pattern`, at every depth.
fn applied(pattern: &Pattern) -> Vec<&Symbol> {
    let mut found = Vec::new();
    let mut pending = vec![pattern];
    while let Some(node) = pending.pop() {
        if let Pattern::Application { symbol, .. }
        | Pattern::AssociativeApplication { symbol, .. } = node
        {
            found.push(symbol);
        }
        pending.extend(k_rust_kore::kore::walk::children(node));
    }
    found
}

/// The ties of the occurrences [`tied_generators`]' whitelist does not list, at `decided`, with
/// the convention laws' ([`law_ties`]).
fn unlisted_ties<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    generators: &BTreeSet<&'m str>,
    functions: &BTreeSet<&'m str>,
    decided: &Decided<'m>,
) -> Ties<'m> {
    let mut tied = law_ties(modules, generators);
    let tie_all = |tied: &mut Ties<'m>, pattern: &'m Pattern| {
        for symbol in applied(pattern) {
            if generators.contains(symbol.name.as_str()) {
                tied.tie(symbol);
            }
        }
    };
    for module in modules {
        for sentence in &module.sentences {
            let (pattern, attributes) = match sentence {
                Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } => (pattern.as_ref(), attributes),
                Sentence::AliasDeclaration { right, .. } => {
                    tie_all(&mut tied, right);
                    continue;
                }
                _ => continue,
            };
            if has_attribute(attributes, "simplification")
                || errata::matching_in(errata_declarations, sentence).is_some()
            {
                continue;
            }
            let body = without_forall(pattern);
            if matches!(body, Pattern::Rewrites { .. })
                || one_value_head(body).is_some()
                || no_junk_heads(body, attributes).is_some()
                || apartness_or_injectivity(body)
            {
                continue;
            }
            let Some(equation) = function_equation(body, functions) else {
                tie_all(&mut tied, body);
                continue;
            };
            let name = equation.head.name.as_str();
            for conjunct in premise_conjuncts(equation.premise) {
                if !matches!(conjunct, Pattern::Top { .. })
                    && argument_membership(conjunct, equation.arguments).is_none()
                    && !decided.exempt.contains(name)
                {
                    tie_all(&mut tied, conjunct);
                }
            }
            if !(decided.met.contains(name) && left_linear(equation.arguments, equation.premise)) {
                tie_all(&mut tied, equation.right);
            }
            for conjunct in equation.beside {
                tie_all(&mut tied, conjunct);
            }
        }
    }
    tied.every.retain(|name| generators.contains(name));
    tied
}

/// The ties of the convention laws: a generator whose declaration carries `assoc`, `comm`,
/// `idem`, `unit`, `overload` or `symbol-overload`, or that such an attribute of any sentence
/// names (a unit law's unit, an overload's members), is tied at every instance: the law equates
/// its terms with others.
fn law_ties<'m>(modules: &[&'m Module], generators: &BTreeSet<&'m str>) -> Ties<'m> {
    let mut tied = Ties::default();
    for module in modules {
        for sentence in &module.sentences {
            let attributes = match sentence {
                Sentence::Axiom { attributes, .. } => attributes,
                Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } => {
                    if LAWS.iter().any(|law| has_attribute(attributes, law)) {
                        tied.every.insert(symbol.name.as_str());
                    }
                    attributes
                }
                _ => continue,
            };
            for law in LAWS {
                if let Some(named) = attribute(attributes, law) {
                    tied.every.extend(
                        applied_symbols(named)
                            .into_iter()
                            .filter(|name| *name != law),
                    );
                }
            }
        }
    }
    tied.every.retain(|name| generators.contains(name));
    tied
}

/// The tied generators of a theory, each instance apart (k-rust-a8's per-instance ruling,
/// NJONE-8): `inj{A, B}` and `inj{C, B}` are two generators, two functions of the model, and a
/// sentence equating terms of one makes no term of the other one element with another.
#[derive(Default, Clone, PartialEq)]
pub(crate) struct Ties<'m> {
    /// The generators every instance of which is tied: one without sort parameters, one a
    /// convention law of its declaration ties, and one tied at an instance whose sort arguments
    /// hold a sort variable, which stands for every instance.
    every: BTreeSet<&'m str>,
    /// The instances tied one by one: a parametric generator at its ground sort arguments.
    instances: BTreeSet<(&'m str, &'m [Sort])>,
}

impl<'m> Ties<'m> {
    /// Tie the instance `symbol`: every instance where it has no sort argument or one holds a
    /// sort variable.
    fn tie(&mut self, symbol: &'m Symbol) {
        if symbol.sort_parameters.is_empty() || symbol.sort_parameters.iter().any(has_sort_variable)
        {
            self.every.insert(symbol.name.as_str());
        } else {
            self.instances
                .insert((symbol.name.as_str(), symbol.sort_parameters.as_slice()));
        }
    }

    /// The names of the generators tied at some instance: the overload lanes' tie class
    /// ([`tie_class`]) reads ties by name, so one tied instance puts the name in it.
    pub(crate) fn names(&self) -> BTreeSet<&'m str> {
        let mut names = self.every.clone();
        names.extend(self.instances.iter().map(|&(name, _)| name));
        names
    }

    /// Whether the instance `symbol` is tied. An instance whose sort arguments hold a sort
    /// variable stands for every instance, so it is tied where any instance is.
    pub(crate) fn ties(&self, symbol: &Symbol) -> bool {
        let name = symbol.name.as_str();
        self.every.contains(name)
            || self
                .instances
                .contains(&(name, symbol.sort_parameters.as_slice()))
            || (symbol.sort_parameters.iter().any(has_sort_variable)
                && self.instances.iter().any(|(tied, _)| *tied == name))
    }
}

/// The name of the instance `symbol`: its name, and its sort arguments where it has some.
fn instance_name(symbol: &Symbol) -> String {
    if symbol.sort_parameters.is_empty() {
        return symbol.name.clone();
    }
    let sorts: Vec<String> = symbol
        .sort_parameters
        .iter()
        .map(ToString::to_string)
        .collect();
    format!("{}{{{}}}", symbol.name, sorts.join(", "))
}

/// Whether `sort` holds a sort variable at some depth.
fn has_sort_variable(sort: &Sort) -> bool {
    match sort {
        Sort::Variable(_) => true,
        Sort::Application { arguments, .. } => arguments.iter().any(has_sort_variable),
    }
}

/// The generators of the theory of `modules`: the symbols declared `constructor{}()`, the sort
/// injections (`sortInjection{}()`, generators by kk:t401-inj-ctor-distinct), and the symbols a
/// written no-junk sentence lists (no erratum's ruling leaving it out), function generators
/// among them.
pub(crate) fn generators<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
) -> BTreeSet<&'m str> {
    let declared = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } if has_attribute(attributes, "constructor")
                || has_attribute(attributes, "sortInjection") =>
            {
                Some(symbol.name.as_str())
            }
            _ => None,
        });
    let listed = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } if errata::matching_in(errata_declarations, sentence).is_none() => {
                no_junk_heads(pattern, attributes)
            }
            _ => None,
        })
        .flat_map(|(_, heads)| heads.into_iter().map(|head| head.name.as_str()));
    declared.chain(listed).collect()
}

/// APART, Layer 1 (k-rust-a8's ruling (d) of 2026-12-05 with KCore's second read): the pairs
/// of constructor instances that share no element in every model of the theory, by
/// kk:t396-ctor-attribute-alone (4)'s clash gated by the entry's own syntactic precondition, a
/// finite per-pair scan with no fixed point. It is apartness only; the whitelist's free set
/// ([`Free`]) is existence only and never stands in for it.
///
/// A pair `(c, d)` of instances of constructors in scope ([`Self::scope`]) passes where no
/// sentence of the theory (no `simplification{}()` claim, kk:t217-simp-ens; no erratum) and no
/// convention law equates a `c`-term with a `d`-term ([`Self::of`]); `(c, c)` passing is `c`'s
/// injectivity. Counting more only withholds the clash.
#[derive(Clone)]
pub(crate) struct Apart<'m> {
    /// The constructors kk:t396-ctor-attribute-alone (4) speaks of, each with its result sort:
    /// declared `constructor{}()`, and neither `function{}()`, `anywhere{}()`
    /// (kk:t818-kore-anywhere-apart) nor an overload member or declarer (t396 (4)'s last
    /// bullets). Every other symbol is out: never apart by this clash.
    scope: BTreeMap<&'m str, &'m Sort>,
    /// The instances a sentence equates against every constructor, themselves included: a
    /// variable side, the left side of an equation, a law with a variable side (unit, idem), a
    /// sentence the scan cannot read.
    every: Ties<'m>,
    /// The written instance pairs a sentence equates, each side headed by a constructor in
    /// scope (assoc and comm give `(s, s)`), indexed by each participant's symbol name for
    /// O(deg(symbol)) lookups instead of scanning every pair.
    pairs_by_name: BTreeMap<&'m str, Vec<(&'m Symbol, &'m Symbol)>>,
}

impl<'m> Apart<'m> {
    /// The scan. Each sentence is walked at its polarity: an `\equals` (or `\in`) in a positive
    /// position equates its sides, kompile's `\implies(\and(P, \top), \and(\equals(l, r), ens))`
    /// included; a premise asserts nothing. A side is read through its `\top` conjuncts, and a
    /// side `\and(t, P)` is headed by `t` (`P` read as a positive constraint). Then:
    /// - two sides headed by constructors in scope equate the pair; a variable side against a
    ///   constructor side equates that constructor with every one; two different variable sides
    ///   equate every constructor of their sorts;
    /// - a side with anything else at its top (a function, a domain value, a connective, a
    ///   symbol out of scope) makes a function-value equation, which equates no pair (t396 (4),
    ///   "What a sentence equates"), and nothing in it counts, its premise included (k-rust-a8's
    ///   ruling 1 on FREEGEN-3a's readings: memberships and kompile's negated owise patterns
    ///   too); an ensures beside it, which is asserted, still counts. Its one guard is no rider
    ///   but a no-model guard (ruling 2, [`Scan::equation`]): `g() = X`, a value-side variable
    ///   bound neither by the arguments nor by the premise. An injection side withholds the
    ///   clash of a constructor opposite it;
    /// - the left-head rider: a constructor heading the left side of any equation (both sides of
    ///   an unoriented one), whatever the other side, is equated with every one;
    /// - a positive `\ceil`/`\floor`, a positive application or variable at a predicate
    ///   position, a fixed point, or a side headed by an alias: not decided, so every
    ///   constructor it applies is equated with every one.
    ///
    /// The whitelisted forms equate nothing and are not walked: a `\rewrites` axiom
    /// (kk:t02: it constrains only `\next`), a one-value sentence, the no-junk `\or`, a written
    /// apartness or injectivity. Convention laws (kk:t100-ctor-unit, t406): a unit or idem law
    /// has a variable side, so its symbol is equated with every one; assoc and comm equate the
    /// symbol with itself, declared or written as an axiom carrying `assoc{}()`/`comm{}()`
    /// whose two sides `c` heads (ruling 3: `(c, c)` only, no left-head rider).
    pub(crate) fn of(
        errata_declarations: &errata::Declarations<'_>,
        modules: &[&'m Module],
        declarations: &BTreeMap<&'m str, Declared<'m>>,
    ) -> Self {
        let mut out: BTreeSet<&'m str> = BTreeSet::new();
        let mut aliases: BTreeMap<&'m str, &'m Pattern> = BTreeMap::new();
        for module in modules {
            for sentence in &module.sentences {
                let attributes = match sentence {
                    Sentence::AliasDeclaration { alias, right, .. } => {
                        aliases.insert(alias.name.as_str(), right);
                        continue;
                    }
                    Sentence::Axiom { attributes, .. } => attributes,
                    Sentence::SymbolDeclaration {
                        symbol, attributes, ..
                    } => {
                        if has_attribute(attributes, "overload")
                            || has_attribute(attributes, "symbol-overload")
                        {
                            out.insert(symbol.name.as_str());
                        }
                        attributes
                    }
                    _ => continue,
                };
                for law in ["overload", "symbol-overload"] {
                    if let Some(named) = attribute(attributes, law) {
                        out.extend(
                            applied_symbols(named)
                                .into_iter()
                                .filter(|name| *name != law),
                        );
                    }
                }
            }
        }
        let scope: BTreeMap<&'m str, &'m Sort> = declarations
            .iter()
            .filter(|(name, declared)| {
                has_attribute(declared.attributes, "constructor")
                    && !has_attribute(declared.attributes, "function")
                    && !has_attribute(declared.attributes, "anywhere")
                    && !out.contains(*name)
            })
            .map(|(name, declared)| (*name, declared.result_sort))
            .collect();
        let injections: BTreeSet<&'m str> = declarations
            .iter()
            .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
            .map(|(name, _)| *name)
            .collect();
        let mut scan = Scan {
            premise: None,
            injections: &injections,
            scope: &scope,
            aliases: &aliases,
            every: Ties::default(),
            pairs: Vec::new(),
        };
        for module in modules {
            for sentence in &module.sentences {
                match sentence {
                    Sentence::Axiom {
                        pattern,
                        attributes,
                        ..
                    } => {
                        if has_attribute(attributes, "simplification")
                            || errata::matching_in(errata_declarations, sentence).is_some()
                        {
                            continue;
                        }
                        let body = without_forall(pattern);
                        if matches!(body, Pattern::Rewrites { .. })
                            || one_value_head(body).is_some()
                            || no_junk_heads(body, attributes).is_some()
                            || apartness_or_injectivity(body)
                        {
                            continue;
                        }
                        // t406's assoc and comm laws written as axioms (k-rust-a8's ruling 3 on
                        // FREEGEN-3a's readings): each equates a term of `c` only with another
                        // term of `c`, its arguments rearranged, so they give `(c, c)` only.
                        if (has_attribute(attributes, "assoc") || has_attribute(attributes, "comm"))
                            && let Some((left, right)) = equation_sides(body)
                            && let (ScanSide::Constructor(c), ScanSide::Constructor(d)) =
                                (scan.side(left).0, scan.side(right).0)
                            && c == d
                        {
                            scan.pairs.push((c, d));
                            continue;
                        }
                        scan.premise = None;
                        scan.walk(pattern, true, false);
                        for law in ["assoc", "comm", "idem", "unit"] {
                            if let Some(named) = attribute(attributes, law) {
                                for name in applied_symbols(named) {
                                    if name != law {
                                        scan.every_named(name);
                                    }
                                }
                            }
                        }
                    }
                    Sentence::SymbolDeclaration {
                        symbol, attributes, ..
                    } => {
                        if has_attribute(attributes, "unit") || has_attribute(attributes, "idem") {
                            scan.every_named(symbol.name.as_str());
                        }
                        if has_attribute(attributes, "assoc") || has_attribute(attributes, "comm") {
                            scan.pairs.push((symbol, symbol));
                        }
                        // A law's attribute naming other symbols (a unit law's unit): not read
                        // here, so they are equated with every one.
                        for law in ["assoc", "comm", "idem", "unit"] {
                            if let Some(named) = attribute(attributes, law) {
                                for name in applied_symbols(named) {
                                    if name != law {
                                        scan.every_named(name);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let Scan { every, pairs, .. } = scan;
        let mut pairs_by_name: BTreeMap<&'m str, Vec<(&'m Symbol, &'m Symbol)>> = BTreeMap::new();
        for &(p, q) in &pairs {
            pairs_by_name
                .entry(p.name.as_str())
                .or_default()
                .push((p, q));
            if q.name != p.name {
                pairs_by_name
                    .entry(q.name.as_str())
                    .or_default()
                    .push((p, q));
            }
        }
        Apart {
            scope,
            every,
            pairs_by_name,
        }
    }

    /// Whether the instance `symbol` is a constructor in scope that no sentence equates with
    /// every constructor: what kk:t401-inj-ctor-distinct's scope selects at a constructor.
    pub(crate) fn constructor(&self, symbol: &Symbol) -> bool {
        self.scope.contains_key(symbol.name.as_str()) && !self.every.ties(symbol)
    }

    /// Whether the instances `one` and `other` pass the scan: for two different names, they
    /// share no element in every model; for one instance, it is injective in every model.
    pub(crate) fn apart(&self, one: &Symbol, other: &Symbol) -> bool {
        self.constructor(one)
            && self.constructor(other)
            && !self
                .pairs_by_name
                .get(one.name.as_str())
                .into_iter()
                .flatten()
                .any(|(p, q)| {
                    (instance_meets(p, one) && instance_meets(q, other))
                        || (instance_meets(p, other) && instance_meets(q, one))
                })
    }

    /// Whether the instance `symbol` passes the scan against every constructor, itself
    /// included: apart from all of them and injective.
    pub(crate) fn unequated(&self, symbol: &Symbol) -> bool {
        self.constructor(symbol)
            && !self
                .pairs_by_name
                .get(symbol.name.as_str())
                .into_iter()
                .flatten()
                .any(|(p, q)| instance_meets(p, symbol) || instance_meets(q, symbol))
    }

    /// Whether every instance of the symbol `name` passes the scan against every constructor
    /// ([`Self::unequated`]), for readers by name.
    fn unequated_name(&self, name: &str) -> bool {
        self.scope.contains_key(name)
            && !self.every.every.contains(name)
            && !self.every.instances.iter().any(|(tied, _)| *tied == name)
            && !self.pairs_by_name.contains_key(name)
    }
}

/// Whether the written instance `written` may be the instance `query`: one name, and the same
/// sort arguments or a sort variable among either's (it stands for every instance).
fn instance_meets(written: &Symbol, query: &Symbol) -> bool {
    written.name == query.name
        && (written.sort_parameters == query.sort_parameters
            || written.sort_parameters.iter().any(has_sort_variable)
            || query.sort_parameters.iter().any(has_sort_variable))
}

/// [`Apart::of`]'s walk over one sentence.
struct Scan<'s, 'm> {
    /// The premise of the function-value equation being read, for the no-model guard of
    /// [`Self::equation`].
    premise: Option<&'m Pattern>,
    /// The symbols declared `sortInjection{}()`.
    injections: &'s BTreeSet<&'m str>,
    scope: &'s BTreeMap<&'m str, &'m Sort>,
    aliases: &'s BTreeMap<&'m str, &'m Pattern>,
    every: Ties<'m>,
    pairs: Vec<(&'m Symbol, &'m Symbol)>,
}

/// The head of an equation's side as [`Scan`] reads it.
enum ScanSide<'m> {
    Constructor(&'m Symbol),
    Variable(&'m Variable),
    Alias(&'m Pattern),
    /// A sort injection's instance: opposite a constructor it withholds that constructor's clash
    /// with every one, kk:t401-inj-ctor-distinct's injection/constructor pair included; opposite
    /// a constructor, a variable or an injection it marks the instance for the equated-instance
    /// no-model guard (not a Layer 1 tie: see [`Scan::equation`]).
    Injection(&'m Symbol),
    /// A connective, a set variable, or anything else no term heads: not read, so both sides
    /// tie everything they apply (k-rust-a8's ruling 4, conservative). `\or(c(), d()) = e()`
    /// makes `c()`, `d()` and `e()` one element, so it is no function-value equation.
    Unread,
    /// A function, a symbol out of scope or a domain value: a function-value equation.
    Other,
}

impl<'m> Scan<'_, 'm> {
    /// Equate every instance of the symbol `name` with every constructor.
    fn every_named(&mut self, name: &'m str) {
        self.every.every.insert(name);
    }

    /// Equate every constructor in scope applied in `pattern` with every one.
    fn every_applied(&mut self, pattern: &'m Pattern) {
        for symbol in applied(pattern) {
            if self.scope.contains_key(symbol.name.as_str()) {
                self.every.tie(symbol);
            }
            if let Some(body) = self.aliases.get(symbol.name.as_str()) {
                for inner in applied(body) {
                    if self.scope.contains_key(inner.name.as_str()) {
                        self.every.tie(inner);
                    }
                }
            }
        }
    }

    /// Equate every constructor in scope of the sort `sort` (every one, where it holds a sort
    /// variable) with every one.
    fn every_of_sort(&mut self, sort: &Sort) {
        let names: Vec<&'m str> = self
            .scope
            .iter()
            .filter(|(_, result)| {
                **result == sort || has_sort_variable(sort) || has_sort_variable(result)
            })
            .map(|(name, _)| *name)
            .collect();
        self.every.every.extend(names);
    }

    /// A side's head, and the constraints beside it (`\and(t, P)` is headed by `t`).
    fn side(&self, side: &'m Pattern) -> (ScanSide<'m>, Vec<&'m Pattern>) {
        let mut rest = Vec::new();
        let mut head = side;
        while let Pattern::And { arguments, .. } = head {
            let Some((first, others)) = arguments.split_first() else {
                return (ScanSide::Unread, rest);
            };
            rest.extend(others);
            head = first;
        }
        let read = match head {
            Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } => {
                if self.scope.contains_key(symbol.name.as_str()) {
                    ScanSide::Constructor(symbol)
                } else if self.injections.contains(symbol.name.as_str()) {
                    ScanSide::Injection(symbol)
                } else if let Some(body) = self.aliases.get(symbol.name.as_str()) {
                    ScanSide::Alias(body)
                } else {
                    ScanSide::Other
                }
            }
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => {
                ScanSide::Variable(variable)
            }
            Pattern::DomainValue { .. } | Pattern::String(_) => ScanSide::Other,
            _ => ScanSide::Unread,
        };
        (read, rest)
    }

    /// An equation (or membership) `left = right` at a positive position; `oriented` where
    /// `left` is its left side (kompile's consequent), else both sides are left sides;
    /// `predicate` where its operands are predicates (its operand sort is its result sort, as in
    /// kompile's `\ceil(p(Y)) = \exists V. Y = T` domain sentence): two predicates equivalent,
    /// no element made one with another, so its unread sides equate no pair.
    fn equation(&mut self, left: &'m Pattern, right: &'m Pattern, oriented: bool, predicate: bool) {
        let read = |side: ScanSide<'m>| match side {
            ScanSide::Unread if predicate => ScanSide::Other,
            side => side,
        };
        let (one, one_rest) = self.side(left);
        let (other, other_rest) = self.side(right);
        let (one, other) = (read(one), read(other));
        let function_left = matches!(one, ScanSide::Other);
        for predicate in one_rest.into_iter().chain(other_rest) {
            self.walk(predicate, true, false);
        }
        // The left-head rider, a function-valued other side included.
        if let ScanSide::Constructor(symbol) = one {
            self.every.tie(symbol);
        }
        if !oriented && let ScanSide::Constructor(symbol) = other {
            self.every.tie(symbol);
        }
        match (one, other) {
            (ScanSide::Constructor(c), ScanSide::Constructor(d)) => self.pairs.push((c, d)),
            (ScanSide::Constructor(c), ScanSide::Variable(_))
            | (ScanSide::Variable(_), ScanSide::Constructor(c)) => self.every.tie(c),
            // An injection instance's terms equated with a constructor's, a variable's or an
            // injection's. This is no Layer 1 tie: kk:t399-inj-coherence-convention and
            // kk:t401-inj-ctor-distinct hold whatever the text writes (t401 (4), [ruling.kore]
            // (7)), and only t396 (4) narrows by an equating sentence, counting sides headed by
            // `constructor{}()` symbols or variables, which `inj` (`sortInjection{}()`) is not
            // (k-rust-a8, 2026-12-05). Such a sentence contradicts those conventions where it
            // holds, so the text may have no model; it is a no-model guard (like the `g() = X`
            // guard below): the instance, that one only, is withheld from
            // [`Separators::injection_kept`], which only adds refusals. The precise answer
            // (INJNOMODEL, not yet given) is a no model that is reading-free where the equated
            // term's element is one by the conventions alone (t401 [ruling.kore] (7)'s own
            // shape), and records kk:t397-functional-attribute-alone (the strict mode open there)
            // where that element rests on `functional{}()` alone, as an ensures beside a
            // function's value does.
            (ScanSide::Constructor(c), ScanSide::Injection(i))
            | (ScanSide::Injection(i), ScanSide::Constructor(c)) => {
                self.every.tie(c);
                self.every.tie(i);
            }
            (ScanSide::Injection(i), ScanSide::Variable(_))
            | (ScanSide::Variable(_), ScanSide::Injection(i)) => self.every.tie(i),
            (ScanSide::Injection(i), ScanSide::Injection(j)) => {
                self.every.tie(i);
                self.every.tie(j);
            }
            (ScanSide::Variable(x), ScanSide::Variable(y)) => {
                if x != y {
                    self.every_of_sort(&x.sort);
                    self.every_of_sort(&y.sort);
                }
            }
            (ScanSide::Unread, other) | (other, ScanSide::Unread) => {
                self.every_applied(left);
                self.every_applied(right);
                match other {
                    ScanSide::Variable(x) => self.every_of_sort(&x.sort),
                    ScanSide::Injection(i) => self.every.tie(i),
                    _ => {}
                }
            }
            (ScanSide::Alias(body), other) | (other, ScanSide::Alias(body)) => {
                self.every_applied(body);
                match other {
                    ScanSide::Constructor(c) | ScanSide::Injection(c) => self.every.tie(c),
                    ScanSide::Variable(x) => self.every_of_sort(&x.sort),
                    ScanSide::Alias(body) => self.every_applied(body),
                    ScanSide::Other | ScanSide::Unread => {}
                }
            }
            // A function-value equation equates no constructor terms (t396 (4), "What a sentence
            // equates"; k-rust-a8's ruling 1 on FREEGEN-3a's readings). One guard, which is no
            // Layer 1 rider but a no-model guard (ruling 2): a variable that stands in the value
            // side and neither in the function side's arguments nor in the premise (`g() = X`)
            // makes every element of its sort one, and the text then has no model with two;
            // every constructor of its sort, and every one the value side applies, is withheld
            // so that no consumer answers a value on that text. Relaxable if the owner adopts
            // "assumes a model".
            (ScanSide::Other, _) | (_, ScanSide::Other) => {
                let (function_side, value_side) = if function_left {
                    (left, right)
                } else {
                    (right, left)
                };
                let mut bound = function_side.free_variables();
                if let Some(premise) = self.premise {
                    bound.extend(premise.free_variables());
                }
                let unbound: Vec<Variable> = value_side
                    .free_variables()
                    .into_iter()
                    .filter(|variable| {
                        variable.kind == VariableKind::Element && !bound.contains(variable)
                    })
                    .collect();
                if !unbound.is_empty() {
                    for variable in &unbound {
                        self.every_of_sort(&variable.sort);
                    }
                    self.every_applied(value_side);
                }
            }
        }
    }

    /// Whether `conclusion`, an implication's right side, is a function-value equation: its
    /// `\equals` (through `\and`'s first operand and `\forall`) has a side headed by something
    /// other than a constructor in scope, a variable, an injection or an alias
    /// ([`ScanSide::Other`]). Its premise then counts for nothing (k-rust-a8's ruling 1 on
    /// FREEGEN-3a's readings): it is never asserted, and the equation it conditions equates no
    /// constructor terms, so neither do its memberships or kompile's negated owise patterns.
    fn function_value(&self, conclusion: &'m Pattern) -> bool {
        match conclusion {
            Pattern::Equals {
                operand_sort,
                result_sort,
                left,
                right,
            } => [left, right]
                .into_iter()
                .any(|side| match self.side(side).0 {
                    ScanSide::Other => true,
                    ScanSide::Unread => Sort::eq(operand_sort, result_sort),
                    _ => false,
                }),
            Pattern::And { arguments, .. } => arguments
                .first()
                .is_some_and(|first| self.function_value(first)),
            Pattern::Forall { body, .. } => self.function_value(body),
            _ => false,
        }
    }

    /// Walk `pattern` at a predicate position of polarity `positive`; `oriented` where an
    /// `\equals` there is a consequent (an implication's right side, through `\and`'s first
    /// operand and `\forall`).
    fn walk(&mut self, pattern: &'m Pattern, positive: bool, oriented: bool) {
        match pattern {
            Pattern::Equals {
                operand_sort,
                result_sort,
                left,
                right,
            } => {
                if positive {
                    self.equation(left, right, oriented, Sort::eq(operand_sort, result_sort));
                }
            }
            Pattern::In {
                operand_sort,
                result_sort,
                left,
                right,
            } => {
                if positive {
                    self.equation(left, right, false, Sort::eq(operand_sort, result_sort));
                }
            }
            Pattern::Implies { left, right, .. } => {
                let outer = self.premise;
                if self.function_value(right) {
                    self.premise = Some(left);
                } else {
                    self.walk(left, !positive, false);
                }
                self.walk(right, positive, true);
                self.premise = outer;
            }
            Pattern::Not { argument, .. } => self.walk(argument, !positive, false),
            Pattern::Next { argument, .. } => self.walk(argument, positive, false),
            Pattern::And { arguments, .. } => {
                for (index, argument) in arguments.iter().enumerate() {
                    self.walk(argument, positive, oriented && index == 0);
                }
            }
            Pattern::Or { arguments, .. } => {
                for argument in arguments {
                    self.walk(argument, positive, false);
                }
            }
            Pattern::Iff { left, right, .. } => {
                for side in [left, right] {
                    self.walk(side, true, false);
                    self.walk(side, false, false);
                }
            }
            Pattern::Forall { body, .. } | Pattern::Exists { body, .. } => {
                self.walk(body, positive, oriented);
            }
            Pattern::Rewrites { .. } | Pattern::Top { .. } | Pattern::Bottom { .. } => {}
            Pattern::Ceil { argument, .. } | Pattern::Floor { argument, .. } => {
                if positive {
                    self.every_applied(argument);
                }
            }
            Pattern::Mu { body, .. } | Pattern::Nu { body, .. } => self.every_applied(body),
            Pattern::Variable(variable) => {
                if positive && variable.kind == VariableKind::Element {
                    self.every_of_sort(&variable.sort);
                }
            }
            Pattern::Application { .. } | Pattern::AssociativeApplication { .. } => {
                if positive {
                    self.every_applied(pattern);
                }
            }
            Pattern::DomainValue { .. } | Pattern::String(_) => {}
        }
    }
}

/// The two sides of an equation axiom, in the forms KRS's `tiedBy` reads: an `\equals` at the
/// top, under an `\implies` premise whatever the premise, as the first operand of an `\and` (an
/// ensures beside it), and through a top-level `\forall` prefix.
fn equation_sides(pattern: &Pattern) -> Option<(&Pattern, &Pattern)> {
    match pattern {
        Pattern::Equals { left, right, .. } => Some((left, right)),
        Pattern::Implies { right, .. } => match right.as_ref() {
            Pattern::Implies { .. } | Pattern::Forall { .. } => None,
            body => equation_sides(body),
        },
        Pattern::Forall { body, .. } => equation_sides(body),
        Pattern::And { arguments, .. } => match arguments.first() {
            Some(first @ Pattern::Equals { .. }) => equation_sides(first),
            _ => None,
        },
        _ => None,
    }
}

/// A side of an equation with its `\top` conjuncts set aside (`\and(x, \top)`, as kompile writes
/// a right side): the one operand left.
fn without_top(side: &Pattern) -> &Pattern {
    match side {
        Pattern::And { arguments, .. } => {
            let mut rest = arguments
                .iter()
                .filter(|operand| !matches!(operand, Pattern::Top { .. }));
            match (rest.next(), rest.next()) {
                (Some(one), None) => without_top(one),
                _ => side,
            }
        }
        _ => side,
    }
}

/// The head of an equation's side, read up to its `\top` conjuncts ([`without_top`]).
fn side_head(side: &Pattern) -> Option<&str> {
    side_symbol(side).map(|symbol| symbol.name.as_str())
}

/// The head of an equation's side at its sort arguments, read up to its `\top` conjuncts
/// ([`without_top`]).
fn side_symbol(side: &Pattern) -> Option<&Symbol> {
    match without_top(side) {
        Pattern::Application { symbol, .. } | Pattern::AssociativeApplication { symbol, .. } => {
            Some(symbol)
        }
        _ => None,
    }
}

/// A symbol's defining equation as [`determined_symbols`] reads it: kompile's
/// `\implies(P, \equals(f(X1, .., Xn), R))` (an ensures beside the `\equals` in an `\and`) or a
/// bare `\equals(f(t1, .., tn), R)`.
struct DefiningEquation<'p> {
    /// The head `f` of the left side.
    head: &'p Symbol,
    /// Each argument as the equation reads it: in kompile's shape an argument variable `Xi` is
    /// the pattern of its one membership `\in(Xi, Pi)` among the premise's conjuncts, and `Xi`
    /// itself where it has none.
    arguments: Vec<&'p Pattern>,
    /// The right side, read up to its `\top` conjuncts ([`without_top`]).
    right: &'p Pattern,
    /// The argument variables `Xi` themselves, bound by the left side as its patterns' variables
    /// are.
    argument_variables: Vec<&'p Variable>,
    /// Whether the premise and the ensures state nothing but memberships of argument variables and
    /// `\top` (and, at an `owise{}()` equation, the negated other cases kompile writes): no
    /// requires clause, no ensures.
    unconditional: bool,
    /// Whether the axiom carries `owise{}()`.
    owise: bool,
    /// Whether the axiom carries `priority{}(..)` without `owise{}()`.
    prioritized: bool,
    /// The axiom's number as kk:t12-eq-priority-owise [ruling.kore] reads it from its marks
    /// ([`equation_number`]); `None` where the number is open.
    number: Option<u64>,
}

/// The number kk:t12-eq-priority-owise [ruling.kore] reads from an equation axiom's marks: `N`
/// for `priority{}("N")`, 200 for `owise{}()`, 50 for neither. `None` where the marks state two
/// numbers (kk:t425-eq-owise-beside-another-priority) or the priority is no decimal numeral: the
/// number is open.
fn equation_number(attributes: &Attributes) -> Option<u64> {
    let owise = has_attribute(attributes, "owise");
    if !has_attribute(attributes, "priority") {
        return Some(if owise { 200 } else { 50 });
    }
    let written = attribute_string(attributes, "priority")?;
    (!owise && !written.is_empty() && written.bytes().all(|byte| byte.is_ascii_digit()))
        .then(|| written.parse().ok())
        .flatten()
}

/// Whether two of the defining equations `defined` of one symbol may both apply at one argument
/// and give different right sides: their numbers are one, or one is open, and their left sides
/// may share an instance in some model ([`Separators::share_instance`], Layer 1's apartness: two
/// different spellings are apart only where APART or a hook's convention keeps them so).
/// Equations of different numbers are separated by the priority
/// restriction (kk:t12-eq-priority-owise [ruling.kore]): the larger number applies only where no
/// smaller one does, so they never both give a value there.
fn conflicting(defined: &[DefiningEquation<'_>], separators: &Separators<'_>) -> bool {
    defined.iter().enumerate().any(|(index, first)| {
        defined[index + 1..].iter().any(|second| {
            let one_number = match (first.number, second.number) {
                (Some(one), Some(other)) => one == other,
                _ => true,
            };
            one_number
                && first.right != second.right
                && separators.share_instance(&first.arguments, &second.arguments)
        })
    })
}

/// `axiom`, carrying `attributes`, read as a defining equation ([`DefiningEquation`]), where its
/// left side is an application.
fn defining_equation<'p>(
    axiom: &'p Pattern,
    attributes: &Attributes,
) -> Option<DefiningEquation<'p>> {
    let (premise, equation) = match axiom {
        Pattern::Implies { left, right, .. } => (Some(left.as_ref()), right.as_ref()),
        other => (None, other),
    };
    let (equals, ensures) = match equation {
        Pattern::And { arguments, .. } => match arguments.split_first() {
            Some((first @ Pattern::Equals { .. }, rest)) => (first, rest),
            _ => return None,
        },
        other => (other, &[][..]),
    };
    let Pattern::Equals { left, right, .. } = equals else {
        return None;
    };
    let Pattern::Application {
        symbol: head,
        arguments: written,
    } = without_top(left)
    else {
        return None;
    };
    let owise = has_attribute(attributes, "owise");
    let mut unconditional = ensures
        .iter()
        .all(|conjunct| matches!(without_top(conjunct), Pattern::Top { .. }));
    let mut memberships: Vec<(&Variable, &Pattern)> = Vec::new();
    if let Some(premise) = premise {
        let mut pending = vec![premise];
        while let Some(conjunct) = pending.pop() {
            match conjunct {
                Pattern::And { arguments, .. } => pending.extend(arguments),
                Pattern::Top { .. } => {}
                Pattern::In { left, right, .. } => match left.as_ref() {
                    Pattern::Variable(variable) => memberships.push((variable, right)),
                    _ => unconditional = false,
                },
                Pattern::Not { .. } if owise => {}
                _ => unconditional = false,
            }
        }
    }
    let mut arguments = Vec::new();
    let mut argument_variables = Vec::new();
    for argument in written {
        let Pattern::Variable(variable) = argument else {
            arguments.push(argument);
            continue;
        };
        argument_variables.push(variable);
        let mut own = memberships
            .iter()
            .filter(|(member, _)| *member == variable)
            .map(|(_, pattern)| *pattern);
        match (own.next(), own.next()) {
            (None, _) => arguments.push(argument),
            (Some(pattern), None) => arguments.push(pattern),
            (Some(_), Some(_)) => {
                arguments.push(argument);
                unconditional = false;
            }
        }
    }
    // A membership of no argument variable constrains the equation as a requires would.
    if memberships
        .iter()
        .any(|(member, _)| !argument_variables.contains(member))
    {
        unconditional = false;
    }
    Some(DefiningEquation {
        head,
        arguments,
        right: without_top(right),
        argument_variables,
        unconditional,
        owise,
        prioritized: !owise && has_attribute(attributes, "priority"),
        number: equation_number(attributes),
    })
}

/// kompile's exact-domain sentence of a projection, `\ceil(p(Y)) = \exists V. \equals(Y, T)`
/// (under `\implies(\top, ..)` or bare): `p`, `V` and `T`.
fn projection_domain(axiom: &Pattern) -> Option<(&Symbol, &Variable, &Pattern)> {
    let body = match axiom {
        Pattern::Implies { left, right, .. } if matches!(left.as_ref(), Pattern::Top { .. }) => {
            right.as_ref()
        }
        other => other,
    };
    let Pattern::Equals { left, right, .. } = body else {
        return None;
    };
    let Pattern::Ceil { argument, .. } = left.as_ref() else {
        return None;
    };
    let Pattern::Application { symbol, arguments } = argument.as_ref() else {
        return None;
    };
    let [Pattern::Variable(input)] = arguments.as_slice() else {
        return None;
    };
    let Pattern::Exists { variable, body, .. } = right.as_ref() else {
        return None;
    };
    let Pattern::Equals { left, right, .. } = body.as_ref() else {
        return None;
    };
    match left.as_ref() {
        Pattern::Variable(own) if own == input => Some((symbol, variable, right)),
        _ => None,
    }
}

/// The symbols that are no generator whose value at every argument the theory's exempt sentences
/// determine (KCore's ruling B, NJONE-6, 2026-12-05): under a no-junk bound an application of one
/// is the generator term those sentences give, so the bound collapses nothing through it
/// ([`no_junk_bound_sentences`]). A symbol `p`, not hooked, is determined where:
/// - (a) it is a projection: unary, with exactly one defining equation, the left inverse
///   `\implies(\in(X0, T), p(X0) = V)` (no requires, no ensures, no `owise{}()`), `T` built from
///   constructors and injections Layer 1 keeps apart and element variables
///   ([`Separators::apart_built`]; "empty elsewhere" is an apartness claim) with `V` its one
///   variable, of `p`'s result sort; and exactly one exact-domain sentence
///   `\ceil(p(Y)) = \exists V. Y = T` with the same `V` and `T` ([`projection_domain`]). `p(t)`
///   is `t`'s `V` where `t` is an instance of `T`, and empty elsewhere; or
/// - (b) its defining equations are covered exempt equations, and no domain sentence of it
///   stands: each equation's arguments are built from free generators and element variables,
///   linear; its right side from generators that are no function, domain values, the
///   variables its left side binds and applications of symbols already determined (to the least
///   fixed point, KCore NJONE-8); no requires, no ensures (an `owise{}()` equation is read as the
///   remaining cases, and equations of different numbers as separated, kk:t12-eq-priority-owise,
///   NJONE-9 (2)); no two equations of one number, or of a number not read, whose left sides
///   share an instance give different right sides ([`conflicting`]); and the left sides cover every term of the
///   argument sorts their no-junk sentences' generators build ([`covered`]). A symbol with no
///   equation is not covered; or
/// - (c) it is hooked, and its hook states a value or no value at every argument of its
///   declaration with no reading taking part ([`decided_hook`]; KCore, NJONE-8: `MAP.lookup` is
///   decided, so `initEnvCell`, whose right side looks up and projects the configuration
///   variable, is determined through (b)).
///
/// Outside those sentences and its own one-value sentence ([`existence_head`]), `p` stands only
/// inside a rewrite axiom or inside an equation whose left side another symbol that is no
/// generator heads, where it gives `p` no value. A simplification is a claim and is not read
/// (kk:t217-simp-ens). Every sentence of another form that applies `p` leaves it not determined.
///
/// The no junks (b)'s coverage reads are the written sentences, and `defaults`'
/// (kk:t396-ctor-attribute-alone's default no junk, [`default_no_junks`]; AUDIT396-3, a8's
/// ruling G1; only at sorts with no written no-junk sentence, a8's ruling (B)) where the caller
/// reads the confinements they state: each states that every element
/// of its sort is one of its generators' terms, so left sides covering the terms of any one of
/// them cover the sort, as under a written one. A default's injection `inj{S', S}` is read only
/// where the text declares one `sortInjection{}()` symbol; with several, which one the generator
/// is stays unsaid, and a default with injections is not read (fewer no junks, fewer symbols
/// determined).
fn determined_symbols_with<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    declarations: &BTreeMap<&'m str, Declared<'m>>,
    generators: &BTreeSet<&'m str>,
    separators: &Separators<'m>,
    defaults: &[DefaultNoJunk<'m>],
) -> BTreeSet<&'m str> {
    // The defaults' injections, one instance `inj{S', S}` per source.
    let injection: Option<&str> = {
        let mut injections = declarations
            .iter()
            .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
            .map(|(&name, _)| name);
        match (injections.next(), injections.next()) {
            (Some(one), None) => Some(one),
            _ => None,
        }
    };
    let injected: Vec<Option<Vec<Symbol>>> = defaults
        .iter()
        .map(|default| {
            if default.sources.is_empty() {
                return Some(Vec::new());
            }
            let name = injection?;
            Some(
                default
                    .sources
                    .iter()
                    .map(|source| Symbol {
                        name: name.to_owned(),
                        sort_parameters: vec![source.clone(), default.sort.clone()],
                    })
                    .collect(),
            )
        })
        .collect();
    // The generators a right side may hold: those declared no function.
    let builders: BTreeSet<&str> = generators
        .iter()
        .copied()
        .filter(|name| {
            declarations
                .get(name)
                .is_some_and(|declared| !has_attribute(declared.attributes, "function"))
        })
        .collect();
    let mut signatures: Vec<Vec<&Symbol>> = defaults
        .iter()
        .zip(&injected)
        .filter_map(|(default, injections)| {
            let injections = injections.as_ref()?;
            Some(
                default
                    .constructors
                    .iter()
                    .copied()
                    .chain(injections)
                    .collect(),
            )
        })
        .collect();
    let mut equations: BTreeMap<&str, Vec<DefiningEquation<'m>>> = BTreeMap::new();
    let mut domains: BTreeMap<&str, Vec<(&Variable, &Pattern)>> = BTreeMap::new();
    let mut unread: BTreeSet<&str> = BTreeSet::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            if let Some((_, heads)) = no_junk_heads(pattern, attributes) {
                signatures.push(heads);
                continue;
            }
            if has_attribute(attributes, "simplification")
                || matches!(pattern.as_ref(), Pattern::Rewrites { .. })
            {
                continue;
            }
            let applied = applied_symbols(pattern);
            if let Some(own) = existence_head(pattern) {
                unread.extend(applied.into_iter().filter(|name| *name != own.name));
                continue;
            }
            if let Some((symbol, variable, shape)) = projection_domain(pattern) {
                domains
                    .entry(symbol.name.as_str())
                    .or_default()
                    .push((variable, shape));
                unread.extend(
                    applied_symbols(shape)
                        .into_iter()
                        .filter(|name| !generators.contains(name)),
                );
                continue;
            }
            let head = equation_sides(pattern)
                .and_then(|(left, _)| side_head(left))
                .filter(|head| !generators.contains(head));
            let Some(head) = head else {
                unread.extend(applied);
                continue;
            };
            match defining_equation(pattern, attributes) {
                Some(equation) if equation.head.name == head => {
                    equations.entry(head).or_default().push(equation);
                }
                _ => {
                    unread.insert(head);
                }
            }
        }
    }
    let arity = |symbol: &Symbol| {
        declarations
            .get(symbol.name.as_str())
            .map(|declared| declared.argument_sorts.len())
    };
    let candidates: Vec<(&str, Vec<DefiningEquation<'m>>)> = equations
        .into_iter()
        .filter(|(name, _)| {
            !unread.contains(name)
                && !generators.contains(name)
                && declarations
                    .get(name)
                    .is_some_and(|declared| !declared.hooked && !declared.parametric)
        })
        .collect();
    // (c) The hooked functions whose hook states value or no value at every argument of their
    // declaration (kk:t405-hook-attribute A, B): no exempt sentence is needed there, the hook
    // determines them.
    let mut determined: BTreeSet<&'m str> = declarations
        .iter()
        .filter(|(name, declared)| {
            !unread.contains(*name)
                && !generators.contains(*name)
                && decided_hook(declared, modules)
        })
        .map(|(&name, _)| name)
        .collect();
    // Domain-shaped candidates do not depend on `determined`, so decide them once up front.
    let mut regular: BTreeMap<&'m str, Vec<DefiningEquation<'m>>> = BTreeMap::new();
    for (name, defined) in candidates {
        let domain = domains.get(name).map_or(&[][..], Vec::as_slice);
        if domain.is_empty() {
            regular.insert(name, defined);
            continue;
        }
        let ([equation], [(bound, shape)]) = (defined.as_slice(), domain) else {
            continue;
        };
        let ([argument], Pattern::Variable(value)) = (equation.arguments.as_slice(), equation.right)
        else {
            continue;
        };
        if equation.unconditional
            && !equation.owise
            && !equation.prioritized
            && value == *bound
            && *argument == *shape
            && separators.apart_built(argument)
            && declarations
                .get(name)
                .is_some_and(|declared| value.sort == *declared.result_sort)
            && argument.free_variables() == BTreeSet::from([value.clone()])
        {
            determined.insert(name);
        }
    }
    // Kahn's reverse-topological propagation for the least fixed point: because `built_of`
    // requires every non-builder RHS callee to already be in `determined`, no symbol in a
    // non-trivial RHS call-graph SCC can ever enter `determined`, and each reachable acyclic
    // candidate needs `conflicting` + `covered` checked at most once (only when all its RHS
    // dependencies are satisfied).
    let mut rhs_deps: BTreeMap<&'m str, BTreeSet<&'m str>> = BTreeMap::new();
    for (&name, defined) in &regular {
        let mut syms: BTreeSet<&'m str> = BTreeSet::new();
        let static_ok = defined.iter().all(|equation| {
            if !equation.unconditional {
                return false;
            }
            let mut bound: BTreeSet<Variable> = BTreeSet::new();
            let mut linear = true;
            for argument in &equation.arguments {
                for variable in element_variables(argument) {
                    linear &= bound.insert(variable.clone());
                }
            }
            if !linear
                || !equation
                    .arguments
                    .iter()
                    .all(|argument| separators.apart_built(argument))
            {
                return false;
            }
            bound.extend(
                equation
                    .argument_variables
                    .iter()
                    .map(|variable| (*variable).clone()),
            );
            collect_built_of_symbols(equation.right, &bound, &mut syms)
        });
        if static_ok {
            rhs_deps.insert(name, syms);
        }
    }
    let mut in_degree: BTreeMap<&'m str, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<&'m str, Vec<&'m str>> = BTreeMap::new();
    let mut ready: Vec<&'m str> = Vec::new();
    for (&name, syms) in &rhs_deps {
        if determined.contains(name) {
            continue;
        }
        let mut needed = Vec::new();
        let mut satisfiable = true;
        for &sym in syms {
            if builders.contains(sym) || determined.contains(sym) {
                continue;
            }
            if !rhs_deps.contains_key(sym) {
                satisfiable = false;
                break;
            }
            needed.push(sym);
        }
        if !satisfiable {
            continue;
        }
        let deg = needed.len();
        in_degree.insert(name, deg);
        if deg == 0 {
            ready.push(name);
        } else {
            for dep in needed {
                dependents.entry(dep).or_default().push(name);
            }
        }
    }
    while let Some(name) = ready.pop() {
        let defined = &regular[name];
        if conflicting(defined, separators) {
            continue;
        }
        let rows: Vec<Vec<Cell<'_>>> = defined
            .iter()
            .map(|equation| {
                equation
                    .arguments
                    .iter()
                    .map(|pattern| Cell::of(pattern))
                    .collect()
            })
            .collect();
        if !covered(rows, &signatures, &arity) {
            continue;
        }
        if determined.insert(name) {
            for &caller in dependents.get(name).into_iter().flatten() {
                if let Some(deg) = in_degree.get_mut(caller) {
                    *deg -= 1;
                    if *deg == 0 {
                        ready.push(caller);
                    }
                }
            }
        }
    }
    determined
}

/// Checks the structural validity of `built_of(pattern, _, bound)` and collects every applied
/// symbol name into `symbols`. Returns `false` if `pattern` has an unbound variable or a
/// construct `built_of` rejects.
fn collect_built_of_symbols<'m>(
    pattern: &'m Pattern,
    bound: &BTreeSet<Variable>,
    symbols: &mut BTreeSet<&'m str>,
) -> bool {
    match pattern {
        Pattern::Variable(variable) => bound.contains(variable),
        Pattern::DomainValue { .. } => true,
        Pattern::Application { symbol, arguments } => {
            symbols.insert(symbol.name.as_str());
            arguments
                .iter()
                .all(|argument| collect_built_of_symbols(argument, bound, symbols))
        }
        _ => false,
    }
}

/// Whether the hooked function `declared` is determined by its hook alone
/// ([`determined_symbols`] (c)): K's text states, at every argument of its declaration, a value
/// or no value (kk:t405-hook-attribute A, B), with no reading taking part. So far one hook, read
/// at the library's signature only: `MAP.lookup` at `(M, KItem) -> KItem` with `M` hooked
/// `MAP.Map`, whose value is the key's binding where the map binds the key and none elsewhere
/// (kk:t34-collection-values; KCore, NJONE-8). At a cell collection's sort the key is no `KItem`,
/// and the row is not read there.
fn decided_hook(declared: &Declared<'_>, modules: &[&Module]) -> bool {
    let kitem = |sort: &Sort| matches!(sort, Sort::Application { name, arguments } if name == "SortKItem" && arguments.is_empty());
    let map_sort = |sort: &Sort| {
        let Sort::Application { name, arguments } = sort else {
            return false;
        };
        arguments.is_empty()
            && modules
                .iter()
                .flat_map(|module| &module.sentences)
                .any(|sentence| {
                    matches!(
                        sentence,
                        Sentence::SortDeclaration { name: own, parameters, attributes, .. }
                            if own == name
                                && parameters.is_empty()
                                && attribute_string(attributes, "hook") == Some("MAP.Map")
                    )
                })
    };
    match attribute_string(declared.attributes, "hook") {
        Some("MAP.lookup") => {
            declared.hooked
                && !declared.parametric
                && has_attribute(declared.attributes, "function")
                && kitem(declared.result_sort)
                && matches!(declared.argument_sorts, [map, key] if map_sort(map) && kitem(key))
        }
        _ => false,
    }
}

/// The element variables of `pattern`, each occurrence.
fn element_variables(pattern: &Pattern) -> Vec<&Variable> {
    match pattern {
        Pattern::Variable(variable) => vec![variable],
        Pattern::Application { arguments, .. } => {
            arguments.iter().flat_map(element_variables).collect()
        }
        _ => Vec::new(),
    }
}

/// Whether `pattern` is built from the generators `builders`, domain values and the variables
/// `bound`.
/// A cell of a row of left sides ([`covered`]): any term, or a generator's application.
#[derive(Clone, Copy)]
enum Cell<'p> {
    Any,
    Built(&'p Symbol, &'p [Pattern]),
}

impl<'p> Cell<'p> {
    fn of(pattern: &'p Pattern) -> Self {
        match pattern {
            Pattern::Application { symbol, arguments } => Self::Built(symbol, arguments),
            _ => Self::Any,
        }
    }
}

/// Whether the rows `rows`, each a left side's arguments, cover every tuple of terms the
/// generators build: at a column holding a generator's application, a no junk (`signatures`, the
/// generators of each) that lists every head of the column gives the column's terms, each of
/// which some row must cover, and covering one such no junk's terms is enough; where none lists
/// them, only the rows holding any term there cover it. Every element of a sort with such a no
/// junk is one of its generators' terms, so covering their terms covers the sort.
fn covered(
    rows: Vec<Vec<Cell<'_>>>,
    signatures: &[Vec<&Symbol>],
    arity: &dyn Fn(&Symbol) -> Option<usize>,
) -> bool {
    let Some(first) = rows.first() else {
        return false;
    };
    if first.is_empty() {
        return true;
    }
    let heads: Vec<&Symbol> = rows
        .iter()
        .filter_map(|row| match row[0] {
            Cell::Built(symbol, _) => Some(symbol),
            Cell::Any => None,
        })
        .collect();
    // Every no junk listing the column's heads holds, so covering the terms of any one of them
    // covers the sort (a written one and t396's default at one sort, AUDIT396-3).
    let listing: Vec<&Vec<&Symbol>> = if heads.is_empty() {
        Vec::new()
    } else {
        signatures
            .iter()
            .filter(|listed| heads.iter().all(|head| listed.contains(head)))
            .collect()
    };
    if listing.is_empty() {
        let rest: Vec<Vec<Cell<'_>>> = rows
            .iter()
            .filter(|row| matches!(row[0], Cell::Any))
            .map(|row| row[1..].to_vec())
            .collect();
        return covered(rest, signatures, arity);
    }
    listing
        .into_iter()
        .any(|signature| covered_by(&rows, signature, signatures, arity))
}

/// Whether the rows `rows` cover every term the generators `signature` of their first column's
/// sort build there, and the rest of each row below ([`covered`]).
fn covered_by<'p>(
    rows: &[Vec<Cell<'p>>],
    signature: &[&Symbol],
    signatures: &[Vec<&Symbol>],
    arity: &dyn Fn(&Symbol) -> Option<usize>,
) -> bool {
    signature.iter().all(|generator| {
        let Some(width) = arity(generator) else {
            return false;
        };
        let specialized: Vec<Vec<Cell<'p>>> = rows
            .iter()
            .filter_map(|row| {
                let mut cells: Vec<Cell<'p>> = match row[0] {
                    Cell::Any => vec![Cell::Any; width],
                    Cell::Built(symbol, arguments) if symbol == *generator => {
                        arguments.iter().map(Cell::of).collect()
                    }
                    Cell::Built(..) => return None,
                };
                cells.extend_from_slice(&row[1..]);
                Some(cells)
            })
            .collect();
        covered(specialized, signatures, arity)
    })
}

/// The no-junk sentences beside a written subsort pair whose injection they do not list
/// ([`UndecidedForm::NoJunkInjectionUnlisted`]), each found and not decided.
///
/// The no-junk sentence is a written axiom of the theory (no erratum's ruling leaves it out)
/// carrying `constructor{}()`, `\or{S}(g1, .., gn, \bottom{S}())` with each `gi` an application
/// under existential binders ([`no_junk_heads`]). The written pairs are the theory's subsort
/// sentences `\exists Val. \equals(Val, inj{F, T}(From))` at the text's one symbol declared
/// `sortInjection{}()` ([`existence_head`]). A pair `F < S` is found where no listed injection
/// `inj{L, S}` has a source `L` that `F` reaches along the written pairs (`F` itself, or `F < X`
/// written and `X` reaching `L`).
///
/// Why it bears on the model. The subsort sentence gives `inj{F, S}` exactly one element of `S`
/// at each element of `F` (kk:t399-inj-coherence-convention [ruling.kore] (2)), and the
/// convention adds the injection's injectivity along the written pair ((3)), so `S` holds as many
/// distinct elements as `F` has. The no-junk sentence holds only where every element of `S` is
/// a listed generator's (introduction-to-matching-logic.tex:732-736: a disjunction is the union of
/// its disjuncts, an existential the union over its variable's carrier). So the text has a model
/// only where the generators supply enough elements, a count krust does not make: the sentence
/// is not decided, and every answer that presumes a model refuses. Where `F` reaches a listed
/// source the elements are that injection's (its source's under coherence), and nothing is
/// found, as before.
///
/// Narrowed to one `sortInjection{}()` symbol in the text, as [`no_junk_injection_sentences`] is:
/// with several, which of them the pair and the sentence name is
/// kk:t841-several-sort-injections's matter, and the form is not read.
fn no_junk_unlisted_injection_sentences(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> Vec<UndecidedSentence> {
    let injections: Vec<&str> = declarations
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
        .map(|(&name, _)| name)
        .collect();
    let [injection] = injections.as_slice() else {
        return Vec::new();
    };
    let theory = theory_axioms(errata_declarations, modules);
    // The written pairs, source to target.
    let pairs: BTreeSet<(&Sort, &Sort)> = theory
        .iter()
        .filter_map(|axiom| existence_head(axiom))
        .filter(|head| head.name == *injection)
        .filter_map(|head| match head.sort_parameters.as_slice() {
            [from, to] => Some((from, to)),
            _ => None,
        })
        .collect();
    if pairs.is_empty() {
        return Vec::new();
    }
    // Whether `from` reaches a sort of `listed` along the written pairs.
    let reaches = |from: &Sort, listed: &BTreeSet<&Sort>| {
        let mut seen: BTreeSet<&Sort> = BTreeSet::new();
        let mut frontier = vec![from];
        while let Some(sort) = frontier.pop() {
            if listed.contains(sort) {
                return true;
            }
            if !seen.insert(sort) {
                continue;
            }
            frontier.extend(
                pairs
                    .iter()
                    .filter(|(source, _)| *source == sort)
                    .map(|(_, target)| *target),
            );
        }
        false
    };
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            let Some((sort, heads)) = no_junk_heads(pattern, attributes) else {
                continue;
            };
            let listed: BTreeSet<&Sort> = heads
                .iter()
                .filter(|head| head.name == *injection)
                .filter_map(|head| match head.sort_parameters.as_slice() {
                    [source, target] if target == sort => Some(source),
                    _ => None,
                })
                .collect();
            for (from, _) in pairs.iter().filter(|(_, to)| *to == sort) {
                if reaches(from, &listed) {
                    continue;
                }
                found.push(UndecidedSentence {
                    form: UndecidedForm::NoJunkInjectionUnlisted,
                    sentence: format!(
                        "the no-junk axiom {} of the module {}, which lists no injection from \
                         {from} or a sort above it, beside the written subsort pair {from} < {sort} \
                         of {injection}",
                        Printer::compact().print_pattern(pattern),
                        module.name
                    ),
                });
            }
        }
    }
    found
}

/// The written equalities of two applications that leave the text no model beside a written
/// no-confusion and a written one-value sentence ([`UndecidedForm::WrittenEqualityApart`]), each
/// decided false (kk:t836-written-facts-no-denotation (f)).
///
/// The sentence is an axiom of the theory (no erratum's ruling leaves it out) carrying no
/// `simplification`, which marks a claim rather than an axiom. A bare `\equals` is no equation
/// axiom whatever other attributes it carries (the form is the key, kk:t12-eq-priority-owise
/// [ruling.kore]), so no priority or `owise` restricts it, and it holds at every valuation. Under
/// any prefix of `\forall` binders it is `\equals(g(T1, .., Tn), s(V1, .., Vk))`, in either
/// orientation, where:
/// - the `Vi` are pairwise distinct element variables, and `s`'s one-value sentence is written,
///   `\exists Val. \equals(Val, s(W1, .., Wk))` ([`written_existence`]);
/// - the no-confusion of `g` and `s` is written at every argument,
///   `\not(\and(g(X1, ..), s(Y1, ..)))` on pairwise distinct element variables
///   ([`apart_everywhere`]);
/// - `g` and `s` are two symbols without sort parameters, and the `Ti` are any patterns.
///
/// The three sentences have no common model. Every carrier is non-empty, so the equality's
/// variables have a valuation. There `s(V1, .., Vk)` is exactly one element, by the one-value
/// sentence at that argument. The equality holds at every valuation, so `g(T1, .., Tn)` is the
/// same set, and is not empty. An application is its symbol's interpretation extended pointwise to
/// sets, so `g(T1, .., Tn)` is the union of `g(t1, .., tn)` over the elements `ti` of the `Ti`'s
/// sets, and the no-confusion at those elements and at the `Vi`'s makes each of them share no
/// element with `s(V1, .., Vk)`. So that one set shares no element with itself and is empty, which
/// it is not: no interpretation satisfies the three.
///
/// No reading takes part. Each fact is a written sentence, which holds at every valuation whatever
/// a declaration's attributes or a convention for an overload would say (kk:t836 (6f), its
/// premise). Nothing is asked of the `Ti`: neither their values nor the injectivity or apartness of
/// a sort injection among them, any of which might rest on a reading. So the answer is `nomodel`
/// in both modes, and it records nothing.
///
/// The `s` side may also be reached through `s`'s equation axiom ([`equation_value_apart`]), in
/// place of `s`'s one-value sentence and its no-confusion with `g`: kk:t836 (6f)'s chain,
/// `capGas(inj(z))` is `capN(z)` by the overload axiom and `inf` by `capN`'s equation, beside the
/// no-confusion of `capGas` and `inf` and `inf`'s one-value sentence. There the valuation is one
/// at which the equation applies, and `s(V1, .., Vk)` is the equation's right side, one element.
///
/// Narrowed to what is written. An equality under a premise is not read here, nor a chain of more
/// than one equation axiom. Neither is an apartness that an entry's convention settles rather than
/// a written sentence, nor a value that rests on `functional{}()` alone
/// (kk:t397-functional-attribute-alone).
fn written_equality_sentences(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
    shared: &SharedText<'_>,
) -> Vec<Found> {
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if has_attribute(attributes, "simplification")
                || errata::matching_in(errata_declarations, sentence).is_some()
            {
                continue;
            }
            let mut body = pattern.as_ref();
            while let Pattern::Forall { body: inner, .. } = body {
                body = inner;
            }
            let Pattern::Equals { left, right, .. } = body else {
                continue;
            };
            let sides = [
                (left.as_ref(), right.as_ref()),
                (right.as_ref(), left.as_ref()),
            ];
            let Some((general, valued, through)) = sides.into_iter().find_map(|(other, valued)| {
                let (
                    Pattern::Application {
                        symbol: general, ..
                    },
                    Pattern::Application {
                        symbol: valued,
                        arguments,
                    },
                ) = (other, valued)
                else {
                    return None;
                };
                if general.name == valued.name
                    || !general.sort_parameters.is_empty()
                    || !valued.sort_parameters.is_empty()
                    || !distinct_variables(arguments, &mut BTreeSet::new())
                {
                    return None;
                }
                let (general, valued) = (general.name.as_str(), valued.name.as_str());
                if shared.has_written_existence(valued) && shared.apart_everywhere(general, valued) {
                    return Some((general, valued, None));
                }
                equation_value_apart(errata_declarations, modules, shared, valued, general)
                    .map(|through| (general, valued, Some(through)))
            }) else {
                continue;
            };
            let reason = match through {
                None => format!(
                    "at every valuation, where {valued}'s written one-value sentence gives its \
                     side an element and the written no-confusion of {general} and {valued} at \
                     every argument makes the other side share none with it"
                ),
                Some(through) => format!(
                    "at a valuation where {valued}'s one equation axiom applies and makes its side \
                     an application of {through}, given one element by written one-value \
                     sentences, and the written no-confusion of {general} and {through} at every \
                     argument makes the other side share none with it"
                ),
            };
            found.push((
                UndecidedSentence {
                    form: UndecidedForm::WrittenEqualityApart,
                    sentence: format!(
                        "the written equality {} of the module {}",
                        Printer::compact().print_pattern(pattern),
                        module.name
                    ),
                },
                Some((WRITTEN_FACTS_ENTRY, reason)),
            ));
        }
    }
    found
}

/// The equation axioms that equate an application of a symbol kk:t401-inj-ctor-distinct's
/// convention holds apart from an injection with an element of that injection, which leave the
/// text no model ([`UndecidedForm::EquatedInjectionApart`]), each decided false.
///
/// The sentence is an equation axiom of the theory ([`EquationAxiom`]), `\implies(P, \equals(c(X1,
/// .., Xk), Q))`, with:
/// - `c` declared without sort parameters, with an element at every argument ([`element_by`]:
///   its one-value sentence written, or else kk:t400-ctor-functional's reader's test selecting
///   it, each of whose readings states one), and the load holding `c` apart from `inj{S', S}` at
///   some `S'`
///   (`SymbolAttributes::injection_sources_apart`: t401 [ruling.kore] (4)'s scope test, read from
///   the written text alone, which reads no equation of `c`, this one included: its (7));
/// - the `Xi` pairwise distinct element variables, and `P` a conjunction of `\top`s, so the
///   axiom applies at every valuation;
/// - `Q`, alone or as `\and(Q, \top)`, `inj{S', S}(T)` at such an `S'` and `c`'s result sort
///   `S`, applying the text's one symbol declared `sortInjection{}()`, with `T` one element by
///   written one-value sentences ([`written_one_element`]);
/// - no `concrete` or `symbolic` attribute, and no equation axiom of `c` of a smaller number or
///   of a number not read ([`EquationAxiom::number`]): by kk:t12-eq-priority-owise [ruling.kore]
///   the sentence of an equation holds where no equation of a smaller number applies, so this one
///   holds at every valuation.
///
/// The sentences have no common model. Every carrier is non-empty, so the axiom has a valuation,
/// and there `c(X1, .., Xk)` has an element `e` of `S` (one by its one-value sentence, at least
/// one by either of t400's readings) and `T` is one element `t` of `S'`. The equation makes
/// `c(X1, .., Xk)`'s set `inj{S', S}(t)`'s, so `e` is in `inj{S', S}(t)`. t401 [ruling.kore] (6)
/// puts in the theory `\not(\and(c(X1, .., Xk), inj{S', S}(Y0)))`, its variables ranging over
/// every element, with no premise: no element is both `c`'s at any argument and `inj{S', S}`'s at
/// any element of `S'`, and `e` is both. No model, and that is t401's (7): a written sentence
/// contradicting the convention's leaves the text no model, the convention's sentence staying in
/// the theory.
///
/// No reading takes part: the convention is settled and read from the written text alone, the
/// other sentences are written (kk:t836-written-facts-no-denotation takes written facts only, so
/// it is not the entry), and where `c`'s element is t400's every one of its readings states it.
/// So the answer is `nomodel` in both modes, and it records nothing. Its entries are t401's, and
/// t400's beside it where `c`'s element is that entry's: an ingredient no clause of t401 admits
/// (ruling a8 NOMODELSET (ii); [`FalseSentence::ingredient`]).
///
/// Narrowed to one `sortInjection{}()` symbol in the text: with several, which of them the
/// convention names is kk:t841-several-sort-injections's matter, and the form is not read. Only
/// the form the load reads as an equation of `c` is reached here: a bare `\equals` of the two, or
/// an equation whose left side is the injection's, is a sentence the load refuses before the
/// whole text is read.
fn equated_injection_sentences(
    loaded: &BackendDefinition,
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
) -> Vec<FalseSentence> {
    /// Whether `premise` is `\top` or a conjunction (`\and`, nested) of `\top`s.
    fn always(premise: &Pattern) -> bool {
        match premise {
            Pattern::Top { .. } => true,
            Pattern::And { arguments, .. } => arguments.iter().all(always),
            _ => false,
        }
    }
    let injections: Vec<&str> = declarations
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
        .map(|(&name, _)| name)
        .collect();
    let [injection] = injections.as_slice() else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (&name, equations) in &shared.equations {
        let (Some(declared), Some(symbol)) = (declarations.get(name), loaded.symbols().get(name))
        else {
            continue;
        };
        let apart_sources: BTreeSet<Sort> = symbol
            .attributes
            .injection_sources_apart()
            .iter()
            .map(k_rust_backend::externalize::sort)
            .collect();
        if declared.parametric || apart_sources.is_empty() {
            continue;
        }
        let Some(ingredient) = shared.element_by(
            name,
            declared.parametric,
            symbol.attributes.value_count_reader_selects(),
        ) else {
            continue;
        };
        let Some(numbers) = equations
            .iter()
            .map(EquationAxiom::number)
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let Some(&least) = numbers.iter().min() else {
            continue;
        };
        for (equation, number) in equations.iter().zip(&numbers) {
            if *number != least
                || has_attribute(equation.attributes, "concrete")
                || has_attribute(equation.attributes, "symbolic")
                || !equation.head.sort_parameters.is_empty()
                || !distinct_variables(equation.arguments, &mut BTreeSet::new())
                || !always(equation.premise)
            {
                continue;
            }
            let value = match equation.value {
                Pattern::And { arguments, .. } => match arguments.as_slice() {
                    [value, Pattern::Top { .. }] => value,
                    _ => continue,
                },
                value => value,
            };
            let Pattern::Application {
                symbol: head,
                arguments,
            } = value
            else {
                continue;
            };
            let ([source, target], [argument]) =
                (head.sort_parameters.as_slice(), arguments.as_slice())
            else {
                continue;
            };
            if head.name != *injection
                || target != declared.result_sort
                || !apart_sources.contains(source)
                || !shared.written_one_element(argument)
            {
                continue;
            }
            let element = if ingredient.is_some() {
                format!(
                    "kk:t400-ctor-functional's readings each give {name}'s side an element, no \
                     sentence of it written"
                )
            } else {
                format!("{name}'s one-value sentence gives its side one element")
            };
            found.push(FalseSentence {
                form: UndecidedForm::EquatedInjectionApart,
                entry: INJECTION_APART_ENTRY,
                ingredient,
                // A written equation makes c's and the injection's applications one set, t401's
                // convention makes them share no element, one of them has an element: t836's
                // construct (its clause (f)), named beside t401 (c5110's end; a8's OVLTOP-4d
                // ruling 2 (b)).
                apartness: TIE_OF_APART_VALUES,
                sentence: format!(
                    "the equation {} of the module {}",
                    Printer::compact().print_pattern(equation.pattern),
                    equation.module
                ),
                witness: format!(
                    "at every valuation, where {element}, which the equation makes \
                     {injection}'s at an element of {source} and kk:t401-inj-ctor-distinct's \
                     convention holds apart from {injection} at every element of {source}"
                ),
            });
        }
    }
    found
}

/// The written sentences that give an application no value beside an element of it, each decided
/// false ([`UndecidedForm::WrittenNoValue`]).
///
/// The sentence: an axiom of the theory (no erratum's ruling leaves it out) with no
/// `simplification` attribute, so no claim but a sentence true in every model (kk:t217-simp-ens),
/// whatever its other attributes (a `constructor{}()` on a `\not` among them, with which the load
/// passes it), whose body under `\forall` binders alone is `\equals(A, E)` (either side) or
/// `\not(\ceil(A))`, `E` empty by its form, `\bottom` or an `\and` one of whose operands is
/// ([`empty_by_form`]; kk:t128-eq-rhs-bottom), and `A` an application `c(T1, .., Tn)` such that:
/// - `c` has an element at every argument ([`element_by`]): its one-value sentence written, or
///   kk:t400-ctor-functional's reader's test selecting it;
/// - each `Ti` has an element at every valuation: an element variable, or an application of the
///   same kind, recursively ([`element_of`]).
///
/// The sentences have no common model. Every carrier is non-empty, so the sentence has a
/// valuation, and there each `Ti` has an element and `A`, applied pointwise, has one: `c`'s at
/// those elements. The sentence states `A` empty there: `\equals(A, E)` holds exactly where `A`
/// denotes `E`'s set, the empty set (introduction-to-matching-logic.tex:880-885), and
/// `\not(\ceil(A))` where `\ceil(A)` does not hold, that is where `A`
/// is empty. No set is both, so the text has no
/// model: kk:t836-written-facts-no-denotation's construct, written value facts that leave an
/// application no allowed denotation (its (4a'): an empty value beside an element), with no
/// apartness needed.
///
/// No reading takes part. Where the element is a written one-value sentence's, that sentence
/// states it whatever kk:t400-ctor-functional reads, its at-least part standing under both
/// readings. Where it is t400's, the reader's test is read from the declaration alone, and both
/// of the entry's readings state the element (its [ruling] (2), shared by `one-value` and
/// `at-least-one`, (5); [ruling.kore] (4)): the at-least part a constructor's term has under
/// every reading, which the written sentence contradicts. So the answer is `nomodel` in both
/// modes, and it records nothing. Its entry is t836's, with t400's beside it where an element is
/// that entry's: an ingredient no clause of t836 admits (ruling a8 NOMODELSET (ii);
/// [`FalseSentence::ingredient`]), as at [`no_junk_false`].
///
/// Refused, not decided (the second list returned, [`UndecidedForm::WrittenNoValueResidue`]; a8's
/// ruling 1 of 2026-12-05): a term whose element would rest at some symbol on `constructor{}()`
/// or `sortInjection{}()` alone, where t400's test does not select the symbol (a result sort
/// `SortK`, `anywhere{}()`, sort parameters, an injection) and no one-value sentence of it is
/// read, or on a domain value. Its at-least part is kk:t396-ctor-attribute-alone's (5), and
/// under that entry's reading `stated-laws-only` a written sentence giving its term no value
/// holds and the attribute states no value there (its (7)), so the text may have a model; the
/// symbol is not taken as surely nonempty, and no answer is given beside the sentence.
///
/// Not read: an argument whose element rests on a hook, a function's `total{}()` or an
/// injection's class: those are other entries' elements, and the form names t400's alone.
///
/// Found and refused, not read ([`UndecidedForm::WrittenNoValueUnread`], a8's ruling 3 of
/// 2026-12-05; [`no_value_shapes`]): the shapes under a premise (an equation axiom
/// `\implies(P, \equals(A, \bottom))`, which t12 restricts and whose premise, an `\in` or a
/// `\top`, binds or may deny its arguments), as an `\and`'s operand, or `\equals(\ceil(A),
/// \bottom)`, where `A`'s head is no function and `A` has an element or rests on a residue
/// symbol. The load passes such an equation at a symbol carrying no attribute; refusing it
/// keeps a run's finals from standing beside a sentence nothing reads.
fn no_value_sentences(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
) -> (Vec<FalseSentence>, Vec<UndecidedSentence>) {
    // Each sentence stating an application empty at every valuation: the axiom, its module and
    // the application.
    let mut empty: Vec<(&Pattern, &str, &Pattern, bool)> = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if has_attribute(attributes, "simplification")
                || errata::matching_in(errata_declarations, sentence).is_some()
            {
                continue;
            }
            let mut shapes = Vec::new();
            no_value_shapes(pattern, true, &mut shapes);
            for (read, application) in shapes {
                empty.push((pattern, &module.name, application, read));
            }
        }
    }
    let mut found = Vec::new();
    let mut residue = Vec::new();
    for (pattern, module, application, read) in empty {
        let sentence = format!(
            "the axiom {} of the module {module}",
            Printer::compact().print_pattern(pattern)
        );
        let element = element_of(shared, loaded, declarations, application);
        if !read {
            // A function's term may be empty (kk:t128-eq-rhs-bottom's matter): not refused.
            let function_head = matches!(application, Pattern::Application { symbol, .. }
                if declarations.get(symbol.name.as_str())
                    .is_some_and(|declared| has_attribute(declared.attributes, "function")));
            if element.is_some() && !function_head {
                residue.push(UndecidedSentence {
                    form: UndecidedForm::WrittenNoValueUnread,
                    sentence,
                });
            }
            continue;
        }
        let ingredient = match element {
            None => continue,
            Some(TermElement::Residue) => {
                residue.push(UndecidedSentence {
                    form: UndecidedForm::WrittenNoValueResidue,
                    sentence,
                });
                continue;
            }
            Some(TermElement::Stated(ingredient)) => ingredient,
        };
        let element = if ingredient.is_some() {
            "kk:t400-ctor-functional's readings each give an element, with the written one-value \
             sentences"
        } else {
            "the written one-value sentences give an element"
        };
        found.push(FalseSentence {
            form: UndecidedForm::WrittenNoValue,
            entry: WRITTEN_FACTS_ENTRY,
            ingredient,
            // No two values are set apart here: one value is stated empty beside an element.
            apartness: &[],
            sentence,
            witness: format!(
                "at every valuation, where {element} to {}, which the axiom states empty",
                Printer::compact().print_pattern(application)
            ),
        });
    }
    (found, residue)
}

/// The applications `body` states empty, each with whether [`no_value_sentences`] reads the
/// shape (`read`, at the top under `\forall` binders alone) or only finds it, to refuse
/// (a8's ruling 3 of 2026-12-05): `\equals(A, E)` either side, `E` empty by its form
/// ([`empty_by_form`]), and `\not(\ceil(A))`, read where `read` holds; `\equals(\ceil(A), E)`;
/// any of these as the conclusion of an `\implies` (an equation axiom's premise, an `\in` or
/// `\top` among them), or as an operand of an `\and`, under `\forall` anywhere on the way.
fn no_value_shapes<'a>(body: &'a Pattern, read: bool, found: &mut Vec<(bool, &'a Pattern)>) {
    let application = |pattern: &Pattern| matches!(pattern, Pattern::Application { .. });
    match body {
        Pattern::Forall { body, .. } => no_value_shapes(body, read, found),
        Pattern::Equals { left, right, .. } => {
            for (side, value) in [(left, right), (right, left)] {
                if !empty_by_form(value) {
                    continue;
                }
                match side.as_ref() {
                    term @ Pattern::Application { .. } => found.push((read, term)),
                    Pattern::Ceil { argument, .. } if application(argument) => {
                        found.push((false, argument));
                    }
                    _ => {}
                }
            }
        }
        Pattern::Not { argument, .. } => {
            if let Pattern::Ceil { argument, .. } = argument.as_ref()
                && application(argument)
            {
                found.push((read, argument));
            }
        }
        Pattern::Implies { right, .. } => no_value_shapes(right, false, found),
        Pattern::And { arguments, .. } => {
            for argument in arguments {
                no_value_shapes(argument, false, found);
            }
        }
        _ => {}
    }
}

/// What [`element_of`] finds of a term at every valuation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TermElement {
    /// An element, given by written one-value sentences alone (`None`) or with
    /// kk:t400-ctor-functional's reader's test at some symbol (`Some(VALUE_COUNT_ENTRY)`).
    Stated(Option<&'static str>),
    /// Every symbol of the term has an element or is a residue symbol, and some is a residue
    /// symbol: one whose element would rest on `constructor{}()` or `sortInjection{}()` alone,
    /// where t400's reader's test does not select it (a result sort `SortK`, `anywhere{}()`, sort
    /// parameters, an injection) and no one-value sentence of it is read; or a domain value.
    /// Whether its term has an element is not settled here (a8's ruling 1 of 2026-12-05).
    Residue,
}

/// Whether `pattern` denotes the empty set at every valuation by its form alone: `\bottom`, or an
/// `\and` one of whose operands does (an intersection with the empty set; kk:t128-eq-rhs-bottom).
fn empty_by_form(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Bottom { .. } => true,
        Pattern::And { arguments, .. } => arguments.iter().any(empty_by_form),
        _ => false,
    }
}

/// What gives `pattern` an element at every valuation, for [`no_value_sentences`]: an element
/// variable, or an application of a symbol without sort parameters that has an element at every
/// argument ([`element_by`]) to such patterns (a symbol's interpretation is extended to sets
/// pointwise, so at arguments with elements it has one). `Stated(None)` where written one-value
/// sentences alone give it; `Stated(Some(VALUE_COUNT_ENTRY))` where kk:t400-ctor-functional's
/// readings give some symbol of it its element; [`TermElement::Residue`] where each symbol has
/// an element so or is a residue symbol, and some is one; `None` where some symbol is neither.
fn element_of(
    shared: &SharedText<'_>,
    loaded: &BackendDefinition,
    declarations: &BTreeMap<&str, Declared<'_>>,
    pattern: &Pattern,
) -> Option<TermElement> {
    match pattern {
        Pattern::Variable(variable) if variable.kind == VariableKind::Element => {
            Some(TermElement::Stated(None))
        }
        Pattern::DomainValue { .. } => Some(TermElement::Residue),
        Pattern::Application { symbol, arguments } => {
            let declared = declarations.get(symbol.name.as_str())?;
            let selected = loaded
                .symbols()
                .get(symbol.name.as_str())
                .is_some_and(|symbol| symbol.attributes.value_count_reader_selects());
            let mut found = if symbol.sort_parameters.is_empty()
                && let Some(ingredient) =
                    shared.element_by(&symbol.name, declared.parametric, selected)
            {
                TermElement::Stated(ingredient)
            } else if has_attribute(declared.attributes, "constructor")
                || has_attribute(declared.attributes, "sortInjection")
                || (!symbol.sort_parameters.is_empty()
                    && shared.has_written_existence(&symbol.name))
            {
                TermElement::Residue
            } else {
                return None;
            };
            for argument in arguments {
                found = match (found, element_of(shared, loaded, declarations, argument)?) {
                    (TermElement::Residue, _) | (_, TermElement::Residue) => TermElement::Residue,
                    (TermElement::Stated(one), TermElement::Stated(other)) => {
                        TermElement::Stated(one.or(other))
                    }
                };
            }
            Some(found)
        }
        _ => None,
    }
}

/// An equation axiom of a function symbol, by kk:t12-eq-priority-owise [ruling.kore]'s key (the
/// form as written): `\implies(P, \equals(f(T1, .., Tn), Q))` with no `simplification`
/// attribute, no erratum. `non-executable{}()` takes no axiom out of the theory.
struct EquationAxiom<'m> {
    pattern: &'m Pattern,
    module: &'m str,
    attributes: &'m Attributes,
    premise: &'m Pattern,
    head: &'m k_rust_kore::kore::ast::Symbol,
    arguments: &'m [Pattern],
    value: &'m Pattern,
}

impl EquationAxiom<'_> {
    /// The number its marks state, as kk:t12-eq-priority-owise [ruling.kore] reads it: N for a
    /// `priority{}("N")` of decimal digits only, [`OWISE_RULE_PRIORITY`] for `owise{}()`,
    /// [`DEFAULT_RULE_PRIORITY`] for neither. `None` where the number is not read so: both marks
    /// (the number is open, kk:t425-eq-owise-beside-another-priority), several priority marks,
    /// or a string of another form (kk:t409-priority-not-numeral's point).
    fn number(&self) -> Option<u64> {
        let priorities = self
            .attributes
            .0
            .iter()
            .filter(|attribute| {
                matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "priority")
            })
            .count();
        let owise = has_attribute(self.attributes, "owise");
        match (priorities, owise) {
            (0, false) => Some(DEFAULT_RULE_PRIORITY),
            (0, true) => Some(OWISE_RULE_PRIORITY),
            (1, false) => attribute_string(self.attributes, "priority")
                .filter(|text| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit()))
                .and_then(|text| text.parse().ok()),
            _ => None,
        }
    }

    /// Where the axiom applies by written sentences alone, in the narrow form
    /// [`equation_tie_sentences`] reads: for each argument position, the ground pattern of one
    /// element its premise puts the argument in, or `None` where the premise leaves it free;
    /// with what the right side states there ([`TieValue`]). `None` where the axiom is not of
    /// that form.
    ///
    /// The form: no `concrete` or `symbolic` attribute; `f` without sort parameters; the `Ti`
    /// pairwise distinct element variables; `P` a conjunction (`\and`, nested) of `\top` and of
    /// memberships `\in(Ti, Pi)`, one at most for each `Ti`, each `Pi` variable-free and one
    /// element by written one-value sentences ([`written_one_element`]); `Q` alone or as
    /// `\and(Q, \top)`, an application one element at every valuation, or `\bottom`.
    fn point(&self, shared: &SharedText<'_>) -> Option<(Vec<Option<&Pattern>>, TieValue<'_>)> {
        if has_attribute(self.attributes, "concrete")
            || has_attribute(self.attributes, "symbolic")
            || !self.head.sort_parameters.is_empty()
        {
            return None;
        }
        let mut bound = BTreeSet::new();
        if !distinct_variables(self.arguments, &mut bound) {
            return None;
        }
        let mut at: Vec<Option<&Pattern>> = vec![None; self.arguments.len()];
        let mut conjuncts = vec![self.premise];
        while let Some(conjunct) = conjuncts.pop() {
            match conjunct {
                Pattern::Top { .. } => {}
                Pattern::And {
                    arguments: inner, ..
                } => conjuncts.extend(inner),
                Pattern::In { left, right, .. } => {
                    let position = self.arguments.iter().position(
                        |argument| matches!((argument, left.as_ref()), (Pattern::Variable(argument), Pattern::Variable(member)) if argument == member),
                    )?;
                    if at[position].is_some()
                        || !ground(right)
                        || !shared.written_one_element(right)
                    {
                        return None;
                    }
                    at[position] = Some(right.as_ref());
                }
                _ => return None,
            }
        }
        let value = match self.value {
            Pattern::And {
                arguments: parts, ..
            } => match parts.as_slice() {
                [value, Pattern::Top { .. }] => value,
                _ => return None,
            },
            value => value,
        };
        match value {
            Pattern::Bottom { .. } => Some((at, TieValue::Empty)),
            Pattern::Application { .. } if shared.written_one_element(value) => {
                Some((at, TieValue::Element(value)))
            }
            _ => None,
        }
    }
}

/// What an equation axiom of [`EquationAxiom::point`]'s form states its application at every
/// valuation where its premise holds.
#[derive(Clone, Copy)]
enum TieValue<'p> {
    /// The set of this application, one element at every valuation by written one-value
    /// sentences ([`written_one_element`]).
    Element(&'p Pattern),
    /// The empty set: the right side is `\bottom`, which denotes nothing by its form
    /// (kk:t128-eq-rhs-bottom).
    Empty,
}

/// Whether `pattern` is an application with no variable at any depth.
fn ground(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Application { arguments, .. } => arguments.iter().all(ground),
        _ => false,
    }
}

/// The equation axioms of the theory of `modules`, by kk:t12-eq-priority-owise [ruling.kore]'s
/// key ([`EquationAxiom`]), grouped by their function symbol, in the order written.
fn equation_axioms<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
) -> BTreeMap<&'m str, Vec<EquationAxiom<'m>>> {
    let mut found: BTreeMap<&str, Vec<EquationAxiom<'_>>> = BTreeMap::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if has_attribute(attributes, "simplification")
                || errata::matching_in(errata_declarations, sentence).is_some()
            {
                continue;
            }
            let Pattern::Implies {
                left: premise,
                right,
                ..
            } = pattern.as_ref()
            else {
                continue;
            };
            let Pattern::Equals {
                left: applied,
                right: value,
                ..
            } = right.as_ref()
            else {
                continue;
            };
            let Pattern::Application {
                symbol: head,
                arguments,
            } = applied.as_ref()
            else {
                continue;
            };
            found
                .entry(head.name.as_str())
                .or_default()
                .push(EquationAxiom {
                    pattern,
                    module: &module.name,
                    attributes,
                    premise,
                    head,
                    arguments,
                    value,
                });
        }
    }
    found
}

/// Two equation axioms of one function symbol `f` that no model satisfies together
/// ([`UndecidedForm::EquationTieApart`]), wherever they sit: whether a run applies `f` or not,
/// and whether a member carries `non-executable{}()` or not.
///
/// The sentences, all written:
/// - two equation axioms of `f` of one number `p`, read from their marks, and no equation axiom
///   of `f` of a smaller number or of a number not read ([`EquationAxiom::number`]). So by
///   kk:t12-eq-priority-owise [ruling.kore] the disjunction `A_p` that would restrict them is
///   `\bottom`, and each enters the theory as written. A sibling of a smaller number, whether
///   it carries `non-executable{}()` or not, leaves the pair undecided here, so kk:t214's point
///   (whether a non-executable equation restricts) is never read. A member's own
///   `non-executable{}()` is an attribute about a backend's use, and no sentence gives it
///   meaning in the theory (kore-syntax.md:223-228): the axiom is a sentence of the theory
///   (k-rust-a8's ruling NOMODELSET2 of 2026-12-01).
/// - each of the narrow form [`EquationAxiom::point`] reads, and at each argument position at
///   which both premises put the argument in a pattern, the same pattern;
/// - their right sides applications of two different symbols `h1` and `h2`, each one element at
///   every valuation by written one-value sentences, and the no-confusion of `h1` and `h2` at
///   every argument written ([`apart_everywhere`]); or one right side `\bottom` (alone or as
///   `\and(\bottom, \top)`), empty at every valuation by its form (kk:t128-eq-rhs-bottom), and
///   the other such an application `h1`.
///
/// The derivation. Every carrier is non-empty, and each `Pi` is one element, so there is a
/// tuple `u` of elements that is, at every position, the element of the `Pi` either premise
/// names there, and any element where neither names one. Each axiom holds at every valuation
/// (k-rust-a8's ruling 1 of 2026-12-04: every written axiom is a sentence of the theory, reached
/// or not); at its arguments valued at `u` its premise holds, so `f(u)` is its right side's set
/// there (kk:t11-eq-applies; an equality holds exactly where its two sides denote one set,
/// introduction-to-matching-logic.tex:880-885). So `f(u)` is a one-element set of `h1`'s and a
/// one-element set of `h2`'s, which share no element: no interpretation satisfies the sentences
/// and the text has no model, kk:t836-written-facts-no-denotation's clause (a), two equations of
/// one priority that both apply at an argument and state two values the text makes apart.
/// With an empty side, `f(u)` is the empty set and a one-element set of `h1`'s: no set is both,
/// clause (a') of the same entry (one equation states the application empty by its right
/// side's form, the other a set a written one-value sentence gives an element). Two empty sides
/// state one set, and are not read. Where both are `owise` equations, kk:t210-eq-several-owise [ruling] rules it too: "a text
/// whose [owise] equations disagree where both apply has no model there"; the answer names both
/// entries (k-rust-a8's ruling SINGLESB3 of 2026-12-02).
///
/// Narrowed to what is written: a premise with a `requires`, a membership in a pattern with
/// variables, two different patterns at one position, and an apartness that rests on a
/// convention or a reading rather than a written sentence are not read here.
fn equation_tie_sentences(shared: &SharedText<'_>) -> Vec<Found> {
    let mut found = Vec::new();
    for (&symbol, equations) in &shared.equations {
        let Some(numbers) = equations
            .iter()
            .map(EquationAxiom::number)
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let Some(&least) = numbers.iter().min() else {
            continue;
        };
        let tied: Vec<_> = equations
            .iter()
            .zip(&numbers)
            .filter(|(_, number)| **number == least)
            .filter_map(|(equation, _)| {
                equation
                    .point(shared)
                    .map(|(at, value)| (equation, at, value))
            })
            .collect();
        for (index, (first, first_at, first_value)) in tied.iter().enumerate() {
            for (second, second_at, second_value) in &tied[index + 1..] {
                let meet = first_at.iter().zip(second_at).all(|pair| match pair {
                    (Some(one), Some(other)) => one == other,
                    _ => true,
                });
                if !meet {
                    continue;
                }
                let reason = match (first_value, second_value) {
                    (
                        TieValue::Element(Pattern::Application { symbol: one, .. }),
                        TieValue::Element(Pattern::Application { symbol: other, .. }),
                    ) if one.name != other.name
                        && shared.apart_everywhere(&one.name, &other.name) =>
                    {
                        format!(
                            "at an argument where both premises hold, where they make {symbol}'s \
                             application {}'s one element and {}'s, which the written \
                             no-confusion of the two at every argument makes apart",
                            one.name, other.name
                        )
                    }
                    (
                        TieValue::Empty,
                        TieValue::Element(Pattern::Application { symbol: one, .. }),
                    )
                    | (
                        TieValue::Element(Pattern::Application { symbol: one, .. }),
                        TieValue::Empty,
                    ) => {
                        format!(
                            "at an argument where both premises hold, where they make {symbol}'s \
                             application the empty set, by one right side's form, and {}'s one \
                             element",
                            one.name
                        )
                    }
                    _ => continue,
                };
                let print = |equation: &EquationAxiom<'_>| {
                    format!(
                        "{} of the module {}",
                        Printer::compact().print_pattern(equation.pattern),
                        equation.module
                    )
                };
                let sentence = UndecidedSentence {
                    form: UndecidedForm::EquationTieApart,
                    sentence: format!(
                        "the written equation axioms {} and {} of {symbol}, of the number {least}",
                        print(first),
                        print(second)
                    ),
                };
                let owise = [first, second]
                    .iter()
                    .all(|equation| has_attribute(equation.attributes, "owise"));
                if owise {
                    found.push((
                        sentence.clone(),
                        Some((crate::direct_answer::OWISE_TIE, reason.clone())),
                    ));
                }
                found.push((sentence, Some((crate::direct_answer::EQUATION_TIE, reason))));
            }
        }
    }
    found
}

/// The equation axioms whose argument patterns apply a symbol that is no free generator, beside
/// a sibling of the same number ([`UndecidedForm::EquationArgumentEquated`]), one sentence per
/// axiom, none decided false.
///
/// The axioms are [`equation_axioms`]' (no simplification, no erratum). An axiom's argument
/// patterns are its head's arguments and the right sides of the memberships `\in(Xi, Pi)` among
/// the conjuncts (`\and`, nested) of its premise, where kompile writes them; a requires is not
/// one. A pattern applies `g` where an application of `g` stands anywhere in it. `g` is no free
/// generator where it is in the tie class ([`tie_class`]) or declared `function{}()`:
/// - tied, an equation or a convention law makes an application of `g` one set with a term of
///   another spelling (`a() = b()` makes `\in(X, a())` hold exactly where `\in(X, b())` does);
/// - a function, an application of `g` denotes its value, an element whose spelling no sentence
///   need give (a function constant with no equation at all, OVLAP-2's item 1), so the run's
///   match against `b()` is neither made nor refuted, while in a model where the value is `b`'s
///   both axioms apply.
///
/// Either way the membership holds at arguments of other spellings than the pattern's. The
/// sibling is another equation axiom of the same symbol whose number ([`EquationAxiom::number`])
/// is the axiom's, or where either number is not read: of different numbers, the one of the
/// greater is restricted to where the other does not apply (kk:t12-eq-priority-owise
/// [ruling.kore]), and the run tries the smaller first and never passes an undecided one, so no
/// overlap of the two gives a value.
fn equated_argument_sentences(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
    declared: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
) -> Vec<Found> {
    let axioms = &shared.equations;
    let tied = tie_class_with(errata_declarations, modules, declared, shared);
    let functions: BTreeSet<&str> = declared
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "function"))
        .map(|(name, _)| *name)
        .collect();
    let injections: BTreeSet<&str> = declared
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
        .map(|(name, _)| *name)
        .collect();
    // An injection's spelling decides its pattern only where Layer 1 keeps the instance
    // ([`Separators::injection_kept`]).
    let separators = &shared.separators;
    let applies_equated = |pattern: &Pattern| {
        let mut equated = None;
        k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
            if equated.is_none()
                && let Pattern::Application { symbol, .. }
                | Pattern::AssociativeApplication { symbol, .. } = node
                && (tied.contains(symbol.name.as_str())
                    || functions.contains(symbol.name.as_str())
                    || (injections.contains(symbol.name.as_str())
                        && !separators.injection_kept(symbol)))
            {
                equated = Some(symbol.name.clone());
            }
        });
        equated
    };
    let mut found = Vec::new();
    for (symbol, equations) in axioms {
        for (index, equation) in equations.iter().enumerate() {
            let mut patterns: Vec<&Pattern> = equation.arguments.iter().collect();
            let mut conjuncts = vec![equation.premise];
            while let Some(conjunct) = conjuncts.pop() {
                match conjunct {
                    Pattern::And { arguments, .. } => conjuncts.extend(arguments),
                    Pattern::In { right, .. } => patterns.push(right),
                    _ => {}
                }
            }
            let Some(equated) = patterns.into_iter().find_map(applies_equated) else {
                continue;
            };
            let number = equation.number();
            let Some(sibling) = equations
                .iter()
                .enumerate()
                .find(|(other, sibling)| {
                    *other != index
                        && match (number, sibling.number()) {
                            (Some(one), Some(other)) => one == other,
                            _ => true,
                        }
                })
                .map(|(_, sibling)| sibling)
            else {
                continue;
            };
            let print = |equation: &EquationAxiom<'_>| {
                format!(
                    "{} of the module {}",
                    Printer::compact().print_pattern(equation.pattern),
                    equation.module
                )
            };
            found.push((
                UndecidedSentence {
                    form: UndecidedForm::EquationArgumentEquated,
                    sentence: format!(
                        "the equation axiom {} of {symbol}, whose argument pattern applies \
                         {equated}, no free generator (an equation or a convention law ties it, \
                         or it is a function), beside {} of the same number, an overlap with \
                         which no check decides",
                        print(equation),
                        print(sibling)
                    ),
                },
                None,
            ));
        }
    }
    found
}

/// What states a no junk ([`no_junk_coverage_sentences`]): its description, its sort, its
/// generators, each a name with its sort parameters, and the form a coverage it grounds is found
/// in.
type Confinement<'m> = (String, &'m Sort, Vec<(&'m str, Vec<Sort>)>, UndecidedForm);

/// The patterns that may cover every generator of a no-junk sort at one position
/// ([`no_junk_coverage_sentences`]), in the order a found sentence names them.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Cover {
    /// The left sides of equation axioms ([`equation_axioms`]): the head applied to its
    /// arguments, each variable `Xi` with a membership `\in(Xi, Pi)` among the conjuncts of the
    /// premise read as its `Pi` (the first, where several are written). Every other conjunct of
    /// the premise (a `requires`, an `owise` negation) is set aside: the equation is counted as
    /// covering its pattern's instances although it states a value only where its condition holds.
    /// Conditions written beside one another are often exhaustive together (`requires P` beside
    /// `owise`), which krust does not decide, and counting more covers only refuses more, so a
    /// cover is never missed for its conditions; one whose conditions are not exhaustive is
    /// refused though its run's answer may stand (e1, 2026-12-05, lane NJCOV-LAND).
    Equations,
    /// The left sides of rewrite axioms: each application among the conjuncts of the left side,
    /// every other conjunct (a `requires`) set aside for the same reason.
    RuleLeftSides,
}

/// A position within a covering pattern ([`covered_forms`]): from its head down, the argument
/// taken at each application.
type CoverPath<'m> = Vec<(&'m Symbol, usize)>;

/// The generators whose every form one covering pattern matches, at the position each is written:
/// noted in `covers` under `cover`, for the application of `head` to `arguments`.
///
/// A pattern covers every form of a generator `g` at a position only where each of its instances
/// with any `g`-form there is an instance of the pattern: the pattern is linear (no variable
/// written twice, so no two positions are tied), every argument off the way down to the position
/// is a variable, and the pattern written at the position is `g` applied to variables. A pattern
/// fixing two arguments, or `g`'s arguments, matches only some of those instances: `g(z())`
/// beside `g(s(z()))` is headed by z and s at g's argument, yet `g(s(s(z())))` is an instance of
/// neither, so heads alone are no cover (lane NJCOV-LAND).
fn covered_forms<'m>(
    covers: &mut BTreeMap<(Cover, CoverPath<'m>), BTreeSet<&'m Symbol>>,
    cover: Cover,
    head: &'m Symbol,
    arguments: Vec<&'m Pattern>,
) {
    let mut seen = BTreeSet::new();
    let mut work = arguments.clone();
    while let Some(node) = work.pop() {
        match node {
            Pattern::Variable(variable) => {
                if !seen.insert(&variable.name) {
                    return;
                }
            }
            _ => work.extend(k_rust_kore::kore::walk::children(node)),
        }
    }
    let mut path = CoverPath::new();
    let (mut symbol, mut arguments) = (head, arguments);
    loop {
        let mut written = arguments
            .iter()
            .enumerate()
            .filter(|(_, argument)| !matches!(argument, Pattern::Variable(_)));
        let (Some((position, argument)), None) = (written.next(), written.next()) else {
            // A head applied to variables alone matches each of its applications: noted at the
            // empty path, for the terms the run holds ([`CoverageTerms`]).
            if path.is_empty() && arguments.iter().all(|a| matches!(a, Pattern::Variable(_))) {
                covers.entry((cover, path)).or_default().insert(head);
            }
            return;
        };
        let Pattern::Application {
            symbol: generator,
            arguments: inner,
        } = argument
        else {
            return;
        };
        path.push((symbol, position));
        if inner
            .iter()
            .all(|argument| matches!(argument, Pattern::Variable(_)))
        {
            covers.entry((cover, path)).or_default().insert(generator);
            return;
        }
        (symbol, arguments) = (generator, inner.iter().collect());
    }
}

/// Direct child `(symbol, position)` steps from each `(cover, prefix)` in `covers`, built once
/// so `written_at` and `CoverageSorts::of_generator` run in O(deg) instead of scanning all keys.
fn cover_children<'m>(
    covers: &BTreeMap<(Cover, CoverPath<'m>), BTreeSet<&'m Symbol>>,
) -> BTreeMap<(Cover, CoverPath<'m>), BTreeSet<(&'m Symbol, usize)>> {
    let mut children: BTreeMap<(Cover, CoverPath<'m>), BTreeSet<(&'m Symbol, usize)>> =
        BTreeMap::new();
    for (cover, longer) in covers.keys() {
        for len in 0..longer.len() {
            children
                .entry((*cover, longer[..len].to_vec()))
                .or_default()
                .insert(longer[len]);
        }
    }
    children
}

/// The symbols the covering patterns of `cover` write at `path` ([`covered_forms`]): a generator
/// applied to variables there, or one a longer path passes through.
fn written_at<'h, 'm>(
    covers: &'h BTreeMap<(Cover, CoverPath<'m>), BTreeSet<&'m Symbol>>,
    children: &'h BTreeMap<(Cover, CoverPath<'m>), BTreeSet<(&'m Symbol, usize)>>,
    cover: Cover,
    path: &'h [(&'m Symbol, usize)],
) -> impl Iterator<Item = &'m Symbol> + 'h {
    let key = (cover, path.to_vec());
    let ended = covers.get(&key).into_iter().flatten().copied();
    let passed = children
        .get(&key)
        .into_iter()
        .flatten()
        .map(|(symbol, _)| *symbol);
    ended.chain(passed)
}

/// Whether the covering patterns of one kind match every form of a confinement's generators at
/// one position ([`CoverageSorts`]).
#[derive(Clone, Debug, Eq, PartialEq)]
enum Coverage {
    /// Every form of every generator is matched; `by_default` where that rests on t396's default
    /// no junk at a sort below, an argument's carrier confined only by that reading (k-rust-a8's
    /// ruling 4 of 2026-12-05, NJCOV-2e).
    Covered { by_default: bool },
    /// Every form of every generator krust counts is matched, and whether the rest are is not
    /// decided: what is not decided. `by_default` where the question rests on t396's default no
    /// junk somewhere below: a carrier only that reading could confine (a sort whose generators
    /// krust does not count, or one t396's default confines), or a part covered only by it
    /// (k-rust-a8's ruling of 2026-12-05, lane STRICTREST: a decision resting on t396 stops at
    /// its point in a strict run, wherever it is found).
    Undecided { open: String, by_default: bool },
    /// Some form of some generator is matched by no pattern.
    Uncovered,
}

impl Coverage {
    /// Every one of `parts` holds: uncovered where one is, else undecided where one is; resting
    /// on t396's default where one part does.
    fn all(parts: impl IntoIterator<Item = Self>) -> Self {
        let mut all = Self::Covered { by_default: false };
        for part in parts {
            all = match (all, part) {
                (_, Self::Uncovered) | (Self::Uncovered, _) => return Self::Uncovered,
                (Self::Covered { by_default }, Self::Covered { by_default: below }) => {
                    Self::Covered {
                        by_default: by_default || below,
                    }
                }
                (
                    Self::Covered { by_default },
                    Self::Undecided {
                        open,
                        by_default: below,
                    },
                )
                | (
                    Self::Undecided {
                        open,
                        by_default: below,
                    },
                    Self::Covered { by_default },
                ) => Self::Undecided {
                    open,
                    by_default: by_default || below,
                },
                (
                    Self::Undecided { open, by_default },
                    Self::Undecided {
                        by_default: below, ..
                    },
                ) => Self::Undecided {
                    open,
                    by_default: by_default || below,
                },
            };
        }
        all
    }

    /// One of `parts` holds: covered where one is, else undecided where one is; one resting on
    /// no default reading first in each.
    fn any(parts: impl IntoIterator<Item = Self>) -> Self {
        let mut any = Self::Uncovered;
        for part in parts {
            match (&any, part) {
                (_, Self::Covered { by_default: false }) => {
                    return Self::Covered { by_default: false };
                }
                (Self::Covered { .. }, _) => {}
                (_, part @ Self::Covered { .. }) => any = part,
                (Self::Uncovered, part @ Self::Undecided { .. })
                | (
                    Self::Undecided {
                        by_default: true, ..
                    },
                    part @ Self::Undecided {
                        by_default: false, ..
                    },
                ) => any = part,
                _ => {}
            }
        }
        any
    }
}

/// Whether `written`, a sort a covering pattern writes, has `sort` among its instances: a sort
/// variable stands for every sort (the axiom is one axiom per instance of its sort variables).
fn sort_instance_of(written: &Sort, sort: &Sort) -> bool {
    match (written, sort) {
        (Sort::Variable(_), _) => true,
        (
            Sort::Application { name, arguments },
            Sort::Application {
                name: other,
                arguments: others,
            },
        ) => {
            name == other
                && arguments.len() == others.len()
                && arguments
                    .iter()
                    .zip(others)
                    .all(|(argument, other)| sort_instance_of(argument, other))
        }
        (Sort::Application { .. }, Sort::Variable(_)) => false,
    }
}

/// `sort` with each sort variable `binding` names replaced by its sort.
fn substituted_sort(sort: &Sort, binding: &BTreeMap<&str, &Sort>) -> Sort {
    match sort {
        Sort::Variable(name) => binding
            .get(name.as_str())
            .map_or_else(|| sort.clone(), |bound| (*bound).clone()),
        Sort::Application { name, arguments } => Sort::Application {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substituted_sort(argument, binding))
                .collect(),
        },
    }
}

/// The generators `(name, parameters)` stands for: one per instance of its sort variables over
/// `closed`, the sorts declared with no sort parameter, where it has some
/// (kk:t396-ctor-attribute-alone (14): a sort-parametric constructor gives one generator per
/// instance), else itself. An injection is read per instance already, at each written subsort.
/// Where the text declares a sort with sort parameters, its instances are more than `closed`'s
/// tuples: the generators read here are then fewer than the no junk's, so more positions are
/// covered and more refused, never fewer.
fn generator_instances<'m>(
    (name, parameters): (&'m str, Vec<Sort>),
    injections: &[&str],
    closed: &[Sort],
) -> Vec<(&'m str, Vec<Sort>)> {
    let mut variables: Vec<&str> = Vec::new();
    let mut work: Vec<&Sort> = parameters.iter().collect();
    while let Some(sort) = work.pop() {
        match sort {
            Sort::Variable(variable) => {
                if !variables.contains(&variable.as_str()) {
                    variables.push(variable);
                }
            }
            Sort::Application { arguments, .. } => work.extend(arguments),
        }
    }
    if variables.is_empty() || injections.contains(&name) {
        return vec![(name, parameters)];
    }
    let mut instances = vec![BTreeMap::new()];
    for variable in &variables {
        instances = instances
            .into_iter()
            .flat_map(|binding: BTreeMap<&str, &Sort>| {
                closed.iter().map(move |sort| {
                    let mut binding = binding.clone();
                    binding.insert(*variable, sort);
                    binding
                })
            })
            .collect();
    }
    instances
        .iter()
        .map(|binding| {
            (
                name,
                parameters
                    .iter()
                    .map(|parameter| substituted_sort(parameter, binding))
                    .collect(),
            )
        })
        .collect()
}

/// What the coverage of a confinement's generators reads ([`no_junk_coverage_sentences`]).
struct CoverageSorts<'c, 'm> {
    /// The covering patterns' positions and the symbols written there ([`covered_forms`]).
    heads: &'c BTreeMap<(Cover, CoverPath<'m>), BTreeSet<&'m Symbol>>,
    /// Direct child `(symbol, position)` steps from each `(cover, prefix)` of `heads`.
    children: &'c BTreeMap<(Cover, CoverPath<'m>), BTreeSet<(&'m Symbol, usize)>>,
    /// The confinements, their generators read per instance.
    confinements: &'c [Confinement<'m>],
    /// The confinements indexed by sort for O(1) lookup in `of_sort`.
    confinements_by_sort: &'c BTreeMap<&'c Sort, Vec<usize>>,
    /// The symbols declared `sortInjection{}()`.
    injections: &'c [&'m str],
    /// The declarations, and each symbol's declared sort parameters.
    declarations: &'c BTreeMap<&'m str, Declared<'m>>,
    parameters: &'c BTreeMap<&'m str, &'m [Sort]>,
    /// The sorts some `constructor{}()` symbol builds whose generators no confinement counts (a
    /// sort with domain values beside its constructors, given up by [`default_no_junks`]), or
    /// every sort, where a constructor's result sort is a sort variable.
    uncounted: &'c BTreeSet<Sort>,
    every_uncounted: bool,
}

impl<'m> CoverageSorts<'_, 'm> {
    /// Whether the covering patterns of `cover` match every element of `sort` at `path`: every
    /// form of some confinement of `sort` ([`Self::of_generators`]). A sort no confinement
    /// confines may have elements no pattern matches, except where `sort` is one whose generators
    /// krust does not count ([`Self::uncounted`]): there it is not decided.
    fn of_sort(&self, cover: Cover, path: &[(&'m Symbol, usize)], sort: &Sort) -> Coverage {
        let Some(indices) = self.confinements_by_sort.get(sort) else {
            return if self.every_uncounted
                || self
                    .uncounted
                    .iter()
                    .any(|uncounted| sort_instance_of(uncounted, sort))
            {
                // No sentence is written at the sort (else a confinement would confine it): what
                // could confine its constructors' elements is t396's default no junk alone, so
                // the question rests on that reading (lane STRICTREST).
                Coverage::Undecided {
                    open: format!("the generators of {sort}, whose elements krust does not count"),
                    by_default: true,
                }
            } else {
                Coverage::Uncovered
            };
        };
        // An argument's carrier confined by t396's default no junk: the cover, or the question
        // left open there, rests on that reading (k-rust-a8's ruling 4 of 2026-12-05; lane
        // STRICTREST).
        Coverage::any(indices.iter().map(|&idx| {
            let confinement = &self.confinements[idx];
            let by_default = confinement.3 == UndecidedForm::NoJunkCoverageByConstructors;
            match self.of_generators(cover, path, confinement) {
                Coverage::Covered { .. } if by_default => Coverage::Covered { by_default: true },
                Coverage::Undecided { open, .. } if by_default => Coverage::Undecided {
                    open,
                    by_default: true,
                },
                coverage => coverage,
            }
        }))
    }

    /// Whether the covering patterns of `cover` match every form of each generator of
    /// `confinement` at `path` ([`Self::of_generator`]): each generator is counted as itself,
    /// every injection among them. Which element a term the run holds there is, a term no
    /// pattern matches as written, is decided per term where the run meets it ([`CoverageTerms`],
    /// k-rust-a8's ruling 2 of 2026-12-05), not here.
    fn of_generators(
        &self,
        cover: Cover,
        path: &[(&'m Symbol, usize)],
        (_, _, generators, _): &Confinement<'_>,
    ) -> Coverage {
        if generators.is_empty() {
            return Coverage::Uncovered;
        }
        let mut parts = Vec::new();
        for generator in generators {
            let coverage = self.of_generator(cover, path, generator);
            if coverage == Coverage::Uncovered {
                // Uncovered whatever the rest is: the others are not read.
                return Coverage::Uncovered;
            }
            parts.push(coverage);
        }
        Coverage::all(parts)
    }

    /// Whether the covering patterns of `cover` match every form of `generator` at `path`: it is
    /// written there applied to variables, or written there with one argument `i` not a
    /// variable, and the patterns match every element of that argument's sort at `g`'s argument
    /// `i` below it ([`Self::of_sort`]: `f(z())`, `f(s(z()))`, `f(s(s(X)))` cover every form at
    /// f's argument; an injection `inj{S', S}`'s forms are those of the elements of `S'`).
    fn of_generator(
        &self,
        cover: Cover,
        path: &[(&'m Symbol, usize)],
        generator: &(&str, Vec<Sort>),
    ) -> Coverage {
        let (name, parameters) = generator;
        let is = |symbol: &Symbol| {
            symbol.name == *name
                && symbol.sort_parameters.len() == parameters.len()
                && symbol
                    .sort_parameters
                    .iter()
                    .zip(parameters)
                    .all(|(written, sort)| sort_instance_of(written, sort))
        };
        let key = (cover, path.to_vec());
        if self
            .heads
            .get(&key)
            .is_some_and(|ended| ended.iter().any(|symbol| is(symbol)))
        {
            return Coverage::Covered { by_default: false };
        }
        let passed: Vec<(&Symbol, usize)> = self
            .children
            .get(&key)
            .into_iter()
            .flatten()
            .copied()
            .filter(|(symbol, _)| is(symbol))
            .collect();
        Coverage::any(passed.into_iter().map(|(symbol, position)| {
            let mut below = path.to_vec();
            below.push((symbol, position));
            match self.argument_sort(generator, position) {
                Some(sort) => self.of_sort(cover, &below, &sort),
                None => Coverage::Uncovered,
            }
        }))
    }

    /// The sort of `generator`'s argument `position`: an injection's source sort, or the
    /// declared argument sort at the generator's instance.
    fn argument_sort(
        &self,
        (name, parameters): &(&str, Vec<Sort>),
        position: usize,
    ) -> Option<Sort> {
        if self.injections.contains(name) {
            return (position == 0)
                .then(|| parameters.first().cloned())
                .flatten();
        }
        let argument = self.declarations.get(name)?.argument_sorts.get(position)?;
        let binding: BTreeMap<&str, &Sort> = self
            .parameters
            .get(name)
            .into_iter()
            .flat_map(|declared| declared.iter().zip(parameters))
            .filter_map(|(declared, sort)| match declared {
                Sort::Variable(variable) => Some((variable.as_str(), sort)),
                Sort::Application { .. } => None,
            })
            .collect();
        Some(substituted_sort(argument, &binding))
    }
}

impl Cover {
    fn name(self) -> &'static str {
        match self {
            Self::Equations => "the equation axioms' argument patterns",
            Self::RuleLeftSides => "the rewrite axioms' left sides",
        }
    }
}

/// A no-junk sentence beside a symbol whose application no evaluation computes, where written
/// patterns cover every generator of its sort at one argument position
/// ([`UndecidedForm::NoJunkCoverage`]), one sentence per no-junk sentence and symbol, naming the
/// first cover, none decided false.
///
/// The no-junk sentence is a written axiom of the theory (no erratum's ruling leaves it out)
/// carrying `constructor{}()`, `\or{D}(g1, .., gn, \bottom{D}())` ([`no_junk_heads`], the
/// generators with their sort parameters); or, at a sort `D` with no written no-junk sentence, the
/// no junk kk:t396-ctor-attribute-alone's default reading constructors-unless-equated states at
/// `D` over its full generator set ([`default_no_junks`]: every `constructor{}()` symbol at `D`,
/// and the injections from the sorts below; c5222, KCore 2026-12-05: there the run's final is the
/// same wrong value). Where a no-junk sentence is written at `D`, it alone confines `D`, its
/// listed generators included (k-rust-a8's ruling (B)). The
/// symbol `h` is declared at `D` with no sort parameter, is no generator, not hooked, no anywhere,
/// alias or macro symbol (each rewritten or expanded at its application), no symbol heading a
/// pattern of the cover (matched as written there), and is no function symbol, or
/// one that heads no equation axiom ([`equation_axioms`]): nothing the run applies computes its
/// application to a generator's form, so the run leaves it as written. The cover: at one position
/// of [`Cover`]'s patterns of one kind, those patterns match every form of every generator `gi`
/// ([`covered_forms`], [`CoverageSorts`]: heads alone are no cover, a pattern's conditions are
/// set aside, and a variable written there is no generator's form and covers none).
///
/// Why it bears on the answer. The sentence holds only where every element of `D` is a
/// generator's (introduction-to-matching-logic.tex:732-741), so `h`'s application, whatever it
/// denotes, denotes elements of the generators' forms, and an application of a symbol to it is
/// the union of its applications to them. Where equations cover every form, that union is what
/// the equations state at each form (an empty set where each states `\bottom`); where rule left
/// sides cover every form, the configuration is an instance of some rule's. The run matches the
/// patterns as written: against `h`'s application a generator's pattern is neither matched nor
/// refuted, so it leaves the function's application unevaluated, or the configuration with no
/// rule applied, and reads the no-junk sentence nowhere. Its answer is then given as if `h`'s
/// application could be junk, which the sentence denies: a final the equations empty, or a final
/// a rule steps from (KCore, 2026-12-05, lane NJCOV: no reading of the run's points yields
/// it). krust does not decide the union, so every answer that presumes a model refuses, in both
/// modes, whatever the run applies: an application of `h` may reach the covered position by any
/// rule's right side or substitution, or by the start. The application of a symbol the run may
/// compute (a function with equations, a hooked symbol, one rewritten or expanded at its
/// application) that the run leaves unevaluated at the covered position is the same hazard, which
/// this static form does not count (it would count nearly every kompiled function at a no-junk
/// sort): each such symbol is returned in a [`CoverageWatch`] per confinement, found only where
/// the run meets it there (k-rust-a8, NJCOV-2 (1)).
///
/// A written no-junk sentence's coverage is [`UndecidedForm::NoJunkCoverage`]; t396's default
/// reading's, at a sort with none written, is [`UndecidedForm::NoJunkCoverageByConstructors`],
/// resting on that reading.
fn no_junk_coverage_sentences(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
    shared: &SharedText<'_>,
) -> (Vec<Found>, Vec<CoverageWatch>) {
    let equations = &shared.equations;
    let mut heads: BTreeMap<(Cover, CoverPath<'_>), BTreeSet<&Symbol>> = BTreeMap::new();
    for equation in equations.values().flatten() {
        let mut conjuncts = vec![equation.premise];
        let mut members: Vec<(&Pattern, &Pattern)> = Vec::new();
        while let Some(conjunct) = conjuncts.pop() {
            match conjunct {
                Pattern::And { arguments, .. } => conjuncts.extend(arguments),
                Pattern::In { left, right, .. } => {
                    members.push((left.as_ref(), right.as_ref()));
                }
                // A condition, set aside ([`Cover::Equations`]).
                _ => {}
            }
        }
        // Each argument as the premise puts it: a variable's first membership pattern, if it has
        // one. Several memberships put the argument in their meet, which the first contains, so
        // reading the first counts more covers, never fewer.
        let arguments = equation
            .arguments
            .iter()
            .map(|argument| {
                members
                    .iter()
                    .find(|(member, _)| {
                        matches!(member, Pattern::Variable(_)) && *member == argument
                    })
                    .map_or(argument, |(_, pattern)| *pattern)
            })
            .collect();
        covered_forms(&mut heads, Cover::Equations, equation.head, arguments);
    }
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            let mut work = vec![pattern.as_ref()];
            while let Some(node) = work.pop() {
                if let Pattern::Rewrites { left, .. } = node {
                    let mut conjuncts = vec![left.as_ref()];
                    while let Some(conjunct) = conjuncts.pop() {
                        match conjunct {
                            Pattern::And { arguments, .. } => conjuncts.extend(arguments),
                            Pattern::Application { symbol, arguments } => covered_forms(
                                &mut heads,
                                Cover::RuleLeftSides,
                                symbol,
                                arguments.iter().collect(),
                            ),
                            // A condition, set aside ([`Cover::RuleLeftSides`]).
                            _ => {}
                        }
                    }
                } else {
                    work.extend(k_rust_kore::kore::walk::children(node));
                }
            }
        }
    }
    // The confinements: what states the no junk, its sort, and its generators (name and sort
    // parameters). First the written no-junk sentences.
    let mut confinements: Vec<Confinement<'_>> = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if errata::matching_in(errata_declarations, sentence).is_some() {
                continue;
            }
            let Some((sort, generators)) = no_junk_heads(pattern, attributes) else {
                continue;
            };
            confinements.push((
                format!(
                    "the no-junk axiom {} of the module {}",
                    Printer::compact().print_pattern(pattern),
                    module.name
                ),
                sort,
                generators
                    .iter()
                    .map(|generator| (generator.name.as_str(), generator.sort_parameters.clone()))
                    .collect(),
                UndecidedForm::NoJunkCoverage,
            ));
        }
    }
    // Then the no junk kk:t396-ctor-attribute-alone's default reading constructors-unless-equated
    // states, only at a sort with no written no-junk sentence (k-rust-a8's ruling (B), as
    // AUDIT396-4 reads it: t396 bears only where no written sentence decides the fact, t816 (3);
    // a written one is the confinement on its own, its listed generators included). Its
    // generators are the full set KCore settled for the reading ([`default_no_junks`]): every
    // symbol of the sort carrying `constructor{}()`, equation-heading and sort-parametric ones
    // included, every overload member of the sort carrying neither `function{}()` nor
    // `hook{}(..)` (t396 [ruling.kore], members bullet; [`no_base::generator_member`]), and each
    // injection `inj{S', S}` from a sort below along the written subsorts. A sort with domain
    // values is given up there. A sort-parametric constructor is read per
    // instance below ([`generator_instances`]); where the text declares several
    // `sortInjection{}()` symbols each is listed and counted as itself, and a term the run holds
    // headed by one the patterns do not write, beside one they write, is not decided
    // ([`CoverageTerms`], kk:t841-several-sort-injections (3)).
    let written: Vec<Sort> = confinements
        .iter()
        .map(|(_, sort, _, _)| (*sort).clone())
        .collect();
    let injections: Vec<&str> = declarations
        .iter()
        .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
        .map(|(&name, _)| name)
        .collect();
    for default in &shared.defaults {
        if written.contains(&default.sort) {
            continue;
        }
        // The constructors, then the overload members that carry no `constructor{}()`.
        let (names, members): (Vec<&str>, Vec<&str>) = default
            .constructors
            .iter()
            .map(|symbol| symbol.name.as_str())
            .partition(|name| {
                declarations
                    .get(name)
                    .is_none_or(|declared| has_attribute(declared.attributes, "constructor"))
            });
        let names = if members.is_empty() {
            names.join(", ")
        } else {
            format!(
                "{} and the overload members {}",
                names.join(", "),
                members.join(", ")
            )
        };
        let sort = declarations
            .values()
            .map(|declared| declared.result_sort)
            .find(|sort| **sort == default.sort);
        let Some(sort) = sort else {
            continue;
        };
        let mut generators: Vec<(&str, Vec<Sort>)> = default
            .constructors
            .iter()
            .map(|symbol| (symbol.name.as_str(), symbol.sort_parameters.clone()))
            .collect();
        for source in &default.sources {
            for injection in &injections {
                generators.push((injection, vec![source.clone(), default.sort.clone()]));
            }
        }
        // A constructor of variable result sort, at its instance here (VARCTOR, t396 (14) per
        // instance): its result variable is `sort`, any other sort parameter read per instance
        // below. Were one missed, the cover would read fewer generators and refuse more, never
        // less.
        let mut instances = Vec::new();
        for constructor in &default.uncounted {
            let Some(Sort::Variable(variable)) = declarations
                .get(constructor.name.as_str())
                .map(|declared| declared.result_sort)
            else {
                continue;
            };
            let binding = BTreeMap::from([(variable.as_str(), &default.sort)]);
            let parameters: Vec<Sort> = constructor
                .sort_parameters
                .iter()
                .map(|parameter| substituted_sort(parameter, &binding))
                .collect();
            instances.push(format!(
                "{}{{{}}}",
                constructor.name,
                parameters
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
            generators.push((constructor.name.as_str(), parameters));
        }
        let names = if instances.is_empty() {
            names
        } else {
            format!(
                "{names}{}the instances {} of constructors of variable result sort",
                if names.is_empty() { "" } else { " and " },
                instances.join(", ")
            )
        };
        confinements.push((
            format!(
                "the no junk kk:t396-ctor-attribute-alone's default reading \
                 constructors-unless-equated states at {sort} by its constructors {names}{}",
                if default.sources.is_empty() {
                    String::new()
                } else {
                    format!(
                        " and the injections from {}",
                        default
                            .sources
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
            ),
            sort,
            generators,
            UndecidedForm::NoJunkCoverageByConstructors,
        ));
    }
    // Each generator per instance (kk:t396-ctor-attribute-alone (14), k-rust-a8's ruling of
    // 2026-12-05), over the sorts declared with no sort parameter.
    let declared = || modules.iter().flat_map(|module| &module.sentences);
    let closed: Vec<Sort> = declared()
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name, parameters, ..
            } if parameters.is_empty() => Some(Sort::Application {
                name: name.clone(),
                arguments: Vec::new(),
            }),
            _ => None,
        })
        .collect();
    for (_, _, generators, _) in &mut confinements {
        *generators = std::mem::take(generators)
            .into_iter()
            .flat_map(|generator| generator_instances(generator, &injections, &closed))
            .collect();
    }
    let parameters: BTreeMap<&str, &[Sort]> = declared()
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration { symbol, .. } => {
                Some((symbol.name.as_str(), symbol.sort_parameters.as_slice()))
            }
            _ => None,
        })
        .collect();
    // The sorts whose generators no confinement counts: built by a constructor, yet confined by
    // none (a sort with domain values, [`default_no_junks`]); every sort where a constructor's
    // result sort is a sort variable.
    let mut every_uncounted = false;
    let mut uncounted: BTreeSet<Sort> = BTreeSet::new();
    for sentence in declared() {
        if let Sentence::SymbolDeclaration {
            result_sort,
            attributes,
            ..
        } = sentence
            && has_attribute(attributes, "constructor")
            && !has_attribute(attributes, "sortInjection")
        {
            if matches!(result_sort, Sort::Variable(_)) {
                every_uncounted = true;
            } else if confinements
                .iter()
                .all(|(_, confined, _, _)| *confined != result_sort)
            {
                uncounted.insert(result_sort.clone());
            }
        }
    }
    // Every position a covering pattern passes through or ends at.
    let children = cover_children(&heads);
    let paths: Vec<(Cover, &[(&Symbol, usize)])> = heads
        .keys()
        .flat_map(|(cover, path)| (1..=path.len()).map(move |end| (*cover, &path[..end])))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut confinements_by_sort: BTreeMap<&Sort, Vec<usize>> = BTreeMap::new();
    for (idx, (_, sort, _, _)) in confinements.iter().enumerate() {
        confinements_by_sort.entry(*sort).or_default().push(idx);
    }
    let coverage = CoverageSorts {
        heads: &heads,
        children: &children,
        confinements: &confinements,
        confinements_by_sort: &confinements_by_sort,
        injections: &injections,
        declarations,
        parameters: &parameters,
        uncounted: &uncounted,
        every_uncounted,
    };
    let mut found = Vec::new();
    let mut watches = Vec::new();
    let mut terms = CoverageTerms::default();
    let mut owned_paths: Vec<TermPosition> = Vec::with_capacity(paths.len());
    let mut paths_by_written_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut paths_by_sort: BTreeMap<Sort, Vec<usize>> = BTreeMap::new();
    for (idx, &(cover, path)) in paths.iter().enumerate() {
        let key = owned_cover_path(cover, path);
        if let Some(sort) = path.last().and_then(|(context, position)| {
            coverage.argument_sort(
                &(context.name.as_str(), context.sort_parameters.clone()),
                *position,
            )
        }) {
            paths_by_sort.entry(sort.clone()).or_default().push(idx);
            terms.sorts.insert(key.clone(), sort);
        }
        let written: BTreeSet<Symbol> = written_at(&heads, &children, cover, path)
            .cloned()
            .collect();
        let mut seen_names: BTreeSet<&str> = BTreeSet::new();
        for sym in &written {
            if seen_names.insert(sym.name.as_str()) {
                paths_by_written_name
                    .entry(sym.name.clone())
                    .or_default()
                    .push(idx);
            }
        }
        terms.written.insert(key.clone(), written);
        if let Some(ended) = heads.get(&(cover, path.to_vec())) {
            terms.ended.insert(
                key.clone(),
                ended.iter().map(|symbol| (*symbol).clone()).collect(),
            );
        }
        owned_paths.push(key);
    }
    for ((cover, path), ended) in &heads {
        if path.is_empty() {
            terms
                .whole
                .extend(ended.iter().map(|symbol| (cover.name(), (*symbol).clone())));
        }
    }
    for confinement in &confinements {
        // The positions covered (resting on t396's default no junk below, or not), and those
        // whose coverage is not decided (k-rust-a8, 2026-12-05: never answered unchecked), each
        // with what is not decided, resting on t396's default below or not (lane STRICTREST:
        // a question only that reading opens takes its form, and its strict stop).
        let mut covered = Vec::new();
        let mut by_default = Vec::new();
        let mut undecided = Vec::new();
        let mut undecided_by_default = Vec::new();
        let mut term_forms = BTreeMap::new();
        let undecided_form = if confinement.3 == UndecidedForm::NoJunkCoverage {
            UndecidedForm::NoJunkCoverageUndecided
        } else {
            confinement.3
        };
        // Pre-populate all paths of `confinement.1`'s sort with the default `Uncovered` form,
        // then only evaluate `of_generators` at paths that write the first generator's name
        // (any path lacking `confinement.2[0].0` is guaranteed `Coverage::Uncovered`).
        if let Some(sort_indices) = paths_by_sort.get(confinement.1) {
            for &idx in sort_indices {
                term_forms.insert(owned_paths[idx].clone(), (undecided_form, false));
            }
        }
        if let Some((first_gen, _)) = confinement.2.first()
            && let Some(candidate_indices) = paths_by_written_name.get(*first_gen)
        {
            for &idx in candidate_indices {
                let (cover, path) = paths[idx];
                let term_form = match coverage.of_generators(cover, path, confinement) {
                    Coverage::Covered { by_default: false } => {
                        covered.push((cover, path));
                        (confinement.3, true)
                    }
                    Coverage::Covered { by_default: true } => {
                        by_default.push((cover, path));
                        (UndecidedForm::NoJunkCoverageByConstructors, true)
                    }
                    Coverage::Undecided {
                        open,
                        by_default: false,
                    } => {
                        undecided.push(((cover, path), open));
                        (undecided_form, false)
                    }
                    Coverage::Undecided {
                        open,
                        by_default: true,
                    } => {
                        undecided_by_default.push(((cover, path), open));
                        (UndecidedForm::NoJunkCoverageByConstructors, false)
                    }
                    Coverage::Uncovered => (undecided_form, false),
                };
                if terms.sorts.get(&owned_paths[idx]) == Some(confinement.1) {
                    term_forms.insert(owned_paths[idx].clone(), term_form);
                }
            }
        }
        terms.confinements.push(TermConfinement {
            description: confinement.0.clone(),
            sort: confinement.1.clone(),
            generators: confinement
                .2
                .iter()
                .map(|(name, parameters)| ((*name).to_owned(), parameters.clone()))
                .collect(),
            forms: term_forms,
        });
        let (confinement, sort, generators, form) = confinement;
        let mut met: BTreeSet<String> = BTreeSet::new();
        let groups = [
            (covered, *form, confinement.clone(), "cover every generator"),
            (
                by_default,
                UndecidedForm::NoJunkCoverageByConstructors,
                if *form == UndecidedForm::NoJunkCoverageByConstructors {
                    confinement.clone()
                } else {
                    format!(
                        "{confinement}, whose cover rests on kk:t396-ctor-attribute-alone's \
                         default no junk at an argument's sort"
                    )
                },
                "cover every generator",
            ),
            (
                undecided.iter().map(|(at, _)| *at).collect(),
                undecided_form,
                undecided.first().map_or_else(String::new, |(_, open)| {
                    format!("{confinement}, where the patterns' coverage of {open} is not decided")
                }),
                "cover every generator krust counts",
            ),
            (
                undecided_by_default.iter().map(|(at, _)| *at).collect(),
                UndecidedForm::NoJunkCoverageByConstructors,
                undecided_by_default
                    .first()
                    .map_or_else(String::new, |(_, open)| {
                        format!(
                            "{confinement}, where the patterns' coverage of {open} is not \
                             decided, a question resting on kk:t396-ctor-attribute-alone's \
                             default no junk"
                        )
                    }),
                "cover every generator krust counts",
            ),
        ];
        for (covers, form, confinement, extent) in &groups {
            covered_symbols(
                &CoveredGroup {
                    heads: &heads,
                    children: &children,
                    covers,
                    form: *form,
                    confinement,
                    extent,
                    sort,
                    generators,
                },
                declarations,
                equations,
                &mut met,
                &mut found,
                &mut watches,
            );
        }
    }
    if !terms.confinements.is_empty() && !terms.written.is_empty() {
        terms.injections = injections.iter().map(|name| (*name).to_owned()).collect();
        terms.build_index();
        watches.push(CoverageWatch {
            form: UndecidedForm::NoJunkCoverage,
            confinement: String::new(),
            covers: Vec::new(),
            symbols: BTreeSet::new(),
            terms: Some(std::sync::Arc::new(terms)),
            overload: None,
        });
    }
    (found, watches)
}

/// A position of [`CoverageTerms`]: the patterns' kind ([`Cover::name`]) and the path from the
/// covering pattern's head down.
type TermPosition = (&'static str, Vec<(Symbol, usize)>);

/// `path` of `cover`'s patterns, owned ([`TermPosition`]).
fn owned_cover_path(cover: Cover, path: &[(&Symbol, usize)]) -> TermPosition {
    (
        cover.name(),
        path.iter()
            .map(|(context, position)| ((*context).clone(), *position))
            .collect(),
    )
}

/// A confinement as [`CoverageTerms`] reads it: what states it, its sort, its generators (per
/// instance), and at each position of its sort the form a term found there takes: the
/// confinement's own where the patterns cover every generator there, t396's default form where
/// that cover rests on t396's default no junk below (k-rust-a8's ruling 4 of 2026-12-05), else
/// [`UndecidedForm::NoJunkCoverageUndecided`] under a written no junk and t396's default form
/// under that reading (k-rust-a8's ruling 2 of 2026-12-05).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TermConfinement {
    pub description: String,
    pub sort: Sort,
    pub generators: Vec<(String, Vec<Sort>)>,
    /// With each form, whether the patterns cover every generator at the position.
    pub forms: BTreeMap<TermPosition, (UndecidedForm, bool)>,
}

impl TermConfinement {
    /// Whether `symbol` is one of the generators (an instance of one).
    fn generates(&self, symbol: &Symbol) -> bool {
        self.generators.iter().any(|(name, parameters)| {
            *name == symbol.name
                && parameters.len() == symbol.sort_parameters.len()
                && parameters
                    .iter()
                    .zip(&symbol.sort_parameters)
                    .all(|(generator, met)| sort_instance_of(generator, met))
        })
    }
}

/// The no-junk coverage of the terms a run holds (k-rust-a8's rulings 2 and 3 of 2026-12-05,
/// NJCOV-2e): at a position where a covering pattern ([`Cover`]) writes a generator of a
/// confinement of the position's sort, the term the run holds there is decided covered where
/// some pattern matches it as written: a pattern written there with the term's head applied to
/// variables, or one passing through the head at an argument where the term's argument is
/// decided covered in its own carrier (ruling 3). A term whose head is a generator no pattern
/// writes there is decided unmatched, its element a form of that generator; the run's own match
/// reads it. Every other term is not decided: its head is no generator of the confinement (a
/// symbol no equation computes, a function the run left unevaluated, an injection the no junk
/// does not list), so the no junk makes its element a generator's form, which a pattern written
/// there may match in some model and not in another; or it is an injection the patterns do not
/// write beside another injection they write at the same sorts, whose elements may be one
/// another's (kk:t841-several-sort-injections (3): no sentence relates two `sortInjection{}()`
/// symbols). The run matched neither, so its answer there holds in some models and not in every
/// one: refused with the form of the confinement at that position ([`TermConfinement`]). Where
/// the patterns there cover only some generators, only an injection is read: the run's own match
/// of any other head against a generator's pattern is undecided, and it takes each outcome (a
/// rule applied and not), while it holds an injection apart from the other generators' forms.
///
/// A variable is matched by the run's own unification, which decides each pattern as a
/// constraint of the state's, so it is not read here; nor is a domain value or a string, whose
/// match the run decides.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CoverageTerms {
    /// At each position, its sort, the symbols the patterns write there (ended or passed
    /// through), and those written applied to variables there.
    sorts: BTreeMap<TermPosition, Sort>,
    written: BTreeMap<TermPosition, BTreeSet<Symbol>>,
    ended: BTreeMap<TermPosition, BTreeSet<Symbol>>,
    /// The heads of patterns that write every argument as a variable: their applications match.
    whole: BTreeSet<(&'static str, Symbol)>,
    confinements: Vec<TermConfinement>,
    /// The symbols declared `sortInjection{}()`.
    injections: BTreeSet<String>,
    /// Precomputed runtime indexes for O(1) per-node lookup in `met_in` / `at`.
    root_entries: BTreeMap<String, BTreeMap<&'static str, BTreeMap<usize, BTreeSet<Symbol>>>>,
    whole_by_key: BTreeMap<(&'static str, String), Vec<Symbol>>,
    children_of: BTreeMap<TermPosition, Vec<(Symbol, usize)>>,
}

/// How a term at a position stands against the covering patterns ([`CoverageTerms::at`]).
enum TermMatch {
    Matched,
    Unmatched,
    Undecided(UndecidedSentence),
}

/// Whether `written`, a symbol a pattern writes, has `met` among its instances.
fn symbol_instance(written: &Symbol, met: &Symbol) -> bool {
    written.name == met.name
        && written.sort_parameters.len() == met.sort_parameters.len()
        && written
            .sort_parameters
            .iter()
            .zip(&met.sort_parameters)
            .all(|(written, met)| sort_instance_of(written, met))
}

impl CoverageTerms {
    fn build_index(&mut self) {
        self.root_entries.clear();
        self.whole_by_key.clear();
        self.children_of.clear();
        for (kind, path) in self.written.keys() {
            if let Some((head, pos)) = path.first() {
                self.root_entries
                    .entry(head.name.clone())
                    .or_default()
                    .entry(*kind)
                    .or_default()
                    .entry(*pos)
                    .or_default()
                    .insert(head.clone());
            }
            if path.len() >= 2 {
                let parent = (*kind, path[..path.len() - 1].to_vec());
                let step = path[path.len() - 1].clone();
                self.children_of.entry(parent).or_default().push(step);
            }
        }
        for (kind, head) in &self.whole {
            self.whole_by_key
                .entry((*kind, head.name.clone()))
                .or_default()
                .push(head.clone());
        }
    }

    /// The sentence found where one of `states` holds, at a position some covering pattern
    /// writes from a head the state applies, a term no pattern there is decided to match or not
    /// ([`Self`]); `None` elsewhere. The connectives of a state are passed through.
    fn met_in<'p>(
        &self,
        states: impl IntoIterator<Item = &'p Pattern>,
    ) -> Option<UndecidedSentence> {
        let mut work: Vec<&Pattern> = states.into_iter().collect();
        while let Some(node) = work.pop() {
            work.extend(k_rust_kore::kore::walk::children(node));
            let Pattern::Application { symbol, arguments } = node else {
                continue;
            };
            let Some(by_kind) = self.root_entries.get(symbol.name.as_str()) else {
                continue;
            };
            for (&kind, by_pos) in by_kind {
                if self
                    .whole_by_key
                    .get(&(kind, symbol.name.clone()))
                    .is_some_and(|heads| heads.iter().any(|head| symbol_instance(head, symbol)))
                {
                    continue;
                }
                let mut undecided = None;
                let mut matched = false;
                for (&position, heads) in by_pos {
                    let Some(argument) = arguments.get(position) else {
                        continue;
                    };
                    for head in heads {
                        if !symbol_instance(head, symbol) {
                            continue;
                        }
                        match self.at(argument, kind, &[(head.clone(), position)]) {
                            TermMatch::Matched => matched = true,
                            TermMatch::Undecided(found) => {
                                undecided.get_or_insert(found);
                            }
                            TermMatch::Unmatched => {}
                        }
                    }
                }
                if !matched && let Some(found) = undecided {
                    return Some(found);
                }
            }
        }
        None
    }

    /// How `term` at `path` of `kind`'s patterns stands against them ([`Self`]).
    fn at(&self, term: &Pattern, kind: &'static str, path: &[(Symbol, usize)]) -> TermMatch {
        let key = (kind, path.to_vec());
        let Pattern::Application { symbol, arguments } = term else {
            return match term {
                Pattern::Variable(_) | Pattern::String(_) => TermMatch::Unmatched,
                _ => {
                    let mut matched = TermMatch::Unmatched;
                    for child in k_rust_kore::kore::walk::children(term) {
                        match self.at(child, kind, path) {
                            found @ TermMatch::Undecided(_) => return found,
                            TermMatch::Matched => matched = TermMatch::Matched,
                            TermMatch::Unmatched => {}
                        }
                    }
                    matched
                }
            };
        };
        if self
            .ended
            .get(&key)
            .is_some_and(|ended| ended.iter().any(|written| symbol_instance(written, symbol)))
        {
            return TermMatch::Matched;
        }
        // Through a pattern passing through the head at an argument (ruling 3).
        let mut passed = TermMatch::Unmatched;
        if let Some(children) = self.children_of.get(&key) {
            for (head, position) in children {
                if !symbol_instance(head, symbol) {
                    continue;
                }
                let Some(argument) = arguments.get(*position) else {
                    continue;
                };
                let mut longer = path.to_vec();
                longer.push((head.clone(), *position));
                match self.at(argument, kind, &longer) {
                    TermMatch::Matched => return TermMatch::Matched,
                    found @ TermMatch::Undecided(_) => {
                        if matches!(passed, TermMatch::Unmatched) {
                            passed = found;
                        }
                    }
                    TermMatch::Unmatched => {}
                }
            }
        }
        let written = self.written.get(&key);
        let written_here = |symbol: &Symbol| {
            written.is_some_and(|written| written.iter().any(|w| symbol_instance(w, symbol)))
        };
        if let Some(sort) = self.sorts.get(&key) {
            for confinement in &self.confinements {
                if confinement.sort != *sort
                    || !written.is_some_and(|written| {
                        written.iter().any(|written| confinement.generates(written))
                    })
                {
                    continue;
                }
                let injection = self.injections.contains(&symbol.name);
                let beside = injection
                    && !written_here(symbol)
                    && written.is_some_and(|written| {
                        written.iter().any(|other| {
                            other.name != symbol.name
                                && self.injections.contains(&other.name)
                                && other.sort_parameters.len() == symbol.sort_parameters.len()
                                && other
                                    .sort_parameters
                                    .iter()
                                    .zip(&symbol.sort_parameters)
                                    .all(|(other, met)| sort_instance_of(other, met))
                        })
                    });
                if confinement.generates(symbol) && !beside {
                    continue;
                }
                let Some((form, covered)) = confinement.forms.get(&key) else {
                    continue;
                };
                // Where the patterns cover only some generators, a term whose head is no
                // injection is one the run's own match leaves undecided against a generator's
                // pattern, and it takes each outcome there; an injection it holds apart from
                // the other generators' forms, which the no junk (or kk:t841's point (3)) leaves
                // open.
                if !covered && !injection {
                    continue;
                }
                let position = path
                    .iter()
                    .rev()
                    .map(|(context, position)| {
                        format!("the argument {position} of {}", context.name)
                    })
                    .collect::<Vec<_>>()
                    .join(" within ");
                let sentence = if *covered && !beside {
                    // The sentence [`CoverageWatch::met_in`] finds of a watched symbol, so the
                    // two find one sentence.
                    format!(
                        "{}, beside {}, whose application the run reached unevaluated at \
                         {position}, where {kind} cover every generator",
                        confinement.description, symbol.name
                    )
                } else {
                    let why = if beside {
                        "an injection no pattern there writes, beside one a pattern writes at \
                         the same sorts, whose elements may be its own"
                    } else {
                        "no generator of it, whose element the no junk makes a generator's \
                         form, which a pattern there may match"
                    };
                    format!(
                        "{}, beside {}, {why}: the run reached it at {position}, where {kind} \
                         write a generator, matched by neither",
                        confinement.description, symbol.name
                    )
                };
                return TermMatch::Undecided(UndecidedSentence {
                    form: *form,
                    sentence,
                });
            }
        }
        passed
    }
}

/// The positions of one confinement whose coverage is one kind ([`no_junk_coverage_sentences`]):
/// covered, or not decided; the form and description a sentence found there carries, and how far
/// the patterns cover.
struct CoveredGroup<'c, 'm> {
    heads: &'c BTreeMap<(Cover, CoverPath<'m>), BTreeSet<&'m Symbol>>,
    children: &'c BTreeMap<(Cover, CoverPath<'m>), BTreeSet<(&'m Symbol, usize)>>,
    covers: &'c [(Cover, &'c [(&'m Symbol, usize)])],
    form: UndecidedForm,
    confinement: &'c str,
    extent: &'c str,
    sort: &'c Sort,
    generators: &'c [(&'m str, Vec<Sort>)],
}

/// The sentences found at `group`'s positions ([`no_junk_coverage_sentences`]): one per symbol at
/// the confined sort the run leaves as written, not met at an earlier group (`met`), and the
/// symbols the run may compute, watched ([`CoverageWatch`]).
fn covered_symbols(
    group: &CoveredGroup<'_, '_>,
    declarations: &BTreeMap<&str, Declared<'_>>,
    equations: &BTreeMap<&str, Vec<EquationAxiom<'_>>>,
    met: &mut BTreeSet<String>,
    found: &mut Vec<Found>,
    watches: &mut Vec<CoverageWatch>,
) {
    let CoveredGroup {
        heads,
        children,
        covers,
        form,
        confinement,
        extent,
        sort,
        generators,
    } = group;
    if covers.is_empty() {
        return;
    }
    {
        // The symbols at `D` the run may compute, watched where it meets them ([`CoverageWatch`]).
        let mut watched = BTreeSet::new();
        for (&name, declared) in declarations {
            if declared.result_sort != *sort
                || declared.parametric
                || generators.iter().any(|(generator, _)| *generator == name)
                || met.contains(name)
            {
                continue;
            }
            if declared.hooked
                || ["anywhere", "alias", "alias'Kywd'", "macro", "macro-rec"]
                    .iter()
                    .any(|key| has_attribute(declared.attributes, key))
                || (has_attribute(declared.attributes, "function") && equations.contains_key(name))
            {
                watched.insert(name.to_owned());
                continue;
            }
            // A cover where a pattern is headed by the symbol itself is matched as written at its
            // application: the run applies that pattern's equation or rule there, and whether
            // another applies too is an overlap ([`UndecidedForm::EquationArgumentEquated`]'s
            // question), not a value the run leaves open.
            let Some((cover, path)) = covers.iter().find(|(cover, path)| {
                !written_at(heads, children, *cover, path).any(|head| head.name == name)
            }) else {
                continue;
            };
            let position = path
                .iter()
                .rev()
                .map(|(context, position)| format!("the argument {position} of {}", context.name))
                .collect::<Vec<_>>()
                .join(" within ");
            met.insert(name.to_owned());
            found.push((
                UndecidedSentence {
                    form: *form,
                    sentence: format!(
                        "{confinement}, beside {name}, whose application no equation computes, \
                         where {} {extent} at {position}",
                        cover.name(),
                    ),
                },
                None,
            ));
        }
        if !watched.is_empty() {
            watches.push(CoverageWatch {
                form: *form,
                confinement: (*confinement).to_owned(),
                covers: covers
                    .iter()
                    .map(|(cover, path)| {
                        (
                            cover.name(),
                            path.iter()
                                .map(|(context, position)| ((*context).clone(), *position))
                                .collect(),
                            written_at(heads, children, *cover, path)
                                .map(|head| head.name.clone())
                                .collect(),
                        )
                    })
                    .collect(),
                symbols: watched,
                terms: None,
                overload: None,
            });
        }
    }
}

/// The equation axioms that are not left-linear beside a sibling of the same number they are not
/// separated from ([`UndecidedForm::EquationNonLeftLinear`]), one sentence per axiom, naming the
/// first such sibling; none decided false.
///
/// The axioms are [`equation_axioms`]' (no simplification, no erratum), and the sibling is
/// [`equated_argument_sentences`]' (the same number, or a number not read: of different numbers
/// the greater is restricted to where the smaller does not apply, kk:t12-eq-priority-owise
/// [ruling.kore], so the two never both state a value). An axiom's pattern at the position of an
/// argument is the right side of each membership `\in(Xi, Pi)` among the conjuncts (`\and`,
/// nested) of its premise that binds that argument, a variable `Xi`, where kompile writes one, and
/// the argument itself otherwise. The axiom is not left-linear where an element variable occurs
/// twice among its patterns at all positions: kompile's `f(X0, X1)` with `\in(X0, X)` and
/// `\in(X1, X)`, or a written `f(X, X)`. A requires is no pattern and repeats nothing.
///
/// The axiom and each such sibling are unified syntactically over the free constructors, named
/// apart ([`Separators::meeting`], k-rust-a8's ruling of 2026-12-05, KLOPREF-2). The first
/// sibling that is neither separated from it nor shown to state its value wherever both apply
/// is named: a sibling met where the two state one term (`B xorBool B = false` beside
/// `false xorBool B = B`, which meet at `B = false` and state `false` there) is no such sibling.
/// A unification that fails by the occurs check alone (Klop's `X = g(X)`) is undecided: a text
/// may give such an element (`k() = g(k())`), so it refuses until a check decides that unifier
/// unsolvable in every model.
fn non_left_linear_sentences<'m>(shared: &SharedText<'m>) -> Vec<Found> {
    let axioms = &shared.equations;
    let separators = &shared.separators;
    // The patterns at each argument position.
    let positions = |equation: &EquationAxiom<'m>| -> Vec<Vec<&'m Pattern>> {
        let mut memberships: Vec<(&Pattern, &Pattern)> = Vec::new();
        let mut conjuncts = vec![equation.premise];
        while let Some(conjunct) = conjuncts.pop() {
            match conjunct {
                Pattern::And { arguments, .. } => conjuncts.extend(arguments),
                Pattern::In { left, right, .. } => {
                    memberships.push((left.as_ref(), right.as_ref()));
                }
                _ => {}
            }
        }
        equation
            .arguments
            .iter()
            .map(|argument| {
                let bound: Vec<&Pattern> = match argument {
                    Pattern::Variable(variable) => memberships
                        .iter()
                        .filter(|(left, _)| {
                            matches!(left, Pattern::Variable(member) if member == variable)
                        })
                        .map(|(_, right)| *right)
                        .collect(),
                    _ => Vec::new(),
                };
                if bound.is_empty() {
                    vec![argument]
                } else {
                    bound
                }
            })
            .collect()
    };
    let mut found = Vec::new();
    for (symbol, equations) in axioms {
        let patterns: Vec<Vec<Vec<&Pattern>>> = equations.iter().map(positions).collect();
        for (index, equation) in equations.iter().enumerate() {
            let mut occurrences: BTreeMap<String, usize> = BTreeMap::new();
            for pattern in patterns[index].iter().flatten() {
                k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
                    if let Pattern::Variable(variable) = node
                        && variable.kind == k_rust_kore::kore::ast::VariableKind::Element
                    {
                        *occurrences.entry(variable.name.clone()).or_default() += 1;
                    }
                });
            }
            let Some(repeated) = occurrences
                .into_iter()
                .find(|(_, count)| *count > 1)
                .map(|(name, _)| name)
            else {
                continue;
            };
            let number = equation.number();
            let meetings: Vec<(&EquationAxiom<'m>, Meeting)> = equations
                .iter()
                .enumerate()
                .filter(|(other, sibling)| {
                    *other != index
                        && match (number, sibling.number()) {
                            (Some(one), Some(other)) => one == other,
                            _ => true,
                        }
                })
                .filter_map(|(_, sibling)| {
                    separators
                        .meeting(equation, sibling)
                        .map(|meeting| (sibling, meeting))
                })
                .collect();
            // A sibling whose meeting is open under every reading is named first: the axiom
            // refuses in both modes. Only where every meeting rests on kk:t440's sentence (a) is
            // the axiom reading-dependent (KLOPREF-3).
            let Some((sibling, form, why)) = meetings
                .iter()
                .find_map(|(sibling, meeting)| match meeting {
                    Meeting::Open(why) => {
                        Some((*sibling, UndecidedForm::EquationNonLeftLinear, why))
                    }
                    Meeting::ApartUnderT440(_) => None,
                })
                .or_else(|| {
                    meetings.first().map(|(sibling, meeting)| {
                        let (Meeting::Open(why) | Meeting::ApartUnderT440(why)) = meeting;
                        (*sibling, UndecidedForm::EquationNonLeftLinearHookless, why)
                    })
                })
            else {
                continue;
            };
            let print = |equation: &EquationAxiom<'_>| {
                format!(
                    "{} of the module {}",
                    Printer::compact().print_pattern(equation.pattern),
                    equation.module
                )
            };
            found.push((
                UndecidedSentence {
                    form,
                    sentence: format!(
                        "the equation axiom {} of {symbol}, whose argument patterns repeat the \
                         variable {repeated} (not left-linear), beside {} of the same number: \
                         {why}",
                        print(equation),
                        print(sibling)
                    ),
                },
                None,
            ));
        }
    }
    found
}

/// The equation axioms that start a chain of equations closing back on their own symbol through
/// a non-empty context, beside a value of some function on the chain, where no well-founded
/// measure decides the chains end ([`UndecidedForm::EquationValueCycle`], lanes TARGETCYC,
/// TARGETCYC-2, TARGETCYC-2b, TARGETCYC-4a and TARGETCYC-4c, k-rust-a8's rulings and KCore's
/// principle of 2026-12-05), one sentence per such axiom, naming a chain; none decided false.
///
/// The axioms are [`equation_axioms`]' (no simplification, no erratum). An axiom's arguments `T`
/// are, position by position, the right side of the one membership `\in(Xi, Pi)` among the
/// conjuncts (`\and`, nested) of its premise that binds the argument `Xi`, where kompile writes
/// one, and the argument itself otherwise (or where several bind it). Its right side calls `g`
/// where an application `g(U)`, `g` a symbol with equation axioms, stands anywhere in it
/// ([`context_calls`], lane TARGETCYC-4c): the step is shallow only for a bare call (the right
/// side the application itself, under `\and` operands alone) and deep in every other context,
/// constructors, functions, hooks and other connectives alike (k-rust-a8's ruling (a) of
/// 2026-12-05). Each `Uj` is tracked as what it is of `T` ([`ValueCycleTrack`]): `Ti` itself (or
/// the head's own argument `Xi`), a proper subterm of `Ti` through applications of symbols
/// Layer 1 keeps apart and injective only ([`constructor_subterm`]), or untracked. From `g(U)`
/// the chain goes on through each equation axiom of `g` that may apply at the call (measure 4
/// below), its arguments variables or patterns (ruling (c)): an argument of its calls that is
/// its head's argument at a position is tracked as that `Uj`, a proper subterm of the pattern
/// there as a proper subterm of what `Uj` is, any other untracked. Nothing is dropped: what is
/// not related is followed untracked. The chain closes where it reaches the starting symbol `f`
/// again, at `f(V)` (a closing, [`ValueCycleClosing`]), deep where some step on it is.
///
/// A step whose call no equation of the callee with calls may meet is no edge (measure 4 of
/// k-rust-a8's ruling, [`value_cycle_edge_closed`]): such an equation's premise decided false at
/// the call's arguments. An `owise` sibling, or any equation whose premise is not decided false
/// there, keeps the edge, which is kk:t12-eq-priority-owise's caveat: the owise premise holds
/// exactly where the others fail.
///
/// Composed, a deep closing states `f(T) = C[f(V)]`, `C` non-empty, wherever its premises hold.
/// Where an infinite sequence of `f`'s applications follows the closings, infinitely many of
/// them deep, their values would be sets each holding, for every element, an element of the
/// next that is a proper subterm of it: no element is so under kk:t710-ctor-terms-finite's
/// default `generated`, a term having finitely many subterms. Through a function or hook context
/// the composed equation asks a fixed point of that context, which nothing here decides
/// (`f(X) = f(X) +Int 1` has none); where a measure decides the chains end, each value is fixed
/// by values below it and asks none. So, for each symbol `f`, found
/// where some closing of `f`'s equations is deep, some function on some closing has a value, and
/// no lexicographic tuple of fixed argument positions of `f` decreases on the deep closings and
/// stays on all the others ([`value_cycle_measure`], measure 1): at `f(T) = C[f(T)]` (the
/// literal shape) and at another argument tracked as no proper subterm (`f(X) = s(f(s(X)))`)
/// alike, and where the positions decreasing alternate (`f(s(X), Y)` calling `f(X, s(Y))` beside
/// `f(z, s(Y))` calling `f(s(z), Y)`). A sequence through a function on a cycle visits some
/// symbol infinitely often; split there, its pieces are that symbol's closings, so a measure of
/// that symbol's decides that no such sequence is. Measures over integers, hooked collections
/// and overload members are not read here (TARGETCYC-4b): a cycle needing one is found.
///
/// The value: by `functional{}()`, `total{}()` or a written one-value sentence of some function
/// on a closing of `f`. Each equation equates two sets, so one non-empty value makes every value
/// on the cycle non-empty. Where no function on them has more than at most one value, `\bottom`
/// at every link satisfies the chain, and nothing is found. A premise holding somewhere carries
/// the cycle there; so a chain through an equation whose premise is not decided false (a
/// `\bottom` conjunct, a membership in an empty pattern, or an equality of two domain values two
/// by kk:t405-hook-attribute (D)) is found. Refusing needs nothing of the constructors.
///
/// At a hooked `f` (lane TARGETCYC-4d, k-rust-a8's ruling of 2026-12-05) the written equations
/// count, but the cycle is read through the hook's registry rows: where every closing starts at
/// an equation whose cycle a row rules at every point it may fail to descend
/// ([`HOOKED_CYCLE_RULINGS`], read by the equation's shape), the hook and the row decide it and
/// nothing is found; otherwise it is found naming the hook, an unruled hooked-equation cycle.
fn value_cycle_sentences<'m>(
    declarations: &BTreeMap<&'m str, Declared<'m>>,
    shared: &SharedText<'m>,
    checkpoint: impl Fn() -> Result<(), k_rust_backend::stop::StopCause>,
) -> Result<Vec<Found>, k_rust_backend::stop::StopCause> {
    let axioms = &shared.equations;
    let equations: Vec<(&str, &EquationAxiom<'m>)> = axioms
        .iter()
        .flat_map(|(symbol, equations)| equations.iter().map(move |equation| (*symbol, equation)))
        .collect();
    let tuples: Vec<Option<Vec<&Pattern>>> = equations
        .iter()
        .map(|(_, equation)| value_cycle_arguments(equation))
        .collect();
    let calls: Vec<Vec<(&str, bool, &[Pattern])>> = equations
        .iter()
        .map(|(_, equation)| {
            let mut calls = Vec::new();
            context_calls(equation.value, false, &mut calls);
            calls.retain(|(symbol, _, _)| axioms.contains_key(symbol));
            calls
        })
        .collect();
    if calls.iter().all(Vec::is_empty) {
        return Ok(Vec::new());
    }
    let separators = &shared.separators;
    let mut holds = Vec::with_capacity(equations.len());
    for ((_, equation), calls) in equations.iter().zip(&calls) {
        checkpoint()?;
        holds.push(!calls.is_empty() && !premise_decided_false(separators, equation.premise));
    }
    let mut by_symbol: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut call_edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (index, (symbol, _)) in equations.iter().enumerate() {
        by_symbol.entry(*symbol).or_default().push(index);
        if holds[index] {
            for &(callee, _, _) in &calls[index] {
                call_edges.entry(*symbol).or_default().insert(callee);
            }
        }
    }
    let nodes: BTreeSet<&str> = by_symbol.keys().copied().collect();
    let scc_of = components(&nodes, &call_edges);
    let mut scc_members: BTreeMap<usize, BTreeSet<&str>> = BTreeMap::new();
    for (&sym, &comp) in &scc_of {
        scc_members.entry(comp).or_default().insert(sym);
    }
    let existence_heads = &shared.existence_heads_any;
    let valued = |symbol: &str| -> Option<&'static str> {
        let attributes = declarations.get(symbol).map(|declared| declared.attributes);
        if attributes.is_some_and(|attributes| has_attribute(attributes, "functional")) {
            Some("functional{}()")
        } else if attributes.is_some_and(|attributes| has_attribute(attributes, "total")) {
            Some("total{}()")
        } else if existence_heads.contains(symbol) {
            Some("its written one-value sentence")
        } else {
            None
        }
    };
    // Keep only non-trivial SCCs that have both at least one valued symbol and at least one deep
    // intra-SCC call: no cycle outside such an SCC can ever satisfy both `deep` and `value`.
    let active_sccs: BTreeSet<usize> = scc_members
        .iter()
        .filter(|(_, members)| {
            let nontrivial = members.len() >= 2
                || members
                    .iter()
                    .next()
                    .is_some_and(|&only| call_edges.get(only).is_some_and(|t| t.contains(only)));
            if !nontrivial || !members.iter().any(|&sym| valued(sym).is_some()) {
                return false;
            }
            members.iter().any(|&sym| {
                by_symbol.get(sym).into_iter().flatten().any(|&eq_idx| {
                    holds[eq_idx]
                        && calls[eq_idx]
                            .iter()
                            .any(|&(callee, step, _)| step && members.contains(callee))
                })
            })
        })
        .map(|(&comp, _)| comp)
        .collect();
    if active_sccs.is_empty() {
        return Ok(Vec::new());
    }
    // Precompute static `(src_head_pos, dst_arg_pos, is_dec)` transfer tuples once per intra-SCC
    // call site in active SCCs, avoiding repeated AST equality / `constructor_subterm` walks.
    let mut edge_transfers: Vec<Vec<Vec<(usize, usize, bool)>>> = vec![Vec::new(); equations.len()];
    for &comp in &active_sccs {
        let members = &scc_members[&comp];
        for &sym in members {
            for &eq_idx in by_symbol.get(sym).into_iter().flatten() {
                if !holds[eq_idx] {
                    continue;
                }
                let head = equations[eq_idx].1;
                let mut per_call = Vec::with_capacity(calls[eq_idx].len());
                for &(callee, _, arguments) in &calls[eq_idx] {
                    let mut transfers = Vec::new();
                    if members.contains(callee) {
                        for (dst, argument) in arguments.iter().enumerate() {
                            for src in 0..head.arguments.len() {
                                let written = tuples[eq_idx]
                                    .as_ref()
                                    .map_or(&head.arguments[src], |tuple| tuple[src]);
                                if argument == written || argument == &head.arguments[src] {
                                    transfers.push((src, dst, false));
                                } else if constructor_subterm(written, argument, separators, false)
                                {
                                    transfers.push((src, dst, true));
                                }
                            }
                        }
                    }
                    per_call.push(transfers);
                }
                edge_transfers[eq_idx] = per_call;
            }
        }
    }
    // The written caller, call occurrence and callee determine whether an edge may apply.
    // Different starting equations and tracked arguments can revisit the same edge.
    let mut applicability: std::collections::HashMap<(usize, usize, usize), bool> =
        std::collections::HashMap::new();
    let mut applying = |caller: usize,
                        call: usize,
                        next: usize|
     -> Result<bool, k_rust_backend::stop::StopCause> {
        checkpoint()?;
        if !holds[next] {
            return Ok(false);
        }
        if let Some(&cached) = applicability.get(&(caller, call, next)) {
            return Ok(cached);
        }
        let open = !value_cycle_edge_closed(
            separators,
            equations[caller].1,
            calls[caller][call].2,
            equations[next].1,
        );
        applicability.insert((caller, call, next), open);
        Ok(open)
    };
    let mut found = Vec::new();
    for (symbol, starts) in &by_symbol {
        checkpoint()?;
        let comp = scc_of[symbol];
        if !active_sccs.contains(&comp) {
            continue;
        }
        let members = &scc_members[&comp];
        let arity = starts
            .first()
            .map_or(0, |&start| equations[start].1.arguments.len());
        // Step A: 8-state `(eq, deep, value, non_self)` reachability within the SCC.
        // Decides `any_deep`, `any_value`, `all_self_only`, `any_closing_starts`, witness chains,
        // and the first valued `(owner, fact)` in O(|V_scc| + |E_scc|).
        let mut any_deep = false;
        let mut any_value = false;
        let mut all_self_only = true;
        let mut first_valued_owner: Option<(&str, &'static str)> = None;
        let mut closing_starts: Vec<usize> = Vec::new();
        let mut deep_witness: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
        for &start in starts {
            if !holds[start] {
                continue;
            }
            let mut start_closed = false;
            let mut pending = vec![(
                start,
                false,
                valued(symbol).is_some(),
                false,
                vec![*symbol],
            )];
            let mut visited: std::collections::HashSet<(usize, bool, bool, bool)> =
                std::collections::HashSet::new();
            while let Some((index, deep, value, non_self, path)) = pending.pop() {
                checkpoint()?;
                for (call, &(callee, step, _)) in calls[index].iter().enumerate() {
                    if !members.contains(callee) {
                        continue;
                    }
                    let deep = deep || step;
                    if callee == *symbol {
                        let mut closes = false;
                        for &next in starts {
                            if applying(index, call, next)? {
                                closes = true;
                                break;
                            }
                        }
                        if closes {
                            start_closed = true;
                            any_deep |= deep;
                            any_value |= value;
                            if non_self {
                                all_self_only = false;
                            }
                            if deep && !deep_witness.contains_key(&start) {
                                let mut chain = path.clone();
                                chain.push(callee);
                                deep_witness.insert(start, chain);
                            }
                            if value && first_valued_owner.is_none() {
                                first_valued_owner = path
                                    .iter()
                                    .copied()
                                    .chain(std::iter::once(callee))
                                    .find_map(|link| valued(link).map(|fact| (link, fact)));
                            }
                        }
                        continue;
                    }
                    let value = value || valued(callee).is_some();
                    let non_self = true;
                    for &next in by_symbol.get(callee).into_iter().flatten() {
                        if applying(index, call, next)?
                            && visited.insert((next, deep, value, non_self))
                        {
                            let mut path = path.clone();
                            path.push(callee);
                            pending.push((next, deep, value, non_self, path));
                        }
                    }
                }
            }
            if start_closed {
                closing_starts.push(start);
            }
        }
        let Some((owner, fact)) = first_valued_owner else {
            continue;
        };
        if !any_deep || !any_value {
            continue;
        }
        // Step B: Exact iterative single-origin lexicographic verification (`value_cycle_measure`
        // semantics, without joint exponential state tracking over unrelated parameters).
        //
        // In round r with settled coordinates `used_order`, a closing path is still remaining iff
        // `outcome(u) != Some(true)` for every `u` in `used_order`.
        //   1. Check whether any remaining closing has `deep == true` (tracking ONLY `used_order`).
        //   2. Pick the first unused `p in 0..arity` where every remaining closing has
        //      `outcome(p).is_some()` (short-circuiting on the first `None`!) and at least one
        //      remaining closing has `outcome(p) == Some(true)` (tracking ONLY `used_order + [p]`).
        let mut used_order: Vec<usize> = Vec::new();
        // Defense-in-depth cap on per-start state exploration in Step B for adversarial
        // permuting lexicographic SCCs; hitting the cap conservatively withholds the measure
        // (emitting `EquationValueCycle`) rather than risking exponential runtime.
        const STEP_B_STATE_LIMIT: usize = 65_536;
        let mut used_flag = vec![false; arity];
        let mut measure_ok = false;
        loop {
            // (1) Does any remaining closing have `deep == true`?
            let has_remaining_deep = if used_order.is_empty() {
                true
            } else {
                let mut found_deep = false;
                'deep_check: for &start in &closing_starts {
                    let init_masks: Vec<OriginMask> = used_order
                        .iter()
                        .map(|&u| OriginMask::single(arity, u))
                        .collect();
                    let mut pending = vec![(start, false, init_masks)];
                    let mut visited: std::collections::HashSet<(usize, bool, Vec<OriginMask>)> =
                        std::collections::HashSet::new();
                    while let Some((index, deep, masks)) = pending.pop() {
                        checkpoint()?;
                        for (call, &(callee, step, arguments)) in calls[index].iter().enumerate() {
                            if !members.contains(callee) {
                                continue;
                            }
                            let deep = deep || step;
                            let transfers = &edge_transfers[index][call];
                            if callee == *symbol {
                                if !deep {
                                    continue;
                                }
                                let mut closes = false;
                                for &next in starts {
                                    if applying(index, call, next)? {
                                        closes = true;
                                        break;
                                    }
                                }
                                if closes {
                                    let settled = used_order.iter().enumerate().any(|(i, &u)| {
                                        let next_m = if arguments.len() == arity {
                                            masks[i].step(arity, transfers)
                                        } else {
                                            OriginMask::empty(arity)
                                        };
                                        next_m.outcome(u) == Some(true)
                                    });
                                    if !settled {
                                        found_deep = true;
                                        break 'deep_check;
                                    }
                                }
                                continue;
                            }
                            for &next in by_symbol.get(callee).into_iter().flatten() {
                                if !applying(index, call, next)? {
                                    continue;
                                }
                                let next_arity = equations[next].1.arguments.len();
                                let next_masks: Vec<OriginMask> = masks
                                    .iter()
                                    .map(|m| {
                                        if arguments.len() == next_arity {
                                            m.step(next_arity, transfers)
                                        } else {
                                            OriginMask::empty(next_arity)
                                        }
                                    })
                                    .collect();
                                if visited.insert((next, deep, next_masks.clone())) {
                                    if visited.len() > STEP_B_STATE_LIMIT {
                                        found_deep = true;
                                        break 'deep_check;
                                    }
                                    pending.push((next, deep, next_masks));
                                }
                            }
                        }
                    }
                }
                found_deep
            };
            if !has_remaining_deep {
                measure_ok = true;
                break;
            }
            // (2) Find the first unused coordinate `p` that tracks all remaining closings and
            // strictly decreases on at least one remaining closing.
            let mut chosen = None;
            for (p, &already_used) in used_flag.iter().enumerate() {
                if already_used {
                    continue;
                }
                let mut all_tracked = true;
                let mut any_dec = false;
                'cand_check: for &start in &closing_starts {
                    let mut init_masks: Vec<OriginMask> = Vec::with_capacity(used_order.len() + 1);
                    for &u in &used_order {
                        init_masks.push(OriginMask::single(arity, u));
                    }
                    init_masks.push(OriginMask::single(arity, p));
                    let mut pending = vec![(start, init_masks)];
                    let mut visited: std::collections::HashSet<(usize, Vec<OriginMask>)> =
                        std::collections::HashSet::new();
                    while let Some((index, masks)) = pending.pop() {
                        checkpoint()?;
                        for (call, &(callee, _, arguments)) in calls[index].iter().enumerate() {
                            if !members.contains(callee) {
                                continue;
                            }
                            let transfers = &edge_transfers[index][call];
                            if callee == *symbol {
                                let mut closes = false;
                                for &next in starts {
                                    if applying(index, call, next)? {
                                        closes = true;
                                        break;
                                    }
                                }
                                if closes {
                                    let settled = used_order.iter().enumerate().any(|(i, &u)| {
                                        let next_m = if arguments.len() == arity {
                                            masks[i].step(arity, transfers)
                                        } else {
                                            OriginMask::empty(arity)
                                        };
                                        next_m.outcome(u) == Some(true)
                                    });
                                    if !settled {
                                        let p_mask = if arguments.len() == arity {
                                            masks[used_order.len()].step(arity, transfers)
                                        } else {
                                            OriginMask::empty(arity)
                                        };
                                        match p_mask.outcome(p) {
                                            None => {
                                                all_tracked = false;
                                                break 'cand_check;
                                            }
                                            Some(true) => any_dec = true,
                                            Some(false) => {}
                                        }
                                    }
                                }
                                continue;
                            }
                            for &next in by_symbol.get(callee).into_iter().flatten() {
                                if !applying(index, call, next)? {
                                    continue;
                                }
                                let next_arity = equations[next].1.arguments.len();
                                let next_masks: Vec<OriginMask> = masks
                                    .iter()
                                    .map(|m| {
                                        if arguments.len() == next_arity {
                                            m.step(next_arity, transfers)
                                        } else {
                                            OriginMask::empty(next_arity)
                                        }
                                    })
                                    .collect();
                                if visited.insert((next, next_masks.clone())) {
                                    if visited.len() > STEP_B_STATE_LIMIT {
                                        all_tracked = false;
                                        break 'cand_check;
                                    }
                                    pending.push((next, next_masks));
                                }
                            }
                        }
                    }
                }
                if all_tracked && any_dec {
                    chosen = Some(p);
                    break;
                }
            }
            let Some(p) = chosen else {
                break;
            };
            used_flag[p] = true;
            used_order.push(p);
        }
        if measure_ok {
            continue;
        }
        // A cycle at a hooked symbol is read through the hook's registry rows, never exempted
        // wholesale (k-rust-a8's ruling (2) of 2026-12-05, lane TARGETCYC-4d): where a row rules
        // every point at which it may fail to descend, the hook and that row decide it; where
        // none does, it is refused naming the hook, a ticket for KCore.
        let hook = declarations
            .get(symbol)
            .and_then(|declared| attribute_string(declared.attributes, "hook"));
        if let Some(hook) = hook {
            let ruling = HOOKED_CYCLE_RULINGS
                .iter()
                .find(|ruling| ruling.hook == hook);
            // Each closing's chain passes `symbol` alone and starts at an equation the ruling
            // reads by its shape.
            if let Some(ruling) = ruling
                && all_self_only
                && closing_starts.iter().all(|&start| {
                    tuples[start].as_ref().is_some_and(|arguments| {
                        hooked_cycle_ruled(
                            ruling,
                            symbol,
                            equations[start].1,
                            arguments,
                            declarations,
                        )
                    })
                })
            {
                continue;
            }
            for &start in starts {
                let equation = equations[start].1;
                let Some(chain) = deep_witness.get(&start) else {
                    continue;
                };
                found.push((
                    UndecidedSentence {
                        form: UndecidedForm::HookedEquationCycleUnruled,
                        sentence: format!(
                            "the equation axiom {} of the module {} of {symbol}, hooked {hook}, \
                             which with the equation axioms it reaches ({}) states {symbol}'s \
                             application a non-empty context around its application, where \
                             {owner} has a value at every argument ({fact}), and no row of the \
                             hook's registry rules the points where the cycle may fail to \
                             descend: an unruled hooked-equation cycle, a ticket for KCore",
                            Printer::compact().print_pattern(equation.pattern),
                            equation.module,
                            chain.join(" -> ")
                        ),
                    },
                    None,
                ));
            }
            continue;
        }
        // Quick pre-check: a `same_arguments` deep closing requires at least one deep intra-SCC
        // call that preserves at least one head position via `Eq` (even with fan-in/fan-out across
        // non-left-linear patterns, every deep step on an `Eq`-preserving cycle must preserve at
        // least one position with `!is_dec`).
        let scc_has_deep_eq_preserving = arity == 0
            || members.iter().any(|&sym| {
                by_symbol.get(sym).into_iter().flatten().any(|&eq_idx| {
                    holds[eq_idx]
                        && calls[eq_idx]
                            .iter()
                            .enumerate()
                            .any(|(call_idx, &(callee, step, _))| {
                                step && members.contains(callee)
                                    && edge_transfers[eq_idx][call_idx]
                                        .iter()
                                        .any(|&(_, _, is_dec)| !is_dec)
                            })
                })
            });
        const LITERAL_CHAIN_STATE_LIMIT: usize = 65_536;
        for &start in starts {
            let equation = equations[start].1;
            let start_arity = equation.arguments.len();
            let Some(fallback_chain) = deep_witness.get(&start) else {
                continue;
            };
            // Check whether `start` has a deep closing at the exact same arguments (`Eq` on every
            // origin 0..start_arity). Prune any transition where any origin loses all `Eq`
            // positions, and cap states so pathological failing permutation groups stay bounded
            // while still emitting `EquationValueCycle`.
            let literal_chain = if start_arity == 0 || scc_has_deep_eq_preserving {
                let mut found_literal: Option<Vec<&str>> = None;
                let init_eq: Vec<EqOnlyMask> = (0..start_arity)
                    .map(|pos| EqOnlyMask::single(start_arity, pos))
                    .collect();
                let mut pending = vec![(start, false, vec![*symbol], init_eq)];
                let mut visited: std::collections::HashSet<(usize, bool, Vec<EqOnlyMask>)> =
                    std::collections::HashSet::new();
                'lit: while let Some((index, deep, path, eq_masks)) = pending.pop() {
                    checkpoint()?;
                    for (call, &(callee, step, arguments)) in calls[index].iter().enumerate() {
                        if !members.contains(callee) {
                            continue;
                        }
                        let deep = deep || step;
                        let transfers = &edge_transfers[index][call];
                        if callee == *symbol {
                            if !deep || (start_arity > 0 && arguments.len() != start_arity) {
                                continue;
                            }
                            let all_same = eq_masks
                                .iter()
                                .enumerate()
                                .all(|(pos, m)| m.step_eq(start_arity, transfers).contains(pos));
                            if all_same {
                                let mut closes = false;
                                for &next in starts {
                                    if applying(index, call, next)? {
                                        closes = true;
                                        break;
                                    }
                                }
                                if closes {
                                    let mut chain = path.clone();
                                    chain.push(callee);
                                    found_literal = Some(chain);
                                    break 'lit;
                                }
                            }
                            continue;
                        }
                        for &next in by_symbol.get(callee).into_iter().flatten() {
                            let next_arity = equations[next].1.arguments.len();
                            if start_arity > 0 && arguments.len() != next_arity {
                                continue;
                            }
                            let mut next_masks = Vec::with_capacity(start_arity);
                            let mut alive = true;
                            for m in &eq_masks {
                                let stepped = m.step_eq(next_arity, transfers);
                                if stepped.is_empty() {
                                    alive = false;
                                    break;
                                }
                                next_masks.push(stepped);
                            }
                            if alive
                                && visited.len() < LITERAL_CHAIN_STATE_LIMIT
                                && applying(index, call, next)?
                                && visited.insert((next, deep, next_masks.clone()))
                            {
                                let mut path = path.clone();
                                path.push(callee);
                                pending.push((next, deep, path, next_masks));
                            }
                        }
                    }
                }
                found_literal
            } else {
                None
            };
            let is_literal = literal_chain.is_some();
            let chain = literal_chain.as_deref().unwrap_or(fallback_chain.as_slice());
            let (owner, fact) = chain
                .iter()
                .find_map(|link| valued(link).map(|fact| (*link, fact)))
                .unwrap_or((owner, fact));
            let sentence = if is_literal {
                format!(
                    "the equation axiom {} of the module {} of {symbol}, which with the equation \
                     axioms it reaches ({}) states {symbol}'s application a non-empty context \
                     around its application at the same arguments, where {owner} has a value at \
                     every argument ({fact}): through constructors its value would be a term \
                     that is its own proper subterm, and no fixed point of a function or hook \
                     context is decided",
                    Printer::compact().print_pattern(equation.pattern),
                    equation.module,
                    chain.join(" -> ")
                )
            } else {
                format!(
                    "the equation axiom {} of the module {} of {symbol}, which with the equation \
                     axioms it reaches ({}) states {symbol}'s application a non-empty context \
                     around its application at other arguments, where {owner} has a value at \
                     every argument ({fact}), and no fixed argument position of {symbol}, nor a \
                     lexicographic tuple of them, is decided to decrease as a proper subterm on \
                     every cycle: the chains are not decided to end",
                    Printer::compact().print_pattern(equation.pattern),
                    equation.module,
                    chain.join(" -> ")
                )
            };
            found.push((
                UndecidedSentence {
                    form: UndecidedForm::EquationValueCycle,
                    sentence,
                },
                None,
            ));
        }
    }
    Ok(found)
}

/// Compact tracking state of a single starting argument origin across a callee's argument slots:
/// `0 = absent`, `1 = equal`, `2 = proper subterm` (dominance: `2` strictly dominates `1`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum OriginMask {
    Small(u64, u64),
    Large(Vec<u8>),
}

impl OriginMask {
    fn empty(arity: usize) -> Self {
        if arity <= 64 {
            Self::Small(0, 0)
        } else {
            Self::Large(vec![0; arity])
        }
    }

    fn single(arity: usize, pos: usize) -> Self {
        if arity <= 64 {
            Self::Small(if pos < 64 { 1u64 << pos } else { 0 }, 0)
        } else {
            let mut v = vec![0; arity];
            if pos < v.len() {
                v[pos] = 1;
            }
            Self::Large(v)
        }
    }

    fn get(&self, pos: usize) -> u8 {
        match self {
            Self::Small(eq, dec) => {
                if pos >= 64 {
                    0
                } else if (dec >> pos) & 1 != 0 {
                    2
                } else if (eq >> pos) & 1 != 0 {
                    1
                } else {
                    0
                }
            }
            Self::Large(v) => v.get(pos).copied().unwrap_or(0),
        }
    }

    fn outcome(&self, pos: usize) -> Option<bool> {
        match self.get(pos) {
            2 => Some(true),
            1 => Some(false),
            _ => None,
        }
    }

    fn step(&self, dst_arity: usize, transfers: &[(usize, usize, bool)]) -> Self {
        if dst_arity <= 64 {
            let mut eq = 0u64;
            let mut dec = 0u64;
            for &(src, dst, is_dec) in transfers {
                if dst >= 64 {
                    continue;
                }
                match self.get(src) {
                    2 => dec |= 1u64 << dst,
                    1 if is_dec => dec |= 1u64 << dst,
                    1 => eq |= 1u64 << dst,
                    _ => {}
                }
            }
            eq &= !dec;
            Self::Small(eq, dec)
        } else {
            let mut out = vec![0u8; dst_arity];
            for &(src, dst, is_dec) in transfers {
                if dst >= out.len() {
                    continue;
                }
                let next = match self.get(src) {
                    2 => 2,
                    1 if is_dec => 2,
                    1 => 1,
                    _ => 0,
                };
                if next > out[dst] {
                    out[dst] = next;
                }
            }
            Self::Large(out)
        }
    }
}

/// Pure-`Eq` position set for a single starting argument origin, used only to detect exact
/// `same_arguments` deep cycles when reporting a failing `EquationValueCycle`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum EqOnlyMask {
    Small(u64),
    Large(Vec<bool>),
}

impl EqOnlyMask {
    fn single(arity: usize, pos: usize) -> Self {
        if arity <= 64 {
            Self::Small(if pos < 64 { 1u64 << pos } else { 0 })
        } else {
            let mut v = vec![false; arity];
            if pos < v.len() {
                v[pos] = true;
            }
            Self::Large(v)
        }
    }

    fn contains(&self, pos: usize) -> bool {
        match self {
            Self::Small(bits) => pos < 64 && (bits >> pos) & 1 != 0,
            Self::Large(v) => v.get(pos).copied().unwrap_or(false),
        }
    }

    fn is_empty(&self) -> bool {
        match self {
            Self::Small(bits) => *bits == 0,
            Self::Large(v) => v.iter().all(|&b| !b),
        }
    }

    fn step_eq(&self, dst_arity: usize, transfers: &[(usize, usize, bool)]) -> Self {
        if dst_arity <= 64 {
            let mut bits = 0u64;
            for &(src, dst, is_dec) in transfers {
                if !is_dec && dst < 64 && self.contains(src) {
                    bits |= 1u64 << dst;
                }
            }
            Self::Small(bits)
        } else {
            let mut out = vec![false; dst_arity];
            for &(src, dst, is_dec) in transfers {
                if !is_dec && dst < out.len() && self.contains(src) {
                    out[dst] = true;
                }
            }
            Self::Large(out)
        }
    }
}

/// Whether `pattern`, past `\and` operands that are `\top`, has `shape` in the equation of
/// `symbol` whose arguments are `arguments`, each hook read off `declarations`.
fn cycle_shape_matches(
    shape: &CycleShape,
    pattern: &Pattern,
    symbol: &str,
    arguments: &[&Pattern],
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> bool {
    if let Pattern::And {
        arguments: operands,
        ..
    } = pattern
    {
        let mut kept = operands
            .iter()
            .filter(|operand| !matches!(operand, Pattern::Top { .. }));
        return match (kept.next(), kept.next()) {
            (Some(operand), None) => {
                cycle_shape_matches(shape, operand, symbol, arguments, declarations)
            }
            _ => false,
        };
    }
    let applied = |shapes: &[CycleShape], written: &[Pattern]| {
        shapes.len() == written.len()
            && shapes.iter().zip(written).all(|(shape, written)| {
                cycle_shape_matches(shape, written, symbol, arguments, declarations)
            })
    };
    match (shape, pattern) {
        (CycleShape::Argument(position), pattern) => arguments
            .get(*position)
            .is_some_and(|argument| *argument == pattern),
        (CycleShape::Literal(literal), Pattern::DomainValue { value, .. }) => value == literal,
        (
            CycleShape::Hooked(hook, shapes),
            Pattern::Application {
                symbol: applied_symbol,
                arguments: written,
            },
        ) => {
            declarations
                .get(applied_symbol.name.as_str())
                .and_then(|declared| attribute_string(declared.attributes, "hook"))
                == Some(*hook)
                && applied(shapes, written)
        }
        (
            CycleShape::Own(shapes),
            Pattern::Application {
                symbol: applied_symbol,
                arguments: written,
            },
        ) => applied_symbol.name == symbol && applied(shapes, written),
        _ => false,
    }
}

/// Whether `ruling` decides the equation `equation` of the hooked symbol `symbol`, its arguments
/// `arguments` ([`HookedCycleRuling`]): its right side has the ruling's shape, a conjunct (`\and`,
/// nested) of its premise is the ruling's equality, and the ruling names a row.
fn hooked_cycle_ruled(
    ruling: &HookedCycleRuling,
    symbol: &str,
    equation: &EquationAxiom<'_>,
    arguments: &[&Pattern],
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> bool {
    let matches = |shape: &CycleShape, pattern: &Pattern| {
        cycle_shape_matches(shape, pattern, symbol, arguments, declarations)
    };
    let mut conjuncts = vec![equation.premise];
    let mut premise = false;
    while let Some(conjunct) = conjuncts.pop() {
        match conjunct {
            Pattern::And { arguments, .. } => conjuncts.extend(arguments),
            Pattern::Equals { left, right, .. } => {
                premise |= (matches(&ruling.premise.0, left) && matches(&ruling.premise.1, right))
                    || (matches(&ruling.premise.0, right) && matches(&ruling.premise.1, left));
            }
            _ => {}
        }
    }
    !ruling.rows.is_empty() && premise && matches(&ruling.value, equation.value)
}

/// Whether the equation axiom `callee` is decided not to apply at the call `arguments` written
/// in the right side of `caller` (measure 4 of k-rust-a8's ruling of 2026-12-05,
/// [`value_cycle_sentences`]): at no valuation of `caller`'s variables satisfying its
/// memberships does `callee`'s premise hold there.
///
/// The call's arguments and `caller`'s memberships, against `callee`'s arguments and
/// memberships (variables named apart), are unified by Layer 1 ([`Separators::unify`]):
/// separated, no instance of the call meets `callee`'s arguments. Unified, a conjunct (`\and`,
/// nested) of `callee`'s premise equating two terms that the unifier makes two domain values two
/// by kk:t405-hook-attribute (D) ([`Separators::domain_values_one`]) is false wherever `callee`
/// applies at the call. Priorities are not read: an `owise` sibling's premise, true exactly
/// where its siblings' fail (kk:t12-eq-priority-owise), is no such conjunct, so it applies.
/// Anything else, an integer comparison at a literal (`0 <Int 0`) included, is not decided here
/// (TARGETCYC-4b).
fn value_cycle_edge_closed(
    separators: &Separators<'_>,
    caller: &EquationAxiom<'_>,
    arguments: &[Pattern],
    callee: &EquationAxiom<'_>,
) -> bool {
    if arguments.len() != callee.arguments.len() {
        return false;
    }
    let mut pairs: Vec<(Sided<'_>, Sided<'_>)> = arguments
        .iter()
        .zip(callee.arguments)
        .map(|(argument, pattern)| ((0, argument), (1, pattern)))
        .collect();
    for (side, axiom) in [(0, caller), (1, callee)] {
        let mut conjuncts = vec![axiom.premise];
        while let Some(conjunct) = conjuncts.pop() {
            match conjunct {
                Pattern::And { arguments, .. } => conjuncts.extend(arguments),
                Pattern::In { left, right, .. } => {
                    pairs.push(((side, left.as_ref()), (side, right.as_ref())));
                }
                _ => {}
            }
        }
    }
    let unifier = match separators.unify(pairs).0 {
        Unified::Separated => return true,
        Unified::Undecided(_) => return false,
        Unified::Unifier(unifier) => unifier,
    };
    let mut conjuncts = vec![callee.premise];
    while let Some(conjunct) = conjuncts.pop() {
        match conjunct {
            Pattern::And { arguments, .. } => conjuncts.extend(arguments),
            Pattern::Equals { left, right, .. } => {
                if let (
                    (
                        _,
                        Pattern::DomainValue {
                            sort: left_sort,
                            value: left_value,
                        },
                    ),
                    (
                        _,
                        Pattern::DomainValue {
                            sort: right_sort,
                            value: right_value,
                        },
                    ),
                ) = (
                    unifier.resolve((1, left.as_ref())),
                    unifier.resolve((1, right.as_ref())),
                ) && separators.domain_values_one(
                    (left_sort, left_value.as_bytes()),
                    (right_sort, right_value.as_bytes()),
                ) == Some(false)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// An equation axiom's arguments as [`value_cycle_sentences`] reads them: at each position, the
/// right side of the one membership of its premise that binds the argument, or the argument
/// itself; `None` where several memberships bind one argument.
fn value_cycle_arguments<'m>(equation: &EquationAxiom<'m>) -> Option<Vec<&'m Pattern>> {
    let mut memberships: Vec<(&Pattern, &Pattern)> = Vec::new();
    let mut conjuncts = vec![equation.premise];
    while let Some(conjunct) = conjuncts.pop() {
        match conjunct {
            Pattern::And { arguments, .. } => conjuncts.extend(arguments),
            Pattern::In { left, right, .. } => memberships.push((left.as_ref(), right.as_ref())),
            _ => {}
        }
    }
    equation
        .arguments
        .iter()
        .map(|argument| {
            let bound: Vec<&Pattern> = match argument {
                Pattern::Variable(variable) => memberships
                    .iter()
                    .filter(
                        |(left, _)| matches!(left, Pattern::Variable(member) if member == variable),
                    )
                    .map(|(_, right)| *right)
                    .collect(),
                _ => Vec::new(),
            };
            match bound.as_slice() {
                [] => Some(argument),
                [one] => Some(*one),
                _ => None,
            }
        })
        .collect()
}

/// Every application `value` holds, each with whether it stands in a context (`deep` for the
/// context so far) and its arguments, into `calls` ([`value_cycle_sentences`], lane TARGETCYC-4c,
/// k-rust-a8's rulings (a) and (c) of 2026-12-05).
///
/// Only a bare call is shallow: the right side is the application itself, at most under `\and`
/// operands, which intersect and wrap nothing around it (a predicate operand is `\top` or
/// `\bottom`; another term operand only narrows the value to an element of both). Every other
/// position is deep: an argument of any application (a constructor, a function, a hooked symbol
/// with no equation, a sort injection) and any operand of another connective (`\or`, `\exists`,
/// `\ceil`, `\equals`, ...). The search never drops what it cannot read: the applications
/// within are all recorded, deep. An associative application (`\left-assoc`, `\right-assoc`)
/// stands for nested applications of its symbol that no written argument tuple is, so it is
/// recorded with no arguments (untracked at every position) and its operands deep.
fn context_calls<'p>(
    value: &'p Pattern,
    deep: bool,
    calls: &mut Vec<(&'p str, bool, &'p [Pattern])>,
) {
    match value {
        Pattern::Application { symbol, arguments } => {
            calls.push((symbol.name.as_str(), deep, arguments));
            for argument in arguments {
                context_calls(argument, true, calls);
            }
        }
        Pattern::AssociativeApplication {
            symbol, arguments, ..
        } => {
            calls.push((symbol.name.as_str(), true, &[]));
            for argument in arguments {
                context_calls(argument, true, calls);
            }
        }
        Pattern::And { arguments, .. } => {
            for argument in arguments {
                context_calls(argument, deep, calls);
            }
        }
        other => {
            for child in k_rust_kore::kore::walk::children(other) {
                context_calls(child, true, calls);
            }
        }
    }
}

/// Whether `part` stands in `whole` under applications of symbols Layer 1 keeps apart and
/// injective and `\and` operands only, at least one such application above it (`under` for the
/// path so far): its value, where both are elements, is then a proper subterm of `whole`'s value
/// ([`value_cycle_sentences`], k-rust-a8's ruling (1) of 2026-12-05, TARGETCYC-2b and
/// TARGETCYC-4a).
///
/// The measure this serves rests on no term being one element with its own proper subterm,
/// which needs every symbol on the path injective and apart from the others in every model,
/// APART's reading, never the free set's (which is existence only): a constructor apart from
/// every constructor and injective ([`Apart::unequated`]), and the text's one sort injection at
/// a written subsort pair, one-to-one by kk:t399-inj-coherence-convention, no sentence equating
/// its instance ([`Separators::injection_kept`]). Any other application ends the path: a
/// function, whose value need not be greater than its arguments', and a tied constructor
/// (`c(X) = X` written, an `idem` or `unit` law, an equation's left side it heads), which a
/// sentence may make one element with its own argument.
fn constructor_subterm(
    whole: &Pattern,
    part: &Pattern,
    separators: &Separators<'_>,
    under: bool,
) -> bool {
    if under && whole == part {
        return true;
    }
    match whole {
        Pattern::Application { symbol, arguments }
            if separators.apart.unequated(symbol) || separators.injection_kept(symbol) =>
        {
            arguments
                .iter()
                .any(|argument| constructor_subterm(argument, part, separators, true))
        }
        Pattern::And { arguments, .. } => arguments
            .iter()
            .any(|argument| constructor_subterm(argument, part, separators, under)),
        _ => false,
    }
}

/// Whether a call's tracked arguments are the starting equation's `arity` arguments `T`
/// themselves ([`value_cycle_sentences`]): at every position `i` the argument is tracked as
/// `Ti`, the literal shape `f(T) = C[f(T)]`, named apart from a closing at other arguments.
/// Whether an equation axiom's premise holds at no valuation in any model, by a conjunct
/// (`\and`, nested) of it alone: `\bottom`, a membership in a pattern empty by its form
/// ([`empty_by_form`]), or an equality of two domain values that are two values by their
/// canonical texts (kk:t405-hook-attribute (D), [`Separators::domain_values_one`]), each one
/// element, which no equality of the two sets holds of.
fn premise_decided_false(separators: &Separators<'_>, premise: &Pattern) -> bool {
    let mut conjuncts = vec![premise];
    while let Some(conjunct) = conjuncts.pop() {
        match conjunct {
            Pattern::Bottom { .. } => return true,
            Pattern::And { arguments, .. } => conjuncts.extend(arguments),
            Pattern::In { right, .. } if empty_by_form(right) => return true,
            Pattern::Equals { left, right, .. } => {
                if let (
                    Pattern::DomainValue {
                        sort: left_sort,
                        value: left_value,
                    },
                    Pattern::DomainValue {
                        sort: right_sort,
                        value: right_value,
                    },
                ) = (left.as_ref(), right.as_ref())
                    && separators.domain_values_one(
                        (left_sort, left_value.as_bytes()),
                        (right_sort, right_value.as_bytes()),
                    ) == Some(false)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// What separates two equation axioms' argument patterns at every valuation, under no reading,
/// for [`non_left_linear_sentences`]' unification (k-rust-a8's ruling of 2026-12-05, KLOPREF-2).
struct Separators<'m> {
    /// Layer 1's apartness ([`Apart`]): every distinct-name clash and injectivity step reads
    /// it, never the whitelist's free set, which is existence only.
    apart: Apart<'m>,
    /// The symbols declared `constructor{}()`, each with its result sort.
    constructors: BTreeMap<&'m str, &'m Sort>,
    /// The symbols declared `anywhere{}()`, whose terms an anywhere rule may rewrite: outside
    /// kk:t401-inj-ctor-distinct's scope ([`Self::injection_apart`]).
    anywhere: BTreeSet<&'m str>,
    /// The unit, element and concatenation symbols of the collection sorts kk:t34-collection-values
    /// states (a sort passing [`library_collection_sort`]'s test) or kk:t405-hook-attribute
    /// [ruling.kore] (5) states (a SET or MAP cell collection's sort, [`cell_collection_sort`]),
    /// by their hooks at that sort: each with its part and its sort.
    collections: BTreeMap<&'m str, (CollectionPart, &'m str)>,
    /// The one symbol declared `sortInjection{}()`, where the text declares exactly one: with two
    /// or more, which of them kk:t399-inj-coherence-convention's and kk:t401-inj-ctor-distinct's
    /// conventions are about is unstated (kk:t841-several-sort-injections (4)).
    injection: Option<&'m str>,
    /// The written sorts and subsort pairs, at whose relation those conventions hold
    /// (kk:t401-inj-ctor-distinct [ruling] (4)).
    sorts: WrittenSorts<'m>,
    /// The sorts with no sort parameter declared `hasDomainValues{}()` with no `hook{}()`, by
    /// either keyword: the scope of kk:t440-hookless-token-dv's readings ([ruling.kore] (3)),
    /// where whether two domain values are apart rests on them ([`Self::hookless_apart`]).
    hookless_valued: BTreeSet<&'m str>,
}

/// A nullary sort by its KORE name, for [`k_rust_domain`]'s readers of domain values
/// ([`Separators::domain_values_one`]).
struct NullarySort<'a>(&'a str);

impl k_rust_domain::DomainSort for NullarySort<'_> {
    fn as_application(&self) -> Option<(&str, &[Self])> {
        Some((self.0, &[]))
    }
}

/// A hooked collection symbol's part ([`Separators::collections`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum CollectionPart {
    Unit,
    Element,
    Concatenation,
}

/// One side's pattern in a unification of two equation axioms' argument patterns: the side (0
/// for the axiom, 1 for its sibling) names its variables apart from the other's.
type Sided<'p> = (u8, &'p Pattern);

/// The unifier [`Separators::unify`] reached, a binding of each side's element variables, read
/// through ([`Unifier::resolve`]).
struct Unifier<'p> {
    bindings: BTreeMap<(u8, &'p Variable), Sided<'p>>,
}

/// How a unification of two equation axioms' argument patterns ends ([`Separators::unify`]).
enum Unified<'p> {
    /// No valuation of either side's variables makes them meet, in any model.
    Separated,
    /// Whether they meet is not decided: the first step that left it open.
    Undecided(String),
    /// They meet exactly at the instances of this unifier.
    Unifier(Unifier<'p>),
}

/// How two equation axioms of one symbol stand where both may apply ([`Separators::meeting`]),
/// where they are not separated under every reading.
enum Meeting {
    /// They are not decided to state one value wherever both apply, under every reading: why.
    Open(String),
    /// They are separated only under the readings of kk:t440-hookless-token-dv holding its
    /// sentence (a), `distinct-texts` and `distinct-elements`; under the others they are not
    /// decided: why.
    ApartUnderT440(String),
}

impl<'m> Separators<'m> {
    fn of(
        definition: &Definition,
        errata_declarations: &errata::Declarations<'_>,
        modules: &[&'m Module],
        declarations: &BTreeMap<&'m str, Declared<'m>>,
    ) -> Self {
        let apart = Apart::of(errata_declarations, modules, declarations);
        Self::with(definition, modules, declarations, apart)
    }

    /// The separators of the theory of `modules` at the apartness `apart` ([`Apart`]).
    fn with(
        definition: &Definition,
        modules: &[&'m Module],
        declarations: &BTreeMap<&'m str, Declared<'m>>,
        apart: Apart<'m>,
    ) -> Self {
        let constructors = declarations
            .iter()
            .filter(|(_, declared)| has_attribute(declared.attributes, "constructor"))
            .map(|(name, declared)| (*name, declared.result_sort))
            .collect();
        let anywhere = declarations
            .iter()
            .filter(|(_, declared)| has_attribute(declared.attributes, "anywhere"))
            .map(|(name, _)| *name)
            .collect();
        let sorts = WrittenSorts::of(modules);
        let mut collections = BTreeMap::new();
        for (name, declared) in declarations {
            let Some((domain, part)) =
                attribute_string(declared.attributes, "hook").and_then(|hook| hook.split_once('.'))
            else {
                continue;
            };
            let (part, sort_hook) = match (domain, part) {
                ("MAP", _) => (part, "MAP.Map"),
                ("SET", _) => (part, "SET.Set"),
                ("LIST", _) => (part, "LIST.List"),
                _ => continue,
            };
            let part = match part {
                "unit" => CollectionPart::Unit,
                "element" => CollectionPart::Element,
                "concat" => CollectionPart::Concatenation,
                _ => continue,
            };
            let Some(sort) = nullary_sort(declared.result_sort) else {
                continue;
            };
            if sorts.declared.get(sort).copied().flatten() == Some(sort_hook)
                && (library_collection_sort(definition, sort).is_some()
                    || cell_collection_sort(definition, sort))
            {
                collections.insert(*name, (part, sort));
            }
        }
        let injections: Vec<&str> = declarations
            .iter()
            .filter(|(_, declared)| has_attribute(declared.attributes, "sortInjection"))
            .map(|(name, _)| *name)
            .collect();
        let hookless_valued = modules
            .iter()
            .flat_map(|module| &module.sentences)
            .filter_map(|sentence| match sentence {
                Sentence::SortDeclaration {
                    name,
                    parameters,
                    attributes,
                    ..
                } if parameters.is_empty()
                    && attribute_string(attributes, "hook").is_none()
                    && has_attribute(attributes, "hasDomainValues") =>
                {
                    Some(name.as_str())
                }
                _ => None,
            })
            .collect();
        Separators {
            apart,
            constructors,
            anywhere,
            collections,
            injection: match injections.as_slice() {
                [one] => Some(*one),
                _ => None,
            },
            sorts,
            hookless_valued,
        }
    }

    /// Why `equation` and `sibling`, two equation axioms of one symbol, are not decided to state
    /// one value wherever both apply; `None` where they are.
    ///
    /// Their argument patterns are unified syntactically ([`Self::unify`]): each side's head
    /// arguments position by position, and each membership `\in(L, P)` among the conjuncts
    /// (`\and`, nested) of either premise as `L = P`. A requires is no such equation and is left
    /// out, which only widens where the two are taken to meet. Separated, they never both apply.
    /// Unified, they meet exactly at the unifier's instances, and there the two right sides
    /// (without a `\and(.., \top)`) must be one term under the unifier: then they state one
    /// value wherever both apply. Anything else, a meeting undecided or a critical pair whose
    /// two sides are not one term, is returned.
    ///
    /// Where the unification set aside a pair of two domain values of a hookless sort of
    /// different decoded strings ([`Self::hookless_apart`]), the two are separated under the
    /// readings of kk:t440-hookless-token-dv holding its sentence (a) and not decided under the
    /// others: [`Meeting::ApartUnderT440`], unless the rest unifies and the right sides are one
    /// term under that unifier, which states one value wherever both apply under every reading
    /// (the set-aside pair only widens where the two are taken to meet).
    fn meeting(
        &self,
        equation: &EquationAxiom<'_>,
        sibling: &EquationAxiom<'_>,
    ) -> Option<Meeting> {
        let Some(pairs) = Self::argument_pairs(equation, sibling) else {
            return Some(Meeting::Open(
                "its arguments are not as many as the sibling's".to_owned(),
            ));
        };
        let (unified, hookless) = self.unify(pairs);
        let open = match unified {
            Unified::Separated => return None,
            Unified::Undecided(why) => Some(format!(
                "whether the two meet is not decided, their argument patterns unifying syntactically \
                 only up to {why}"
            )),
            Unified::Unifier(unifier) => {
                let (one, other) = (without_top(equation.value), without_top(sibling.value));
                (!unifier.same((0, one), (1, other))).then(|| {
                    format!(
                        "the two meet at their argument patterns' unifier, where their right sides \
                         {} and {} are not one term, so not decided one value",
                        Printer::compact().print_pattern(one),
                        Printer::compact().print_pattern(other)
                    )
                })
            }
        }?;
        Some(match hookless {
            Some(pair) => Meeting::ApartUnderT440(format!(
                "their argument patterns hold {pair}, two domain values of a sort declared \
                 hasDomainValues{{}}() with no hook{{}}() of different decoded strings, apart \
                 only under the readings of kk:t440-hookless-token-dv's hookless-token-literal \
                 that hold its sentence (a) (distinct-texts, distinct-elements); under the others \
                 {open}"
            )),
            None => Meeting::Open(open),
        })
    }

    /// The syntactic unification of `pairs` over the free constructors (Martelli and
    /// Montanari's steps, each an equivalence in every model):
    /// - a variable is bound to the other side, unless it occurs in it (the occurs check);
    /// - two applications of one free constructor at the same sort parameters give their
    ///   arguments' pairs (injective, kk:t396-ctor-attribute-alone (4)), and so does one
    ///   injection at sort parameters `A < S` in the written subsort relation where the text
    ///   declares one sort injection: the written pairs closed under transitivity, with the one
    ///   `sortInjection{}()` symbol (kk:t399-inj-coherence-convention [ruling.kore] (4)), along
    ///   which each injection is one element for each element and one-to-one (its (3), (5));
    /// - `\and(P, Q)` against `T` gives `P` against `T` and `Q` against `T`, and `\top` meets
    ///   everything;
    /// - two patterns that are one term under the bindings so far meet, and so do two domain
    ///   values of one canonical text ([`Self::domain_values_one`]): they are one value.
    ///
    /// Separated where some pair is two applications that share no element in any model:
    /// - two different free constructors (kk:t396-ctor-attribute-alone (4));
    /// - a hooked collection's unit against its element, or against a concatenation one of
    ///   whose operands (through concatenations) is its element: the unit is the collection of
    ///   nothing, and a concatenation holding an item has that item or, where its items overlap,
    ///   no value (kk:t34-collection-values [ruling.kore] (2)(c), kk:t35-set-concat-overlap; at a
    ///   cell collection kk:t405-hook-attribute [ruling.kore] (5));
    /// - two injections into one sort `S` from sorts `A` and `B` with no common lower sort in the
    ///   written subsort relation, `A < S` and `B < S` both in it, where the text declares one
    ///   sort injection (kk:t401-inj-ctor-distinct [ruling] (2) and (4), held at that relation:
    ///   the written pairs closed under transitivity, kk:t399-inj-coherence-convention
    ///   [ruling.kore] (4), so contractsec's `inj{Int, Expr}` is in scope by `Int < Value <
    ///   Expr`; kk:t841-several-sort-injections (4));
    /// - an injection `inj{A, S}` against a constructor of `S` that kk:t401-inj-ctor-distinct's
    ///   scope selects (its [ruling] (1), k-rust-a8's ruling of 2026-12-05;
    ///   [`Self::injection_apart`]);
    /// - two domain values of one builtin-hooked sort whose canonical texts differ: two values
    ///   (kk:t405-hook-attribute (D), k-rust-a8's ruling of 2026-12-05;
    ///   [`Self::domain_values_one`]).
    ///
    /// Every other pair leaves the unification undecided: an occurs check's failure (`X = g(X)`
    /// holds at an element some text gives, `k() = g(k())`), and a clash or a meeting at a tied
    /// generator, a function, an injection outside that scope, a domain value not read as above
    /// (a constructor against one included, kk:t396-ctor-attribute-alone (13)) or a connective,
    /// none of which separates or is injective by a sentence every model holds. Such a pair is
    /// set aside and the rest go on, which only widens the solutions: a separation found later
    /// still holds, and is returned first.
    ///
    /// Two domain values of a hookless sort of different decoded strings
    /// ([`Self::hookless_apart`]) are set aside too, outside the unification's end, and the
    /// first such pair is returned beside it: they share no element under the readings of
    /// kk:t440-hookless-token-dv holding its sentence (a), and may under the others
    /// (KLOPREF-3; kk:t405-hook-attribute (D) holds only at a hooked sort).
    fn unify<'p>(&self, mut pending: Vec<(Sided<'p>, Sided<'p>)>) -> (Unified<'p>, Option<String>) {
        let mut unifier = Unifier {
            bindings: BTreeMap::new(),
        };
        let mut undecided: Option<String> = None;
        let mut leave = |why: String| {
            undecided.get_or_insert(why);
        };
        let mut hookless: Option<String> = None;
        while let Some((one, other)) = pending.pop() {
            let (one, other) = (unifier.resolve(one), unifier.resolve(other));
            if unifier.same(one, other) {
                continue;
            }
            match (one.1, other.1) {
                (Pattern::Top { .. }, _) | (_, Pattern::Top { .. }) => {}
                (Pattern::And { arguments, .. }, _) => {
                    pending.extend(arguments.iter().map(|argument| ((one.0, argument), other)));
                }
                (_, Pattern::And { arguments, .. }) => {
                    pending.extend(arguments.iter().map(|argument| (one, (other.0, argument))));
                }
                (Pattern::Variable(variable), _) | (_, Pattern::Variable(variable))
                    if variable.kind == VariableKind::Element =>
                {
                    let (bound, value) = if matches!(one.1, Pattern::Variable(variable) if variable.kind == VariableKind::Element)
                    {
                        (one, other)
                    } else {
                        (other, one)
                    };
                    let Pattern::Variable(variable) = bound.1 else {
                        unreachable!("the bound side is an element variable")
                    };
                    if unifier.occurs((bound.0, variable), value) {
                        leave(format!(
                            "the occurs check: {} against {}, which holds it",
                            variable.name,
                            Printer::compact().print_pattern(value.1)
                        ));
                    } else {
                        unifier.bindings.insert((bound.0, variable), value);
                    }
                }
                (
                    Pattern::Application {
                        symbol: left,
                        arguments: left_arguments,
                    },
                    Pattern::Application {
                        symbol: right,
                        arguments: right_arguments,
                    },
                ) => {
                    if self.apart.apart(left, right) {
                        if left.name != right.name {
                            return (Unified::Separated, None);
                        }
                        if left == right && left_arguments.len() == right_arguments.len() {
                            pending.extend(
                                left_arguments
                                    .iter()
                                    .zip(right_arguments)
                                    .map(|(l, r)| ((one.0, l), (other.0, r))),
                            );
                            continue;
                        }
                    } else if self.collection_apart(&unifier, one, other) {
                        return (Unified::Separated, None);
                    } else if self.injection_kept(left)
                        && self.injection_kept(right)
                        && let (
                            [left_from, left_into],
                            [right_from, right_into],
                            [left_argument],
                            [right_argument],
                        ) = (
                            left.sort_parameters.as_slice(),
                            right.sort_parameters.as_slice(),
                            left_arguments.as_slice(),
                            right_arguments.as_slice(),
                        )
                        && let (Some(a), Some(b), Some(s), Some(t)) = (
                            nullary_sort(left_from),
                            nullary_sort(right_from),
                            nullary_sort(left_into),
                            nullary_sort(right_into),
                        )
                        && s == t
                        && self.sorts.below(a, s)
                        && self.sorts.below(b, s)
                    {
                        if a == b {
                            pending.push(((one.0, left_argument), (other.0, right_argument)));
                            continue;
                        }
                        if !self.common_lower_sort(a, b) {
                            return (Unified::Separated, None);
                        }
                    } else if self.injection_apart(left, right) || self.injection_apart(right, left)
                    {
                        return (Unified::Separated, None);
                    }
                    leave(format!(
                        "{} against {}",
                        Printer::compact().print_pattern(one.1),
                        Printer::compact().print_pattern(other.1)
                    ));
                }
                (
                    Pattern::DomainValue {
                        sort: left_sort,
                        value: left_value,
                    },
                    Pattern::DomainValue {
                        sort: right_sort,
                        value: right_value,
                    },
                ) => match self.domain_values_one(
                    (left_sort, left_value.as_bytes()),
                    (right_sort, right_value.as_bytes()),
                ) {
                    Some(true) => {}
                    Some(false) => return (Unified::Separated, None),
                    None if self.hookless_apart(left_sort, right_sort) => {
                        hookless.get_or_insert_with(|| {
                            format!(
                                "{} against {}",
                                Printer::compact().print_pattern(one.1),
                                Printer::compact().print_pattern(other.1)
                            )
                        });
                    }
                    None => leave(format!(
                        "{} against {}",
                        Printer::compact().print_pattern(one.1),
                        Printer::compact().print_pattern(other.1)
                    )),
                },
                _ => leave(format!(
                    "{} against {}",
                    Printer::compact().print_pattern(one.1),
                    Printer::compact().print_pattern(other.1)
                )),
            }
        }
        let unified = match undecided {
            Some(why) => Unified::Undecided(why),
            None => Unified::Unifier(unifier),
        };
        (unified, hookless)
    }

    /// Whether two domain values of sorts `left` and `right`, not one term (so of different
    /// decoded strings, KORE decoding a string literal's escapes at parse), are of one sort in
    /// kk:t440-hookless-token-dv's scope ([`Self::hookless_valued`], and no sort declaration of
    /// that name carries a hook): there they share no element under the readings holding its
    /// sentence (a), `distinct-texts` and `distinct-elements`, and may under `unconstrained` and
    /// `every-string-one-element`. kk:t405-hook-attribute (D), which separates such values under
    /// every reading, holds only at a hooked sort ([`Self::domain_values_one`]).
    fn hookless_apart(&self, left: &Sort, right: &Sort) -> bool {
        left == right
            && nullary_sort(left).is_some_and(|name| {
                self.hookless_valued.contains(name) && self.sorts.declared.get(name) == Some(&None)
            })
    }

    /// Whether `one` and `other` share no element as a hooked collection's unit against a
    /// non-empty collection of its sort ([`Self::unify`]).
    fn collection_apart(&self, unifier: &Unifier<'_>, one: Sided<'_>, other: Sided<'_>) -> bool {
        let part = |pattern: Sided<'_>| match unifier.resolve(pattern).1 {
            Pattern::Application { symbol, .. } => self.collections.get(symbol.name.as_str()),
            _ => None,
        };
        let non_empty = |pattern: Sided<'_>, sort: &str| -> bool {
            let mut pending = vec![pattern];
            while let Some(pattern) = pending.pop() {
                let pattern = unifier.resolve(pattern);
                let Pattern::Application { symbol, arguments } = pattern.1 else {
                    continue;
                };
                match self.collections.get(symbol.name.as_str()) {
                    Some((CollectionPart::Element, at)) if *at == sort => return true,
                    Some((CollectionPart::Concatenation, at)) if *at == sort => {
                        pending.extend(arguments.iter().map(|argument| (pattern.0, argument)));
                    }
                    _ => {}
                }
            }
            false
        };
        [(one, other), (other, one)].into_iter().any(|(unit, collection)| {
            matches!(part(unit), Some((CollectionPart::Unit, sort)) if non_empty(collection, sort))
        })
    }

    /// The pairs [`Self::unify`] unifies for `equation` and `sibling`: their head arguments
    /// position by position, and each membership `\in(L, P)` among the conjuncts (`\and`,
    /// nested) of either premise as `L = P`. `None` where their arguments are not as many.
    fn argument_pairs<'p>(
        equation: &EquationAxiom<'p>,
        sibling: &EquationAxiom<'p>,
    ) -> Option<Vec<(Sided<'p>, Sided<'p>)>> {
        if equation.arguments.len() != sibling.arguments.len() {
            return None;
        }
        let mut pairs: Vec<(Sided<'_>, Sided<'_>)> = equation
            .arguments
            .iter()
            .zip(sibling.arguments)
            .map(|(one, other)| ((0, one), (1, other)))
            .collect();
        for (side, axiom) in [(0, equation), (1, sibling)] {
            let mut conjuncts = vec![axiom.premise];
            while let Some(conjunct) = conjuncts.pop() {
                match conjunct {
                    Pattern::And { arguments, .. } => conjuncts.extend(arguments),
                    Pattern::In { left, right, .. } => {
                        pairs.push(((side, left.as_ref()), (side, right.as_ref())));
                    }
                    _ => {}
                }
            }
        }
        Some(pairs)
    }

    /// Whether the instance `injection` is the text's one sort injection at a pair `A < S` of the
    /// written subsort relation closed under transitivity: where kk:t399-inj-coherence-convention
    /// makes it one-to-one and kk:t401-inj-ctor-distinct sets its terms apart from the
    /// constructors its scope selects (none with several sort injections,
    /// kk:t841-several-sort-injections (4)). Layer 1's reading of an injection, less the
    /// instances the equated-instance no-model guard withholds ([`Scan::equation`]: a sentence
    /// equating the instance's terms with a constructor's, a variable's or an injection's
    /// contradicts t399 and t401, which no sentence narrows; withheld here, that instance alone,
    /// until the precise no model, INJNOMODEL, is given). The guard only adds refusals.
    fn injection_kept(&self, injection: &Symbol) -> bool {
        if self.injection.is_some_and(|name| injection.name == name)
            && let [from, into] = injection.sort_parameters.as_slice()
            && let (Some(from), Some(into)) = (nullary_sort(from), nullary_sort(into))
        {
            self.sorts.below(from, into) && !self.apart.every.ties(injection)
        } else {
            false
        }
    }

    /// Whether `pattern` is built only from element variables and, at every depth, applications
    /// of constructors Layer 1 keeps apart from every constructor and injective
    /// ([`Apart::unequated`]) or of a kept injection ([`Self::injection_kept`]): APART, never
    /// the free set, which is existence only (k-rust-a8's audit, FREEGEN-3b A).
    fn apart_built(&self, pattern: &Pattern) -> bool {
        match pattern {
            Pattern::Variable(variable) => variable.kind == VariableKind::Element,
            Pattern::Application { symbol, arguments } => {
                (self.apart.unequated(symbol) || self.injection_kept(symbol))
                    && arguments.iter().all(|argument| self.apart_built(argument))
            }
            _ => false,
        }
    }

    /// Whether the argument tuples `one` and `other` (variables named apart) may share an
    /// instance in some model: their unification is not decided separated ([`Self::unify`]),
    /// which reads Layer 1 only.
    fn share_instance(&self, one: &[&Pattern], other: &[&Pattern]) -> bool {
        one.len() != other.len()
            || !matches!(
                self.unify(
                    one.iter()
                        .zip(other)
                        .map(|(one, other)| ((0, *one), (1, *other)))
                        .collect()
                )
                .0,
                Unified::Separated
            )
    }

    /// Whether `equation` and `sibling`, two equation axioms of one function, are decided apart:
    /// their marks' numbers both read and different (kk:t12-eq-priority-owise [ruling.kore]: the
    /// later applies only where the earlier does not), or their argument patterns separated
    /// ([`Self::unify`]). A requires is left out, so requires-separated siblings do not count.
    fn separated(&self, equation: &EquationAxiom<'_>, sibling: &EquationAxiom<'_>) -> bool {
        if let (Some(one), Some(other)) = (equation.number(), sibling.number())
            && one != other
        {
            return true;
        }
        Self::argument_pairs(equation, sibling)
            .is_some_and(|pairs| matches!(self.unify(pairs).0, Unified::Separated))
    }

    /// Whether `injection` and `constructor`, the heads of two applications, share no element as
    /// an injection `inj{A, S}` and a constructor of `S` (kk:t401-inj-ctor-distinct [ruling] (1),
    /// k-rust-a8's ruling of 2026-12-05): the text declares one sort injection (else
    /// kk:t841-several-sort-injections (4)), `A < S` in the written subsort relation closed under
    /// transitivity (kk:t399-inj-coherence-convention [ruling.kore] (4)), and the constructor is
    /// one t401's scope selects: a constructor Layer 1 keeps at that instance
    /// ([`Apart::constructor`]: no function, equated by no idem or unit law nor any variable or
    /// left side), not `anywhere{}()`, whose declared result
    /// sort is `S`.
    fn injection_apart(&self, injection: &Symbol, constructor: &Symbol) -> bool {
        if self.injection.is_some_and(|name| injection.name == name)
            && let [from, into] = injection.sort_parameters.as_slice()
            && let (Some(from), Some(into)) = (nullary_sort(from), nullary_sort(into))
        {
            self.injection_kept(injection)
                && self.sorts.below(from, into)
                && self.apart.constructor(constructor)
                && !self.anywhere.contains(constructor.name.as_str())
                && self
                    .constructors
                    .get(constructor.name.as_str())
                    .and_then(|sort| nullary_sort(sort))
                    == Some(into)
        } else {
            false
        }
    }

    /// Whether two domain values are one value, by their canonical texts
    /// (kk:t405-hook-attribute (D)): `Some(true)` where they are, `Some(false)` where they are
    /// two values, which share no element; `None` where that is not read here. Read only at one
    /// nullary sort hooked by a builtin domain (`INT.Int`, `BOOL.Bool`, `STRING.String`,
    /// `BYTES.Bytes`, `FLOAT.Float`) and for texts that are values of it
    /// ([`k_rust_domain::validate_text`]); a hookless token sort's values are
    /// kk:t440-hookless-token-dv's open point. The canonical text ([`k_rust_domain::canonical_text`])
    /// is one text per value: `07` and `7` one integer, `1.0`, `1.00` and `1.0p53x11` one Float,
    /// every `NaN` of a format one, `0.0` and `-0.0` two; a string literal's escapes are read at
    /// parse, so `"\x41"` and `"A"` have one payload.
    fn domain_values_one(
        &self,
        (left_sort, left): (&Sort, &[u8]),
        (right_sort, right): (&Sort, &[u8]),
    ) -> Option<bool> {
        if left_sort != right_sort {
            return None;
        }
        let name = nullary_sort(left_sort)?;
        let sort = NullarySort(name);
        let hook = self.sorts.declared.get(name).copied().flatten()?;
        let kind = k_rust_domain::DomainKind::of_declared_sort(&sort, false, Some(hook))?;
        if !matches!(
            kind,
            k_rust_domain::DomainKind::Int
                | k_rust_domain::DomainKind::Bool
                | k_rust_domain::DomainKind::String
                | k_rust_domain::DomainKind::Bytes
                | k_rust_domain::DomainKind::Float
        ) {
            return None;
        }
        let canonical = |value: &[u8]| -> Option<Vec<u8>> {
            k_rust_domain::validate_text(kind, &sort, value).ok()?;
            Some(
                k_rust_domain::canonical_text(kind, &sort, value)
                    .map_or_else(|| value.to_vec(), String::into_bytes),
            )
        };
        Some(canonical(left)? == canonical(right)?)
    }

    /// Whether some written sort is below or equal to both `one` and `other` in the written
    /// subsort relation.
    fn common_lower_sort(&self, one: &str, other: &str) -> bool {
        self.sorts.common_lower(one, other)
    }
}

impl<'p> Unifier<'p> {
    /// `pattern` with its element variable's binding read through, repeatedly.
    fn resolve(&self, mut pattern: Sided<'p>) -> Sided<'p> {
        while let (side, Pattern::Variable(variable)) = pattern
            && let Some(bound) = self.bindings.get(&(side, variable))
        {
            pattern = *bound;
        }
        pattern
    }

    /// Whether `variable` occurs in `pattern` under the bindings.
    fn occurs(&self, variable: (u8, &Variable), pattern: Sided<'p>) -> bool {
        let mut pending = vec![pattern];
        while let Some(pattern) = pending.pop() {
            let (side, pattern) = self.resolve(pattern);
            match pattern {
                Pattern::Variable(other) => {
                    if (side, other) == variable {
                        return true;
                    }
                }
                Pattern::Application { arguments, .. }
                | Pattern::AssociativeApplication { arguments, .. }
                | Pattern::And { arguments, .. }
                | Pattern::Or { arguments, .. } => {
                    pending.extend(arguments.iter().map(|argument| (side, argument)));
                }
                _ => {}
            }
        }
        false
    }

    /// Whether `one` and `other` are one term under the bindings: one variable of one side, or
    /// one symbol at the same sort parameters applied to such terms, or one domain value.
    fn same(&self, one: Sided<'p>, other: Sided<'p>) -> bool {
        let mut pending = vec![(one, other)];
        while let Some((one, other)) = pending.pop() {
            let (one, other) = (self.resolve(one), self.resolve(other));
            match (one.1, other.1) {
                (Pattern::Variable(left), Pattern::Variable(right)) => {
                    if (one.0, left) != (other.0, right) {
                        return false;
                    }
                }
                (
                    Pattern::Application {
                        symbol: left,
                        arguments: left_arguments,
                    },
                    Pattern::Application {
                        symbol: right,
                        arguments: right_arguments,
                    },
                ) if left == right && left_arguments.len() == right_arguments.len() => {
                    pending.extend(
                        left_arguments
                            .iter()
                            .zip(right_arguments)
                            .map(|(l, r)| ((one.0, l), (other.0, r))),
                    );
                }
                (Pattern::DomainValue { .. }, Pattern::DomainValue { .. }) => {
                    if one.1 != other.1 {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

/// The tie class of the theory of `modules`: the symbols whose applications an equation or a
/// convention law may make one set with a term of another spelling, so that no pattern applying
/// them is decided by its spelling alone. It is the tied generators ([`tied_generators`],
/// k-rust-a8's rule of 2026-12-05, the one notion shared with the no-junk bound's free generators
/// and KRS's LAWGUARD tie items, kore.k section 3, `tiedBy`), together with two clauses kept from
/// OVLAP-2 that only add symbols, so the class is never smaller than either:
/// - a symbol heading the LEFT side of an equation of the theory not marked
///   `simplification{}()`, no erratum, in the forms [`equation_sides`] reads, whatever the other
///   side: the equation gives its terms the other side's element. For a generator this is
///   [`tied_generators`]'s clause (a) (`c(X) = h(X)`: `h`'s own equations may make `c(t)` another
///   generator's element, and then both `f(c(Y)) = ..` and `f(b()) = ..` apply there); the
///   clause adds here the symbols that are no generator: a function (`h() = c()` ties `h`) and an
///   `anywhere{}()` head such as `seq` with `a ; S = S`;
/// - a symbol whose declaration carries a convention law's attribute (`assoc`, `comm`, `idem`,
///   `unit`) or `overload`/`symbol-overload`, or that such an attribute of any sentence names (a
///   unit law's unit, an overload's members), generator or not.
///
/// [`tied_generators`] adds what OVLAP-2's class lacked: a generator heading the RIGHT side of an
/// equation whose other side is headed by another generator, a variable, a connective or a
/// domain value (`c() = d()` ties `d`; `K = c(K, e())` ties `c`). A function-headed other side
/// leaves the generator free, so the prelude's `append(kseq(K, KS), T) = kseq(K, append(KS, T))`
/// does not tie `kseq`.
#[cfg(test)]
fn tie_class<'m>(
    definition: &Definition,
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
) -> BTreeSet<&'m str> {
    let declared = declarations(modules);
    let shared = SharedText::build(definition, errata_declarations, modules, &declared);
    tie_class_with(errata_declarations, modules, &declared, &shared)
}

fn tie_class_with<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    declared: &BTreeMap<&'m str, Declared<'m>>,
    shared: &SharedText<'m>,
) -> BTreeSet<&'m str> {
    // A pattern decided by its spelling is decided apart from the other spellings, an
    // apartness claim: for a constructor or an injection the class reads Layer 1 only
    // ([`Apart`]; k-rust-a8's audit, FREEGEN-3b A), never the free set, which is existence
    // only. A constructor Layer 1 does not keep apart from every one is in the class; an
    // injection is read per instance where the class is consulted
    // ([`equated_argument_sentences`], [`Separators::injection_kept`]). The whitelist's ties
    // are kept for the other generators, which only adds.
    let mut tied: BTreeSet<&'m str> = shared
        .tied_generators
        .names()
        .into_iter()
        .filter(|name| {
            declared.get(name).is_none_or(|declared| {
                !has_attribute(declared.attributes, "constructor")
                    && !has_attribute(declared.attributes, "sortInjection")
            })
        })
        .collect();
    let apart = shared.apart();
    tied.extend(declared.iter().filter_map(|(name, declared)| {
        (has_attribute(declared.attributes, "constructor") && !apart.unequated_name(name))
            .then_some(*name)
    }));
    for module in modules {
        for sentence in &module.sentences {
            let attributes = match sentence {
                Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } => {
                    if !has_attribute(attributes, "simplification")
                        && errata::matching_in(errata_declarations, sentence).is_none()
                        && let Some((left, _)) = equation_sides(pattern)
                        && let Some(head) = side_head(left)
                    {
                        tied.insert(head);
                    }
                    attributes
                }
                Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } => {
                    if LAWS.iter().any(|law| has_attribute(attributes, law)) {
                        tied.insert(symbol.name.as_str());
                    }
                    attributes
                }
                _ => continue,
            };
            for law in LAWS {
                if let Some(named) = attribute(attributes, law) {
                    tied.extend(
                        applied_symbols(named)
                            .into_iter()
                            .filter(|name| *name != law),
                    );
                }
            }
        }
    }
    tied
}

/// The head `t` of the right side of `symbol`'s one equation axiom, where that axiom applies at
/// some valuation, its right side is one element there, and the no-confusion of `general` and `t`
/// is written at every argument ([`written_equality_sentences`]'s chain).
///
/// The equation is the theory's only axiom `\implies(P, \equals(symbol(X1, .., Xk), R))`, with:
/// - no `priority`, `owise`, `simplification`, `concrete` or `symbolic` attribute, so that no
///   restriction of equation axioms by their numbers (kk:t12-eq-priority-owise) narrows it, and
///   it is a sentence of the theory rather than a claim (kk:t217-simp-ens);
/// - the `Xi` pairwise distinct element variables;
/// - `P` a conjunction (`\and`, nested) of `\top` and of memberships `\in(Xi, Pi)`, one at most
///   for each `Xi`, each `Pi` free of the `Xi` and one element at every valuation of its own
///   variables ([`written_one_element`]): the arguments' memberships kompile writes, with no
///   requires and no ensures;
/// - `R` the right side, alone or as `\and(R, \top)`, an application of `t` that is one element
///   at every valuation ([`written_one_element`]).
///
/// At a valuation of `P`'s other variables (every carrier is non-empty), each `Pi` is one
/// element, and taking each `Xi` with a membership to be that element makes `P` the whole
/// carrier. The implication holds at every valuation, so there `symbol(X1, .., Xk)` is `R`'s set,
/// one element. That valuation is the one the overload axiom's `Vi` take: they are pairwise
/// distinct variables, so it is one of its valuations.
fn equation_value_apart<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    shared: &SharedText<'_>,
    symbol: &str,
    general: &str,
) -> Option<&'m str> {
    let mut equations = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter(|sentence| errata::matching_in(errata_declarations, sentence).is_none())
        .filter_map(|sentence| {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                return None;
            };
            let Pattern::Implies { left, right, .. } = pattern.as_ref() else {
                return None;
            };
            let Pattern::Equals {
                left: applied,
                right: value,
                ..
            } = right.as_ref()
            else {
                return None;
            };
            let Pattern::Application {
                symbol: head,
                arguments,
            } = applied.as_ref()
            else {
                return None;
            };
            (head.name == symbol).then_some((
                attributes,
                left.as_ref(),
                head,
                arguments,
                value.as_ref(),
            ))
        });
    let (attributes, premise, head, arguments, value) = equations.next()?;
    if equations.next().is_some()
        || [
            "priority",
            "owise",
            "simplification",
            "concrete",
            "symbolic",
        ]
        .iter()
        .any(|key| has_attribute(attributes, key))
        || !head.sort_parameters.is_empty()
    {
        return None;
    }
    let mut bound = BTreeSet::new();
    if !distinct_variables(arguments, &mut bound) {
        return None;
    }
    let mut conjuncts = vec![premise];
    let mut members = BTreeSet::new();
    while let Some(conjunct) = conjuncts.pop() {
        match conjunct {
            Pattern::Top { .. } => {}
            Pattern::And {
                arguments: inner, ..
            } => conjuncts.extend(inner),
            Pattern::In { left, right, .. } => {
                let Pattern::Variable(member) = left.as_ref() else {
                    return None;
                };
                if !bound.contains(member)
                    || !members.insert(member)
                    || mentions(right, &bound)
                    || !shared.written_one_element(right)
                {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let value = match value {
        Pattern::And {
            arguments: parts, ..
        } => match parts.as_slice() {
            [value, Pattern::Top { .. }] => value,
            _ => return None,
        },
        value => value,
    };
    let Pattern::Application {
        symbol: through, ..
    } = value
    else {
        return None;
    };
    (shared.written_one_element(value) && shared.apart_everywhere(general, &through.name))
        .then_some(through.name.as_str())
}

/// The literals [`written_injectivity_sentences`] values a variable of a hooked sort at, by the
/// sort's hook: elements of the sort (kk:t405-hook-attribute D), each two of them different
/// values ([ruling.kore] (3)). The integers include a negative one, so that two roots of one
/// square are among them.
const PROBE_LITERALS: [(&str, &[&str]); 3] = [
    ("INT.Int", &["0", "1", "-1", "2"]),
    ("BOOL.Bool", &["true", "false"]),
    ("STRING.String", &["a", "b"]),
];

/// The most valuations [`written_injectivity_sentences`] tries at one equality.
const PROBE_VALUATIONS: usize = 64;

/// The entries [`written_injectivity_sentences`] names beside [`WRITTEN_FACTS_ENTRY`] where its
/// witness's two arguments are two domain values of a hooked sort, which kk:t405-hook-attribute
/// states apart ([ruling.kore] (3)), written alone.
const HOOKED_VALUES_APART: &[&str] = &["kk:t405-hook-attribute"];

/// As [`HOOKED_VALUES_APART`], where the two values are each under the injection of a subsort the
/// text writes, which kk:t399-inj-coherence-convention states one-to-one ([ruling] (3)), so the
/// two injected values are apart by both entries.
const INJECTED_VALUES_APART: &[&str] =
    &["kk:t399-inj-coherence-convention", "kk:t405-hook-attribute"];

/// The written equalities that leave the text no model against a written injectivity sentence
/// (kk:t836-written-facts-no-denotation, its clause (g) and reason (6g)).
///
/// It applies to an axiom of the theory that carries no simplification attribute and is, under
/// any `\forall` prefix, `\equals(k(T1, .., Tn), R)` in either orientation, where:
/// - `k`'s injectivity sentence is written ([`written_injectivity`]):
///   `\implies(\and(k(X1, .., Xn), k(Y1, .., Yn)), k(\and(X1, Y1), .., \and(Xn, Yn)))`;
/// - every variable of the equality is at a sort hooked to a builtin domain with probe literals
///   ([`PROBE_LITERALS`], at most [`PROBE_VALUATIONS`] valuations);
/// - at two valuations `v` and `w` at those literals, `R` takes one value with an element
///   ([`shared_value`]): the same domain values, under the same symbols, each of which has a
///   written one-value sentence at its sort parameters;
/// - and at some position `i`, `Ti` at `v` and at `w` are apart ([`apart_value`]): two domain
///   values of a hooked sort the backend proves different, alone or each under the injection of
///   a subsort the text writes.
///
/// Why no model satisfies them. The equality holds at every valuation, so `k(T[v])` and `k(T[w])`
/// are the one set `R` denotes at both, which has an element `x`. `k(T[v])` is the union of
/// `k(u)` over the tuples `u` of elements of the `Tj[v]` (an application is its symbol's
/// interpretation extended pointwise to sets), so `x` is in `k(u)` for some such `u`, and in
/// `k(u')` for some `u'` of the `Tj[w]`. At position `i` the two elements lie in two sets that
/// share none, so they differ, and their meet is empty. The injectivity sentence at `X = u`,
/// `Y = u'` puts `x` into `k` applied with the empty set at position `i`, which is empty.
///
/// Each premise is a fact every model has, so no reading is taken. The equality, the injectivity
/// sentence and the one-value sentences are written sentences. A domain value [`ground_value`]
/// gives is reached by the text's equations and the hooks' values alone, with no claim
/// (kk:t405-hook-attribute A, D; kk:t217-simp-ens). Two domain values of a hooked sort the
/// backend proves different are two elements (kk:t405-hook-attribute [ruling.kore] (3)). An
/// injection along a written subsort is one-to-one (kk:t399-inj-coherence-convention [ruling]
/// (3), a settled convention). A valuation that would need anything else is not tried, so the
/// sentence is found only where decided false; a probe that finds no pair says nothing.
///
/// The ids. The two arguments' apartness is no written sentence but those conventions', so the
/// answer names them beside t836 (t836's naming line, KCore with k-rust-a8, 2026-12-05: an entry
/// that supplies an apartness the no model uses is named): kk:t405-hook-attribute for two domain
/// values of a hooked sort, and kk:t399-inj-coherence-convention as well where the witness's
/// argument at the apart position is those values under an injection
/// ([`FalseSentence::apartness`]).
fn written_injectivity_sentences(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
    shared: &SharedText<'_>,
    claims: &BTreeSet<&str>,
) -> Vec<FalseSentence> {
    let theory = &shared.theory;
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if has_attribute(attributes, "simplification")
                || errata::matching_in(errata_declarations, sentence).is_some()
            {
                continue;
            }
            let mut body = pattern.as_ref();
            while let Pattern::Forall { body: inner, .. } = body {
                body = inner;
            }
            let Pattern::Equals { left, right, .. } = body else {
                continue;
            };
            let probe = Probe {
                loaded,
                claims,
                theory,
                modules,
            };
            let witness = [
                (left.as_ref(), right.as_ref()),
                (right.as_ref(), left.as_ref()),
            ]
            .into_iter()
            .find_map(|(applied, value)| {
                let Pattern::Application { symbol, .. } = applied else {
                    return None;
                };
                if !theory
                    .iter()
                    .any(|axiom| written_injectivity(axiom, symbol))
                {
                    return None;
                }
                probe.shared_value_apart(applied, value)
            });
            let Some((witness, apartness)) = witness else {
                continue;
            };
            found.push(FalseSentence {
                form: UndecidedForm::WrittenInjectivityShared,
                entry: WRITTEN_FACTS_ENTRY,
                ingredient: None,
                apartness,
                sentence: format!(
                    "the written equality {} of the module {}",
                    Printer::compact().print_pattern(pattern),
                    module.name
                ),
                witness,
            });
        }
    }
    found
}

/// What [`written_injectivity_sentences`] reads a valuation's values by.
struct Probe<'a> {
    loaded: &'a BackendDefinition,
    claims: &'a BTreeSet<&'a str>,
    theory: &'a [&'a Pattern],
    modules: &'a [&'a Module],
}

impl Probe<'_> {
    /// Two valuations at which `value` takes one value with an element while an argument of
    /// `applied`, an application of a symbol with a written injectivity sentence, is apart at
    /// them ([`written_injectivity_sentences`]), described, with the entries that state the two
    /// arguments apart ([`HOOKED_VALUES_APART`] or [`INJECTED_VALUES_APART`]); `None` where the
    /// probe finds none.
    fn shared_value_apart(
        &self,
        applied: &Pattern,
        value: &Pattern,
    ) -> Option<(String, &'static [&'static str])> {
        let Pattern::Application { symbol, arguments } = applied else {
            return None;
        };
        let (Some(applied_term), Some(value_term)) = (self.internal(applied), self.internal(value))
        else {
            return None;
        };
        let mut variables: Vec<(BackendVariable, Vec<Term>)> = Vec::new();
        for variable in applied_term
            .attributes()
            .variables
            .union(&value_term.attributes().variables)
            .iter()
        {
            variables.push((
                variable.clone(),
                probe_literals(self.loaded, &variable.sort)?,
            ));
        }
        let count = variables.iter().try_fold(1_usize, |count, (_, literals)| {
            count
                .checked_mul(literals.len())
                .filter(|count| *count <= PROBE_VALUATIONS)
        })?;
        // Each valuation where `value` has a shared value, with that value's parts and each
        // argument's apart value and whether it is under an injection.
        type Probed = (Substitution, Vec<Term>, Vec<Option<(Term, bool)>>);
        let mut probed: Vec<Probed> = Vec::new();
        for index in 0..count {
            let mut rest = index;
            let valuation: Substitution = variables
                .iter()
                .map(|(variable, literals)| {
                    let literal = literals[rest % literals.len()].clone();
                    rest /= literals.len();
                    (variable.clone(), literal)
                })
                .collect();
            let Some(parts) = self.shared_value(value, &valuation) else {
                continue;
            };
            let apart = arguments
                .iter()
                .map(|argument| self.apart_value(argument, &valuation))
                .collect();
            probed.push((valuation, parts, apart));
        }
        let print = |term: &Term| {
            Printer::compact().print_pattern(&k_rust_backend::externalize::term(term))
        };
        probed
            .iter()
            .enumerate()
            .find_map(|(at, (one, parts, apart))| {
                probed[at + 1..]
                    .iter()
                    .find_map(|(other, other_parts, other_apart)| {
                        if parts != other_parts {
                            return None;
                        }
                        let (position, apartness) = apart
                            .iter()
                            .zip(other_apart)
                            .enumerate()
                            .find_map(|(position, pair)| match pair {
                                (Some((first, injected)), Some((second, _)))
                                    if first.structurally_distinct_after_normalization(second) =>
                                {
                                    // One argument pattern, so injected at both valuations or
                                    // at neither.
                                    Some((
                                        position,
                                        if *injected {
                                            INJECTED_VALUES_APART
                                        } else {
                                            HOOKED_VALUES_APART
                                        },
                                    ))
                                }
                                _ => None,
                            })?;
                        let (applied_one, applied_other) = (
                            substitute(&applied_term, one),
                            substitute(&applied_term, other),
                        );
                        let (value_one, value_other) =
                            (substitute(&value_term, one), substitute(&value_term, other));
                        Some((
                            format!(
                                "at {} = {} and {} = {}, one value with an element by the text's \
                             equations, the hooks' values and written one-value sentences, while \
                             argument {} of {} takes two values apart, so the written injectivity \
                             of {} puts that element into an application to the empty set",
                                print(&applied_one),
                                print(&value_one),
                                print(&applied_other),
                                print(&value_other),
                                position + 1,
                                symbol.name,
                                symbol.name,
                            ),
                            apartness,
                        ))
                    })
            })
    }

    /// The parts of the one value with an element `pattern` takes at `valuation`, where it has
    /// one: a domain value of a hooked sort [`ground_value`] gives it, or an application of a
    /// symbol, at its sort parameters, whose one-value sentence is written, to such values. Two
    /// valuations with equal parts give `pattern` one value: the same elements under the same
    /// symbols, each of which has exactly one element at elements.
    fn shared_value(&self, pattern: &Pattern, valuation: &Substitution) -> Option<Vec<Term>> {
        if let Some(value) = self.hooked_value(pattern, valuation) {
            return Some(vec![value]);
        }
        let Pattern::Application { symbol, arguments } = pattern else {
            return None;
        };
        if !self
            .theory
            .iter()
            .any(|axiom| existence_head(axiom) == Some(symbol))
        {
            return None;
        }
        let mut parts = Vec::new();
        for argument in arguments {
            parts.extend(self.shared_value(argument, valuation)?);
        }
        Some(parts)
    }

    /// The value `argument` takes at `valuation` that two valuations are apart by where they give
    /// two such values the backend proves different: a domain value of a hooked sort
    /// [`ground_value`] gives it, or the one it gives the argument of an injection whose subsort
    /// the text writes, which is one-to-one (kk:t399-inj-coherence-convention [ruling] (3)); with
    /// whether it is the latter, the apartness then resting on that convention too.
    fn apart_value(&self, argument: &Pattern, valuation: &Substitution) -> Option<(Term, bool)> {
        match argument {
            Pattern::Application { symbol, arguments } if symbol.is(WellKnownSymbol::Inj) => {
                let ([lesser, greater], [inner]) =
                    (symbol.sort_parameters.as_slice(), arguments.as_slice())
                else {
                    return None;
                };
                written_subsort(self.modules, lesser, greater)
                    .then(|| self.hooked_value(inner, valuation))
                    .flatten()
                    .map(|value| (value, true))
            }
            other => self
                .hooked_value(other, valuation)
                .map(|value| (value, false)),
        }
    }

    /// The domain value of a hooked sort [`ground_value`] gives `pattern` at `valuation`.
    fn hooked_value(&self, pattern: &Pattern, valuation: &Substitution) -> Option<Term> {
        let term = substitute(&self.internal(pattern)?, valuation);
        let value = ground_value(self.loaded, self.claims, &term)?;
        let TermKind::DomainValue { sort, .. } = value.kind() else {
            return None;
        };
        let SortNode::Application { name, .. } = sort.node() else {
            return None;
        };
        self.loaded
            .sorts()
            .get(name)?
            .hook
            .is_some()
            .then_some(value)
    }

    fn internal(&self, pattern: &Pattern) -> Option<Term> {
        self.loaded
            .admit_unverified(pattern, &[])
            .internalize_term()
            .ok()
    }
}

/// The literals of `sort`, a sort declared with a builtin domain's hook, that
/// [`written_injectivity_sentences`] probes ([`PROBE_LITERALS`]), each two of them proved
/// different values.
fn probe_literals(loaded: &BackendDefinition, sort: &BackendSort) -> Option<Vec<Term>> {
    let SortNode::Application { name, .. } = sort.node() else {
        return None;
    };
    let hook = loaded.sorts().get(name)?.hook.as_deref()?;
    let texts = PROBE_LITERALS.iter().find(|(domain, _)| *domain == hook)?.1;
    let mut literals: Vec<Term> = Vec::new();
    for &text in texts {
        let literal = loaded.domain_value(*sort, text).ok()?;
        if !literals
            .iter()
            .all(|other| other.structurally_distinct_after_normalization(&literal))
        {
            return None;
        }
        literals.push(literal);
    }
    Some(literals)
}

/// Whether some axiom of `modules` carries `subsort{lesser, greater}()`: the text writes the
/// subsort.
fn written_subsort(modules: &[&Module], lesser: &Sort, greater: &Sort) -> bool {
    modules
        .iter()
        .flat_map(|module| &module.sentences)
        .any(|sentence| {
            let Sentence::Axiom { attributes, .. } = sentence else {
                return false;
            };
            attributes.0.iter().any(|attribute| {
                matches!(attribute, Pattern::Application { symbol, arguments }
                    if symbol.name == KoreAttribute::Subsort.as_str()
                        && arguments.is_empty()
                        && matches!(symbol.sort_parameters.as_slice(),
                            [one, other] if one == lesser && other == greater))
            })
        })
}

/// Whether `axiom` is `symbol`'s injectivity sentence,
/// `\implies(\and(k(X1, .., Xn), k(Y1, .., Yn)), k(\and(X1, Y1), .., \and(Xn, Yn)))` with `k`
/// `symbol` at its sort parameters and the `Xi` and `Yi` pairwise distinct element variables: at
/// every two argument tuples, what `k` gives both it gives their meet.
fn written_injectivity(axiom: &Pattern, symbol: &Symbol) -> bool {
    let Pattern::Implies { left, right, .. } = axiom else {
        return false;
    };
    let Pattern::And {
        arguments: both, ..
    } = left.as_ref()
    else {
        return false;
    };
    let (
        [
            Pattern::Application {
                symbol: first,
                arguments: ones,
            },
            Pattern::Application {
                symbol: second,
                arguments: others,
            },
        ],
        Pattern::Application {
            symbol: meet,
            arguments: meets,
        },
    ) = (both.as_slice(), right.as_ref())
    else {
        return false;
    };
    let mut seen = BTreeSet::new();
    first == symbol
        && second == symbol
        && meet == symbol
        && ones.len() == others.len()
        && meets.len() == ones.len()
        && distinct_variables(ones, &mut seen)
        && distinct_variables(others, &mut seen)
        && meets
            .iter()
            .zip(ones.iter().zip(others))
            .all(|(meet, (one, other))| {
                matches!(meet, Pattern::And { arguments, .. }
                    if matches!(arguments.as_slice(),
                        [x, y] if (x == one && y == other) || (x == other && y == one)))
            })
}

/// The ids of the claims among the loaded axioms: an evaluation that applies one reads a claim
/// as true, so its value is not what every model gives (kk:t217-simp-ens).
fn claim_ids(loaded: &BackendDefinition) -> BTreeSet<&str> {
    loaded
        .classified_axioms()
        .iter()
        .filter_map(|axiom| match axiom {
            ClassifiedAxiom::Simplification { attributes, .. }
            | ClassifiedAxiom::Ceil { attributes, .. } => Some(attributes.unique_id.as_str()),
            ClassifiedAxiom::Rewrite { .. } | ClassifiedAxiom::Function { .. } => None,
        })
        .collect()
}

/// Whether `pattern` holds an occurrence of one of `variables`, at any depth.
fn mentions(pattern: &Pattern, variables: &BTreeSet<&Variable>) -> bool {
    match pattern {
        Pattern::Variable(variable) => variables.contains(variable),
        Pattern::Application { arguments, .. } => arguments
            .iter()
            .any(|argument| mentions(argument, variables)),
        // Only an element variable or an application reaches here ([`written_one_element`] is
        // asked after); any other form counts as mentioning, so it is never taken.
        _ => true,
    }
}

/// The element variables `arguments` are, where each is one, pairwise distinct among themselves
/// and from `seen`, which they are added to.
fn distinct_variables<'a>(arguments: &'a [Pattern], seen: &mut BTreeSet<&'a Variable>) -> bool {
    arguments.iter().all(|argument| {
        matches!(argument, Pattern::Variable(variable)
            if variable.kind == VariableKind::Element && seen.insert(variable))
    })
}

/// Whether `axiom` is `\exists Val. \equals(Val, symbol(V1, .., Vk))`, in either orientation,
/// `Val` and the `Vi` distinct element variables, at a `symbol` without sort parameters: `symbol`
/// has exactly one element at every argument.
fn written_existence(axiom: &Pattern, symbol: &str) -> bool {
    existence_head(axiom).is_some_and(|head| head.name == symbol && head.sort_parameters.is_empty())
}

/// The symbol, with its sort parameters, whose one-value sentence `axiom` is,
/// `\exists Val. \equals(Val, symbol(V1, .., Vk))` in either orientation, `Val` and the `Vi`
/// distinct element variables.
fn existence_head(axiom: &Pattern) -> Option<&Symbol> {
    let Pattern::Exists { variable, body, .. } = axiom else {
        return None;
    };
    let Pattern::Equals { left, right, .. } = body.as_ref() else {
        return None;
    };
    let one = |value: &Pattern, application: &'_ Pattern| {
        let Pattern::Variable(value) = value else {
            return false;
        };
        let Pattern::Application { arguments, .. } = application else {
            return false;
        };
        let mut seen = BTreeSet::from([value]);
        value == variable.as_ref()
            && value.kind == VariableKind::Element
            && distinct_variables(arguments, &mut seen)
    };
    [(left, right), (right, left)]
        .into_iter()
        .find(|(value, application)| one(value, application))
        .and_then(|(_, application)| match application.as_ref() {
            Pattern::Application { symbol, .. } => Some(symbol),
            _ => None,
        })
}

/// Whether `axiom` is `\not(\and(x, y))` with `x` and `y` applications of `one` and `other`, in
/// either order, without sort parameters, whose arguments are pairwise distinct element
/// variables: the two share no element at any pair of arguments.
fn apart_everywhere(axiom: &Pattern, one: &str, other: &str) -> bool {
    let Pattern::Not { argument, .. } = axiom else {
        return false;
    };
    let Pattern::And { arguments, .. } = argument.as_ref() else {
        return false;
    };
    let [first, second] = arguments.as_slice() else {
        return false;
    };
    let (
        Pattern::Application {
            symbol: first,
            arguments: first_arguments,
        },
        Pattern::Application {
            symbol: second,
            arguments: second_arguments,
        },
    ) = (first, second)
    else {
        return false;
    };
    let mut seen = BTreeSet::new();
    first.sort_parameters.is_empty()
        && second.sort_parameters.is_empty()
        && distinct_variables(first_arguments, &mut seen)
        && distinct_variables(second_arguments, &mut seen)
        && ((first.name == one && second.name == other)
            || (first.name == other && second.name == one))
}

/// The instances of the sort-parametric symbol `name`, of `arity` sort parameters, that a no-junk
/// sentence of the generators' heads `heads` does not list, named; `None` where it lists every
/// one. A sort-parametric declaration abbreviates the family of its instances, each a symbol of
/// its own signature (kore-syntax.md:307, 326), and one carrying `constructor{}()` is a generator
/// at each (kk:t396-ctor-attribute-alone (14), its sort-parametric constructors bullet, KCore's
/// ruling of 2026-12-05 on PARPROBE, edge (b)): a disjunct `h{A}(..)` lists the instance `h{A}`
/// and no other. The instances range over the text's sorts, `sorts`, where those are finitely many
/// (`None` where a sort is declared with sort parameters, whose instances are not: then no
/// listing is whole). A disjunct at a sort variable of the axiom lists, at each instance of the
/// axiom, the one instance it names there, so it lists no instance at every instance: it is not
/// counted.
fn unlisted_instances(
    name: &str,
    arity: usize,
    heads: &[&Symbol],
    sorts: Option<&[Sort]>,
) -> Option<String> {
    let listed: BTreeSet<&[Sort]> = heads
        .iter()
        .filter(|head| head.name == name)
        .map(|head| head.sort_parameters.as_slice())
        .collect();
    let Some(sorts) = sorts.filter(|sorts| !sorts.is_empty()) else {
        return Some(format!(
            "{name}, sort-parametric at sorts not all declared, at the instances it does not list"
        ));
    };
    let listed_at_sorts = listed
        .iter()
        .filter(|instance| instance.iter().all(|sort| sorts.contains(sort)))
        .count();
    let instances = u32::try_from(arity)
        .ok()
        .and_then(|arity| sorts.len().checked_pow(arity));
    if instances == Some(listed_at_sorts) {
        return None;
    }
    // Some instance is unlisted: name the first few, in the order of `sorts`. Each step past a
    // listed instance, so at most `listed.len()` steps pass before the first is found.
    let mut named = Vec::new();
    let mut index = vec![0usize; arity];
    'instances: loop {
        let instance: Vec<Sort> = index.iter().map(|&at| sorts[at].clone()).collect();
        if !listed.contains(instance.as_slice()) {
            named.push(format!(
                "{name}{{{}}}",
                instance
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
            if named.len() == 3 {
                break;
            }
        }
        for position in (0..arity).rev() {
            index[position] += 1;
            if index[position] < sorts.len() {
                continue 'instances;
            }
            index[position] = 0;
        }
        break;
    }
    Some(format!(
        "{}, instances of the sort-parametric {name} it does not list",
        named.join(", ")
    ))
}

/// The first axiom of the theory of `module` in `definition` that the load sets aside and no
/// reader reads ([`UndecidedForm::ConstructorAxiomUnread`]), found as [`read_sentences`] finds
/// it, by the same test (`unread_constructor_axioms`). A route that loads the definition and
/// answers without reading the text (`read_sentences`) refuses the load where there is one
/// (`crate::backend::Backend::refuse_unread_set_aside`; k-rust-a8's ruling of 2026-12-05, lane
/// NJROUTES): the load builds no rule from such an axiom, so a run there would answer in a theory
/// without the sentence, a value the sentence may contradict. A route that reads the text needs
/// no such gate: the form is among its refusals.
///
/// Such a route runs none of the readers that decide a sentence ([`no_value_sentences`]), so
/// an axiom only they read (`\not(\ceil(c(..)))`, which gives `c(..)` no value) is unread there
/// and found here too; the sentences the forms read as written (no-junk listings, no-confusion,
/// injectivity, a `\top` operand) are not.
#[must_use]
pub fn unread_set_aside_axiom(definition: &Definition, module: &str) -> Option<UndecidedSentence> {
    let modules = closure(definition, module);
    let declarations = declarations(&modules);
    let errata_declarations = errata::Declarations::indexed(definition);
    unread_constructor_axioms(&errata_declarations, &modules, &declarations, false)
        .into_iter()
        .next()
        .map(|(found, _)| found)
}

/// The axioms that the load sets aside ([`k_rust_backend::rule::constructor_axiom_set_aside`])
/// and that no reader of the text reads ([`constructor_axiom_read`]), no erratum leaving them
/// out: each found ([`UndecidedForm::ConstructorAxiomUnread`], lane NJUNREAD). The load builds
/// no rule from such an axiom, so where no reader takes it nothing meets what it states with the
/// other sentences. Each carries `constructor{}()`: one without it is set aside only where it is
/// a no-junk listing ([`no_junk_heads`]'s predicate, k-rust-a8's ruling (b) of 2026-12-05,
/// NOJUNKFORM-2), which every no-junk reader reads; any other the load refuses. `deciding` says
/// whether the readers that decide a sentence ([`no_value_sentences`]) run beside this one.
fn unread_constructor_axioms<'m>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'m Module],
    declarations: &BTreeMap<&'m str, Declared<'m>>,
    deciding: bool,
) -> Vec<Found> {
    let mut found = Vec::new();
    let apart = Apart::of(errata_declarations, modules, declarations);
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if !k_rust_backend::rule::constructor_axiom_set_aside(pattern, attributes)
                || errata::matching_in(errata_declarations, sentence).is_some()
                || constructor_axiom_read(pattern, attributes, &apart, deciding)
            {
                continue;
            }
            found.push((
                UndecidedSentence {
                    form: UndecidedForm::ConstructorAxiomUnread,
                    sentence: format!(
                        "the axiom {} of the module {}, which carries constructor{{}}() and \
                         which neither the load nor any whole-text reader reads",
                        Printer::compact().print_pattern(pattern),
                        module.name
                    ),
                },
                None,
            ));
        }
    }
    found
}

/// Whether a reader of the text reads `pattern`, an axiom the load sets aside for its
/// `constructor{}()` or its no-junk shape ([`unread_constructor_axioms`]), each shape by what it
/// states:
/// - an `\or`: the no-junk sentence ([`no_junk_heads`], with or without a `\bottom` operand), or
///   an `\or` one of whose operands is `\top` at its sort, which denotes the whole carrier at
///   every valuation and so holds in every model (introduction-to-matching-logic.tex:679,
///   :704-715): it states nothing (kompile writes it at a sort with domain values);
/// - a `\not`: a no-confusion sentence `\not(\and(f(X1, .., Xn), g(Y1, .., Ym)))`, `f` and `g`
///   two symbols, the `Xi` and `Yj` pairwise distinct element variables: without sort
///   parameters [`apart_everywhere`]'s shape, which the whole-text forms read as written; at
///   sort parameters only where Layer 1 keeps the instances `f` and `g` apart
///   ([`Apart::apart`]), kk:t396-ctor-attribute-alone (4)'s clash gated by its precondition, so
///   that the sentence adds nothing to it. The bare `constructor{}()` is not enough: where the
///   clash is withheld (a function or overload member, an equated pair) the sentence states an
///   apartness no reader holds (FREEGEN-3b's RULE: an apartness reading is APART's);
/// - an `\implies`: the injectivity sentence of its conclusion's head
///   ([`written_injectivity`]), which the whole-text forms read as written;
/// - a `\not` or `\implies` that gives a term no value in a spelling [`no_value_shapes`] finds
///   (`\not(\ceil(c(..)))`, or such a shape under a premise), the axiom no claim
///   (no `simplification{}()`): [`no_value_sentences`] reads it, deciding it false, refusing
///   it, or keeping the run where the term is not surely nonempty (a8's rulings 1 and 3 of
///   2026-12-05, OVLTOP-4d).
///
/// Nothing else: a `\bottom`, an `\or` with another operand (a repeated or free argument, a
/// binder no argument uses), a `simplification{}()` `\or` (a claim, which no reader counts as a
/// confinement), or a `\not` or `\implies` of another shape. So a `constructor{}()` `\or` one of
/// whose operands lists no generator's whole image is refused, never skipped (k-rust-a8's ruling
/// of 2026-12-05, lane NOJUNKFORM: a loaded-but-unread spelling is a gap, read it or refuse).
/// Where `deciding` is false, [`no_value_sentences`] does not run, and the no-value shapes are
/// unread too.
fn constructor_axiom_read(
    pattern: &Pattern,
    attributes: &Attributes,
    apart: &Apart<'_>,
    deciding: bool,
) -> bool {
    let no_value = || {
        if !deciding {
            return false;
        }
        let mut shapes = Vec::new();
        no_value_shapes(pattern, true, &mut shapes);
        !shapes.is_empty() && !has_attribute(attributes, "simplification")
    };
    match pattern {
        Pattern::Or { .. } => {
            no_junk_heads(pattern, attributes).is_some()
                || or_operands(pattern).is_some_and(|(sort, operands)| {
                    operands
                        .iter()
                        .any(|operand| matches!(operand, Pattern::Top { sort: own } if own == sort))
                })
        }
        Pattern::Not { .. } | Pattern::Implies { .. } if no_value() => true,
        Pattern::Not { argument, .. } => {
            let Pattern::And { arguments, .. } = argument.as_ref() else {
                return false;
            };
            let [
                Pattern::Application { symbol: first, .. },
                Pattern::Application { symbol: second, .. },
            ] = arguments.as_slice()
            else {
                return false;
            };
            first.name != second.name
                && if first.sort_parameters.is_empty() && second.sort_parameters.is_empty() {
                    apart_everywhere(pattern, &first.name, &second.name)
                } else {
                    apart.apart(first, second) && apart_at_distinct_variables(arguments)
                }
        }
        Pattern::Implies { right, .. } => {
            matches!(right.as_ref(), Pattern::Application { symbol, .. }
                if written_injectivity(pattern, symbol))
        }
        _ => false,
    }
}

/// Whether the two applications `arguments` take pairwise distinct element variables, all of
/// them, as arguments.
fn apart_at_distinct_variables(arguments: &[Pattern]) -> bool {
    let mut seen = BTreeSet::new();
    arguments.iter().all(|application| {
        matches!(application, Pattern::Application { arguments, .. }
            if distinct_variables(arguments, &mut seen))
    })
}

/// The sentence of the theory of `module` in `definition` that the class form
/// ([`UndecidedForm::WrittenEqualityApart`]) decides false under one reading alone, with that
/// reading, where the form decides none under every reading (`finite_carrier::class_verdicts`):
/// a class written equal and apart whose element rests on `functional{}()` alone
/// (kk:t397-functional-attribute-alone's `functional-axiom`), or two zero tokens of one Float
/// format made one set (`written-sign` of float-zero-literal-sign). Not among
/// [`read_sentences`]'s, which hold under every reading: a run answers it by the reading it
/// takes (`direct_answer`).
#[must_use]
pub fn written_class_apart_resting(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
) -> Option<(FalseSentence, ParameterReading)> {
    let modules = closure(definition, module);
    let errata_declarations = errata::Declarations::indexed(definition);
    finite_carrier::written_class_apart_resting(&errata_declarations, loaded, &modules)
}

/// The entry that states a symbol's one value at every argument from `function{}()` together
/// with `total{}()` (settled, form means; its statement and reason (5): a fact giving the symbol
/// no value at some argument leaves the text no model; its widened class, reason (7)).
const TOTAL_FUNCTION_ENTRY: &str = "kk:t465-total-with-function";

/// The most instances of a `KEQUAL.ite` symbol's sort parameters at the text's sorts
/// [`hook_silence`] reads; a symbol with more is not read, and so never found.
const ITE_INSTANCES: usize = 1 << 16;

/// A hooked symbol of the text's own whose one-value fact its hook contradicts at some argument
/// under the reading `hook-carries` of hook-at-declared-sort ([`hook_silence`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HookSilence {
    /// The symbol, by its KORE name.
    pub symbol: String,
    /// Its hook.
    pub hook: String,
    /// The entries whose statements each deny the model: kk:t836-written-facts-no-denotation's
    /// (its clause (c)) where a written sentence states the one value, and
    /// kk:t465-total-with-function's where `function{}()` with `total{}()` does, both where both
    /// do, and t836's (c) where `functional{}()` alone does under
    /// kk:t397-functional-attribute-alone's `functional-axiom` ([`one_value_fact`]).
    pub entries: BTreeSet<&'static str>,
    /// Where the hook's operation gives the symbol no value.
    pub silence: String,
    /// What gives the symbol exactly one value at every argument.
    pub one_value: String,
    /// The one value rests on kk:t397-functional-attribute-alone's reading `functional-axiom` of
    /// `functional-attribute-meaning`: `functional{}()` alone states it, at every found symbol
    /// ([`hook_silence`]), so the no model rests on that reading beside `hook-carries`.
    pub functional_axiom: bool,
}

impl fmt::Display for HookSilence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "the symbol {} is hooked {}, whose operation at the declared sorts gives it no value \
             {}, while {} gives it exactly one value at every argument",
            self.symbol, self.hook, self.silence, self.one_value
        )
    }
}

/// The first hooked symbol of the theory of `module` in `definition` whose hook gives it no value
/// at some argument under the reading `hook-carries` of hook-at-declared-sort, while a fact of
/// the text gives it exactly one value at every argument: under that reading the text has no
/// model (kk:t207-hook-result-sort (7); the fact's entry, [`HookSilence::entries`]). `None` where
/// none is found.
///
/// Under `hook-carries` a hooked symbol is its hook's operation at its declared sorts: its value
/// at an argument is the operation's value there where that is an element of its result sort,
/// and it has none where the operation is undefined or its value lies outside the result sort.
/// Every carrier is nonempty (introduction-to-matching-logic.tex:704-707), so a sort of
/// arguments at which the operation is silent holds one. Two silences are read, from the
/// declaration and the written sorts alone, never from a run, so they hold whether or not a
/// sentence applies the symbol:
///
/// - an argument position the operation is defined only at builtin values
///   (`k_rust_backend::builtin::defined_only_at_builtin_values`), declared at a sort with no sort
///   hook that lies in no written subsort pair: no element of it is a builtin value;
/// - `KEQUAL.ite`, at an instance of its sort parameters at the text's sorts whose condition sort
///   carries `BOOL.Bool`'s hook, with a branch at a sort that is not its result sort and is in no
///   subsort order with it: at that branch's condition the operation's value is the branch's
///   argument, no element of the result sort.
///
/// Each such argument fails kk:t405-hook-attribute [ruling.kore] (2)'s test (at the instance,
/// kk:t454-sort-parametric-hook-signature [ruling.kore] (2)), so it is t207 (7)'s point: under its
/// other reading, `rest`, the hook states nothing there and the symbol keeps its models. The
/// one-value facts are the symbol's written one-value sentence covering every instance
/// (kk:t836-written-facts-no-denotation) and `function{}()` together with `total{}()`, with sort
/// parameters or none ([`TOTAL_FUNCTION_ENTRY`]), whether or not `functional{}()` is declared
/// too, each fact's entry named ([`one_value_fact`]), and, where neither holds, `functional{}()`
/// under kk:t397-functional-attribute-alone's `functional-axiom` ([`HookSilence::functional_axiom`]).
/// No no-junk sentence and no constructor of a branch's sort is needed: the silence asks only
/// that the branch's sort, the result sort and the condition's `BOOL.Bool` sort hold an element,
/// which every carrier does. `total{}()` alone (kk:t464's point) or `function{}()` alone is not
/// read: neither states at least one value.
///
/// Where several symbols are found, the no model rests on the fewest readings: the symbols whose
/// one value rests on no reading are read, each one's entries named, and the symbols whose one
/// value is `functional{}()`'s under t397 are read only where no other is found (there the no
/// model rests on t397 too, and their entries are named).
#[must_use]
pub fn hook_silence(definition: &Definition, module: &str) -> Option<HookSilence> {
    let modules = closure(definition, module);
    let errata_declarations = errata::Declarations::indexed(definition);
    let theory = theory_axioms(&errata_declarations, &modules);
    let sorts = WrittenSorts::of(&modules);
    let found: Vec<HookSilence> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| {
            let Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                result_sort,
                attributes,
                ..
            } = sentence
            else {
                return None;
            };
            let hook = attribute_string(attributes, "hook")?;
            let silence = argument_outside_domain(hook, argument_sorts, &sorts).or_else(|| {
                branch_outside_result(hook, symbol, argument_sorts, result_sort, &sorts)
            })?;
            let (entries, one_value, functional_axiom) =
                one_value_fact(&theory, symbol, attributes)?;
            Some(HookSilence {
                symbol: symbol.name.clone(),
                hook: hook.to_owned(),
                entries,
                silence,
                one_value,
                functional_axiom,
            })
        })
        .collect();
    // A symbol whose one value rests on no reading states the no model without t397's reading,
    // so where one is found the symbols resting on it are not read.
    let reading_free = found.iter().any(|silence| !silence.functional_axiom);
    let mut read = found
        .into_iter()
        .filter(|silence| !reading_free || !silence.functional_axiom);
    // Every entry whose statement denies the model at some read symbol names the no model, so
    // the first symbol's account carries the union of all the read symbols' entries.
    let mut first = read.next()?;
    for other in read {
        first.entries.extend(other.entries);
    }
    Some(first)
}

/// The entries that each, by itself, state the no model beside a silence of `symbol`'s hook, and
/// the facts that give `symbol`, declared with `attributes`, exactly one value at every argument
/// of every instance ([`hook_silence`]), where one does, and whether the one value rests on
/// kk:t397-functional-attribute-alone's `functional-axiom`. Two facts are read that rest on no
/// reading:
///
/// - a written one-value sentence covering every instance: kk:t836-written-facts-no-denotation's
///   (c);
/// - `function{}()` with `total{}()` on the declaration: [`TOTAL_FUNCTION_ENTRY`]'s
///   (kk:t465-total-with-function, its widened class, reason (7)), at a symbol with sort
///   parameters too: a declaration with sort parameters declares one symbol for each instance
///   (kk:t454-sort-parametric-hook-signature [ruling.kore] (2)), and its attributes are each
///   instance's, so every instance carries the two attributes and the one value they state.
///
/// The entries are named as a run's contradicted one value names them
/// (`crate::direct_answer::total_entries`, KCore's naming ruling, a8 2026-12-05, Q-K2): each
/// fact's entry, both where both hold. A hook's silence is never an equation's `ensures`, so
/// kk:t190-eq-ens-total is not named. t465 is named where it holds since every silence
/// [`hook_silence`] reads falls at a tuple of elements at the symbol itself (every carrier is
/// nonempty, introduction-to-matching-logic.tex:704-707), not through an empty argument: there
/// the attributes' at-least part and the hook's no value contradict each other.
///
/// The `function{}()` with `total{}()` fact holds with `functional{}()` declared too (KCore,
/// 2026-12-04, lane FINCARRIER-4, Q-F3): function's at-most part
/// (kk:t244-eq-many-valued-no-functional) and total's at-least part (user_manual.md:546-551) hold
/// verbatim with `functional{}()` present, and no reading of kk:t397-functional-attribute-alone
/// sets either sentence aside, so the fact rests on no t397 reading.
///
/// Where neither holds, `functional{}()` on the declaration is read under t397's reading
/// `functional-axiom` of `functional-attribute-meaning` (the registry's decided default): the
/// attribute states the one-value axiom, exactly one value at every argument, of every instance
/// as `function{}()` with `total{}()` does. Its entry is t836's (c), the entry of a stated one
/// value against a no value (`crate::direct_answer::total_entries`'s `functional{}()` alone
/// row), and the one value rests on that reading (the third component). Under t397's other
/// reading the attribute states nothing and `function{}()` beside it at most one value, which
/// the hook's no value does not contradict, so the no model rests on the reading (KRS control
/// c5447, a8 and KCore, 2026-12-05).
fn one_value_fact(
    theory: &[&Pattern],
    symbol: &Symbol,
    attributes: &Attributes,
) -> Option<(BTreeSet<&'static str>, String, bool)> {
    let every_instance = |parameters: &[Sort]| {
        let mut seen = BTreeSet::new();
        parameters
            .iter()
            .all(|parameter| matches!(parameter, Sort::Variable(name) if seen.insert(name)))
    };
    let written_sentence = theory.iter().any(|axiom| {
        existence_head(axiom)
            .is_some_and(|head| head.name == symbol.name && every_instance(&head.sort_parameters))
    });
    let bare = |key: &str| {
        attributes.0.iter().any(|attribute| {
            matches!(attribute, Pattern::Application { symbol, arguments }
                if symbol.name == key && arguments.is_empty())
        })
    };
    let total_attribute = bare("function") && bare("total");
    let functional_axiom = !written_sentence && !total_attribute && bare("functional");
    let one_value = match (written_sentence, total_attribute) {
        (false, false) if functional_axiom => {
            "functional{}() under kk:t397-functional-attribute-alone's reading functional-axiom"
        }
        (false, false) => return None,
        (true, false) => "its written one-value sentence",
        (false, true) => "function{}() together with total{}()",
        (true, true) => "its written one-value sentence and function{}() together with total{}()",
    };
    let facts = crate::backend::OneValueFactsOutput {
        total_attribute,
        written_sentence,
        functional_axiom,
        by_condition: false,
    };
    Some((
        crate::direct_answer::total_entries(Some(&facts))
            .iter()
            .copied()
            .collect(),
        one_value.to_owned(),
        functional_axiom,
    ))
}

/// The text's written sorts as [`hook_silence`] reads them: each declared sort with no sort
/// parameter, with its sort hook if it carries one, and the written subsort pairs between such
/// sorts.
struct WrittenSorts<'a> {
    declared: BTreeMap<&'a str, Option<&'a str>>,
    pairs: BTreeSet<(&'a str, &'a str)>,
    predecessors: BTreeMap<&'a str, Vec<&'a str>>,
    common_lower: std::cell::RefCell<BTreeMap<String, BTreeMap<String, bool>>>,
}

impl<'a> WrittenSorts<'a> {
    fn of(modules: &[&'a Module]) -> Self {
        let mut sorts = WrittenSorts {
            declared: BTreeMap::new(),
            pairs: BTreeSet::new(),
            predecessors: BTreeMap::new(),
            common_lower: Default::default(),
        };
        for sentence in modules.iter().flat_map(|module| &module.sentences) {
            match sentence {
                Sentence::SortDeclaration {
                    name,
                    parameters,
                    attributes,
                    ..
                } if parameters.is_empty() => {
                    sorts
                        .declared
                        .insert(name.as_str(), attribute_string(attributes, "hook"));
                }
                Sentence::Axiom { attributes, .. } => {
                    for attribute in &attributes.0 {
                        if let Pattern::Application { symbol, arguments } = attribute
                            && symbol.name == KoreAttribute::Subsort.as_str()
                            && arguments.is_empty()
                            && let [lesser, greater] = symbol.sort_parameters.as_slice()
                            && let (Some(lesser), Some(greater)) =
                                (nullary_sort(lesser), nullary_sort(greater))
                        {
                            sorts.pairs.insert((lesser, greater));
                        }
                    }
                }
                _ => {}
            }
        }
        for &(lesser, greater) in &sorts.pairs {
            sorts.predecessors.entry(greater).or_default().push(lesser);
        }
        sorts
    }

    /// A common lower sort is either endpoint or a declared nullary sort. The paths
    /// to it may pass through undeclared intermediate sorts.
    fn common_lower(&self, one: &str, other: &str) -> bool {
        if one == other {
            return true;
        }
        let (one, other) = if one < other {
            (one, other)
        } else {
            (other, one)
        };
        if let Some(&found) = self
            .common_lower
            .borrow()
            .get(one)
            .and_then(|row| row.get(other))
        {
            return found;
        }
        let left = self.lower_sorts(one);
        let right = self.lower_sorts(other);
        let found = left.contains(other)
            || right.contains(one)
            || left
                .intersection(&right)
                .any(|sort| self.declared.contains_key(sort));
        self.common_lower
            .borrow_mut()
            .entry(one.to_owned())
            .or_default()
            .insert(other.to_owned(), found);
        found
    }

    fn lower_sorts(&self, greater: &str) -> BTreeSet<&'a str> {
        let mut reached = BTreeSet::new();
        let mut pending = self.predecessors.get(greater).cloned().unwrap_or_default();
        while let Some(sort) = pending.pop() {
            if reached.insert(sort) {
                pending.extend(self.predecessors.get(sort).into_iter().flatten().copied());
            }
        }
        reached
    }

    /// Whether `sort` is declared with no sort hook and lies in no written subsort pair.
    fn unhooked_alone(&self, sort: &str) -> bool {
        self.declared.get(sort) == Some(&None)
            && !self
                .pairs
                .iter()
                .any(|(lesser, greater)| *lesser == sort || *greater == sort)
    }

    /// Whether `lesser` is below `greater` by a chain of written subsort pairs.
    fn below(&self, lesser: &str, greater: &str) -> bool {
        let mut reached = BTreeSet::from([greater]);
        let mut pending = vec![greater];
        while let Some(sort) = pending.pop() {
            for &predecessor in self.predecessors.get(sort).into_iter().flatten() {
                if reached.insert(predecessor) {
                    if predecessor == lesser {
                        return true;
                    }
                    pending.push(predecessor);
                }
            }
        }
        false
    }
}

/// The name of `sort` where it is a sort with no argument.
fn nullary_sort(sort: &Sort) -> Option<&str> {
    match sort {
        Sort::Application { name, arguments } if arguments.is_empty() => Some(name.as_str()),
        _ => None,
    }
}

/// Where `hook`'s operation is silent at an argument position declared at a sort that holds no
/// builtin value ([`hook_silence`]'s first form).
fn argument_outside_domain(
    hook: &str,
    argument_sorts: &[Sort],
    sorts: &WrittenSorts<'_>,
) -> Option<String> {
    argument_sorts
        .iter()
        .enumerate()
        .find_map(|(position, sort)| {
            let sort = nullary_sort(sort)?;
            (sorts.unhooked_alone(sort)
                && k_rust_backend::builtin::defined_only_at_builtin_values(
                    hook,
                    argument_sorts.len(),
                    position,
                ))
            .then(|| {
                format!(
                    "at any argument whose argument {} is an element of {sort}, which carries no \
                     sort hook and lies in no subsort pair, so that it is no builtin value, the \
                     only arguments {hook} is defined at there",
                    position + 1
                )
            })
        })
}

/// Where `KEQUAL.ite`, the hook of `symbol` declared at `argument_sorts` and `result_sort`, is
/// silent at an instance of the symbol's sort parameters at the text's sorts, its value a branch
/// outside the result sort ([`hook_silence`]'s second form).
fn branch_outside_result<'s>(
    hook: &str,
    symbol: &'s Symbol,
    argument_sorts: &'s [Sort],
    result_sort: &'s Sort,
    sorts: &WrittenSorts<'s>,
) -> Option<String> {
    let [condition, then_branch, else_branch] = argument_sorts else {
        return None;
    };
    if hook != "KEQUAL.ite" {
        return None;
    }
    let parameters: Vec<&str> = symbol
        .sort_parameters
        .iter()
        .filter_map(|parameter| match parameter {
            Sort::Variable(name) => Some(name.as_str()),
            Sort::Application { .. } => None,
        })
        .collect();
    let candidates: Vec<&str> = sorts.declared.keys().copied().collect();
    let instances = candidates
        .len()
        .checked_pow(u32::try_from(parameters.len()).ok()?)?;
    if instances > ITE_INSTANCES {
        return None;
    }
    (0..instances).find_map(|index| {
        let mut assignment = BTreeMap::new();
        let mut rest = index;
        for parameter in &parameters {
            assignment.insert(*parameter, candidates[rest % candidates.len()]);
            rest /= candidates.len();
        }
        let at = |sort: &'s Sort| -> Option<&'s str> {
            match sort {
                Sort::Variable(name) => assignment.get(name.as_str()).copied(),
                Sort::Application { .. } => nullary_sort(sort),
            }
        };
        let (condition, then_sort, else_sort, result) = (
            at(condition)?,
            at(then_branch)?,
            at(else_branch)?,
            at(result_sort)?,
        );
        if sorts.declared.get(condition) != Some(&Some("BOOL.Bool")) {
            return None;
        }
        [(then_sort, "true", 2), (else_sort, "false", 3)]
            .into_iter()
            .find(|(branch, _, _)| {
                *branch != result && !sorts.below(branch, result) && !sorts.below(result, branch)
            })
            .map(|(branch, value, position)| {
                format!(
                    "at its instance ({condition}, {then_sort}, {else_sort}) : {result} and a \
                     condition {value}, where the operation's value is its argument {position}, \
                     an element of {branch}, a sort that is not {result} and is in no subsort \
                     order with it"
                )
            })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    #[test]
    fn cancelled_run_watch_compilation_can_be_retried() {
        use k_rust_backend::stop::{CancellationToken, StopCause};

        let empty_watch = || CompiledRunWatch {
            coverage_met: Vec::new(),
            static_run_met: Vec::new(),
            static_unfree: None,
            start_unfree: Vec::new(),
        };
        let cache = RunWatchCache::default();
        let token = CancellationToken::new();
        let cancelled = token.scope(|| {
            cache.read("MAIN", || {
                token.cancel();
                Ok(empty_watch())
            })
        });
        assert!(matches!(cancelled, Err(StopCause::Cancelled)));

        let first = cache.read("MAIN", || Ok(empty_watch())).unwrap();
        let reused = cache
            .read("MAIN", || panic!("compiled a cached module twice"))
            .unwrap();
        assert!(Arc::ptr_eq(&first, &reused));
    }

    #[test]
    fn indexed_common_lower_sorts_match_written_paths() {
        let vertices = ["A", "B", "C"];
        let endpoints = ["A", "B", "C", "undeclared"];
        for edges in 0..(1 << 9) {
            let pairs = vertices
                .into_iter()
                .flat_map(|from| vertices.into_iter().map(move |to| (from, to)))
                .enumerate()
                .filter_map(|(index, edge)| (edges & (1 << index) != 0).then_some(edge))
                .collect::<BTreeSet<_>>();
            for mask in 0..(1 << 3) {
                let mut sorts = WrittenSorts {
                    declared: vertices
                        .into_iter()
                        .enumerate()
                        .filter_map(|(index, sort)| {
                            (mask & (1 << index) != 0).then_some((sort, None))
                        })
                        .collect(),
                    pairs: pairs.clone(),
                    predecessors: BTreeMap::new(),
                    common_lower: Default::default(),
                };
                for &(lesser, greater) in &sorts.pairs {
                    sorts.predecessors.entry(greater).or_default().push(lesser);
                }
                for one in endpoints {
                    for other in endpoints {
                        let written_below = |lower, upper| {
                            let mut reached = BTreeSet::from([lower]);
                            let mut pending = vec![lower];
                            while let Some(sort) = pending.pop() {
                                for &(from, to) in &pairs {
                                    if from == sort && reached.insert(to) {
                                        if to == upper {
                                            return true;
                                        }
                                        pending.push(to);
                                    }
                                }
                            }
                            false
                        };
                        assert_eq!(sorts.below(one, other), written_below(one, other));
                        let at_or_below =
                            |lower, upper| lower == upper || written_below(lower, upper);
                        let reference = sorts
                            .declared
                            .keys()
                            .copied()
                            .chain([one, other])
                            .any(|lower| at_or_below(lower, one) && at_or_below(lower, other));
                        assert_eq!(
                            sorts.common_lower(one, other),
                            reference,
                            "{pairs:?}, {mask}, {one}, {other}"
                        );
                    }
                }
            }
        }
    }

    /// The tied generators ([`tied_generators`]) and the tie class ([`tie_class`]) of the module
    /// `M` with the sort `S`, the symbol declarations `declarations`, the function
    /// `append(S, S)` and the axioms `sentences`.
    fn ties_in(declarations: &str, sentences: &str) -> (Vec<String>, Vec<String>) {
        let text = format!(
            r#"[]
module M
  sort SortS{{}} []
{declarations}
  symbol Lblappend{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [function{{}}(), functional{{}}()]
{sentences}
endmodule []
"#
        );
        let definition = parse_definition(&text).unwrap();
        let modules = closure(&definition, "M");
        let errata_declarations = errata::Declarations::indexed(&definition);
        let names = |set: BTreeSet<&str>| set.into_iter().map(str::to_owned).collect();
        let declared = super::declarations(&modules);
        (
            names(tied_generators(&definition, &errata_declarations, &modules, &declared).names()),
            names(tie_class(&definition, &errata_declarations, &modules)),
        )
    }

    /// The tied generators ([`tied_generators`]) of the module `M` whose sort `S` has the
    /// constructors `c(S)`, `c0`, `b` and `kseq(S, S)`, the constant constructor `dotk`, and the
    /// functions `h(S)`, `g()` and `append(S, S)`; `sentences` are added to it.
    fn tied(sentences: &str) -> Vec<String> {
        let declarations = r#"  symbol Lblc{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblc0{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblkseq{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lbldotk{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblh{}(SortS{}) : SortS{} [function{}(), functional{}()]
  symbol Lblg{}() : SortS{} [function{}(), functional{}()]"#;
        ties_in(declarations, sentences).0
    }

    /// The tied generators ([`tied_generators`]) and the tie class ([`tie_class`]) of the module
    /// `M` whose sort `S` has the constructors `c`, `d`, `e` and `kseq(S, S)`, the constant
    /// constructor `dotk`, and the functions `h()` and `append(S, S)`; `sentences` are added to
    /// it.
    fn ties(sentences: &str) -> (Vec<String>, Vec<String>) {
        let declarations = r#"  symbol Lblc{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lble{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblcc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblkseq{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lbldotk{}() : SortS{} [constructor{}(), functional{}()]
  symbol Lblh{}() : SortS{} [function{}(), functional{}()]"#;
        ties_in(declarations, sentences)
    }

    /// Clause (a) (e1, 2026-12-05): a generator heading the left side of an equation is tied
    /// whatever the other side. `c(X) = h(X)` beside `h(c0()) = b()` gives `c(c0()) = b()`: two
    /// generator terms one, so `c` is no free generator, though a function heads the other side.
    /// Before the clause `c` read as free. Under the whitelist `b` is tied too: `c(X) = h(X)` is
    /// no equation of a function, so it names `h` outside (d), `h` fails (d) and its right side's
    /// `b` is tied, the other term of that same `c(c0()) = b()`.
    #[test]
    fn a_generator_heading_a_left_side_is_tied_opposite_a_function() {
        let h_at_c0 = r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lblc0{}()), \top{R} ())), \equals{SortS{}, R} (Lblh{}(X0:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []"#;
        let kompiled = format!(
            "{h_at_c0}\n{}",
            r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \top{R} ())), \equals{SortS{}, R} (Lblc{}(X0:SortS{}), \and{SortS{}} (Lblh{}(VarX:SortS{}), \top{SortS{}} ()))) []"#
        );
        assert_eq!(tied(&kompiled), ["Lblb", "Lblc"]);
        let bare = format!(
            "{h_at_c0}\n{}",
            r#"  axiom{R} \equals{SortS{}, R} (Lblc{}(X:SortS{}), Lblh{}(X:SortS{})) []"#
        );
        assert_eq!(tied(&bare), ["Lblb", "Lblc"]);
        // Without the equation at c, h's equation alone ties nothing: b heads its right side
        // opposite h, a function.
        assert!(tied(h_at_c0).is_empty());
    }

    /// A bare `\equals` has no orientation, so both its sides are left sides: `g() = c0()` ties
    /// `c0` though the function `g` heads the other side. kompile's `\implies` shape is oriented:
    /// the same equation there leaves `c0`, on its right side opposite `g`, free.
    #[test]
    fn a_bare_equality_ties_a_generator_on_either_side() {
        assert_eq!(
            tied(r#"  axiom{R} \equals{SortS{}, R} (Lblg{}(), Lblc0{}()) []"#),
            ["Lblc0"]
        );
        assert!(
            tied(
                r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lblg{}(), \and{SortS{}} (Lblc0{}(), \top{SortS{}} ()))) []"#
            )
            .is_empty()
        );
    }

    /// The prelude's append in kompile's shape keeps kseq and dotk free: append heads both left
    /// sides, kseq heads a right side opposite append, a function, and dotk appears only in an
    /// argument's membership.
    #[test]
    fn the_prelude_append_keeps_kseq_and_dotk_free() {
        let tied = tied(
            r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lbldotk{}()), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarT:SortS{}), \top{R} ()))), \equals{SortS{}, R} (Lblappend{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (VarT:SortS{}, \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lblkseq{}(VarK:SortS{}, VarKS:SortS{})), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarT:SortS{}), \top{R} ()))), \equals{SortS{}, R} (Lblappend{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lblkseq{}(VarK:SortS{}, Lblappend{}(VarKS:SortS{}, VarT:SortS{})), \top{SortS{}} ()))) []"#,
        );
        assert!(tied.is_empty(), "{tied:?}");
    }

    /// Two kompiled texts: append, kseq and dotk come out free under the whitelist (kseq in
    /// rewrites, (ii-a); in isSort owise premises, (ii-b); in initKCell's right side, (ii-c)),
    /// and initKCell is named only by initGeneratedTopCell's right side (KCore's question).
    #[test]
    fn kompiled_texts_keep_kseq_and_dotk_free() {
        for (path, main) in [
            (
                "../../kcore/kcore-spec/test/fixtures/kk-t105-concrete-rule/definition.kore",
                "T105-CONCRETE-RULE",
            ),
            (
                "../../krs/semantics/kore/cases/c16-bool-pattern/definition.kompile-7.1.337-haskell.kore",
                "CASE",
            ),
        ] {
            let text =
                std::fs::read_to_string(format!("{}/{path}", env!("CARGO_MANIFEST_DIR"))).unwrap();
            let definition = parse_definition(&text).unwrap();
            let modules = closure(&definition, main);
            let errata_declarations = errata::Declarations::indexed(&definition);
            let declared = declarations(&modules);
            let free = free_generators(&definition, &errata_declarations, &modules, &declared);
            for name in ["kseq", "dotk"] {
                assert!(
                    free.candidates.contains(name) && !free.ties.every.contains(name),
                    "{path}: {name} tied"
                );
            }
            let generators = generators(&errata_declarations, &modules);
            let functions: BTreeSet<&str> = declared
                .iter()
                .filter(|(name, declared)| {
                    has_attribute(declared.attributes, "function") && !generators.contains(*name)
                })
                .map(|(name, _)| *name)
                .collect();
            let namings = Namings::of(&errata_declarations, &modules, &declared, &functions);
            assert!(!namings.blocked.contains("LblinitKCell"), "{path}");
            assert_eq!(
                namings.callers.get("LblinitKCell"),
                Some(&BTreeSet::from(["LblinitGeneratedTopCell"])),
                "{path}"
            );
            // initKCell meets (d) through (ii-c)(1): its one caller, initGeneratedTopCell,
            // meets (d) itself (KCore's question).
            let axioms = equation_axioms(&errata_declarations, &modules);
            // kseq and dotk pass Layer 1's per-pair scan, against every constructor.
            let apart = Apart::of(&errata_declarations, &modules, &declared);
            for name in ["kseq", "dotk"] {
                assert!(
                    apart.scope.contains_key(name)
                        && !apart.every.every.contains(name)
                        && !apart.pairs_by_name.contains_key(name),
                    "{path}: {name} not apart"
                );
            }
            let separators = Separators::with(&definition, &modules, &declared, apart);
            let met = namings.met(&separators, &functions, &axioms);
            for name in ["LblinitGeneratedTopCell", "LblinitKCell", "append"] {
                assert!(met.contains(name), "{path}: {name} fails (d)");
            }
        }
    }

    /// Klop's shape: `append(X, X) = c0()` beside `append(X, c(X)) = b()` are not decided apart
    /// (the occurs check), so append fails (d) and its right sides' generators are tied; `c`,
    /// in `g() = c(g())`'s right side and an argument pattern, stays free. Contrast: the first
    /// equation alone is separated from nothing, yet non-linear (INTERIM), so `c0` is still tied.
    #[test]
    fn klops_shape_ties_its_right_sides() {
        let first = r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarX:SortS{}), \top{R} ()))), \equals{SortS{}, R} (Lblappend{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lblc0{}(), \top{SortS{}} ()))) []"#;
        let rest = r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \and{R} (\in{SortS{}, R} (X1:SortS{}, Lblc{}(VarX:SortS{})), \top{R} ()))), \equals{SortS{}, R} (Lblappend{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\top{R} (), \equals{SortS{}, R} (Lblg{}(), \and{SortS{}} (Lblc{}(Lblg{}()), \top{SortS{}} ()))) []"#;
        assert_eq!(tied(&format!("{first}\n{rest}")), ["Lblb", "Lblc0"]);
        assert_eq!(tied(first), ["Lblc0"]);
    }

    /// A pattern no whitelist form lists ties every generator in it: `\ceil(\and(c0(), b()))`.
    /// Two equations of `h` at one argument with different right sides are not separated, so
    /// `h` fails (d) and ties both right sides; one of them alone ties nothing.
    #[test]
    fn unlisted_and_overlapping_sentences_tie() {
        assert_eq!(
            tied(r#"  axiom{R} \ceil{SortS{}, R} (\and{SortS{}} (Lblc0{}(), Lblb{}())) []"#),
            ["Lblb", "Lblc0"]
        );
        let at_c0 = |value: &str| {
            format!(
                r#"  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortS{{}}, R}} (X0:SortS{{}}, Lblc0{{}}()), \top{{R}} ())), \equals{{SortS{{}}, R}} (Lblh{{}}(X0:SortS{{}}), \and{{SortS{{}}}} ({value}, \top{{SortS{{}}}} ()))) []"#
            )
        };
        assert_eq!(
            tied(&format!("{}\n{}", at_c0("Lblb{}()"), at_c0("Lbldotk{}()"))),
            ["Lblb", "Lbldotk"]
        );
        assert!(tied(&at_c0("Lblb{}()")).is_empty());
    }

    /// (ii-a): a `\rewrites` axiom is listed, a written `\next` is not.
    #[test]
    fn a_written_next_ties_and_a_rewrite_does_not() {
        assert!(
            tied(
                r#"  axiom{} \rewrites{SortS{}} (Lblkseq{}(X:SortS{}, Y:SortS{}), Lbldotk{}()) []"#
            )
            .is_empty()
        );
        assert_eq!(
            tied(
                r#"  axiom{} \implies{SortS{}} (Lblkseq{}(X:SortS{}, Y:SortS{}), \next{SortS{}} (Lbldotk{}())) []"#
            ),
            ["Lbldotk", "Lblkseq"]
        );
    }

    /// Whether the constructors `one` and `other` pass Layer 1's per-pair scan ([`Apart`]) in
    /// [`tied`]'s module, with the declarations `extra` and the axioms `sentences` added.
    fn apart(extra: &str, sentences: &str, one: &str, other: &str) -> bool {
        let text = format!(
            r#"[]
module M
  sort SortS{{}} []
  symbol Lblc{{}}(SortS{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblc0{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblb{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lbldotk{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblh{{}}(SortS{{}}) : SortS{{}} [function{{}}(), functional{{}}()]
  symbol Lblg{{}}() : SortS{{}} [function{{}}(), functional{{}}()]
{extra}
{sentences}
endmodule []
"#
        );
        let definition = parse_definition(&text).unwrap();
        let modules = closure(&definition, "M");
        let errata_declarations = errata::Declarations::indexed(&definition);
        let declared = super::declarations(&modules);
        let symbol = |name: &str| Symbol {
            name: name.to_owned(),
            sort_parameters: Vec::new(),
        };
        Apart::of(&errata_declarations, &modules, &declared).apart(&symbol(one), &symbol(other))
    }

    /// Layer 1's riders (k-rust-a8's ruling (d) with KCore's second read, 2026-12-05): each
    /// equates the pair it speaks of, so the clash is withheld there; the pairs no sentence
    /// speaks of stay apart.
    #[test]
    fn layer_one_riders_withhold_the_clash() {
        let oriented = |left: &str, right: &str| {
            format!(
                r#"  axiom{{R}} \implies{{R}} (\top{{R}} (), \equals{{SortS{{}}, R}} ({left}, \and{{SortS{{}}}} ({right}, \top{{SortS{{}}}} ()))) []"#
            )
        };
        assert!(apart("", "", "Lblc0", "Lblb"));
        assert!(apart("", "", "Lblc", "Lblc"));
        // A constructor/constructor equation: the pair, on either side; the right side's `b`
        // stays apart from the constructors the equation does not speak of.
        let pair = oriented("Lblc0{}()", "Lblb{}()");
        assert!(!apart("", &pair, "Lblc0", "Lblb"));
        assert!(!apart("", &pair, "Lblb", "Lblc0"));
        assert!(apart("", &pair, "Lblb", "Lbldotk"));
        // The left-head rider, a function-valued right side included.
        let left = oriented("Lblc{}(X:SortS{})", "Lblh{}(X:SortS{})");
        assert!(!apart("", &left, "Lblc", "Lblb"));
        assert!(!apart("", &left, "Lblc", "Lblc"));
        assert!(apart("", &left, "Lblb", "Lbldotk"));
        // A variable side, on the left or on the right: every constructor.
        let variable = oriented("X:SortS{}", "Lblc0{}()");
        assert!(!apart("", &variable, "Lblc0", "Lbldotk"));
        // A function-value equation counts only where its variable side is bound elsewhere:
        // `g() = X` alone makes the sort one element.
        let variable = oriented("Lblg{}()", "X:SortS{}");
        assert!(!apart("", &variable, "Lblc0", "Lbldotk"));
        let bound = oriented("Lblh{}(X:SortS{})", "X:SortS{}");
        assert!(apart("", &bound, "Lblc0", "Lbldotk"));
        let both = r#"  axiom{R} \equals{SortS{}, R} (X:SortS{}, Y:SortS{}) []"#;
        assert!(!apart("", both, "Lblb", "Lbldotk"));
        // A conditional equation in kompile's ensures position counts.
        let ensures = r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \and{R} (\equals{SortS{}, R} (Lblg{}(), \and{SortS{}} (Lbldotk{}(), \top{SortS{}} ())), \equals{SortS{}, R} (Lblb{}(), Lblc0{}()))) []"#;
        assert!(!apart("", ensures, "Lblb", "Lblc0"));
        assert!(apart("", ensures, "Lbldotk", "Lblc"));
        // t100's unit law: the operation against every constructor, and its unit.
        let unit = r#"  symbol Lblcat{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), unit{}(Lbldotk{}())]"#;
        assert!(!apart(unit, "", "Lblcat", "Lblb"));
        assert!(!apart(unit, "", "Lbldotk", "Lblc0"));
        assert!(apart(unit, "", "Lblb", "Lblc0"));
        // t406's comm: the operation is not injective, though apart from the others.
        let comm = r#"  symbol Lblcat{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), comm{}()]"#;
        assert!(!apart(comm, "", "Lblcat", "Lblcat"));
        assert!(apart(comm, "", "Lblcat", "Lblb"));
        // An injection opposite a constructor withholds that constructor's clash.
        let injection = r#"  symbol Lblinj{}(SortS{}) : SortS{} [sortInjection{}()]"#;
        let at_injection = oriented("Lblinj{}(X:SortS{})", "Lblc0{}()");
        assert!(!apart(injection, &at_injection, "Lblc0", "Lbldotk"));
        // A membership of a function equation's argument variable restricts where it applies
        // and equates nothing, even negated in an owise premise.
        let owise = r#"  axiom{R} \implies{R} (\and{R} (\not{R} (\or{R} (\exists{R} (Y:SortS{}, \and{R} (\top{R} (), \in{SortS{}, R} (X0:SortS{}, Lblc{}(Y:SortS{})))), \bottom{R} ())), \and{R} (\top{R} (), \in{SortS{}, R} (X0:SortS{}, VarK:SortS{}))), \equals{SortS{}, R} (Lblh{}(X0:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []"#;
        assert!(apart("", owise, "Lblc", "Lbldotk"));
        // An overload member and an anywhere{}() symbol are out of the clash.
        let overload = r#"  axiom{R} \top{R} () [overload{}(Lblb{}(), Lblc0{}())]"#;
        assert!(!apart("", overload, "Lblb", "Lbldotk"));
        let anywhere =
            r#"  symbol Lblany{}() : SortS{} [constructor{}(), functional{}(), anywhere{}()]"#;
        assert!(!apart(anywhere, "", "Lblany", "Lbldotk"));
        // A positive \ceil the scan cannot read: every constructor it applies.
        let ceil = r#"  axiom{R} \ceil{SortS{}, R} (\and{SortS{}} (Lblc0{}(), Lblb{}())) []"#;
        assert!(!apart("", ceil, "Lblc0", "Lbldotk"));
        // Ruling 4: a positive application at a predicate position ties what it applies. The
        // `\or` here is no no-junk listing (its second operand lists no generator's image).
        let applied =
            r#"  axiom{R} \or{SortS{}} (Lblc0{}(), \and{SortS{}} (Lblg{}(), \top{SortS{}} ())) []"#;
        assert!(!apart("", applied, "Lblc0", "Lbldotk"));
        assert!(apart("", applied, "Lblb", "Lbldotk"));
        // An exact listing is a no-junk sentence whatever its attributes (NOJUNKFORM-2, ruling
        // (a)): the no-junk readers read it, so it ties nothing here, as one carrying
        // `constructor{}()` never did.
        let listing = r#"  axiom{R} \or{SortS{}} (Lblc0{}(), \bottom{SortS{}} ()) []"#;
        assert!(apart("", listing, "Lblc0", "Lbldotk"));
    }

    /// k-rust-a8's rulings 1 to 3 on FREEGEN-3a's readings (2026-12-05), each with a contrast.
    #[test]
    fn function_value_equations_count_for_nothing_and_laws_keep_their_shape() {
        // Ruling 1: a premise's negated equation is positive, but a function-value equation's
        // premise counts for nothing; under a constructor-headed conclusion the same premise
        // counts (a conditional equation still equates).
        let premise = r#"\not{R} (\equals{SortS{}, R} (Lblc{}(Y:SortS{}), Lblb{}()))"#;
        let function = format!(
            r#"  axiom{{R}} \implies{{R}} ({premise}, \equals{{SortS{{}}, R}} (Lblh{{}}(Y:SortS{{}}), \and{{SortS{{}}}} (Lbldotk{{}}(), \top{{SortS{{}}}} ()))) []"#
        );
        assert!(apart("", &function, "Lblc", "Lblb"));
        assert!(apart("", &function, "Lbldotk", "Lblc0"));
        let constructor = format!(
            r#"  axiom{{R}} \implies{{R}} ({premise}, \equals{{SortS{{}}, R}} (Lblc0{{}}(), \and{{SortS{{}}}} (Lbldotk{{}}(), \top{{SortS{{}}}} ()))) []"#
        );
        assert!(!apart("", &constructor, "Lblc", "Lblb"));
        // The left-head rider still applies where a constructor heads a function-value
        // equation's left side.
        let left = r#"  axiom{R} \implies{R} (\top{R} (), \equals{SortS{}, R} (Lblc0{}(), \and{SortS{}} (Lblg{}(), \top{SortS{}} ()))) []"#;
        assert!(!apart("", left, "Lblc0", "Lblb"));
        // A connective side is unread, no function value: `\or(c0(), dotk()) = b()` makes the
        // three one element (ruling 4's conservative tie); a predicate equation's connectives
        // (kompile's domain sentence) make no element one with another.
        let or = r#"  axiom{R} \implies{R} (\top{R} (), \equals{SortS{}, R} (\or{SortS{}} (Lblc0{}(), Lbldotk{}()), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []"#;
        assert!(!apart("", or, "Lblc0", "Lbldotk"));
        assert!(!apart("", or, "Lblb", "Lblc"));
        let domain = r#"  axiom{R} \implies{R} (\top{R} (), \equals{R, R} (\ceil{SortS{}, R} (Lblh{}(Y:SortS{})), \exists{R} (V:SortS{}, \equals{SortS{}, R} (Y:SortS{}, Lblc{}(V:SortS{}))))) []"#;
        assert!(apart("", domain, "Lblc", "Lblb"));
        // Ruling 2, the no-model guard: `g() = X` with `X` written twice in the value side is
        // still unbound (the occurrence count no longer lets it escape); bound by the premise,
        // it is not.
        let repeated = r#"  axiom{R} \implies{R} (\top{R} (), \equals{SortS{}, R} (Lblg{}(), \and{SortS{}} (X:SortS{}, \and{SortS{}} (X:SortS{}, \top{SortS{}} ())))) []"#;
        assert!(!apart("", repeated, "Lblc0", "Lbldotk"));
        let premised = r#"  axiom{R} \implies{R} (\in{SortS{}, R} (X:SortS{}, Lblc0{}()), \equals{SortS{}, R} (Lblg{}(), \and{SortS{}} (X:SortS{}, \top{SortS{}} ()))) []"#;
        assert!(apart("", premised, "Lblc0", "Lbldotk"));
        // Ruling 3: a written associativity law gives (cat, cat) only; without its attribute
        // the same axiom is an ordinary equation and the left-head rider ties cat.
        let cat =
            r#"  symbol Lblcat{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}()]"#;
        let assoc = |attributes: &str| {
            format!(
                r#"  axiom{{R}} \equals{{SortS{{}}, R}} (Lblcat{{}}(Lblcat{{}}(X:SortS{{}}, Y:SortS{{}}), Z:SortS{{}}), Lblcat{{}}(X:SortS{{}}, Lblcat{{}}(Y:SortS{{}}, Z:SortS{{}}))) [{attributes}]"#
            )
        };
        assert!(!apart(cat, &assoc("assoc{}()"), "Lblcat", "Lblcat"));
        assert!(apart(cat, &assoc("assoc{}()"), "Lblcat", "Lblb"));
        assert!(!apart(cat, &assoc(""), "Lblcat", "Lblb"));
        // idem stays a variable side: the operation against every constructor.
        let idem = r#"  axiom{R} \equals{SortS{}, R} (Lblcat{}(X:SortS{}, X:SortS{}), X:SortS{}) [idem{}()]"#;
        assert!(!apart(cat, idem, "Lblcat", "Lblb"));
    }

    /// `h(X) = c(X)` beside `h(c0()) = b()`: function-value equations only, so Layer 1 keeps `c`
    /// and `b` apart (t396 (4)'s syntactic precondition holds; with the two equations the text
    /// has no model, KCore's nomodel {t396, t836}). h's two equations meet at `c0()` with right
    /// sides `c(c0())` and `b()`, apart there, so `h` fails (d) and the whitelist ties both.
    #[test]
    fn a_function_between_two_constructors_keeps_them_apart_at_layer_one() {
        let h = r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \top{R} ())), \equals{SortS{}, R} (Lblh{}(X0:SortS{}), \and{SortS{}} (Lblc{}(VarX:SortS{}), \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lblc0{}()), \top{R} ())), \equals{SortS{}, R} (Lblh{}(X0:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []"#;
        assert!(apart("", h, "Lblc", "Lblb"));
        assert_eq!(tied(h), ["Lblb", "Lblc"]);
    }

    /// (ii-c): `h(c0()) = b()` named in the right side of `g`, which meets (d), keeps `b` free;
    /// named by `g`'s two overlapping equations, `g` fails (d), so `h` is named and `b` is tied
    /// (with `g`'s own right sides' `c0` and `dotk`).
    #[test]
    fn a_caller_failing_d_names_its_callee() {
        let h = r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lblc0{}()), \top{R} ())), \equals{SortS{}, R} (Lblh{}(X0:SortS{}), \and{SortS{}} (Lblb{}(), \top{SortS{}} ()))) []"#;
        let g = |argument: &str| {
            format!(
                r#"  axiom{{R}} \implies{{R}} (\top{{R}} (), \equals{{SortS{{}}, R}} (Lblg{{}}(), \and{{SortS{{}}}} (Lblh{{}}({argument}), \top{{SortS{{}}}} ()))) []"#
            )
        };
        assert!(tied(&format!("{h}\n{}", g("Lblc0{}()"))).is_empty());
        assert_eq!(
            tied(&format!("{h}\n{}\n{}", g("Lblc0{}()"), g("Lbldotk{}()"))),
            ["Lblb", "Lblc0", "Lbldotk"]
        );
    }

    /// k-rust-a8's tie rule of 2026-12-05 (OVLAP-3): a generator is tied by an equation on either
    /// side whose other side is headed by another generator, a variable, a connective or a domain
    /// value; a function-headed other side leaves it free, unless the generator heads a left side
    /// (clause (a), NJONE-6).
    #[test]
    fn a_generator_is_tied_on_either_side_unless_a_function_heads_the_other() {
        // Both constructors: the right side's d is tied as well as the left side's c.
        let (generators, class) = ties(
            r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lblc{}(), \and{SortS{}} (Lbld{}(), \top{SortS{}} ()))) []"#,
        );
        assert_eq!(generators, ["Lblc", "Lbld"]);
        assert_eq!(class, ["Lblc", "Lbld"]);
        // c5184's written unit law, the variable on the left: cc, on the right only, is tied,
        // and under the whitelist so is e, which occurs in that unlisted sentence (it makes
        // cc(K, e()) one element with K: e is cc's unit there, no free generator). The tie
        // class reads Layer 1 (FREEGEN-3b A): the law equates cc-terms with every term but no
        // e-term with any, so e stays apart from every constructor and out of the class
        // (re-pinned from [cc, e]: the whitelist's tie is existence only).
        let (generators, class) =
            ties(r#"  axiom{R} \equals{SortS{}, R} (K:SortS{}, Lblcc{}(K:SortS{}, Lble{}())) []"#);
        assert_eq!(generators, ["Lblcc", "Lble"]);
        assert_eq!(class, ["Lblcc"]);
        // A domain value on either side.
        let (generators, _) = ties(
            r#"  axiom{R} \equals{SortS{}, R} (Lblc{}(), \dv{SortS{}}("x")) []
  axiom{R} \equals{SortS{}, R} (\dv{SortS{}}("y"), Lbld{}()) []"#,
        );
        assert_eq!(generators, ["Lblc", "Lbld"]);
        // A connective on the other side. Under the whitelist the \or's operands are tied too:
        // c() and d() are one element each, so \or(c(), d()) = e() makes both one with e().
        let (generators, _) = ties(
            r#"  axiom{R} \equals{SortS{}, R} (\or{SortS{}} (Lblc{}(), Lbld{}()), Lble{}()) []"#,
        );
        assert_eq!(generators, ["Lblc", "Lbld", "Lble"]);
        // The prelude's append: kseq heads only right sides opposite append, a function, and
        // dotk only appears in append's argument, so neither is tied; append, heading the left
        // sides, is in the tie class.
        let (generators, class) = ties(
            r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lbldotk{}()), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarT:SortS{}), \top{R} ()))), \equals{SortS{}, R} (Lblappend{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (VarT:SortS{}, \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, Lblkseq{}(VarK:SortS{}, VarKS:SortS{})), \and{R} (\in{SortS{}, R} (X1:SortS{}, VarT:SortS{}), \top{R} ()))), \equals{SortS{}, R} (Lblappend{}(X0:SortS{}, X1:SortS{}), \and{SortS{}} (Lblkseq{}(VarK:SortS{}, Lblappend{}(VarKS:SortS{}, VarT:SortS{})), \top{SortS{}} ()))) []"#,
        );
        assert!(generators.is_empty(), "{generators:?}");
        assert_eq!(class, ["Lblappend"]);
    }

    /// The tie class keeps OVLAP-2's left-side clause beside [`tied_generators`]: a symbol
    /// heading the left side of an equation is tied even where a function heads the other side.
    /// For a constructor (`c() = h()`) [`tied_generators`] now ties it too, by its clause (a)
    /// (re-pinned once for NJONE-6 clause (a): OVLAP-3 had pinned `c` free there); for a
    /// function (`h() = c()`) only the tie class holds it, and `c`, on the right side opposite a
    /// function, stays free.
    #[test]
    fn the_tie_class_keeps_a_left_side_symbol_opposite_a_function() {
        let (generators, class) = ties(
            r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lblc{}(), \and{SortS{}} (Lblh{}(), \top{SortS{}} ()))) []"#,
        );
        assert_eq!(generators, ["Lblc"]);
        assert_eq!(class, ["Lblc"]);
        let (generators, class) = ties(
            r#"  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortS{}, R} (Lblh{}(), \and{SortS{}} (Lblc{}(), \top{SortS{}} ()))) []"#,
        );
        assert!(generators.is_empty(), "{generators:?}");
        assert_eq!(class, ["Lblh"]);
    }

    /// TARGETCYC-2b and TARGETCYC-4a (k-rust-a8's ruling (1) of 2026-12-05): [`constructor_subterm`]'s
    /// path from a term down to its proper subterm steps only through symbols Layer 1 keeps apart
    /// and injective (APART, not the free set), since no term being one element with its own
    /// proper subterm needs every symbol on the path injective and apart.
    /// - The constructor `c`, apart from every one and injective, and the kept `inj{A, S}`
    ///   (kk:t399-inj-coherence-convention, at the written subsort `A < S`) step: `X` is a proper
    ///   subterm of `c(X)` and of `inj{A, S}(w(X))`.
    /// - Each differing only in the tie, they end the path: `d`, heading an equation's left side
    ///   (`d(X) = X`); `p`, carrying `idem{}()` (`p(X, X) = X`); `inj{B, S}`, whose instance an
    ///   equation's left side ties (`inj{B, S}(v(X)) = X`), and `inj{A, S}` beside it stays kept.
    /// - `inj{C, S}`, at no written subsort, ends the path: t399 speaks of none.
    /// - A function `h` ends the path: its value need not be greater than its argument.
    #[test]
    fn a_proper_subterm_path_steps_only_through_apart_injective_symbols() {
        let text = r#"[]
module M
  sort SortS{} []
  sort SortA{} []
  sort SortB{} []
  sort SortC{} []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, inj{SortA{}, SortS{}} (From:SortA{}))) [subsort{SortA{}, SortS{}}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, inj{SortB{}, SortS{}} (From:SortB{}))) [subsort{SortB{}, SortS{}}()]
  symbol Lblu{}(SortS{}) : SortC{} [constructor{}(), functional{}()]
  symbol Lblc{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lbld{}(SortS{}) : SortS{} [constructor{}(), functional{}()]
  symbol Lblp{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), idem{}()]
  symbol Lblw{}(SortS{}) : SortA{} [constructor{}(), functional{}()]
  symbol Lblv{}(SortS{}) : SortB{} [constructor{}(), functional{}()]
  symbol Lblh{}(SortS{}) : SortS{} [function{}(), functional{}()]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \top{R} ())), \equals{SortS{}, R} (Lbld{}(X0:SortS{}), \and{SortS{}} (VarX:SortS{}, \top{SortS{}} ()))) []
  axiom{R} \implies{R} (\and{R} (\top{R} (), \and{R} (\in{SortS{}, R} (X0:SortS{}, VarX:SortS{}), \top{R} ())), \equals{SortS{}, R} (inj{SortB{}, SortS{}} (Lblv{}(X0:SortS{})), \and{SortS{}} (VarX:SortS{}, \top{SortS{}} ()))) []
endmodule []
"#;
        let definition = parse_definition(text).unwrap();
        let modules = closure(&definition, "M");
        let errata_declarations = errata::Declarations::indexed(&definition);
        let declared = declarations(&modules);
        let separators = Separators::of(&definition, &errata_declarations, &modules, &declared);
        let x = parse_pattern("X:SortS{}").unwrap();
        let steps = |whole: &str| {
            constructor_subterm(&parse_pattern(whole).unwrap(), &x, &separators, false)
        };
        assert!(steps("Lblc{}(X:SortS{})"));
        assert!(steps("Lblc{}(Lblc{}(X:SortS{}))"));
        assert!(steps("inj{SortA{}, SortS{}} (Lblw{}(X:SortS{}))"));
        assert!(!steps("X:SortS{}"));
        assert!(!steps("Lbld{}(X:SortS{})"));
        assert!(!steps("Lblc{}(Lbld{}(X:SortS{}))"));
        assert!(!steps("Lblp{}(X:SortS{}, X:SortS{})"));
        assert!(!steps("inj{SortB{}, SortS{}} (Lblv{}(X:SortS{}))"));
        assert!(!steps("inj{SortC{}, SortS{}} (Lblu{}(X:SortS{}))"));
        assert!(!steps("Lblh{}(X:SortS{})"));
    }

    /// Scaling and timing regression test: a realistic multi-hundred-function synthetic K
    /// definition combining a 12-function 6-argument permuting SCC with a 40-layer 20-variant ADT
    /// chain (~1,000+ equations) must finish whole-text analysis and `CompiledRunWatch` promptly
    /// without superlinear blowup.
    #[test]
    fn large_synthetic_definition_scales_promptly() {
        use std::fmt::Write as _;
        use std::time::{Duration, Instant};

        let mut k_src = String::new();
        writeln!(k_src, "module LARGE\n  imports DOMAINS").unwrap();
        writeln!(k_src, "  configuration <k> $PGM:KItem </k>").unwrap();
        write!(k_src, "  syntax Tag ::= \"t0\"").unwrap();
        for i in 1..20 {
            write!(k_src, " | \"t{i}\"").unwrap();
        }
        writeln!(k_src).unwrap();
        writeln!(
            k_src,
            "  syntax Ast ::= aLeaf(Tag) | aPair(Ast, Ast) | aWrap(Tag, Ast)"
        )
        .unwrap();
        writeln!(k_src, "  syntax Node ::= \"nil\" | cons(Node, Node)").unwrap();

        // 40-layer 20-variant ADT chain (~880 equations)
        for f in 0..40 {
            writeln!(k_src, "  syntax Ast ::= step{f}(Ast, Tag) [function, total]").unwrap();
            for t in 0..20 {
                if f == 0 {
                    writeln!(k_src, "  rule step0(aLeaf(t{t}), T) => aLeaf(T)").unwrap();
                } else {
                    let prev = f - 1;
                    writeln!(
                        k_src,
                        "  rule step{f}(aLeaf(t{t}), T) => step{prev}(aLeaf(T), t{t})"
                    )
                    .unwrap();
                }
            }
            if f == 0 {
                writeln!(k_src, "  rule step0(aPair(A, B), T) => aPair(A, B)").unwrap();
                writeln!(k_src, "  rule step0(aWrap(K, A), T) => aWrap(T, A)").unwrap();
            } else {
                let prev = f - 1;
                writeln!(
                    k_src,
                    "  rule step{f}(aPair(A, B), T) => aPair(step{prev}(A, T), step{prev}(B, T))"
                )
                .unwrap();
                writeln!(k_src, "  rule step{f}(aWrap(K, A), T) => step{prev}(A, K)").unwrap();
            }
        }

        // 12-function 6-argument permuting SCC (previously triggered exponential DFS blowup)
        let scc = 12;
        for m in 0..scc {
            let n1 = (m + 1) % scc;
            let n2 = (m + 2) % scc;
            writeln!(
                k_src,
                "  syntax Node ::= p{m}(Node, Node, Node, Node, Node, Node) [function, total]"
            )
            .unwrap();
            writeln!(k_src, "  rule p{m}(nil, _, _, _, _, _) => nil").unwrap();
            writeln!(
                k_src,
                "  rule p{m}(cons(A, B), C, D, E, F, G) => cons(p{n1}(C, D, E, F, G, A), p{n2}(B, C, B, E, F, G))"
            )
            .unwrap();
            writeln!(
                k_src,
                "  rule p{m}(A, B, C, D, E, F) => p{n1}(B, A, D, C, F, E) [owise]"
            )
            .unwrap();
        }

        // 250 additional standalone leaf functions to reach ~300+ functions / >1,200 equations
        for g in 0..250 {
            writeln!(k_src, "  syntax Tag ::= helper{g}(Tag) [function, total]").unwrap();
            writeln!(k_src, "  rule helper{g}(t0) => t1").unwrap();
            writeln!(k_src, "  rule helper{g}(T) => T [owise]").unwrap();
        }
        writeln!(
            k_src,
            "  rule <k> A:Ast => step39(A, helper0(t0)) </k>\nendmodule"
        )
        .unwrap();

        let prelude = crate::builtin::embedded("prelude.md").expect("embedded prelude");
        let mut resolver = |_: &str, required: &str| {
            crate::builtin::embedded(required)
                .ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded_src = crate::outer::load_with_options(
            crate::outer::ResolvedSource::new("large.k", k_src),
            "LARGE",
            &mut resolver,
            &crate::outer::LoadOptions {
                implicit_sources: vec![prelude],
                ..crate::outer::LoadOptions::default()
            },
        )
        .unwrap();
        let compiled = crate::kompile::compile_loaded_definition(
            &loaded_src,
            crate::kompile::CompileOptions::default(),
        )
        .unwrap();
        let definition = parse_definition(&compiled.definition_kore).unwrap();
        let loaded = BackendDefinition::internalize(&definition, "LARGE").unwrap();

        let t_whole = Instant::now();
        let sentences = read_sentences(&definition, "LARGE", &loaded);
        let whole_elapsed = t_whole.elapsed();
        assert!(
            whole_elapsed < Duration::from_secs(10),
            "whole_text took too long on synthetic large definition: {whole_elapsed:?}"
        );
        // The permuting 6-arg SCC has a genuine deep value cycle and must still be caught.
        assert!(
            sentences
                .undecided
                .iter()
                .any(|s| s.form == UndecidedForm::EquationValueCycle && s.sentence.contains("p0")),
            "expected permuting SCC cycle to be detected"
        );

        // CompiledRunWatch builds fast and specializes to many starts in sub-millisecond time.
        let t_watch = Instant::now();
        let watch = CompiledRunWatch::build(&definition, "LARGE", &loaded).unwrap();
        let watch_elapsed = t_watch.elapsed();
        assert!(
            watch_elapsed < Duration::from_secs(5),
            "CompiledRunWatch::build took too long: {watch_elapsed:?}"
        );
        let start = parse_pattern("Lblnil{}()").unwrap();
        let t_spec = Instant::now();
        for _ in 0..50 {
            let specialized = watch.for_start(&start);
            assert_eq!(specialized.coverage_met.len(), sentences.coverage_met.len());
            assert_eq!(specialized.run_met.len(), sentences.run_met.len());
        }
        assert!(
            t_spec.elapsed() < Duration::from_secs(1),
            "50 CompiledRunWatch::for_start calls took {:?}",
            t_spec.elapsed()
        );
    }

    /// Exact-equivalence regression test for the SCC + iterative lexicographic `value_cycle_sentences`:
    /// verifies lexicographic 2-coord descent is NOT refused, permuting non-decreasing cycles ARE
    /// refused, and eq-preserving deep cycles keep the `same_arguments` diagnostic wording.
    #[test]
    fn value_cycle_scc_and_lexicographic_exact_equivalence() {
        let base = r#"[]
module M
  sort SortN{} []
  symbol Lblz{}() : SortN{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbls{}(SortN{}) : SortN{} [constructor{}(), functional{}(), injective{}()]
"#;
        // 1. Lexicographic 2-coordinate descent: (s(X), Y) -> (X, s(Y)) and (X, s(Y)) -> (X, Y)
        // decreases lexicographically on (coord 0, coord 1) -> must NOT fire EquationValueCycle.
        let lex_ok = format!(
            r#"{base}
  symbol Lblack{{}}(SortN{{}}, SortN{{}}) : SortN{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (X0:SortN{{}}, Lbls{{}}(X:SortN{{}})), \in{{SortN{{}}, R}} (Y0:SortN{{}}, Y:SortN{{}}))), \equals{{SortN{{}}, R}} (Lblack{{}}(X0:SortN{{}}, Y0:SortN{{}}), \and{{SortN{{}}}} (Lbls{{}}(Lblack{{}}(X:SortN{{}}, Lbls{{}}(Y:SortN{{}}))), \top{{SortN{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (X0:SortN{{}}, X:SortN{{}}), \in{{SortN{{}}, R}} (Y0:SortN{{}}, Lbls{{}}(Y:SortN{{}})))), \equals{{SortN{{}}, R}} (Lblack{{}}(X0:SortN{{}}, Y0:SortN{{}}), \and{{SortN{{}}}} (Lbls{{}}(Lblack{{}}(X:SortN{{}}, Y:SortN{{}})), \top{{SortN{{}}}} ()))) []
endmodule []
"#
        );
        let def = parse_definition(&lex_ok).unwrap();
        let loaded = BackendDefinition::internalize(&def, "M").unwrap();
        let sentences = read_sentences(&def, "M", &loaded);
        assert!(
            !sentences
                .undecided
                .iter()
                .any(|s| s.form == UndecidedForm::EquationValueCycle),
            "lexicographic descent must not fire EquationValueCycle: {:?}",
            sentences.undecided
        );

        // 2. Permuting 2-arg self-cycle with no decreasing coordinate: f(X, Y) = s(f(Y, X)) ->
        // MUST fire at "other arguments" (first return to f swaps X and Y).
        let perm_bad = format!(
            r#"{base}
  symbol Lblf{{}}(SortN{{}}, SortN{{}}) : SortN{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (X0:SortN{{}}, X:SortN{{}}), \in{{SortN{{}}, R}} (Y0:SortN{{}}, Y:SortN{{}}))), \equals{{SortN{{}}, R}} (Lblf{{}}(X0:SortN{{}}, Y0:SortN{{}}), \and{{SortN{{}}}} (Lbls{{}}(Lblf{{}}(Y:SortN{{}}, X:SortN{{}})), \top{{SortN{{}}}} ()))) []
endmodule []
"#
        );
        let def = parse_definition(&perm_bad).unwrap();
        let loaded = BackendDefinition::internalize(&def, "M").unwrap();
        let sentences = read_sentences(&def, "M", &loaded);
        let cyc: Vec<_> = sentences
            .undecided
            .iter()
            .filter(|s| s.form == UndecidedForm::EquationValueCycle)
            .collect();
        assert_eq!(cyc.len(), 1, "{cyc:?}");
        assert!(
            cyc[0].sentence.contains("other arguments"),
            "single-step swap closes at other arguments: {}",
            cyc[0].sentence
        );

        // 3. Mutual 2-function swap closing at the exact same arguments:
        // f(X, Y) = s(h(Y, X)) and h(A, B) = f(B, A) -> closes f -> h -> f at (X, Y) ("same arguments").
        let mutual_same = format!(
            r#"{base}
  symbol Lblf{{}}(SortN{{}}, SortN{{}}) : SortN{{}} [function{{}}(), total{{}}()]
  symbol Lblh{{}}(SortN{{}}, SortN{{}}) : SortN{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (X0:SortN{{}}, X:SortN{{}}), \in{{SortN{{}}, R}} (Y0:SortN{{}}, Y:SortN{{}}))), \equals{{SortN{{}}, R}} (Lblf{{}}(X0:SortN{{}}, Y0:SortN{{}}), \and{{SortN{{}}}} (Lbls{{}}(Lblh{{}}(Y:SortN{{}}, X:SortN{{}})), \top{{SortN{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (A0:SortN{{}}, A:SortN{{}}), \in{{SortN{{}}, R}} (B0:SortN{{}}, B:SortN{{}}))), \equals{{SortN{{}}, R}} (Lblh{{}}(A0:SortN{{}}, B0:SortN{{}}), \and{{SortN{{}}}} (Lblf{{}}(B:SortN{{}}, A:SortN{{}}), \top{{SortN{{}}}} ()))) []
endmodule []
"#
        );
        let def = parse_definition(&mutual_same).unwrap();
        let loaded = BackendDefinition::internalize(&def, "M").unwrap();
        let sentences = read_sentences(&def, "M", &loaded);
        let cyc: Vec<_> = sentences
            .undecided
            .iter()
            .filter(|s| s.form == UndecidedForm::EquationValueCycle)
            .collect();
        assert!(
            cyc.iter().any(|s| s.sentence.contains("same arguments")),
            "mutual swap closing at identical arguments should mention same arguments: {cyc:?}"
        );

        // 4. Non-left-linear fan-in / fan-out across lower-arity intermediate:
        // f(X, X) = k(X), k(Z) = s(f(Z, Z)) -> closes f -> k -> f at same arguments.
        let fan_same = format!(
            r#"{base}
  symbol Lblf{{}}(SortN{{}}, SortN{{}}) : SortN{{}} [function{{}}(), total{{}}()]
  symbol Lblk{{}}(SortN{{}}) : SortN{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (X0:SortN{{}}, X:SortN{{}}), \in{{SortN{{}}, R}} (Y0:SortN{{}}, X:SortN{{}}))), \equals{{SortN{{}}, R}} (Lblf{{}}(X0:SortN{{}}, Y0:SortN{{}}), \and{{SortN{{}}}} (Lblk{{}}(X:SortN{{}}), \top{{SortN{{}}}} ()))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (Z0:SortN{{}}, Z:SortN{{}}), \top{{R}} ())), \equals{{SortN{{}}, R}} (Lblk{{}}(Z0:SortN{{}}), \and{{SortN{{}}}} (Lbls{{}}(Lblf{{}}(Z:SortN{{}}, Z:SortN{{}})), \top{{SortN{{}}}} ()))) []
endmodule []
"#
        );
        let def = parse_definition(&fan_same).unwrap();
        let loaded = BackendDefinition::internalize(&def, "M").unwrap();
        let sentences = read_sentences(&def, "M", &loaded);
        let cyc: Vec<_> = sentences
            .undecided
            .iter()
            .filter(|s| s.form == UndecidedForm::EquationValueCycle)
            .collect();
        assert!(
            cyc.iter()
                .any(|s| s.sentence.contains("Lblf -> Lblk -> Lblf")
                    && s.sentence.contains("same arguments")),
            "fan-in/fan-out cycle should preserve same_arguments through lower-arity node: {cyc:?}"
        );

        // 5. Same-origin non-decreasing deep cycle where arg grows: g(X) = s(g(s(X))) -> fires
        // WITHOUT "same arguments".
        let grow_bad = format!(
            r#"{base}
  symbol Lblg{{}}(SortN{{}}) : SortN{{}} [function{{}}(), total{{}}()]
  axiom{{R}} \implies{{R}} (\and{{R}} (\top{{R}} (), \and{{R}} (\in{{SortN{{}}, R}} (X0:SortN{{}}, X:SortN{{}}), \top{{R}} ())), \equals{{SortN{{}}, R}} (Lblg{{}}(X0:SortN{{}}), \and{{SortN{{}}}} (Lbls{{}}(Lblg{{}}(Lbls{{}}(X:SortN{{}}))), \top{{SortN{{}}}} ()))) []
endmodule []
"#
        );
        let def = parse_definition(&grow_bad).unwrap();
        let loaded = BackendDefinition::internalize(&def, "M").unwrap();
        let sentences = read_sentences(&def, "M", &loaded);
        let cyc: Vec<_> = sentences
            .undecided
            .iter()
            .filter(|s| s.form == UndecidedForm::EquationValueCycle)
            .collect();
        assert_eq!(cyc.len(), 1, "{cyc:?}");
        assert!(
            !cyc[0].sentence.contains("same arguments"),
            "growing cycle should not claim same arguments: {}",
            cyc[0].sentence
        );
    }

    /// Exact-equivalence regression test for `CompiledRunWatch`: verifies `for_start(start)`
    /// produces the exact same `coverage_met`, `run_met`, and `NoJunkUnfree` presence as full
    /// `read_sentences_from(..., Some(start))`, including when `start` mentions a run-met symbol
    /// or triggers `NoJunkUnfree` only via `start`.
    #[test]
    fn compiled_run_watch_matches_full_read_sentences_for_start() {
        // SortFin is confined finitely by {a, b} with an undetermined non-demanded symbol u.
        // SortInf is an infinite sort with a tied constructor c (`comm{}()` ties it) and an
        // undetermined non-demanded symbol v that is NOT applied in any axiom (so NoJunkUnfree
        // triggers iff `start` applies `v`).
        let text = r#"[]
module W
  sort SortFin{} []
  sort SortInf{} []
  symbol Lbla{}() : SortFin{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortFin{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblu{}() : SortFin{} [function{}()]
  axiom{} \or{SortFin{}} (Lbla{}(), Lblb{}(), \bottom{SortFin{}}()) [constructor{}()]

  symbol Lblz{}() : SortInf{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}(SortInf{}, SortInf{}) : SortInf{} [constructor{}(), functional{}(), comm{}()]
  symbol Lblv{}() : SortInf{} [function{}()]
  axiom{} \or{SortInf{}} (Lblz{}(), \exists{SortInf{}} (X:SortInf{}, \exists{SortInf{}} (Y:SortInf{}, Lblc{}(X:SortInf{}, Y:SortInf{}))), \bottom{SortInf{}}()) [constructor{}()]
endmodule []
"#;
        let def = parse_definition(text).unwrap();
        let loaded = BackendDefinition::internalize(&def, "W").unwrap();
        let watch = CompiledRunWatch::build(&def, "W", &loaded).unwrap();

        for start_str in ["Lbla{}()", "Lblu{}()", "Lblv{}()", "Lblc{}(Lblz{}(), Lblv{}())"] {
            let start = parse_pattern(start_str).unwrap();
            let full = read_sentences_from(&def, "W", &loaded, Some(&start));
            let fast = watch.for_start(&start);
            assert_eq!(
                fast.coverage_met.len(),
                full.coverage_met.len(),
                "start={start_str}: coverage_met mismatch"
            );
            assert_eq!(
                fast.run_met
                    .iter()
                    .map(|r| (&r.symbol, &r.found))
                    .collect::<Vec<_>>(),
                full.run_met
                    .iter()
                    .map(|r| (&r.symbol, &r.found))
                    .collect::<Vec<_>>(),
                "start={start_str}: run_met mismatch"
            );
            let full_unfree = full
                .undecided
                .iter()
                .any(|s| s.form == UndecidedForm::NoJunkUnfree);
            let fast_unfree = fast
                .undecided
                .iter()
                .any(|s| s.form == UndecidedForm::NoJunkUnfree);
            assert_eq!(
                fast_unfree, full_unfree,
                "start={start_str}: NoJunkUnfree mismatch (fast={fast_unfree}, full={full_unfree})"
            );
        }
        // Verify start-sensitivity itself actually exercised both branches!
        let at_a = watch.for_start(&parse_pattern("Lbla{}()").unwrap());
        let at_u = watch.for_start(&parse_pattern("Lblu{}()").unwrap());
        let at_v = watch.for_start(&parse_pattern("Lblv{}()").unwrap());
        assert!(at_a.run_met.iter().any(|r| r.symbol == "Lblu"));
        assert!(!at_u.run_met.iter().any(|r| r.symbol == "Lblu"));
        assert!(
            !at_a
                .undecided
                .iter()
                .any(|s| s.form == UndecidedForm::NoJunkUnfree)
        );
        assert!(
            at_v.undecided
                .iter()
                .any(|s| s.form == UndecidedForm::NoJunkUnfree)
        );
    }
}
