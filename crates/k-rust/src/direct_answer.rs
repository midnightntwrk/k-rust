//! krust's own answer to a native case, run directly: a KORE text, a start pattern and the module
//! whose theory is read, answered in the vocabulary of the native flow's answers (kore.k's
//! `Answer` sort, `krs/semantics/kore/native/README.md`, "The interface", (c) and (e)).
//!
//! The answer is one of
//! - the final configurations from the start, a list of KORE patterns in the normal form of a
//!   conditioned end (`krs/semantics/kore/SCHEMA.md` 2.3, "The normal form of a conditioned
//!   end", k-rust-a8's CONDNF) ([`DirectAnswer::Finals`], [`normal_end`]);
//! - `refused(<entry>)`, the text is no valid KORE definition, naming the catalogue entry that
//!   rules the condition it breaks, or the request is one a valid text cannot answer (a
//!   `$MODULE` none of its modules has, a start that is no valid pattern of the module's
//!   theory), naming the entry that rules the request ([`DirectAnswer::Refused`]);
//! - `unsupported(<ticket>)`, a refusal of krust's that no entry rules, named by a ticket
//!   ([`DirectAnswer::Unsupported`]);
//! - `exhausted`, a deterministic budget of krust's own spent before the run ended
//!   ([`DirectAnswer::Exhausted`]);
//! - `nomodel(<entries>)`, the K `Set` of the full ids of the settled entries whose rulings the
//!   absence of a model follows from, one id or several (a8's ruling NOMODELSET: every nomodel
//!   end is a set of entry ids, a singleton included), written by [`nomodel_term`]. It is found
//!   in one of two ways.
//! - `nomodel({<entry>})`, read from the theory before any search, at one place only: a unit law
//!   (kk:t100-ctor-unit [ruling.kore] (2)) that meets the theory's facts in one of the ways
//!   `kore::unit_law::unit_law_no_model` reads, each of which leaves the theory no model
//!   ([`DirectAnswer::NoModel`]). Where the meeting reads a fact of `constructor{}()`, the answer
//!   rests on kk:t396's `constructors-for-sort`, which is not the row's default
//!   (`constructors-unless-equated` states nothing at a symbol its unit law heads), so only a
//!   request that names it answers so, and a default run goes on as where nothing is found; where
//!   it reads `e` one element by kk:t400's `one-value` alone, it rests on that default. Each is
//!   recorded, and a strict run, which takes no reading, stops there (`unit_law_answer`). A
//!   meeting that rests on no reading is the whole text's, under every reading, and is answered
//!   with its other sentences decided false (`crate::whole_text`, [`whole_text_record`]), so at
//!   every route that reads them. Where it finds nothing, the theory is run only inside a
//!   fragment where it has a model and the run meets no application of the law's symbol
//!   (`unit_law_run`).
//!
//! - `nomodel(<entries>)`, found in the search: a one value stated by a fact of the text (a
//!   written sentence, `function{}()` with `total{}()`, `functional{}()` alone under its
//!   reading) that an equation or a hook refutes at a ground input, one entry per fact and
//!   kk:t190-eq-ens-total where the refutation is an `ensures` ([`claim_reason`]), the gate `krun` answers
//!   "no model" by (`backend::execution::claim_means_no_model`). Where the search finds the
//!   absence under several entries, the answer names their union (`combine`).
//!
//! - `undetermined(<entry>)`, two models of the text alike in every symbol's interpretation
//!   whose finals differ, so the text determines no finals list
//!   (kk:t423-unstated-fact-conditional-end (7), [`UNDETERMINED_ENTRY`];
//!   [`DirectAnswer::Undetermined`]). The form and its place among the reasons (`combine`) are
//!   krust's; no run gives it yet, since krust's load refuses the texts where kore.k writes it
//!   (a `\dv` that is no literal of its hooked sort, which kore.k holds as written).
//!
//! It is never `open(..)`, and no other `nomodel(..)`: krust stops at the first open point a
//! strict run meets, so it cannot tell whether the readings' ends differ; a `total` claim
//! contradicted on a condition no fact shows satisfiable (a non-ground record) does not decide
//! that the theory has no model, nor does a ceil axiom's record that is not ground. Each of
//! those answers `unsupported` with a ticket of its own ([`tickets::STRICT_STOP`],
//! [`tickets::POSSIBLY_NO_MODEL`]). A ground record of a ceil axiom (no `simplification`) is a
//! sentence of the text refuted at an input that exists, so the text has no model:
//! `nomodel({kk:t217-simp-ens})` ([`CEIL_AXIOM_REFUTED`], [`claim_reason`]).
//!
//! **The table.** Every refusal krust gives, at load or in the search, has exactly one
//! [`Reason`] here, by an exhaustive match over the types that carry it: a refusal kind added to
//! the backend fails to compile until it has a row. Where an enum of another crate is
//! `#[non_exhaustive]` (a hook module's exhausted resource), its row for future kinds answers
//! [`tickets::UNMAPPED`], and so does a facade error that carries no kind: an unmapped kind is
//! visible, never passed silently. A start read against `$MODULE` has its row by the validity
//! condition it breaks ([`start_reason`]).
//!
//! A run that stops for a reason of the host (cancelled, a stack segment the system refused, a
//! solver that could not be created, no solver in the build) has no answer at all: it is
//! [`DirectFailure`], a failure of the run, since an answer must be a function of the case and
//! the build.
//!
//! **The end.** A final need not be a term: a final of a symbolic run carries the conditions
//! under which it is reached (`\and{S}(T, C1, ..)`). An end denotes the union of what its finals
//! denote, and its normal form is ruled (SCHEMA.md 2.3), so krust answers every end of a run
//! whose search gave no other reason, conditioned or not, in that form ([`normal_end`]): each
//! final is read against `$MODULE` and must be a valid pattern at the start's sort, then the
//! end's normal form is taken (`kore::end_form::normalize_end`, under the text's collection
//! laws), then each normal final must have the shape of a final
//! (`kore::end_form::end_shape_violation`). The sort check comes first because the normal form
//! may drop an operand, and with it an ill-sorted one. A final that fails either check is no
//! end the search may report: it is a defect of krust, a [`DirectFailure`], never a refusal of
//! the text and never `unsupported`.
//!
//! **The record.** Beside the answer, never inside it, a [`DirectRecord`] names the readings of
//! open parameters the run used, by their full ids ([`reading_ids`]); its JSON document
//! ([`RecordDocument`]) requires the list. Beside it, `picks` names those of them krust picked
//! for itself at a row whose choice gives `rest`, each `{row, pick}` ([`picks`]). A strict run
//! (the native flow's leg) uses none.

#![deny(clippy::wildcard_enum_match_arm)]

use std::collections::BTreeSet;

use crate::backend::{
    Backend, BackendDiagnosticOutput, BackendError, BackendErrorKind, BackendOptions,
    ConditionIndeterminacyOutput, ContradictedClaimKind, ContradictedClaimOutput, Exhausted,
    IncompleteSearchOutput, KoreSearchResponse, OneValueFactsOutput, OpenPointNames, PickOutput,
    ReadingModeArg, ReadingOutput, SearchFailureOutput, SearchRequest, SearchResponse,
    SearchTypeArg, SmtFailureOutput, StopCause, picks_of_readings,
};
use k_rust_backend::definition::{BackendDefinition, DefinitionError};
use k_rust_backend::open_point::{NamedReadings, OpenPoint, ParameterReading};
use k_rust_backend::rule::ClassifiedAxiom;
use k_rust_backend::session::BackendSession;
use k_rust_domain::{KoreKFloatRefusal, kore_k_float_text};
use k_rust_kore::kore::ast::{Definition, Pattern, Sentence, Sort};
use k_rust_kore::kore::canonical::CollectionLaws;
use k_rust_kore::kore::end_form::{end_shape_violation, normalize_end};
use k_rust_kore::kore::no_base::{InstancesUnread, NO_BASE_ENTRY, NoBaseSort, no_base_sort};
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::query::{applied_symbols, attribute_string};
use k_rust_kore::kore::unit_law::{
    Outside, TopMeetings, UNIT_LAW_ENTRY, UnitLaw, UnitNoModel, hooked_unit_laws_unread,
    unit_law_fragment, unit_law_top_meetings, unread_unit_laws,
};
use k_rust_kore::kore::validity::{Condition, PatternTextError, pattern_from_text, read_pattern};
use k_rust_kore::kore::walk::{clone_node, rebuild};

/// The tickets of krust's `unsupported` answers: whole names, compared by whole-value equality
/// only, in the spelling of kore.k's tickets (`native/TICKETS.toml`; `native/tools/expect.ts`'s
/// ticket alphabet `^[A-Z][A-Z0-9]*(-[A-Z0-9]+)+$`). Nothing reads inside a name.
/// The entry that rules a request whose `$MODULE` names no module of a valid text: it has no
/// answer (kk:t462-requested-module-absent).
pub const REQUESTED_MODULE_ABSENT: &str = "kk:t462-requested-module-absent";
/// The entry that rules a request whose start, beside a valid text and a `$MODULE` that names one
/// of its modules, is no valid pattern against the declarations in scope in that module: it
/// denotes no state to run from, so the request has no answer, and the refusal names this entry
/// whichever pattern condition the start fails (kk:t463-start-not-valid-pattern, settled, (5) and
/// (7)).
pub const START_NOT_VALID_PATTERN: &str = "kk:t463-start-not-valid-pattern";

pub mod tickets {
    /// A strict run stopped at an open point (`open-point`, or a machine-integer literal its
    /// width cannot hold at load): the answer there is `open(S)` only once krust runs every
    /// reading of the points it meets and compares the ends, which it does not yet. Until then it
    /// cannot tell whether the ends differ, so it answers `unsupported`, never `open`
    /// (NORTH-STAR, "The fixed point"). Proposed spelling, a decision of k-rust-a8.
    pub const STRICT_STOP: &str = "KK-KRUST-E2-OPEN-SET";
    /// The search refuses a start that is a valid pattern of the theory: one the backend does not
    /// take (a macro or alias left in it, a pattern it does not internalize, as a predicate with
    /// no term), and a start whose sort variable no request declares, which no entry rules
    /// ([`super::start_reason`]). A start that is no valid pattern of the theory never reaches
    /// the search: it is read against the module first and refused naming
    /// [`super::START_NOT_VALID_PATTERN`], so this ticket is krust's, never a refusal.
    pub const START: &str = "KK-KRUST-L3-START";
    /// krust's KORE parser refuses the text or the start, which kore.k's grammar parsed (kink
    /// parses every input before it asks an implementation).
    pub const UNPARSED: &str = "KK-KRUST-L3-UNPARSED";
    /// A plain symbol (no constructor, function or anywhere role) that carries `hook{}(..)`: a
    /// hook evaluates a computed symbol, so the backend does not run this one. Valid KORE, which
    /// the backend does not execute (k-rust's ticket `hooked-symbol-without-function-role`).
    pub const PLAIN_SYMBOL: &str = "KK-KRUST-L3-PLAIN-SYMBOL";
    /// A check of the load that is also a condition of validity refused a text that
    /// `kore::validity` finds valid: the two disagree, a defect of krust.
    pub const LOAD_CHECK: &str = "KK-KRUST-L3-LOAD-CHECK";
    /// An injection with no subsort path: valid KORE with a meaning
    /// (`kk:t413-inj-no-subsort-pair` [ruling] (1)), which the backend does not execute.
    pub const INJECTION: &str = "KK-KRUST-L3-INJECTION";
    /// An axiom, claim or pattern of a valid text whose form the backend does not read (its rule,
    /// equation, priority, claim and predicate readings, a macro or alias left in an executable
    /// pattern, a predicate in term position).
    pub const AXIOM: &str = "KK-KRUST-L3-AXIOM";
    /// A declaration of a valid text the backend does not read: attributes, collections and their
    /// hooks, domain values and their sorts, a constructor at a fixed sort, a sort parameter.
    pub const DECLARATION: &str = "KK-KRUST-L3-DECLARATION";
    /// Any other refusal of the load on a valid text (aliases, associative applications,
    /// variable names, the rewrite order of a source-compiled definition).
    pub const LOAD: &str = "KK-KRUST-L3-LOAD";
    /// A step the search could not decide: a match, an instantiation, a rule's condition, a
    /// solver's answer, a remainder, a premise; or a final whose equations' conditions were left
    /// undecided, or whose start's definedness was, in a theory that states a rewrite axiom (in
    /// one that states none, a final is the start, and denotes exactly its states, whatever its
    /// definedness).
    pub const UNDECIDED: &str = "KK-KRUST-L3-UNDECIDED";
    /// A match met a free constructor against an `anywhere{}()` symbol's application at which
    /// no equation applies, outside kk:t818-kore-anywhere-apart's scope (the symbol heads no
    /// equation carrying the axiom attribute `anywhere{}()` without a requires clause): the
    /// declaration's attribute adds nothing (kk:t490), and no sentence states the two apart,
    /// so krust withholds the pair (ruling a8 on rigid heads, case (d)). Within that scope the
    /// row `kore-anywhere-apart` decides the pair, so a default run refutes it and a strict one
    /// stops at the row ([`STRICT_STOP`]).
    pub const UNSTATED_APARTNESS: &str = "KK-KRUST-L3-UNSTATED-APARTNESS";
    /// Constructor apartness decided by the `constructor{}()` attribute alone, no written
    /// sentence (kk:t396-ctor-attribute-alone, `head::ConstructorGround::AttributeOnly`), where
    /// the reading `constructors-unless-equated` cannot be recorded because no reading scope is
    /// open: krust withholds the step rather than take the reading unrecorded (ruling a8). In a
    /// run the reading is recorded in default mode, and a strict run stops at the row
    /// ([`STRICT_STOP`]).
    pub const ATTRIBUTE_ONLY_APARTNESS: &str = "KK-KRUST-L3-ATTRIBUTE-ONLY-APARTNESS";
    /// A hook the backend does not evaluate, or one that failed, so an application stays
    /// unevaluated.
    pub const HOOK: &str = "KK-KRUST-L3-HOOK";
    /// The simplifier met an evaluation cycle.
    pub const CYCLE: &str = "KK-KRUST-L3-CYCLE";
    /// The run read a value the definition leaves open (an implementation-chosen value): in
    /// another model the end may differ.
    pub const CHOSEN_VALUE: &str = "KK-KRUST-L3-CHOSEN-VALUE";
    /// The ticket `krun` names beside its "no model" answer, a `total` claim refuted at a ground
    /// input by the definition's own equations or hooks
    /// ([`crate::backend::execution::claim_means_no_model`]); the direct answer gives that case
    /// `nomodel(<entries>)` ([`super::claim_reason`]), so no direct answer names it
    /// (k-rust's ticket `krust-no-model-unsupported`).
    pub const NO_MODEL: &str = "KK-KRUST-L3-NO-MODEL";
    /// The run found a `total` claim contradicted on a path whose condition is not established
    /// satisfiable (a non-ground record): the definition may have no model there, undecided, and
    /// no final is established either ([`crate::backend::execution::NoModel`]). It is decided
    /// only once krust checks whether the path's condition has an instance
    /// ([`PATH_INSTANCE_CHECK`]).
    pub const POSSIBLY_NO_MODEL: &str = "KK-KRUST-L3-POSSIBLY-NO-MODEL";
    /// The check krust lacks: whether a path's condition has an instance, by a witness or a
    /// decided `sat` of an exact translation. An execution never asks it
    /// (`SuccessorSatisfiability::NotAsked`), so a contradiction a non-ground record shows is
    /// never established, and [`POSSIBLY_NO_MODEL`] is answered where this check would decide
    /// "no model" (`crate::backend::execution::claim_means_no_model`). No answer names it yet: it
    /// names the route by which a non-ground record would become established. Proposed spelling,
    /// for k-rust-a8.
    pub const PATH_INSTANCE_CHECK: &str = "KK-KRUST-L3-PATH-INSTANCE-CHECK";
    /// The run used the strict definedness of an operand a short-circuiting reading skips.
    pub const SHORT_CIRCUIT: &str = "KK-KRUST-L3-SHORT-CIRCUIT";
    /// The run performed console or other effects, which no KORE text of the catalogue states.
    pub const EFFECTS: &str = "KK-KRUST-L3-EFFECTS";
    /// A refusal of a kind this table has no row for (a kind a `#[non_exhaustive]` enum adds, or
    /// an error of the facade that carries no kind).
    pub const UNMAPPED: &str = "KK-KRUST-L3-UNMAPPED";
    /// The text states a sentence of its own at a hooked symbol that krust does not show true
    /// of the hook (`crate::whole_text`): false at some argument, it leaves the text no model
    /// (kk:t340-hook-eq-values), which krust does not decide, so no final is established. A
    /// refusal at the whole text, whatever the run applies (k-rust-a8, 2026-12-02). Proposed
    /// spelling, for k-rust-a8.
    pub const HOOK_SENTENCE: &str = "KK-KRUST-L3-HOOK-SENTENCE";
    /// The text states a sentence of its own over a collection hook's concatenation that is none
    /// of the laws the hook gives (kk:t34-collection-values [ruling.kore] (2)(b)) and that the
    /// load does not read (`crate::whole_text`): it may leave the text no model, which krust
    /// does not decide. Proposed spelling, for k-rust-a8.
    pub const COLLECTION_SENTENCE: &str = "KK-KRUST-L3-COLLECTION-SENTENCE";
    /// The text states a no-junk sentence beside a symbol of its sort that is no generator and
    /// that the text writes apart from every generator (`crate::whole_text`): whether the
    /// generators supply the elements the text needs, and so whether it has a model (where the
    /// symbol has an element it has none, kk:t836-written-facts-no-denotation (3)), krust does
    /// not count. Proposed spelling, for k-rust-a8.
    pub const NOJUNK_COUNT: &str = "KK-KRUST-L3-NOJUNK-COUNT";
    /// The text states a ceil axiom, `\ceil(l) = C` with no `simplification` attribute, that the
    /// claim check and the definedness walk do not read (`crate::whole_text`, the
    /// `ceil-axiom-unread` form): one with a `requires`, a variable of its right side its left
    /// side does not bind, or a right side that is no predicate; or one whose left side holds an
    /// injection at a pair the text writes no subsort for, of which the load keeps no rule
    /// (CONDAXTICKET-3). Also a ceil axiom they read whose right side is not `\top` at a head of
    /// one value at every argument, `functional{}()` alone included (the
    /// `ceil-domain-at-one-value-head` form; a8's rulings (b) and (3) of 2026-12-05, OVLTOP-4d),
    /// which no check meets with that one value. Whether it leaves the
    /// text no model krust does not decide, so no answer that presumes a model is reported beside
    /// it (k-rust-a8's rulings Q-M6 and CONDAXTICKET-2 (1), (2), 2026-12-04, which keep this
    /// spelling).
    pub const UNREAD_CEIL_AXIOM: &str = "KK-KRUST-L3-UNREAD-CEIL-AXIOM";
    /// The text's theory holds a law a convention adds, keyed on `assoc{}()`, `comm{}()` or
    /// `idem{}()` at an unhooked symbol's declaration where no written axiom states it
    /// (kk:t406-ctor-algebraic-attribute [ruling.kore] (5); `crate::whole_text`, the
    /// `convention-law-unread` form). No check meets the law with the text's other sentences (a
    /// written injectivity or no-confusion sentence of the symbol among them), so whether it
    /// leaves the text no model krust does not decide, and no answer that presumes a model is
    /// reported beside it. The same for a written law at a constructor (`constructor-law-unread`)
    /// and a written law beside written no-confusion sentences it meets
    /// (`written-law-meets-no-confusion`), and a written assoc or comm law beside a sentence read
    /// as written that its other spellings may contradict, an equation whose left side applies
    /// the symbol among them (`written-law-meets-spelling`, lane ACNOMODEL). Proposed spelling,
    /// for k-rust-a8.
    pub const UNREAD_CONVENTION_LAW: &str = "KK-KRUST-L3-UNREAD-CONVENTION-LAW";
    /// The text declares a `LIST.List`, `SET.Set` or `MAP.Map` collection sort that names its
    /// element and concatenation, carries no `unit{}()` key, and has no one symbol hooked with
    /// its domain's unit hook: none, or several (`crate::whole_text::UnitKeyAbsent`). The key
    /// states no sentence, and the unit is the symbol at the sort hooked with the unit hook
    /// (kk:t794-collection-sort-keys [ruling] and its (3)), so where one symbol is so hooked the
    /// text runs with it as the unit and no ticket is named. Here the text is valid and loads,
    /// and krust answers no final over it at any route: the sort has no one symbol to build its
    /// unit with (k-rust-a8's rulings A(i) and CLIREDS-9, 2026-12-04). Proposed spelling, for
    /// k-rust-a8.
    pub const COLLECTION_UNIT: &str = "KK-KRUST-L3-COLLECTION-UNIT";
    /// The text writes constants of no argument at a sort hooked `BOOL.Bool`, each one element
    /// by a written sentence, written apart from one another (`crate::whole_text`, the
    /// `finite-carrier-apart` form), where krust does not establish that the sort's two values
    /// (kk:t405-hook-attribute D) can be shared among them: a sentence of one of them that the
    /// check does not read. Whether the text has a model krust does not decide, so no answer that
    /// presumes one is reported beside it (k-rust-a8's ruling, lane FINCARRIER). Decided instead:
    /// an odd cycle of apart pairs (no model, kk:t405-hook-attribute), a class written equal and
    /// written apart, at any sort (no model, kk:t836-written-facts-no-denotation (f); KCore
    /// 2026-12-04, lane FINCARRIER-2), and two literals of different values made one set, true
    /// and false merged among them (no model, t405 and t836; lane FINCARRIER-3). The ticket also
    /// belongs to other finite carriers (MINT.MInt), to a Float pair whose values K's text does
    /// not state (a NaN, an above-range literal), and to an apartness written as
    /// `\not(\equals(x, y))`, which krust does not read yet: such a text is not refused today
    /// (open, KCore 2026-12-04). kore.k's counterpart is
    /// KK-NOMODEL-FINITE-APART (krs/semantics/kore/native/TICKETS.toml), which it answers at a
    /// written apart pair at a Bool or MInt sort it does not decide.
    pub const FINITE_APART: &str = "KK-KRUST-L3-FINITE-APART";
    /// The text states a no-junk sentence at a sort beside a symbol of that sort whose
    /// application no evaluation computes, where the patterns of equation axioms' arguments, or
    /// of rewrite axioms' left sides, cover every generator of the sort at one argument position
    /// (`crate::whole_text`, the `nojunk-coverage` form): the sentence makes the application a
    /// generator's element, at which the covering equations or rules decide what the run, which
    /// matches the patterns as written, leaves open. krust does not decide the union over the
    /// generators' forms, so no answer that presumes a model is reported beside it (KCore's
    /// ruling of 2026-12-05, lane NJCOV). Proposed spelling, for k-rust-a8.
    pub const NOJUNK_COVERAGE: &str = "KK-KRUST-L3-NOJUNK-COVERAGE";
    /// An equation axiom's argument pattern applies a symbol that is no free generator (a
    /// function, or tied by an equation's left side, a convention law or an overload) beside a
    /// sibling of the same number (`crate::whole_text`, the `equation-argument-equated` form,
    /// lanes OVLAP and OVLAP-2): the pattern holds at arguments of other spellings, where the two
    /// may state two values, and no check decides the overlap, so no answer that presumes a model
    /// is reported beside it. Of the class [`UNDECIDED`] (an undecided match), named on its own
    /// so the deciding step (substituting a ground equation such as `a() = c()` into the
    /// pattern, which wins such answers back) is counted apart (k-rust-a8's OVLAP-2 ruling,
    /// 2026-12-04). Proposed spelling, for k-rust-a8.
    pub const EQ_ARG_EQUATED: &str = "KK-KRUST-L3-EQ-ARG-EQUATED";
    /// The text writes a no-junk sentence at a sort declared `hasDomainValues{}()` with no sort
    /// hook, listing no domain value (`crate::whole_text`, the `nojunk-domain-values` form): the
    /// sort's domain values are elements of it, each of which the sentence makes some listed
    /// generator's, and nothing states a constructor apart from a domain value
    /// (kk:t396-ctor-attribute-alone (13), (14)). Whether the text has a model krust does not
    /// decide, so no answer that presumes one, and no `nomodel`, is reported beside it
    /// (k-rust-a8's ruling G2, AUDIT396-2, 2026-12-05). Proposed spelling, for k-rust-a8.
    pub const NOJUNK_DOMAIN_VALUES: &str = "KK-KRUST-L3-NOJUNK-DOMAIN-VALUES";
    /// An equation axiom that is not left-linear (its argument patterns repeat a variable) beside
    /// a sibling of the same number that a syntactic unification of their argument patterns
    /// neither separates nor shows to state one term where they meet (`crate::whole_text`, the
    /// `equation-non-left-linear` form, lanes KLOPREF and KLOPREF-2): where they meet, which an
    /// undecided unifier (such as `X = g(X)`) leaves open, they may state two values, so no
    /// answer that presumes a model is reported beside it. Of the class [`UNDECIDED`], named on
    /// its own so the deciding steps (a check that such a unifier has no solution in any model,
    /// or that a critical pair is one value) are counted apart. Proposed spelling, for k-rust-a8.
    pub const EQ_NON_LEFT_LINEAR: &str = "KK-KRUST-L3-EQ-NON-LEFT-LINEAR";
    /// A function equation that, composed with the equations it reaches, states
    /// `f(T) = C[f(T)]`, `C` a non-empty context of constructors, at the same arguments `T`,
    /// where some function on the chain has a value at every argument (`crate::whole_text`, the
    /// `equation-value-cycle` form, lanes TARGETCYC, TARGETCYC-2 and TARGETCYC-2b): under
    /// kk:t710-ctor-terms-finite's default `generated` no element is a proper subterm of itself,
    /// so the text has no model, which krust does not decide; no answer that presumes a model is
    /// reported beside it, in either mode (k-rust-a8's ruling of 2026-12-05). The same at other
    /// arguments where no measure decides the chains end (TARGETCYC-4a), and through any
    /// context but a bare call, functions and hooks included (TARGETCYC-4c). Of the class
    /// [`UNDECIDED`], named on its own so the deciding step (a `nomodel` from the constructors'
    /// apartness and injectivity) is counted apart. Spelling confirmed by k-rust-a8 (2026-12-05).
    pub const EQ_VALUE_CYCLE: &str = "KK-KRUST-L3-EQ-VALUE-CYCLE";
    /// A cycle of [`EQ_VALUE_CYCLE`]'s at a hooked symbol whose written equations no registry
    /// row of the hook rules (`crate::whole_text`, the `hooked-equation-cycle-unruled` form,
    /// lanes TARGETCYC-4d and HOOKCYC): the written equations count beside the hook's value, and
    /// where the cycle may fail to descend they ask a fixed point the hook's value need not
    /// satisfy, which would leave the text no model; krust does not decide it, and no answer that
    /// presumes a model is reported beside it, in either mode. A ruled cycle
    /// (`k_rust_backend::registry_rows::HOOKED_CYCLE_RULINGS`) is not found. Named on its own so
    /// the instances reach KCore apart (k-rust-a8's ruling of 2026-12-05). Where a hook form is
    /// found at the same equation (the equation not shown true of the hook), [`HOOK_SENTENCE`]
    /// names the refusal first.
    pub const HOOK_CYCLE_UNRULED: &str = "KK-KRUST-L3-HOOK-CYCLE-UNRULED";
    /// The text states an axiom that the load sets aside
    /// (`k_rust_backend::rule::constructor_axiom_set_aside`: carrying `constructor{}()`, an `\or`,
    /// a `\bottom`, a `\not`, or an `\implies` whose conclusion is no `\equals`; without it, only
    /// a no-junk listing, which every reader reads) and that no whole-text reader reads
    /// (`crate::whole_text`, the `constructor-axiom-unread` form): a no-junk sentence one of whose
    /// operands is no generator listing (an application whose arguments are distinct variables
    /// its own `\exists` binders bind, each once); a `\not` or `\implies`
    /// of no no-confusion, injectivity or no-value shape; a lone `\bottom`. Nothing meets what
    /// it states with the text's other sentences, so whether it leaves the text no model krust
    /// does not decide, and no answer that presumes a model is reported beside it (lane
    /// NJUNREAD, control c5326). Proposed spelling, for k-rust-a8.
    pub const UNREAD_CONSTRUCTOR_AXIOM: &str = "KK-KRUST-L3-UNREAD-CONSTRUCTOR-AXIOM";

    /// Every ticket above, so that a test checks each is a whole name of the tickets' alphabet:
    /// an `unsupported` answer always names one of these ([`super::Reason::Unsupported`] and
    /// [`super::DirectAnswer::Unsupported`] hold a ticket by construction). A final that is no
    /// term has no ticket: it is answered in the normal form of a conditioned end
    /// ([`super::normal_end`]), or, failing its checks, is a defect.
    pub const ALL: [&str; 35] = [
        STRICT_STOP,
        START,
        UNPARSED,
        PLAIN_SYMBOL,
        LOAD_CHECK,
        INJECTION,
        AXIOM,
        DECLARATION,
        LOAD,
        UNDECIDED,
        UNSTATED_APARTNESS,
        ATTRIBUTE_ONLY_APARTNESS,
        HOOK,
        CYCLE,
        CHOSEN_VALUE,
        NO_MODEL,
        POSSIBLY_NO_MODEL,
        PATH_INSTANCE_CHECK,
        SHORT_CIRCUIT,
        EFFECTS,
        UNMAPPED,
        HOOK_SENTENCE,
        COLLECTION_SENTENCE,
        NOJUNK_COUNT,
        UNREAD_CEIL_AXIOM,
        UNREAD_CONVENTION_LAW,
        COLLECTION_UNIT,
        FINITE_APART,
        NOJUNK_COVERAGE,
        EQ_ARG_EQUATED,
        NOJUNK_DOMAIN_VALUES,
        EQ_NON_LEFT_LINEAR,
        EQ_VALUE_CYCLE,
        HOOK_CYCLE_UNRULED,
        UNREAD_CONSTRUCTOR_AXIOM,
    ];
}

/// The K `String` whose value is `reason`, a full entry id or a ticket: the term kore.k's
/// `refused(_)` and `unsupported(_)` hold (kore.k, `syntax Answer`), and each element of the
/// `Set` `nomodel(_)` holds ([`nomodel_term`]), its token spelled as K quotes a string.
#[must_use]
pub fn reason_term(reason: &str) -> crate::kast::Term {
    crate::kast::Term::Token {
        token: crate::kast::string::quote(reason),
        sort: crate::kast::Sort::new("String"),
    }
}

/// The entry an `undetermined` answer names, with the part of it that rules the answer:
/// kk:t423-unstated-fact-conditional-end (7), settled. Where two models of the text, alike in
/// every symbol's interpretation, have different finals from the start, every pattern without
/// `\next`, `\rewrites` or `\mu` denotes one set in both, so no finals list states the end and no
/// other form holds there: the text determines no finals list (`krs/semantics/kore/SCHEMA.md`
/// 2.3, the `undetermined` row). kore.k writes `undetermined(<this string>)`, one string that
/// names the entry and its part (`syntax Answer ::= undetermined(String)`, rule `heldEntry`).
pub const UNDETERMINED_ENTRY: &str = "kk:t423-unstated-fact-conditional-end (7)";

/// kore.k's answer `undetermined(<entry>)` as a KAST term: the application of its label
/// (`syntax Answer ::= undetermined(String) [symbol(undetermined)]`, kore-syntax.k) to the K
/// `String` of `entry` ([`reason_term`]), the content of the answer cell such an end holds.
#[must_use]
pub fn undetermined_term(entry: &str) -> crate::kast::Term {
    crate::kast::Term::apply("undetermined", vec![reason_term(entry)])
}

/// kore.k's answer of a theory with no model, `nomodel(S)`, `S` the K `Set` of the entries' ids,
/// each the K `String` [`reason_term`] writes: `SetItem(I)` for one id, and for several their
/// items joined by `_Set_`, nested to the right. A set's denotation does not depend on the order
/// or the nesting of its items (the `Set` sort is associative and commutative), so the ids are
/// written in code-point order, each once, which makes the term a function of the set. The
/// set is never empty (a theory with no model has it by at least one ruling), so an empty
/// `entries` is a defect of the caller.
///
/// # Errors
/// [`DirectFailure`] where `entries` is empty.
pub fn nomodel_term<'a>(
    entries: impl IntoIterator<Item = &'a str>,
) -> Result<crate::kast::Term, DirectFailure> {
    let entries: BTreeSet<&str> = entries.into_iter().collect();
    let apply = |label: &str, arguments: Vec<crate::kast::Term>| crate::kast::Term::Apply {
        label: crate::kast::Label::new(label),
        arguments,
    };
    let set = entries
        .iter()
        .rev()
        .map(|entry| apply("SetItem", vec![reason_term(entry)]))
        .reduce(|rest, item| apply("_Set_", vec![item, rest]))
        .ok_or_else(|| DirectFailure("a nomodel answer names no entry".to_owned()))?;
    Ok(apply("nomodel", vec![set]))
}

/// What one refusal of krust's answers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Reason {
    /// `refused(<entry>)`: the full id of the catalogue entry that rules the text invalid.
    Refused(&'static str),
    /// `unsupported(<ticket>)`.
    Unsupported(&'static str),
    /// `exhausted`: a deterministic budget of krust's own.
    Exhausted,
    /// The absence of a model, by the full ids of the settled catalogue entries whose rulings it
    /// follows from, found in the search ([`claim_reason`]): one reason names each entry whose
    /// statement, with the others' facts, denies the model (a contradicted `total` claim names
    /// one per fact, [`total_entries`]); the answer names the union of every path's (`combine`).
    NoModel(&'static [&'static str]),
    /// `undetermined(<entry>)`: on one path, two models of the text alike in every symbol's
    /// interpretation reach different finals ([`UNDETERMINED_ENTRY`]). No refusal of the load
    /// or the search maps to it yet: krust's load refuses the texts where kore.k writes it (a
    /// `\dv` that is no literal of its hooked sort), so no run reaches the step it is read at.
    Undetermined(&'static str),
    /// No answer: the stop depends on the host, not on the case and the build.
    HostDependent,
}

/// The settled entry that rules an equation whose `ensures` is false at an instance where it
/// applies, against a fact that states the application one value: the equation gives the
/// application no value and the fact one, so the text has no model (kk:t190-eq-ens-total, form
/// `no-model`, its reason (1)-(3)). Named for that no value only, beside the entry of the fact
/// ([`total_entries`]).
pub const TOTAL_CONTRADICTED: &str = "kk:t190-eq-ens-total";

/// The settled entry by which `function{}()` with `total{}()` states exactly one value at every
/// argument, so that a fact giving an application no value leaves the text no model
/// (kk:t465-total-with-function, its statement and reason (5)).
pub const TOTAL_WITH_FUNCTION: &str = "kk:t465-total-with-function";

/// The entries a ground contradicted `total` claim leaves the text no model by, one per stated
/// fact of the record (KCore's NOMODELSET rulings of 2026-12-04, the union per stated fact):
///
/// - a written one-value sentence: kk:t836-written-facts-no-denotation (c), the sentence and the
///   no value no set satisfies together ([`EQUATION_TIE`]'s entry);
/// - `functional{}()` alone: the same t836 (c), under kk:t397-functional-attribute-alone's
///   `functional-axiom`, which the run took and recorded where the one value was concluded (a
///   strict run stops there), so t397, an open point, is the recorded reading, not an entry;
/// - `function{}()` with `total{}()`: [`TOTAL_WITH_FUNCTION`], beside t836 (c) where a written
///   sentence states the one value too, the two reading-free routes of equal rank named
///   together (KCore's naming ruling, adopted by a8 2026-12-05, Q-K2), and alone otherwise,
///   `functional{}()` beside it included (no reading parts the end there);
/// - and, whatever the fact, [`TOTAL_CONTRADICTED`] where the no value is an equation's
///   `ensures` refuted at the instance (`by_condition`), not a `\bottom` right side, a term the
///   result reached or a hook.
///
/// A record that carries no facts (a producer that does not write them), or none of these (a
/// one value stated otherwise, by a constructor's reading), names t836 (c), the entry of a
/// stated one value against a no value.
///
/// The whole-text reader of a hook's silence beside a one-value fact names its entries by the
/// same table (`crate::whole_text::hook_silence`), from the facts it reads off the declaration and
/// the written sentences.
pub(crate) fn total_entries(facts: Option<&OneValueFactsOutput>) -> &'static [&'static str] {
    let facts = facts.copied().unwrap_or_default();
    // Two reading-free routes of equal rank, `function{}()` with `total{}()` (t465) and a written
    // one-value sentence (t836 (c)), are named together where both state the one value (KCore's
    // naming ruling, adopted by a8 2026-12-05, Q-K2). `functional{}()` alone rests on t397's
    // reading and is named (t836 (c)) only where no `total{}()` states the one value.
    let attribute = facts.total_attribute;
    let sentence = facts.written_sentence || !attribute;
    match (facts.by_condition, attribute, sentence) {
        (false, true, false) => &[TOTAL_WITH_FUNCTION],
        (false, true, true) => &[TOTAL_WITH_FUNCTION, EQUATION_TIE],
        (false, false, _) => &[EQUATION_TIE],
        (true, true, false) => &[TOTAL_CONTRADICTED, TOTAL_WITH_FUNCTION],
        (true, true, true) => &[TOTAL_CONTRADICTED, TOTAL_WITH_FUNCTION, EQUATION_TIE],
        (true, false, _) => &[TOTAL_CONTRADICTED, EQUATION_TIE],
    }
}

/// The settled entry that rules two equations of one priority that both apply at an argument
/// and state values the text makes apart, one with an element: the application has no allowed
/// denotation and the text no model (kk:t836-written-facts-no-denotation [ruling], clause (a)).
pub const EQUATION_TIE: &str = "kk:t836-written-facts-no-denotation";

/// The settled entry that rules the same tie where the equations are `owise` equations alone:
/// "a text whose [owise] equations disagree where both apply has no model there"
/// (kk:t210-eq-several-owise [ruling]; k-rust-a8's ruling of 2026-12-01 names it for that class,
/// native/controls/c129-t409-nomodel-ids-differ).
pub const OWISE_TIE: &str = "kk:t210-eq-several-owise";

/// The settled entry that rules a ceil axiom (a ceil sentence without `simplification`) that an
/// equation or a hook refutes at an instance: read without the attribute, the ceil sentence and
/// the equations are axioms of one theory, which has no model where they disagree
/// (kk:t217-simp-ens [ruling.kore]; `crate::whole_text::refuted_ceil_axiom`).
pub const CEIL_AXIOM_REFUTED: &str = "kk:t217-simp-ens";

/// What a contradicted claim of the search answers, by the gate `krun` answers by
/// ([`crate::backend::execution::claim_answer`]): a ground `total` record is a refutation at an
/// input, so `nomodel(<entries>)`, one per fact the record states ([`total_entries`]); a
/// non-ground `total` record rests on a
/// condition no fact shows satisfiable, so it answers [`tickets::POSSIBLY_NO_MODEL`]. A ground
/// record of a ceil axiom (`axiom`) is a sentence of the text refuted at an input that exists,
/// so `nomodel(<entry>)` ([`CEIL_AXIOM_REFUTED`]), where `krun` answers "no model" naming the
/// sentence; a non-ground one rests on the path's condition as a `total` one does. Any other
/// ceil-equation record that is not withheld is a claim a decider applied, which arises only
/// where that decider is unsound, and answers [`tickets::POSSIBLY_NO_MODEL`] as `krun` does
/// (`backend::execution::claim_answer`). A `preserves-definedness` record answers nothing: the
/// attribute is no axiom, its refutation leaves every axiom satisfiable, and the step that
/// applied the rule gave the instance no successor, so the finals stand. Nor does a
/// ceil-equation record of a withheld claim (`withheldClaim`): no step applied it and it is no
/// sentence, so the run rests on nothing it says (a8 ruling A, 2026-12-04).
pub fn claim_reason<K>(claim: &ContradictedClaimOutput<K>) -> Option<Reason> {
    if claim.withheld_claim {
        return None;
    }
    match (&claim.claim, claim.ground) {
        (ContradictedClaimKind::Total, true) => {
            Some(Reason::NoModel(total_entries(claim.one_value.as_ref())))
        }
        (ContradictedClaimKind::Total, false) => {
            Some(Reason::Unsupported(tickets::POSSIBLY_NO_MODEL))
        }
        (ContradictedClaimKind::CeilEquation, true) if claim.axiom => {
            Some(Reason::NoModel(&[CEIL_AXIOM_REFUTED]))
        }
        (ContradictedClaimKind::CeilEquation, _) => {
            Some(Reason::Unsupported(tickets::POSSIBLY_NO_MODEL))
        }
        (ContradictedClaimKind::PreservesDefinedness, _) => None,
        // Two written equations no interpretation satisfies together at a ground input: no
        // model, by the entry that rules the tie's class ([`EQUATION_TIE`], [`OWISE_TIE`]); a
        // non-ground record rests on a condition no fact shows satisfiable, as a `total` one.
        (ContradictedClaimKind::EquationTie, true) => Some(Reason::NoModel(&[EQUATION_TIE])),
        (ContradictedClaimKind::OwiseTie, true) => Some(Reason::NoModel(&[OWISE_TIE])),
        (ContradictedClaimKind::EquationTie | ContradictedClaimKind::OwiseTie, false) => {
            Some(Reason::Unsupported(tickets::POSSIBLY_NO_MODEL))
        }
    }
}

/// krust's answer to a native case.
#[derive(Clone, Debug, PartialEq)]
pub enum DirectAnswer<K = Pattern> {
    /// Every final configuration from the start: for a KORE run, the end's normal form
    /// ([`normal_end`]), each final once with its variables renamed in order of first
    /// occurrence, in [`Pattern`]'s order.
    Finals(Vec<K>),
    Refused {
        entry: &'static str,
        cause: String,
    },
    Unsupported {
        ticket: &'static str,
        cause: String,
    },
    Exhausted {
        cause: String,
    },
    /// `nomodel(<entries>)`: the theory has no model, so no start has a final configuration in
    /// a model of it; `entries` is the set of the full ids of the catalogue entries whose rulings
    /// the absence follows from, never empty, a singleton included (a8's ruling NOMODELSET), and
    /// `cause` how. Decided from the theory before any search
    /// (`kore::unit_law::unit_law_no_model`), or in it, from a `total` declaration refuted at a
    /// ground input ([`claim_reason`]); where the search finds it under several entries, the set
    /// is their union (`combine`). The record lists kk:t396's `constructors-for-sort` where the
    /// derivation reads a fact of `constructor{}()`, given only where the request names that
    /// reading (`unit_law_answer`). The answer cell is [`nomodel_term`] of `entries`.
    NoModel {
        entries: BTreeSet<&'static str>,
        cause: String,
    },
    /// krust cannot give the end under the request's named readings ([`direct_record_under`]):
    /// its code has no path that takes the named reading of a parameter (a registry parameter's
    /// name), the definition's load read the parameter by another reading, or the run met a step
    /// at the parameter that computes by another reading and stopped there. `points` names the
    /// parameter, or, where the run stopped at a step open at several named parameters together,
    /// every one of them in the registry's row order ([`OpenPointNames`]); `cause` names the
    /// hypotheses. No end is stated.
    CouldNotApply {
        points: OpenPointNames,
        cause: String,
    },
    /// `unwritable(<sort>, <entry>)`: a final configuration holds a value of the collection sort
    /// `sort` that the text's signature names no symbol to write, since no symbol plays a role
    /// its writing needs; `entry` is the full id of the catalogue entry that rules which symbols
    /// play a role, [`UNWRITABLE_ENTRY`], and `cause` names the role. The value is settled, only
    /// its writing is missing; the other finals are not given.
    Unwritable {
        sort: Sort,
        entry: &'static str,
        cause: String,
    },
    /// `undetermined(<entry>)`: the text determines no finals list from the start, since two of
    /// its models alike in every symbol's interpretation have different finals; `entry` is
    /// [`UNDETERMINED_ENTRY`], `cause` names the pair's ground. No finals are stated. Answered
    /// only where no other path's finals are unknown ([`Reason::Undetermined`], `combine`).
    Undetermined {
        entry: &'static str,
        cause: String,
    },
}

/// The entry an `unwritable` answer names: kk:t794-collection-sort-keys rules that a
/// collection's unit, element and concatenation are the symbols at its sort hooked with the
/// role's hook, so a sort with no such symbol has no writing for the values that need the role.
/// The search's per-state mark names the same entry ([`crate::backend::UnwritableOutput`]).
pub const UNWRITABLE_ENTRY: &str = crate::backend::UNWRITABLE_ENTRY;

/// A run that gives no answer: a stop of the host, a defect of krust (a strict search that
/// took a reading), or a malformed list of named readings. The text says which.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DirectFailure(pub String);

impl std::fmt::Display for DirectFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for DirectFailure {}

/// The reason of a load that refused a text with `error`.
///
/// Validity is a property of the text alone, decided before anything else: whichever of the
/// load's checks fired, a text that breaks a condition of validity is refused naming the first
/// entry in the family's order (`kk:t414-duplicate-declaration` [ruling] reason (5), entry.toml:29:
/// "An implementation refuses a text naming the first entry in that order whose condition the
/// text fails"; `first_violation` keeps that order). The load decides it first: on any error it
/// consults validity and, for an invalid text, reports the violation as its error
/// ([`DefinitionError::Invalid`]), so a load check that fires first on an invalid text (a
/// duplicate module, a duplicate sort, an import of no module) still answers, and names in its
/// cause, the entry the text's first violation names. Every other error is a valid text's.
pub fn load_reason(error: &DefinitionError) -> Reason {
    match error {
        // The entry the violation's condition names: `Condition::entry`, kk:t412 and kk:t414 to
        // kk:t419, each the entry whose ruling refuses the condition.
        DefinitionError::Invalid(violation) => Reason::Refused(violation.condition.entry()),
        // A valid text whose `$MODULE` names none of its modules denotes no theory, so the
        // request has no answer (kk:t462-requested-module-absent, settled); validity is decided
        // first, above, so an invalid text is refused naming its validity entry instead.
        DefinitionError::NoSuchModule(_) => Reason::Refused(REQUESTED_MODULE_ABSENT),
        // The load's own checks of what validity also decides: on a valid text a defect.
        DefinitionError::ImportCycle(_)
        | DefinitionError::DuplicateModule(_)
        | DefinitionError::DuplicateSort(_)
        | DefinitionError::DuplicateSymbol(_)
        | DefinitionError::DuplicateAlias(_)
        | DefinitionError::DuplicateName { .. }
        | DefinitionError::DuplicateParameter(_)
        | DefinitionError::UnknownSort(_)
        | DefinitionError::UnknownSymbol(_)
        | DefinitionError::WrongSortArity { .. }
        | DefinitionError::WrongSortArgumentCount { .. }
        | DefinitionError::WrongSymbolArity { .. }
        | DefinitionError::WrongAliasSortArgumentCount { .. }
        | DefinitionError::WrongAliasArity { .. }
        | DefinitionError::IncorrectArgumentSort { .. }
        | DefinitionError::MalformedAlias(_) => Reason::Unsupported(tickets::LOAD_CHECK),
        DefinitionError::HookedSymbolWithoutFunctionRole(_) => {
            Reason::Unsupported(tickets::PLAIN_SYMBOL)
        }
        DefinitionError::NotSubsort { .. } | DefinitionError::UnlicensedInjection { .. } => {
            Reason::Unsupported(tickets::INJECTION)
        }
        DefinitionError::Axiom(_)
        | DefinitionError::PriorityConjunct { .. }
        | DefinitionError::RulePattern(_)
        | DefinitionError::AxiomReadsTermAsPredicate { .. }
        | DefinitionError::Claim(_)
        | DefinitionError::Verification(_)
        | DefinitionError::UnstatedDefinedness(_)
        | DefinitionError::MacroOrAliasInImplication(_)
        | DefinitionError::MacroOrAliasInExecutablePattern(_)
        | DefinitionError::PredicateInTermPosition { .. } => Reason::Unsupported(tickets::AXIOM),
        DefinitionError::ConstructorAtFixedSort { .. }
        | DefinitionError::InvalidSortParameter
        | DefinitionError::MalformedAttribute(_)
        | DefinitionError::MalformedCollection(_)
        | DefinitionError::CollectionHookMisfit { .. }
        | DefinitionError::CollectionRoleMisfit { .. }
        | DefinitionError::SortWithoutDomainValues { .. }
        | DefinitionError::InvalidDomainValue { .. }
        // A domain value at a sort with no hook and sort arguments: outside the scope of
        // kk:t440-hookless-token-dv, so no value is built in any reading mode.
        | DefinitionError::HooklessParametricDomainValue { .. }
        // A sort under a builtin's name declared with another hook: valid KORE whose values the
        // backend's by-name readers would take for the builtin's.
        | DefinitionError::BuiltinNameWithOtherHook { .. } => {
            Reason::Unsupported(tickets::DECLARATION)
        }
        DefinitionError::DuplicateRewriteOrderId(_)
        | DefinitionError::MissingRewriteOrderIds(_)
        | DefinitionError::AliasCycle(_)
        | DefinitionError::ExpectedTerm(_)
        | DefinitionError::EmptyAssociativeApplication(_)
        | DefinitionError::VariableName { .. } => Reason::Unsupported(tickets::LOAD),
        // A machine-integer literal its width cannot hold, read by no reading: the strict stop of
        // the parameter mint-literal-out-of-range, at load.
        DefinitionError::OpenLiteral(_) => Reason::Unsupported(tickets::STRICT_STOP),
        // A Float literal of a format with a field of 1 is no size bound: k-rust reads no value
        // of that format, whatever its size.
        DefinitionError::DomainValueTooLarge { bound, .. } if !bound.is_resource_bound() => {
            Reason::Unsupported(tickets::LOAD)
        }
        // Resource bounds of k-rust fixed by the build: a function of the text.
        DefinitionError::AliasUnfoldingTooLarge { .. }
        | DefinitionError::DomainValueTooLarge { .. }
        | DefinitionError::InsufficientStack { .. } => Reason::Exhausted,
        DefinitionError::StackSegmentRefused { .. } => Reason::HostDependent,
    }
}

/// The reason of a start, beside a valid text and a `$MODULE` that names one of its modules, that
/// breaks `condition` read against the declarations in scope in that module
/// (`kore::validity::read_pattern`).
///
/// A condition of a valid pattern (`kore-syntax.md`, "Validity", patterns 1 to 5) makes the start
/// no pattern of the module's theory: refused, naming kk:t463-start-not-valid-pattern in every
/// case, the class its ruling (5) states. A sort variable the start uses is a parameter no request
/// declares (the start is read as an `axiom{}`'s pattern, with none in scope): t463's class does
/// not name it, so krust answers its start ticket there rather than claim that entry's ruling. A
/// raw character is refused before, naming its own entry, as the start's text is read. An
/// associative application with no operand is no pattern whatever the module declares
/// (kk:t691-assoc-chain (1)(f)), not one of patterns 1 to 5, so it is refused naming that entry,
/// as a raw character is. The conditions of a definition's sentences and modules are no
/// pattern's.
pub fn start_reason(condition: Condition) -> Reason {
    match condition {
        Condition::AssociativeNoOperand => Reason::Refused(condition.entry()),
        Condition::UndeclaredSort
        | Condition::UndeclaredHead
        | Condition::SortArity
        | Condition::SortArgumentCount
        | Condition::ArgumentCount
        | Condition::ArgumentSort
        | Condition::OperandSort
        | Condition::BinderSort => Reason::Refused(START_NOT_VALID_PATTERN),
        Condition::UnlistedSortVariable => Reason::Unsupported(tickets::START),
        Condition::RawCharacterInLiteral | Condition::ControlCharacterInLiteral => {
            Reason::Refused(condition.entry())
        }
        Condition::DuplicateModule
        | Condition::DifferingDuplicate
        | Condition::IdenticalDuplicate
        | Condition::NameSharedAcrossCategories
        | Condition::NameSharedBySymbolAndAlias
        | Condition::RepeatedSortVariable
        | Condition::DeclarationParameters
        | Condition::ImportUndefined
        | Condition::ImportNotEarlier
        | Condition::ImportAfterDeclaration
        | Condition::DeclarationSortNotInScope
        | Condition::AliasLeftVariables
        | Condition::AliasLeftSignature
        | Condition::AliasResultSort
        | Condition::AliasFreeVariable => Reason::Unsupported(tickets::UNMAPPED),
    }
}

/// The reason of a search that failed with `error` (no response).
pub fn search_error_reason(error: &BackendError) -> Reason {
    if let Some(cause) = error.stop_cause() {
        return stop_reason(cause);
    }
    match error.kind() {
        // The start reached the search, so it is a valid pattern of the theory
        // ([`direct_record`] refuses one that is not first): the backend does not take it.
        Some(BackendErrorKind::InvalidState | BackendErrorKind::StateNotInternalized) => {
            Reason::Unsupported(tickets::START)
        }
        // A literal of the start beyond a resource bound of the build names an element the
        // build declines to compute (ruling a8).
        Some(BackendErrorKind::InsufficientStack | BackendErrorKind::DomainValueTooLarge) => {
            Reason::Exhausted
        }
        Some(BackendErrorKind::StackSegmentRefused | BackendErrorKind::SolverInit) => {
            Reason::HostDependent
        }
        // A watch the search ran under refused it at a sentence krust does not decide: the text's
        // answer is unsupported there, by the refusal's ticket.
        Some(BackendErrorKind::UndecidedText { ticket, .. }) => Reason::Unsupported(ticket),
        // A search sets no stop condition; should one be reported, it is a kind this table
        // does not answer.
        // BackendErrorKind is this crate's own, so a kind added to it fails to compile here until
        // it has a row.
        // [`direct_record_under`] refuses named readings before the search, answering
        // could-not-apply; should the search refuse them, it is a kind this table does not
        // answer either.
        Some(
            BackendErrorKind::StopConditionRefused
            | BackendErrorKind::InvalidReadings
            | BackendErrorKind::ReadingNotApplied,
        )
        | None => Reason::Unsupported(tickets::UNMAPPED),
    }
}

/// The reason of a stopped operation.
pub fn stop_reason(cause: &StopCause) -> Reason {
    match cause {
        StopCause::PollBound(_) => Reason::Exhausted,
        StopCause::HookExhausted { resource, .. } => match resource {
            Exhausted::Fuel | Exhausted::Memory => Reason::Exhausted,
            Exhausted::Time | Exhausted::Stack => Reason::HostDependent,
            // `Exhausted` is another crate's and `#[non_exhaustive]`: a resource it adds later
            // answers UNMAPPED, visibly, until it has a row.
            _ => Reason::Unsupported(tickets::UNMAPPED),
        },
        StopCause::Cancelled
        | StopCause::Deadline(_)
        | StopCause::StackExhausted(_)
        | StopCause::SolverPrelude(_) => Reason::HostDependent,
    }
}

/// The reason of a search failure, the cause of an incomplete entry or of a failed condition.
pub fn failure_reason<K>(failure: &SearchFailureOutput<K>) -> Reason {
    if failure.solver_unavailable() {
        return Reason::HostDependent;
    }
    match failure {
        SearchFailureOutput::OpenPoint { .. } => Reason::Unsupported(tickets::STRICT_STOP),
        SearchFailureOutput::IterationLimit { .. }
        | SearchFailureOutput::PredicateIterationLimit { .. } => Reason::Exhausted,
        // The stack the wire reports exhausted may be the system's refusal of a segment, which
        // the wire does not tell apart from the build's reservation.
        SearchFailureOutput::StackExhausted => Reason::HostDependent,
        SearchFailureOutput::EvaluationCycle { .. } => Reason::Unsupported(tickets::CYCLE),
        SearchFailureOutput::UnstatedApartness { entry, .. } => {
            Reason::Unsupported(apartness_ticket(entry))
        }
        // A value beyond a resource bound of the build exists; the run stopped at a resource
        // limit, not at a lack of meaning (ruling a8).
        SearchFailureOutput::UnsupportedHook {
            resource_bound: true,
            ..
        } => Reason::Exhausted,
        SearchFailureOutput::Builtin { .. }
        | SearchFailureOutput::InvalidBuiltinResultSymbol { .. }
        | SearchFailureOutput::UnsupportedHook { .. } => Reason::Unsupported(tickets::HOOK),
        SearchFailureOutput::UnstatedDefinedness { .. }
        | SearchFailureOutput::SurvivingMacroOrAlias { .. }
        | SearchFailureOutput::ConflictingResults { .. }
        | SearchFailureOutput::Smt { .. }
        | SearchFailureOutput::SmtPredicate { .. }
        | SearchFailureOutput::InconsistentGroundTruth { .. }
        | SearchFailureOutput::Match { .. }
        | SearchFailureOutput::Instantiation { .. }
        | SearchFailureOutput::Requires { .. }
        | SearchFailureOutput::Concreteness { .. }
        | SearchFailureOutput::Remainder { .. }
        | SearchFailureOutput::UndecidedPremise { .. } => Reason::Unsupported(tickets::UNDECIDED),
    }
}

/// The ticket of a match withheld because no sentence states a constructor apart from an
/// unvalued head (ruling a8 on rigid heads), by the entry that governs the head's value there
/// (`term::head::UnvaluedHead::entry`): an `anywhere{}()` head outside kk:t818-kore-anywhere-
/// apart's scope names [`tickets::UNSTATED_APARTNESS`] (within it the row decides the pair, and
/// no such withhold arises). Under kk:t14-total-no-equation,
/// kk:t296-total-silent-hook and kk:t13-fn-no-equation's row
/// `function-application-without-equation` the head has a value the text does not name, or may
/// have none, so the step is one krust does not decide ([`tickets::UNDECIDED`]).
fn apartness_ticket(entry: &str) -> &'static str {
    use k_rust_backend::term::head::UnvaluedHead;
    if entry == UnvaluedHead::UnstatedAnywhereApartness.entry() {
        tickets::UNSTATED_APARTNESS
    } else {
        tickets::UNDECIDED
    }
}

/// The reason of an incomplete entry of a search.
pub fn incomplete_reason<K>(entry: &IncompleteSearchOutput<K>) -> Reason {
    match entry {
        IncompleteSearchOutput::ResultBound
        | IncompleteSearchOutput::DepthBound { .. }
        | IncompleteSearchOutput::BreadthBound { .. }
        | IncompleteSearchOutput::PlacementBound { .. } => Reason::Exhausted,
        IncompleteSearchOutput::Indeterminate { reason, .. } => failure_reason(reason),
        IncompleteSearchOutput::Simplification { error, .. } => failure_reason(error),
        IncompleteSearchOutput::Cancelled { .. } => Reason::HostDependent,
        // No solver in the build is a fact of the build, not of the case.
        IncompleteSearchOutput::Smt {
            error: SmtFailureOutput::Unavailable,
            ..
        } => Reason::HostDependent,
        IncompleteSearchOutput::Match { .. } | IncompleteSearchOutput::Smt { .. } => {
            Reason::Unsupported(tickets::UNDECIDED)
        }
    }
}

/// The reason of a diagnostic on a state's path; `None` for one that answers nothing (a
/// contradicted `preserves-definedness` claim, [`claim_reason`]).
pub fn diagnostic_reason<K>(diagnostic: &BackendDiagnosticOutput<K>) -> Option<Reason> {
    Some(match diagnostic {
        BackendDiagnosticOutput::UndecidedCondition { reason, .. }
        | BackendDiagnosticOutput::UndecidedPredicate { reason, .. } => {
            indeterminacy_reason(reason)
        }
        BackendDiagnosticOutput::SimplificationBudgetExhausted { .. }
        | BackendDiagnosticOutput::RuleConditionUnsimplified { .. } => Reason::Exhausted,
        BackendDiagnosticOutput::RuleConditionFailed { failure, .. } => failure_reason(failure),
        BackendDiagnosticOutput::UnsupportedHookUnevaluated {
            resource_bound: true,
            ..
        } => Reason::Exhausted,
        BackendDiagnosticOutput::UnsupportedHookUnevaluated { .. } => {
            Reason::Unsupported(tickets::HOOK)
        }
        BackendDiagnosticOutput::UndefinedInitialInstances { .. } => {
            Reason::Unsupported(tickets::UNDECIDED)
        }
        BackendDiagnosticOutput::ImplementationChosenValue { .. } => {
            Reason::Unsupported(tickets::CHOSEN_VALUE)
        }
        BackendDiagnosticOutput::ContradictedClaim(claim) => return claim_reason(claim),
        // A stop no claim rests on, withdrawn and named (`BackendDiagnostic::WithdrawnStartStop`).
        BackendDiagnosticOutput::WithdrawnStartStop { .. } => return None,
    })
}

fn indeterminacy_reason<K>(reason: &ConditionIndeterminacyOutput<K>) -> Reason {
    match reason {
        ConditionIndeterminacyOutput::NoSolver => Reason::HostDependent,
        ConditionIndeterminacyOutput::ImplicationIndeterminate
        | ConditionIndeterminacyOutput::SmtUnknown { .. }
        | ConditionIndeterminacyOutput::InconsistentPathCondition
        | ConditionIndeterminacyOutput::Untranslatable { .. }
        | ConditionIndeterminacyOutput::NonFunctionalBinding
        | ConditionIndeterminacyOutput::UnboundResultVariables { .. } => {
            Reason::Unsupported(tickets::UNDECIDED)
        }
    }
}

/// The end `finals` of a run in the theory of the module `module` of `definition`, from the start
/// `start` of sort `sort`, in the normal form of a conditioned end (SCHEMA.md 2.3; the module
/// documentation's "The end"), in three stages, in this order:
/// 1. each final is read against the module (`validity::read_pattern`): it must be a valid
///    pattern there, at `sort`, since a final is a state the start's sort holds;
/// 2. each Float `\dv` is written in kore.k's one spelling of its value ([`kore_k_float_spelling`]),
///    then the end's normal form is taken (`end_form::normalize_end` at `sort`, of `start`, under
///    the text's collection laws), which may drop an operand, so the sort check is taken before it
///    on the finals as the search wrote them; the respelling comes before the normal form, whose
///    order of Set and Map elements reads the `\dv`'s text; the free variables of `start` keep
///    their names in every final, and a final's free variable that is not the start's is refused,
///    an unbound name;
/// 3. each normal final must have the shape of a final (`end_form::end_shape_violation`).
///
/// # Errors
/// [`DirectFailure`] where a final fails stage 1, 2 or 3, or holds a Float `\dv` that has no
/// reading as a literal: an end the search may not report, a defect of krust.
pub fn normal_end(
    definition: &Definition,
    module: &str,
    sort: &Sort,
    start: &Pattern,
    finals: &[Pattern],
) -> Result<Vec<Pattern>, DirectFailure> {
    for (index, pattern) in finals.iter().enumerate() {
        let reading = read_pattern(definition, module, pattern).map_err(|error| {
            DirectFailure(format!(
                "final {index} could not be read against the module {module}: {error}"
            ))
        })?;
        if let Some(violation) = reading.violation {
            return Err(DirectFailure(format!(
                "the search reports final {index}, no valid pattern of the module {module}: \
                 pattern node {}: {} ({})",
                violation.node,
                violation.message,
                violation.citation()
            )));
        }
        match reading.sort {
            Some(found) if found == *sort => {}
            Some(found) => {
                return Err(DirectFailure(format!(
                    "the search reports final {index} at the sort {found}, not the start's {sort}"
                )));
            }
            None => {
                return Err(DirectFailure(format!(
                    "the search reports final {index} at no known sort, not the start's {sort}"
                )));
            }
        }
    }
    let finals = kore_k_float_spelling(definition, finals)?;
    let normal = normalize_end(sort, &finals, start, &CollectionLaws::of(definition)).map_err(
        |unbound| {
            DirectFailure(format!(
                "the search reports an end of no normal form: {unbound}"
            ))
        },
    )?;
    if let Some(violation) = end_shape_violation(sort, &normal) {
        return Err(DirectFailure(format!(
            "the end's normal form fails the shape of a final: {violation}"
        )));
    }
    Ok(normal)
}

/// `finals` with each `\dv` at a sort `definition` declares with `hook{}("FLOAT.Float")` (of no
/// parameter) written in kore.k's one spelling of its value (`k_rust_domain::kore_k_float_text`):
/// the value's exact decimal expansion and the suffix `pNxM`, `16777216.0p24x8` for what krust
/// holds as `1.67772160e+07p24x8`. Every other `\dv` is kept as written.
///
/// Why. A final is answered in the vocabulary of the native flow's answers, which compares ends
/// as terms; SCHEMA.md 2.3 ("What stays out") leaves a spelling disagreement to the writing
/// convention or to the executor, never to the comparator. krust's own text of a binary32 or
/// binary64 value (`canonical_f32`, `canonical_f64`) is its term identity, a decimal rounded to 9
/// or 17 digits that reads back as the value only by rounding (`3.40282347e+38p24x8` is not the
/// number `(2^24 - 1) * 2^104`). kore.k writes the value's own number, the dyadic rational's
/// finite decimal expansion, which every reading of kk:t90-float-literal-forms (2) reads as that
/// datum with no rounding (the controls c326 and c932 argue their ends in it), and the Haskell
/// and LLVM legs write their ends so. The respelling names the same datum, so the end's meaning
/// is unchanged; only its spelling is the one the other writers use.
///
/// A literal above range is written in kore.k's spelling of its own rational
/// (`kore_k_float_text`; k-rust-a8's ruling of 2026-11-30): the exact decimal of the rational,
/// unrounded, and `pNxM`, `1` and 39 zeros then `.0p24x8` for what krust holds as `1.e39p24x8`.
/// Every reading of kk:t90-float-literal-forms's `out-of-range-literal` is a function of the
/// literal's rational and format, which both texts carry, so the end's meaning is unchanged
/// under each reading.
///
/// Kept as krust writes them, since kore.k's spelling has no text for them
/// ([`KoreKFloatRefusal`]): a NaN and an infinity.
///
/// # Errors
/// [`DirectFailure`] at a Float `\dv` whose text is not UTF-8 or names no literal: krust writes
/// none such, so it is a defect.
fn kore_k_float_spelling(
    definition: &Definition,
    finals: &[Pattern],
) -> Result<Vec<Pattern>, DirectFailure> {
    let float_sorts: std::collections::BTreeSet<&str> = definition
        .modules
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
            (parameters.is_empty() && attribute_string(attributes, "hook") == Some("FLOAT.Float"))
                .then_some(name.as_str())
        })
        .collect();
    let mut failure = None;
    let respelled = finals
        .iter()
        .map(|final_| {
            rebuild(final_, |node, children: Vec<Pattern>| {
                let Pattern::DomainValue {
                    sort: sort @ Sort::Application { name, arguments },
                    value,
                } = node
                else {
                    return clone_node(node, children);
                };
                if !arguments.is_empty() || !float_sorts.contains(name.as_str()) {
                    return node.clone();
                }
                let spelled = value
                    .as_utf8()
                    .map_err(|_| "its text is not UTF-8".to_owned())
                    .and_then(|written| match kore_k_float_text(written) {
                        Ok(text) => Ok(Some(text)),
                        Err(KoreKFloatRefusal::NaN | KoreKFloatRefusal::Infinity) => Ok(None),
                        Err(refusal @ KoreKFloatRefusal::Unreadable(_)) => Err(refusal.to_string()),
                    });
                match spelled {
                    Ok(Some(text)) => Pattern::DomainValue {
                        sort: sort.clone(),
                        value: text.into(),
                    },
                    Ok(None) => node.clone(),
                    Err(reason) => {
                        failure.get_or_insert_with(|| {
                            DirectFailure(format!(
                                "the end holds the Float domain value {node}, which names no \
                                 literal: {reason}"
                            ))
                        });
                        node.clone()
                    }
                }
            })
        })
        .collect();
    failure.map_or(Ok(respelled), Err)
}

/// Combines the reasons of one case into its answer, whatever their order:
/// 1. a stop of the host anywhere: no answer, since another host may answer otherwise;
/// 2. else an established absence of a model anywhere: `nomodel(<entries>)`, the set of every
///    entry any reason names, since each is a fact of the theory whatever any path left undone
///    ([`claim_reason`]), and the theory has no model by each of them (a8's ruling NOMODELSET:
///    paths that end in nomodel under different entries answer the union). The cause is each
///    entry's least cause in String order, in the entries' order, so neither the set nor the
///    cause depends on the reasons' order;
/// 3. else an `unsupported` anywhere: the least ticket in String order (kore.k's rule for two
///    tickets that meet, native/README.md, "Where tickets meet"), with the first cause that
///    names it; an `unsupported` branch is unsupported whatever the budget gives the others;
/// 4. else a spent budget anywhere, or a result beyond a resource bound of the build (a value
///    that exists and that the build declines to build: ruling a8): `exhausted`. A branch that
///    is unsupported for another reason stays so whatever a bound refused elsewhere, since a
///    larger build would still answer it `unsupported`;
/// 5. else a path whose finals differ between two models alike in every symbol's
///    interpretation: `undetermined(<entry>)`, the first found. It comes after every reason that
///    leaves a path's finals unknown (`unsupported`, `exhausted`): the end is the union of every
///    path's finals, and finals an unfinished path would add may hold both models' finals in each
///    model, so that the union agrees across them; only where every other path's finals are known
///    does the pair's disagreement reach the end;
/// 6. else `finals`.
///
/// A refusal is decided before any search (at load, or reading the start against the module), so
/// it never meets another reason.
fn combine<K>(
    reasons: Vec<(Reason, String)>,
    finals: Vec<K>,
) -> Result<DirectAnswer<K>, DirectFailure> {
    if let Some((_, cause)) = reasons
        .iter()
        .find(|(reason, _)| *reason == Reason::HostDependent)
    {
        return Err(DirectFailure(format!(
            "the run stopped for a reason of the host: {cause}"
        )));
    }
    // An established absence of a model is a fact of the theory, not of one path: whatever
    // else the search left undone, the theory has no model, so no start has a final in one.
    // Every entry found is named: the end is the set of them.
    let mut no_model: std::collections::BTreeMap<&'static str, &str> =
        std::collections::BTreeMap::new();
    for (reason, cause) in &reasons {
        if let Reason::NoModel(entries) = reason {
            for entry in *entries {
                let least = no_model.entry(*entry).or_insert(cause.as_str());
                if cause.as_str() < *least {
                    *least = cause.as_str();
                }
            }
        }
    }
    if !no_model.is_empty() {
        let cause = no_model.values().copied().collect::<Vec<_>>().join("; ");
        return Ok(DirectAnswer::NoModel {
            entries: no_model.into_keys().collect(),
            cause,
        });
    }
    let least = reasons
        .iter()
        .filter_map(|(reason, cause)| match reason {
            Reason::Unsupported(ticket) => Some((*ticket, cause)),
            Reason::Refused(_)
            | Reason::Exhausted
            | Reason::NoModel(_)
            | Reason::Undetermined(_)
            | Reason::HostDependent => None,
        })
        .min_by_key(|(ticket, _)| *ticket);
    if let Some((ticket, cause)) = least {
        return Ok(DirectAnswer::Unsupported {
            ticket,
            cause: cause.clone(),
        });
    }
    if let Some((_, cause)) = reasons
        .iter()
        .find(|(reason, _)| *reason == Reason::Exhausted)
    {
        return Ok(DirectAnswer::Exhausted {
            cause: cause.clone(),
        });
    }
    if let Some((Reason::Undetermined(entry), cause)) = reasons
        .iter()
        .find(|(reason, _)| matches!(reason, Reason::Undetermined(_)))
    {
        return Ok(DirectAnswer::Undetermined {
            entry,
            cause: cause.clone(),
        });
    }
    if let Some((Reason::Refused(entry), cause)) = reasons.first() {
        return Ok(DirectAnswer::Refused {
            entry,
            cause: cause.clone(),
        });
    }
    Ok(DirectAnswer::Finals(finals))
}

/// The answer of a `final` search's `response` in reading mode `mode`; `end` takes the finals of
/// an answer that is `finals` to the end answered, or to a defect ([`normal_end`] for KORE
/// patterns). It is taken only where every other member of the response gives no reason: an
/// `unsupported`, `exhausted` or failed answer states no finals.
///
/// Every member of the response has a row: each incomplete entry, each diagnostic of a state's
/// path (finals and entries alike, but for the start's undecided definedness on a final of a
/// theory that states no rewrite axiom, `rewrites_stated` false, which is no reason there), and
/// the response's own lists: the values the definition
/// leaves open that it read, contradicted claims, allowance refusals, unsupported hooks,
/// short-circuit readings, effects, and readings. A strict search takes no reading, so one in
/// its response is a defect, no answer; a default search's readings are no reason, they are the
/// record's ([`reading_ids`]). A start found to have no instance (`initialBottom`)
/// denotes no value, so it has no final configuration: `kk:t07-undefined-initial-term`
/// [ruling] statement, entry.toml:12 ("An initial term that denotes no value puts nothing in
/// the k cell: ... no configuration to rewrite and no final configuration").
pub fn search_answer<K: Clone>(
    response: &SearchResponse<K>,
    mode: ReadingModeArg,
    rewrites_stated: bool,
    end: impl FnOnce(Vec<K>) -> Result<Vec<K>, DirectFailure>,
) -> Result<DirectAnswer<K>, DirectFailure> {
    search_answer_under(
        response,
        mode,
        &NamedReadings::default(),
        rewrites_stated,
        end,
    )
}

/// [`search_answer`] of a search under the named readings `named`: a strict search takes those
/// and no other reading, so one other in its response is a defect, no answer.
///
/// # Errors
/// As [`search_answer`].
pub fn search_answer_under<K: Clone>(
    response: &SearchResponse<K>,
    mode: ReadingModeArg,
    named: &NamedReadings,
    rewrites_stated: bool,
    end: impl FnOnce(Vec<K>) -> Result<Vec<K>, DirectFailure>,
) -> Result<DirectAnswer<K>, DirectFailure> {
    let unnamed = response
        .readings
        .iter()
        .filter(|reading| named.reading_of(&reading.parameter) != Some(reading.reading.as_str()))
        .count();
    if mode == ReadingModeArg::Strict && unnamed > 0 {
        return Err(DirectFailure(format!(
            "a strict search took {unnamed} reading(s) of an open parameter its named readings \
             do not name"
        )));
    }
    if response.initial_bottom && !response.states.is_empty() {
        return Err(DirectFailure(
            "a search whose start has no instance reports final states".to_owned(),
        ));
    }
    let mut reasons = Vec::new();
    for entry in &response.incomplete {
        reasons.push((incomplete_reason(entry), incomplete_cause(entry)));
    }
    let entry_states = response.incomplete.iter().flat_map(|entry| match entry {
        IncompleteSearchOutput::ResultBound => Vec::new(),
        IncompleteSearchOutput::BreadthBound { states, .. } => states.iter().collect(),
        IncompleteSearchOutput::DepthBound { state, .. }
        | IncompleteSearchOutput::Indeterminate { state, .. }
        | IncompleteSearchOutput::Cancelled { state }
        | IncompleteSearchOutput::Simplification { state, .. }
        | IncompleteSearchOutput::Match { state, .. }
        | IncompleteSearchOutput::PlacementBound { state, .. }
        | IncompleteSearchOutput::Smt { state, .. } => vec![state],
    });
    let final_states = response
        .states
        .iter()
        .map(|state| (state, !rewrites_stated && state.depth == 0));
    let entries = entry_states.map(|state| (state, false));
    for (state, final_of_no_step) in final_states.chain(entries) {
        for diagnostic in &state.diagnostics {
            // In a theory that states no rewrite axiom no state has a successor
            // (kk:t02-step-successors: the closure at each sort has no disjunct), so every state
            // is final and a final is the start itself, its term the start's or one the theory's
            // equations make equal to it, which no match cut, since there is no rule to match. An
            // application denotes no element where an argument denotes none, so that term
            // denotes no state where the start's open definedness fails: the final denotes
            // exactly the start's states, however many the start denotes
            // (kk:t413-inj-no-subsort-pair [ruling] (5)). Where a rewrite axiom is stated the row
            // stands, at every depth: a final reached in no step is one no rule was found to
            // rewrite, and that finding may read more than the theory states (a rule the load
            // did not take, such as one that matches an injection along no stated subsort). A
            // state the search left incomplete keeps the row too.
            if final_of_no_step
                && matches!(
                    diagnostic,
                    BackendDiagnosticOutput::UndefinedInitialInstances { .. }
                )
            {
                continue;
            }
            if let Some(reason) = diagnostic_reason(diagnostic) {
                reasons.push((
                    reason,
                    format!("a path's diagnostic {}", diagnostic_name(diagnostic)),
                ));
            }
        }
    }
    for chosen in &response.implementation_chosen_values {
        reasons.push((
            Reason::Unsupported(tickets::CHOSEN_VALUE),
            format!(
                "an implementation-chosen value of {} ({})",
                chosen.hook,
                class_and_row(&chosen.class, chosen.row.as_deref())
            ),
        ));
    }
    // Each contradicted claim answers by the gate `krun` answers by ([`claim_reason`]).
    for claim in &response.contradicted_claims {
        if let Some(reason) = claim_reason(claim) {
            reasons.push((
                reason,
                format!(
                    "a contradicted claim{} ({} contradicted claim(s) in all)",
                    if claim.ground {
                        ", ground"
                    } else {
                        ", not ground"
                    },
                    response.contradicted_claims.len()
                ),
            ));
        }
    }
    for refusal in &response.allowance_refusals {
        reasons.push((
            Reason::Exhausted,
            format!("the memory allowance refused a result of {}", refusal.hook),
        ));
    }
    for hook in &response.unsupported_hooks {
        reasons.push(if hook.resource_bound {
            (
                Reason::Exhausted,
                format!(
                    "a resource bound of the build refused a result of {}: {}",
                    hook.hook, hook.reason
                ),
            )
        } else {
            (
                Reason::Unsupported(tickets::HOOK),
                format!("an unsupported hook {}: {}", hook.hook, hook.reason),
            )
        });
    }
    if !response.short_circuit_readings.is_empty() {
        reasons.push((
            Reason::Unsupported(tickets::SHORT_CIRCUIT),
            format!(
                "{} short-circuit reading(s)",
                response.short_circuit_readings.len()
            ),
        ));
    }
    if !response.effects.is_empty() {
        reasons.push((
            Reason::Unsupported(tickets::EFFECTS),
            format!("{} effect(s)", response.effects.len()),
        ));
    }
    let finals = response
        .states
        .iter()
        .map(|state| state.state.clone())
        .collect();
    match combine(reasons, finals)? {
        DirectAnswer::Finals(finals) => end(finals).map(DirectAnswer::Finals),
        answer @ (DirectAnswer::Refused { .. }
        | DirectAnswer::Unsupported { .. }
        | DirectAnswer::Exhausted { .. }
        | DirectAnswer::NoModel { .. }
        | DirectAnswer::CouldNotApply { .. }
        | DirectAnswer::Unwritable { .. }
        | DirectAnswer::Undetermined { .. }) => Ok(answer),
    }
}

fn incomplete_cause<K>(entry: &IncompleteSearchOutput<K>) -> String {
    match entry {
        IncompleteSearchOutput::ResultBound => "the result bound".to_owned(),
        IncompleteSearchOutput::DepthBound { open: None, .. } => "the depth bound".to_owned(),
        // The user's limit, its state's term resting on an open point a strict search stopped
        // its claim at.
        IncompleteSearchOutput::DepthBound {
            open: Some(reason), ..
        } => format!(
            "the depth bound, the term its state reached resting on {}",
            failure_cause(reason)
        ),
        IncompleteSearchOutput::BreadthBound { open, .. } if open.is_empty() => {
            "the breadth bound".to_owned()
        }
        IncompleteSearchOutput::BreadthBound { open, .. } => format!(
            "the breadth bound, terms its frontier reached resting on {}",
            open.iter()
                .map(|(_, reason)| failure_cause(reason))
                .collect::<Vec<_>>()
                .join("; ")
        ),
        IncompleteSearchOutput::PlacementBound { bound, .. } => {
            format!("the placement bound {bound}")
        }
        IncompleteSearchOutput::Indeterminate { reason, .. } => {
            format!("an indeterminate step: {}", failure_cause(reason))
        }
        IncompleteSearchOutput::Simplification { error, .. } => {
            format!("a simplification error: {}", failure_cause(error))
        }
        IncompleteSearchOutput::Cancelled { .. } => "cancelled".to_owned(),
        IncompleteSearchOutput::Match { .. } => "an undecided match".to_owned(),
        IncompleteSearchOutput::Smt { .. } => "an undecided solver query".to_owned(),
    }
}

fn failure_cause<K>(failure: &SearchFailureOutput<K>) -> String {
    match failure {
        SearchFailureOutput::OpenPoint {
            parameter,
            parameters,
            ..
        } => match OpenPointNames::read(parameter.as_ref(), parameters.as_ref()).as_slice() {
            [parameter] => format!("open-point (strict stop at the parameter {parameter})"),
            names => format!(
                "open-point (strict stop at the parameters {} together)",
                names.join(", ")
            ),
        },
        SearchFailureOutput::UnsupportedHook { hook, reason, .. } => {
            format!("unsupported-hook {hook}: {reason}")
        }
        SearchFailureOutput::IterationLimit { limit, .. } => format!("iteration-limit {limit}"),
        SearchFailureOutput::PredicateIterationLimit { limit, .. } => {
            format!("predicate-iteration-limit {limit}")
        }
        SearchFailureOutput::EvaluationCycle { steps, .. } => format!("evaluation-cycle {steps}"),
        SearchFailureOutput::UnstatedApartness {
            head,
            constructor,
            entry,
            ..
        } => format!(
            "unstated-apartness of an application of {head} and of the constructor \
             {constructor} ({entry})"
        ),
        SearchFailureOutput::UnstatedDefinedness { .. }
        | SearchFailureOutput::StackExhausted
        | SearchFailureOutput::SurvivingMacroOrAlias { .. }
        | SearchFailureOutput::Builtin { .. }
        | SearchFailureOutput::ConflictingResults { .. }
        | SearchFailureOutput::Smt { .. }
        | SearchFailureOutput::SmtPredicate { .. }
        | SearchFailureOutput::InconsistentGroundTruth { .. }
        | SearchFailureOutput::InvalidBuiltinResultSymbol { .. }
        | SearchFailureOutput::Match { .. }
        | SearchFailureOutput::Instantiation { .. }
        | SearchFailureOutput::Requires { .. }
        | SearchFailureOutput::Concreteness { .. }
        | SearchFailureOutput::Remainder { .. }
        | SearchFailureOutput::UndecidedPremise { .. } => failure_kind(failure).to_owned(),
    }
}

fn failure_kind<K>(failure: &SearchFailureOutput<K>) -> &'static str {
    match failure {
        SearchFailureOutput::UnstatedDefinedness { .. } => "unstated-definedness",
        SearchFailureOutput::StackExhausted => "stack-exhausted",
        SearchFailureOutput::SurvivingMacroOrAlias { .. } => "surviving-macro-or-alias",
        SearchFailureOutput::Builtin { .. } => "builtin",
        SearchFailureOutput::ConflictingResults { .. } => "conflicting-results",
        SearchFailureOutput::Smt { .. } => "smt",
        SearchFailureOutput::SmtPredicate { .. } => "smt-predicate",
        SearchFailureOutput::InconsistentGroundTruth { .. } => "inconsistent-ground-truth",
        SearchFailureOutput::IterationLimit { .. } => "iteration-limit",
        SearchFailureOutput::PredicateIterationLimit { .. } => "predicate-iteration-limit",
        SearchFailureOutput::EvaluationCycle { .. } => "evaluation-cycle",
        SearchFailureOutput::InvalidBuiltinResultSymbol { .. } => "invalid-builtin-result-symbol",
        SearchFailureOutput::UnsupportedHook { .. } => "unsupported-hook",
        SearchFailureOutput::Match { .. } => "match",
        SearchFailureOutput::UnstatedApartness { .. } => "unstated-apartness",
        SearchFailureOutput::Instantiation { .. } => "instantiation",
        SearchFailureOutput::Requires { .. } => "requires",
        SearchFailureOutput::Concreteness { .. } => "concreteness",
        SearchFailureOutput::Remainder { .. } => "remainder",
        SearchFailureOutput::OpenPoint { .. } => "open-point",
        SearchFailureOutput::UndecidedPremise { .. } => "undecided-premise",
    }
}

fn diagnostic_name<K>(diagnostic: &BackendDiagnosticOutput<K>) -> String {
    match diagnostic {
        BackendDiagnosticOutput::UndecidedCondition { rule_id, .. } => {
            format!("undecided-condition ({rule_id})")
        }
        BackendDiagnosticOutput::UndecidedPredicate { .. } => "undecided-predicate".to_owned(),
        BackendDiagnosticOutput::SimplificationBudgetExhausted { limit, .. } => {
            format!("simplification-budget-exhausted {limit}")
        }
        BackendDiagnosticOutput::RuleConditionUnsimplified { rule_id, .. } => {
            format!("rule-condition-unsimplified ({rule_id})")
        }
        BackendDiagnosticOutput::RuleConditionFailed { failure, .. } => {
            format!("rule-condition-failed: {}", failure_cause(failure))
        }
        BackendDiagnosticOutput::UnsupportedHookUnevaluated { hook, reason, .. } => {
            format!("unsupported-hook-unevaluated {hook}: {reason}")
        }
        BackendDiagnosticOutput::WithdrawnStartStop {
            parameter,
            parameters,
            ..
        } => {
            let names = parameter
                .iter()
                .chain(parameters.iter().flatten())
                .map(String::as_str)
                .collect::<Vec<_>>();
            format!("withdrawn-start-stop ({})", names.join(", "))
        }
        BackendDiagnosticOutput::UndefinedInitialInstances { .. } => {
            "undefined-initial-instances".to_owned()
        }
        BackendDiagnosticOutput::ImplementationChosenValue { hook, class, row } => {
            format!(
                "implementation-chosen-value {hook} ({})",
                class_and_row(class, row.as_deref())
            )
        }
        BackendDiagnosticOutput::ContradictedClaim(_) => "contradicted-claim".to_owned(),
    }
}

/// A mark's class, then the registry row it names where it names one: `order, row
/// collection-member-order`.
fn class_and_row(class: &str, row: Option<&str>) -> String {
    match row {
        Some(row) => format!("{class}, row {row}"),
        None => class.to_owned(),
    }
}

/// The full id of a reading of an open parameter, `kk:<entry>#<reading>`, or
/// `kk:<entry>/<point>#<reading>` for a parameter that decides one point of an entry of several
/// (`open_point::Parameter::reading_id`, `open_point::Parameter::point`): the parameter's
/// catalogue entry (`open_point::Parameter::entry`), its point where it has one, and the name of
/// one of that entry's `[[reading]]` tables, the spelling `kcore/open-points.toml` writes a
/// reading in (:131, `kk:t260-cell-collection-subsort#one-cell-collection`).
///
/// # Errors
/// [`DirectFailure`] for a parameter the registry does not name: a defect of krust.
pub fn reading_id(parameter: &str, reading: &str) -> Result<String, DirectFailure> {
    let named = k_rust_backend::open_point::Parameter::listed(parameter).ok_or_else(|| {
        DirectFailure(format!(
            "a reading of {parameter}, which krust's registry does not name"
        ))
    })?;
    Ok(named.reading_id(reading))
}

/// Every reading the search recorded, each once, as full ids ([`reading_id`]), sorted: the
/// response's own list, which holds those of work on no reported path too, and those of each
/// state's path, the finals' and the incomplete entries'. Where a reading was taken stays in
/// krust's own detail (the states' `readings`, the trace).
///
/// # Errors
/// [`DirectFailure`] for a reading of a parameter the registry does not name.
pub fn reading_ids<K>(response: &SearchResponse<K>) -> Result<Vec<String>, DirectFailure> {
    let mut ids = std::collections::BTreeSet::new();
    for reading in recorded_readings(response) {
        ids.insert(reading_id(&reading.parameter, &reading.reading)?);
    }
    Ok(ids.into_iter().collect())
}

/// The distinct values krust picks for itself among every reading the search recorded
/// ([`reading_ids`]'s), sorted, each `{row, pick}` ([`PickOutput`]): a default run takes such a
/// pick at a row whose choice gives `rest`, `unspecified` included; a strict run takes none.
pub fn picks<K>(response: &SearchResponse<K>) -> Vec<PickOutput> {
    let readings = recorded_readings(response).cloned().collect::<Vec<_>>();
    picks_of_readings(&readings)
}

/// Every reading the search recorded: the response's own list and those of each state's path,
/// the finals' and the incomplete entries'.
fn recorded_readings<K>(response: &SearchResponse<K>) -> impl Iterator<Item = &ReadingOutput> {
    let entry_states = response.incomplete.iter().flat_map(|entry| match entry {
        IncompleteSearchOutput::ResultBound => Vec::new(),
        IncompleteSearchOutput::BreadthBound { states, .. } => states.iter().collect(),
        IncompleteSearchOutput::DepthBound { state, .. }
        | IncompleteSearchOutput::Indeterminate { state, .. }
        | IncompleteSearchOutput::Cancelled { state }
        | IncompleteSearchOutput::Simplification { state, .. }
        | IncompleteSearchOutput::Match { state, .. }
        | IncompleteSearchOutput::PlacementBound { state, .. }
        | IncompleteSearchOutput::Smt { state, .. } => vec![state],
    });
    response.readings.iter().chain(
        response
            .states
            .iter()
            .chain(entry_states)
            .flat_map(|state| state.readings.iter()),
    )
}

/// krust's record of a native case: its answer, and beside it, never inside it, the readings of
/// open parameters the run used, as full reading ids (k-rust-a8's ruling: every leg's record
/// carries `readings`; an empty list says no reading was used). A strict run uses none; an answer
/// decided before the search (at parse or load) uses none. `picks` names those of them that are
/// krust's own picks at a row whose choice gives `rest` ([`picks`]), by row and pick name, so
/// that a consumer tells a pick from a decided reading of the same name at another row;
/// `readings` lists them too.
#[derive(Clone, Debug, PartialEq)]
pub struct DirectRecord {
    pub answer: DirectAnswer,
    pub readings: Vec<String>,
    pub picks: Vec<PickOutput>,
}

/// The kind of answer of a [`RecordDocument`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum AnswerKind {
    Finals,
    Refused,
    Unsupported,
    Exhausted,
    /// `nomodel`, kore.k's spelling of the answer (`nomodel(..)`) and of an end's key.
    #[serde(rename = "nomodel")]
    NoModel,
    CouldNotApply,
    /// `unwritable`, kore.k's spelling of the answer (`unwritable(..)`) and of an end's key:
    /// the document's `sort` and `reason` (the entry) are its two arguments.
    Unwritable,
    /// `undetermined`, kore.k's spelling of the answer (`undetermined(..)`) and of an end's key:
    /// the document's `reason` (the entry with its part) is its one argument, and it has no
    /// `finals`.
    Undetermined,
}

/// The reason of a refused, unsupported, unwritable or undetermined answer, or one of the entries
/// of a nomodel answer: the entry id (with its part, for undetermined) or ticket, and the K
/// `String` kore.k's answer holds for it ([`reason_term`]; for nomodel, as an element of its
/// `Set`, [`nomodel_term`]) as KAST JSON v4 and as K text.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct ReasonDocument {
    pub value: String,
    pub kast: String,
    pub text: String,
}

/// A [`DirectRecord`] as JSON, the document the binding gives an adapter:
/// `{answer, finals?, reason?, reasons?, cause?, parameter?, parameters?, sort?, readings,
/// picks}`, `finals` each a KORE JSON v1 document (a string), `reason` the one entry or ticket
/// of a `refused`, `unsupported`, `unwritable` or `undetermined` answer, `reasons` the entries of
/// a `nomodel` answer (never empty, each once, sorted by `value` in code-point order: the
/// elements of the `Set` kore.k's `nomodel(_)` holds, [`nomodel_term`]), `parameter` the one
/// parameter of a `could-not-apply` answer or `parameters` its several, in the registry's row
/// order (exactly one of the two on that answer, [`OpenPointNames`]), `sort` an `unwritable`
/// answer's sort as KORE text, `picks` each `{row, pick}`. `readings` is required: a document
/// without it does not read. `picks` is always written, `[]` when none; a document without it
/// reads as one with none, as a record written before the member was.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
// The derived (de)serialiser is `Self::serialize` / `Self::deserialize`; the trait impls below
// read through it and then refuse a document whose `parameter` / `parameters` name no set.
#[serde(remote = "Self")]
pub struct RecordDocument {
    pub answer: AnswerKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub finals: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<ReasonDocument>,
    /// The entries of a `nomodel` answer, sorted by `value`; absent on every other answer.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reasons: Option<Vec<ReasonDocument>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cause: Option<String>,
    /// The registry parameter a `could-not-apply` answer names where it names one; absent on
    /// every other answer.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameter: Option<String>,
    /// The registry parameters a `could-not-apply` answer names where it names several, in the
    /// registry's row order; absent on every other answer.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameters: Option<Vec<String>>,
    /// The collection sort an `unwritable` answer names, as KORE text (k-rust's KORE printer);
    /// absent on every other answer.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sort: Option<String>,
    pub readings: Vec<String>,
    #[serde(default)]
    pub picks: Vec<PickOutput>,
}

impl serde::Serialize for RecordDocument {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        Self::serialize(self, serializer)
    }
}

/// A record document is read only with at most one of `parameter` and `parameters`, and a
/// `could-not-apply` one with exactly one ([`OpenPointNames::from_fields`]): with both it would
/// name one parameter and several, and a could-not-apply answer with neither names no hypothesis
/// it could not apply.
impl<'de> serde::Deserialize<'de> for RecordDocument {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let document = Self::deserialize(deserializer)?;
        const KEYS: (&str, &str) = ("parameter", "parameters");
        match OpenPointNames::from_fields(
            document.parameter.as_ref(),
            document.parameters.as_ref(),
            KEYS,
        ) {
            Ok(None) if document.answer == AnswerKind::CouldNotApply => {
                Err(serde::de::Error::custom(
                    "a could-not-apply record has neither `parameter` nor `parameters`: it names \
                     no hypothesis it could not apply",
                ))
            }
            Ok(_) => Ok(document),
            Err(reason) => Err(serde::de::Error::custom(format!(
                "a record document is no writing of a set of parameters: {reason}"
            ))),
        }
    }
}

impl RecordDocument {
    /// Reads a record document, refusing one without `readings` or with another member.
    ///
    /// # Errors
    /// The JSON reader's error.
    pub fn from_json(json: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(json)
    }
}

impl DirectRecord {
    /// The record as its JSON document.
    ///
    /// # Errors
    /// [`DirectFailure`] where a final or a reason cannot be written.
    pub fn document(&self) -> Result<RecordDocument, DirectFailure> {
        let reason_document = |value: &str| -> Result<ReasonDocument, DirectFailure> {
            let term = reason_term(value);
            Ok(ReasonDocument {
                value: value.to_owned(),
                kast: crate::kast::json::to_string(&term)
                    .map_err(|error| DirectFailure(error.to_string()))?,
                text: crate::kast::printer::Printer::new()
                    .try_print_term(&term)
                    .map_err(|error| DirectFailure(error.to_string()))?,
            })
        };
        let (parameter, parameters) =
            if let DirectAnswer::CouldNotApply { points, .. } = &self.answer {
                points.clone().fields()
            } else {
                (None, None)
            };
        let (answer, finals, reason, cause) = match &self.answer {
            DirectAnswer::Finals(finals) => (
                AnswerKind::Finals,
                Some(
                    finals
                        .iter()
                        .map(k_rust_kore::kore::json::to_string)
                        .collect::<Result<Vec<_>, _>>()
                        .map_err(|error| DirectFailure(error.to_string()))?,
                ),
                None,
                None,
            ),
            DirectAnswer::Refused { entry, cause } => (
                AnswerKind::Refused,
                None,
                Some(reason_document(entry)?),
                Some(cause.clone()),
            ),
            DirectAnswer::Unsupported { ticket, cause } => (
                AnswerKind::Unsupported,
                None,
                Some(reason_document(ticket)?),
                Some(cause.clone()),
            ),
            DirectAnswer::Exhausted { cause } => {
                (AnswerKind::Exhausted, None, None, Some(cause.clone()))
            }
            DirectAnswer::NoModel { cause, .. } => {
                (AnswerKind::NoModel, None, None, Some(cause.clone()))
            }
            DirectAnswer::CouldNotApply { cause, .. } => {
                (AnswerKind::CouldNotApply, None, None, Some(cause.clone()))
            }
            DirectAnswer::Unwritable { entry, cause, .. } => (
                AnswerKind::Unwritable,
                None,
                Some(reason_document(entry)?),
                Some(cause.clone()),
            ),
            DirectAnswer::Undetermined { entry, cause } => (
                AnswerKind::Undetermined,
                None,
                Some(reason_document(entry)?),
                Some(cause.clone()),
            ),
        };
        let sort = if let DirectAnswer::Unwritable { sort, .. } = &self.answer {
            Some(sort.to_string())
        } else {
            None
        };
        // A set's elements in code-point order (`BTreeSet<&str>` orders by bytes, which UTF-8
        // keeps in code-point order); an empty set is no nomodel answer.
        let reasons = if let DirectAnswer::NoModel { entries, .. } = &self.answer {
            if entries.is_empty() {
                return Err(DirectFailure("a nomodel answer names no entry".to_owned()));
            }
            Some(
                entries
                    .iter()
                    .map(|entry| reason_document(entry))
                    .collect::<Result<Vec<_>, _>>()?,
            )
        } else {
            None
        };
        Ok(RecordDocument {
            answer,
            finals,
            reason,
            reasons,
            cause,
            parameter,
            parameters,
            sort,
            readings: self.readings.clone(),
            picks: self.picks.clone(),
        })
    }
}

fn reason_answer<K>(reason: Reason, cause: String) -> Result<DirectAnswer<K>, DirectFailure> {
    match reason {
        Reason::Refused(entry) => Ok(DirectAnswer::Refused { entry, cause }),
        Reason::Unsupported(ticket) => Ok(DirectAnswer::Unsupported { ticket, cause }),
        Reason::Exhausted => Ok(DirectAnswer::Exhausted { cause }),
        Reason::NoModel(entries) => Ok(DirectAnswer::NoModel {
            entries: entries.iter().copied().collect(),
            cause,
        }),
        Reason::Undetermined(entry) => Ok(DirectAnswer::Undetermined { entry, cause }),
        Reason::HostDependent => Err(DirectFailure(format!(
            "the run stopped for a reason of the host: {cause}"
        ))),
    }
}

/// The search's own budget, counted in steps and states, never in time or memory, so that a run
/// that spends it answers `exhausted` the same way on every host.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Budget {
    /// The rewrite steps of a path (`maxDepth`): past them, a `depth-bound` entry.
    pub max_depth: u64,
    /// The states of the search's frontier (`maxBreadth`): a frontier that holds more is a
    /// `breadth-bound` entry, so a branching run is bounded in states as a deep one is in steps.
    pub max_breadth: usize,
}

/// krust's answer to a native case: the KORE text `definition_kore`, the theory of its module
/// `module_name`, and a strict `final` search from the pattern `start_kore` within `budget`
/// ([`direct_record`] in strict mode, whose record holds no reading).
///
/// # Errors
/// [`DirectFailure`] where the run gives no answer: a stop of the host, or a defect of krust.
pub fn direct_answer(
    definition_kore: &str,
    module_name: &str,
    start_kore: &str,
    budget: Budget,
) -> Result<DirectAnswer, DirectFailure> {
    direct_record(
        definition_kore,
        module_name,
        start_kore,
        budget,
        ReadingModeArg::Strict,
    )
    .map(|record| record.answer)
}

/// krust's record of a native case: the KORE text `definition_kore`, the theory of its module
/// `module_name`, and a `final` search in reading mode `mode` from the pattern `start_kore`,
/// within `budget`, with the backend's default solver budget (Z3 resource units, never the
/// clock). The native flow's leg asks for `strict`; `default` gives the end under the
/// registry's decided readings, which the record names.
///
/// # Errors
/// [`DirectFailure`] where the run gives no answer: a stop of the host, or a defect of krust.
pub fn direct_record(
    definition_kore: &str,
    module_name: &str,
    start_kore: &str,
    budget: Budget,
    mode: ReadingModeArg,
) -> Result<DirectRecord, DirectFailure> {
    direct_record_under(
        definition_kore,
        module_name,
        start_kore,
        budget,
        mode,
        &[] as &[&str],
    )
}

/// The full ids of the named readings `named`, sorted ([`reading_id`]).
fn named_ids(named: &NamedReadings) -> Vec<String> {
    let mut ids: Vec<String> = named
        .readings()
        .iter()
        .filter_map(|reading| reading_id(reading.parameter, reading.reading).ok())
        .collect();
    ids.sort();
    ids
}

/// The could-not-apply record of the hypotheses at `points` krust cannot apply: no reading is
/// taken.
fn could_not_apply(points: OpenPointNames, cause: String) -> DirectRecord {
    DirectRecord {
        answer: DirectAnswer::CouldNotApply { points, cause },
        readings: Vec::new(),
        picks: Vec::new(),
    }
}

/// The could-not-apply record of a run under named readings that stopped at a step open at the
/// named `parameters` (in the registry's row order, at least one), `hypotheses` the named
/// reading of each, in the same order: the record names every one of them, `parameter` for one
/// and `parameters` for several, and its cause names every hypothesis. A stop open at several
/// named points together is at no one of them, so none of them alone is what was not applied.
fn named_stop_record(parameters: Vec<String>, hypotheses: &[String]) -> DirectRecord {
    let cause = match (hypotheses, parameters.as_slice()) {
        ([hypothesis], [parameter]) => format!(
            "krust cannot apply the hypothesis {hypothesis}: the run met a step at {parameter} \
             that computes by another reading, and stopped there"
        ),
        (hypotheses, parameters) => format!(
            "krust cannot apply the hypotheses {}: the run met a step at {} together that \
             computes by other readings, and stopped there",
            hypotheses.join(", "),
            parameters.join(", ")
        ),
    };
    let points = match <[String; 1]>::try_from(parameters) {
        Ok([parameter]) => OpenPointNames::One(parameter),
        Err(parameters) => OpenPointNames::Several(parameters),
    };
    could_not_apply(points, cause)
}

/// The parameters a search under `named` stopped at, taking no reading, that `named` names, in
/// the registry's row order, of the first stop at which it names any: under the named readings
/// a run stops at a point they name only where a step there computes by another reading than
/// theirs (`open_point::answer`; at a stop open at several points together, where every
/// alternative they name is so, `open_point::answer_either`), so the hypothesis is not applied
/// at any of them.
fn stopped_at_named<K>(response: &SearchResponse<K>, named: &NamedReadings) -> Option<Vec<String>> {
    let named_stop = |failure: &SearchFailureOutput<K>| {
        if let SearchFailureOutput::OpenPoint {
            parameter,
            parameters,
            ..
        } = failure
        {
            let named: Vec<String> = OpenPointNames::read(parameter.as_ref(), parameters.as_ref())
                .into_iter()
                .filter(|parameter| named.reading_of(parameter).is_some())
                .map(str::to_owned)
                .collect();
            (!named.is_empty()).then_some(named)
        } else {
            None
        }
    };
    response.incomplete.iter().find_map(|entry| {
        if let IncompleteSearchOutput::Indeterminate { reason, .. }
        | IncompleteSearchOutput::Simplification { error: reason, .. } = entry
        {
            named_stop(reason)
        } else {
            None
        }
    })
}

/// [`direct_record`] under the named readings `readings`, each a reading id
/// `kk:<entry>[/<point>]#<reading>` (`k_rust_backend::open_point::NamedReadings`): the end
/// under them, the run taking each named reading at its point in either mode and reading the
/// points they do not name as `mode` says. The record's `readings` lists the named readings
/// whole beside those the run took, so a consumer reads `readings ⊇ H`; its `picks` name none of
/// them.
///
/// The answer is [`DirectAnswer::CouldNotApply`], naming the parameter and taking no reading,
/// where krust's code has no path that takes a named reading (refused before the text is read),
/// where the definition's load read the parameter by another reading, or where the run met a
/// step at a named parameter that computes by another reading and stopped there (at a step open
/// at several named parameters together, naming every one of them, [`named_stop_record`]).
///
/// # Errors
/// [`DirectFailure`] where the run gives no answer, as [`direct_record`]'s, and where `readings`
/// is malformed: an id that names no open point or no reading of it, an entry of several points
/// named without its point, or two readings of one point.
pub fn direct_record_under<S: AsRef<str>>(
    definition_kore: &str,
    module_name: &str,
    start_kore: &str,
    budget: Budget,
    mode: ReadingModeArg,
    readings: &[S],
) -> Result<DirectRecord, DirectFailure> {
    record_under(
        definition_kore,
        module_name,
        start_kore,
        budget,
        mode,
        readings,
        true,
    )
}

/// [`direct_record_under`] without the whole-text step (`crate::whole_text`): the record the run
/// gives where an undecided sentence is not refused and a sentence decided false does not make
/// the answer `nomodel`. For measuring which answers that step replaces only; no answer of krust
/// is this record where such a sentence stands.
///
/// # Errors
/// As [`direct_record_under`]'s.
#[doc(hidden)]
pub fn direct_record_unrefused<S: AsRef<str>>(
    definition_kore: &str,
    module_name: &str,
    start_kore: &str,
    budget: Budget,
    mode: ReadingModeArg,
    readings: &[S],
) -> Result<DirectRecord, DirectFailure> {
    record_under(
        definition_kore,
        module_name,
        start_kore,
        budget,
        mode,
        readings,
        false,
    )
}

fn record_under<S: AsRef<str>>(
    definition_kore: &str,
    module_name: &str,
    start_kore: &str,
    budget: Budget,
    mode: ReadingModeArg,
    readings: &[S],
    refuse_undecided: bool,
) -> Result<DirectRecord, DirectFailure> {
    let named = match NamedReadings::from_ids(readings) {
        Ok(named) => named,
        Err(
            error @ k_rust_backend::open_point::NamedReadingError::NoCodePath { parameter, .. },
        ) => {
            return Ok(could_not_apply(
                OpenPointNames::One(parameter.to_owned()),
                error.to_string(),
            ));
        }
        Err(error) => {
            return Err(DirectFailure(format!(
                "the request's named readings are malformed: {error}"
            )));
        }
    };
    let ids = named_ids(&named);
    let before_search = |answer: Result<DirectAnswer, DirectFailure>| {
        answer.map(|answer| DirectRecord {
            answer,
            readings: ids.clone(),
            picks: Vec::new(),
        })
    };
    let definition = match parse_definition(definition_kore) {
        Ok(definition) => definition,
        Err(error) => {
            return before_search(Ok(DirectAnswer::Unsupported {
                ticket: tickets::UNPARSED,
                cause: format!("krust's KORE parser refuses the text: {error}"),
            }));
        }
    };
    let loaded = match BackendDefinition::internalize(&definition, module_name) {
        Ok(loaded) => loaded,
        Err(error) => {
            return before_search(reason_answer(
                load_reason(&error),
                format!("the load refuses the text: {error}"),
            ));
        }
    };
    // The start is KORE text, read as such: a literal that writes a character outside printable
    // ASCII as itself makes it no KORE text, refused naming the entry that rules it.
    let start = match pattern_from_text(start_kore) {
        Ok(start) => start,
        Err(PatternTextError::Parse(error)) => {
            return before_search(Ok(DirectAnswer::Unsupported {
                ticket: tickets::UNPARSED,
                cause: format!("krust's KORE parser refuses the start: {error}"),
            }));
        }
        Err(PatternTextError::Invalid(violation)) => {
            let entry = violation.condition.entry();
            let error = PatternTextError::Invalid(violation);
            return before_search(reason_answer(
                Reason::Refused(entry),
                format!("the start is no KORE text: {error}"),
            ));
        }
    };
    // The start is read against the declarations in scope in `$MODULE`, which exist now that the
    // text is valid and names that module: a start that fails a condition of a valid pattern
    // there (an undeclared sort or head, an application of another arity or argument sort, a
    // connective's operand or a binder's occurrence at another sort) denotes no state to run
    // from, so the request is refused naming kk:t463-start-not-valid-pattern, whichever
    // condition it fails; the text, valid, is not said to be invalid (that entry's (4) and (7)).
    let start_sort = match read_pattern(&definition, module_name, &start) {
        Ok(reading) => {
            if let Some(violation) = reading.violation {
                return before_search(reason_answer(
                    start_reason(violation.condition),
                    format!(
                        "the start is no valid pattern of the module {module_name}: pattern node \
                         {}: {} ({})",
                        violation.node,
                        violation.message,
                        violation.citation()
                    ),
                ));
            }
            // The end's sort, the sort every final of the run holds ([`normal_end`]); a start
            // that reads has one, since an unknown root sort is a violation.
            reading.sort
        }
        // The load found the module once in a valid text, so this is a defect of krust.
        Err(error) => {
            return Err(DirectFailure(format!(
                "the start could not be read against the module the load found: {error}"
            )));
        }
    };
    // The sentences of the text's own that could leave it no model (`crate::whole_text`), read
    // once the text is loaded and the start is a state of its module, before anything the run
    // answers: they apply to every answer from here on ([`whole_text_record`]), the refusals
    // before the search included. The start is read with them: a symbol it applies is applied as
    // an axiom applies it.
    let mut sentences =
        crate::whole_text::read_sentences_from(&definition, module_name, &loaded, Some(&start));
    // An ensures at a one-value head not decided by the whole text
    // (`crate::whole_text::UndecidedForm::EnsuresAtOneValueHead`) that the existence check
    // decides false under readings (`crate::whole_text::existence_no_model_resting`): the run
    // answers that no model before the search, a strict run stopping at the readings' points,
    // which is the decision the refusal stands in for, and more precise ([`theory_no_model`]).
    let ensures_decided_resting = refuse_undecided
        && sentences
            .undecided
            .iter()
            .any(|found| found.form == crate::whole_text::UndecidedForm::EnsuresAtOneValueHead)
        && crate::whole_text::existence_no_model_resting(&definition, module_name, &loaded, &named)
            .is_some();
    let run = || {
        run_record(
            &definition,
            module_name,
            loaded,
            start,
            start_sort,
            RunRequest {
                budget,
                mode,
                named: &named,
                ids,
            },
        )
    };
    // Every state the run visits is watched for a coverage it meets (NJCOV-3), where a coverage
    // is watched and the record refuses by what is found: the watch ends the path at such a
    // state, so the run's own record lacks it and is no answer then. The coverage found refuses
    // whatever the run answered, its finals or not.
    let record = if refuse_undecided && !sentences.coverage_met.is_empty() {
        let (watch, found) = crate::whole_text::state_watch(sentences.coverage_met.clone());
        let record = k_rust_backend::rewrite::state_watch::watching(watch, run);
        let found = found.borrow_mut().take();
        if let Some((_, sentence)) = found {
            sentences = sentences.with_found(sentence);
        }
        record?
    } else {
        run()?
    };
    // A no-junk bound that bears on a symbol only where the run meets it (KCore's demand route,
    // NJONE-9 (2)) is found where a final the run reached holds an application of the symbol it
    // left unevaluated: no sentence determined it there.
    // So is a no-junk coverage at a symbol the run may compute, where a final holds an
    // application of it at a covered position (NJCOV-2 (1)).
    let sentences = if let DirectAnswer::Finals(finals) = &record.answer {
        let met = crate::whole_text::applied_in(finals);
        sentences
            .met_by(|name| met.contains(name))
            .coverage_met_in(&finals.iter().collect::<Vec<_>>())
    } else {
        sentences
    };
    // That strict stop stands: the refusal is not put over it. Both are no final; elsewhere (a
    // run that goes on) the refusal stands.
    let mut sentences = sentences;
    if ensures_decided_resting
        && matches!(&record.answer, DirectAnswer::Unsupported { ticket, .. }
            if *ticket == tickets::STRICT_STOP)
    {
        sentences
            .undecided
            .retain(|found| found.form != crate::whole_text::UndecidedForm::EnsuresAtOneValueHead);
    }
    Ok(if refuse_undecided {
        whole_text_record(record, sentences, &named, mode)?
    } else {
        record
    })
}

/// What a run is asked beside its text and start ([`run_record`]).
struct RunRequest<'a> {
    budget: Budget,
    mode: ReadingModeArg,
    named: &'a NamedReadings,
    /// The ids of the request's named readings.
    ids: Vec<String>,
}

/// The whole text's answer (`crate::whole_text`) over the record a run gives, `record`, by the
/// text's sentences `sentences`, in order of precedence:
///
/// 1. A sentence decided false of every model leaves the text no model under every reading,
///    whatever the run answers or refuses: the answer is `nomodel` of the union of its entries
///    and of those the run's own no model names (a unit law's or the search's), `combine`'s rule
///    for no models found under several entries. The decided no model rests on no reading, so
///    where the run's answer is no no model the record names only the request's readings; where
///    it is, the run's record stands, its entries joined by the decided ones. A sentence whose
///    no model uses an element only kk:t400-ctor-functional's reader's test gives records that
///    entry and does not name it (`FalseSentence::value_count_recorded`). Beside a sentence that
///    records nothing it ranks below and adds nothing (KCore R3). Alone, a default run naming no
///    reading of its point records `one-value`, and a strict run naming none stops open at the
///    point (`unsupported`, [`tickets::STRICT_STOP`]) unless the run's own answer is a no model
///    or a sentence of item 2 refuses resting on no reading, which then answers first.
/// 2. A sentence krust does not decide whose form refuses leaves no final established while it
///    stands, in either mode and whatever the run applies: a decided no model stands (it is the
///    text's answer under every reading of that sentence); any other answer that is no refusal
///    presumes a model the sentence may deny, and the refusal naming the sentence holds of the
///    text whatever the request asks, so it answers over the run's own refusal too.
/// 3. Otherwise the run's record.
///
/// Where the text's answer stands over a refusal of the run's own (a load conflict, a named stop,
/// a refusal before the search), that refusal is kept after the text's cause as secondary
/// information ([`own_refusal`]); the answer and its entries are the text's alone.
///
/// A no-junk sentence beside an unlisted injection
/// ([`UndecidedForm::NoJunkInjectionUnlisted`](crate::whole_text::UndecidedForm)), or one that
/// confines its sort finitely through at-most parts that rest on readings
/// ([`UndecidedForm::NoJunkBound`](crate::whole_text::UndecidedForm)), refuses in both modes as
/// the others do, spelled by the readings its no model would rest on
/// ([`unlisted_injection_refusal`]). A sentence whose refusal rests on no reading is named
/// first where there is one ([`crate::whole_text::refusing_sentence`]).
fn whole_text_record(
    mut record: DirectRecord,
    sentences: crate::whole_text::TextSentences,
    named: &NamedReadings,
    mode: ReadingModeArg,
) -> Result<DirectRecord, DirectFailure> {
    // A sentence whose no model uses an element only kk:t400-ctor-functional's reader's test
    // gives holds under each of its readings, but the entry, supplying only that value count, is
    // recorded and not named (t836's naming line, 2026-12-05; a8's OVLTOP-4d ruling 2): a run
    // that names a reading of the point takes the sentence under it, a default run under the
    // decided default `one-value`, recorded, and a strict run naming none leaves its end open
    // there (`FalseSentence::value_count_recorded`). Beside a sentence decided false that records
    // nothing, such a sentence ranks below and adds no id and no reading (KCore R3, the same-rank
    // union: a no model resting on no reading outranks one that records a reading).
    let reading_free = sentences.without_value_count();
    let asked = named.reading_of(ONE_VALUE.parameter);
    let value_count_only = reading_free.is_empty() && !sentences.decided_false.is_empty();
    let strict_open = value_count_only && asked.is_none() && mode == ReadingModeArg::Strict;
    let taken = if value_count_only && !strict_open {
        sentences.decided_false.clone()
    } else {
        reading_free
    };
    let decided_false: BTreeSet<&'static str> = taken
        .iter()
        .flat_map(crate::whole_text::FalseSentence::entries)
        .collect();
    let false_causes = taken.iter().map(ToString::to_string).collect::<Vec<_>>();
    let records_one_value = value_count_only && asked.is_none();
    let with_one_value = |mut readings: Vec<String>| -> Result<Vec<String>, DirectFailure> {
        if records_one_value {
            readings.push(reading_id(ONE_VALUE.parameter, ONE_VALUE.reading)?);
            readings.sort();
            readings.dedup();
        }
        Ok(readings)
    };
    if !decided_false.is_empty() {
        // A run's no model that rests on readings the request did not name is outranked by a
        // sentence decided false resting on none (KCore R3): the answer is that sentence's, and
        // records nothing the run took (as `backend::readings::reported` reports a text's own no
        // model on the CLI routes). A run's no model resting on no reading is of the same rank,
        // and the two are joined.
        let named_only = named_ids(named);
        let run_rests_on_readings = record
            .readings
            .iter()
            .any(|reading| !named_only.contains(reading));
        if !value_count_only
            && run_rests_on_readings
            && let DirectAnswer::NoModel { entries, cause } = &mut record.answer
        {
            *entries = decided_false;
            *cause = false_causes
                .into_iter()
                .chain(std::iter::once(format!(
                    "the run's own no model, resting on readings, is outranked: {}",
                    std::mem::take(cause)
                )))
                .collect::<Vec<_>>()
                .join("; ");
            record.readings = with_one_value(named_only)?;
            return Ok(record);
        }
        if let DirectAnswer::NoModel { entries, cause } = &mut record.answer {
            entries.extend(decided_false);
            *cause = std::iter::once(std::mem::take(cause))
                .chain(false_causes)
                .collect::<Vec<_>>()
                .join("; ");
            record.readings = with_one_value(record.readings)?;
            return Ok(record);
        }
        return Ok(DirectRecord {
            answer: DirectAnswer::NoModel {
                entries: decided_false,
                cause: false_causes
                    .into_iter()
                    .chain(own_refusal(&record.answer))
                    .collect::<Vec<_>>()
                    .join("; "),
            },
            readings: with_one_value(named_ids(named))?,
            picks: Vec::new(),
        });
    }
    // A strict run whose only decided no model records t400's value count: its end is open on
    // constructor-term-value-count; a no model of the run's own stands. A refusing sentence whose
    // refusal rests on no reading comes first (a8's OVLTOP-4d ruling 2 (c)): it refuses in both
    // modes, and the strict run takes no reading under which the no model would stand over it.
    let reading_free_refusal = crate::whole_text::refusing_sentence(&sentences.undecided)
        .is_some_and(|found| found.form.value_count_readings().is_none());
    if strict_open
        && !reading_free_refusal
        && !matches!(record.answer, DirectAnswer::NoModel { .. })
    {
        let parameter = ONE_VALUE.parameter;
        let cause = std::iter::once(format!(
            "a strict run stops at the open point {parameter}: the text has no model by a \
             sentence of its own whose no model uses an element only kk:t400-ctor-functional's \
             reader's test gives, an entry recorded and not named, whose point a strict run does \
             not take: {}",
            sentences
                .decided_false
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; ")
        ))
        .chain(own_refusal(&record.answer))
        .collect::<Vec<_>>()
        .join("; ");
        return Ok(DirectRecord {
            answer: DirectAnswer::Unsupported {
                ticket: tickets::STRICT_STOP,
                cause,
            },
            readings: named_ids(named),
            picks: Vec::new(),
        });
    }
    // A no-junk sentence at a sort not confined finitely, some generator not free (NJONE-7,
    // KCore's t396 bullet): t396's point, unnamed, is open in a strict run beside any other stop.
    let constructor_open = crate::whole_text::constructor_open_sentence(&sentences.undecided);
    let constructor_asked = named.reading_of(CONSTRUCTORS_UNLESS_EQUATED.parameter);
    let also_open = constructor_open.and(
        constructor_asked
            .is_none()
            .then_some(CONSTRUCTORS_UNLESS_EQUATED),
    );
    if let Some(found) = crate::whole_text::refusing_sentence(&sentences.undecided)
        && !matches!(record.answer, DirectAnswer::NoModel { .. })
    {
        let cause = std::iter::once(format!(
            "the text states a sentence of its own that could leave it no model and that krust \
             does not decide, so no final is established: {found}"
        ))
        .chain(own_refusal(&record.answer))
        .collect::<Vec<_>>()
        .join("; ");
        if let Some(readings) = found.form.value_count_readings() {
            return unlisted_injection_refusal(cause, mode, named, readings, also_open);
        }
        let mut ids = named_ids(named);
        // A coverage whose no junk is the one t396's default reading states (NJCOV-2 (2)): a
        // strict run naming no reading of the point stops open there; a default run refuses,
        // recording the reading it rests on; a run naming a reading refuses as named.
        if found.form == crate::whole_text::UndecidedForm::NoJunkCoverageByConstructors
            && constructor_asked.is_none()
        {
            if mode == ReadingModeArg::Strict {
                return Ok(DirectRecord {
                    answer: DirectAnswer::Unsupported {
                        ticket: tickets::STRICT_STOP,
                        cause: format!(
                            "a strict run stops at the open point(s) {}: {cause}; that the \
                             sort's elements are its constructors' rests on the no junk the \
                             reading constructors-unless-equated states, which a strict run does \
                             not take",
                            CONSTRUCTORS_UNLESS_EQUATED.parameter
                        ),
                    },
                    readings: ids,
                    picks: Vec::new(),
                });
            }
            ids.push(reading_id(
                CONSTRUCTORS_UNLESS_EQUATED.parameter,
                CONSTRUCTORS_UNLESS_EQUATED.reading,
            )?);
            ids.sort();
            ids.dedup();
        }
        return Ok(DirectRecord {
            answer: DirectAnswer::Unsupported {
                ticket: found.form.ticket(),
                cause,
            },
            readings: ids,
            picks: Vec::new(),
        });
    }
    // A no-junk bound whose only ground at some generator is t493's unique-output (KCore Q2):
    // a strict run naming no reading of the point stops open there, a run naming unique-output
    // keeps the bound, and a default run has none and answers, recording t493's default.
    if let Some(found) = crate::whole_text::strict_open_sentence(&sentences.undecided)
        && let Some(readings) = found.form.value_count_readings()
        && !matches!(record.answer, DirectAnswer::NoModel { .. })
    {
        let asked = named.reading_of(UNIQUE_OUTPUT.parameter);
        if asked == Some(UNIQUE_OUTPUT.reading)
            || (asked.is_none() && mode == ReadingModeArg::Strict)
        {
            let cause = std::iter::once(format!(
                "the text states a sentence of its own that could leave it no model and that \
                 krust does not decide, so no final is established: {found}"
            ))
            .chain(own_refusal(&record.answer))
            .collect::<Vec<_>>()
            .join("; ");
            return unlisted_injection_refusal(cause, mode, named, readings, also_open);
        }
        if asked.is_none() {
            record.readings.push(reading_id(
                UNIQUE_OUTPUT.parameter,
                "injectivity-unless-equated",
            )?);
            record.readings.sort();
            record.readings.dedup();
        }
    }
    // The t396 bullet alone: a strict run naming no reading of the point stops open there; a
    // default run answers, recording the registry's constructors-unless-equated; a run naming a
    // reading answers under it.
    if let Some(found) = constructor_open
        && constructor_asked.is_none()
        && !matches!(record.answer, DirectAnswer::NoModel { .. })
    {
        if mode == ReadingModeArg::Strict {
            let cause = std::iter::once(format!(
                "the text states a sentence of its own that krust does not decide, so no final \
                 is established: {found}"
            ))
            .chain(own_refusal(&record.answer))
            .collect::<Vec<_>>()
            .join("; ");
            return Ok(DirectRecord {
                answer: DirectAnswer::Unsupported {
                    ticket: tickets::STRICT_STOP,
                    cause: format!(
                        "a strict run stops at the open point(s) {}: {cause}; which elements the \
                         sort keeps rests on the no confusion the readings of that point state at \
                         its generators that are not free, which a strict run does not take",
                        CONSTRUCTORS_UNLESS_EQUATED.parameter
                    ),
                },
                readings: named_ids(named),
                picks: Vec::new(),
            });
        }
        record.readings.push(reading_id(
            CONSTRUCTORS_UNLESS_EQUATED.parameter,
            CONSTRUCTORS_UNLESS_EQUATED.reading,
        )?);
        record.readings.sort();
        record.readings.dedup();
    }
    // A non-left-linear equation separated from its siblings only by two domain values of a
    // hookless sort (KLOPREF-3): apart under kk:t440's sentence (a) alone. A strict run naming no
    // reading of hookless-token-literal stops open there; a run naming a reading without (a)
    // refuses as at a meeting not decided; a default run naming none answers, recording the
    // registry's distinct-elements; a run naming distinct-texts or distinct-elements answers.
    if let Some(found) = crate::whole_text::hookless_open_sentence(&sentences.undecided)
        && !matches!(record.answer, DirectAnswer::NoModel { .. })
    {
        let parameter = HOOKLESS_DISTINCT_ELEMENTS.parameter;
        let asked = named.reading_of(parameter);
        let cause = || {
            std::iter::once(format!(
                "the text states a sentence of its own that could leave it no model and that \
                 krust does not decide, so no final is established: {found}"
            ))
            .chain(own_refusal(&record.answer))
            .collect::<Vec<_>>()
            .join("; ")
        };
        match asked {
            None if mode == ReadingModeArg::Strict => {
                return Ok(DirectRecord {
                    answer: DirectAnswer::Unsupported {
                        ticket: tickets::STRICT_STOP,
                        cause: format!(
                            "a strict run stops at the open point(s) {parameter}: {}; whether the \
                             two equations both apply rests on whether two domain values of a \
                             hookless sort are apart, which the readings of that point state and \
                             a strict run does not take",
                            cause()
                        ),
                    },
                    readings: named_ids(named),
                    picks: Vec::new(),
                });
            }
            None => {
                record
                    .readings
                    .push(reading_id(parameter, HOOKLESS_DISTINCT_ELEMENTS.reading)?);
                record.readings.sort();
                record.readings.dedup();
            }
            Some(reading) if crate::whole_text::hookless_reading_separates(reading) => {}
            Some(_) => {
                return Ok(DirectRecord {
                    answer: DirectAnswer::Unsupported {
                        ticket: found.form.ticket(),
                        cause: cause(),
                    },
                    readings: named_ids(named),
                    picks: Vec::new(),
                });
            }
        }
    }
    // A collection sort declared with no unit key and no one symbol hooked with its unit hook:
    // valid and loaded with no collection (kk:t794-collection-sort-keys), and no final answered
    // over it (k-rust-a8's rulings A(i) and CLIREDS-9, 2026-12-04), after the two above as at
    // every route (`execution::TextAnswer`).
    if let Some(found) = sentences.unit_key_absent.first()
        && !matches!(record.answer, DirectAnswer::NoModel { .. })
    {
        return Ok(DirectRecord {
            answer: DirectAnswer::Unsupported {
                ticket: tickets::COLLECTION_UNIT,
                cause: std::iter::once(format!(
                    "{found}; krust does not run a collection sort with no unit, so no final is \
                     established"
                ))
                .chain(own_refusal(&record.answer))
                .collect::<Vec<_>>()
                .join("; "),
            },
            readings: named_ids(named),
            picks: Vec::new(),
        });
    }
    Ok(record)
}

/// kk:t397-functional-attribute-alone's reading `functional-axiom` of
/// `functional-attribute-meaning`, the registry's decided default: `functional{}()` states
/// exactly one value at every argument ([`unlisted_injection_refusal`]).
const FUNCTIONAL_AXIOM: ParameterReading =
    ParameterReading::at(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING, "functional-axiom");

/// kk:t493-injective-attribute-alone's reading `unique-output` of
/// `injective-attribute-meaning`, under which `injective{}()` states one value at every argument
/// ([`unlisted_injection_refusal`]'s strict open point).
const UNIQUE_OUTPUT: ParameterReading =
    ParameterReading::at(OpenPoint::INJECTIVE_ATTRIBUTE_MEANING, "unique-output");

/// The refusal at a no-junk sentence whose no model, where it has one, is a count through the
/// at-most parts of the readings `readings`
/// ([`UndecidedForm::value_count_readings`](crate::whole_text::UndecidedForm)), whose `cause`
/// names it: beside an unlisted injection, the injection's elements against the generators',
/// whose at-most parts are those of kk:t400-ctor-functional's [`ONE_VALUE`] and of
/// kk:t397-functional-attribute-alone's [`FUNCTIONAL_AXIOM`] (KCore's ruling of 2026-12-04 on
/// c4500, the c4591 situation); confining its sort finitely, [`ONE_VALUE`]'s, and
/// [`FUNCTIONAL_AXIOM`]'s where a generator declares `functional{}()` (KCore Q-N2). krust does
/// not make the count (kk:t842-carrier-bound-nomodel's construct, not wired for these shapes), so
/// no mode answers a final or a no model:
/// - a strict run whose request names not every point rested on stops at those it names not,
///   `unsupported` as at every strict stop ([`tickets::STRICT_STOP`]): its end is open at them;
/// - a default run, or one that names every such point by those readings, withholds
///   ([`tickets::NOJUNK_COUNT`]), recording the readings its no model would rest on;
/// - a request that names another reading of one withholds, recording only what it names.
///
/// `also_open` is a point a strict run leaves open beside them where the request names none of
/// its readings (kk:t396's `constructor-attribute-meaning` at a no-junk sentence whose
/// generators are not all free, NJONE-7).
fn unlisted_injection_refusal(
    cause: String,
    mode: ReadingModeArg,
    named: &NamedReadings,
    readings: crate::whole_text::ValueCountReadings,
    also_open: Option<ParameterReading>,
) -> Result<DirectRecord, DirectFailure> {
    let mut ids = named_ids(named);
    let rested_on: Vec<ParameterReading> = [
        (readings.one_value, ONE_VALUE),
        (readings.functional_axiom, FUNCTIONAL_AXIOM),
    ]
    .into_iter()
    .filter_map(|(holds, reading)| holds.then_some(reading))
    .collect();
    let withhold = |readings: Vec<String>| DirectRecord {
        answer: DirectAnswer::Unsupported {
            ticket: tickets::NOJUNK_COUNT,
            cause: cause.clone(),
        },
        readings,
        picks: Vec::new(),
    };
    if rested_on.iter().any(|reading| {
        named
            .reading_of(reading.parameter)
            .is_some_and(|asked| asked != reading.reading)
    }) {
        return Ok(withhold(ids));
    }
    // kk:t493-injective-attribute-alone's unique-output states a generator's at-most part too
    // where it declares injective{}() (NJONE-4, KCore): a point a strict run leaves open, which
    // the default's reading (no value count) does not rest on, so it is never recorded.
    let strict_only = readings.unique_output.then_some(UNIQUE_OUTPUT);
    let unnamed: Vec<&str> = rested_on
        .iter()
        .chain(&strict_only)
        .chain(&also_open)
        .filter(|reading| named.reading_of(reading.parameter).is_none())
        .map(|reading| reading.parameter)
        .collect();
    if mode == ReadingModeArg::Strict && !unnamed.is_empty() {
        return Ok(DirectRecord {
            answer: DirectAnswer::Unsupported {
                ticket: tickets::STRICT_STOP,
                cause: format!(
                    "a strict run stops at the open point(s) {}: {cause}; whether the generators \
                     supply the elements rests on the at-most parts the readings of those points \
                     state, which a strict run does not take",
                    unnamed.join(" and ")
                ),
            },
            readings: ids,
            picks: Vec::new(),
        });
    }
    for reading in rested_on {
        ids.push(reading_id(reading.parameter, reading.reading)?);
    }
    ids.sort();
    ids.dedup();
    Ok(withhold(ids))
}

/// The run's own refusal in `answer`, as the secondary line a text's answer standing over it
/// keeps ([`whole_text_record`]); `None` where `answer` is no refusal.
fn own_refusal(answer: &DirectAnswer) -> Option<String> {
    let (kind, cause) = match answer {
        DirectAnswer::Refused { entry, cause } => (format!("refused ({entry})"), cause),
        DirectAnswer::Unsupported { ticket, cause } => (format!("unsupported ({ticket})"), cause),
        DirectAnswer::CouldNotApply { cause, .. } => ("could not apply".to_owned(), cause),
        DirectAnswer::Finals(_)
        | DirectAnswer::Exhausted { .. }
        | DirectAnswer::NoModel { .. }
        | DirectAnswer::Unwritable { .. }
        | DirectAnswer::Undetermined { .. } => return None,
    };
    Some(format!(
        "the request's own refusal, which the text's answer stands over: {kind}: {cause}"
    ))
}

/// What the theory of `module_name` answers before any run, whatever the start holds, where its
/// no model rests on a reading ([`theory_no_model_under`]): `nomodel` recording the readings it
/// rests on, a strict stop at one of them, or a hypothesis not applied; `None` where none is
/// found or the request's readings are ones under which the theory may have a model. `named` is
/// the request's named readings, whose ids every record names.
///
/// Every route listed below, whose answer presumes a model or holds only vacuously where there is
/// none, reads this one function before its own work, so the routes answer one value (KCore's K1 ruling of
/// 2026-12-04: `krust kore-exec` and `krun` answered the finals of a text whose default answer is
/// `nomodel`, a wrong value; k-rust-a8's THEORYROUTES ruling of 2026-12-05: an implication
/// `invalid`, a model or a disproof there is a wrong value, and one `valid`, `Unsat` or proved
/// loses the record of the readings). The routes, each in its reading mode under its granted
/// readings:
/// - the direct record (`run_record`, before the search), which answers the record itself;
///
/// and, through `backend::execution::TextAnswer::over_theory` (a sentence of the text decided
/// false standing first):
/// - `krun` and `kore-exec`, run or search, before the run;
/// - `kore-implies` (its `--strict-readings` mode, no readings) and `kore-get-model` (default
///   mode, no readings), before the check;
/// - `kprove`, in the proofs' mode under their `--reading` grants, before any proof (a
///   `--load-only` run answers no claim and does not read it);
/// - `kore-rpc`'s `execute`, `implies` and `get-model`, in the request's mode under the server's
///   floor, no readings, before the request's work, answering with the runtime error;
/// - the napi binding's `textAnswer`, in the mode its host names (default where none), no
///   readings, its document recording the readings the no model rests on.
///
/// A sentence of the text's own decided false is not this function's: it rests on no reading,
/// and the text's sentences answer it (`TextAnswer::decided_no_model`). `kore-implies`,
/// `kore-get-model`, `kprove` and `kore-rpc`'s `implies` answer it before their own work too,
/// whatever their verdict (k-rust-a8's THEORYROUTES-2 ruling 1); `kore-rpc`'s `get-model`
/// keeps `Unsat` there (ruling 2), and the runs answer it after the run, joining their own
/// records.
///
/// Not read: `kore-simplify`, `kore-match-disjunction` and `kore-rpc`'s `simplify`, which
/// consult no answer of the text (whether a no model should stand over a simplification is
/// open, queued by k-rust-a8 as low-priority precision).
///
/// # Errors
///
/// A reading the derivation rests on that krust's registry does not name, a defect of krust.
pub fn theory_no_model(
    definition: &Definition,
    module_name: &str,
    loaded: &BackendDefinition,
    mode: ReadingModeArg,
    named: &NamedReadings,
) -> Result<Option<DirectRecord>, DirectFailure> {
    theory_no_model_under(
        definition,
        module_name,
        loaded,
        (mode, named, named_ids(named)),
    )
}

/// [`theory_no_model`] under the request's mode, named readings and the ids its record names.
fn theory_no_model_under(
    definition: &Definition,
    module_name: &str,
    loaded: &BackendDefinition,
    (mode, named, ids): (ReadingModeArg, &NamedReadings, Vec<String>),
) -> Result<Option<DirectRecord>, DirectFailure> {
    // A unit law that meets the theory's facts in a way that leaves the theory no model
    // (`kore::unit_law::unit_law_no_model`, kk:t100-ctor-unit [ruling.kore] (3)): no model is
    // the theory's, not the start's, so it is answered before the search, whatever the start
    // holds ([`unit_law_answer`]). Where the meeting rests on a reading no default gives and
    // the request names not, a default run goes on as where none is found. A meeting that rests
    // on no reading is a fact of the whole text, under every reading: the text's sentences answer
    // it (`crate::whole_text::read_sentences`, [`whole_text_record`]), so the run goes on as where
    // none is found, and the no model is not joined twice. A unit law with no meeting of its own
    // outside the fragments (`kore::unit_law::unread_unit_laws`) is refused before any meeting at
    // another law: that meeting reads no other law, and its no model would be one of a different
    // theory, so the run goes on to the refusal ([`unit_law_run`], and the text's own refusal,
    // `crate::whole_text`'s unit-law-unread form). Both routes read one set, the same-rank union
    // (`kore::unit_law::unit_law_top_meetings`, KCore R3): a meeting resting on a reading is
    // answered here only where no law's meeting rests on none. So is a hooked law beside a
    // sentence krust reads without it (`kore::unit_law::hooked_unit_laws_unread`, HOOKUNIT): the
    // text's own refusal stands there.
    if let TopMeetings::ReadingBased(found) = unit_law_top_meetings(definition, module_name)
        && unread_unit_laws(
            definition,
            module_name,
            &crate::whole_text::apart_every_reading(loaded),
        )
        .is_none()
        && hooked_unit_laws_unread(definition, module_name).is_empty()
        && let Some(record) = unit_law_answer(&found, mode, named, ids.clone())?
    {
        return Ok(Some(record));
    }
    // A sort whose generators build no finite term (`kore::no_base::no_base_sort`): no model
    // under the no junk kk:t396's default states beside kk:t710's `generated`, the theory's and
    // not the start's, so it is answered before the search and before a unit law's fragment
    // ([`unit_law_run`]), whose model is one of t710's `one-step` only ([`no_base_answer`]). A
    // generator at a sort variable whose instances the reader does not read is refused in both
    // modes ([`no_base_unread_answer`]): a sort it leaves out may be one with no finite term.
    match no_base_sort(definition, module_name) {
        Ok(Some(found)) => {
            if let Some(record) = no_base_answer(&found, mode, named, ids.clone())? {
                return Ok(Some(record));
            }
        }
        Ok(None) => {}
        Err(unread) => {
            if let Some(record) = no_base_unread_answer(&unread, named, ids.clone()) {
                return Ok(Some(record));
            }
        }
    }
    // A hooked symbol whose hook gives it no value at some argument under `hook-carries`, beside
    // a fact that gives it one value at every argument (`crate::whole_text::hook_silence`): no
    // model of the theory under that reading, whatever the start holds and whether or not a
    // sentence applies the symbol, so it is answered before the search ([`hook_silence_answer`]).
    if let Some(found) = crate::whole_text::hook_silence(definition, module_name)
        && let Some(record) = hook_silence_answer(&found, mode, named, ids.clone())?
    {
        return Ok(Some(record));
    }
    // A class of constants written equal whose no model rests on one reading
    // (`crate::whole_text::written_class_apart_resting`): the theory's, not the start's, so it is
    // answered before the search, by that reading ([`no_model_resting_on`]). A request that
    // names another reading of its point is one under which the theory may have a model: the run
    // goes on as where nothing is found.
    if let Some((found, reading)) =
        crate::whole_text::written_class_apart_resting(definition, module_name, loaded)
        && named
            .reading_of(reading.parameter)
            .is_none_or(|asked| asked == reading.reading)
    {
        return no_model_resting_on(
            found.entries().collect(),
            found.to_string(),
            [reading],
            (mode, named, ids),
        );
    }
    // An existence sentence of the text's own that the evaluation of an instance decides false
    // only under readings (`crate::whole_text::existence_no_model_resting`): a total `h()` whose
    // `ensures` equates two constructors the text writes no apartness of, which only
    // kk:t396-ctor-attribute-alone's default `constructors-unless-equated` keeps apart. The
    // theory's no model, not the start's, so it is answered before the search, whatever the
    // start holds: a default run records the readings it rests on, a strict run stops at their
    // points. The same sentence decided false resting on no reading is the whole text's answer
    // ([`whole_text_record`]), so none is found here.
    if let Some(found) =
        crate::whole_text::existence_no_model_resting(definition, module_name, loaded, named)
    {
        return no_model_resting_on(
            found.entries(),
            format!("{found}: under the readings its witness rests on the theory has no model"),
            found.readings.iter().copied(),
            (mode, named, ids),
        );
    }
    Ok(None)
}

/// The record the run of the loaded text `loaded` from `start` (a state of `module_name`'s, of
/// sort `start_sort`) gives under `request`, before the whole text's answer
/// ([`whole_text_record`]).
fn run_record(
    definition: &Definition,
    module_name: &str,
    loaded: BackendDefinition,
    start: Pattern,
    start_sort: Option<Sort>,
    request: RunRequest<'_>,
) -> Result<DirectRecord, DirectFailure> {
    let RunRequest {
        budget,
        mode,
        named,
        ids,
    } = request;
    let before_search = |answer: Result<DirectAnswer, DirectFailure>| {
        answer.map(|answer| DirectRecord {
            answer,
            readings: ids.clone(),
            picks: Vec::new(),
        })
    };
    if let Some(record) =
        theory_no_model_under(definition, module_name, &loaded, (mode, named, ids.clone()))?
    {
        return Ok(record);
    }
    // A theory that carries `unit{}(..)` unhooked is run only inside a fragment where it has a
    // model and where the run never meets the law ([`unit_law_run`]); elsewhere it is refused
    // before the search, whatever the start holds.
    let mut start = start;
    let mut laws: Vec<UnitLaw<'_>> = Vec::new();
    if let Some(symbol) = unread_unit_law(definition) {
        match unit_law_run(definition, module_name, &loaded, &start) {
            Ok((fragment_laws, normal_start)) => {
                laws = fragment_laws;
                start = normal_start;
            }
            Err(why) => {
                return before_search(Ok(DirectAnswer::Unsupported {
                    ticket: tickets::DECLARATION,
                    cause: format!(
                        "the symbol {symbol} carries unit{{}}(..), whose unit law krust reads only \
                         in a fragment where the theory has a model and the run meets no \
                         application of the law's symbol (ticket krust-constructor-attribute-sites; \
                         kk:t100-ctor-unit): {why}"
                    ),
                }));
            }
        }
    }
    // Whether the theory states a rewrite axiom, of the axioms as classified, before the load
    // drops any rule it does not take ([`search_answer`]).
    let rewrites_stated = loaded
        .classified_axioms()
        .iter()
        .any(|axiom| matches!(axiom, ClassifiedAxiom::Rewrite { .. }));
    // A load that read a named parameter by another reading computed its verdicts under that
    // one: the run cannot take the named reading (the text's and the start's refusals above
    // hold under every reading, so they answer first; a sentence of the text's decided false
    // answers over it, [`whole_text_record`]).
    if let Some((asked, load)) = named.load_conflict(loaded.load_readings()) {
        return Ok(could_not_apply(
            OpenPointNames::One(asked.parameter.to_owned()),
            format!(
                "krust cannot apply the hypothesis {}: the definition's load read {} by {}, and \
                 its verdicts rest on that reading",
                reading_id(asked.parameter, asked.reading)?,
                asked.parameter,
                load.reading
            ),
        ));
    }
    let mut backend = match Backend::from_session(
        BackendSession::with_definition(loaded),
        BackendOptions::DEFAULT,
        None,
    ) {
        Ok(backend) => backend,
        Err(error) => {
            return before_search(reason_answer(
                search_error_reason(&error),
                format!("the backend could not be created: {error}"),
            ));
        }
    };
    // The end is read at each valuation of the start's free variables, which its normal form
    // keeps (`normal_end`).
    let end_start = start.clone();
    let request = SearchRequest {
        search_type: SearchTypeArg::Final,
        max_depth: Some(budget.max_depth),
        max_breadth: Some(budget.max_breadth),
        reading_mode: mode,
        readings: ids.clone(),
        ..SearchRequest::new(start)
    };
    let (response, unwritable): (KoreSearchResponse, _) =
        match backend.search_kore_unwritable(request) {
            Ok(found) => found,
            Err(error) => {
                return before_search(reason_answer(
                    search_error_reason(&error),
                    format!("the search refuses: {error}"),
                ));
            }
        };
    // A final that holds a collection value no symbol of the signature writes
    // (kk:t794-collection-sort-keys: a role is played only by a symbol hooked with the role's
    // hook) has a settled value and no writing: the end is `unwritable`, decided where the
    // answer would otherwise be `finals`. Its state as the response writes it names a plain
    // symbol for the missing role, so it is not read as an end (`normal_end`).
    let unwritable = unwritable.into_iter().flatten().next();
    if let Some(parameters) = stopped_at_named(&response, named) {
        let hypotheses = parameters
            .iter()
            .map(|parameter| {
                Ok(named
                    .reading_of(parameter)
                    .map(|reading| reading_id(parameter, reading))
                    .transpose()?
                    .unwrap_or_else(|| parameter.clone()))
            })
            .collect::<Result<Vec<_>, DirectFailure>>()?;
        return Ok(named_stop_record(parameters, &hypotheses));
    }
    let mut readings = reading_ids(&response)?;
    readings.extend(ids);
    readings.sort();
    readings.dedup();
    let answer = search_answer_under(&response, mode, named, rewrites_stated, |finals| {
        if unwritable.is_some() {
            return Ok(finals);
        }
        let sort = start_sort.ok_or_else(|| {
            DirectFailure("a start that reads against the module has no sort".to_owned())
        })?;
        let finals: Vec<Pattern> = finals
            .iter()
            .map(|final_| unit_normal(&laws, final_))
            .collect();
        normal_end(definition, module_name, &sort, &end_start, &finals)
    })?;
    // A final whose collection value has no writing makes the end `unwritable`; the whole text's
    // answer applies over it as over finals ([`whole_text_record`]).
    let answer = match (answer, unwritable) {
        (DirectAnswer::Finals(_), Some(value)) => DirectAnswer::Unwritable {
            sort: k_rust_backend::externalize::sort(&value.sort),
            entry: UNWRITABLE_ENTRY,
            cause: format!(
                "a final holds a value of the collection sort {}, whose writing needs its {}, \
                 which no symbol of the signature plays: a symbol plays a role only by the role's \
                 hook (kk:t794-collection-sort-keys)",
                k_rust_backend::externalize::sort(&value.sort),
                value.role
            ),
        },
        (answer, _) => answer,
    };
    Ok(DirectRecord {
        answer,
        readings,
        picks: picks(&response)
            .into_iter()
            .filter(|pick| named.reading_of(&pick.row) != Some(pick.pick.as_str()))
            .collect(),
    })
}

/// kk:t396-ctor-attribute-alone's reading `constructors-for-sort` of
/// `constructor-attribute-meaning`, checked against the registry at compile time: the reading
/// under which `constructor{}()` states its symbol's no confusion at a symbol that also carries
/// `unit{}()` ([ruling.kore] (4) there). The row's default `constructors-unless-equated` does not
/// state it there: the unit law the convention adds has the symbol on its left side, so the
/// attribute yields to it (ruling a8, 2026-11-29), as `stated-laws-only` does. So it is no
/// default a run takes, and is read only where a request names it ([`unit_law_answer`]).
const CONSTRUCTORS_FOR_SORT: ParameterReading = ParameterReading::at(
    OpenPoint::at("constructor-attribute-meaning"),
    "constructors-for-sort",
);

/// kk:t400-ctor-functional's decided default, `one-value` of `constructor-term-value-count`,
/// checked against the registry at compile time: the reading under which a symbol its reader's
/// test selects is one element at every argument, which `at-least-one` does not state.
const ONE_VALUE: ParameterReading =
    ParameterReading::at(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT, "one-value");

/// The answer of a request whose theory `found` shows to have no model: `nomodel` of
/// kk:t100-ctor-unit and the construct's entry ([`UnitNoModel::construct`]), recording `ids`, the
/// request's named readings, and the readings the derivation rests on.
///
/// The derivation reads the written sentences' facts, which rest on no reading; kk:t400's
/// existence at a symbol its reader's test selects, which both of its readings state, so it
/// rests on neither (where the meeting uses such an element, the entry, supplying only that value
/// count, is recorded and not named, t836's naming line of 2026-12-05: a default run records
/// [`ONE_VALUE`], a strict run naming no reading of its point stops there,
/// [`UnitNoModel::ingredient`]); where no meeting of those alone is found, `e` one
/// element by kk:t400's `one-value` alone ([`UnitNoModel::one_value_reading`], [`ONE_VALUE`]),
/// and a fact of `constructor{}()` ([`UnitNoModel::constructor_facts`]), which rests on kk:t396's
/// `constructors-for-sort` ([`CONSTRUCTORS_FOR_SORT`]). Each reading it rests on is then
/// recorded: a default run takes a reading that is its row's decided default, as at every
/// decided point, and a run under named readings that name it takes it in either mode. A
/// default run that names it not takes no reading that is not its row's default
/// (`constructors-for-sort`, since kk:t396's default is `constructors-unless-equated`): the
/// derivation does not hold under the run's readings, so the answer is `None` and the caller
/// goes on as where no meeting is found. A strict run that names it not takes no reading, so it
/// stops at the point, `unsupported` as at every strict stop ([`tickets::STRICT_STOP`]).
fn unit_law_answer(
    found: &UnitNoModel<'_>,
    mode: ReadingModeArg,
    named: &NamedReadings,
    ids: Vec<String>,
) -> Result<Option<DirectRecord>, DirectFailure> {
    let rested_on = [
        (found.one_value_reading, ONE_VALUE),
        (found.constructor_facts, CONSTRUCTORS_FOR_SORT),
    ]
    .into_iter()
    .filter_map(|(rests, reading)| rests.then_some(reading));
    let cause = format!("{found}: the theory has no model");
    // The meeting is t836's construct with the law among its sentences, so t836 is named beside
    // t100, one set with the whole-text route's (`UnitNoModel::construct`; a8's OVLTOP-4d ruling
    // 2 (b)).
    let answer = no_model_resting_on(
        std::iter::once(UNIT_LAW_ENTRY)
            .chain(found.construct().iter().copied())
            .collect(),
        cause.clone(),
        rested_on,
        (mode, named, ids),
    )?;
    // kk:t400's existence rests on no reading, but where the meeting uses an element only it
    // gives (`UnitNoModel::ingredient`), the entry, supplying only that value count, is recorded
    // and not named (t836's naming line, 2026-12-05; a8's OVLTOP-4d ruling 2 (i)), as on the
    // whole-text route (`whole_text_record`): a default run naming no reading of the point
    // records `one-value`, a strict one stops open there. Where the meeting reads `one-value`'s
    // at-most part too, `no_model_resting_on` has already taken the point.
    if found.ingredient().is_none()
        || found.one_value_reading
        || named.reading_of(ONE_VALUE.parameter).is_some()
    {
        return Ok(answer);
    }
    Ok(match answer {
        Some(DirectRecord {
            answer: DirectAnswer::NoModel { .. },
            readings,
            ..
        }) if mode == ReadingModeArg::Strict => Some(DirectRecord {
            answer: DirectAnswer::Unsupported {
                ticket: tickets::STRICT_STOP,
                cause: format!(
                    "a strict run stops at the open point {}: {cause}, using an element only \
                     kk:t400-ctor-functional's reader's test gives, an entry recorded and not \
                     named, whose point a strict run does not take",
                    ONE_VALUE.parameter
                ),
            },
            readings,
            picks: Vec::new(),
        }),
        Some(
            mut record @ DirectRecord {
                answer: DirectAnswer::NoModel { .. },
                ..
            },
        ) => {
            record
                .readings
                .push(reading_id(ONE_VALUE.parameter, ONE_VALUE.reading)?);
            record.readings.sort();
            record.readings.dedup();
            Some(record)
        }
        other => other,
    })
}

/// kk:t207-hook-result-sort's reading `hook-carries` of hook-at-declared-sort, the registry's
/// decided default, checked against the registry at compile time: the reading under which a
/// hooked symbol is its hook's operation at its declared sorts, with no value where the
/// operation gives none there ([`hook_silence_answer`]).
const HOOK_CARRIES: ParameterReading =
    ParameterReading::at(OpenPoint::HOOK_AT_DECLARED_SORT, "hook-carries");

/// The answer of a request whose theory has a hooked symbol whose hook gives it no value at some
/// argument under [`HOOK_CARRIES`] while a fact of the text gives it one value at every argument
/// (`crate::whole_text::hook_silence`): `nomodel` of the entries that each state it, resting on
/// that reading, and on kk:t397-functional-attribute-alone's [`FUNCTIONAL_AXIOM`] too where
/// `functional{}()` alone states the one value
/// ([`HookSilence::functional_axiom`](crate::whole_text::HookSilence::functional_axiom)), each
/// recorded where taken and a strict run stopping at the first it does not take
/// ([`no_model_resting_on`]). A request that names a point's other reading (`rest`, under which
/// the hook states nothing at that argument and the symbol keeps its models; t397's other
/// reading, under which `functional{}()` states no value) is not answered here: `None`, and the
/// run goes on as where nothing is found.
fn hook_silence_answer(
    found: &crate::whole_text::HookSilence,
    mode: ReadingModeArg,
    named: &NamedReadings,
    ids: Vec<String>,
) -> Result<Option<DirectRecord>, DirectFailure> {
    let rested_on: Vec<ParameterReading> = std::iter::once(HOOK_CARRIES)
        .chain(found.functional_axiom.then_some(FUNCTIONAL_AXIOM))
        .collect();
    if rested_on.iter().any(|reading| {
        named
            .reading_of(reading.parameter)
            .is_some_and(|asked| asked != reading.reading)
    }) {
        return Ok(None);
    }
    no_model_resting_on(
        found.entries.clone(),
        format!("{found}: under the reading hook-carries the theory has no model"),
        rested_on,
        (mode, named, ids),
    )
}

/// `nomodel(entries)` with `cause`, where the derivation rests on the readings `rested_on`, under
/// the request's mode, named readings and their ids: each reading is recorded where it is taken.
/// A default run takes a reading that is its row's decided default, as at every decided point,
/// and a run whose named readings name it takes it in either mode. A default run that names it
/// not takes no reading that is not its row's default: the derivation does not hold under the
/// run's readings, so the answer is `None` and the caller goes on as where nothing is found. A
/// strict run that names it not takes no reading, so it stops at the point, `unsupported` as at
/// every strict stop ([`tickets::STRICT_STOP`]).
fn no_model_resting_on(
    entries: BTreeSet<&'static str>,
    cause: String,
    rested_on: impl IntoIterator<Item = ParameterReading>,
    (mode, named, mut ids): (ReadingModeArg, &NamedReadings, Vec<String>),
) -> Result<Option<DirectRecord>, DirectFailure> {
    for reading in rested_on {
        let parameter = reading.parameter;
        let id = reading_id(parameter, reading.reading)?;
        match named.reading_of(parameter) {
            Some(asked) if asked == reading.reading => {}
            // `NamedReadings::from_ids` refuses another reading of the point before the run (no
            // code path takes it); a set that holds one anyway is not taken here either.
            Some(asked) => {
                return Ok(Some(could_not_apply(
                    OpenPointNames::One(parameter.to_owned()),
                    format!(
                        "krust cannot apply the hypothesis {}: {cause} only by {id}",
                        reading_id(parameter, asked)?
                    ),
                )));
            }
            None if mode == ReadingModeArg::Strict => {
                return Ok(Some(DirectRecord {
                    answer: DirectAnswer::Unsupported {
                        ticket: tickets::STRICT_STOP,
                        cause: format!(
                            "a strict run stops at the open point {parameter}: {cause} only by \
                             {id}, a reading a strict run does not take"
                        ),
                    },
                    readings: ids,
                    picks: Vec::new(),
                }));
            }
            // A default run takes its rows' defaults only: under them the theory may have a
            // model, which the caller's run then answers for.
            None if !reading.is_decided() => return Ok(None),
            None => {}
        }
        ids.push(id);
        ids.sort();
        ids.dedup();
    }
    Ok(Some(DirectRecord {
        answer: DirectAnswer::NoModel { entries, cause },
        readings: ids,
        picks: Vec::new(),
    }))
}

/// kk:t396-ctor-attribute-alone's default `constructors-unless-equated` of
/// `constructor-attribute-meaning`, checked against the registry at compile time: it states the
/// no junk of every sort with a symbol that carries `constructor{}()`, as `constructors-for-sort`
/// does; `stated-laws-only` and `no-confusion` state none.
pub(crate) const CONSTRUCTORS_UNLESS_EQUATED: ParameterReading = ParameterReading::at(
    OpenPoint::at("constructor-attribute-meaning"),
    "constructors-unless-equated",
);

/// kk:t440-hookless-token-dv's default `distinct-elements` of `hookless-token-literal`, checked
/// against the registry at compile time: its sentences (a) and (b), each domain value of a
/// hookless sort one element and two of different decoded strings apart. A default run takes it
/// at a non-left-linear equation separated only by such a pair
/// (`whole_text::UndecidedForm::EquationNonLeftLinearHookless`, KLOPREF-3).
pub(crate) const HOOKLESS_DISTINCT_ELEMENTS: ParameterReading = ParameterReading::at(
    OpenPoint::HOOKLESS_TOKEN_LITERAL,
    k_rust_backend::open_point::DISTINCT_ELEMENTS,
);

/// kk:t440-hookless-token-dv's `distinct-texts` of `hookless-token-literal`, checked against the
/// registry at compile time: its sentence (a) alone, which separates as
/// [`HOOKLESS_DISTINCT_ELEMENTS`] does (`whole_text::hookless_reading_separates`).
pub(crate) const HOOKLESS_DISTINCT_TEXTS: ParameterReading =
    ParameterReading::at(OpenPoint::HOOKLESS_TOKEN_LITERAL, "distinct-texts");

/// kk:t710-ctor-terms-finite's default `generated` of `constructor-terms-finite`, checked against
/// the registry at compile time: every element of a constructor family is the value of a finite
/// term of its constructors; `one-step` states no finiteness.
const GENERATED: ParameterReading =
    ParameterReading::at(OpenPoint::CONSTRUCTOR_TERMS_FINITE, "generated");

/// The readings a no-base no model rests on, one of each point, with the readings of that point
/// that state what it needs: a reading of kk:t396's `constructor-attribute-meaning` that states no
/// junk and kk:t710's [`GENERATED`].
const NO_BASE_RESTS_ON: [(ParameterReading, &[&str]); 2] = [
    (
        CONSTRUCTORS_UNLESS_EQUATED,
        &[
            CONSTRUCTORS_FOR_SORT.reading,
            CONSTRUCTORS_UNLESS_EQUATED.reading,
        ],
    ),
    (GENERATED, &[GENERATED.reading]),
];

/// Whether the request names a reading of a point of [`NO_BASE_RESTS_ON`] that does not state
/// what the no-base derivation needs: under it the theory may have a model whatever the sorts'
/// generators.
fn no_base_dissolved(named: &NamedReadings) -> bool {
    NO_BASE_RESTS_ON.iter().any(|(default, meets)| {
        named
            .reading_of(default.parameter)
            .is_some_and(|asked| !meets.contains(&asked))
    })
}

/// The refusal of a request whose theory has a generator at a sort variable whose instances
/// krust's no-base reader does not read (`unread`, `kore::no_base::InstancesUnread`): a sort it
/// leaves out may have no finite term, and the theory then no model under the readings
/// [`NO_BASE_RESTS_ON`] names, so no value is answered. `unsupported`, in both modes, naming
/// [`tickets::DECLARATION`] (a declaration the backend does not read, a sort parameter among
/// them), recording `ids`, the request's named readings. `None` where the request names a reading
/// under which the no-base derivation states nothing ([`no_base_dissolved`]): the caller runs on.
fn no_base_unread_answer(
    unread: &InstancesUnread<'_>,
    named: &NamedReadings,
    ids: Vec<String>,
) -> Option<DirectRecord> {
    (!no_base_dissolved(named)).then(|| DirectRecord {
        answer: DirectAnswer::Unsupported {
            ticket: tickets::DECLARATION,
            cause: unread.to_string(),
        },
        readings: ids,
        picks: Vec::new(),
    })
}

/// The answer of a request whose theory has a sort whose generators build no finite term
/// (`found`): `nomodel({kk:t710-ctor-terms-finite})`, recording `ids`, the request's named
/// readings, and the two readings the derivation rests on, one of each point: a reading of
/// kk:t396's `constructor-attribute-meaning` that states no junk (`constructors-for-sort` or the
/// default [`CONSTRUCTORS_UNLESS_EQUATED`]) and kk:t710's [`GENERATED`].
///
/// A request that names another reading of either point (`stated-laws-only`, `no-confusion`,
/// `one-step`) is one under which the theory may have a model: the answer is `None` and the
/// caller runs on, as where no such sort is found. Otherwise a point the request names is read by
/// the named reading; a default run takes each other point's decided default, recorded; a strict
/// run that names a point not stops at it, `unsupported` as at every strict stop
/// ([`tickets::STRICT_STOP`]), naming each such point.
fn no_base_answer(
    found: &NoBaseSort<'_>,
    mode: ReadingModeArg,
    named: &NamedReadings,
    mut ids: Vec<String>,
) -> Result<Option<DirectRecord>, DirectFailure> {
    let cause = format!("{found}: the theory has no model");
    let rested_on = NO_BASE_RESTS_ON;
    if no_base_dissolved(named) {
        return Ok(None);
    }
    let mut unnamed = Vec::new();
    for (default, _) in rested_on {
        let parameter = default.parameter;
        let id = match named.reading_of(parameter) {
            Some(asked) => reading_id(parameter, asked)?,
            None if mode == ReadingModeArg::Strict => {
                unnamed.push((parameter, reading_id(parameter, default.reading)?));
                continue;
            }
            // A default run takes its rows' defaults only.
            None if !default.is_decided() => return Ok(None),
            None => reading_id(parameter, default.reading)?,
        };
        ids.push(id);
    }
    ids.sort();
    ids.dedup();
    if !unnamed.is_empty() {
        return Ok(Some(DirectRecord {
            answer: DirectAnswer::Unsupported {
                ticket: tickets::STRICT_STOP,
                cause: format!(
                    "a strict run stops at the open point(s) {}: {cause} only by a reading of \
                     each that states it ({}), which a strict run does not take",
                    unnamed
                        .iter()
                        .map(|(parameter, _)| *parameter)
                        .collect::<Vec<_>>()
                        .join(" and "),
                    unnamed
                        .iter()
                        .map(|(_, id)| id.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            },
            readings: ids,
            picks: Vec::new(),
        }));
    }
    Ok(Some(DirectRecord {
        answer: DirectAnswer::NoModel {
            entries: BTreeSet::from([NO_BASE_ENTRY]),
            cause,
        },
        readings: ids,
        picks: Vec::new(),
    }))
}

/// The unit laws of a theory that carries `unit{}(..)` unhooked, and `start` in their normal
/// form ([`unit_normal`]), where krust can run it; else why not.
///
/// Two conditions, each sufficient for its half, and both conservative:
///
/// 1. the theory lies in a fragment where it has a model ([`unit_law_fragment`]): the no-model
///    check finding nothing ([`unit_law_top_meetings`], asked before) shows no model is missed only
///    there, since outside a fragment its silence is no evidence. The fragment's model is one of
///    kk:t710-ctor-terms-finite's `one-step` where a sort's generators build no finite term; a
///    run reaches here past [`no_base_answer`] only where the request names a reading under
///    which that sort is no evidence of no model;
/// 2. no state of the run holds an application of a unit-law symbol: the start in normal form
///    applies none, and neither does any rewrite axiom's side or premise as the load classifies
///    it, nor any equation or other classified axiom. A step builds a state of the rule's right
///    side and the state's subterms, so every reachable state then applies none, and the law,
///    whose two sides both apply the symbol or are the matched term itself, never bears on a
///    match: the backend, which reads no unit law, takes exactly the steps the theory takes. The
///    sides are checked as written, not in normal form, since the backend runs the loaded text.
///
/// The law's normal form is krust's own: the end's comparison normaliser (`normalize_end`) is
/// text-independent and applies no text's laws.
fn unit_law_run<'a>(
    definition: &'a Definition,
    module: &str,
    loaded: &BackendDefinition,
    start: &Pattern,
) -> Result<(Vec<UnitLaw<'a>>, Pattern), String> {
    let in_fragment = unit_law_fragment(definition, module).map_err(|outside| match &outside {
        Outside::UndeclaredUnit { .. } => format!(
            "{outside}, so it names no unit and states no law krust can read (the catalogue's \
             KK-UNIT-UNDECLARED)"
        ),
        Outside::Silence(_) => format!(
            "{outside}, whose statement no ruling gives (the catalogue's KK-ERRATUM-PARAMETRIC)"
        ),
        Outside::Other(_) => format!(
            "{outside}, so the theory lies in neither fragment where krust knows it has a model"
        ),
    })?;
    let laws = in_fragment.laws;
    let law_symbol = |pattern: &Pattern| {
        applied_symbols(pattern)
            .into_iter()
            .find(|name| laws.iter().any(|law| law.symbol == *name))
            .map(str::to_owned)
    };
    let normal_start = unit_normal(&laws, start);
    if let Some(symbol) = law_symbol(&normal_start) {
        return Err(format!(
            "the start in the law's normal form still applies {symbol}, so a step may turn on the \
             law"
        ));
    }
    for axiom in loaded.classified_axioms() {
        let sides: Vec<&Pattern> = match axiom {
            ClassifiedAxiom::Rewrite { lhs, rhs, .. } => vec![lhs, rhs],
            ClassifiedAxiom::Function {
                requires, lhs, rhs, ..
            }
            | ClassifiedAxiom::Simplification {
                requires, lhs, rhs, ..
            }
            | ClassifiedAxiom::Ceil {
                requires, lhs, rhs, ..
            } => vec![requires, lhs, rhs],
        };
        if let Some(symbol) = sides.into_iter().find_map(&law_symbol) {
            return Err(format!(
                "an axiom the run reads applies {symbol}, so a step may turn on the law"
            ));
        }
    }
    Ok((laws, normal_start))
}

/// `pattern` rewritten bottom-up by the unit laws `laws`: `c(t, e()) → t` and `c(e(), t) → t`.
/// Each law is an equality of patterns in every model (kk:t100-ctor-unit [ruling.kore] (2), the
/// law at an element extended pointwise to any pattern), so the result denotes what `pattern`
/// does, under binders too. Applied to the start and to krust's own finals only.
fn unit_normal(laws: &[UnitLaw<'_>], pattern: &Pattern) -> Pattern {
    if laws.is_empty() {
        return pattern.clone();
    }
    rebuild(pattern, |node, children: Vec<Pattern>| {
        let node = clone_node(node, children);
        let Pattern::Application { symbol, arguments } = &node else {
            return node;
        };
        let Some(law) = laws.iter().find(|law| law.symbol == symbol.name) else {
            return node;
        };
        let is_unit = |argument: &Pattern| {
            matches!(argument, Pattern::Application { symbol, arguments }
                if symbol.name == law.unit && symbol.sort_parameters.is_empty() && arguments.is_empty())
        };
        match arguments.as_slice() {
            [left, right] if symbol.sort_parameters.is_empty() && is_unit(right) => left.clone(),
            [left, right] if symbol.sort_parameters.is_empty() && is_unit(left) => right.clone(),
            _ => node,
        }
    })
}

/// The first symbol `definition` declares, with no hook, carrying a `unit{}(..)` attribute: a
/// unit law the theory states and krust does not read.
///
/// Such a declaration of `c` with `unit{}(e())` states `c(K, e()) = K` and `c(e(), K) = K`
/// (kk:t100-ctor-unit [ruling.kore] (2)). The backend reads a unit only as a hooked collection's
/// law, so a run of such a theory can answer a final the law equates with another term, spelled
/// outside the end's normal form (`plus(x, .E)` for `x`), miss or take a step the law decides,
/// and, where `c` is also injective or apart from `e` (a written fact, or `constructor{}()` read
/// by the decided default of kk:t396-ctor-attribute-alone), meet a theory with no model
/// (kk:t100-ctor-unit (3)). No model is the theory's, not the start's: where
/// `kore::unit_law::unit_law_no_model` finds it, the answer is `nomodel` before this refusal;
/// elsewhere the request is refused wherever such a declaration stands, whatever the start holds,
/// unless [`unit_law_run`] finds the theory in a fragment where it has a model and the run never
/// meets the law, since that check is a sufficient condition only. A hooked symbol is no such
/// declaration: a collection's concatenation carries `unit{}(..)` as kompile writes it, and its
/// unit law is the collection's, which the backend reads.
fn unread_unit_law(definition: &Definition) -> Option<&str> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .find_map(|sentence| match sentence {
            k_rust_kore::kore::ast::Sentence::SymbolDeclaration {
                hooked: false,
                symbol,
                attributes,
                ..
            } => attributes
                .0
                .iter()
                .any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "unit")
                })
                .then_some(symbol.name.as_str()),
            k_rust_kore::kore::ast::Sentence::SymbolDeclaration { hooked: true, .. }
            | k_rust_kore::kore::ast::Sentence::Import { .. }
            | k_rust_kore::kore::ast::Sentence::SortDeclaration { .. }
            | k_rust_kore::kore::ast::Sentence::AliasDeclaration { .. }
            | k_rust_kore::kore::ast::Sentence::Axiom { .. }
            | k_rust_kore::kore::ast::Sentence::Claim { .. } => None,
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust_backend::open_point::{Choice, Parameter, RowKind};

    /// A ceil-equation record answers by its mark: a ground axiom's is a sentence of the text
    /// refuted at an input that exists, `nomodel` by kk:t217-simp-ens; the same record not ground
    /// rests on the path's condition, "possibly no model"; a withheld claim's answers nothing; a
    /// record of any other claim a site applies (no mark either way) rests on its decider,
    /// "possibly no model". The cause of each answer is the one field the record differs in.
    #[test]
    fn a_ceil_equation_record_answers_by_its_axiom_mark() {
        let record = |ground: bool, withheld_claim: bool, axiom: bool| ContradictedClaimOutput {
            claim: ContradictedClaimKind::CeilEquation,
            symbol: None,
            k_label: None,
            rule_id: "ceil-g".into(),
            rule_label: None,
            origin: None,
            application: serde_json::Value::Null,
            undefined: serde_json::Value::Null,
            rewrite_rule_id: None,
            rewrite_rule_label: None,
            rewrite_rule_origin: None,
            ground,
            observed_in: crate::backend::ObservedInOutput::Run,
            tie: None,
            withheld_claim,
            axiom,
            one_value: None,
        };
        let possibly = Some(Reason::Unsupported(tickets::POSSIBLY_NO_MODEL));
        for ((ground, withheld, axiom), expected) in [
            (
                (true, false, true),
                Some(Reason::NoModel(&[CEIL_AXIOM_REFUTED])),
            ),
            ((false, false, true), possibly),
            ((true, true, false), None),
            ((true, false, false), possibly),
        ] {
            assert_eq!(
                claim_reason(&record(ground, withheld, axiom)),
                expected,
                "ground {ground}, withheld {withheld}, axiom {axiom}"
            );
        }
    }

    /// A ground contradicted `total` record names one entry per stated fact (KCore's NOMODELSET
    /// rulings of 2026-12-04): a written one-value sentence, or `functional{}()` alone under its
    /// recorded reading, t836 (c); `function{}()` with `total{}()` where neither states it, t465
    /// alone; and t190 beside the fact's entry only where the no value is an equation's `ensures`
    /// refuted. Each case differs from the one before it in one field, its cause. A non-ground
    /// record names none.
    #[test]
    fn a_total_record_names_the_entry_of_each_fact_and_of_a_refuted_ensures() {
        const T836: &str = "kk:t836-written-facts-no-denotation";
        let record = |ground: bool, one_value: OneValueFactsOutput| ContradictedClaimOutput {
            claim: ContradictedClaimKind::Total,
            symbol: Some("Lblf".into()),
            k_label: None,
            rule_id: "f-eq".into(),
            rule_label: None,
            origin: None,
            application: serde_json::Value::Null,
            undefined: serde_json::Value::Null,
            rewrite_rule_id: None,
            rewrite_rule_label: None,
            rewrite_rule_origin: None,
            ground,
            observed_in: crate::backend::ObservedInOutput::Run,
            tie: None,
            withheld_claim: false,
            axiom: false,
            one_value: Some(one_value),
        };
        let facts = |total_attribute, written_sentence, functional_axiom, by_condition| {
            OneValueFactsOutput {
                total_attribute,
                written_sentence,
                functional_axiom,
                by_condition,
            }
        };
        for (one_value, expected) in [
            (facts(true, false, false, false), &[TOTAL_WITH_FUNCTION][..]),
            // Moved: {t836} alone (cause: KCore's naming ruling, a8 2026-12-05, Q-K2).
            (
                facts(true, true, false, false),
                &[TOTAL_WITH_FUNCTION, T836][..],
            ),
            (
                facts(true, true, false, true),
                &[TOTAL_CONTRADICTED, TOTAL_WITH_FUNCTION, T836][..],
            ),
            (facts(true, false, true, false), &[TOTAL_WITH_FUNCTION][..]),
            (facts(false, true, false, false), &[T836][..]),
            (
                facts(false, true, false, true),
                &[TOTAL_CONTRADICTED, T836][..],
            ),
            (facts(false, false, true, false), &[T836][..]),
            (
                facts(false, false, true, true),
                &[TOTAL_CONTRADICTED, T836][..],
            ),
            (
                facts(true, false, false, true),
                &[TOTAL_CONTRADICTED, TOTAL_WITH_FUNCTION][..],
            ),
        ] {
            assert_eq!(
                claim_reason(&record(true, one_value)),
                Some(Reason::NoModel(expected)),
                "{one_value:?}"
            );
            assert_eq!(
                claim_reason(&record(false, one_value)),
                Some(Reason::Unsupported(tickets::POSSIBLY_NO_MODEL)),
                "{one_value:?}"
            );
        }
    }

    /// A result beyond any of the build's three resource bounds (`MAX_INT_RESULT_BITS`, the
    /// `Bytes` allowance, `MAX_FLOAT_CANONICAL_BITS`) is a value that exists: wherever a run
    /// reports it, in its run record, a diagnostic or a failed step, it answers `exhausted`
    /// (ruling a8). Every other unsupported-hook reason still names the hook ticket, and a
    /// start literal beyond a bound is a resource stop, not an unsupported start.
    #[test]
    fn a_result_beyond_a_resource_bound_answers_exhausted() {
        use k_rust_backend::builtin::UnsupportedHookReason;
        use k_rust_backend::path_facts::{ObservedIn, UnevaluatedHook};
        let too_large = |detail: &str| UnsupportedHookReason::ResultTooLarge {
            detail: detail.to_owned(),
        };
        for (hook, reason) in [
            ("INT.pow", too_large("MAX_INT_RESULT_BITS")),
            ("BYTES.padRight", too_large("the Bytes allowance")),
            ("FLOAT.int2float", too_large("MAX_FLOAT_CANONICAL_BITS")),
        ] {
            let record = crate::backend::UnevaluatedHookOutput::from(&UnevaluatedHook {
                hook: hook.to_owned(),
                reason: reason.clone(),
                observed_in: ObservedIn::Run,
            });
            assert!(record.resource_bound, "{hook}");
            let diagnostic =
                BackendDiagnosticOutput::<serde_json::Value>::UnsupportedHookUnevaluated {
                    hook: hook.to_owned(),
                    reason: reason.to_string(),
                    resource_bound: reason.is_resource_bound(),
                };
            assert_eq!(
                diagnostic_reason(&diagnostic),
                Some(Reason::Exhausted),
                "{hook}"
            );
            let failure = SearchFailureOutput::<serde_json::Value>::UnsupportedHook {
                hook: hook.to_owned(),
                reason: reason.to_string(),
                resource_bound: reason.is_resource_bound(),
                term: serde_json::Value::Null,
            };
            assert_eq!(failure_reason(&failure), Reason::Exhausted, "{hook}");
        }
        let unsupported = UnsupportedHookReason::NotImplemented;
        assert!(!unsupported.is_resource_bound());
        let diagnostic = BackendDiagnosticOutput::<serde_json::Value>::UnsupportedHookUnevaluated {
            hook: "FLOAT.div".to_owned(),
            reason: unsupported.to_string(),
            resource_bound: false,
        };
        assert_eq!(
            diagnostic_reason(&diagnostic),
            Some(Reason::Unsupported(tickets::HOOK))
        );
        let start = BackendError::of_kind(BackendErrorKind::DomainValueTooLarge, "beyond");
        assert_eq!(search_error_reason(&start), Reason::Exhausted);
        let unread = BackendError::of_kind(BackendErrorKind::StateNotInternalized, "unread");
        assert_eq!(
            search_error_reason(&unread),
            Reason::Unsupported(tickets::START)
        );
    }

    /// A reading of a registry parameter of an entry of one point is `kk:<entry>#<reading>`; a
    /// reading of a parameter with a point is `kk:<entry>/<point>#<reading>`, spelled by the
    /// same helper [`reading_id`] calls. No registry row carries a point yet, so the pointed
    /// parameter is built here. A name the registry does not hold has no id.
    #[test]
    fn a_reading_id_spells_the_point_of_a_pointed_parameter() {
        assert_eq!(
            reading_id("cell-below-its-collection", "one-cell-collection").expect("named"),
            "kk:t260-cell-collection-subsort#one-cell-collection"
        );
        let pointed = Parameter {
            name: "neg-at-special-operand",
            entry: "kk:t900-two-points",
            point: Some("neg-special"),
            readings: &["neg-flips", "rest"],
            kind: RowKind::Choice,
            choice: Choice::Undecided,
        };
        assert_eq!(
            pointed.reading_id("neg-flips"),
            "kk:t900-two-points/neg-special#neg-flips"
        );
        assert!(reading_id("no-such-parameter", "rest").is_err());
    }

    /// An `undetermined` path reaches the answer only where every other path's finals are known:
    /// a reason that leaves some path's finals unknown (`unsupported`, `exhausted`) comes before
    /// it, in either order, since the finals that path would add may make the union agree across
    /// the two models; an absence of a model comes before it as a fact of the theory; a stop of
    /// the host gives no answer. Contrast: alone, beside finals of other paths, it is the answer,
    /// so each case above differs from it only in the reason it meets.
    #[test]
    fn undetermined_comes_after_every_reason_that_leaves_finals_unknown() {
        let undetermined = (
            Reason::Undetermined(UNDETERMINED_ENTRY),
            "two models".to_owned(),
        );
        let answer = |reasons: Vec<(Reason, String)>| combine(reasons, vec![1_u8]);
        assert_eq!(
            answer(vec![undetermined.clone()]),
            Ok(DirectAnswer::Undetermined {
                entry: UNDETERMINED_ENTRY,
                cause: "two models".to_owned(),
            })
        );
        let other = |reason| (reason, "another path".to_owned());
        for reason in [
            Reason::Unsupported(tickets::UNDECIDED),
            Reason::Exhausted,
            Reason::NoModel(&[TOTAL_CONTRADICTED]),
        ] {
            for reasons in [
                vec![undetermined.clone(), other(reason)],
                vec![other(reason), undetermined.clone()],
            ] {
                let expected = match reason {
                    Reason::Unsupported(ticket) => DirectAnswer::Unsupported {
                        ticket,
                        cause: "another path".to_owned(),
                    },
                    Reason::Exhausted => DirectAnswer::Exhausted {
                        cause: "another path".to_owned(),
                    },
                    Reason::NoModel(entries) => DirectAnswer::NoModel {
                        entries: entries.iter().copied().collect(),
                        cause: "another path".to_owned(),
                    },
                    Reason::Refused(_) | Reason::Undetermined(_) | Reason::HostDependent => {
                        unreachable!()
                    }
                };
                assert_eq!(answer(reasons), Ok(expected), "{reason:?}");
            }
        }
        assert!(answer(vec![undetermined, other(Reason::HostDependent)]).is_err());
        assert_eq!(answer(Vec::new()), Ok(DirectAnswer::Finals(vec![1])));
    }

    /// An `undetermined` record's document: the answer `undetermined`, the entry with its part as
    /// its reason (the K `String` kore.k's `undetermined(_)` holds, as KAST JSON v4 and as K
    /// text), its cause, and no finals; it reads back as itself.
    #[test]
    fn an_undetermined_record_names_its_entry_and_no_finals() {
        let record = DirectRecord {
            answer: DirectAnswer::Undetermined {
                entry: UNDETERMINED_ENTRY,
                cause: "two models".to_owned(),
            },
            readings: Vec::new(),
            picks: Vec::new(),
        };
        let document = record.document().expect("the record has a document");
        assert_eq!(document.answer, AnswerKind::Undetermined);
        assert_eq!(document.finals, None);
        assert_eq!(document.cause.as_deref(), Some("two models"));
        let reason = document.reason.clone().expect("the entry is its reason");
        assert_eq!(reason.value, "kk:t423-unstated-fact-conditional-end (7)");
        assert_eq!(
            crate::kast::json::from_str(&reason.kast).expect("KAST JSON"),
            reason_term(UNDETERMINED_ENTRY)
        );
        assert_eq!(
            reason.text,
            r#"#token("\"kk:t423-unstated-fact-conditional-end (7)\"","String")"#
        );
        let json = serde_json::to_value(&document).expect("JSON");
        assert_eq!(json["answer"], "undetermined");
        assert!(json.get("finals").is_none(), "{json}");
        assert_eq!(
            RecordDocument::from_json(&json.to_string()).expect("reads back"),
            document
        );
    }

    /// Paths that end in nomodel under different entries answer nomodel of their union, each
    /// entry once (a8's ruling NOMODELSET; c129, where t409's fork classes reach nomodel under
    /// different entries): the theory has no model by each, so the end names all of them. Neither
    /// the set nor the cause depends on the reasons' order, and an `unsupported` beside them does
    /// not decide the answer. The contrast, one entry found on two paths, is the singleton.
    #[test]
    fn paths_that_end_in_nomodel_under_different_entries_answer_their_union() {
        const A: &str = "kk:t12-a";
        const B: &str = "kk:t9-b";
        let reasons = vec![
            (Reason::NoModel(&[B]), "b found".to_owned()),
            (Reason::Unsupported(tickets::HOOK), "a hook".to_owned()),
            (Reason::NoModel(&[A]), "a found later".to_owned()),
            (Reason::NoModel(&[A]), "a found".to_owned()),
        ];
        let mut reversed = reasons.clone();
        reversed.reverse();
        let union = DirectAnswer::<()>::NoModel {
            entries: BTreeSet::from([A, B]),
            cause: "a found; b found".to_owned(),
        };
        assert_eq!(combine(reasons, Vec::<()>::new()), Ok(union.clone()));
        assert_eq!(combine(reversed, Vec::<()>::new()), Ok(union));
        let one = vec![
            (Reason::NoModel(&[A]), "a found".to_owned()),
            (Reason::NoModel(&[A]), "a found again".to_owned()),
        ];
        assert_eq!(
            combine(one, Vec::<()>::new()),
            Ok(DirectAnswer::NoModel {
                entries: BTreeSet::from([A]),
                cause: "a found".to_owned(),
            })
        );
    }

    /// A run under named readings that stops at a step open at one named point records
    /// could-not-apply naming it under `parameter`, as before; one that stops at a step open at
    /// several named points together names every one of them under `parameters`, in the order
    /// given (the registry's row order), and no `parameter`, since the stop is at no one of them.
    /// The cause names every hypothesis. Each document reads back as itself.
    #[test]
    fn a_stop_at_several_named_points_names_every_one() {
        use serde_json::json;
        let (p, q) = (
            "rule-blocks-with-undefined-result",
            "constructor-attribute-meaning",
        );
        let (hp, hq) = ("kk:t03-p#a", "kk:t396-q#b");

        let one = named_stop_record(vec![p.to_owned()], &[hp.to_owned()]);
        let DirectAnswer::CouldNotApply { points, cause } = &one.answer else {
            panic!("{:?}", one.answer)
        };
        assert_eq!(*points, OpenPointNames::One(p.to_owned()));
        assert_eq!(
            cause,
            &format!(
                "krust cannot apply the hypothesis {hp}: the run met a step at {p} that computes \
                 by another reading, and stopped there"
            )
        );
        let one_json = serde_json::to_value(one.document().unwrap()).unwrap();
        assert_eq!(
            one_json,
            json!({"answer": "could-not-apply", "cause": cause, "parameter": p,
                   "readings": [], "picks": []})
        );

        let several = named_stop_record(
            vec![p.to_owned(), q.to_owned()],
            &[hp.to_owned(), hq.to_owned()],
        );
        let DirectAnswer::CouldNotApply { points, cause } = &several.answer else {
            panic!("{:?}", several.answer)
        };
        assert_eq!(
            *points,
            OpenPointNames::Several(vec![p.to_owned(), q.to_owned()])
        );
        assert!(cause.contains(&format!("hypotheses {hp}, {hq}")), "{cause}");
        assert!(cause.contains(&format!("at {p}, {q} together")), "{cause}");
        let several_json = serde_json::to_value(several.document().unwrap()).unwrap();
        assert_eq!(
            several_json,
            json!({"answer": "could-not-apply", "cause": cause, "parameters": [p, q],
                   "readings": [], "picks": []})
        );

        for (record, value) in [(&one, &one_json), (&several, &several_json)] {
            assert_eq!(
                RecordDocument::from_json(&value.to_string()).unwrap(),
                record.document().unwrap()
            );
        }
    }

    /// A record document is read with at most one of `parameter` and `parameters`, and a
    /// could-not-apply one with exactly one: both are refused on any answer, neither on a
    /// could-not-apply answer (it names no hypothesis), and a `parameters` of fewer than two
    /// names (a set of one is written under `parameter`). Contrast: a finals answer with neither
    /// reads.
    #[test]
    fn a_record_document_names_its_parameters_under_exactly_one_key() {
        use serde_json::json;
        let base = || json!({"answer": "could-not-apply", "cause": "c", "readings": []});
        let with = |members: serde_json::Value| {
            let mut document = base();
            for (key, value) in members.as_object().unwrap() {
                document[key] = value.clone();
            }
            RecordDocument::from_json(&document.to_string())
        };
        assert!(with(json!({"parameter": "p"})).is_ok());
        assert!(with(json!({"parameters": ["p", "q"]})).is_ok());
        for (members, because) in [
            (
                json!({"parameter": "p", "parameters": ["p", "q"]}),
                "both `parameter` and `parameters` are present",
            ),
            (
                json!({}),
                "a could-not-apply record has neither `parameter` nor `parameters`",
            ),
            (
                json!({"parameters": ["p"]}),
                "`parameters` names 1 point(s)",
            ),
            (json!({"parameters": []}), "`parameters` names 0 point(s)"),
        ] {
            let error = with(members.clone()).unwrap_err().to_string();
            assert!(error.contains(because), "{members}: {error}");
        }
        let finals = json!({"answer": "finals", "finals": [], "readings": []});
        assert!(RecordDocument::from_json(&finals.to_string()).is_ok());
        let mut both = finals;
        both["parameter"] = json!("p");
        both["parameters"] = json!(["p", "q"]);
        let error = RecordDocument::from_json(&both.to_string())
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("both `parameter` and `parameters` are present"),
            "{error}"
        );
    }
}
