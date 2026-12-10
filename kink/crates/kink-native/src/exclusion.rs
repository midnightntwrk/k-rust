//! Exclusions: the conditions under which a run is no evidence for any comparison, whatever its
//! leaves say (re-pin R0b, to k-rust 501f18b9). Each makes the whole side of a test
//! Unknown, every oracle slot at once, so no other slot of the same test can still distinguish and
//! no outcome record is written for it. kink-campaign applies them when it judges a run
//! (`Runtime::judge`), on the baseline and on every mutant side, on a live run and on a stored
//! baseline run a `BaselineSession` reuses alike, before any evidence leaves the runner.
//!
//! - [`Exclusion::StackStop`]: the run counted a stop for lack of native stack (`stackStops`,
//!   finding A-06, k-rust KINK-06/5). A dismissed stop leaves no leaf trace: the leaf can be less
//!   simplified, or a step decided without a refinement, and whether a stop happens depends on the
//!   thread's stack and on other threads.
//! - [`Exclusion::LoadStackStop`]: the load of the side's definition counted a stop for lack of
//!   stack in its discharge of rewrite-rule definedness (`discharge_counts().stack_stops`) or in
//!   its critical-pair check (`value_claims().counts().condition_stack_stops`), read through
//!   `select_definition` on the backend that runs (finding A-08, KINK-06/4): the loaded rewrite
//!   theory and its value claims are then not a function of the definition. Budget stops are a
//!   function of the definition and only withdraw claims, so they exclude nothing.
//! - [`Exclusion::ContradictedClaim`]: a leaf is an undefined step that falsifies a trusted claim
//!   (re-pin decision 2, finding A-13): k-rust names a contradicted `total` claim
//!   (`contradictedTotal`), or a `Trivial` leaf's rule carries `preserves-definedness`. The
//!   definition is inconsistent there, and any verdict follows from an inconsistent theory. In both
//!   modalities the `Trivial` leaf of an undefined step is the configuration the step was taken
//!   from, naming the step's rule; a state set never merges it, and keeps one per distinct
//!   configuration and depth, which every converging path takes alike, so a leaf contradiction on a
//!   state set is one on the path set of the same request (fz26 KINK-PATHSET-FALLBACK). The one
//!   leaf that names another rule is a remainder its own normalization refutes: it names the rule
//!   that produced its parent, which, when that parent is the merged state itself, is under a state
//!   set the witness path's only (k-rust `docs/backend-port.md`), so the `preserves-definedness`
//!   reading below can differ between the modalities there. It never reads a contradiction of that
//!   rule's claim (D40): a remainder takes no step, and its leaf is `Trivial` only when one of its
//!   own `\ceil` or `Defined` constraints is refuted, which comes from its parent's constraints or
//!   its own negated condition; a `preserves-definedness` step adds no definedness obligation, and
//!   its `requires` and `ensures` are outside its claim, so what the remainder refutes either
//!   restricted the producer's instances before its step or is not the producer's result. Since
//!   re-pin adoption A-1 also any record on the run's `contradictedClaims` list, observed by the
//!   run or by the load of its definition (`observedIn: load`, decision D-6), ground or not
//!   ([`RunFacts::contradicted_claims`]): the list holds what no leaf carries, a candidate a
//!   defined sibling covered and a state a state-set merge absorbed (`docs/compatibility.md` at
//!   0068938b1, 1659), so a comparison of complete sets needs it empty; a load record is on every
//!   run's list, so it excludes every test of its definition. On a ground run any record excludes,
//!   so `ground` is not read: a non-ground record there arises only from a mark, a refusal, an
//!   unsupported hook or a non-ground record, each excluded on its own (compat 1669-1676). An empty
//!   list says nothing about a symbolic run (compat 1669), whose tests stay on the trusted-baseline
//!   premise, and the leaf rule does not close that gap: a `preserves-definedness` claim false at a
//!   symbolic instance that only a later step narrows to leaves neither a record nor a leaf naming
//!   the rule, in either modality, so such a run is not excluded (KINK-PD-SYMBOLIC-INSTANCE, a
//!   known gap pinned by `tests/all/exclusion.rs`
//!   `known_gap_a_pd_claim_false_at_a_narrowed_symbolic_instance_is_not_excluded`). Only a leaf's
//!   contradiction ([`DefinitionExclusions::contradiction_on_a_leaf`]) is the per-test case for
//!   which admission keeps a baseline (kink-campaign `admit`); a record on the list alone refuses a
//!   baseline as any other exclusion does, so no refusal relaxes.
//! - [`Exclusion::ImplementationChosenValue`] (re-pin adoption A-1): the run read a value the
//!   definition leaves open, on k-rust's `implementationChosenValues` list
//!   ([`RunFacts::implementation_chosen_values`]): every class value k-rust's evaluator takes in
//!   `Execution` mode is noted there, the initial state's normalization and work that ended on no
//!   leaf included (compat 1946-1970, "Marks in executions"), and so is a step that built a
//!   candidate of a rule with two or more `!` names, whose association with counter offsets the
//!   definition leaves open (class `fresh-association`, fz26 FZ-FRESH; k-rust fails closed, so a
//!   rule whose compiled counter it cannot read as an advance by 0 or 1 is marked too). Since
//!   kink27 R3-CENSUS-RUNLEVEL this is the exclusion for k-rust's classes
//!   ([`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`]), wherever the run reads one: a rule, an equation
//!   (a prelude one included), a condition or the initial state. k-rust takes a class value only
//!   where its evaluator classifies it, notes it on the run's list in an execution, and leaves it
//!   unevaluated as a defined value everywhere else (the constant fold, the load, every proof
//!   route; compat "Implementation-chosen hook values", pinned by the kink-native test
//!   `the_passages_the_census_leaves_to_the_run_list_are_pinned`), so a run whose list is empty
//!   read no class value and decision 1's census need not read the classes (`#read`, no k-rust
//!   class since GAP A1 and on the list by kink's own choice until GK-1/GK-2, takes no value
//!   without a console and is on `unsupportedHooks` instead). A run
//!   with an empty list still rests on k-rust's stated readings of the values it does compute:
//!   since the census no longer refuses Float arithmetic, a kill through `+Float`, `-Float`,
//!   `*Float` or `/Float` on symbolic operands rests on roundTiesToEven (kink's `trust.md`,
//!   premises P-F1 and P-F4); since k-rust FLOATROWS-4 and FLOATINF no NaN those hooks compute
//!   is a datum k-rust names, so a run that needs one is no evidence and no kill rests on the
//!   computed half of P-F3.
//! - [`Exclusion::ImplementationChosenHook`]: the definition references a hook for which k-rust
//!   chooses a value the definition leaves open (re-pin decision 1, findings D-10, E-10, E-11):
//!   kills are relative to the definition, not to k-rust's model of it. The hooks are k-rust's
//!   own list, those whose value k-rust's builtin files (`domains.md`, `substitution.md`,
//!   `json.md`, `timer.md`, `ffi.md`, `unification.k`) leave to the backend, the implementation
//!   or the environment, and those k-rust evaluates that neither a builtin file nor a k-rust
//!   contract documents ([`IMPLEMENTATION_CHOSEN_HOOKS`], [`DOMAINS_OPEN_HOOKS`],
//!   [`BUILTIN_OPEN_HOOKS`], [`UNDOCUMENTED_EVALUATED_HOOKS`]). The census reads the definition's own sentences and every
//!   rewrite rule whatever its source: kompile copies the prelude's stream rules into a definition
//!   with stream cells, keeping their prelude source. Since KINK-CENSUS-RUNLIST (fz26) it reads
//!   only the open hooks k-rust evaluates without a run-level record ([`census_hook`]): an open
//!   hook an execute request cannot evaluate (a console operation, or one k-rust has no
//!   evaluator for, [`RUN_LIST_HOOKS`]) takes no value in a run, and an application of one whose
//!   value the run needs is on the run's `unsupportedHooks` wherever it sits, which excludes that
//!   run ([`Exclusion::UnsupportedHook`]). So the prelude's stream rules (`#getc`, `#write`,
//!   `Float2String`) no longer exclude a definition with stream cells; a run that reaches one
//!   with constructor-like arguments is excluded by its list (`Float2String` is k-rust's class
//!   `float-spelling` since k-rust's Float conversions, and `String2JSON` and `JSON2String`,
//!   run-list hooks too until k-rust's JSON conversions, are its classes `json-term`,
//!   `json-edge-term` and `json-text`, so a run that takes such a value is
//!   excluded by its `implementationChosenValues` list). Since kink27 R3-CENSUS-RUNLEVEL it
//!   does not read k-rust's classes either ([`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`]): a run that
//!   reads one is excluded by its `implementationChosenValues` list
//!   ([`Exclusion::ImplementationChosenValue`]), so the census reads only the open hooks k-rust
//!   evaluates with no run-level record of the value it chooses: [`UNDOCUMENTED_EVALUATED_HOOKS`],
//!   and until definition-exclusion v11 the `String2Bytes`/`Bytes2String` pair. Since v11 it does
//!   not read the pair: the definition's text names no map between a byte and a character, but
//!   KCore settles one, latin1: each byte is the character whose code point is its value, and
//!   each character of code point at most 255 is the byte of its value. At v11 KCore's open-point
//!   registry decided it (`kcore/open-points.toml`, row `bytes-string-char-map`,
//!   `status = "decided"`, default `latin1`); since KCore's T461ROWS its text settles it
//!   (kk:t461-bytes-string-char-map) and the row is dropped. k-rust evaluates exactly that map
//!   (k-rust-backend `builtin/bytes.rs`). Above code point 255 the map names no byte sequence
//!   and k-rust gives `String2Bytes` no value: it leaves the application unevaluated and lists it
//!   on the run's `unsupportedHooks`, which excludes a run that meets it
//!   ([`Exclusion::UnsupportedHook`]). So a run that evaluates the pair reads the settled value or
//!   none, and nothing k-rust picks; a kill through it holds under KCore's text, beside the
//!   decided readings every verdict holds under (kink's `trust.md`, "The readings of K's open
//!   points a verdict holds under"). k-rust takes the map as a fixed function, not as a reading
//!   at a point, so no leaf records it: it is a standing premise of every verdict, as the Float
//!   premises are. At v11 no hook is left that the census reads (every other open hook is a
//!   k-rust class or a run-list hook, and [`UNDOCUMENTED_EVALUATED_HOOKS`] is empty); the census
//!   stays fail-closed for a hook k-rust comes to evaluate that no text documents. Since rtb2 RTB2-1 it does
//!   not read the `KRYPTO`, `HASH` and `SECP256K1` hooks k-rust evaluates
//!   ([`K_RUST_CRYPTO_CONTRACT_HOOKS`]): k-rust's crypto contract (`docs/compatibility.md`,
//!   "Cryptographic hooks") determines every digest, and the ECDSA and BN128 values on their
//!   documented inputs, and the values outside those inputs are class `outside-domain`, which an
//!   execution marks on the run's list, so a run that reads one is excluded by its list. Since
//!   hook-modules HM-41b it reads no hook the definition's own hook table serves
//!   ([`provided_hook`]: a hook module's, by the entries of its manifest), whatever list names
//!   it: its provider evaluates it, not k-rust's dispatch, so its values are the provider's,
//!   determined, but those whose outcome carries a class, which an execution marks on the run's
//!   list as it marks the crypto hooks' `outside-domain` values.
//! - [`Exclusion::ShortCircuitReading`]: the run read the definedness of an operand that a
//!   short-circuiting backend may skip, and the static analysis does not show that the reading
//!   leaves the run's outcome alone (re-pin decision 1 applied to domains.md lines 1115-1117 and
//!   2314-2317; R0c review 1 minor). k-rust's meaning of `andBool`, `orBool`, `impliesBool`,
//!   `#if`, `andThenBool` and `orElseBool` is strict (an application is undefined wherever an
//!   operand is, k-rust `deferred.rs`); the reading kink admits beside it evaluates the deciding
//!   left operand and, once that operand decides the value, skips the operand after it (the
//!   right operand of the Boolean operators, the branch a decided `#if` does not select), so
//!   where such an operand is undefined, a step through the application is undefined in k-rust
//!   and has a value in a short-circuiting backend. The left operand is never skipped: a
//!   `[simplification]` such as `_ andBool false => false` binds an element variable, which
//!   matches only a defined value, so it licenses no skip of an undefined left operand
//!   ([`SHORT_CIRCUIT_HOOKS`]).
//!
//!   Since CF-03 a run is judged by k-rust's `shortCircuitReadings` list
//!   ([`RunFacts::short_circuit_readings`]): every distinct place where the run, or the load of its
//!   definition, used the strict definedness of such an operand and did not find it defined,
//!   whatever became of the work (k-rust `docs/compatibility.md`, "Short-circuit readings"). For
//!   a run that completes with no entry, k-rust states that the short-circuiting reading gives the
//!   run the same states, leaves and lists, so an empty list is the same run in both readings and
//!   the run is judged; an entry is no evidence that the readings differ (an entry can name a
//!   place where they agree, such as a positive conjunct of a condition). The static analysis
//!   ([`k_rust_backend::short_circuit`], which `krs check` reads too) stays, as a clearance in two
//!   tiers and for the routes that judge without a run list:
//!   - If it flags no rewrite rule ([`DefinitionExclusions::short_circuit_flagged`]), no run of
//!     the definition depends on the reading through its rules, and the list is not read for
//!     them.
//!   - Otherwise a run is excluded exactly when its list holds an entry that counts
//!     ([`DefinitionExclusions::counting_short_circuit_readings`]), or when the backend that
//!     recorded it lists none (its `short_circuit_readings` capability is off, so an empty list
//!     is no list). An entry counts when the load observed it (a load entry is on every run's
//!     list, and a conclusion of the load can rest on the strict reading), when no rule's work
//!     used it (the initial state's normalization, a remainder, a leaf's constraints), or when the
//!     rule whose work used it is flagged. An entry under a rule the analysis does not flag does
//!     not count, on a ground run only: the analysis shows that rule's applicability and
//!     successor the same in both readings for the same matched values, and on a run from a
//!     state without free variables, of a definition whose rules introduce none
//!     ([`DefinitionExclusions::existential_rules`]), every state is ground and its function
//!     applications are evaluated where they are built, under the rule that built them (k-rust
//!     attributes a memo's reuse to the rule it serves); on any other run a symbolic term built by
//!     a flagged rule can be evaluated later under another rule's path condition, so every entry
//!     counts there. The leaf check of a flagged rule's undefined step
//!     ([`DefinitionExclusions::short_circuit_step`]) is subsumed: such a leaf's undefinedness
//!     comes from an operand the reading skips only if the leaf's rule noted the entry.
//!   - On either tier, a run whose initial state applies a function or operator whose value
//!     depends on the reading ([`DefinitionExclusions::state_depends_on_short_circuit`]; the
//!     analysis of rules does not cover what a test's state applies) is excluded exactly when its
//!     list holds an entry that counts by the second tier's rule
//!     ([`DefinitionExclusions::state_short_circuit_readings`]), or when its backend lists none
//!     ([`DefinitionExclusions::state_exclusion`]): the state's normalization is work of no rule
//!     inside the run, so with no such entry the run starts from the same state in both readings
//!     and is the same run. On a cleared definition an entry of no rule can be an over-report of a
//!     step's remainder, which the list does not tell from the state's normalization; for such a
//!     state it counts anyway, which only fails closed. The rule does not depend on what else the
//!     analysis flags, so flagging a rule never makes such a state's run judgeable.
//!
//!   The analysis flags a rewrite rule whose condition depends on the reading, or whose
//!   right-hand side applies a function whose condition does (whether the rule applies at all
//!   can differ, [`DefinitionExclusions::short_circuit_conditions`]), and one whose right-hand
//!   side applies a short-circuit operator over an operand that may be undefined (since re-pin
//!   R0c-fix-2, [`DefinitionExclusions::short_circuit_results`]). "May be undefined" is read on
//!   the definition the side runs, a mutant's after the claims its edit leaves unbacked are
//!   removed (a function whose `total` was removed is partial there). Since KINK-SC-DEFINED (fz26)
//!   a skippable operand counts only where one of its possibly undefined applications (of a
//!   partial or reading-dependent function) is evaluated by no operand that runs whenever it is
//!   skipped: where it is, both readings are undefined together (the must/may rule of
//!   [`ShortCircuitAnalysis::direct`], which reads no guard's truth; a recursive function's own
//!   calls are read under premise A1, termination). It clears the prelude's `findChar` and so the
//!   stdin stream rules over it. Since CF-01 a condition's matching-logic connectives are walked
//!   into down to their `\equals(C, true)` leaves, and a leaf whose `C` is a tree of
//!   `andThenBool` and `andBool` over reading-independent atoms has the same truth value in both
//!   readings, as has every connective over such leaves (the predicate-truth argument at
//!   [`ShortCircuitAnalysis::condition_side`], with its scope): an `owise` equation, whose guard
//!   negates its competitors' conditions under `\not`, `\or` and `\exists`, no longer depends on
//!   the reading through such a condition. And a partial application that owes nothing beyond its
//!   arguments under the definition's ceil theory (`bitRangeInt(X, 4, 4)`, `X /Int 16`) is no
//!   possibly undefined term of a skipped operand ([`ShortCircuitAnalysis::owes_nothing`]). Each
//!   flagged rule carries its cause ([`DefinitionExclusions::short_circuit_causes`]): the rule and
//!   the leaf of its condition or its right-hand side, each function it applies with the equation
//!   and leaf through which that function depends on the reading, and the operator and the
//!   possibly undefined operand where the dependence originates, each sentence and symbol with
//!   its module, label, source position and compiled id. A route that judges without k-rust's
//!   run lists (kink-flow's fuzz witness filter, which may only refuse candidates) reads the
//!   analysis as before CF-03: a flagged definition excludes every result
//!   ([`DefinitionExclusions::static_exclusion`]), a test's initial state that applies a
//!   reading-dependent function is excluded ([`DefinitionExclusions::static_state_exclusion`]),
//!   and so is an undefined step of a flagged rule
//!   ([`DefinitionExclusions::undefined_step_exclusions`]).
//! - [`Exclusion::AllowanceRefusal`]: a leaf reports a hook left unevaluated whose refusal reads
//!   the process's memory allowance (Execute promise exclusion, findings A-07, B-02, B-07): the
//!   result is a function of the host, not of the inputs a key names. Since re-pin adoption A-1
//!   also any entry of the run's `allowanceRefusals` list ([`RunFacts::allowance_refusals`]): a
//!   refusal inside an attempt that was undone or an equation passed over can steer a result and
//!   leave no diagnostic (compat 92), and a result whose list is empty is the result under every
//!   allowance of at least as many bytes (compat 853).
//! - [`Exclusion::UnsupportedHook`] (re-pin adoption A-1): the run or its load left an application
//!   unevaluated as an unsupported hook (`unsupportedHooks`, [`RunFacts::unsupported_hooks`]),
//!   whatever became of the work that met it (compat 92).
//! - [`Exclusion::PassedStop`] (CF-21): a run with stop rules
//!   ([`crate::execution::StopRules`]) went on past a step of a selected rule because the step had
//!   another successor (`passedStops`, [`RunFacts::passed_stops`]). A stop rule stops a path only
//!   where its step is the state's one successor, so where k-rust lists one, the run went on past
//!   a step at which the truncated system (the system that ends a path at every step of a
//!   selected rule) ends: its leaves need not be that system's final configurations, and a kill
//!   read from them would not be a fact of the observation the stop states. The list names each
//!   such rule with the shallowest depth at which it was passed. A run without stop rules lists
//!   none.
//! - [`Exclusion::EqualsCondition`]: a rewrite rule or equation of the definition has a condition
//!   that equates two terms (K `{ A #Equals B }`), which k-rust 501f18b9 names as a gap of its own
//!   answers when the terms may be undefined ("Two gaps remain", `docs/compatibility.md`): such
//!   a definition is excluded (re-pin R0c-fix-3, R0c-fix-2 review minor 3). Since re-pin
//!   R0c-fix-4 every axiom's antecedents and `ensures` are read, whatever its left-hand side, and
//!   since re-pin R0-tail a rewrite rule's `ensures` under the `\exists` kompile emits for an
//!   existential variable of its right-hand side too (every `\equals` of a rewrite rule's
//!   right-hand side is read). The algorithm is named by [`DEFINITION_EXCLUSION_VERSION`] in the
//!   campaign manifest.
//!
//! Every exclusion is read per test: it makes that test's comparison unknown, and a kill by
//! another test, whose runs it does not touch, stands (decision 2's scope, Sebastien,
//! 2026-10-17: where a claim is false only at inputs the killing test never reaches, weakening
//! it there gives a definition with models in which the killing test behaves the same).
//!
//! A definition that holds an axiom rooted at a collection role symbol is not excluded as a whole,
//! but none of its collection terms is a terminal value (finding C-10,
//! [`DefinitionExclusions::collections_trusted`]).

use std::collections::BTreeSet;

use k_rust::backend::{BackendDiagnosticOutput, ObservedInOutput, ShortCircuitReadingOutput};
use k_rust::definition::ast::Location;
use k_rust::kore::{
    ast::{Attributes, Definition, Pattern, Sentence},
    walk,
};
use k_rust::names::KoreAttribute;
pub use k_rust_backend::short_circuit::{
    CausePart, CeilMemo, ReadingDependence, SHORT_CIRCUIT_HOOKS, ShortCircuitEffect,
    ShortCircuitOperator,
};
use k_rust_backend::short_circuit::{ShortCircuitAnalysis, Witness, rewrite_sides};
use k_rust_backend::{
    confluence::ViolationKind, definition::BackendDefinition, hook_table::HOST_NAMESPACES,
    rule::TermIndex, term::CollectionMetadata,
};

use crate::execution::{AdaptedExecution, AdaptedLeaf, HaltClass, RunFacts};

/// The version of the definition exclusions ([`DefinitionExclusions`], with the hook lists and the
/// scans it reads): whether a comparison is made at all depends on it, so kink's semantics identity
/// names it (kink-campaign `identity`), and every store keys on that identity: the campaign
/// manifest's `kink` member, kink-flow's result key and its tier-1 context (packet CACHE-ID). Bump
/// it whenever this module changes what it excludes. Its history is in git.
pub const DEFINITION_EXCLUSION_VERSION: &str = "kink-native/definition-exclusion/v12";

/// The hooks for which k-rust 8f8ad57c5 says it may compute a value the definition leaves open,
/// the hooks for which its classifier `chosen_value` (`k-rust-backend/src/builtin.rs`;
/// KINK-17/2) could return `Some` there; since GAP K1 it also returns `Some` for 25 more hooks,
/// not listed here, which the test `implementation_chosen_hooks_are_k_rusts` lists
/// (`K_RUST_GAP_K1_HOOKS`); the census keeps the byte conversions among them, and, since rtb2
/// RTB2-1, none of the crypto hooks ([`K_RUST_CRYPTO_CONTRACT_HOOKS`]). Since k-rust floatrows
/// (`d5ed006fc3`, the marked `rest` rows of `kk:t143-float-special-operands`) it also returns
/// `Some` for `FLOAT.abs`, `FLOAT.neg` and `FLOAT.floor` of an infinity and the first two of a
/// NaN, for `FLOAT.div` at a zero divisor and for `FLOAT.sub`'s zero difference; the first three
/// are not listed here either (the test's `K_RUST_FLOATROWS_HOOKS`), and none is a census hook.
/// Those of 8f8ad57c5 are the match arms (`MAP.keys_list`, `MAP.values`, `SET.set2list`,
/// `MAP.choice`, `SET.choice`, `STRING.base2string`, `SUBSTITUTION.substOne`, `IO.read`), the six
/// Float operations `float::mixed_destination` read (`BinaryOperation::of`; since k-rust's
/// FLOATBATCH only `FLOAT.min` and `FLOAT.max` of them, see the end of this comment), `FLOAT.sign`
/// (`float::nan_sign`, until rel22) and `FLOAT.min`/`FLOAT.max` (`float::signed_zeros`, already
/// among the six). k-rust rel22 removed `FLOAT.sign`: `signFloat` of a NaN is the decided registry
/// point `nan-literal-identity` (row float-nan-literal-identity, `one-positive-nan`), which a
/// default-mode run takes and records on the leaf, so no value of it is a class, and it is on
/// none of kink's lists (a run is judged by its own readings). k-rust's T523MINMAX lanes removed
/// `FLOAT.min` and `FLOAT.max` with both helpers and their classes `float-destination` and
/// `signed-zero`: over two formats the value is the selected operand, or one of the two data,
/// unnamed, at one value (kk:t821-float-max-min-formats); at a format's two zeros a zero whose
/// sign the text does not state (kk:t814-float-max-min-zero (4)). Neither is an open point, and
/// k-rust leaves such an application unevaluated, defined, picking nothing, so neither hook is on
/// any list of kink's. Neither was a census hook, so no definition-level status moves; a run that
/// read one of those values was excluded by its mark and now goes on unmarked.
/// Pinned against the k-rust source, and the source text of those functions by digest, by the
/// kink-native test `implementation_chosen_hooks_are_k_rusts`.
///
/// Re-pin L-1: at 501f18b9 the classifier was
/// `implementation_chosen_in`, with the first five arms and the Float helpers. KINK-17/2 (k-rust
/// 1691bf61c, review 25fa4ccc9, merge 978d30070) added `STRING.base2string` (letter case),
/// `SUBSTITUTION.substOne` (fresh names) and `IO.read` (read count). The census held all three
/// already, as kink-side hooks ([`DOMAINS_OPEN_HOOKS`], [`BUILTIN_OPEN_HOOKS`]); they moved here,
/// so [`IMPLEMENTATION_CHOSEN_HOOKS`] is the same set in another order.
///
/// These are the open hooks judged by the run's `implementationChosenValues` list (kink27
/// R3-CENSUS-RUNLEVEL): k-rust takes a value of one of these classes only in its evaluator, which
/// classifies the application from the hook, its arguments and the computed value, notes it on
/// the run's list in an execution (the initial state's normalization included) and withholds it
/// everywhere else, leaving the application unevaluated as a defined value (the constant fold,
/// the load, proof routes, `ground_defined`, kink's feasibility checks). `IO.read` is no k-rust
/// class since GAP A1 (the count a `#read` returns is the file's, by k-rust's console contract);
/// the list keeps it by kink's own choice until GK-1/GK-2: `#read` needs a console, which kink's
/// requests do not attach, so a run that needs its value lists it on `unsupportedHooks`. So
/// the census ([`census_hook`]) reads none of them, and the initial-state check
/// ([`state_references_implementation_chosen`]) reads only `IO.read`, as it reads the other
/// console operations: without a console `#read` takes no value and notes no mark, so the
/// mark-based argument does not reach it, and the run-list contract names the positions of a rule
/// or equation, not the initial state.
///
/// The five collection hooks take no value at two or more items in any evaluation (k-rust
/// T451RESID, fcc789c0c0, kk:t451-collection-member-order, ruling a8): `choice` of a map or set
/// that stores two or more items, and `keys_list`, `Set2List` and `values` of two or more
/// (`values` but where every value is one term, which every order lists alike), have
/// one value each that the text does not name and that differs between models, so k-rust leaves
/// the application unevaluated in every reading mode, taking no reading of the point and
/// stopping nowhere (before, 58cf0652cf to T451RESID, a strict run stopped at the point and a
/// default-mode one read `value-order`). A run that reaches one ends with the application in its
/// state, an end that is no value (TV-01: a hooked function is neither a constructor nor a data
/// head), so its path is incomplete; a starting state that lists two or more keeps the listing
/// too. So a run reads none of their chosen values, and the classes `order` and `item` stay on
/// this list for k-rust's classifier, which still names them where an evaluation outside an
/// execution leaves the application unevaluated; off it they would be census hooks, which no
/// run calls for.
///
/// `RangeMap`'s `keys_list` and `values` were kink-side hooks ([`DOMAINS_OPEN_HOOKS`], and
/// [`RUN_LIST_HOOKS`] while k-rust had no evaluator) until k-rust's RANGEMAP remainder
/// (krust-rangemap-remainder 6917770fdd): k-rust now evaluates both. At zero or one pair, or
/// where every entry is one term, the value is determined and nothing is marked. At two or
/// more other entries, domains.md states no order (628-631, 646-649), and
/// kk:t566-rangemap-keys-list-values rules that each order is a value, with no registry point.
/// A default-mode execution, as kink's are, takes krust's order (ascending by lower bound) and
/// marks the class `rangemap-order` on the run's list, which names no row. A strict execution,
/// and every evaluation outside an execution, leaves the application unevaluated as a defined
/// value. So the two hooks are k-rust's classes, judged by the run's list, and are neither
/// census hooks nor run-list hooks.
///
/// `Float2String` (with no format) was a kink-side hook ([`DOMAINS_OPEN_HOOKS`], and
/// [`RUN_LIST_HOOKS`] while k-rust had no evaluator) until k-rust's Float conversions
/// (krust-float-conversion ed912ba901): k-rust now evaluates it. domains.md says only that the
/// string is "determined by the backend" (1801-1804), and kk:t471-float2string-spelling rules
/// that `Float2String(F)` is exactly one string of Float's syntax that `String2Float` reads back
/// as `F`, and that the text does not name which one, with no registry point. A default-mode execution, as
/// kink's are, takes krust's canonical text wherever it writes one (binary32, binary64 and every
/// other format whose fields are at least 2, an above-range literal read first as a literal is)
/// and marks the class `float-spelling` on the run's list, which names no row. A strict
/// execution, and every evaluation outside an execution, leaves the application unevaluated as a
/// defined value; at a zero token a strict execution stops first at `float-zero-literal-sign`. A
/// format with a field of 1 is the unsupported-hook outcome, and a symbolic operand stays
/// unevaluated. So the hook is k-rust's class, judged by the run's list, and is neither a census
/// hook nor a run-list hook. `Float2String` with a format (`STRING.floatFormat`) has no
/// evaluator and stays kink-side and on the run list.
///
/// `String2JSON` and `JSON2String` were kink-side hooks ([`BUILTIN_OPEN_HOOKS`], and
/// [`RUN_LIST_HOOKS`] while k-rust had no evaluator for the `JSON` namespace) until k-rust's JSON
/// conversions (krust-json-hooks 25b9d89b13, 6025197032, 960230c20e): k-rust now evaluates both.
/// `json.md` names no layout of the text `JSON2String` gives and no reading of a JSON number, and
/// kk:t475-json-string-conversions rules that each hook has one value no sentence names where
/// it has one (kk:t805-json-valid-text-edges the same at valid JSON's edges), with no registry
/// row. A default-mode execution takes krust's value and marks the class `json-term` or
/// `json-edge-term` (a term `String2JSON` gives) or `json-text` (a string `JSON2String` gives)
/// on the run's list, which names no row. A strict execution, and every evaluation outside an
/// execution, leaves the application unevaluated as a defined value. At a string not written in
/// valid JSON `String2JSON` is the text's `\bottom` (t475 (6)), no class and no reading; at a
/// term JSON's syntax has no string for `JSON2String` reads the decided point
/// json2string-non-json-term (kk:t795, `converted`), which the run records, and marks
/// `json-text`; a refused application stays unsupported, on the run's `unsupportedHooks`. So a
/// run that needs a JSON value is excluded as `implementation-chosen-value` where it was
/// `unsupported-hook`, and the two are neither census hooks nor run-list hooks; the census set is
/// unchanged, since both were run-list hooks.
///
/// `+Float`, `-Float`, `*Float` and `/Float` left this list at k-rust's FLOATBATCH
/// (krust-floatbatch-2; `8c9ea5786b`, `c25b674599`). Over operands of two formats, to which no
/// sentence gives a result format, they are now the open point `float-arith-mixed-formats`
/// (`kk:t145-float-arith-two-formats`, which names them with `%Float`, `^Float` and
/// `atan2Float`), decided `some-value`: the application has one value, of a format no text
/// names. A default-mode run, as kink's are, takes that reading, records it on the leaf and
/// leaves the application unevaluated; a strict run stops at it; no route rounds to binary64 any
/// more. So none of their values is one k-rust picks: the class `float-destination` no longer
/// fires for them (`float::mixed_destination` returns `None` at a hook of `MIXED_FORMAT_HOOKS`),
/// and a run is judged by its own readings, as `signFloat` of a NaN is since rel22. An end that
/// holds the unevaluated application has no definition-independent value: `+Float` and the
/// others are hooked functions, neither constructors nor data heads, so the bridge reads such a
/// path as incomplete before terminal classification ([`crate::bridge`], TV-01), as an end over a
/// symbolic operand. (Argued from that rule; the bridge test SO-09 measures the mixed sum in a
/// condition, not in an end.) `minFloat` and `maxFloat` at two formats keep the class: an execution
/// still rounds to binary64 and marks it. The census never read a hook of this list
/// ([`census_hook`]) and the initial-state check reads only `IO.read` of it, so taking the four
/// off this list and off [`IMPLEMENTATION_CHOSEN_HOOKS`] together moves no definition-level
/// status, and [`DEFINITION_EXCLUSION_VERSION`] stays.
///
/// `STRING.base2string` was on this list from KINK-17/2 until k-rust's PENDROWS
/// (krust-pending-settled `14cc9741d0`, `e4ed843e52`; 2026-11-30). Its letter case left
/// `chosen_value` at krust-decided-hook-readings (`cb493117ab`): KCore's row
/// `base2string-letter-case` is decided (`lowercase`), and a default-mode run, as kink's are,
/// takes it and records it on the leaf. Its other arm, `outside-domain` at a radix outside
/// `2..36`, went at PENDROWS: "This radix can be anywhere between 2 and 36" (domains.md 1826)
/// states the radix domain, and off it a function that is not total is "not defined" (14-15), no
/// value in every model (kk:t466-string-int-conversions-off-syntax, point
/// base2string-radix-off-range, settled in the text column), which k-rust now gives as a stated
/// `\bottom` no class marks. Inside the domain the numeral is the text's: the radix's digits, and
/// at a negative integer the sign, on the reach premise of 1820-1823 that t466 (7) and
/// kk:t173-string2base-sign take; leading zeros are no point (t466 (9): the text is silent there
/// and names none, as at `Int2String`, which no list of kink's holds either). So k-rust picks no
/// value of the hook, `chosen_value` names it nowhere, and it is on none of kink's lists: not
/// here, not on [`DOMAINS_OPEN_HOOKS`] (its one open phrase, the letter case of 1829-1831, is that
/// decided row), and so not on [`IMPLEMENTATION_CHOSEN_HOOKS`]. The census and the initial-state
/// check read it neither before (a k-rust class) nor after (no open hook), so no
/// definition-level status moves and [`DEFINITION_EXCLUSION_VERSION`] is unchanged.
pub const K_RUST_IMPLEMENTATION_CHOSEN_HOOKS: &[&str] = &[
    "MAP.keys_list",
    "MAP.values",
    "SET.set2list",
    "MAP.choice",
    "SET.choice",
    "RANGEMAP.choice",
    "RANGEMAP.keys_list",
    "RANGEMAP.values",
    "STRING.float2string",
    "JSON.string2json",
    "JSON.json2string",
    "SUBSTITUTION.substOne",
    "IO.read",
];

/// The hooks whose value k-rust's prelude text (`k-rust/builtin/domains.md` at 501f18b9) leaves
/// to the backend, the implementation or the environment, beyond k-rust's own list and what
/// KCore's open-point registry decides: kink-side additions to decision 1's census (from re-pin
/// R0c's sweep of domains.md, R0b review 1 major 2). Each is given with the
/// domains.md lines and a phrase of them that says so; the kink-native test
/// `domains_md_leaves_these_hook_values_open` checks every phrase against the file and pins the
/// file's digest, so a re-pin sweeps it again. The line numbers are those of the pinned K
/// release's domains.md, which the embedded file keeps for every upstream line since GAP W8a (its
/// added definedness rules stand in a module after the file's last line); k-rust 0da031036
/// (re-pin R1-PINS) and GAP AM-12 had moved every line after 1394 by two and every line after
/// 1398 by three, and none of the three changes moved the set of open hooks.
///
/// - `Float2String`'s string with a format is what `mpfr_printf` gives.
/// - `randInt`/`srandInt` are pseudorandom on concrete backends and uninterpreted on symbolic
///   ones; the deprecated String hooks and the `K-REFLECTION` hooks that read the process or
///   the environment are "largely unsupported"; and every I/O hook returns what "the underlying
///   system call" gives.
///
/// `Base2String`'s letter case ("determined by the backend", domains.md 1829-1831) and the count
/// a `#read` returns ("fewer characters than requested", 2548-2549) were kink-side hooks until
/// re-pin L-1; k-rust's classifier named both from KINK-17/2, so they moved to
/// [`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`] (each hook is on one list). `IO.read` is there still;
/// `STRING.base2string` left that list at k-rust's PENDROWS for none (see that list): its letter
/// case is the decided row `base2string-letter-case`, which a run records, so it does not come
/// back here either.
///
/// `RangeMap`'s `keys_list` and `values` ("a `List` of all the ranges", "of all values",
/// 628-631, 646-649, which state no order) were here until k-rust's RANGEMAP remainder. k-rust
/// evaluates them now and classes the order `rangemap-order` (kk:t566-rangemap-keys-list-values),
/// so they are on [`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`].
///
/// `Float2String`'s string with no format ("determined by the backend", 1801-1804) was here until
/// k-rust's Float conversions. k-rust evaluates it now and classes the string `float-spelling`
/// (kk:t471-float2string-spelling), so it is on [`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`].
///
/// Not on the list since definition-exclusion v11, though domains.md names no map for it
/// (2089-2095, "You can convert between a `Bytes` and a `String`"): the pair
/// `String2Bytes`/`Bytes2String` (both were here, `BYTES.string2bytes` since re-pin R0b, finding
/// E-11). KCore's text settles its map (kk:t461-bytes-string-char-map, latin1; a registry row
/// `bytes-string-char-map`, default `latin1`, until T461ROWS: each byte the character of its
/// value, each character of code point at most 255 the byte of its value), k-rust evaluates
/// exactly that map, and above 255, where the map names no byte sequence, k-rust gives
/// `String2Bytes` no value and lists the application on the run's `unsupportedHooks`. So no
/// value of the pair is one k-rust picks, and a run is judged by its own lists (see the module
/// documentation).
///
/// `RangeMap`'s `choice`, which domains.md calls "arbitrarily chosen" (676-679), was off the list
/// from the RANGEMAP sweep (definition-exclusion v12) until k-rust rel25, while k-rust took no value
/// at two or more keys. Since rel25 KCore's row `rangemap-choice-which-key` decides `rest` there
/// (a departure: no rule of the text picks the key), and a default-mode run takes krust's own
/// pick, the least bound key, recording `least-first` by name, and classes the value `item`
/// (k-rust `chosen_value`, as `MAP.choice` and `SET.choice`); so it is on
/// [`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`], judged by the run, never by the census.
///
/// Not added, because domains.md fixes the value: `encodeBytes`/`decodeBytes` (a named
/// encoding), the logging hooks (`IO.log`, `IO.logString`, `IO.traceTerm`, which return `.K`),
/// `#sort` and `getsymbol` (read off the term), `Float2Int`, `replace` with a negative count and
/// `memsetBytes` out of range (undefined there, which is no value; k-rust leaves them
/// unevaluated), and the Float and `MInt` operations (IEEE 754 and two's-complement results;
/// where a Float value is left open, k-rust's classes name it and a run marks it, as at the `rest`
/// rows of `kk:t143-float-special-operands` since floatrows, so no census entry is needed).
pub const DOMAINS_OPEN_HOOKS: &[(&str, &str, &str)] = &[
    (
        "STRING.floatFormat",
        "1806-1810",
        "is one which results directly from passing that `format` to `mpfr_printf`",
    ),
    (
        "STRING.category",
        "1877-1878",
        "String hooks which are deprecated and only are supported",
    ),
    (
        "STRING.directionality",
        "1877-1878",
        "String hooks which are deprecated and only are supported",
    ),
    (
        "STRING.uuid",
        "1877-1878",
        "String hooks which are deprecated and only are supported",
    ),
    (
        "INT.rand",
        "1347-1349",
        "on concrete backends, compute a pseudorandom integer",
    ),
    (
        "INT.srand",
        "1347-1349",
        "on concrete backends, compute a pseudorandom integer",
    ),
    (
        "KREFLECTION.configuration",
        "2366-2368",
        "unsupported in modern K",
    ),
    ("KREFLECTION.fresh", "2366-2368", "unsupported in modern K"),
    ("KREFLECTION.getenv", "2366-2368", "unsupported in modern K"),
    (
        "KREFLECTION.kompiledDir",
        "2366-2368",
        "unsupported in modern K",
    ),
    (
        "KREFLECTION.argv",
        "2389-2390",
        "meaningful only for the purposes of compilation to a binary",
    ),
    (
        "KREFLECTION.printKORE",
        "2366-2368",
        "unsupported in modern K",
    ),
    (
        "IO.open",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.tell",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.seek",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.seekEnd",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.getc",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.putc",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.write",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.close",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.lock",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.unlock",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.accept",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.shutdownWrite",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.time",
        "2604-2605",
        "You can get the current time in seconds",
    ),
    (
        "IO.system",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.mkstemp",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
    (
        "IO.remove",
        "2413-2414",
        "corresponding to the `errno` returned by the underlying system call",
    ),
];

/// The hooks whose value k-rust's builtin files other than `domains.md`
/// (`k-rust/builtin/*.md` and `unification.k` at 501f18b9) leave to the backend, the
/// implementation or the environment: kink-side additions to decision 1's census from re-pin
/// R0c-fix-1's sweep of every builtin file (R0c review 1 major 3). Each is given as its file, the
/// lines and a phrase of them; the kink-native test `builtin_files_leave_these_hook_values_open`
/// checks every phrase, pins every builtin file's digest, and checks that every hook those files
/// declare `impure` is on the list or named below with the reason it is not.
///
/// - `substitution.md`: capture-avoiding substitution renames bound variables, and "the rewriter
///   will automatically assign unique names" with "a unique integer suffix", which "might be
///   different" depending on when rewriting halts; k-rust mints `{base}{n}` with its own counter
///   (`FreshNames::mint`), so an alpha-equivalent result can differ in k-rust's suffix alone.
///   `substMany` is listed here; `substOne` is on [`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`] since
///   re-pin L-1, as k-rust's classifier names it (`fresh-name`, KINK-17/2).
/// - `unification.k`: seven hooks declared `impure` with no stated value (renaming, variable
///   sets, freezing, unifiability); the file leaves every value to the implementation.
/// - `timer.md`: `timerStart`/`timerStop` state no value; a timer reads the host's clock.
/// - `ffi.md`: native calls, symbol and buffer addresses (`#address` is "unspecified" outside
///   `#alloc`), allocated memory and native reads and writes are the host's.
///
/// `json.md`'s `JSON2String` (no layout of the JSON text it gives, 34-37) and `String2JSON` (no
/// reading of a JSON number as an `Int` or a `Float`, 8-12) were here until k-rust's JSON
/// conversions. k-rust evaluates them now and classes their values `json-term`,
/// `json-edge-term` and `json-text` (kk:t475-json-string-conversions,
/// kk:t805-json-valid-text-edges), so they are on [`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`].
///
/// Not added, because the file fixes the value: `FFI.free` ("returns `.K`"), the `RAT` hooks
/// (rational arithmetic in a stated canonical form), `FLOAT.rat2float` (IEEE 754 rounding, as
/// the other Float hooks), and the sort hooks of `kast.md` (`K.K`, `K.KItem`, no value). Fresh
/// constants (`!X`, `kast.md` 172-176, and `freshKVar`) are not a hook. The compiled
/// definition's `<generatedCounter>` cell (starting at 0, advanced by a rule's number of distinct
/// `!` names), its consecutive offsets and its `freshGenerator` rules fix every value but one:
/// which of a rule's two or more `!` names gets which offset, which k-rust's contract leaves
/// open (its `docs/compatibility.md`, "Compiler-resolved fresh constants"). That choice is no
/// hook either: k-rust notes a step that builds a candidate of such a rule on the run's
/// `implementationChosenValues` list (class `fresh-association`, the rule's `UNIQUE_ID` as the
/// hook), so [`Exclusion::ImplementationChosenValue`] excludes the run with no entry here. A
/// definition whose rules each have at most one `!` name compiles to one association, a premise
/// about the compiled definition like the rest.
pub const BUILTIN_OPEN_HOOKS: &[(&str, &str, &str, &str)] = &[
    (
        "substitution.md",
        "SUBSTITUTION.substMany",
        "83-88",
        "the rewriter will automatically assign unique names",
    ),
    (
        "unification.k",
        "UNIFICATION.renameVariables",
        "6-6",
        "hook(UNIFICATION.renameVariables), impure",
    ),
    (
        "unification.k",
        "UNIFICATION.variables",
        "8-8",
        "hook(UNIFICATION.variables), impure",
    ),
    (
        "unification.k",
        "UNIFICATION.metaVariables",
        "10-10",
        "hook(UNIFICATION.metaVariables), impure",
    ),
    (
        "unification.k",
        "UNIFICATION.variablesMap",
        "12-12",
        "hook(UNIFICATION.variablesMap), impure",
    ),
    (
        "unification.k",
        "UNIFICATION.rename",
        "14-14",
        "hook(UNIFICATION.rename), impure",
    ),
    (
        "unification.k",
        "UNIFICATION.freezeVariables",
        "16-16",
        "hook(UNIFICATION.freezeVariables), impure",
    ),
    (
        "unification.k",
        "UNIFICATION.unifiable",
        "18-18",
        "hook(UNIFICATION.unifiable), impure",
    ),
    (
        "timer.md",
        "TIMER.timerStart",
        "7-7",
        "[function, hook(TIMER.timerStart)]",
    ),
    (
        "timer.md",
        "TIMER.timerStop",
        "9-9",
        "[function, hook(TIMER.timerStop)]",
    ),
    (
        "ffi.md",
        "FFI.call",
        "77-82",
        "returns the return value of the function as a `Bytes`.",
    ),
    (
        "ffi.md",
        "FFI.call_variadic",
        "90-97",
        "type of the function, and returns the return value of the function as a",
    ),
    (
        "ffi.md",
        "FFI.address",
        "125-126",
        "a mechanism to look up any function symbol and return",
    ),
    (
        "ffi.md",
        "FFI.alloc",
        "148-150",
        "will allocate `Size` bytes with an alignment",
    ),
    (
        "ffi.md",
        "FFI.bytes_address",
        "161-165",
        "the return value is unspecified",
    ),
    (
        "ffi.md",
        "FFI.read",
        "186-189",
        "will read native memory at address `Addr` into `Mem`",
    ),
    (
        "ffi.md",
        "FFI.write",
        "197-203",
        "will write the contents of `Mem` to native memory at",
    ),
];

/// The hooks k-rust's builtin dispatch evaluates that no builtin file it ships declares, whose
/// values k-rust's crypto contract states (rtb2 RTB2-1): the `KRYPTO`, `HASH` and `SECP256K1`
/// hooks of the `[crypto]` `implemented` list of k-rust's hook capability inventory, which
/// `docs/compatibility.md` "Cryptographic hooks" describes one by one. They are no census hooks
/// ([`census_hook`]) and no initial-state hooks ([`state_references_implementation_chosen`]):
/// every value of each is determined, except the `outside-domain` values of six of them, which
/// k-rust's classifier names and an execution marks on the run's `implementationChosenValues`
/// list, so a run that reads one is excluded by that list ([`Exclusion::ImplementationChosenValue`]),
/// as for every other class.
///
/// Why each value is determined, from the definition the user writes and the contract that
/// gives the hook its meaning:
/// - The digests (`KRYPTO.keccak256`, `KRYPTO.sha256`, `KRYPTO.sha3256`, `KRYPTO.ripemd160`, their
///   `HASH` spellings, and the raw `KRYPTO.keccak256raw`, `KRYPTO.sha256raw`,
///   `KRYPTO.sha512_256raw`, `KRYPTO.ripemd160raw`): each is a named standard hash function of
///   its `Bytes` argument (Keccak-256 with the original padding, SHA-256 and SHA-512/256 of
///   FIPS 180-4, SHA3-256 of FIPS 202, RIPEMD-160), a function on every byte string, so the
///   digest bytes are determined; a raw form is those bytes in order, and a hex form writes each
///   byte as two hexadecimal digits, the more significant first, in lowercase (amendment AM-2, a
///   spelling convention k-rust states as its choice). k-rust evaluates one only on a `Bytes`
///   literal and leaves every other argument unevaluated.
/// - `KRYPTO.bn128valid` and `KRYPTO.bn128g2valid`: a `Bool` for every argument, `true` exactly
///   for a point of G1 (of the subgroup G2) of alt_bn128 (amendment AM-3, the curve), with the
///   point constructor read by its signature; an argument that may or may not be a point leaves
///   the application unevaluated.
/// - `KRYPTO.bn128add`, `KRYPTO.bn128mul` and `KRYPTO.bn128ate` on points (and lists of equal
///   length) are the group operations and the pairing of alt_bn128 (AM-3), determined. Of a
///   term that is no point, or of lists of different lengths, the plugin's text gives no value,
///   and k-rust's evaluator answers an undescribed `\bottom`, whose outcome carries the class
///   `outside-domain` its entry declares (`chosen_value`'s `HookOutcome::Served`, from k-rust's
///   hook table, `hook_table::outcome_result`); an execution takes it and notes the mark
///   (not suspended: a partial symbol's definedness there is itself the pick); at a symbol
///   declared `total` no `\bottom` is taken and the application stays unevaluated as an unknown
///   value of its sort on every route, which is no data in an end and decides no branch alone.
/// - `KRYPTO.ecdsaRecover`, its spelling `SECP256K1.ecdsaRecover`, and `KRYPTO.ecdsaPubKey` on
///   their documented inputs (a 32-byte hash, `v` of 27 or 28 and 32-byte `r` and `s` from which
///   a key is recovered; a 32-byte secret in `[1, n)`) are the secp256k1 key, determined, its
///   hex lowercase (AM-2). Everywhere else k-rust's value is the empty `Bytes` (`String`), of a
///   length no key has, a chosen outcome of the class `outside-domain` its entry declares (read
///   as for the BN128 `\bottom`), which an execution marks.
///
/// The kink-native tests `evaluated_hooks_no_builtin_file_documents_are_open` (the list is
/// exactly the inventory's, and every evaluated hook no builtin file documents is on it or on
/// [`UNDOCUMENTED_EVALUATED_HOOKS`]), `the_crypto_contract_the_census_leaves_to_the_run_list_is_pinned`
/// (the contract's passages, and the evaluator and classifier texts, by digest) and
/// `every_crypto_open_value_is_judged_per_run` (each open value marked in a run, each determined
/// neighbour not) pin the premise.
///
/// Since hook-modules HM-41b a hook a module serves is judged the same way ([`provided_hook`]):
/// its outcomes are the module's, determined but where they carry a class its entry declares,
/// which an execution marks.
pub const K_RUST_CRYPTO_CONTRACT_HOOKS: &[&str] = &[
    "HASH.keccak256",
    "HASH.ripemd160",
    "HASH.sha256",
    "HASH.sha3_256",
    "KRYPTO.bn128add",
    "KRYPTO.bn128ate",
    "KRYPTO.bn128g2valid",
    "KRYPTO.bn128mul",
    "KRYPTO.bn128valid",
    "KRYPTO.ecdsaPubKey",
    "KRYPTO.ecdsaRecover",
    "KRYPTO.keccak256",
    "KRYPTO.keccak256raw",
    "KRYPTO.ripemd160",
    "KRYPTO.ripemd160raw",
    "KRYPTO.sha256",
    "KRYPTO.sha256raw",
    "KRYPTO.sha3256",
    "KRYPTO.sha512_256raw",
    "SECP256K1.ecdsaRecover",
];

/// The hooks k-rust's builtin dispatch evaluates that neither a builtin file it ships nor its
/// crypto contract ([`K_RUST_CRYPTO_CONTRACT_HOOKS`]) documents (re-pin R0c-fix-2, R0c-fix-1
/// review minor): the user declares them, and no text of the definition specifies their value,
/// so a kill through one would be relative to k-rust's evaluator, not to the definition
/// (decision 1), and the census reads them. The kink-native test
/// `evaluated_hooks_no_builtin_file_documents_are_open` derives this list from the dispatch
/// source (every hook literal of a match arm in k-rust-backend `builtin.rs` and `builtin/`), the
/// builtin files and the crypto contract's list, and pins the evaluated set: a re-pin that adds
/// an evaluated hook fails it, and one that no text documents lands here.
///
/// Empty since rtb2 RTB2-1, which moved the twenty `KRYPTO`, `HASH` and `SECP256K1` hooks it held
/// since R0c-fix-2 to [`K_RUST_CRYPTO_CONTRACT_HOOKS`]: k-rust's contract determines their values
/// but the `outside-domain` ones an execution marks.
pub const UNDOCUMENTED_EVALUATED_HOOKS: &[&str] = &[];

/// Decision 1's census hooks: [`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`], the hooks of
/// [`DOMAINS_OPEN_HOOKS`], those of [`BUILTIN_OPEN_HOOKS`] and [`UNDOCUMENTED_EVALUATED_HOOKS`], in
/// that order (the kink-native test `implementation_chosen_hooks_are_k_rusts` checks that it is
/// exactly their union). Since rtb2 RTB2-1 it holds none of [`K_RUST_CRYPTO_CONTRACT_HOOKS`],
/// whose values k-rust's crypto contract determines but the `outside-domain` ones a run marks.
pub const IMPLEMENTATION_CHOSEN_HOOKS: &[&str] = &[
    "MAP.keys_list",
    "MAP.values",
    "SET.set2list",
    "MAP.choice",
    "SET.choice",
    "RANGEMAP.choice",
    "RANGEMAP.keys_list",
    "RANGEMAP.values",
    "STRING.float2string",
    "JSON.string2json",
    "JSON.json2string",
    "SUBSTITUTION.substOne",
    "IO.read",
    "STRING.floatFormat",
    "STRING.category",
    "STRING.directionality",
    "STRING.uuid",
    "INT.rand",
    "INT.srand",
    "KREFLECTION.configuration",
    "KREFLECTION.fresh",
    "KREFLECTION.getenv",
    "KREFLECTION.kompiledDir",
    "KREFLECTION.argv",
    "KREFLECTION.printKORE",
    "IO.open",
    "IO.tell",
    "IO.seek",
    "IO.seekEnd",
    "IO.getc",
    "IO.putc",
    "IO.write",
    "IO.close",
    "IO.lock",
    "IO.unlock",
    "IO.accept",
    "IO.shutdownWrite",
    "IO.time",
    "IO.system",
    "IO.mkstemp",
    "IO.remove",
    "SUBSTITUTION.substMany",
    "UNIFICATION.renameVariables",
    "UNIFICATION.variables",
    "UNIFICATION.metaVariables",
    "UNIFICATION.variablesMap",
    "UNIFICATION.rename",
    "UNIFICATION.freezeVariables",
    "UNIFICATION.unifiable",
    "TIMER.timerStart",
    "TIMER.timerStop",
    "FFI.call",
    "FFI.call_variadic",
    "FFI.address",
    "FFI.alloc",
    "FFI.bytes_address",
    "FFI.read",
    "FFI.write",
];

/// The open hooks ([`IMPLEMENTATION_CHOSEN_HOOKS`]) that the definition-level census leaves to
/// the run's `unsupportedHooks` list (KINK-CENSUS-RUNLIST, fz26): those an execute request cannot
/// evaluate, because it supplies no console (the console operations, k-rust's inventory class
/// `execution_only`) or because k-rust has no evaluator for them (its inventory class
/// `unsupported`, its `NOT_EVALUATED` list, or a namespace it does not evaluate), less those with
/// a k-rust `chosen_value` class ([`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`], judged by the run's
/// lists: `IO.read`, a console operation k-rust classed `read-count` before GAP A1, is on that
/// list, by kink's own choice until GK-1/GK-2).
///
/// Why the census need not read them: such a hook takes no value in a run kink requests. An
/// application of one on constructor-like arguments whose value the run needs is on the run's
/// `unsupportedHooks`, wherever it sits (a right-hand side, a condition, a left-hand-side match
/// that fails, an equation passed over, an undone attempt, the load) and whatever became of the
/// work that met it ([`Exclusion::UnsupportedHook`]); on symbolic arguments it stays unevaluated,
/// so it denotes some value of its sort, an end that holds it is no terminal value, and a branch
/// on it is a branch the definition has; a comparison that sorts or heads alone decide reads no
/// value of it. So no value of one can steer a compared run without the run's list naming it,
/// and a census entry only duplicated that list. The census keeps the hooks k-rust evaluates
/// without a record: the hooks no builtin file and no k-rust contract documents
/// ([`UNDOCUMENTED_EVALUATED_HOOKS`], empty since rtb2 RTB2-1), and until definition-exclusion
/// v11 the `String2Bytes`/`Bytes2String` pair, whose map KCore's registry decided since and
/// KCore's text settles since T461ROWS (kk:t461-bytes-string-char-map).
///
/// The premise is k-rust's contract, `docs/compatibility.md` ("Backend scope", the console
/// paragraph), which the kink-native test
/// `an_execute_request_takes_no_value_of_a_hook_without_an_evaluator` probes through kink's own
/// run path (a run-list hook in a right-hand side and in a condition); k-rust's test
/// `unsupported_hook_positions.rs` checks it in the four positions for every hook of its `CASES`,
/// which hold every hook here (`the_run_list_hooks_are_k_rusts_unevaluated_open_hooks`, which
/// also derives this list from k-rust's inventory, its `NOT_EVALUATED` list and its hook
/// namespaces). A test's initial state is still read against these hooks
/// ([`state_references_implementation_chosen`]): the contract names the positions of a rule or
/// equation, not the initial state.
pub const RUN_LIST_HOOKS: &[&str] = &[
    "STRING.floatFormat",
    "STRING.category",
    "STRING.directionality",
    "STRING.uuid",
    "INT.rand",
    "INT.srand",
    "KREFLECTION.configuration",
    "KREFLECTION.fresh",
    "KREFLECTION.getenv",
    "KREFLECTION.kompiledDir",
    "KREFLECTION.argv",
    "KREFLECTION.printKORE",
    "IO.open",
    "IO.tell",
    "IO.seek",
    "IO.seekEnd",
    "IO.getc",
    "IO.putc",
    "IO.write",
    "IO.close",
    "IO.lock",
    "IO.unlock",
    "IO.accept",
    "IO.shutdownWrite",
    "IO.time",
    "IO.system",
    "IO.mkstemp",
    "IO.remove",
    "SUBSTITUTION.substMany",
    "UNIFICATION.renameVariables",
    "UNIFICATION.variables",
    "UNIFICATION.metaVariables",
    "UNIFICATION.variablesMap",
    "UNIFICATION.rename",
    "UNIFICATION.freezeVariables",
    "UNIFICATION.unifiable",
    "TIMER.timerStart",
    "TIMER.timerStop",
    "FFI.call",
    "FFI.call_variadic",
    "FFI.address",
    "FFI.alloc",
    "FFI.bytes_address",
    "FFI.read",
    "FFI.write",
];

/// Whether the definition-level census reads `hook`: it is open ([`IMPLEMENTATION_CHOSEN_HOOKS`]),
/// k-rust evaluates it without a run-level record (it is not on [`RUN_LIST_HOOKS`]), and it is
/// not a k-rust class ([`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`], judged by the run's
/// `implementationChosenValues` list since kink27 R3-CENSUS-RUNLEVEL).
#[must_use]
pub fn census_hook(hook: &str) -> bool {
    IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
        && !RUN_LIST_HOOKS.contains(&hook)
        && !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
}

/// Whether `definition`'s own hook table serves `hook` (hook-modules HM-41b): an application of
/// it is evaluated by the provider of the entry that gives the name (or alias), never by
/// k-rust's dispatch.
///
/// kink reads this from the table the definition was loaded with
/// ([`BackendDefinition::hook_table`]), the table the judged run evaluates with: the default
/// table's providers (`KRYPTO`'s, serving [`K_RUST_CRYPTO_CONTRACT_HOOKS`]) and, for a
/// definition loaded with hook modules, one provider per module, whose entries are the module's
/// manifest. So the judgement follows what serves the hook in that run, not a list of names.
/// The rule is the host's (k-rust-backend `hook_table`, protocol step 1): a name of one of the
/// host's namespaces ([`HOST_NAMESPACES`]) is never the table's, however the table was built.
/// What the table gives kink is each provider's manifest (its name, namespaces and entries, with
/// each entry's signature, definedness and declared classes), not a module's identity: the
/// digest of a module's bytes is its loader's, which a run's provenance and kink's cache keys
/// carry (hook-modules HM-41a).
///
/// Such a hook is judged as [`K_RUST_CRYPTO_CONTRACT_HOOKS`] are, whatever list names it: it is
/// no census hook ([`DefinitionExclusions::of`]) and no initial-state hook
/// ([`state_references_implementation_chosen`]). A value or `\bottom` whose outcome carries no
/// class is the provider's function's, determined; an outcome that carries a class is one its
/// entry declares (k-rust refuses any other as a hook failure, never a value), and an execution
/// takes it and marks it on the run's `implementationChosenValues` list (k-rust-backend
/// `chosen_value`, `HookOutcome::Served`), wherever the run reads it, so that run is excluded by
/// its list ([`Exclusion::ImplementationChosenValue`]). A name of a served namespace that no
/// entry gives is not provided: k-rust leaves its application unevaluated as an unsupported hook,
/// on the run's `unsupportedHooks` list, as it does every hook of a namespace no table serves (a
/// project hook of a definition loaded without its module).
#[must_use]
pub fn provided_hook(definition: &BackendDefinition, hook: &str) -> bool {
    hook.split_once('.')
        .is_some_and(|(namespace, _)| !HOST_NAMESPACES.contains(&namespace))
        && definition.hook_table().lookup(hook).is_some()
}

/// Every hook `definition`'s own hook table serves ([`provided_hook`]), aliases included, in
/// order: with the hooks k-rust's dispatch evaluates, the hooks a run of `definition` evaluates.
pub fn provided_hooks(definition: &BackendDefinition) -> impl Iterator<Item = &str> {
    definition
        .served_hook_names()
        .filter(|hook| provided_hook(definition, hook))
}

/// The hooks whose result size the process's memory allowance caps (k-rust `bytes.rs`, the only
/// readers of `Allowance::of_process`): a refusal of one depends on the host.
pub const ALLOWANCE_HOOKS: [&str; 3] = ["BYTES.padRight", "BYTES.padLeft", "BYTES.int2bytes"];

/// Why a run is no evidence for any comparison (see the module documentation).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Exclusion {
    StackStop,
    LoadStackStop,
    ContradictedClaim,
    ImplementationChosenHook,
    ShortCircuitReading,
    AllowanceRefusal,
    EqualsCondition,
    /// The run read a value the definition leaves open (k-rust's `implementationChosenValues`;
    /// re-pin adoption A-1).
    ImplementationChosenValue,
    /// The run or its load left an application unevaluated as an unsupported hook (k-rust's
    /// `unsupportedHooks`; re-pin adoption A-1).
    UnsupportedHook,
    /// The run went on past a step of a selected stop rule that had another successor (k-rust's
    /// `passedStops`, [`RunFacts::passed_stops`], which names the rule and the depth; CF-21).
    PassedStop,
    /// The run's watch refused it at a sentence of the text that k-rust does not decide (k-rust
    /// `UndecidedText`), with the refusal's ticket: no final state is established, so the run is
    /// no evidence, but the backend did not fail. A refusal met only at ends that carry an open
    /// deferred-definedness atom is [`Self::ShortCircuitReading`] instead.
    UndecidedText {
        ticket: &'static str,
    },
}

impl Exclusion {
    /// The report name, which is also the reason a run document gives.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::StackStop => "stack-stop",
            Self::LoadStackStop => "load-stack-stop",
            Self::ContradictedClaim => "contradicted-claim",
            Self::ImplementationChosenHook => "implementation-chosen-hook",
            Self::ShortCircuitReading => "short-circuit-reading",
            Self::AllowanceRefusal => "allowance-refusal",
            Self::EqualsCondition => "equals-condition",
            Self::ImplementationChosenValue => "implementation-chosen-value",
            Self::UnsupportedHook => "unsupported-hook",
            Self::PassedStop => "passed-stop",
            Self::UndecidedText { .. } => "undecided-text",
        }
    }
}

/// How a run stands toward the values its definition leaves open (kink `trust.md`, "What a
/// determinacy kill trusts"; [`DefinitionExclusions::determinacy`]).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Determinacy {
    /// Not read: the run timed out, failed, or has an exclusion besides an open value, so it is
    /// no evidence of whether the definition reaches one. The value of a run nothing judged.
    #[default]
    Unread,
    /// The run read no value the definition leaves open: no entry on its
    /// `implementationChosenValues` list and no open-point leaf, and nothing else excludes it.
    Decided,
    /// The run reached a value the definition leaves open, and nothing else excludes it.
    Open,
}

/// [`Determinacy`] from a run's exclusions `exclusions` ([`DefinitionExclusions::exclusions_of`]),
/// its initial state's `state_exclusion`, and whether a leaf of it stopped at an open point
/// (`open`).
#[must_use]
pub fn determinacy_of(
    exclusions: &[Exclusion],
    state_exclusion: Option<Exclusion>,
    open: bool,
) -> Determinacy {
    let other = exclusions
        .iter()
        .chain(&state_exclusion)
        .any(|exclusion| *exclusion != Exclusion::ImplementationChosenValue);
    if other {
        Determinacy::Unread
    } else if open || !exclusions.is_empty() || state_exclusion.is_some() {
        Determinacy::Open
    } else {
        Determinacy::Decided
    }
}

/// A sentence of a definition (its own, or a rewrite rule whatever its source) that references a
/// symbol with a hook the census reads ([`census_hook`]).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct HookReference {
    /// The KORE module of the sentence.
    pub module: String,
    /// The sentence's `UNIQUE_ID`, label or source position, as far as it has one.
    pub sentence: String,
    pub symbol: String,
    pub hook: String,
}

/// A sentence of a definition as the cause of an exclusion names it: where it was written and
/// what it compiled to.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SentenceLink {
    /// The name the lists of [`DefinitionExclusions`] give the sentence: its `UNIQUE_ID`, else
    /// its label, else its source and location, else `<unnamed>`.
    pub name: String,
    /// The KORE module that holds the sentence.
    pub module: String,
    /// Its `label` attribute (`MODULE.label`), if it has one.
    pub label: Option<String>,
    /// The path its `Source` attribute names, if it has one.
    pub source: Option<String>,
    /// The span its `Location` attribute names, if it has one in kompile's
    /// `Location(start_line,start_column,end_line,end_column)` form.
    pub location: Option<Location>,
    /// Its compiled id, the `UNIQUE_ID` attribute, if it has one.
    pub id: Option<String>,
}

/// A symbol as the cause of an exclusion names it: its compiled id and its declaration.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SymbolLink {
    /// The compiled id, the KORE symbol name (`Lbldecode`, `Lbl'Unds'andThenBool'Unds'`).
    pub id: String,
    /// The KORE module that holds the symbol's declaration, which need not be the K module whose
    /// production declares it; `None` when no module of the definition declares it.
    pub module: Option<String>,
    /// The K label of its declaration (the `klabel` attribute), if it has one.
    pub label: Option<String>,
    /// The hook of its declaration (`BOOL.andThen`), if it has one.
    pub hook: Option<String>,
    /// The path the `Source` attribute of its declaration names, if it has one.
    pub source: Option<String>,
    /// The span the `Location` attribute of its declaration names, if it has one.
    pub location: Option<Location>,
}

/// A short-circuit operator over an operand a backend may skip that may be undefined: the last
/// link of a cause chain, or the link before the function that its `term` applies.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct OperatorLink {
    /// The operator (`andThenBool`, `orElseBool`, `andBool`, `orBool`, `impliesBool`, `#if`).
    pub operator: SymbolLink,
    /// The argument position of the operand.
    pub position: usize,
    /// The operand a backend may skip, as the sentence of the previous link holds it.
    pub operand: Pattern,
    /// An application in the operand that may be undefined and that no operand evaluated
    /// whenever this one is skipped evaluates: where it is undefined and the operand skipped,
    /// k-rust's reading is undefined and a short-circuiting one is not.
    pub term: Pattern,
    /// The head symbol of [`Self::term`]: a partial function whose application owes something
    /// under the definition's ceil theory, or a function that depends on the reading, which the
    /// next link of the chain then names.
    pub term_symbol: SymbolLink,
}

/// A link of a short-circuit cause chain ([`ShortCircuitCause::links`]).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CauseLink {
    /// The previous link applies `function`, which depends on the reading as `dependence` says
    /// through its equation `equation`, at `part` of it.
    Function {
        function: SymbolLink,
        dependence: ReadingDependence,
        equation: SentenceLink,
        part: CausePart,
    },
    /// The previous link applies a short-circuit operator over an operand that may be undefined.
    Operator(OperatorLink),
}

/// Why a rewrite rule excludes the definition through the short-circuit reading: the rule, where
/// in it the dependence shows, and the chain from there to a short-circuit operator over an
/// operand that may be undefined.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ShortCircuitCause {
    /// The rule excluded.
    pub rule: SentenceLink,
    /// How it depends on the reading.
    pub effect: ShortCircuitEffect,
    /// Where in the rule the first link sits.
    pub part: CausePart,
    /// From the rule to the operator, in order: each function applied, with the equation through
    /// which it depends on the reading, and each operator whose possibly undefined term applies
    /// the next function; the last link is an operator whose term depends on no function's
    /// reading (a partial application that owes something under the ceil theory). A function's
    /// link names the first equation found to make it depend on the reading, in the order of
    /// the analysis's fixed point, so every chain is finite and names only functions that
    /// depended on the reading before the function that applies them.
    pub links: Vec<CauseLink>,
}

impl ShortCircuitCause {
    /// Each function of the chain, with the equation through which it depends on the reading.
    pub fn functions(&self) -> impl Iterator<Item = (&SymbolLink, &SentenceLink)> {
        self.links.iter().filter_map(|link| match link {
            CauseLink::Function {
                function, equation, ..
            } => Some((function, equation)),
            CauseLink::Operator(_) => None,
        })
    }

    /// The chain's last operator: the short-circuit operator over an operand that may be
    /// undefined at which the dependence originates.
    #[must_use]
    pub fn operator(&self) -> Option<&OperatorLink> {
        self.links.iter().rev().find_map(|link| match link {
            CauseLink::Operator(operator) => Some(operator),
            CauseLink::Function { .. } => None,
        })
    }
}

/// What a loaded definition contributes to the exclusions of every run on it. Built once per
/// backend, from the compiled KORE the backend loaded and that backend's selected definition.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DefinitionExclusions {
    /// `discharge_counts().stack_stops + value_claims().counts().condition_stack_stops` of the
    /// default module's load (the only module kink's requests name).
    pub load_stack_stops: usize,
    /// The sentences that reference a hook the census reads ([`census_hook`]) and the
    /// definition's own table does not serve ([`provided_hook`]): the definition's own, and every
    /// rewrite rule whatever its source.
    pub implementation_chosen: Vec<HookReference>,
    /// The axioms rooted at a collection role symbol: the executable equations the load reports
    /// as `IndexedAt(Map | List | Set)` and the `simplification` or `symbolic` axioms it does not
    /// report (k-rust `collection_leaf_contract.rs`), each as its id, label or position.
    pub role_rooted_axioms: Vec<String>,
    /// The `UNIQUE_ID`s of the axioms written with `preserves-definedness`.
    pub preserves_definedness: BTreeSet<String>,
    /// The rewrite rules (each as its id, label or position) whose applicability or result
    /// depends on the short-circuit reading with no leaf to show it: a condition one of whose
    /// `\equals(C, true)` leaves, below the conjunctions at the top of `C`, applies a
    /// short-circuit operator over an operand that may be undefined, or that applies a function
    /// whose value depends on the reading; or a right-hand side that applies a function whose
    /// own condition does ([`Exclusion::ShortCircuitReading`]).
    pub short_circuit_conditions: Vec<String>,
    /// The `UNIQUE_ID`s of the rewrite rules whose right-hand side applies a short-circuit
    /// operator over an operand that may be undefined, directly or through a function whose
    /// equation does: a `Trivial` leaf of one is no evidence ([`Exclusion::ShortCircuitReading`]).
    pub short_circuit_rules: BTreeSet<String>,
    /// The same rewrite rules, each as its id, label or position: any one excludes the whole
    /// definition (re-pin R0c-fix-2, R0c-fix-1 review major). An undefined candidate beside a
    /// defined same-priority sibling leaves no leaf (k-rust drops it and keeps the sibling's
    /// successor), so the leaf check alone cannot see every step that depends on the reading.
    pub short_circuit_results: Vec<String>,
    /// The function symbols whose value depends on the short-circuit reading (an equation's
    /// condition or right-hand side does, directly or through another such symbol): a test's
    /// initial state that applies one is no evidence.
    pub short_circuit_symbols: BTreeSet<String>,
    /// The cause of each rule of [`Self::short_circuit_conditions`] (as
    /// [`ShortCircuitEffect::Applicability`]) and of [`Self::short_circuit_results`] (as
    /// [`ShortCircuitEffect::Result`]): one per rule and effect.
    pub short_circuit_causes: Vec<ShortCircuitCause>,
    /// The `UNIQUE_ID`s of the loaded rewrite rules whose right-hand side binds an existential
    /// variable: a step of one from a ground state reaches a state with a free variable, so a run
    /// of this definition is ground only if none is (the per-rule clearance of
    /// [`Self::counting_short_circuit_readings`]).
    pub existential_rules: BTreeSet<String>,
    /// The rewrite rules and equations (each as its id, label or position) whose condition holds
    /// an `\equals` between two terms, a K `{ A #Equals B }`, other than the Bool reading
    /// `\equals(C, true)` of a K condition ([`Exclusion::EqualsCondition`]).
    pub equals_conditions: Vec<String>,
    /// The sentence each name in the lists above stands for, by that name (the first sentence of
    /// the definition that has it, for a name two sentences share): the census references'
    /// sentences, the role-rooted axioms and the short-circuit and `\equals` conditions' rules.
    pub sentences: std::collections::BTreeMap<String, SentenceLink>,
}

/// A compiled side loaded for one module on this thread, with the exclusions read from it
/// ([`DefinitionExclusions::load_validated`]).
pub struct ValidatedLoad {
    /// The side's exclusions, as [`DefinitionExclusions::of_validated`] gives them.
    pub exclusions: DefinitionExclusions,
    /// The backend loaded from the side's compiled KORE for the module (`Backend::from_definition`
    /// with default options), whose selected definition the exclusions were read from.
    pub backend: k_rust::backend::Backend,
    /// The side's compiled KORE, parsed.
    pub kore: Definition,
}

impl DefinitionExclusions {
    /// The exclusions of `kore`, loaded as `definition` (the definition the backend selected for
    /// the default module, after the load). Only the definition's own sentences count for the
    /// implementation-chosen census (see `authored`): not the prelude's, whose `Source` starts
    /// with one of `builtin_prefixes` (k-rust `CompileOptions::builtin_source_prefixes`), and not
    /// kompile's derived axioms. Every axiom counts for the role-rooted scan.
    #[must_use]
    pub fn of(
        kore: &Definition,
        definition: &BackendDefinition,
        builtin_prefixes: &[String],
    ) -> Self {
        let load_stack_stops = Self::load_stack_stops(definition);
        let hooked = definition
            .symbols()
            .values()
            .filter_map(|symbol| {
                let hook = symbol.attributes.hook.as_deref()?;
                (census_hook(hook) && !provided_hook(definition, hook))
                    .then(|| (symbol.name.to_string(), hook.to_owned()))
            })
            .collect::<std::collections::BTreeMap<_, _>>();
        let roles = definition
            .symbols()
            .values()
            .filter_map(|symbol| symbol.attributes.collection.as_ref())
            .flat_map(|metadata| {
                let symbols = match metadata {
                    CollectionMetadata::Map(map) => &map.symbols,
                    CollectionMetadata::List(list) | CollectionMetadata::Set(list) => &list.symbols,
                };
                [
                    symbols.unit.to_string(),
                    symbols.element.to_string(),
                    symbols.concat.to_string(),
                ]
            })
            .collect::<BTreeSet<_>>();
        let mut implementation_chosen = BTreeSet::new();
        let mut role_rooted_axioms = BTreeSet::new();
        let mut preserves_definedness = BTreeSet::new();
        for module in &kore.modules {
            for sentence in &module.sentences {
                let (attributes, patterns, declared) = match sentence {
                    Sentence::Axiom {
                        pattern,
                        attributes,
                        ..
                    }
                    | Sentence::Claim {
                        pattern,
                        attributes,
                        ..
                    } => (attributes, vec![&**pattern], None),
                    Sentence::AliasDeclaration {
                        left,
                        right,
                        attributes,
                        ..
                    } => (attributes, vec![&**left, &**right], None),
                    Sentence::SymbolDeclaration {
                        symbol, attributes, ..
                    } => (attributes, Vec::new(), Some(symbol.name.as_str())),
                    Sentence::Import { .. } | Sentence::SortDeclaration { .. } => continue,
                };
                if let Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } = sentence
                {
                    if attributes.has(KoreAttribute::PreservesDefinedness)
                        && let Some(id) = string_attribute(attributes, KoreAttribute::UniqueId)
                    {
                        preserves_definedness.insert(id.to_owned());
                    }
                    if (attributes.has(KoreAttribute::Simplification)
                        || attributes.has(KoreAttribute::Symbolic))
                        && axiom_head(pattern).is_some_and(|head| roles.contains(head))
                    {
                        role_rooted_axioms.insert(sentence_name(attributes));
                    }
                }
                // A rewrite rule counts whatever its source says: the prelude's stream rules are
                // copied into a definition with stream cells and keep their prelude source (their
                // hooks, `#getc` and `#write` on the run list and `Float2String` k-rust's class
                // `float-spelling`, no longer count; a census hook in such a rule would).
                if !authored(attributes, builtin_prefixes) && !is_rewrite_axiom(sentence) {
                    continue;
                }
                let mut referenced = BTreeSet::new();
                if let Some(name) = declared {
                    referenced.insert(name.to_owned());
                }
                for pattern in patterns {
                    walk::for_each_post_order(pattern, |node| {
                        if let Pattern::Application { symbol, .. } = node
                            && hooked.contains_key(symbol.name.as_str())
                        {
                            referenced.insert(symbol.name.clone());
                        }
                    });
                }
                for symbol in referenced {
                    if let Some(hook) = hooked.get(&symbol) {
                        implementation_chosen.insert(HookReference {
                            module: module.name.clone(),
                            sentence: sentence_name(attributes),
                            symbol,
                            hook: hook.clone(),
                        });
                    }
                }
            }
        }
        for violation in definition.value_claims().violations() {
            if let ViolationKind::IndexedAt(TermIndex::Map | TermIndex::List | TermIndex::Set) =
                &violation.kind
            {
                role_rooted_axioms.insert(violation.rule.as_ref().map_or_else(
                    || "an unnamed equation".to_owned(),
                    |rule| rule.attributes.unique_id.clone(),
                ));
            }
        }
        let existential_rules = definition
            .rewrite_theory()
            .values()
            .flat_map(|priorities| priorities.values())
            .flatten()
            .filter(|rule| !rule.rule.existentials.is_empty())
            .map(|rule| rule.rule.attributes.unique_id.clone())
            .collect();
        let mut short_circuit = ShortCircuitAnalysis::of(definition);
        short_circuit.close_over(kore);
        let declarations = SymbolDeclarations::of(kore);
        let mut short_circuit_conditions = BTreeSet::new();
        let mut short_circuit_rules = BTreeSet::new();
        let mut short_circuit_results = BTreeSet::new();
        let mut short_circuit_causes = BTreeSet::new();
        let mut equals_conditions = BTreeSet::new();
        for module in &kore.modules {
            for sentence in &module.sentences {
                if let Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } = sentence
                    && holds_condition_equality(pattern)
                {
                    equals_conditions.insert(sentence_name(attributes));
                }
            }
        }
        for reading in short_circuit.rule_readings(kore) {
            let Some((module, Sentence::Axiom { attributes, .. })) = reading.rule.resolve(kore)
            else {
                continue;
            };
            if let Some((part, witness)) = reading.applicability {
                short_circuit_conditions.insert(sentence_name(attributes));
                short_circuit_causes.insert(ShortCircuitCause {
                    rule: sentence_link(&module.name, attributes),
                    effect: ShortCircuitEffect::Applicability,
                    part,
                    links: links(&short_circuit, kore, &witness, &declarations),
                });
            }
            if let Some(witness) = reading.result {
                short_circuit_results.insert(sentence_name(attributes));
                if let Some(id) = string_attribute(attributes, KoreAttribute::UniqueId) {
                    short_circuit_rules.insert(id.to_owned());
                }
                short_circuit_causes.insert(ShortCircuitCause {
                    rule: sentence_link(&module.name, attributes),
                    effect: ShortCircuitEffect::Result,
                    part: CausePart::RightSide,
                    links: links(&short_circuit, kore, &witness, &declarations),
                });
            }
        }
        let named = implementation_chosen
            .iter()
            .map(|reference| &reference.sentence)
            .chain(&role_rooted_axioms)
            .chain(&short_circuit_conditions)
            .chain(&short_circuit_results)
            .chain(&equals_conditions)
            .collect::<BTreeSet<_>>();
        let mut sentences = std::collections::BTreeMap::new();
        for module in &kore.modules {
            for sentence in &module.sentences {
                let Some(attributes) = sentence_attributes(sentence) else {
                    continue;
                };
                let name = sentence_name(attributes);
                if named.contains(&name) && !sentences.contains_key(&name) {
                    sentences.insert(name, sentence_link(&module.name, attributes));
                }
            }
        }
        Self {
            load_stack_stops,
            implementation_chosen: implementation_chosen.into_iter().collect(),
            role_rooted_axioms: role_rooted_axioms.into_iter().collect(),
            preserves_definedness,
            short_circuit_conditions: short_circuit_conditions.into_iter().collect(),
            short_circuit_rules,
            short_circuit_results: short_circuit_results.into_iter().collect(),
            short_circuit_symbols: short_circuit
                .undefined()
                .union(short_circuit.valued())
                .cloned()
                .collect(),
            short_circuit_causes: short_circuit_causes.into_iter().collect(),
            existential_rules,
            equals_conditions: equals_conditions.into_iter().collect(),
            sentences,
        }
    }

    /// The stack stops the load of `definition` met, as [`Self::of`] records them (its field
    /// `load_stack_stops`): `discharge_counts().stack_stops +
    /// value_claims().counts().condition_stack_stops`. The stack the load's simplifier may use
    /// depends on the loading thread and on what other threads hold, so the loaded definition is
    /// a function of its KORE text (with the module, the hook table and the solver options given)
    /// only where this is zero (k-rust `DischargeCounts::stack_stops`,
    /// `CheckCounts::condition_stack_stops`).
    #[must_use]
    pub fn load_stack_stops(definition: &BackendDefinition) -> usize {
        definition.discharge_counts().stack_stops
            + definition.value_claims().counts().condition_stack_stops
    }

    /// The exclusions of a compiled side loaded for `module` (its encoded KORE name) on this
    /// thread, as kink-campaign's runner computes them for a side it prepares, under kink's
    /// solver options ([`crate::BACKEND_OPTIONS`]).
    pub fn of_validated(side: &crate::ValidatedDefinition, module: &str) -> Result<Self, String> {
        Self::load_validated(side, module, crate::BACKEND_OPTIONS).map(|load| load.exclusions)
    }

    /// [`Self::of_validated`] under the solver options `solver`, keeping the backend and the
    /// parsed KORE the exclusions were read from ([`ValidatedLoad`]), for a client that judges
    /// further runs of the side on that load (kink-flow's in-campaign witness filter, fz26
    /// FZ-COMPARABLE-B). The backend asks Z3 with `solver`, so a client gives it the options of
    /// the runs it judges: the judgement then has their solver budget, and no clock. The
    /// exclusions are those [`Self::of_validated`] gives.
    pub fn load_validated(
        side: &crate::ValidatedDefinition,
        module: &str,
        solver: k_rust::backend::BackendOptions,
    ) -> Result<ValidatedLoad, String> {
        let kore = k_rust::kore::parser::parse_definition(&side.artifacts().definition_kore)
            .map_err(|error| error.to_string())?;
        let mut backend = side
            .backend(kore.clone(), module, solver)
            .map_err(|error| error.to_string())?;
        let selected = backend
            .select_definition(None)
            .map_err(|error| error.to_string())?;
        let exclusions = Self::of(
            &kore,
            &selected,
            &side.compile_options().builtin_source_prefixes,
        );
        Ok(ValidatedLoad {
            exclusions,
            backend,
            kore,
        })
    }

    /// The facts of two loads of one definition taken together, each exclusion holding when it
    /// holds on either load (re-pin R0c): the load stack stops are added, and the census
    /// references, the role-rooted axioms, the `preserves-definedness` ids, the short-circuit
    /// rules, conditions, symbols and causes and the existential rules are united, as are the
    /// sentences named (`self`'s
    /// link where both name a sentence). A run produced on one load and judged on another is judged under this (a baseline run a
    /// session reuses, kink-campaign `BaselineSession`).
    #[must_use]
    pub fn combined(&self, other: &Self) -> Self {
        fn union<T: Clone + Ord>(left: &[T], right: &[T]) -> Vec<T> {
            left.iter()
                .chain(right)
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        }
        Self {
            load_stack_stops: self.load_stack_stops.saturating_add(other.load_stack_stops),
            implementation_chosen: union(&self.implementation_chosen, &other.implementation_chosen),
            role_rooted_axioms: union(&self.role_rooted_axioms, &other.role_rooted_axioms),
            preserves_definedness: self
                .preserves_definedness
                .union(&other.preserves_definedness)
                .cloned()
                .collect(),
            short_circuit_conditions: union(
                &self.short_circuit_conditions,
                &other.short_circuit_conditions,
            ),
            short_circuit_rules: self
                .short_circuit_rules
                .union(&other.short_circuit_rules)
                .cloned()
                .collect(),
            short_circuit_results: union(&self.short_circuit_results, &other.short_circuit_results),
            short_circuit_symbols: self
                .short_circuit_symbols
                .union(&other.short_circuit_symbols)
                .cloned()
                .collect(),
            short_circuit_causes: union(&self.short_circuit_causes, &other.short_circuit_causes),
            existential_rules: self
                .existential_rules
                .union(&other.existential_rules)
                .cloned()
                .collect(),
            equals_conditions: union(&self.equals_conditions, &other.equals_conditions),
            sentences: other
                .sentences
                .iter()
                .chain(&self.sentences)
                .map(|(name, link)| (name.clone(), link.clone()))
                .collect(),
        }
    }

    /// The exclusion every run on this definition has, whatever its lists, if any: a load stack
    /// stop first, then an implementation-chosen hook, then a condition that equates two terms.
    /// Since CF-03 the short-circuit reading is none: a run of a flagged definition is judged by
    /// its own list ([`Self::run_exclusion`]); a route that judges without the list reads
    /// [`Self::static_exclusion`].
    #[must_use]
    pub fn definition_exclusion(&self) -> Option<Exclusion> {
        if self.load_stack_stops > 0 {
            Some(Exclusion::LoadStackStop)
        } else if !self.implementation_chosen.is_empty() {
            Some(Exclusion::ImplementationChosenHook)
        } else if !self.equals_conditions.is_empty() {
            Some(Exclusion::EqualsCondition)
        } else {
            None
        }
    }

    /// The exclusion every result on this definition has for a route that judges it without
    /// k-rust's run lists, if any: [`Self::definition_exclusion`] in its order, with the
    /// short-circuit reading after an implementation-chosen hook when the analysis flags a rule
    /// ([`Self::short_circuit_flagged`]), as every run was excluded before CF-03.
    #[must_use]
    pub fn static_exclusion(&self) -> Option<Exclusion> {
        if self.load_stack_stops > 0 {
            Some(Exclusion::LoadStackStop)
        } else if !self.implementation_chosen.is_empty() {
            Some(Exclusion::ImplementationChosenHook)
        } else if self.short_circuit_flagged() {
            Some(Exclusion::ShortCircuitReading)
        } else if !self.equals_conditions.is_empty() {
            Some(Exclusion::EqualsCondition)
        } else {
            None
        }
    }

    /// Whether the short-circuit analysis flags a rewrite rule of this definition
    /// ([`Self::short_circuit_conditions`], [`Self::short_circuit_results`],
    /// [`Self::short_circuit_rules`]): only then does a run's `shortCircuitReadings` list decide
    /// anything (the module documentation's first tier).
    #[must_use]
    pub fn short_circuit_flagged(&self) -> bool {
        !self.short_circuit_conditions.is_empty()
            || !self.short_circuit_results.is_empty()
            || !self.short_circuit_rules.is_empty()
    }

    /// Exhaustive monotonicity check between `self` (baseline) and `mutant` for sound agreement
    /// pruning. Destructures every field of [`DefinitionExclusions`] so any newly added exclusion
    /// field fails to compile here until explicitly classified.
    ///
    /// Note: newly added per-rule `short_circuit_causes` and `short_circuit_rules` are checked
    /// separately by `PrunePlan::of` Step 6 (which marks those rules dirty in `dirty_sentences`),
    /// and `sentences` holds display links for reporting.
    #[must_use]
    pub fn monotone_for_prune(&self, mutant: &Self) -> bool {
        let Self {
            load_stack_stops: base_lss,
            implementation_chosen: base_ic,
            role_rooted_axioms: base_rra,
            preserves_definedness: base_pd,
            short_circuit_conditions: base_scc,
            short_circuit_rules: base_scr,
            short_circuit_results: base_scres,
            short_circuit_symbols: base_scs,
            short_circuit_causes: _,
            existential_rules: base_ex,
            equals_conditions: base_eqc,
            sentences: _,
        } = self;
        let Self {
            load_stack_stops: mut_lss,
            implementation_chosen: mut_ic,
            role_rooted_axioms: mut_rra,
            preserves_definedness: mut_pd,
            short_circuit_conditions: mut_scc,
            short_circuit_rules: mut_scr,
            short_circuit_results: mut_scres,
            short_circuit_symbols: mut_scs,
            short_circuit_causes: _,
            existential_rules: mut_ex,
            equals_conditions: mut_eqc,
            sentences: _,
        } = mutant;
        let base_flagged = !base_scc.is_empty() || !base_scres.is_empty() || !base_scr.is_empty();
        let mut_flagged = !mut_scc.is_empty() || !mut_scres.is_empty() || !mut_scr.is_empty();
        *mut_lss == 0
            && *base_lss == 0
            && mut_ic.is_empty()
            && base_ic.is_empty()
            && mut_eqc.is_empty()
            && base_eqc.is_empty()
            && (base_flagged || !mut_flagged)
            && mut_scs.is_subset(base_scs)
            && mut_rra.iter().all(|a| base_rra.contains(a))
            && mut_ex.is_subset(base_ex)
            && mut_pd.is_subset(base_pd)
    }

    /// The entries of `facts`' `shortCircuitReadings` list that count against the run on this
    /// definition (the module documentation's second tier), in the list's order: none when the
    /// analysis flags no rule ([`Self::short_circuit_flagged`]); else
    /// [`Self::state_short_circuit_readings`].
    #[must_use]
    pub fn counting_short_circuit_readings<'f>(
        &self,
        facts: &'f RunFacts,
    ) -> Vec<&'f ShortCircuitReadingOutput<Pattern>> {
        if !self.short_circuit_flagged() {
            return Vec::new();
        }
        self.state_short_circuit_readings(facts)
    }

    /// The entries of `facts`' `shortCircuitReadings` list that count against the run by the
    /// module documentation's second tier, whatever the analysis flags, in the list's order: each
    /// entry the load observed, each of no rule's work, and each of a flagged rule's work, and on
    /// a run that is not ground ([`RunFacts::ground`], or a definition with
    /// [`Self::existential_rules`]) every entry. A rule is named as k-rust names it, by its
    /// `UNIQUE_ID`, else its label; an entry under a rule named so counts when a flagged rule has
    /// that name, and every entry counts when a flagged rule has neither (k-rust then gives it a
    /// name no sentence carries). These are the entries [`Self::state_exclusion`] reads for a run
    /// whose initial state applies a reading-dependent function, and on a definition the analysis
    /// flags they are [`Self::counting_short_circuit_readings`].
    #[must_use]
    pub fn state_short_circuit_readings<'f>(
        &self,
        facts: &'f RunFacts,
    ) -> Vec<&'f ShortCircuitReadingOutput<Pattern>> {
        let ground = facts.ground && self.existential_rules.is_empty();
        let flagged = |name: &str| {
            self.short_circuit_rules.contains(name)
                || self
                    .short_circuit_conditions
                    .iter()
                    .any(|rule| rule == name)
                || self.short_circuit_results.iter().any(|rule| rule == name)
        };
        let unnamed = self
            .short_circuit_conditions
            .iter()
            .chain(&self.short_circuit_results)
            .any(|name| {
                self.sentences
                    .get(name)
                    .is_some_and(|link| link.id.is_none() && link.label.is_none())
            });
        facts
            .short_circuit_readings
            .iter()
            .flatten()
            .filter(|reading| {
                reading.observed_in == ObservedInOutput::Load
                    || !ground
                    || unnamed
                    || reading.rewrite_rule_id.as_deref().is_none_or(flagged)
            })
            .collect()
    }

    /// Whether the run whose facts are `facts` is excluded by the short-circuit reading on this
    /// definition: the analysis flags a rule ([`Self::short_circuit_flagged`]), and the run's
    /// list holds an entry that counts ([`Self::counting_short_circuit_readings`]) or the backend
    /// that recorded it lists none ([`RunFacts::short_circuit_readings`] is `None`).
    #[must_use]
    pub fn short_circuit_excludes(&self, facts: &RunFacts) -> bool {
        self.short_circuit_flagged()
            && (facts.short_circuit_readings.is_none()
                || !self.counting_short_circuit_readings(facts).is_empty())
    }

    /// Whether a collection term of this definition can be a terminal value: no axiom is rooted
    /// at a collection role symbol (KINK-05's collection denotation contract, finding C-10).
    #[must_use]
    pub fn collections_trusted(&self) -> bool {
        self.role_rooted_axioms.is_empty()
    }

    /// The exclusion of `execution`, a run on this definition, if any (see the module
    /// documentation): [`Self::exclusion_of`] its facts, its stack stops and its leaves. A
    /// timed-out run is a timeout before it is anything else, and is not asked. The run's initial
    /// state is judged on its own ([`Self::state_exclusion`]).
    #[must_use]
    pub fn run_exclusion(&self, execution: &AdaptedExecution) -> Option<Exclusion> {
        self.exclusion_of(
            execution.facts(),
            execution.stack_stops(),
            execution.leaves(),
        )
    }

    /// The exclusion of a run on this definition, or of a part of one, judged from `facts`, the
    /// run's facts ([`RunFacts`]), `stack_stops`, its count of stops for lack of native stack, and
    /// `leaves`, the leaves those facts stand beside, if any, in this order: the definition's own;
    /// a stack stop; a contradicted claim (a leaf's, [`Self::contradicts_a_claim`], or any record
    /// on the facts' list); a value the definition leaves open on the list; a short-circuit
    /// reading that counts on the list, on a definition whose analysis flags a rule
    /// ([`Self::short_circuit_excludes`]; CF-03, which replaced the leaf check
    /// [`Self::short_circuit_step`] it subsumes); an allowance refusal (on a leaf or on the list);
    /// an unsupported hook on the list (re-pin adoption A-1 added the lists); and a stop rule the
    /// run went on past, on its `passedStops` list (CF-21).
    ///
    /// One judgement for a whole run ([`Self::run_exclusion`]) and for the prefix of a run a kill
    /// at a probe's mark rests on (kink-campaign: the mark's facts with the claims known when the
    /// request ended, `crate::execution::MarkedExecution::facts_at`, the mark's stack stops, and
    /// the mark's leaf with the leaves the run had made before its point).
    #[must_use]
    pub fn exclusion_of(
        &self,
        facts: &RunFacts,
        stack_stops: usize,
        leaves: &[AdaptedLeaf],
    ) -> Option<Exclusion> {
        self.exclusions_of(facts, stack_stops, leaves)
            .first()
            .copied()
    }

    /// Every exclusion of a run on this definition, or of a part of one, in
    /// [`Self::exclusion_of`]'s order, whose first element it is: the one list both read, so the
    /// first exclusion and the set of them cannot part. The definition's own is the only one
    /// read when present, since a run on an excluded definition is no run of the definition the
    /// list could describe.
    #[must_use]
    pub fn exclusions_of(
        &self,
        facts: &RunFacts,
        stack_stops: usize,
        leaves: &[AdaptedLeaf],
    ) -> Vec<Exclusion> {
        if let Some(exclusion) = self.definition_exclusion() {
            return vec![exclusion];
        }
        let mut exclusions = Vec::new();
        if stack_stops > 0 {
            exclusions.push(Exclusion::StackStop);
        }
        if self.contradiction_on_leaves(leaves)
            || crate::execution::contradicts_a_claim(&facts.contradicted_claims)
        {
            exclusions.push(Exclusion::ContradictedClaim);
        }
        if !facts.implementation_chosen_values.is_empty() {
            exclusions.push(Exclusion::ImplementationChosenValue);
        }
        if self.short_circuit_excludes(facts) {
            exclusions.push(Exclusion::ShortCircuitReading);
        }
        if leaves.iter().any(allowance_refusal) || !facts.allowance_refusals.is_empty() {
            exclusions.push(Exclusion::AllowanceRefusal);
        }
        if !facts.unsupported_hooks.is_empty() {
            exclusions.push(Exclusion::UnsupportedHook);
        }
        if !facts.passed_stops.is_empty() {
            exclusions.push(Exclusion::PassedStop);
        }
        exclusions
    }

    /// How `execution`, a run on this definition whose initial state's exclusion is
    /// `state_exclusion` ([`Self::state_exclusion`]), stands toward the values the definition
    /// leaves open ([`Determinacy`]): [`Determinacy::Open`] where the run is ground and its only
    /// obstacles to judgement are reads of such values (an entry of its `implementationChosenValues` list, an
    /// open-point leaf, `crate::bridge::open_point_leaf`, which is also the shape of a leaf whose
    /// path took a reading that is not decided, `crate::execution::AdaptedLeaf::of`), at least
    /// one of them; [`Determinacy::Decided`] where it has no obstacle of either kind; and
    /// [`Determinacy::Unread`] where it has another exclusion (every exclusion of
    /// [`Self::exclusions_of`] but the open value, the state's included) or timed out.
    ///
    /// Every other exclusion puts the run outside k-rust's determinism promise (a stack stop, a
    /// load's, an allowance refusal, the clock) or makes it no run of a consistent theory or of
    /// the system its stop states (a contradicted claim, a short-circuit reading, an unsupported
    /// hook, a passed stop), so a run with one says nothing about what every model computes, an
    /// open read included. A bound of polls or of work is a function of the request, so it
    /// leaves a run inside the promise; whether the run is complete is the caller's to read from
    /// its sides.
    #[must_use]
    pub fn determinacy(
        &self,
        execution: &AdaptedExecution,
        state_exclusion: Option<Exclusion>,
    ) -> Determinacy {
        if execution.timed_out() {
            return Determinacy::Unread;
        }
        let exclusions = self.exclusions_of(
            execution.facts(),
            execution.stack_stops(),
            execution.leaves(),
        );
        let open = execution
            .leaves()
            .iter()
            .any(crate::bridge::open_point_leaf);
        match determinacy_of(&exclusions, state_exclusion, open) {
            // A read on a run with free variables can be on a path whose condition no instance
            // meets (a leaf's feasibility kink may leave undecided), so only a ground run, on a
            // definition with no rule that introduces a variable, shows the read reached.
            Determinacy::Open
                if !(execution.facts().ground && self.existential_rules.is_empty()) =>
            {
                Determinacy::Unread
            }
            determinacy => determinacy,
        }
    }

    /// Whether a leaf of `execution` contradicts a trusted claim by decision 2's leaf rule
    /// ([`Self::contradicts_a_claim`]), the run's list not counted: the only contradiction for
    /// which kink-campaign's admission keeps a baseline and makes just its test unknown (re-pin
    /// R0c-fix-1). A record on the list alone (re-pin adoption A-1) refuses a baseline as any
    /// other exclusion does. Before A-1 such a run either was complete and compared, or had a leaf
    /// carrying the record, which made its side unknown and refused the baseline; so reading the
    /// list moves a baseline only toward a refusal, never out of one.
    #[must_use]
    pub fn contradiction_on_a_leaf(&self, execution: &AdaptedExecution) -> bool {
        self.contradiction_on_leaves(execution.leaves())
    }

    /// Whether one of `leaves` contradicts a trusted claim ([`Self::contradicts_a_claim`]).
    #[must_use]
    pub fn contradiction_on_leaves(&self, leaves: &[AdaptedLeaf]) -> bool {
        leaves.iter().any(|leaf| self.contradicts_a_claim(leaf))
    }

    /// Whether `leaf` is an undefined step that falsifies a trusted claim: k-rust names a
    /// contradicted `total` claim, or the leaf is `Trivial` and its rule carries
    /// `preserves-definedness`.
    #[must_use]
    pub fn contradicts_a_claim(&self, leaf: &AdaptedLeaf) -> bool {
        leaf.contradicted_total.is_some()
            || (leaf.halt == HaltClass::Trivial
                && leaf.undefined_rule.as_ref().is_some_and(|rule| {
                    self.undefined_step_exclusions(&rule.id)
                        .contains(&Exclusion::ContradictedClaim)
                }))
    }

    /// The exclusions an undefined step (a `Trivial` leaf) of the rule with unique id `rule_id`
    /// gives a result on this definition judged without k-rust's run lists, in
    /// [`Self::run_exclusion`]'s order: a contradicted claim when the rule carries
    /// `preserves-definedness`, then the short-circuit reading when its result depends on it. The
    /// one reading of an undefined step's rule, shared by [`Self::contradicts_a_claim`],
    /// [`Self::short_circuit_step`] and clients that judge a leaf known by its rule id
    /// (kink-flow's witness filter, fz26 FZ-COMPARABLE-B). A run is judged by its list instead
    /// for the short-circuit reading (CF-03), so [`Self::run_exclusion`] reads only the
    /// contradicted claim here.
    #[must_use]
    pub fn undefined_step_exclusions(&self, rule_id: &str) -> Vec<Exclusion> {
        let mut exclusions = Vec::new();
        if self.preserves_definedness.contains(rule_id) {
            exclusions.push(Exclusion::ContradictedClaim);
        }
        if self.short_circuit_rules.contains(rule_id) {
            exclusions.push(Exclusion::ShortCircuitReading);
        }
        exclusions
    }

    /// Whether `leaf` is an undefined step of a rewrite rule whose right-hand side applies a
    /// short-circuit operator over an operand that may be undefined (directly or through a
    /// function): k-rust reads the step as undefined, a short-circuiting backend may not. For a
    /// route that judges a leaf without k-rust's run lists; a run is judged by its list
    /// ([`Self::short_circuit_excludes`]), on which such a step's skipped undefined operand is an
    /// entry of the step's rule.
    #[must_use]
    pub fn short_circuit_step(&self, leaf: &AdaptedLeaf) -> bool {
        leaf.halt == HaltClass::Trivial
            && leaf.undefined_rule.as_ref().is_some_and(|rule| {
                self.undefined_step_exclusions(&rule.id)
                    .contains(&Exclusion::ShortCircuitReading)
            })
    }

    /// The exclusion of `state`, the initial state of a run on `definition` (the definition these
    /// facts were read from) whose facts are `facts`, judged with its lists as
    /// [`Self::run_exclusion`] judges the run, if any: `state` applies an implementation-chosen
    /// hook ([`state_references_implementation_chosen`]), or it applies a function or operator
    /// whose value depends on the short-circuit reading
    /// ([`Self::state_depends_on_short_circuit`]) and the run's list holds an entry that counts
    /// against it ([`Self::state_short_circuit_readings`]) or the backend that recorded the run
    /// lists none ([`RunFacts::short_circuit_readings`] is `None`).
    ///
    /// The initial state's normalization is work of no rule inside the run, so each place where
    /// it used the strict definedness of a skipped operand and did not find it defined is an entry
    /// of no rule on the run's list, which counts. With no counting entry, every term the
    /// normalization evaluated has the same value under a reading that skips the operand after a
    /// deciding one, so the run starts from the same state in both readings; from there, an
    /// unflagged rule's work is the same in both readings by the analysis, and every other place
    /// where they could part is an entry that counts. So such a run is the same run in both
    /// readings, whatever else the analysis flags, and is judged. Where the state applies no such
    /// function, its normalization is the same in both readings by the analysis, and the list is
    /// not read for it. The rule is the same on every definition, so a rule the analysis flags
    /// elsewhere never makes a state judgeable that is not, nor the reverse.
    #[must_use]
    pub fn state_exclusion(
        &self,
        definition: &BackendDefinition,
        state: &Pattern,
        facts: &RunFacts,
    ) -> Option<Exclusion> {
        self.state_exclusion_memoized(definition, state, facts, &mut CeilMemo::default())
    }

    /// [`Self::state_exclusion`] with the ceil-theory judgements of `memo`, which must have been
    /// filled only on `definition`; the judgements it makes are added to `memo`. A caller that
    /// judges many states on one definition keeps one memo for it, so each application is
    /// internalized and its ceil simplified once. The state is analysed only when the run's list
    /// leaves the question open.
    #[must_use]
    pub fn state_exclusion_memoized(
        &self,
        definition: &BackendDefinition,
        state: &Pattern,
        facts: &RunFacts,
        memo: &mut CeilMemo,
    ) -> Option<Exclusion> {
        state_references_implementation_chosen(definition, state)
            .then_some(Exclusion::ImplementationChosenHook)
            .or_else(|| {
                let listed = facts.short_circuit_readings.is_some();
                ((!listed || !self.state_short_circuit_readings(facts).is_empty())
                    && self.state_depends_on_short_circuit_memoized(definition, state, memo))
                .then_some(Exclusion::ShortCircuitReading)
            })
    }

    /// The exclusion of `state`, a test's initial state on `definition`, for a route that judges
    /// its result without k-rust's run lists (kink-flow's fuzz witness filter), if any: it applies
    /// an implementation-chosen hook, or a function or operator whose value depends on the
    /// short-circuit reading, whatever the analysis flags.
    #[must_use]
    pub fn static_state_exclusion(
        &self,
        definition: &BackendDefinition,
        state: &Pattern,
    ) -> Option<Exclusion> {
        self.static_state_exclusion_memoized(definition, state, &mut CeilMemo::default())
    }

    /// [`Self::static_state_exclusion`] with the ceil-theory judgements of `memo`, as
    /// [`Self::state_exclusion_memoized`] keeps them.
    #[must_use]
    pub fn static_state_exclusion_memoized(
        &self,
        definition: &BackendDefinition,
        state: &Pattern,
        memo: &mut CeilMemo,
    ) -> Option<Exclusion> {
        state_references_implementation_chosen(definition, state)
            .then_some(Exclusion::ImplementationChosenHook)
            .or_else(|| {
                self.state_depends_on_short_circuit_memoized(definition, state, memo)
                    .then_some(Exclusion::ShortCircuitReading)
            })
    }

    /// Whether `state`, a test's initial state on `definition` (the definition these facts were
    /// read from), applies a function whose value depends on the short-circuit reading, or a
    /// short-circuit operator over an operand that may be undefined.
    #[must_use]
    pub fn state_depends_on_short_circuit(
        &self,
        definition: &BackendDefinition,
        state: &Pattern,
    ) -> bool {
        self.state_depends_on_short_circuit_memoized(definition, state, &mut CeilMemo::default())
    }

    /// [`Self::state_depends_on_short_circuit`] with the ceil-theory judgements of `memo`
    /// ([`Self::state_exclusion_memoized`]).
    #[must_use]
    pub fn state_depends_on_short_circuit_memoized(
        &self,
        definition: &BackendDefinition,
        state: &Pattern,
        memo: &mut CeilMemo,
    ) -> bool {
        let mut reading = ShortCircuitAnalysis::of(definition).with_memo(std::mem::take(memo));
        reading.assume_undefined(self.short_circuit_symbols.clone());
        let depends = reading.applies(state, &self.short_circuit_symbols) || reading.direct(state);
        *memo = reading.into_memo();
        depends
    }
}

/// The symbol declarations of a KORE definition, by symbol name, with their modules.
struct SymbolDeclarations<'k>(std::collections::BTreeMap<&'k str, (&'k str, &'k Attributes)>);

impl<'k> SymbolDeclarations<'k> {
    fn of(kore: &'k Definition) -> Self {
        let mut declarations = std::collections::BTreeMap::new();
        for module in &kore.modules {
            for sentence in &module.sentences {
                if let Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } = sentence
                {
                    declarations
                        .entry(symbol.name.as_str())
                        .or_insert((module.name.as_str(), attributes));
                }
            }
        }
        Self(declarations)
    }

    /// The link of the symbol named `id`.
    fn link(&self, id: &str) -> SymbolLink {
        let declaration = self.0.get(id);
        let attribute = |key| {
            declaration
                .and_then(|(_, attributes)| string_attribute(attributes, key))
                .map(str::to_owned)
        };
        SymbolLink {
            id: id.to_owned(),
            module: declaration.map(|(module, _)| (*module).to_owned()),
            label: attribute(KoreAttribute::Klabel),
            hook: attribute(KoreAttribute::Hook),
            source: attribute(KoreAttribute::Source).map(|source| source_path(&source)),
            location: attribute(KoreAttribute::Location)
                .and_then(|location| parse_location(&location)),
        }
    }
}

/// The cause chain from `witness` ([`ShortCircuitCause::links`]): its operator, or the
/// function it applies, then the reasons of `analysis` (closed over `kore`) from there. A function
/// is followed once, so the chain is finite whatever the reasons hold.
fn links(
    analysis: &ShortCircuitAnalysis<'_>,
    kore: &Definition,
    witness: &Witness,
    declarations: &SymbolDeclarations<'_>,
) -> Vec<CauseLink> {
    let mut links = Vec::new();
    let mut followed = BTreeSet::new();
    let mut witness = witness;
    loop {
        if let Witness::Operator {
            operator,
            position,
            operand,
            term,
            ..
        } = witness
        {
            let head = match term {
                Pattern::Application { symbol, .. } => symbol.name.as_str(),
                _ => "",
            };
            links.push(CauseLink::Operator(OperatorLink {
                operator: declarations.link(operator),
                position: *position,
                operand: operand.clone(),
                term: term.clone(),
                term_symbol: declarations.link(head),
            }));
        }
        let Some((next, reason)) = analysis.next_reason(witness) else {
            break;
        };
        if !followed.insert(next.clone()) {
            break;
        }
        let equation = match reason.equation.resolve(kore) {
            Some((module, sentence)) => sentence_attributes(sentence).map_or_else(
                || sentence_link(&module.name, &Attributes::default()),
                |attributes| sentence_link(&module.name, attributes),
            ),
            None => sentence_link("", &Attributes::default()),
        };
        links.push(CauseLink::Function {
            function: declarations.link(&next.0),
            dependence: next.1,
            equation,
            part: reason.part.clone(),
        });
        witness = &reason.witness;
    }
    links
}

/// The attributes of `sentence`, for every kind that carries a position or an id.
fn sentence_attributes(sentence: &Sentence) -> Option<&Attributes> {
    match sentence {
        Sentence::Axiom { attributes, .. }
        | Sentence::Claim { attributes, .. }
        | Sentence::AliasDeclaration { attributes, .. }
        | Sentence::SymbolDeclaration { attributes, .. } => Some(attributes),
        Sentence::Import { .. } | Sentence::SortDeclaration { .. } => None,
    }
}

/// The link of a sentence of `module` with `attributes`.
fn sentence_link(module: &str, attributes: &Attributes) -> SentenceLink {
    let attribute = |key| string_attribute(attributes, key).map(str::to_owned);
    SentenceLink {
        name: sentence_name(attributes),
        module: module.to_owned(),
        label: attribute(KoreAttribute::Label),
        source: attribute(KoreAttribute::Source).map(|source| source_path(&source)),
        location: attribute(KoreAttribute::Location).and_then(|location| parse_location(&location)),
        id: attribute(KoreAttribute::UniqueId),
    }
}

/// The path a `Source` attribute names (kompile writes `Source(path)`).
fn source_path(source: &str) -> String {
    source
        .strip_prefix("Source(")
        .and_then(|path| path.strip_suffix(')'))
        .unwrap_or(source)
        .to_owned()
}

/// The span a `Location` attribute names, in kompile's
/// `Location(start_line,start_column,end_line,end_column)` form.
fn parse_location(location: &str) -> Option<Location> {
    let numbers = location
        .strip_prefix("Location(")?
        .strip_suffix(')')?
        .split(',')
        .map(|part| part.trim().parse::<u32>().ok())
        .collect::<Option<Vec<_>>>()?;
    let [start_line, start_column, end_line, end_column] = numbers[..] else {
        return None;
    };
    Some(Location {
        start_line,
        start_column,
        end_line,
        end_column,
    })
}

/// Whether `sentence` is a rewrite axiom ([`rewrite_sides`]).
fn is_rewrite_axiom(sentence: &Sentence) -> bool {
    matches!(sentence, Sentence::Axiom { pattern, .. } if rewrite_sides(pattern).is_some())
}

/// Whether an axiom's conditions hold an `\equals` other than the Bool reading, whatever its
/// left-hand side is (an application, `#Ceil` or another predicate): every antecedent of an
/// `\implies` around its conclusion (an equation's or lemma's `requires` and argument
/// constraints), a rewrite rule's left-hand side (which holds its `requires`), and the `ensures`
/// of either kind.
///
/// - An equation's or lemma's `ensures` is every conjunct after the first of the right-hand side
///   `\and(rhs, ensures)` kompile emits, under any binder. The `\equals` that states the
///   equation or lemma, its left-hand side (the term or predicate the lemma rewrites) and its
///   right-hand side term are not conditions (a predicate lemma of the prelude rewrites one
///   equality into another).
/// - A rewrite rule's whole right-hand side is read. Its conclusion is `\rewrites`, not an
///   `\equals`, so every `\equals` in its right-hand side is a condition of the step: kompile
///   emits `\and(rhs, ensures)`, wrapped in `\exists ?Y` for each existential variable of the
///   right-hand side (k-rust 501f18b9 `module_to_kore/equations.rs` 197-207) and, under a module
///   reachability attribute, in a `weakExistsFinally` or `weakAlwaysFinally` application
///   (208-220). Reading every `\equals` there, the result term's included, reads the `ensures`
///   whatever wraps it.
///
/// Re-pin R0c-fix-4, R0c-fix-3 review minor 6: R0c-fix-3 read only rewrite rules and
/// application-headed equations, and no `ensures`. Re-pin R0-tail, R0c-fix-4 review minor 1:
/// R0c-fix-4 read the `ensures` only as the last conjunct of an `\and` at the top of the
/// right-hand side, so a rewrite rule with an existential variable was not read.
fn holds_condition_equality(pattern: &Pattern) -> bool {
    fn ensures(right: &Pattern) -> bool {
        match right {
            Pattern::Forall { body, .. } | Pattern::Exists { body, .. } => ensures(body),
            Pattern::And { arguments, .. } => arguments.iter().skip(1).any(holds_term_equality),
            _ => false,
        }
    }
    match pattern {
        Pattern::Forall { body, .. } | Pattern::Exists { body, .. } => {
            holds_condition_equality(body)
        }
        Pattern::Implies { left, right, .. } => {
            holds_term_equality(left) || holds_condition_equality(right)
        }
        Pattern::Equals { right, .. } => ensures(right),
        Pattern::Rewrites { left, right, .. } => {
            holds_term_equality(left) || holds_term_equality(right)
        }
        _ => false,
    }
}

/// Whether `condition` holds an `\equals` other than the Bool reading `\equals(C, true)` (either
/// order) by which kompile states a K condition: the KORE of a K `{ A #Equals B }` (re-pin
/// R0c-fix-3, R0c-fix-2 review minor 3). k-rust 501f18b9 `docs/compatibility.md` "Two gaps
/// remain": such an `\equals` between two possibly undefined terms in a rule or equation
/// condition is kept as written, its SMT translation has no model where both sides are
/// undefined, and answers over the definition "may wrongly be empty, `valid` or `proven`"; how
/// the evaluator should read it is itself open. Whether the terms may be undefined is not read:
/// every such condition excludes the definition, which costs no current fixture.
fn holds_term_equality(condition: &Pattern) -> bool {
    fn bool_true(pattern: &Pattern) -> bool {
        matches!(pattern, Pattern::DomainValue {
            sort: k_rust::kore::ast::Sort::Application { name, .. },
            value,
        } if name == "SortBool" && value.as_bytes() == b"true")
    }
    let mut found = false;
    walk::for_each_post_order(condition, |node| {
        if let Pattern::Equals { left, right, .. } = node
            && !bool_true(left)
            && !bool_true(right)
        {
            found = true;
        }
    });
    found
}

/// Whether `leaf` reports an allowance hook left unevaluated, on the leaf, a candidate or the
/// remainder ([`Exclusion::AllowanceRefusal`]).
#[must_use]
pub fn allowance_refusal(leaf: &AdaptedLeaf) -> bool {
    leaf.diagnostics
        .iter()
        .chain(leaf.candidate_diagnostics.iter().flatten())
        .chain(&leaf.remainder_diagnostics)
        .any(|diagnostic| {
            matches!(diagnostic, BackendDiagnosticOutput::UnsupportedHookUnevaluated { hook, .. }
                if ALLOWANCE_HOOKS.contains(&hook.as_str()))
        })
}

/// Whether `state`, a test's initial state, applies a symbol with an implementation-chosen hook
/// of `definition`: such a run evaluates a value the definition leaves open, whatever the
/// definition's own sentences say. k-rust's classes ([`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`]) other
/// than `IO.read` are not read (kink27 R3-CENSUS-RUNLEVEL): k-rust withholds each of their
/// values outside an execution, and the initial state's normalization is part of the run, which
/// notes every class value it takes on its `implementationChosenValues` list. `IO.read` and the
/// other run-list hooks ([`RUN_LIST_HOOKS`]) are still read: `#read` takes no value without a
/// console, so no mark guards it, and the contract the run-list hooks rest on names the positions
/// of a rule or equation, not the initial state. The crypto hooks k-rust evaluates
/// ([`K_RUST_CRYPTO_CONTRACT_HOOKS`]) are no open hooks since rtb2 RTB2-1, so they are not read
/// either: their open values are `outside-domain`, a class the run's normalization of the state
/// marks as it marks every other. Since hook-modules HM-41b no hook `definition`'s own table
/// serves is read ([`provided_hook`]), whatever list names it: a run-list hook's premise, that
/// an execute request takes no value of it, does not hold once a provider evaluates it, and is
/// not needed, since the provider's value is determined but where its outcome carries a class,
/// which the state's normalization marks.
#[must_use]
pub fn state_references_implementation_chosen(
    definition: &BackendDefinition,
    state: &Pattern,
) -> bool {
    let mut found = false;
    walk::for_each_post_order(state, |node| {
        if let Pattern::Application { symbol, .. } = node {
            found |= definition
                .symbols()
                .get(symbol.name.as_str())
                .and_then(|symbol| symbol.attributes.hook.as_deref())
                .is_some_and(|hook| {
                    IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                        && (hook == "IO.read"
                            || !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook))
                        && !provided_hook(definition, hook)
                });
        }
    });
    found
}

/// Whether a sentence with `attributes` is the definition's own rather than the prelude's or
/// kompile's: it has a `Source` that does not start with a builtin prefix, or it has no `Source`
/// but a `UNIQUE_ID` (a sentence a patch inserted carries no position attribute, but every rule
/// compiles with an id). A sentence with neither is an axiom kompile derived from a declaration
/// (the `functional` axiom of a `total` builtin symbol is written into the main module that way),
/// which references only what the declaration declares.
fn authored(attributes: &Attributes, builtin_prefixes: &[String]) -> bool {
    match string_attribute(attributes, KoreAttribute::Source) {
        Some(source) => {
            let source = source
                .strip_prefix("Source(")
                .and_then(|source| source.strip_suffix(')'))
                .unwrap_or(source);
            !builtin_prefixes
                .iter()
                .any(|prefix| source.starts_with(prefix.as_str()))
        }
        None => string_attribute(attributes, KoreAttribute::UniqueId).is_some(),
    }
}

fn string_attribute(attributes: &Attributes, attribute: KoreAttribute) -> Option<&str> {
    attributes.string(attribute).ok().flatten()
}

/// A sentence's `UNIQUE_ID`, else its label, else its source and location, else `"<unnamed>"`.
fn sentence_name(attributes: &Attributes) -> String {
    if let Some(id) = string_attribute(attributes, KoreAttribute::UniqueId) {
        return id.to_owned();
    }
    if let Some(label) = string_attribute(attributes, KoreAttribute::Label) {
        return label.to_owned();
    }
    match (
        string_attribute(attributes, KoreAttribute::Source),
        string_attribute(attributes, KoreAttribute::Location),
    ) {
        (Some(source), Some(location)) => format!("{source} {location}"),
        (Some(source), None) => source.to_owned(),
        _ => "<unnamed>".to_owned(),
    }
}

/// The head symbol of the left-hand side of an equation or rewrite axiom
/// (`\implies(requires, \equals(lhs, rhs))`, `\equals(lhs, rhs)`, `\rewrites(lhs, rhs)`, under
/// binders), when it is an application.
fn axiom_head(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Implies { right, .. } => axiom_head(right),
        Pattern::Forall { body, .. } | Pattern::Exists { body, .. } => axiom_head(body),
        Pattern::Equals { left, .. } | Pattern::Rewrites { left, .. } => term_head(left),
        _ => None,
    }
}

fn term_head(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
        Pattern::And { arguments, .. } => arguments.iter().find_map(|argument| match argument {
            Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
            _ => None,
        }),
        _ => None,
    }
}
