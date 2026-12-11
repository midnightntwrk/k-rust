//! Re-pin R0b (to k-rust 501f18b9): the exclusions of kink-native's `exclusion` module
//! on real k-rust runs and loads, the implementation-chosen hook list pinned against k-rust's
//! source, and the testdata definitions each definition-level exclusion affects.

use crate::passage;
use crate::support;

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Duration;

use k_rust::backend::{Backend, BackendOptions};
use k_rust::kompile::CompileOptions;
use k_rust::kore::{
    ast::{Definition, Pattern, Sentence},
    parser::parse_definition,
    parser::parse_pattern,
};
use k_rust::names::KoreAttribute;
use k_rust_backend::nesting::with_simplification_stack_budget;
use kink_native::exclusion::{
    BUILTIN_OPEN_HOOKS, CauseLink, CausePart, DOMAINS_OPEN_HOOKS, DefinitionExclusions,
    Determinacy, Exclusion, IMPLEMENTATION_CHOSEN_HOOKS, K_RUST_CRYPTO_CONTRACT_HOOKS,
    K_RUST_IMPLEMENTATION_CHOSEN_HOOKS, RUN_LIST_HOOKS, ReadingDependence, SHORT_CIRCUIT_HOOKS,
    SentenceLink, ShortCircuitCause, ShortCircuitEffect, UNDOCUMENTED_EVALUATED_HOOKS, census_hook,
    determinacy_of, provided_hook, provided_hooks, state_references_implementation_chosen,
};
use kink_native::execution::{
    AdaptedExecution, ExecutionAdapter, ExecutionBudget, HaltClass, RunFacts, SolverProfile,
};
use kink_native::feasibility::TestInitialState;
use kink_native::step_events::ObservationDecider;
use kink_native::{NativeValidator, ValidatedDefinition};

fn root() -> PathBuf {
    kink_patch::repo::kink_root()
}

fn on_a_big_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}

/// The R0b fixture `testdata/k/r0b/<name>.k`, compiled, and its encoded main module (the
/// upper-cased name).
fn r0b(name: &str) -> (ValidatedDefinition, String) {
    fixture("r0b", name)
}

/// The fixture `testdata/k/<dir>/<name>.k`, compiled, and its encoded main module (the
/// upper-cased name).
fn fixture(dir: &str, name: &str) -> (ValidatedDefinition, String) {
    let module = name.to_ascii_uppercase();
    let loaded = support::load_path(&support::dir().join(format!("{dir}/{name}.k")), &module);
    let side = NativeValidator::bind(loaded, CompileOptions::default())
        .compile_baseline()
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    (side, k_rust::kast::identifier::encode(&module))
}

fn budget() -> ExecutionBudget {
    ExecutionBudget {
        time: Duration::from_secs(60),
        max_simplification_iterations: 10_000,
        max_depth: Some(100),
        max_breadth: None,
    }
}

fn backend(side: &ValidatedDefinition, module: &str) -> Backend {
    Backend::new(
        &side.artifacts().definition_kore,
        module,
        BackendOptions::default(),
    )
    .unwrap()
}

fn run(side: &ValidatedDefinition, module: &str, program: Pattern) -> AdaptedExecution {
    ExecutionAdapter::with_profile(SolverProfile::BUILD)
        .execute(
            &mut backend(side, module),
            &support::initial_state(program, "SortProg"),
            budget(),
        )
        .unwrap()
}

/// [`run`] in strict mode, which takes no reading of any parameter it reads (kink's runs read
/// in default mode, `execution::READING_MODE`).
fn strict_run(side: &ValidatedDefinition, module: &str, program: Pattern) -> AdaptedExecution {
    ExecutionAdapter::with_profile(SolverProfile::BUILD)
        .with_reading_mode(k_rust::backend::ReadingModeArg::Strict)
        .execute(
            &mut backend(side, module),
            &support::initial_state(program, "SortProg"),
            budget(),
        )
        .unwrap()
}

/// `MAP`'s `keys_list` symbol, as kompile names it.
const KEYS_LIST: &str = "Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map";

/// What kink reads of one leaf of a run that may list a map's keys.
#[derive(Debug, PartialEq, Eq)]
struct ListingEnd {
    halt: HaltClass,
    /// The leaf stopped at an open point (`bridge::open_point_leaf`).
    open_point: bool,
    /// The readings the leaf records.
    readings: Vec<String>,
    /// The state holds an application of `keys_list` (`bridge::open_applications`).
    unevaluated_listing: bool,
    /// The state's term has a terminal value (TV-01, `ObservationDecider::terminal_value`, with
    /// collections trusted as the definition's exclusions say).
    value: bool,
}

/// Of each leaf of `execution`, a run of `initial` on `side`, what [`ListingEnd`] says.
fn listing_ends(
    side: &ValidatedDefinition,
    module: &str,
    exclusions: &DefinitionExclusions,
    initial: &Pattern,
    execution: &AdaptedExecution,
) -> Vec<ListingEnd> {
    let functions = BTreeSet::from([KEYS_LIST.to_owned()]);
    backend(side, module)
        .with_solver(None, |definition, solver| {
            let decider =
                ObservationDecider::new(definition, solver, TestInitialState::of_test(initial))
                    .trusting_collections(exclusions.collections_trusted());
            Ok::<_, k_rust::backend::BackendError>(
                execution
                    .leaves()
                    .iter()
                    .map(|leaf| {
                        let term = match &leaf.branch.state {
                            Pattern::And { arguments, .. } => &arguments[0],
                            term => term,
                        };
                        ListingEnd {
                            halt: leaf.halt,
                            open_point: kink_native::bridge::open_point_leaf(leaf),
                            readings: leaf.readings.clone(),
                            unevaluated_listing: !kink_native::bridge::open_applications(
                                leaf, &functions,
                            )
                            .is_empty(),
                            value: decider.terminal_value(term).is_some(),
                        }
                    })
                    .collect(),
            )
        })
        .unwrap()
}

/// The run's `implementationChosenValues` list, as `(hook, class)`.
fn chosen(execution: &AdaptedExecution) -> Vec<(String, String)> {
    execution
        .facts()
        .implementation_chosen_values
        .iter()
        .map(|mark| (mark.hook.clone(), mark.class.clone()))
        .collect()
}

/// Every string literal naming a hook (`"NAMESPACE.name"`) written before a `=>` in `text`.
fn arm_hooks(text: &str) -> BTreeSet<String> {
    // A match arm's pattern: the head of a line holding `=>`, or a line of a pattern that
    // rustfmt broke over several lines (it begins with a literal or with `| "`).
    let pattern_line = |line: &&str| {
        let trimmed = line.trim_start();
        line.contains("=>") || trimmed.starts_with('"') || trimmed.starts_with("| \"")
    };
    text.lines()
        .filter(pattern_line)
        .flat_map(|line| {
            let head = &line[..line.find("=>").unwrap_or(line.len())];
            head.split('"')
                .skip(1)
                .step_by(2)
                .filter(|literal| literal.contains('.'))
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .collect()
}

/// The names k-rust's default hook table serves whose entry declares a class its outcomes may
/// carry (`chosen_classes`): the served hooks a value of which may be open. Each of them declares
/// `outside-domain` only, the one class a served outcome can carry (`k_rust_hooks::ChosenClass`).
fn served_open_hooks() -> BTreeSet<String> {
    let table = k_rust_backend::hook_table::default_table();
    k_rust_backend::hook_table::default_table_names()
        .filter(|name| {
            let classes = &table
                .lookup(name)
                .expect("a served name")
                .entry()
                .chosen_classes;
            assert!(
                classes.iter().all(|class| class.name() == "outside-domain"),
                "{name}: {classes:?}"
            );
            !classes.is_empty()
        })
        .map(str::to_owned)
        .collect()
}

/// The text of the function `name` in `source`, from its signature to its closing brace at the
/// signature's indentation; a generic function's signature is `fn name<`.
fn function<'s>(source: &'s str, name: &str) -> &'s str {
    let start = source
        .find(&format!("fn {name}("))
        .or_else(|| source.find(&format!("fn {name}<")))
        .unwrap_or_else(|| panic!("k-rust has no fn {name}"));
    let line_start = source[..start].rfind('\n').map_or(0, |at| at + 1);
    let indent = source[line_start..start]
        .chars()
        .take_while(|c| *c == ' ')
        .count();
    let close = format!("\n{}}}\n", " ".repeat(indent));
    let end = source[start..].find(&close).expect("the function ends") + start;
    &source[start..end]
}

/// The k-rust-backend source directory the workspace builds against (its path dependency in
/// k-rust's root manifest, since kink is a part of k-rust's workspace: merge packet M-1).
fn k_rust_backend() -> PathBuf {
    let manifest: toml::Value =
        toml::from_str(&std::fs::read_to_string(root().join("../Cargo.toml")).unwrap()).unwrap();
    root().join("..").join(
        manifest["workspace"]["dependencies"]["k-rust-backend"]["path"]
            .as_str()
            .expect("k-rust-backend is a path dependency"),
    )
}

/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` is exactly the set of hooks for which k-rust's
/// classifier `chosen_value` (k-rust-backend `builtin.rs`) can return `Some`, read from the
/// k-rust source the workspace builds against: its match arms, the hooks of the binary Float
/// operations `float::mixed_destination` accepts (`BinaryOperation::of`), the hooks
/// `float::nan_sign` reads (`FLOAT.sign`, and since floatrows `FLOAT.abs` and `FLOAT.neg`), the
/// two `float::signed_zeros` reads, and since floatrows the four
/// `float::special_operand_outside_domain` reads and the one `float::zero_difference` reads
/// (with the K1, K2 and floatrows hooks the lists below name). The arms' other helpers
/// (`lists_several_items`, `writes_a_letter_digit`, `substitutes_under_a_binder`, `read_string`)
/// only narrow when an arm's hook fires, so they do not change the set. `IMPLEMENTATION_CHOSEN_HOOKS`
/// is that list and the kink-side `DOMAINS_OPEN_HOOKS`, `BUILTIN_OPEN_HOOKS` and
/// `UNDOCUMENTED_EVALUATED_HOOKS`, each once. A change of any of them in k-rust fails this test,
/// so a re-pin re-derives the list.
///
/// Re-pin R0c deliverable 5 (R0b review 1 minor): reading arms and the helper calls misses a
/// further fallthrough helper or a widened helper condition, so the source text of the
/// functions is pinned by digest as well.
///
/// Re-pin L-1 (k-rust 8f8ad57c5): KINK-17/2 (k-rust 1691bf61c,
/// review 25fa4ccc9, merge 978d30070) replaced `implementation_chosen_in` with `chosen_value`,
/// which adds the arms `STRING.base2string`, `SUBSTITUTION.substOne` and `IO.read` and the
/// fallthrough `float::signed_zeros` (`FLOAT.min`, `FLOAT.max`); KINK-17/1 (375710b23, merge
/// 3a196ed14) gave it its text at the pin (the `ChosenValue::new` constructor), with the same
/// arms. So the reading moved to `chosen_value` and `signed_zeros`, the classifier's digest and
/// the new helper's are pinned, and the three new arms' hooks moved from the kink-side lists to
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`. The census (`IMPLEMENTATION_CHOSEN_HOOKS`) is the same
/// set of 88 hooks as at 501f18b9: none left it and none joined it, so no status moves. The
/// three other helpers' texts are unchanged since 501f18b9.
///
/// GAP K1 (kink27's gap round, ticket K1): `chosen_value` takes the evaluator's outcome and the
/// symbol's totality, and gains the arms of the classes `curve` (the five BN128 hooks, every
/// outcome, `\bottom` included), `byte-encoding` (`String2Bytes`, `Bytes2String`), `hex-case` (the
/// hex digests and `ecdsaPubKey`), `outside-domain` (the ECDSA failure values, `rootFloat`,
/// `floorFloat`, `ceilFloat`, `truncFloat`) and `float-rounding` (`Int2Float`, `roundFloat`,
/// `Float2Int`, `rootFloat`), listed in [`K_RUST_GAP_K1_HOOKS`]; a pattern rustfmt breaks over
/// lines is read whole ([`arm_hooks`]). The three Float fallthrough helpers are unchanged (same
/// digests), and the new helpers are called only from arms that name their hooks, so they only
/// narrow. `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`, which `census_hook` and the initial-state check
/// read, is not widened here: adopting the K1 classes in the census (removing `String2Bytes`,
/// `Bytes2String` and the undocumented crypto hooks from it, GK-1/GK-2) is the kink session's
/// judgement, so the census reads every hook it read before and no definition-level status moves.
/// A run that reads a K1 value carries its mark and is excluded by its list
/// (`implementation-chosen-value`) as for every class.
///
/// GAP K2 (ticket K2): `chosen_value` gains one arm, `outside-domain` for an evaluator's
/// `\bottom` labelled `Undescribed` (a site where the hook's description covers only some
/// arguments), naming the nine hooks that have such a site, listed in [`K_RUST_GAP_K2_HOOKS`]
/// with `STRING.base2string`, already a hook of the census list, left out. The arm fires on a
/// `\bottom` only, so it adds hooks and narrows nothing: every hook the classifier returned
/// `Some` for before it still does on the same outcomes. As for K1, the census is not widened
/// (none of the eight is a census hook, before or after), so no definition-level status moves; a
/// run that reaches one of these `\bottom`s is marked and excluded by its list.
///
/// GAP K2 fix round 1: `BYTES.replaceAt` joins the `\bottom` arm (a negative index whose end is
/// an index) and has one arm of its own after the `\bottom` arms, firing on its value from a
/// nonnegative index up to the end of its `Bytes` (`bytes::replaces_up_to_the_end`, where the two
/// readings of "valid index" disagree). Before, `chosen_value` answered `None` for every outcome of
/// `BYTES.replaceAt` (the Float fallthrough helpers name no `BYTES` hook), so both arms only add
/// outcomes of one hook, and no other hook's arm changed: the classifier narrows nothing.
/// `BYTES.replaceAt` is no census hook, so, as for the other K2 hooks, no definition-level status
/// moves, and a run that reads one of its open outcomes is marked and excluded by its list. The
/// BN128 `\bottom`s are labelled `Undescribed` now, outside `chosen_value`; its BN128 arms read
/// no label and are unchanged.
///
/// GAP K2 fix round 2: two arms after the `\bottom` arms, both `outside-domain` on a value the
/// `STRING` text does not describe: `STRING.substr` on an empty range strictly inside its
/// string, which its valid indices (`startIndex < endIndex`) leave out and no `domains.md` rule
/// reaches (`string::takes_an_empty_range`; the empty ranges at 0 and at the length, which the
/// prelude's `findChar`, `replaceFirst` and stdin rules apply, are fixed by `domains.md`'s own
/// `replaceFirst` rule (STRING-COMMON) and stay unmarked), and `STRING.find` and `STRING.rfind`
/// from a start that is no position `0..=lengthString` of the haystack
/// (`string::starts_outside_the_haystack`).
/// Before, `chosen_value` answered `None` for every outcome of the three hooks (no arm named
/// them, and the Float fallthrough helpers name no `STRING` hook), so both arms only add
/// outcomes, and no other arm changed: the classifier narrows nothing. None of the three is a
/// census hook (asserted below), so no definition-level status moves; a run that reads one of
/// these values is marked and excluded by its list.
///
/// GAP A2 (ticket A2, `docs/amendments.md` AM-4 to AM-6): `Int2Float`, `roundFloat`, an inexact
/// root and `floorFloat`, `ceilFloat` and `truncFloat` are IEEE 754's under roundTiesToEven, so
/// `chosen_value` loses the arm of `FLOAT.int2float` and `FLOAT.round`, and of `FLOAT.floor`,
/// `FLOAT.ceil` and `FLOAT.trunc` (`float::integral_open`); `FLOAT.float2int` keeps its tie
/// (`float::float2int_tie`, the `rounds` condition of its arm), and `FLOAT.root` its
/// `outside-domain` arguments (`float::root_outside_domain`, `root_open` without its
/// `float-rounding` answer). Each change only narrows the outcomes the classifier names: no hook
/// gains an outcome, and the five that leave were never census hooks (`FLOAT.`, asserted below),
/// so no definition-level status moves; a run that read one of their values was marked and
/// excluded by its list, and now is not, its value being determined.
///
/// GAP A1 (kink27's gap round, ticket A1; k-rust `docs/amendments.md` AM-1, AM-2, AM-3, AM-7):
/// `chosen_value` loses the arms of the classes `read-count` (`IO.read`), `byte-encoding`
/// (`String2Bytes`, `Bytes2String`), `hex-case` (the eight hex digest spellings; `ecdsaPubKey`
/// keeps its `outside-domain` arm, now merged into the ECDSA one) and `curve` (both
/// `isValidPoint`s, and the BN128 sum, product and pairing on every outcome), and the
/// `outside-domain` value arm of `BYTES.replaceAt` up to the end of its `Bytes`; the sum, product
/// and pairing join the `\bottom` arm (`outside-domain` on a non-point), and `BYTES.replaceAt`
/// stays there. The removed hooks are listed in [`K_RUST_GAP_A1_HOOKS`]. Each removed arm's
/// values are determined, so the classifier narrows exactly there: the count a `#read` returns
/// is the file's, which k-rust's console contract gives (and a kink request has no console, so
/// its `#read` is unsupported and on `unsupportedHooks`, as before); the byte conversions are one
/// byte per code point (AM-1), a hex output is lowercase (AM-2), the BN128 hooks on points are
/// alt_bn128's (AM-3) and `replaceAtBytes` up to the end is the replaced `Bytes` (AM-7). A run
/// that reads one of these values now carries no mark for it, and has the same leaves in every
/// model of the definition read with those amendments. The census is not narrowed: it reads every
/// hook it read before (`String2Bytes`, `Bytes2String`, the undocumented crypto hooks and
/// `IO.read` included; dropping them is the kink session's GK-1/GK-2), so no definition-level
/// status moves.
///
/// rtb2 RTB2-1: the census leaves the twenty crypto hooks k-rust evaluates
/// (`K_RUST_CRYPTO_CONTRACT_HOOKS`, held since R0c-fix-2 as hooks no builtin file documents):
/// k-rust's crypto contract determines their values but the `outside-domain` ones, which
/// `chosen_value` names and an execution marks (`the_crypto_contract_the_census_leaves_to_the_run_list_is_pinned`).
/// `chosen_value` is unchanged. So of the K1 hooks the census reads the byte conversions alone,
/// and it is the census at 501f18b9 less exactly those twenty: a definition that applies one is
/// now judged run by run, and no other hook left.
///
/// definition-exclusion v11: the byte conversions leave the census too. KCore's registry decides
/// the map between a byte and a character (`kcore/open-points.toml`, row `bytes-string-char-map`,
/// `status = "decided"`, default `latin1`), k-rust evaluates exactly that map (each byte the
/// character of its value, each character of code point at most 255 the byte of its value), and
/// above 255 the map names no byte sequence and k-rust gives `String2Bytes` no value. So a run
/// that evaluates the pair reads the decided value or none, and a verdict holds under the decided
/// readings (kink's `trust.md`). No K1 hook is a census hook any more, and the census is the one
/// at 501f18b9 less the crypto hooks and the pair. Since KCore's T461ROWS the map is no registry
/// row: the text settles it (kk:t461-bytes-string-char-map, latin1), the same map, so a run reads
/// the text's value or none, and the pair stays off the census.
///
/// hook-modules HM-10d: a hook k-rust's hook table serves is classified by its outcome, never by
/// its name: `chosen_value` returns the class a served outcome carries (`HookOutcome::Served`,
/// its first statement) and loses its arms of the six crypto hooks with open values (the BN128
/// sum, product and pairing in its `\bottom` arm, and the ECDSA arm reading the failure value),
/// which the default table serves; their entries declare the class instead
/// ([`served_open_hooks`], `the_crypto_contract_the_census_leaves_to_the_run_list_is_pinned`).
/// So the classifier's set is its arms' hooks and the served hooks whose entries declare a class:
/// the same 27 hooks of the arms before (the six move from the arms to the entries), so the set
/// is unchanged and no status moves.
///
/// The hooks' silent points (k-rust G9, `65cab67b7`; re-pinned on the co-land head):
/// `chosen_value`'s `outside-domain` `\bottom` arm loses `LIST.update`, `LIST.range` and
/// `LIST.updateAll`, listed in [`K_RUST_LIST_OFF_RANGE_HOOKS`]. Off its domain each is now the
/// open point `list-off-range`: a default-mode run, as kink's are since KDEFRUN, reads its
/// registry default `no-value` and records it on the path, and a strict run (kink's before, v10)
/// stops at it (`open(list-off-range)`, an open-point leaf, which no verdict reads as an end), so
/// no application of the three gives a chosen value any more. The arm only loses hooks and
/// no other arm changed, so the classifier narrows exactly there. None of the three is a census
/// hook (K2's assertion below), so no definition-level status moves. A run that reached such a
/// `\bottom` carried a mark and was excluded by its list; a strict run stopped at that step, and
/// only its other leaves could be read (one-sided v8); a default-mode run goes on under the
/// recorded `no-value`, and its leaves hold under that decided reading (kink `trust.md`, "What
/// every verdict holds under").
///
/// The registry's unregistered silent points (k-rust `b4879e4fb`, krust-unregistered-silent-points,
/// with collection-member-order `58cf0652cf`; re-pinned on the co-land head `04cf35144`):
/// `chosen_value`'s `outside-domain` `\bottom` arm loses `STRING.ord` and `BYTES.replaceAt`,
/// listed in [`K_RUST_SILENT_POINT_HOOKS`], and `undescribed_value` their sampled values. `ordChar`
/// of a string that is not one code point was then the open point `chr-ord-off-range`
/// (`kk:t174-chr-off-range`): a strict run stopped at it, a default-mode run read `no-value` and
/// recorded it; at a symbol a definition declares `total` over the hook the declaration excluded
/// `no-value`, and the application was left unevaluated as a defined value in both modes, with no
/// reading and no stop (compatibility.md, the point's bullet), which is no chosen value either.
/// Since KCore's CHRROWS that point is no registry row: the entry settles that the text gives no
/// value there, so a run takes no reading and stops at none, and the application is still no
/// chosen value. The hook stays off `chosen_value`, so the list does not move.
/// `replaceAtBytes` at a negative index whose end is an index (`0 <= I + N <= L`), the one input
/// that arm classified, is now, by compatibility.md's regions of `replaceAtBytes`, the open point
/// `bytes-negative-start` where a nonempty replacement ends below the length (`N >= 1`,
/// `0 <= I + N < L`; `kk:t447-replaceat-memset-negative-start`): since k-rust `84e555cebc` a
/// strict run stops there with an `open(<parameter>)` halt and takes no reading, the application
/// is no longer listed on `unsupportedHooks`, and outside a run it is left unevaluated with its
/// definedness unknown; until k-rust's DECIDE4 a default-mode run stopped there too, and since it
/// takes the decided default `no-value` and records it, so a step that depends on the
/// application has no successor (an empty replacement off the bytes, `N = 0` with `I < 0` or
/// `I > L`, is the point `replaceat-empty-off-range`, `kk:t448-replaceat-empty-off-range`, read
/// alike by a strict run and outside a run; a default-mode run, since k-rust rel44a, takes its
/// default `description`, records it and gives the original bytes, where from DECIDE4 it
/// recorded `rest`, which names no value, and left the application unevaluated with its
/// definedness unknown: compatibility.md, the point's bullet); and undefined, determined, where
/// the end is the length (`#False`, no sentence naming a value: `\bottom` in
/// every model, no mark needed). Its end bound from a nonnegative index,
/// which GAP A1 read as determined (AM-7), is the open point `replaceat-end-bound`
/// (`kk:t178-replaceat-end-bound`), decided `description`: a strict stop, read and recorded by a
/// default-mode run such as kink's, and AM-7 is retired. So no application of the
/// two gives a chosen value any more; the arm only
/// loses hooks and no other arm changed, so the classifier narrows exactly there. Both were K2
/// hooks and neither is a census hook (K2's assertion below), so no definition-level status moves.
/// The `order` and `item` arms stay: the classes still say why a `Proof` evaluation leaves those
/// applications unevaluated, and an execution answers them at the open point
/// `collection-member-order` before this classification and notes no mark
/// (`builtin::member_order`), so the classifier's hook set keeps the five collection hooks and
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` is unchanged.
///
/// Re-pin for k-rust's T451RESID (2026-11-30; `fcc789c0c0`, ruling a8; be2cd109 -> ed233358):
/// an execution no longer answers `collection-member-order`: `builtin::member_order` leaves
/// `choice`, `keys_list`, `Set2List` and `values` of two or more stored items unevaluated in every
/// reading mode, taking and recording no reading and stopping nowhere, since the text gives each
/// application one value it does not name and no value krust could compute holds in every model.
/// `chosen_value`'s text differs from be2cd109 by one arm alone: `MAP.keys_list | MAP.values`
/// splits in two, and `values` no longer fires where every binding's value is one term
/// (`map::values_are_one_term`), a listing every order gives alike and krust now computes in
/// every evaluation. The `order` and `item` arms keep all five hooks, still the class an
/// evaluation outside an execution leaves the application unevaluated by, so the classifier's
/// hook set is unchanged and the five stay on `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`. Taking them
/// off would make them census hooks (`census_hook`: on `IMPLEMENTATION_CHOSEN_HOOKS` and on no
/// k-rust list), which no run's reading calls for: no run takes their value at two or more items,
/// and an end that holds the unevaluated application is no value (TV-01,
/// `a_listing_of_two_keys_ends_unevaluated_and_is_no_value`). So no definition-level status
/// moves.
///
/// Re-pin for floatrows (2026-11-28; k-rust `d5ed006fc3`, krust t143, merged by `7d80343976`):
/// the registry rows of `kk:t143-float-special-operands` that default to `rest` are marked where
/// the evaluator computes a value no sentence states, and `chosen_value` gains two fallthrough
/// helpers, both pinned by digest now. `float::special_operand_outside_domain` (`outside-domain`)
/// fires on `FLOAT.abs`, `FLOAT.neg` and `FLOAT.floor` of an infinity and on `FLOAT.div` at a zero
/// divisor; `float::zero_difference` widens the `signed-zero` fallthrough to `FLOAT.sub` of two
/// equal finite operands of one format, binary64's `0.0 -Float 0.0` excepted (`domains.md`:1553
/// states it). `float::nan_sign` (f7e3a96f -> f446cc37) also fires on `FLOAT.abs` and `FLOAT.neg`
/// of a NaN (`nan-sign`). So the classifier's hook set gains exactly `FLOAT.abs`, `FLOAT.neg`
/// and `FLOAT.floor`, listed in [`K_RUST_FLOATROWS_HOOKS`]; `FLOAT.div` and `FLOAT.sub`, already
/// among `BinaryOperation::of`'s six, only gain outcomes, and no hook loses one. The points
/// `float-abs-zero` and `float-neg-zero` (`absFloat` of a zero, `--Float` of a zero but binary64's
/// `0.0`) are no chosen value: `negation_or_absolute_value` answers them as open points of the
/// registry, decided, a default-mode run (kink's since KDEFRUN) recording `abs-positive-zero` or
/// `neg-flip-zero` and a strict one stopping, so they add nothing to this list. As at K1 and K2,
/// the census is not widened: none of the three is a census hook (asserted below), so no
/// definition-level status moves, and `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` is unchanged; a run
/// that reads one of the new values carries its mark and is excluded by its list
/// (`implementation-chosen-value`), where before it read k-rust's IEEE 754 value unmarked.
///
/// Re-pin for the decided String rows (2026-11-28; k-rust DECIDE-STR `a9298024b9`, DECIDE-STR2
/// `8e2546db62`, STRING rows `96fa98522a`; ca8c5b52 -> adce228c): `chosen_value` loses exactly its
/// two `STRING` value arms, `STRING.substr` on an empty range strictly inside
/// (`string::takes_an_empty_range`) and `STRING.find` and `STRING.rfind` from a start that is no
/// position of the haystack (`string::starts_outside_the_haystack`); both helpers are gone from
/// `builtin/string.rs`, so the GAP K2 fix round 2 paragraph above is history. The hooks are listed
/// in [`K_RUST_STRING_ROWS_HOOKS`]. Each of those inputs is now a decided row of the registry
/// (`substr-start-after-end`, `substr-empty-range-inside`, `substr-end-past-length`,
/// `substr-negative-start`, `find-negative-index`, `rfind-below-zero`, `search-at-length`;
/// `findString` past the length is `-1` with no reading): a strict run stops at it with an
/// `open(<parameter>)` halt and a default-mode run, as kink's are since KDEFRUN, takes the decided
/// default and records it, so no application of the three gives a chosen value any more, as at G9
/// and the silent points. No other arm changed (the function's text differs from ca8c5b52 by those
/// arms alone), so the classifier narrows exactly there; the three were K2 hooks and none is a
/// census hook (K2's assertion below), so no definition-level status moves. A run that reached
/// such an input carried a mark and was excluded by its list; it now goes on under the recorded
/// reading, and its leaves hold under that decided reading (kink `trust.md`, "What every verdict
/// holds under").
///
/// Re-pin for the decided t143 rows (2026-11-28; k-rust krust-float-rows `16b80909f3`, KCore
/// FLOATM's seven rows): every point of `kk:t143-float-special-operands` is a decided registry
/// row read at its hook (`absFloat`, `--Float` and `floorFloat` of an infinity or a NaN,
/// `/Float` at a zero divisor, a zero result of `+Float` or `-Float`): a strict run stops at it
/// with an `open(<parameter>)` halt and a default-mode run, as kink's are, takes the decided
/// reading and records it. So `chosen_value` loses the `special_operand_outside_domain` arm and
/// the `zero_difference` disjunct, both helpers are gone from `builtin/float.rs`, and `nan_sign`
/// reads `FLOAT.sign` alone again; the floatrows paragraph above is history. The classifier's
/// set loses exactly [`K_RUST_FLOATROWS_HOOKS`] (`FLOAT.div` and `FLOAT.sub` stay, as two of
/// `BinaryOperation::of`'s six), none of which is a census hook, so no definition-level status
/// moves. A run that read one of those values carried its mark and was excluded by its list; it
/// now goes on under the recorded reading.
///
/// Re-pin for k-rust's decided hook readings (2026-11-28; k-rust krust-decided-hook-readings
/// `cb493117ab`; 9ab42e4f -> 80b1853a): `chosen_value` loses exactly its `letter-case`
/// arm, `STRING.base2string` with a letter digit, now the decided open point
/// `base2string-letter-case` (default `lowercase`), which a strict run stops at and a
/// default-mode run, as kink's are, takes and records. The hook keeps its `outside-domain` arm
/// (an undescribed `\bottom` off its domain), so the classifier's hook set is unchanged and
/// `STRING.base2string` stays on `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`: no census hook, no
/// definition-level status moves, and a run that writes a letter digit, which carried its mark
/// and was excluded by its list, now goes on under the recorded reading. (True until PENDROWS,
/// below, which removed that `outside-domain` arm and the hook from the list.)
///
/// Re-pin for k-rust's RANGEMAP remainder (2026-11-29; krust-rangemap-remainder 6917770fdd):
/// `chosen_value` gains exactly one arm, `RANGEMAP.keys_list` and `RANGEMAP.values`, class
/// `rangemap-order`. The classifier's hook set gains those two hooks, which move from
/// `DOMAINS_OPEN_HOOKS` and `RUN_LIST_HOOKS` to `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`. The census
/// set is unchanged, since neither hook was a census hook (each was a run-list hook). A run
/// that needed one was excluded as `unsupported-hook`. It is now excluded as
/// `implementation-chosen-value` where the order is open, and goes on where the value is
/// determined.
///
/// Re-pin for k-rust's Float conversions (2026-11-29; krust-float-conversion e32059f110,
/// ed912ba901; 7921469a -> 37f1fa04): `chosen_value` gains exactly one arm, `STRING.float2string`,
/// class `float-spelling` (`float::spells_a_float`: a Float of binary32, binary64 or another
/// format whose fields are at least 2, or a literal above range, read as a literal is); the
/// function's text differs from 7921469a by that arm alone. The classifier's hook set gains that
/// one hook, which moves from `DOMAINS_OPEN_HOOKS` and `RUN_LIST_HOOKS` to
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`. The census set is unchanged, since the hook was no census
/// hook (it was a run-list hook). A run that needed its string was excluded as `unsupported-hook`;
/// it is now excluded as `implementation-chosen-value`, since a default-mode execution marks
/// every string it writes. A test's initial state that applies it is no initial-state exclusion
/// any more: the state's normalization is part of the run, which marks the value.
///
/// Re-pin for k-rust's JSON conversions (2026-11-30; krust-json-hooks 25b9d89b13, 6025197032,
/// 960230c20e; 37f1fa04 -> c29fd83a): `chosen_value` gains exactly two arms. `JSON.string2json`
/// is class `json-term` (kk:t475-json-string-conversions (4)), or `json-edge-term` where
/// `json::at_an_edge` (kk:t805-json-valid-text-edges: a repeated name, a lone surrogate escape, a
/// number beyond binary64), at a `HookOutcome::Value`, and at an `Unknown` outcome where
/// `json::has_a_term` (a String literal written in valid JSON, read from the argument alone).
/// `JSON.json2string` is class `json-text` at a `Value`. The function's text differs from
/// 37f1fa04 by those two arms alone. The classifier's hook set gains the two hooks, which move
/// from `BUILTIN_OPEN_HOOKS` and `RUN_LIST_HOOKS` to `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`. The
/// census set is unchanged, since neither was a census hook (both were run-list hooks). A run
/// that needed a JSON value was excluded as `unsupported-hook`; where the class fires it is now
/// excluded as `implementation-chosen-value`, since a default-mode execution marks every term
/// and string the two give. Elsewhere: at a string not written in valid JSON `String2JSON` is
/// the text's `\bottom` (t475 (6), `Undefinedness::Stated`; KK-REG rel51 dropped the departure
/// row string2json-invalid-json that 25b9d89b13 read there), which no row reads and no class
/// marks, so such a run is no longer excluded and takes the determined undefinedness; at a term
/// JSON's syntax has no string for `JSON2String` reads the decided point
/// json2string-non-json-term (kk:t795, `converted`), recorded and marked `json-text`; a refused
/// application (a named ticket, a nesting deeper than 512; for `String2JSON`, no definition)
/// stays unsupported, on the run's `unsupportedHooks`, while `JSON2String` with no definition is
/// not applicable.
///
/// Re-pin for k-rust's FLOATBATCH (2026-11-30; krust-floatbatch-2 `7a41bc7b13`): `chosen_value`
/// is byte-identical, and `float::mixed_destination` (c219eec2 -> 884dd9d7) gains one early
/// return: at a hook of `MIXED_FORMAT_HOOKS` it answers `None` before reading an operand. Those
/// hooks over two formats are the decided point `float-arith-mixed-formats`
/// (`kk:t145-float-arith-two-formats`, `some-value`), which a default-mode run records and leaves
/// unevaluated, and no execution rounds them to binary64. So of `BinaryOperation::of`'s six
/// operations only `FLOAT.min` and `FLOAT.max` are still classified (`float-destination` at two
/// formats, and `signed-zero` through `signed_zeros`), and `FLOAT.add`, `FLOAT.sub`, `FLOAT.mul`
/// and `FLOAT.div` leave the classifier's set (`K_RUST_MIXED_FORMAT_ROW_HOOKS`). They leave
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` and the census list together; none was or is a census
/// hook, so no definition-level status moves. A run that reached one at two formats was excluded
/// by its `float-destination` mark and now goes on under the recorded reading
/// (`every_k_rust_class_is_judged_per_run`, `mixed` and `mdiv`).
///
/// Re-pin for k-rust's PENDROWS (2026-11-30; krust-pending-settled `14cc9741d0`, `e4ed843e52`;
/// be2cd109 -> b65915e6): the text of `chosen_value` differs from be2cd109 in its scoped arm
/// alone, whose pattern narrows from `BYTES.decodeBytes`, `STRING.string2int`,
/// `STRING.string2base` and `STRING.base2string` to `BYTES.decodeBytes` (with its comment, which
/// gives the reason); no arm is added and no other arm changed. The three conversions' sentences
/// state their domains: INT's syntax for `String2Int` (domains.md 1820-1822), the radix range
/// `2..36` (1826) and the radix's digits (1826-1828) for the radix conversions, and, on the reach
/// premise of 1820-1823 that kk:t466-string-int-conversions-off-syntax (8)(b) and
/// kk:t173-string2base-sign take, a nonempty numeral for `String2Base`. Off a stated domain a
/// function that is not total is "not defined" (14-15), no value in every model; the catalogue
/// settles each such point in the text column (t466 (5), (6), (8); t173, settled), and k-rust's
/// evaluators now answer `Undefinedness::Stated` there, which no arm classifies, where they
/// answered `Undescribed`, class `outside-domain`. KCore's pending rows string-to-int-off-syntax
/// and radix-conversion-off-domain are dropped with that. So the classifier's set loses exactly
/// `STRING.string2int` and `STRING.string2base`, two K2 hooks ([`K_RUST_STATED_DOMAIN_HOOKS`]),
/// and `STRING.base2string`, which comes off `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`
/// ([`K_RUST_RADIX_STRING_HOOKS`]): its letter-case arm went at the decided hook readings, and its
/// one other open value was this `\bottom`. None of the three is a census hook, before or after.
/// `STRING.base2string` also leaves `IMPLEMENTATION_CHOSEN_HOOKS`, for no kink-side list: its
/// letter case is the decided row base2string-letter-case (`kcore/open-points.toml`,
/// `status = "decided"`, `lowercase`), which a default-mode run records; its numeral inside the
/// domain is the text's (the sign at a negative integer on the reach premise, t466 (7)); and its
/// leading zeros are no point (t466 (9): the text is silent and names none, as at `Int2String`, a
/// residual PENDROWS does not change and no list of kink's ever read). So no value of it is left
/// open that a run cannot record, and the census is the 501f18b9 one less it too (`decided`
/// below). The census and the initial-state check read the hook neither before (a k-rust class)
/// nor after (no open hook), so no definition-level status moves and the definition-exclusion
/// version is unchanged. A run that reached one of those `\bottom`s carried an `outside-domain`
/// mark and was excluded by its list; it now takes the determined undefinedness, unmarked. The
/// third dropped row, string-to-bytes-wide-char (`e4ed843e52`), moves no list: `String2Bytes`
/// above code point 255 is left as before (unevaluated, no reading, a strict run does not stop),
/// now cited to kk:t461-bytes-string-char-map (3), one `Bytes` no sentence names.
///
/// Re-pin for k-rust's ONEVALUE (2026-12-01; branch `krust-one-value` `5ce35d24df`, a8's ruling:
/// a written F1 axiom gives one value per instance, kk:t296 and kk:t454 (3), kk:t397 asked
/// lazily; 2ff80593 -> a0fd1509): the text of `chosen_value` differs in its signature alone,
/// `total: bool` becoming `total: impl Into<Totality>` with `let total = total.into();` before
/// the first arm; no arm is added, removed or changed, and the hook list derived from the arms
/// ([`arm_hooks`]) is the one it was. `total` is read nowhere in the arms: it reaches only
/// `ChosenValue::of_application`, which sets `defined`, a field outside the value's identity
/// (hook, class, `withheld_in_proof`) and read by no list of kink's. One effect of `total` moves:
/// `defined_at_defined_arguments` now reads it with `Totality::read` only where the class may
/// give no value, so where the symbol's one value rests on `functional{}()` alone it is there,
/// inside `chosen_value`, that kk:t397's `functional-axiom` is asked (a default-mode run records
/// it, a strict run stops), where the callers asked it before the call, at every dispatch; and a
/// partial function with a written F1 at the instance is now total there (kk:t296). Neither
/// touches the class: what a run's mark names is the hook and its class, which `chosen_value`
/// decides from the hook, the arguments and the outcome as before. So the classifier's set,
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` and the census are unchanged, and no definition-level
/// status moves.
///
/// Re-pin for k-rust's DECPART (2026-12-05; DECPART `b07d841e2a`, then `f9e2159dc5`, which
/// retired the pending row decode-bytes-undecodable and the arm DECPART left dead; 1f4f3627 ->
/// 6042a468): the text of `chosen_value` differs in its scoped arm alone, which is gone:
/// `BYTES.decodeBytes` with an undescribed `\bottom` was classified `outside-domain`, and the
/// comment before the `\bottom` arm now gives the reason. `decodeBytes(E, B)` recovers the String
/// that `B` encodes in `E` (domains.md 2012) and is declared not total (2015), so Bytes that
/// encode no String, ill-formed code units or a trailing partial code unit, are where it has no
/// value: the points of the registry rows decodebytes-ill-formed-input
/// (kk:t541-decodebytes-ill-formed) and decodebytes-partial-code-unit
/// (kk:t542-decodebytes-partial-code-unit), decided `no-value`. Since DECPART k-rust's evaluator
/// reads them at every declaration (before, at a declaration that is not total, it gave the
/// scoped `\bottom`), a default-mode run recording the reading and a strict run stopping there.
/// A reading a run records is an open point, not a chosen value, so the hook leaves the
/// classifier's set ([`K_RUST_DECODEBYTES_ROW_HOOKS`]) and no evaluator of k-rust's gives an
/// undescribed `\bottom` any more; no arm is added and no other arm changed. It was a K2 hook
/// alone, never on `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` and never a census hook (domains.md fixes
/// its value, `src/exclusion.rs`), so no kink list and no definition-level status moves. A run
/// that reached such Bytes at a declaration that is not total carried an `outside-domain` mark;
/// it now carries none and records the row's reading instead.
#[test]
fn implementation_chosen_hooks_are_k_rusts() {
    let backend = k_rust_backend();
    let builtin = std::fs::read_to_string(backend.join("src/builtin.rs")).unwrap();
    let float = std::fs::read_to_string(backend.join("src/builtin/float.rs")).unwrap();
    let chosen = function(&builtin, "chosen_value");
    let of = function(
        &float[float
            .find("impl BinaryOperation {")
            .expect("BinaryOperation")..],
        "of",
    );
    // The decided t143 rows: floatrows' two helpers are gone from `builtin/float.rs`; rel22:
    // `nan_sign` is gone too; T523MINMAX: `mixed_destination` and `signed_zeros`
    // (`K_RUST_MIN_MAX_HOOKS`).
    for gone in [
        "special_operand_outside_domain",
        "zero_difference",
        "nan_sign",
        "mixed_destination",
        "signed_zeros",
    ] {
        assert!(!float.contains(&format!("fn {gone}(")), "{gone}");
    }
    // The exact texts at k-rust 8f8ad57c5, `chosen_value`'s at GAP A1 on A2 (e3a79aae ->
    // 111edafc at A2, the Float arms narrowed; -> c25b0d29 at A1, the arms A1 removed; -> 82d32941
    // at hook-modules HM-10d, the served hooks classified by their outcome; -> 3d555a30 at G9, the
    // three LIST hooks off their domain an open point; -> 804645ee at the silent points, `ordChar`
    // and `replaceAtBytes` out of the `\bottom` arm, the collection classes documented as
    // outside an execution only; -> ca8c5b52 at floatrows, the `special_operand_outside_domain`
    // arm and the `zero_difference` disjunct (`mixed_destination`'s -> 884dd9d7 at FLOATBATCH, its
    // early return at `MIXED_FORMAT_HOOKS`; -> e6f440ba at k-rust's T523MINMAX, which names only
    // the operands of one value or two NaNs, kk:t523-float-max-min (5): over two that differ
    // the value is the selected operand, no class; still only `FLOAT.min` and `FLOAT.max`, so
    // the derived list is unchanged); -> adce228c at the decided String rows, the
    // `STRING.substr` and `STRING.find`/`STRING.rfind` arms gone; -> 9ab42e4f at the decided t143
    // rows, the `special_operand_outside_domain` arm and the `zero_difference` disjunct gone;
    // -> 1fa91a73 at rel22, the `nan_sign` arm gone, K_RUST_NAN_LITERAL_HOOKS; -> 4fa3611a at rel25,
    // the `RANGEMAP.choice` arm (class `item`) added; -> 1bb0c8ce at the decided hook readings, the
    // `letter-case` arm gone; -> 7921469a at the RANGEMAP remainder, the `rangemap-order` arm
    // added; -> 37f1fa04 at the Float conversions, the `float-spelling` arm added; -> c29fd83a at
    // the JSON conversions, the `JSON.string2json` and `JSON.json2string` arms added; -> be2cd109
    // at rel66, `STRING.string2token` gone from the outside-domain arm, its text naming no element
    // now the decided row string-to-token-no-element (`K_RUST_STRING_TOKEN_ROW_HOOKS`); -> ed233358
    // at T451RESID, the `MAP.keys_list | MAP.values` arm split, `values` of one shared value no
    // class; -> b65915e6 at PENDROWS (from be2cd109), the scoped arm narrowed to
    // `BYTES.decodeBytes`, the three integer conversions off their stated domains no value in
    // every model (`K_RUST_STATED_DOMAIN_HOOKS`, `K_RUST_RADIX_STRING_HOOKS`); -> 2ff80593 where
    // both land (INTEG6 merge of main), each arm as its own re-pin above says and no other;
    // -> a0fd1509 at ONEVALUE, the signature's `total` an `impl Into<Totality>`, no arm
    // changed; as the doc above says), and
    // `float::nan_sign`'s at GAP K6 (c17041cf -> f7e3a96f: only its reason string changed,
    // "k-rust's reading, false" to "k-rust's pick, false", so it classifies the same hook on the
    // same arguments and the list derived from it is unchanged; -> f446cc37 at floatrows, which
    // adds `FLOAT.abs` and `FLOAT.neg` of a NaN; -> f7e3a96f again at the decided t143 rows,
    // which removes them: GAP K6's text, `FLOAT.sign` alone; gone at rel22, with `chosen_value`'s
    // arm that called it); a changed text needs the hook list re-derived from it. T523MINMAX
    // (b65915e6 -> fb83d165): `chosen_value`'s two Float fallthrough arms
    // (`float::mixed_destination`, `float::signed_zeros`) are gone with their helpers and
    // classes, and its fallthrough is `_ => None` (`K_RUST_MIN_MAX_HOOKS`); no other arm changed.
    // INTEG8 (a0fd1509 -> 1f4f3627): ONEVALUE's signature and T523MINMAX's removed arms where
    // both land; no other arm changed. -> 6042a468 at DECPART (the arm removed at f9e2159dc5,
    // after DECPART b07d841e2a left it dead), the scoped decodeBytes arm gone,
    // its points the decided rows t541/t542 (K_RUST_DECODEBYTES_ROW_HOOKS); no other arm changed.
    // -> 038187d4 at POSTQ55 (a8's ruling Q55 (a2) settles t542): only the comment before the
    // `\bottom` arm changed, naming t542's partial code unit settled, no row; no arm changed.
    let digests = [("chosen_value", chosen), ("BinaryOperation::of", of)]
        .map(|(name, text)| (name, kink_patch::sha256(text.as_bytes()).to_string()));
    assert_eq!(
        digests,
        [
            (
                "chosen_value",
                "038187d4d261bc8ca7a629adfb44469837919ae890f802cd4595fbcc29d37795".to_owned()
            ),
            (
                "BinaryOperation::of",
                "7d79eac8ebb73ef293b15f4a731b339f576b74f29b3b93de85080b52d0b20eca".to_owned()
            ),
        ]
    );
    // The fallthrough arm classifies nothing (floatrows added two Float helpers and the decided
    // t143 rows removed them; rel22 removed `nan_sign`'s; T523MINMAX the last two).
    assert!(
        chosen.contains("        _ => None,\n    }?;")
            && !chosen.contains("mixed_destination")
            && !chosen.contains("signed_zeros")
            && !chosen.contains("nan_sign")
            && !chosen.contains("special_operand_outside_domain")
            && !chosen.contains("zero_difference"),
        "{chosen}"
    );
    // HM-10d: a served outcome's class is the provider's, before any arm, and no arm names a
    // served hook; the served hooks whose entries declare a class join the arms' hooks.
    assert!(
        chosen.contains(
            "    if let HookOutcome::Served(class) = outcome {\n        return class.map(|class| ChosenValue::of_application(hook.into(), class, total));\n    }\n    let fires ="
        ),
        "{chosen}"
    );
    let mut hooks = arm_hooks(chosen);
    for hook in k_rust_backend::hook_table::default_table_names() {
        assert!(
            !hooks.contains(hook),
            "{hook}: a served hook is classified by its outcome"
        );
    }
    let served = served_open_hooks();
    assert_eq!(
        hooks.len() + served.len(),
        // 9 since rel25: `RANGEMAP.choice`'s arm (class `item`) beside the eight; 11 since the
        // RANGEMAP remainder: `RANGEMAP.keys_list` and `RANGEMAP.values` (class `rangemap-order`);
        // 12 since the Float conversions: `STRING.float2string` (class `float-spelling`); 14
        // since the JSON conversions: `JSON.string2json` (`json-term`, `json-edge-term`) and
        // `JSON.json2string` (`json-text`); 13 since PENDROWS: `STRING.base2string` is in no arm
        // (`K_RUST_RADIX_STRING_HOOKS`). DECPART's `BYTES.decodeBytes` is a K2 hook, subtracted
        // with its list.
        13 + K_RUST_GAP_K1_HOOKS.len() + K_RUST_GAP_K2_HOOKS.len()
            - K_RUST_GAP_A1_HOOKS.len()
            - K_RUST_LIST_OFF_RANGE_HOOKS.len()
            - K_RUST_SILENT_POINT_HOOKS.len()
            - K_RUST_STRING_ROWS_HOOKS.len()
            - K_RUST_STRING_TOKEN_ROW_HOOKS.len()
            - K_RUST_STATED_DOMAIN_HOOKS.len()
            - K_RUST_DECODEBYTES_ROW_HOOKS.len(),
        "{hooks:?} {served:?}"
    );
    hooks.extend(served);
    let operations = arm_hooks(of);
    assert_eq!(operations.len(), 6, "{operations:?}");
    // FLOATBATCH: of `BinaryOperation::of`'s six, the four of `MIXED_FORMAT_HOOKS` are
    // `K_RUST_MIXED_FORMAT_ROW_HOOKS`; T523MINMAX: the other two, `minFloat` and `maxFloat`,
    // are classified nowhere either (`K_RUST_MIN_MAX_HOOKS`).
    let (row, rest): (BTreeSet<_>, BTreeSet<_>) = operations
        .into_iter()
        .partition(|hook| k_rust_backend::builtin::MIXED_FORMAT_HOOKS.contains(&hook.as_str()));
    assert_eq!(
        row,
        K_RUST_MIXED_FORMAT_ROW_HOOKS
            .map(str::to_owned)
            .into_iter()
            .collect::<BTreeSet<_>>()
    );
    assert_eq!(
        rest,
        K_RUST_MIN_MAX_HOOKS
            .map(str::to_owned)
            .into_iter()
            .collect::<BTreeSet<_>>()
    );
    for hook in &rest {
        assert!(!hooks.contains(hook), "{hook}: picks no value");
    }
    // rel22: `FLOAT.sign` is classified nowhere ([`K_RUST_NAN_LITERAL_HOOKS`]).
    assert!(!chosen.contains("FLOAT.sign"), "{chosen}");
    // The decided t143 rows: the hooks floatrows added left the classifier's set again.
    // (`FLOAT.div` and `FLOAT.sub`, whose rows floatrows widened, stay `BinaryOperation::of`'s.)
    for hook in K_RUST_FLOATROWS_HOOKS {
        assert!(
            !hooks.contains(hook),
            "{hook}: a registry reading, no class"
        );
    }
    let k_rust = K_RUST_IMPLEMENTATION_CHOSEN_HOOKS
        .iter()
        .chain(&K_RUST_GAP_K1_HOOKS)
        .chain(&K_RUST_GAP_K2_HOOKS)
        .filter(|hook| {
            !K_RUST_GAP_A1_HOOKS.contains(*hook)
                && !K_RUST_LIST_OFF_RANGE_HOOKS.contains(*hook)
                && !K_RUST_SILENT_POINT_HOOKS.contains(*hook)
                && !K_RUST_STRING_ROWS_HOOKS.contains(*hook)
                && !K_RUST_STRING_TOKEN_ROW_HOOKS.contains(*hook)
                && !K_RUST_STATED_DOMAIN_HOOKS.contains(*hook)
                && !K_RUST_DECODEBYTES_ROW_HOOKS.contains(*hook)
        })
        .map(|hook| (*hook).to_owned())
        .collect::<BTreeSet<_>>();
    assert_eq!(hooks, k_rust);
    assert_eq!(
        hooks.len(),
        K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.len()
            + K_RUST_GAP_K1_HOOKS.len()
            + K_RUST_GAP_K2_HOOKS.len()
            - K_RUST_GAP_A1_HOOKS.len()
            - K_RUST_LIST_OFF_RANGE_HOOKS.len()
            - K_RUST_SILENT_POINT_HOOKS.len()
            - K_RUST_STRING_ROWS_HOOKS.len()
            - K_RUST_STRING_TOKEN_ROW_HOOKS.len()
            - K_RUST_STATED_DOMAIN_HOOKS.len()
            - K_RUST_DECODEBYTES_ROW_HOOKS.len()
    );
    // DECPART (PENDROWS' successor): no K2 hook is still in a scoped arm. The first arm of the
    // match takes every `\bottom` and classifies none, no arm reads an undescribed `\bottom`, and
    // no arm names `BYTES.decodeBytes`.
    let arms = &chosen[chosen
        .find("    let class = match hook {\n")
        .expect("the match")..];
    assert_eq!(
        arms.lines().find(|line| line.contains("=>")),
        Some("        _ if matches!(outcome, HookOutcome::Bottom(_)) => None,"),
        "{chosen}"
    );
    assert!(
        !chosen.contains("Undefinedness::Undescribed") && !chosen.contains("\"BYTES.decodeBytes\""),
        "{chosen}"
    );
    let arm_hook_set = arm_hooks(chosen);
    for hook in K_RUST_GAP_K2_HOOKS {
        assert!(!arm_hook_set.contains(hook), "{hook}: a K2 hook in an arm");
    }
    // PENDROWS: the three integer conversions are in no arm, on no kink list and no census hook;
    // `STRING.base2string` was on the census list at 501f18b9 (`decided` below), the other two
    // were K2 hooks alone.
    for hook in K_RUST_STATED_DOMAIN_HOOKS
        .iter()
        .chain(&K_RUST_RADIX_STRING_HOOKS)
    {
        assert!(
            !hooks.contains(*hook),
            "{hook}: no value off its stated domain"
        );
        assert!(
            !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(hook)
                && !IMPLEMENTATION_CHOSEN_HOOKS.contains(hook)
                && !DOMAINS_OPEN_HOOKS
                    .iter()
                    .any(|(listed, _, _)| listed == hook)
                && !RUN_LIST_HOOKS.contains(hook)
                && !census_hook(hook),
            "{hook}"
        );
    }
    for hook in K_RUST_STATED_DOMAIN_HOOKS {
        assert!(
            K_RUST_GAP_K2_HOOKS.contains(&hook)
                && !K_RUST_GAP_A1_HOOKS.contains(&hook)
                && !K_RUST_LIST_OFF_RANGE_HOOKS.contains(&hook)
                && !K_RUST_SILENT_POINT_HOOKS.contains(&hook)
                && !K_RUST_STRING_ROWS_HOOKS.contains(&hook)
                && !K_RUST_STRING_TOKEN_ROW_HOOKS.contains(&hook)
                && !K_RUST_DECODEBYTES_ROW_HOOKS.contains(&hook),
            "{hook}"
        );
    }
    for hook in K_RUST_RADIX_STRING_HOOKS {
        assert!(
            CENSUS_AT_501F18B9.contains(&hook) && !K_RUST_GAP_K2_HOOKS.contains(&hook),
            "{hook}"
        );
    }
    // rel22: the hook it removed is a decided registry point a run records, on none of kink's
    // lists and no census hook; it was no census hook before either, and k-rust's classes are
    // not read by the initial-state check, so its leaving moves no definition-level status.
    for hook in K_RUST_NAN_LITERAL_HOOKS {
        assert!(
            !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                && !IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                && !census_hook(hook),
            "{hook}"
        );
    }
    // FLOATBATCH: the four left k-rust's list and the census list together, and none is a census
    // hook, before (`census_hook` excludes k-rust's list) or after.
    for hook in K_RUST_MIXED_FORMAT_ROW_HOOKS {
        assert!(
            !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                && !IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                && !census_hook(hook),
            "{hook}"
        );
    }
    // floatrows: its hooks were on no list before, and none is a census hook, so their leaving
    // at the decided t143 rows moves no definition-level status either.
    for hook in K_RUST_FLOATROWS_HOOKS {
        assert!(
            !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                && !K_RUST_GAP_K1_HOOKS.contains(&hook)
                && !K_RUST_GAP_K2_HOOKS.contains(&hook)
                && !census_hook(hook),
            "{hook}: floatrows adds the hook and moves none into the census"
        );
    }
    // G9 and the silent points: each hook they removed was a K2 hook, and none an A1 or another's.
    for hook in K_RUST_SILENT_POINT_HOOKS {
        assert!(
            K_RUST_GAP_K2_HOOKS.contains(&hook)
                && !K_RUST_GAP_A1_HOOKS.contains(&hook)
                && !K_RUST_LIST_OFF_RANGE_HOOKS.contains(&hook),
            "{hook}"
        );
    }
    // The decided String rows: each hook they removed was a K2 hook, and none another's.
    for hook in K_RUST_STRING_ROWS_HOOKS {
        assert!(
            K_RUST_GAP_K2_HOOKS.contains(&hook)
                && !K_RUST_GAP_A1_HOOKS.contains(&hook)
                && !K_RUST_LIST_OFF_RANGE_HOOKS.contains(&hook)
                && !K_RUST_SILENT_POINT_HOOKS.contains(&hook),
            "{hook}"
        );
    }
    // rel66: the hook it removed was a K2 hook, and none another's.
    for hook in K_RUST_STRING_TOKEN_ROW_HOOKS {
        assert!(
            K_RUST_GAP_K2_HOOKS.contains(&hook)
                && !K_RUST_GAP_A1_HOOKS.contains(&hook)
                && !K_RUST_LIST_OFF_RANGE_HOOKS.contains(&hook)
                && !K_RUST_SILENT_POINT_HOOKS.contains(&hook)
                && !K_RUST_STRING_ROWS_HOOKS.contains(&hook),
            "{hook}"
        );
    }
    // DECPART: the hook it removed was a K2 hook, and none another's; it is on none of kink's
    // lists and no census hook, before or after, so no definition-level status moves.
    for hook in K_RUST_DECODEBYTES_ROW_HOOKS {
        assert!(
            K_RUST_GAP_K2_HOOKS.contains(&hook)
                && !K_RUST_GAP_A1_HOOKS.contains(&hook)
                && !K_RUST_LIST_OFF_RANGE_HOOKS.contains(&hook)
                && !K_RUST_SILENT_POINT_HOOKS.contains(&hook)
                && !K_RUST_STRING_ROWS_HOOKS.contains(&hook)
                && !K_RUST_STRING_TOKEN_ROW_HOOKS.contains(&hook)
                && !K_RUST_STATED_DOMAIN_HOOKS.contains(&hook),
            "{hook}"
        );
        assert!(
            !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                && !IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                && !RUN_LIST_HOOKS.contains(&hook)
                && !census_hook(hook),
            "{hook}"
        );
    }
    for hook in K_RUST_LIST_OFF_RANGE_HOOKS {
        assert!(
            K_RUST_GAP_K2_HOOKS.contains(&hook) && !K_RUST_GAP_A1_HOOKS.contains(&hook),
            "{hook}"
        );
    }
    // GAP A1: each hook it removed was named before, by the census list or by K1.
    for hook in K_RUST_GAP_A1_HOOKS {
        assert!(
            K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook)
                || K_RUST_GAP_K1_HOOKS.contains(&hook),
            "{hook}"
        );
    }
    // GAP K2: none of its hooks is a census hook.
    for hook in K_RUST_GAP_K2_HOOKS {
        assert!(
            !census_hook(hook),
            "{hook}: K2 moves no hook into the census"
        );
    }
    // GAP K1: no K1 hook is a census hook. The Float conversions and roots never were, RTB2-1
    // took the crypto hooks out and definition-exclusion v11 the byte conversions, whose map the
    // registry decided then and KCore's text settles since T461ROWS (`SETTLED_BYTE_CONVERSIONS`).
    for hook in K_RUST_GAP_K1_HOOKS {
        assert!(
            !census_hook(hook),
            "{hook}: K1 moves no hook into the census, RTB2-1 and v11 took the rest out"
        );
    }
    let all = K_RUST_IMPLEMENTATION_CHOSEN_HOOKS
        .iter()
        .copied()
        .chain(DOMAINS_OPEN_HOOKS.iter().map(|(hook, _, _)| *hook))
        .chain(BUILTIN_OPEN_HOOKS.iter().map(|(_, hook, _, _)| *hook))
        .chain(UNDOCUMENTED_EVALUATED_HOOKS.iter().copied())
        .collect::<Vec<_>>();
    assert_eq!(IMPLEMENTATION_CHOSEN_HOOKS, all.as_slice());
    assert_eq!(
        all.iter().collect::<BTreeSet<_>>().len(),
        all.len(),
        "each hook once"
    );
    // Re-pin L-1: the census is a superset of the one judged at 501f18b9 (a hook that left it
    // would let a definition that reads it be compared), but the hooks a judged change took out:
    // since rtb2 RTB2-1 the crypto hooks k-rust's contract determines, since definition-exclusion
    // v11 the byte conversions whose map the registry decides, since rel22 `signFloat`, a
    // decided point a run records, since FLOATBATCH the four mixed-format arithmetic hooks, a
    // decided point a run records, since PENDROWS `Base2String`, whose letter case is a decided
    // point a run records and which off its radix domain has no value in every model, since
    // T523MINMAX `minFloat` and `maxFloat`, which pick no value anywhere, and no
    // other (`RangeMap`'s `choice`, off from the RANGEMAP sweep, is back since rel25 as a k-rust
    // class).
    let census = IMPLEMENTATION_CHOSEN_HOOKS
        .iter()
        .copied()
        .collect::<BTreeSet<_>>();
    let at_501f18b9 = CENSUS_AT_501F18B9.into_iter().collect::<BTreeSet<_>>();
    let crypto = K_RUST_CRYPTO_CONTRACT_HOOKS
        .iter()
        .copied()
        .collect::<BTreeSet<_>>();
    assert_eq!(crypto.len(), 20);
    assert!(crypto.is_subset(&at_501f18b9));
    let decided = SETTLED_BYTE_CONVERSIONS
        .into_iter()
        .chain(K_RUST_NAN_LITERAL_HOOKS)
        .chain(K_RUST_MIXED_FORMAT_ROW_HOOKS)
        .chain(K_RUST_RADIX_STRING_HOOKS)
        .chain(K_RUST_MIN_MAX_HOOKS)
        .collect::<BTreeSet<_>>();
    assert!(decided.is_subset(&at_501f18b9));
    assert_eq!(
        census,
        at_501f18b9
            .difference(&crypto)
            .copied()
            .collect::<BTreeSet<_>>()
            .difference(&decided)
            .copied()
            .collect::<BTreeSet<_>>()
    );
    assert_eq!(
        census.len(),
        CENSUS_AT_501F18B9.len() - crypto.len() - decided.len()
    );
}

/// The byte conversions definition-exclusion v11 took off the census: KCore's registry decided
/// their map then (row `bytes-string-char-map`, latin1), and since T461ROWS KCore's text settles
/// it (kk:t461-bytes-string-char-map, latin1; `the_text_settles_the_byte_conversions_map`).
const SETTLED_BYTE_CONVERSIONS: [&str; 2] = ["BYTES.string2bytes", "BYTES.bytes2string"];

/// `RangeMap`'s `choice` at two or more keys since k-rust rel25: KCore's registry decides `rest`
/// for which key (row `rangemap-choice-which-key`, a departure), and a default-mode run takes
/// krust's own pick, the least bound key, recorded by name as `least-first`, which no choice of the
/// row admits, so a leaf that rests on it is an open-point leaf; k-rust classes the value `item`
/// (`chosen_value`), so the hook is k-rust's own, judged by the run's list, no census hook and no
/// run-list hook. The rows of the empty map and of a key or a range stay decided defaults, read
/// through k-rust's by-name lookup, so kink reads no registry text of its own. From the RANGEMAP
/// sweep until rel25 k-rust took no value at two or more keys and the hook was on no list.
#[test]
fn rangemap_choice_at_several_keys_is_krusts_pick_and_a_k_rust_class() {
    use k_rust_backend::open_point::{Choice, Parameter};
    for (row, default) in [
        ("rangemap-choice-empty", "empty-no-value"),
        ("rangemap-choice-key-or-range", "choice-key"),
        ("rangemap-choice-which-key", "rest"),
    ] {
        let parameter = Parameter::named(row).expect("the registry row");
        assert!(
            matches!(parameter.choice, Choice::Default(d) if d == default),
            "{row}"
        );
    }
    let which = Parameter::named("rangemap-choice-which-key").expect("the registry row");
    assert!(
        !which.choice.admits("least-first"),
        "krust's pick is admitted"
    );
    let hook = "RANGEMAP.choice";
    assert!(K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook));
    assert!(IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook));
    assert!(!RUN_LIST_HOOKS.contains(&hook));
    assert!(!census_hook(hook));
    assert!(K_RUST_EVALUATED_HOOKS.contains(&hook));
}

/// `RangeMap`'s `keys_list` and `values` since k-rust's RANGEMAP remainder (6917770fdd).
/// - At two or more entries that are not all one term, domains.md states no order (628-631,
///   646-649), and kk:t566-rangemap-keys-list-values rules that each order is a value, with no
///   registry point.
/// - k-rust classes that value `rangemap-order`, which names no row and cites t566.
/// - A default-mode execution takes krust's ascending order and marks it on the run's list; a
///   strict one, and every evaluation outside an execution, leaves the application unevaluated
///   as a defined value.
///
/// So the hooks are k-rust's own, judged by the run's list. They are no census hooks, no
/// run-list hooks (no longer unevaluated), and no kink-side domains.md hooks.
#[test]
fn rangemap_keys_list_and_values_are_a_k_rust_class() {
    use k_rust_backend::builtin::ChosenClass;
    assert_eq!(ChosenClass::RangeMapOrder.name(), "rangemap-order");
    assert_eq!(
        ChosenClass::RangeMapOrder.ruling(),
        Some("kk:t566-rangemap-keys-list-values")
    );
    for hook in ["RANGEMAP.keys_list", "RANGEMAP.values"] {
        assert!(K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook), "{hook}");
        assert!(IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook), "{hook}");
        assert!(!RUN_LIST_HOOKS.contains(&hook), "{hook}");
        assert!(
            !DOMAINS_OPEN_HOOKS.iter().any(|(open, _, _)| *open == hook),
            "{hook}"
        );
        assert!(!census_hook(hook), "{hook}");
        assert!(K_RUST_EVALUATED_HOOKS.contains(&hook), "{hook}");
    }
}

/// `Float2String` (no format) since k-rust's Float conversions (ed912ba901).
/// - domains.md says only that the string is "determined by the backend" (1801-1804), and
///   kk:t471-float2string-spelling rules that `Float2String(F)` is exactly one string of Float's
///   syntax that `String2Float` reads back as `F`, the text naming none, with no registry point.
/// - k-rust classes that string `float-spelling`, which names no row and cites t471.
/// - A default-mode execution takes krust's canonical text wherever it writes one and marks it on
///   the run's list; a strict one, and every evaluation outside an execution, leaves the
///   application unevaluated as a defined value (at a zero token a strict run stops first at
///   `float-zero-literal-sign`).
///
/// So the hook is k-rust's own, judged by the run's list. It is no census hook, no run-list hook
/// (no longer unevaluated), and no kink-side domains.md hook. `Float2String` with a format
/// (`STRING.floatFormat`) has no evaluator and stays both.
#[test]
fn float2string_is_a_k_rust_class_float_spelling() {
    use k_rust_backend::builtin::ChosenClass;
    assert_eq!(ChosenClass::FloatSpelling.name(), "float-spelling");
    assert_eq!(
        ChosenClass::FloatSpelling.ruling(),
        Some("kk:t471-float2string-spelling")
    );
    let hook = "STRING.float2string";
    assert!(K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook));
    assert!(IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook));
    assert!(!RUN_LIST_HOOKS.contains(&hook));
    assert!(!DOMAINS_OPEN_HOOKS.iter().any(|(open, _, _)| *open == hook));
    assert!(!census_hook(hook));
    assert!(K_RUST_EVALUATED_HOOKS.contains(&hook));
    let format = "STRING.floatFormat";
    assert!(RUN_LIST_HOOKS.contains(&format));
    assert!(
        DOMAINS_OPEN_HOOKS
            .iter()
            .any(|(open, _, _)| *open == format)
    );
    assert!(!K_RUST_EVALUATED_HOOKS.contains(&format));
}

/// `String2JSON` and `JSON2String` since k-rust's JSON conversions (krust-json-hooks 25b9d89b13,
/// 6025197032, 960230c20e).
/// - `json.md` names no layout of the text `JSON2String` gives and no reading of a JSON number by
///   `String2JSON`, and kk:t475-json-string-conversions rules that each has one value no sentence
///   names where it has one: a term at a string written in valid JSON, a string at a term JSON's
///   syntax has a string for. kk:t805-json-valid-text-edges rules the same at valid JSON's edges
///   (a repeated name, a lone surrogate escape, a number beyond binary64). No registry row reads
///   any of these values.
/// - k-rust classes them `json-term`, `json-edge-term` (citing t805) and `json-text`, which name
///   no row. A default-mode execution takes krust's value and marks it on the run's list; a
///   strict one, and every evaluation outside an execution, leaves the application unevaluated
///   as a defined value.
/// - At a string not written in valid JSON `String2JSON` has no value (t475 (6)): the text's
///   `\bottom`, recorded by no row and marked by no class (KK-REG rel51 dropped the departure
///   row string2json-invalid-json). At a term JSON's syntax has no string for (`Infinity`,
///   `NaN`, an entry standing alone, ...) `JSON2String` reads the decided point
///   json2string-non-json-term (kk:t795, `converted`), recorded, and its string is `json-text`.
///
/// So both hooks are k-rust's own, judged by the run's list: a run that needs a JSON value is
/// excluded as `implementation-chosen-value` where the class fires, where it was
/// `unsupported-hook` while k-rust had no evaluator. Neither is a census hook, a run-list hook or
/// a kink-side `json.md` hook any more, and the census set is unchanged (both were run-list
/// hooks). `json.md` stays a pinned builtin file.
#[test]
fn json_conversions_are_k_rust_classes() {
    use k_rust_backend::builtin::ChosenClass;
    for (class, name, ruling) in [
        (
            ChosenClass::JsonTerm,
            "json-term",
            "kk:t475-json-string-conversions",
        ),
        (
            ChosenClass::JsonEdgeTerm,
            "json-edge-term",
            "kk:t805-json-valid-text-edges",
        ),
        (
            ChosenClass::JsonText,
            "json-text",
            "kk:t475-json-string-conversions",
        ),
    ] {
        assert_eq!(class.name(), name);
        assert_eq!(class.ruling(), Some(ruling), "{name}");
    }
    for hook in ["JSON.string2json", "JSON.json2string"] {
        assert!(K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook), "{hook}");
        assert!(IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook), "{hook}");
        assert!(!RUN_LIST_HOOKS.contains(&hook), "{hook}");
        assert!(
            !BUILTIN_OPEN_HOOKS
                .iter()
                .any(|(_, open, _, _)| *open == hook),
            "{hook}"
        );
        assert!(!census_hook(hook), "{hook}");
        assert!(K_RUST_EVALUATED_HOOKS.contains(&hook), "{hook}");
    }
    assert!(BUILTIN_FILES.iter().any(|(file, _)| *file == "json.md"));
}

/// definition-exclusion v11's premise: the map between a byte and a character is determined, each
/// byte the character whose code point is its value, each character of code point at most 255 the
/// byte of its value. At v11 KCore's registry decided it (row `bytes-string-char-map`,
/// `status = "decided"`, default `latin1`; this test was
/// `the_registry_decides_the_byte_conversions_map` and checked that row). Since KCore's T461ROWS
/// the text settles it: `kk:t461-bytes-string-char-map` states latin1, and the row is dropped,
/// since a settled point has no reading for a row to decide. This test checks that no row names
/// the map, through k-rust's own by-name lookup of a parameter's decision (the one kink-native's
/// `reading_decided` uses, which k-rust holds to the registry), so kink reads no registry text of
/// its own, and checks the lists. If a row for it comes back, the point is reopened and the pair
/// goes back on the census. That k-rust evaluates exactly that map (`Bytes2String` of the byte
/// 0xe9 is "é", `String2Bytes` of "é" the byte 0xe9, recording no reading, and `String2Bytes` of
/// "Ā", U+0100, to which the map gives no byte, no value but an entry on the run's
/// `unsupportedHooks`) is `run_facts.rs`'s `the_decided_bytes_string_map_is_judged_per_run`. If
/// k-rust's evaluation leaves that map, the pair goes back on the census too.
#[test]
fn the_text_settles_the_byte_conversions_map() {
    assert!(
        k_rust_backend::open_point::Parameter::named("bytes-string-char-map").is_none(),
        "a registry row for kk:t461-bytes-string-char-map: the point is reopened"
    );
    for hook in SETTLED_BYTE_CONVERSIONS {
        assert!(!IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook), "{hook}");
        assert!(!census_hook(hook), "{hook}");
        assert!(K_RUST_EVALUATED_HOOKS.contains(&hook), "{hook}");
    }
}

/// The hooks GAP K1 added to k-rust's `chosen_value`, whose classes kink's census has not
/// adopted yet (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_GAP_K1_HOOKS: [&str; 20] = [
    "KRYPTO.bn128add",
    "KRYPTO.bn128mul",
    "KRYPTO.bn128ate",
    "KRYPTO.bn128valid",
    "KRYPTO.bn128g2valid",
    "BYTES.string2bytes",
    "BYTES.bytes2string",
    "KRYPTO.keccak256",
    "HASH.keccak256",
    "KRYPTO.sha256",
    "HASH.sha256",
    "KRYPTO.sha3256",
    "HASH.sha3_256",
    "KRYPTO.ripemd160",
    "HASH.ripemd160",
    "KRYPTO.ecdsaPubKey",
    "KRYPTO.ecdsaRecover",
    "SECP256K1.ecdsaRecover",
    "FLOAT.float2int",
    "FLOAT.root",
];

/// The hooks GAP A1 removed from k-rust's `chosen_value`, whose values the amendments AM-1, AM-2
/// and AM-3 of k-rust's `docs/amendments.md`, and k-rust's console contract, determine
/// (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_GAP_A1_HOOKS: [&str; 13] = [
    "IO.read",
    "KRYPTO.bn128valid",
    "KRYPTO.bn128g2valid",
    "BYTES.string2bytes",
    "BYTES.bytes2string",
    "KRYPTO.keccak256",
    "HASH.keccak256",
    "KRYPTO.sha256",
    "HASH.sha256",
    "KRYPTO.sha3256",
    "HASH.sha3_256",
    "KRYPTO.ripemd160",
    "HASH.ripemd160",
];

/// The hooks G9 removed from k-rust's `chosen_value`: off its domain each is the open point
/// `list-off-range`, decided `no-value`, which a default-mode run records and at which a strict
/// run stops (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_LIST_OFF_RANGE_HOOKS: [&str; 3] = ["LIST.update", "LIST.range", "LIST.updateAll"];

/// The hooks the unregistered silent points (k-rust `b4879e4fb`) removed from k-rust's
/// `chosen_value`: `ordChar` off one code point, the open point `chr-ord-off-range` until
/// KCore's CHRROWS and since then no value by `kk:t174-chr-off-range`'s text, and
/// `replaceAtBytes` at a negative index whose end is an index is refused as unsupported
/// (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_SILENT_POINT_HOOKS: [&str; 2] = ["STRING.ord", "BYTES.replaceAt"];

/// The hooks the decided String rows (k-rust `a9298024b9`, `8e2546db62`, `96fa98522a`) removed
/// from k-rust's `chosen_value`: `substrString` of an empty range strictly inside, and
/// `findString` and `rfindString` from a start off the haystack, each now a decided registry row
/// that a strict run stops at and a default-mode run records
/// (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_STRING_ROWS_HOOKS: [&str; 3] = ["STRING.substr", "STRING.find", "STRING.rfind"];

/// The K2 hooks k-rust's PENDROWS (krust-pending-settled `14cc9741d0`) removed from
/// `chosen_value`'s scoped `\bottom` arm: `String2Int` off INT's syntax, and `String2Base` off its
/// radix's digits, at a radix outside `2..36` or (on the reach premise, t466 (8)(b)) of `""`,
/// have no value in every model, off the domains their sentences state
/// (kk:t466-string-int-conversions-off-syntax, kk:t173-string2base-sign),
/// so the evaluators answer `Undefinedness::Stated`, which no arm classifies; the pending rows
/// string-to-int-off-syntax and radix-conversion-off-domain are dropped
/// (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_STATED_DOMAIN_HOOKS: [&str; 2] = ["STRING.string2int", "STRING.string2base"];

/// The hook PENDROWS removed from `chosen_value` and kink took off
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` and so off `IMPLEMENTATION_CHOSEN_HOOKS`: `Base2String`
/// at a radix outside `2..36` has no value in every model (t466 (6)), and its letter case, the
/// arm that put it on the list at KINK-17/2, is the decided row base2string-letter-case since
/// krust-decided-hook-readings. It was on the census list at 501f18b9, so the census is that one
/// less it (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_RADIX_STRING_HOOKS: [&str; 1] = ["STRING.base2string"];

/// The hook KCore's rel66 (row string-to-token-no-element, kk:t529-string2token-hooked-sort,
/// decided `unnamed-element`) removed from k-rust's `chosen_value`: `String2Token` of a text that
/// names no element of its hooked sort, at a partial declaration, was classified `outside-domain`
/// and is now that decided registry row, which a strict run stops at and a default-mode run
/// records (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_STRING_TOKEN_ROW_HOOKS: [&str; 1] = ["STRING.string2token"];

/// The hook that left `chosen_value`'s scoped `\bottom` arm, its last, with k-rust's DECPART
/// (`b07d841e2a`, which moved the points; the arm, dead since, went at `f9e2159dc5` with the
/// pending row decode-bytes-undecodable): `decodeBytes` of Bytes that encode no String was an
/// undescribed `\bottom`, classified `outside-domain`, and is now, at every declaration, the
/// point of the registry rows decodebytes-ill-formed-input
/// (kk:t541-decodebytes-ill-formed) and decodebytes-partial-code-unit
/// (kk:t542-decodebytes-partial-code-unit), decided `no-value`, which a strict run stops at and a
/// default-mode run records (`implementation_chosen_hooks_are_k_rusts`). Since POSTQ55 (a8's ruling
/// Q55 (a2)) t542 is settled and its row gone: a trailing partial code unit is a stated `\bottom`,
/// no class and no reading, so the hook is still off the classifier's set.
const K_RUST_DECODEBYTES_ROW_HOOKS: [&str; 1] = ["BYTES.decodeBytes"];

/// The hook k-rust rel22 (KCore's row float-nan-literal-identity, kk:t90-float-literal-forms,
/// point nan-literal-identity, decided `one-positive-nan`) removed from k-rust's `chosen_value`:
/// `signFloat` of a NaN, its arm and `float::nan_sign` gone, the class `nan-sign` with them. Each
/// such application is now a decided registry point, which a strict run stops at and a
/// default-mode run, as kink's are, takes and records; a run that read it carried the mark and
/// was excluded by its list, and now goes on under the recorded reading. kink re-derived its
/// lists from it: the hook is off `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` and so off
/// `IMPLEMENTATION_CHOSEN_HOOKS` (`src/exclusion.rs`), and the census, which never read it, is
/// the 501f18b9 one less it (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_NAN_LITERAL_HOOKS: [&str; 1] = ["FLOAT.sign"];

/// The hooks k-rust's FLOATBATCH (krust-floatbatch-2, `8c9ea5786b`, `c25b674599`) took out of
/// `chosen_value`'s reach: `+Float`, `-Float`, `*Float` and `/Float` over two formats are the
/// decided point `float-arith-mixed-formats` (kk:t145-float-arith-two-formats, `some-value`),
/// which a strict run stops at and a default-mode run takes, records and leaves unevaluated, so
/// the class `float-destination` no longer fires for them (`float::mixed_destination` answers
/// `None` at a hook of `MIXED_FORMAT_HOOKS`). kink re-derived its lists from it: the four are off
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` and `IMPLEMENTATION_CHOSEN_HOOKS` (`src/exclusion.rs`),
/// and the census, which never read them, is the 501f18b9 one less them
/// (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_MIXED_FORMAT_ROW_HOOKS: [&str; 4] =
    ["FLOAT.add", "FLOAT.sub", "FLOAT.mul", "FLOAT.div"];

/// The hooks k-rust's T523MINMAX lanes took out of `chosen_value`: `minFloat` and `maxFloat`.
/// Over two formats (kk:t821-float-max-min-formats, settled) the value is the selected operand
/// where the finite values differ, and one of the two data, unnamed and no open point, at one
/// value, so the class `float-destination` and `float::mixed_destination` went; at a format's
/// two zeros (kk:t814-float-max-min-zero (4), settled) the value is a zero whose sign the text
/// does not state, one datum of the two and no open point, so the class `signed-zero` and
/// `float::signed_zeros` went. k-rust leaves each such application unevaluated, defined, and
/// picks nothing. kink re-derived its lists from it: the two are off
/// `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS` and `IMPLEMENTATION_CHOSEN_HOOKS` (`src/exclusion.rs`),
/// and the census, which never read them (they were k-rust classes, judged by a run's list), is
/// the 501f18b9 one less them (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_MIN_MAX_HOOKS: [&str; 2] = ["FLOAT.min", "FLOAT.max"];

/// The hooks floatrows (k-rust `d5ed006fc3`, krust t143) added to k-rust's `chosen_value`: the
/// marked `rest` rows of `kk:t143-float-special-operands`, `absFloat`, `--Float` and `floorFloat`
/// of an infinity (`outside-domain`) and `absFloat` and `--Float` of a NaN (`nan-sign`); its
/// `/Float` and `-Float` rows widen hooks already named. The census has not adopted them
/// (`implementation_chosen_hooks_are_k_rusts`). The decided t143 rows removed them from
/// `chosen_value` again: each such application is now a decided registry reading.
const K_RUST_FLOATROWS_HOOKS: [&str; 3] = ["FLOAT.abs", "FLOAT.neg", "FLOAT.floor"];

/// The hooks GAP K2 added to k-rust's `chosen_value` (its `outside-domain` `\bottom`s, and the
/// `outside-domain` values of `replaceAtBytes`, `substrString`, `findString` and `rfindString`),
/// beside `STRING.base2string`, which its `letter-case` arm already named; the census has not
/// adopted them (`implementation_chosen_hooks_are_k_rusts`).
const K_RUST_GAP_K2_HOOKS: [&str; 12] = [
    "BYTES.decodeBytes",
    "BYTES.replaceAt",
    "STRING.substr",
    "STRING.find",
    "STRING.rfind",
    "STRING.ord",
    "STRING.string2int",
    "STRING.string2base",
    "STRING.string2token",
    "LIST.update",
    "LIST.range",
    "LIST.updateAll",
];

/// `IMPLEMENTATION_CHOSEN_HOOKS` at k-rust 501f18b9 (K-in-K2 main 71ab7d0), in its order then.
const CENSUS_AT_501F18B9: [&str; 88] = [
    "MAP.keys_list",
    "MAP.values",
    "SET.set2list",
    "MAP.choice",
    "SET.choice",
    "FLOAT.add",
    "FLOAT.sub",
    "FLOAT.mul",
    "FLOAT.div",
    "FLOAT.min",
    "FLOAT.max",
    "FLOAT.sign",
    "BYTES.string2bytes",
    "BYTES.bytes2string",
    "STRING.base2string",
    "STRING.float2string",
    "STRING.floatFormat",
    "STRING.category",
    "STRING.directionality",
    "STRING.uuid",
    "INT.rand",
    "INT.srand",
    "RANGEMAP.choice",
    "RANGEMAP.keys_list",
    "RANGEMAP.values",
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
    "IO.read",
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
    "SUBSTITUTION.substOne",
    "SUBSTITUTION.substMany",
    "UNIFICATION.renameVariables",
    "UNIFICATION.variables",
    "UNIFICATION.metaVariables",
    "UNIFICATION.variablesMap",
    "UNIFICATION.rename",
    "UNIFICATION.freezeVariables",
    "UNIFICATION.unifiable",
    "JSON.json2string",
    "JSON.string2json",
    "TIMER.timerStart",
    "TIMER.timerStop",
    "FFI.call",
    "FFI.call_variadic",
    "FFI.address",
    "FFI.alloc",
    "FFI.bytes_address",
    "FFI.read",
    "FFI.write",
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

/// Re-pin R0c deliverable 2 (R0b review 1 major 2): every kink-side census hook is one whose
/// value `k-rust/builtin/domains.md` leaves to the backend, the implementation or the
/// environment. For each, the cited lines of domains.md at the pinned k-rust say so (the phrase
/// is in them), and domains.md declares the hook. The file's digest is pinned: a re-pin that
/// changes the prelude text sweeps it again (`trust.md` "What a kill trusts"; handoff R0c lists each
/// hook with its lines).
///
/// Re-pin R1-PINS (kink27): k-rust 0da031036 is the only change to domains.md since the last
/// sweep. It adds two definedness rules to `INT-SYMBOLIC-KORE` (lines 1395 and 1398): `divInt`
/// is defined where its divisor is nonzero and `bitRangeInt` where its offset and length are
/// nonnegative, each together with its operands. Both state a domain the file already gives
/// (divInt's "Division by zero is `#False`", and `bitRangeInt`'s defining equation through
/// `>>Int` and `<<Int`, whose negative amounts are `#False`), declare no hook and change no hook's
/// text, so no value becomes open or fixed: the open hooks are the same, and each citation after
/// line 1394 moved by two lines.
///
/// Re-pin GAP A0 (k-rust docs/amendments.md): the two rules' lines end with the comment
/// `// k-rust: AM-10` naming their amendment. A comment is no K text, so no hook, no declaration
/// and no line moved: the open hooks and every citation here are as before.
///
/// Re-pin GAP AM-12 (k-rust docs/amendments.md): three definedness rules follow AM-10's in
/// `INT-SYMBOLIC-KORE` (lines 1399-1401, marked `// k-rust: AM-12`): `^Int` is defined where its
/// exponent is nonnegative or its base is 1 or -1, `^%Int` where moreover its modulus is nonzero,
/// and `log2Int` where its argument is positive, each together with its operands. Each states a
/// domain the file already gives (the power of two integers, an integer exactly there; "equal in
/// value to `(A ^Int B) %Int C`", with `%Int` by zero `#False`; "Log base 2 of zero or a negative
/// number is `#False`"), declares no hook and changes no hook's text, so no value becomes open or
/// fixed: the open hooks are the same, and each citation after line 1398 moved by three lines.
///
/// Re-pin GAP W8a (k-rust docs/amendments.md): the five definedness rules of AM-10 and AM-12
/// moved, unchanged and still marked, out of `INT-SYMBOLIC-KORE` into a module
/// `INT-SYMBOLIC-KORE-AMENDMENTS` after the file's last line, which `INT-SYMBOLIC-KORE` imports on
/// its last `imports` line (`imports private BOOL  imports INT-SYMBOLIC-KORE-AMENDMENTS`). The
/// module adds no declaration and the rules state what they stated, so no value becomes open or
/// fixed: the open hooks are the same, and every line of the file before the module is the pinned
/// release's line of the same number, so each citation after line 1394 moved back by five to it.
#[test]
fn domains_md_leaves_these_hook_values_open() {
    let path = k_rust_backend().join("../k-rust/builtin/domains.md");
    let text = std::fs::read_to_string(&path).unwrap();
    assert_eq!(
        kink_patch::sha256(text.as_bytes()).to_string(),
        "0c415c4b19c39743949f50a7bde193f413e74e8eb4cbfa92b529efb5bd531293",
        "domains.md changed: sweep it again for hook values it leaves open"
    );
    let lines = text.lines().collect::<Vec<_>>();
    for (hook, range, phrase) in DOMAINS_OPEN_HOOKS {
        let (first, last) = range.split_once('-').unwrap();
        let (first, last) = (
            first.parse::<usize>().unwrap(),
            last.parse::<usize>().unwrap(),
        );
        let cited = lines[first - 1..last].join(" ");
        assert!(
            cited.contains(phrase),
            "{hook}: domains.md:{range} does not say {phrase:?}"
        );
        assert!(
            text.contains(&format!("hook({hook})")) || text.contains(&format!("hook({hook}),")),
            "{hook} is not a domains.md hook"
        );
    }
    // Each kink-side hook, once, and none of k-rust's own.
    let kink = DOMAINS_OPEN_HOOKS
        .iter()
        .map(|(hook, _, _)| *hook)
        .collect::<BTreeSet<_>>();
    assert_eq!(kink.len(), DOMAINS_OPEN_HOOKS.len());
    assert!(
        kink.iter()
            .all(|hook| !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(hook))
    );
    // Deliverable 8 rests on `encodeBytes` with a named encoding: domains.md names its
    // encodings (line 2012), so it is not on the list. definition-exclusion v11: domains.md names
    // no map for `String2Bytes`/`Bytes2String` (2089-2095), but KCore's registry decided it then,
    // and since T461ROWS KCore's text settles it (`the_text_settles_the_byte_conversions_map`), so
    // the pair is no longer on the list.
    for hook in SETTLED_BYTE_CONVERSIONS {
        assert!(!kink.contains(hook), "{hook}");
        assert!(text.contains(&format!("hook({hook})")), "{hook}");
    }
    assert!(lines[2011].contains("using `UTF-8`"), "{}", lines[2011]);
    assert!(!IMPLEMENTATION_CHOSEN_HOOKS.contains(&"BYTES.encodeBytes"));
}

/// The builtin files k-rust 501f18b9 ships (`k-rust/builtin`), each with its digest: a re-pin
/// that adds, removes or changes one sweeps it again for hook values it leaves open.
///
/// Re-pin GAP A0 (k-rust docs/amendments.md): `domains.md` as above; in `kast.md` the prose
/// paragraph before module `DEFAULT-LAYOUT` moved into amendment AM-9, and the module's two
/// regex lines end with the comment `// k-rust: AM-9`. Neither declares or changes a hook.
///
/// Re-pin GAP AM-12: `domains.md` as above (three added definedness rules, no hook changed).
///
/// Re-pin GAP W8a: `domains.md` as above (the five added rules moved to a module after the file's
/// last line, no hook changed).
const BUILTIN_FILES: [(&str, &str); 9] = [
    (
        "domains.md",
        "0c415c4b19c39743949f50a7bde193f413e74e8eb4cbfa92b529efb5bd531293",
    ),
    (
        "ffi.md",
        "9715ca4b6424dc2d2c7145b356dd78138350d8ac7b7d42bd735b909582efa6aa",
    ),
    (
        "json.md",
        "f167dae52f2fb2cc0f87631b93b0bb5425f5f8adeb61d666126ddae25e6d12fa",
    ),
    (
        "kast.md",
        "e65a09f95173bc32fcd433d7d732d67a3d4b51bbc797665f5315921a7cdf9b86",
    ),
    (
        "prelude.md",
        "60abd2e7ee255b202dd95f50f760ab09b71a78547454d99a8a3d0fc33020172c",
    ),
    (
        "rat.md",
        "685711fa32c16b27f4e4e9da20b2a9ea0d2a63a7dba566eba711e35dde31fd03",
    ),
    (
        "substitution.md",
        "c7e3fe10066a8b0cb8dcfd60c2b8e9bda78914b1e8d488ceeeacd16f231e293e",
    ),
    (
        "timer.md",
        "4b718e4ac1929f5bf9ccdb1f27a7998870c5105aeaeb300358a8a1fc601605e4",
    ),
    (
        "unification.k",
        "4a6fc7b72406d14a26c584366e8395b93071f6377ca8ca44aeba3edea5da8dbd",
    ),
];

/// Every hook `hook(NAME)` a builtin file's text declares, with whether that declaration is
/// `impure`.
fn declared_hooks(text: &str) -> Vec<(String, bool)> {
    text.lines()
        .filter_map(|line| {
            let start = line.find("hook(")? + "hook(".len();
            let end = line[start..].find(')')? + start;
            Some((line[start..end].to_owned(), line.contains("impure")))
        })
        .collect()
}

/// Re-pin R0c-fix-1 deliverable 2 (R0c review 1 major 3): decision 1's sweep covers every builtin
/// file k-rust ships, not only domains.md. The file set and each file's digest are pinned. Each
/// `BUILTIN_OPEN_HOOKS` entry's cited lines say what it cites, and its file declares the hook.
/// Every hook the non-domains files declare is on the census list or named here as fixed by its
/// file; every hook any builtin file declares `impure` is on the list or named here, with the
/// reason its value is fixed (domains.md's sweep, pinned by
/// `domains_md_leaves_these_hook_values_open`, covers the rest of domains.md).
#[test]
fn builtin_files_leave_these_hook_values_open() {
    let dir = k_rust_backend().join("../k-rust/builtin");
    let mut names = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect::<Vec<_>>();
    names.sort();
    assert_eq!(
        names,
        BUILTIN_FILES.map(|(name, _)| name.to_owned()),
        "k-rust's builtin files changed: sweep them again"
    );
    let texts = BUILTIN_FILES
        .iter()
        .map(|(name, digest)| {
            let text = std::fs::read_to_string(dir.join(name)).unwrap();
            assert_eq!(
                kink_patch::sha256(text.as_bytes()).to_string(),
                *digest,
                "{name} changed: sweep it again for hook values it leaves open"
            );
            (*name, text)
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    for (file, hook, range, phrase) in BUILTIN_OPEN_HOOKS {
        let text = &texts[file];
        let lines = text.lines().collect::<Vec<_>>();
        let (first, last) = range.split_once('-').unwrap();
        let (first, last) = (
            first.parse::<usize>().unwrap(),
            last.parse::<usize>().unwrap(),
        );
        assert!(
            lines[first - 1..last].join(" ").contains(phrase),
            "{hook}: {file}:{range} does not say {phrase:?}"
        );
        assert!(
            declared_hooks(text)
                .iter()
                .any(|(declared, _)| declared == hook),
            "{hook} is not a {file} hook"
        );
        assert!(IMPLEMENTATION_CHOSEN_HOOKS.contains(hook));
    }
    // Hooks whose value their file fixes, each with the reason.
    let fixed = [
        ("FFI.free", "ffi.md:178 \"The function returns `.K`\""),
        (
            "BUFFER.empty",
            "domains.md: the empty StringBuffer (impure for mutability)",
        ),
        ("IO.log", "domains.md:2660-2690: returns `.K` (returnsUnit)"),
        (
            "IO.logString",
            "domains.md:2660-2690: returns `.K` (returnsUnit)",
        ),
        (
            "IO.traceTerm",
            "domains.md:2660-2690: returns `.K` (returnsUnit)",
        ),
        ("K.K", "kast.md: a sort hook, no value"),
        ("K.KItem", "kast.md: a sort hook, no value"),
        ("KVAR.KVar", "substitution.md: a sort hook, no value"),
        (
            "STRING.string2token",
            "substitution.md:51 String2KVar: the KVar token spelled by the string",
        ),
    ];
    let listed = |hook: &str| {
        IMPLEMENTATION_CHOSEN_HOOKS.contains(&hook) || fixed.iter().any(|(h, _)| *h == hook)
    };
    for (name, text) in &texts {
        for (hook, impure) in declared_hooks(text) {
            if *name == "domains.md" {
                assert!(
                    !impure || listed(&hook),
                    "domains.md: impure {hook} unswept"
                );
            } else if *name == "rat.md" {
                // Rational arithmetic in the canonical form rat.md states; Rat2Float rounds as
                // IEEE 754, as the other Float hooks.
                assert!(
                    hook.starts_with("RAT.") || hook == "FLOAT.rat2float",
                    "rat.md: {hook}"
                );
                assert!(!impure, "rat.md: impure {hook}");
            } else {
                assert!(listed(&hook), "{name}: {hook} unswept");
            }
        }
    }
    // The fresh-value judgement rests on kast.md's wording: `!X` is only distinct.
    assert!(
        texts["kast.md"]
            .contains("refer to a unique value of the specified sort which is distinct from any")
    );
}

/// Every hook k-rust 501f18b9's builtin dispatch evaluates: each hook literal written before a
/// match arm's `=>` or `|` in k-rust-backend `src/builtin.rs` and `src/builtin/**/*.rs`, and
/// (hook-modules HM-13) each name its default hook table serves, `hook_table::default_table_names`.
///
/// k-rust `83dd8e9b0b` added the seven `BYTES` MInt variants: the dispatch evaluates
/// `BYTES.getMInt`, `BYTES.lengthMInt`, `BYTES.padLeftMInt`, `BYTES.padRightMInt`,
/// `BYTES.replaceAtMInt`, `BYTES.substrMInt` and `BYTES.updateMInt`, which answer through their
/// Int operations' code. Each is declared by a `hook(..)` attribute of the shipped `domains.md`
/// (its sections "Bytes update", "Bytes lookup", "Bytes substring", "Multiple bytes update",
/// "Bytes padding" and "Bytes length", beside its `Int` form), so each is documented: none joins
/// `UNDOCUMENTED_EVALUATED_HOOKS`, and the census list is unchanged
/// (`evaluated_hooks_no_builtin_file_documents_are_open` checks both). Their open points are the
/// Int variants' and t538's `bytes-mint-argument-signedness`, how an argument's bits are read as
/// an integer, which a run reads and records per run, not a class.
/// k-rust 91dfa947e3 added nine `RANGEMAP` observers (`choice`, `concat`, `elementRng`,
/// `find_range`, `in_keys`, `inclusion`, `lookup`, `lookupOrDefault`, `size`), whose open points
/// are KCore's `rangemap-*` rows, every one decided and recorded on the run; `keys_list` and
/// `values` stayed unevaluated, on the run list (`choice`: `rangemap_choice_at_several_keys_is_krusts_pick_and_a_k_rust_class`).
/// k-rust's RANGEMAP remainder (krust-rangemap-remainder d079a27f4f, 6917770fdd) added eight more,
/// leaving `.RangeMap` the only `RANGEMAP` hook without an evaluator then. Their points, all recorded on
/// the run:
/// - `updateRng`, `removeRng`, `difference`, `updateAll` and `removeAll` compute the bindings
///   their sentences state.
///   - At an improper range, `updateRng` is the decided `rangemap-update-improper-range`
///     (`update-no-value`).
///   - At an improper range `removeRng` and `removeAll` give `M`, which t717 (2) settles. Until
///     KCore's rel51 they met `rangemap-remove-improper-range`, decided `rest`, where a
///     default-mode run took krust's pick `remove-unchanged` and recorded it as krust's. rel51
///     dropped that row, so no point is recorded there now.
///   - An update contiguous to a range of one value is the decided
///     `rangemap-adjacent-keys-and-size` (`merged`).
/// - `keys` is determined at every map (a `Set`).
/// - `keys_list` and `values` are k-rust's class `rangemap-order` at two or more entries that are
///   not all one term (kk:t566-rangemap-keys-list-values), judged by the run's list
///   (`rangemap_keys_list_and_values_are_a_k_rust_class`).
///
/// All eight are documented by domains.md's `RangeMap` section, so none joins
/// `UNDOCUMENTED_EVALUATED_HOOKS`.
/// k-rust's krust-rangemap-unevaluated-subterm (22ac11ef71) evaluates `RANGEMAP.unit`, the last
/// one. A ground writing of a range map (`.RangeMap`, `R r|-> V` at a proper range, and the
/// concatenation of non-overlapping ground maps) stands as the normal form of the map it denotes:
/// defined, and never constructor-like, since two writings may denote one map. So no end that
/// holds one is data, and kink's data judgement reads no difference of writings as a kill.
/// Matching and unification compare two writings by the maps they denote, an undecided pair
/// being indeterminate, never final. Its value is determined (the empty map), so it joins neither
/// `UNDOCUMENTED_EVALUATED_HOOKS` nor the census.
/// k-rust b96573e3ad added `FFI.free`, evaluated only where its declaration's result sort
/// cannot hold `.K`, the value `ffi.md` states (178): there it answers kk:t207's
/// hook-at-declared-sort at (7) through the open point, recorded on the run (no value under the
/// decided `hook-carries`); at `SortK` or a sort above it, it stays unevaluated as before. It is
/// declared by `hook(FFI.free)` (ffi.md:181) and its file fixes its value (the `fixed` list of
/// `builtin_files_leave_these_hook_values_open`), so it joins neither
/// `UNDOCUMENTED_EVALUATED_HOOKS` nor the census.
/// k-rust's Float conversions (krust-float-conversion e32059f110, ed912ba901) added the two
/// `STRING` conversions with `Float`:
/// - `String2Float` reads its argument as a literal is read, so at a string of Float's syntax its
///   value is determined (the term that literal loads as). Off that syntax it has no value,
///   settled by `kk:t470-string2float-off-syntax` (KCore's rel51 dropped the row
///   `string2float-off-syntax`): k-rust reads the application as `\bottom` in every reading
///   mode, recording no reading and never stopping a strict run. A signed point-led mantissa
///   (`+.5`, `-.5`, the row `float-literal-forms`, which this build has no rule for) and a
///   suffix with a field of 0 or 1 are the unsupported-hook outcome.
/// - `Float2String` is k-rust's class `float-spelling` wherever it writes a string
///   (kk:t471-float2string-spelling), judged by the run's list
///   (`float2string_is_a_k_rust_class_float_spelling`).
///
/// Both are documented by domains.md's `String` section, so neither joins
/// `UNDOCUMENTED_EVALUATED_HOOKS`. `Float2String` with a format (`STRING.floatFormat`) stays
/// unevaluated, on the run list.
/// k-rust's MInt and List remainder (krust-mint-list 194dc5aa1c) added ten:
/// - `MINT.pow`, `round`, `smax`, `smin`, `umax`, `umin` and `MInt2bytes`, whose values
///   domains.md's sentences state (kk:t560-mint-min-max, t561-mint-pow, t562-mint-round,
///   t473-mint-bytes-conversion). Where a `total` declaration gives one value no sentence names
///   (`roundMInt` at one width, `MInt2Bytes` off 256 bits, a width of 0), the application is left
///   unevaluated, as before.
/// - `LIST.getMInt`, `updateMInt` and `sizeMInt`. Off what their prose states, they meet the
///   decided registry row `list-mint-variants-off-range` (t456, policy `unsigned-index-else-none`),
///   which a default-mode run records.
///
/// None of them is a class in `chosen_value`, which this change leaves byte-identical. Each is
/// declared in domains.md, so none joins `UNDOCUMENTED_EVALUATED_HOOKS` or the census.
/// `MINT.sext` and `MINT.bytes2MInt`, which no sentence describes (t563, t473 (3)), stay
/// unevaluated.
///
/// k-rust's JSON conversions (krust-json-hooks 25b9d89b13, 6025197032, 960230c20e) added the two
/// `JSON` hooks, `JSON.string2json` and `JSON.json2string`, k-rust's classes `json-term`,
/// `json-edge-term` and `json-text` wherever they give a value, judged by the run's list
/// (`json_conversions_are_k_rust_classes`). Both are declared in `json.md`, so neither joins
/// `UNDOCUMENTED_EVALUATED_HOOKS` or the census. The set was first scraped short of them: a
/// lone quote in the new `ChosenClass::JsonText` documentation desynced `dispatch_arm_hooks`,
/// which now drops comment lines.
///
/// k-rust's FLOATBATCH (krust-floatbatch-2, 2026-11-30; `59c68bee24`, `74a3970bf6`,
/// `1fb46419a6`, `c25b674599`) added three:
/// - `FLOAT.rem` (`%Float`), now evaluated: off its NOT_EVALUATED list. Over one format its
///   value is the one `domains.md` states (1556-1558, "rounding the quotient of the two floats to
///   the nearest integer", `f - n*g`, settled kk:t536, its tie the even quotient, settled
///   kk:t146), always a datum of the format, so no rounding is read; its special operands are the
///   five decided rows of kk:t809, which a default-mode run takes and records and a strict run
///   stops at. None is a class: `chosen_value` is byte-identical
///   (`implementation_chosen_hooks_are_k_rusts`), so nothing of it is k-rust's pick.
/// - `FLOAT.pow` and `FLOAT.atan2` (`^Float`, `atan2Float`), scraped from the dispatch's
///   `float::power_or_arctangent` arm, which reads the two operands only to find two formats, the
///   decided point `float-arith-mixed-formats` (kk:t145, `some-value`): a default-mode run records
///   it and leaves the application unevaluated, a strict run stops. At one format both stay on
///   k-rust's NOT_EVALUATED list (the dispatch answers `NotImplemented`), so a run that needs such
///   a value lists it on `unsupportedHooks`. Neither takes a value on any route, so neither is a
///   class or a census hook.
///
/// k-rust's FLOATPOW (krust-floatpow) moved `FLOAT.pow` off NOT_EVALUATED: its arm is now
/// `float::power` (`FLOAT.atan2`'s `float::arctangent`), which at one format gives the datum
/// kk:t535-float-pow-exact (settled) states where the real power of two positive operands is the
/// value of a datum of their format (`2.0 ^Float 3.0` is `8.0`), reading no point, and answers
/// `NotImplemented` elsewhere. Its stated value is no pick, so it is still no class; it is
/// declared in `domains.md`, so no census hook either.
/// All three are declared in `domains.md`, so none joins `UNDOCUMENTED_EVALUATED_HOOKS` or the
/// census.
///
/// k-rust's BYTESHOOKS (krust-byteshooks, `17286806a7`) added two, both declared and valued in
/// `domains.md` (2095, 2167), so neither joins `UNDOCUMENTED_EVALUATED_HOOKS` or the census:
/// `BYTES.memset`, valued where its run lies inside `dest` and `v` in -128..127 and refused with
/// its rows elsewhere, and `BYTES.bytes2hex`, valued where every digit is 0 to 9 and left
/// unevaluated at a digit a to f, whose case no sentence names (no chosen value).
///
/// k-rust's RAT2FLOAT (krust-rat2float) added `FLOAT.rat2float`, declared in `rat.md` (226) and
/// valued by the file, as the other Float hooks: the rational rounded to the nearest
/// representable value, ties to even (kk:t537-rat2float-nearest), a pair at a non-positive
/// denominator read as its quotient (kk:t827). Above the range it is the open point
/// rat2float-above-range, whose reading the run records (an open point, not a chosen value), so
/// it joins neither `UNDOCUMENTED_EVALUATED_HOOKS`, the census, nor the implementation-chosen list.
///
/// k-rust's FLOATNAN (`6d53ddb2b6`, landed with FLOATMERGE, main 5d3dc0ab8f) added nine,
/// scraped from the dispatch's `float::undescribed_unary` arm: `FLOAT.exp`, `sin`, `cos`,
/// `atan`, `log`, `tan`, `asin`, `acos` and `exponent`. All nine stay on k-rust's own
/// NOT_EVALUATED list (`builtin/evaluated.rs`): the arm gives no value on any route. A NaN
/// operand takes the declaration reading, the application left unevaluated (a NaN is no number,
/// so no sentence names a value there); a finite nonzero operand of exp, sin, cos or atan reads
/// row float-exp-sin-cos-atan-rounding, whose `nearest-even` leaves the application unevaluated
/// with a value krust does not compute (`ValueUncomputed`), and a strict run stops at the row;
/// every other operand answers `NotImplemented`. A reading the run records is an open point, not
/// a chosen value, so none is a class; each is declared in `domains.md`, so none joins
/// `UNDOCUMENTED_EVALUATED_HOOKS` or the census.
const K_RUST_EVALUATED_HOOKS: [&str; 252] = [
    "BOOL.and",
    "BOOL.andThen",
    "BOOL.eq",
    "BOOL.implies",
    "BOOL.ne",
    "BOOL.not",
    "BOOL.or",
    "BOOL.orElse",
    "BOOL.xor",
    "BYTES.bytes2hex",
    "BYTES.bytes2int",
    "BYTES.bytes2string",
    "BYTES.concat",
    "BYTES.decodeBytes",
    "BYTES.empty",
    "BYTES.encodeBytes",
    "BYTES.get",
    "BYTES.getMInt",
    "BYTES.int2bytes",
    "BYTES.length",
    "BYTES.lengthMInt",
    "BYTES.memset",
    "BYTES.padLeft",
    "BYTES.padLeftMInt",
    "BYTES.padRight",
    "BYTES.padRightMInt",
    "BYTES.replaceAt",
    "BYTES.replaceAtMInt",
    "BYTES.reverse",
    "BYTES.string2bytes",
    "BYTES.substr",
    "BYTES.substrMInt",
    "BYTES.update",
    "BYTES.updateMInt",
    "FFI.free",
    "FLOAT.abs",
    "FLOAT.acos",
    "FLOAT.add",
    "FLOAT.asin",
    "FLOAT.atan",
    "FLOAT.atan2",
    "FLOAT.ceil",
    "FLOAT.cos",
    "FLOAT.div",
    "FLOAT.eq",
    "FLOAT.exp",
    "FLOAT.exponent",
    "FLOAT.exponentBits",
    "FLOAT.float2int",
    "FLOAT.floor",
    "FLOAT.ge",
    "FLOAT.gt",
    "FLOAT.int2float",
    "FLOAT.isNaN",
    "FLOAT.le",
    "FLOAT.log",
    "FLOAT.lt",
    "FLOAT.max",
    "FLOAT.maxValue",
    "FLOAT.min",
    "FLOAT.minValue",
    "FLOAT.mul",
    "FLOAT.neg",
    "FLOAT.pow",
    "FLOAT.precision",
    "FLOAT.rat2float",
    "FLOAT.rem",
    "FLOAT.root",
    "FLOAT.round",
    "FLOAT.sign",
    "FLOAT.sin",
    "FLOAT.sub",
    "FLOAT.tan",
    "FLOAT.trunc",
    "HASH.keccak256",
    "HASH.ripemd160",
    "HASH.sha256",
    "HASH.sha3_256",
    "INT.abs",
    "INT.add",
    "INT.and",
    "INT.bitRange",
    "INT.ediv",
    "INT.emod",
    "INT.eq",
    "INT.ge",
    "INT.gt",
    "INT.le",
    "INT.log2",
    "INT.lt",
    "INT.max",
    "INT.min",
    "INT.mul",
    "INT.ne",
    "INT.not",
    "INT.or",
    "INT.pow",
    "INT.powmod",
    "INT.shl",
    "INT.shr",
    "INT.signExtendBitRange",
    "INT.sub",
    "INT.tdiv",
    "INT.tmod",
    "INT.xor",
    "IO.getc",
    "IO.logString",
    "IO.putc",
    "IO.read",
    "IO.write",
    "JSON.json2string",
    "JSON.string2json",
    "KEQUAL.eq",
    "KEQUAL.ite",
    "KEQUAL.ne",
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
    "LIST.concat",
    "LIST.element",
    "LIST.get",
    "LIST.getMInt",
    "LIST.in",
    "LIST.make",
    "LIST.range",
    "LIST.size",
    "LIST.sizeMInt",
    "LIST.unit",
    "LIST.update",
    "LIST.updateAll",
    "LIST.updateMInt",
    "MAP.choice",
    "MAP.concat",
    "MAP.difference",
    "MAP.element",
    "MAP.in_keys",
    "MAP.inclusion",
    "MAP.keys",
    "MAP.keys_list",
    "MAP.lookup",
    "MAP.lookupOrDefault",
    "MAP.remove",
    "MAP.removeAll",
    "MAP.size",
    "MAP.unit",
    "MAP.update",
    "MAP.updateAll",
    "MAP.values",
    "MINT.MInt2bytes",
    "MINT.add",
    "MINT.and",
    "MINT.ashr",
    "MINT.bitwidth",
    "MINT.eq",
    "MINT.integer",
    "MINT.lshr",
    "MINT.mul",
    "MINT.ne",
    "MINT.neg",
    "MINT.not",
    "MINT.or",
    "MINT.pow",
    "MINT.round",
    "MINT.sdiv",
    "MINT.sge",
    "MINT.sgt",
    "MINT.shl",
    "MINT.sle",
    "MINT.slt",
    "MINT.smax",
    "MINT.smin",
    "MINT.srem",
    "MINT.sub",
    "MINT.svalue",
    "MINT.udiv",
    "MINT.uge",
    "MINT.ugt",
    "MINT.ule",
    "MINT.ult",
    "MINT.umax",
    "MINT.umin",
    "MINT.urem",
    "MINT.uvalue",
    "MINT.xor",
    "RANGEMAP.choice",
    "RANGEMAP.concat",
    "RANGEMAP.difference",
    "RANGEMAP.elementRng",
    "RANGEMAP.find_range",
    "RANGEMAP.in_keys",
    "RANGEMAP.inclusion",
    "RANGEMAP.keys",
    "RANGEMAP.keys_list",
    "RANGEMAP.lookup",
    "RANGEMAP.lookupOrDefault",
    "RANGEMAP.removeAll",
    "RANGEMAP.removeRng",
    "RANGEMAP.size",
    "RANGEMAP.unit",
    "RANGEMAP.updateAll",
    "RANGEMAP.updateRng",
    "RANGEMAP.values",
    "SECP256K1.ecdsaRecover",
    "SET.choice",
    "SET.concat",
    "SET.difference",
    "SET.element",
    "SET.in",
    "SET.inclusion",
    "SET.intersection",
    "SET.list2set",
    "SET.set2list",
    "SET.size",
    "SET.union",
    "SET.unit",
    "STRING.base2string",
    "STRING.chr",
    "STRING.concat",
    "STRING.countAllOccurrences",
    "STRING.eq",
    "STRING.find",
    "STRING.float2string",
    "STRING.ge",
    "STRING.gt",
    "STRING.int2string",
    "STRING.le",
    "STRING.length",
    "STRING.lt",
    "STRING.ne",
    "STRING.ord",
    "STRING.replaceAll",
    "STRING.rfind",
    "STRING.string2base",
    "STRING.string2float",
    "STRING.string2int",
    "STRING.string2token",
    "STRING.substr",
    "STRING.token2string",
    "SUBSTITUTION.substMany",
    "SUBSTITUTION.substOne",
];

/// The hook literals of match arms in `text`: a `"NAMESPACE.name"` literal followed, after
/// spaces, by `=>` or `|`.
///
/// Lines that are comments (`//`, `///`, `//!` after their indentation) are dropped first: the
/// scan pairs quotes in order, so a lone `"` in prose desyncs every pair after it and hides the
/// arms that follow. It did at krust-json-hooks 25b9d89b13, whose `ChosenClass::JsonText`
/// documentation ("a string escaping only `"`, `\` and the control characters") hid every arm
/// after it in `builtin.rs` (the `BOOL` hooks, `INT.add`, `KEQUAL.eq`, ...). A comment holds no
/// match arm, so dropping it loses none. A quote in a code line outside a string literal (a
/// `'"'` char literal, a trailing comment) would still desync the scan; a changed evaluated set
/// then fails the comparison below and is read again.
fn dispatch_arm_hooks(text: &str) -> BTreeSet<String> {
    let code = text
        .lines()
        .filter(|line| !line.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n");
    let mut hooks = BTreeSet::new();
    let mut rest = code.as_str();
    while let Some(start) = rest.find('"') {
        let after = &rest[start + 1..];
        let Some(end) = after.find('"') else { break };
        let literal = &after[..end];
        let tail = after[end + 1..].trim_start();
        let (namespace, name) = literal.split_once('.').unwrap_or(("", ""));
        if !namespace.is_empty()
            && namespace
                .chars()
                .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
            && namespace.starts_with(|c: char| c.is_ascii_uppercase())
            && !name.is_empty()
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            && (tail.starts_with("=>") || tail.starts_with('|'))
        {
            hooks.insert(literal.to_owned());
        }
        rest = &after[end + 1..];
    }
    hooks
}

/// Every `hook(NAMESPACE.name)` attribute in `text`, however many a line holds (`smt-hook(..)`
/// is not one: its argument has no namespace).
fn hook_attributes(text: &str) -> BTreeSet<String> {
    text.match_indices("hook(")
        .filter_map(|(at, _)| {
            let start = at + "hook(".len();
            let end = text[start..].find(')')? + start;
            let hook = &text[start..end];
            let (namespace, name) = hook.split_once('.')?;
            (!namespace.is_empty()
                && namespace
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
                && !name.is_empty()
                && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
            .then(|| hook.to_owned())
        })
        .collect()
}

/// Re-pin R0c-fix-2 deliverable 7 (R0c-fix-1 review minor): a hook k-rust evaluates that no
/// builtin file it ships documents has a value the definition does not specify, so it is on the
/// census list (`UNDOCUMENTED_EVALUATED_HOOKS`). The evaluated set is the union of what
/// k-rust-backend's dispatch source evaluates (every hook literal of a match arm in `builtin.rs`
/// and `builtin/`) and what its default hook table serves
/// (`k_rust_backend::hook_table::default_table_names`), and it is pinned, so a re-pin that adds
/// an evaluated hook, by either route, fails here; the documented set is every `hook(..)` the
/// builtin files declare.
///
/// hook-modules HM-13: a hook leaves the dispatch's match arms when its provider moves onto the
/// default table (HM-10e, the `KRYPTO`, `HASH` and `SECP256K1` names), so the evaluated set takes
/// the table's names as well as the scrape; a hook evaluated by either route is judged the same.
///
/// rtb2 RTB2-1: the twenty such hooks, the `KRYPTO`, `HASH` and `SECP256K1` ones, are documented
/// by k-rust's crypto contract (`K_RUST_CRYPTO_CONTRACT_HOOKS`, which `census.rs`
/// `the_krypto_reference_is_k_rusts_crypto_contract` checks is the inventory's `[crypto]`
/// `implemented` list), which determines their values but the `outside-domain` ones a run
/// marks, so they left the census and `UNDOCUMENTED_EVALUATED_HOOKS` is empty. The derivation
/// stays fail-closed: an evaluated hook that no builtin file documents and that is not one of the
/// contract's lands on the census list, or this test fails.
///
/// hook-modules HM-41b: the set pinned here is what k-rust's build evaluates, its dispatch and
/// its default table. A hook a module serves is evaluated only on a definition loaded with a
/// table that serves it, and is judged by that table (`provided_hook`), not by this list: its
/// values are the module's, described by the module's entries, which a kill through it trusts
/// (`the_evaluated_set_of_a_definition_takes_the_names_its_table_serves`).
#[test]
fn evaluated_hooks_no_builtin_file_documents_are_open() {
    let backend = k_rust_backend().join("src");
    let mut files = vec![backend.join("builtin.rs")];
    let mut pending = vec![backend.join("builtin")];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "rs") {
                files.push(path);
            }
        }
    }
    let evaluated = files
        .iter()
        .flat_map(|path| dispatch_arm_hooks(&std::fs::read_to_string(path).unwrap()))
        .chain(k_rust_backend::hook_table::default_table_names().map(str::to_owned))
        .collect::<BTreeSet<_>>();
    assert_eq!(
        evaluated,
        K_RUST_EVALUATED_HOOKS
            .iter()
            .map(|hook| (*hook).to_owned())
            .collect::<BTreeSet<_>>(),
        "k-rust's evaluated hooks changed: sweep them again"
    );
    let dir = k_rust_backend().join("../k-rust/builtin");
    let documented = BUILTIN_FILES
        .iter()
        .flat_map(|(name, _)| hook_attributes(&std::fs::read_to_string(dir.join(name)).unwrap()))
        .collect::<BTreeSet<_>>();
    let undocumented = evaluated
        .difference(&documented)
        .cloned()
        .collect::<BTreeSet<_>>();
    let contract = K_RUST_CRYPTO_CONTRACT_HOOKS
        .iter()
        .map(|hook| (*hook).to_owned())
        .collect::<BTreeSet<_>>();
    assert!(contract.is_subset(&undocumented), "{contract:?}");
    assert_eq!(
        undocumented
            .difference(&contract)
            .cloned()
            .collect::<BTreeSet<_>>(),
        UNDOCUMENTED_EVALUATED_HOOKS
            .iter()
            .map(|hook| (*hook).to_owned())
            .collect::<BTreeSet<_>>()
    );
    for hook in UNDOCUMENTED_EVALUATED_HOOKS {
        assert!(IMPLEMENTATION_CHOSEN_HOOKS.contains(hook), "{hook}");
        assert!(census_hook(hook), "{hook}");
    }
    for hook in K_RUST_CRYPTO_CONTRACT_HOOKS {
        assert!(!IMPLEMENTATION_CHOSEN_HOOKS.contains(hook), "{hook}");
        assert!(!census_hook(hook), "{hook}");
    }
}

/// hook-modules HM-13: every name k-rust-backend's default hook table serves, aliases included,
/// is one of `K_RUST_EVALUATED_HOOKS`, so the table's half of the evaluated set above is swept.
/// Vacuous while the table is empty; binding once `KRYPTO`'s provider serves from it (HM-10e).
#[test]
fn default_table_hooks_are_evaluated_hooks() {
    for hook in k_rust_backend::hook_table::default_table_names() {
        assert!(K_RUST_EVALUATED_HOOKS.contains(&hook), "{hook} unswept");
    }
}

// --- provided hooks (hook-modules HM-41b): hooks a definition's own hook table serves ---

/// The toy provider's `TOY.twice`: `2 * N` of an `Int` literal, determined.
fn toy_twice(
    readings: &[k_rust_hooks::Reading],
    _: &mut dyn k_rust_hooks::StopPoll,
) -> Result<k_rust_hooks::Outcome, k_rust_hooks::Stopped> {
    use k_rust_hooks::{Outcome, Reading, Value};
    Ok(match readings {
        [Reading::Value(Value::Int(n))] => Outcome::Value(Value::Int(n + n)),
        _ => Outcome::NotApplicable,
    })
}

/// The toy provider's `TOY.pick`: its `Int` argument, a value of class `outside-domain` its entry
/// declares, with no alternative.
fn toy_pick(
    readings: &[k_rust_hooks::Reading],
    _: &mut dyn k_rust_hooks::StopPoll,
) -> Result<k_rust_hooks::Outcome, k_rust_hooks::Stopped> {
    use k_rust_hooks::{ChosenClass, Outcome, Reading, Value};
    Ok(match readings {
        [Reading::Value(Value::Int(n))] => Outcome::Chosen {
            value: Value::Int(n.clone()),
            class: ChosenClass::OutsideDomain,
            alternatives: Vec::new(),
        },
        _ => Outcome::NotApplicable,
    })
}

/// The toy provider's `KREFLECTION.getenv`: the string "toy" for every `String` literal,
/// determined.
fn toy_getenv(
    readings: &[k_rust_hooks::Reading],
    _: &mut dyn k_rust_hooks::StopPoll,
) -> Result<k_rust_hooks::Outcome, k_rust_hooks::Stopped> {
    use k_rust_hooks::{Outcome, Reading, Value};
    Ok(match readings {
        [Reading::Value(Value::String(_))] => Outcome::Value(Value::String("toy".to_owned())),
        _ => Outcome::NotApplicable,
    })
}

/// The names the toy provider serves, in order.
const TOY_HOOKS: [&str; 3] = ["KREFLECTION.getenv", "TOY.pick", "TOY.twice"];

/// k-rust's default hook table with a toy provider registered after its providers, as a
/// definition loaded with one hook module has it (k-rust `hook_modules`, krs-exec): it serves
/// `TOY` and `KREFLECTION`, a namespace no host reserves, by the entries [`TOY_HOOKS`].
fn toy_table() -> k_rust_hooks::HookTable {
    use k_rust_hooks::{BuiltinSort, ChosenClass, Entry, FnEntry, FnProvider, Kind};
    let int = || Kind::Sort(BuiltinSort::Int);
    let string = || Kind::Sort(BuiltinSort::String);
    let provider = FnProvider::new(
        "toy",
        ["TOY", "KREFLECTION"],
        [
            FnEntry::new(Entry::new("TOY.twice", vec![int()], int()), toy_twice),
            FnEntry::new(
                Entry::new("TOY.pick", vec![int()], int()).chosen(ChosenClass::OutsideDomain),
                toy_pick,
            ),
            FnEntry::new(
                Entry::new("KREFLECTION.getenv", vec![string()], string()),
                toy_getenv,
            ),
        ],
    )
    .expect("the toy manifest is valid");
    let mut table = k_rust_backend::hook_table::default_table();
    table
        .register(std::sync::Arc::new(provider))
        .expect("the toy provider serves no host namespace and none the default table serves");
    table
}

/// `testdata/k/hm/provided.k`, compiled admitting the namespace `TOY` beside the default ones,
/// and its encoded main module.
fn provided_fixture() -> (ValidatedDefinition, String) {
    let module = "PROVIDED".to_owned();
    let loaded = support::load_path(&support::dir().join("hm/provided.k"), &module);
    let options = CompileOptions {
        hook_namespaces: Some(
            k_rust::kompile::CompilationBackend::Rust.admitted_hook_namespaces(["TOY"]),
        ),
        ..CompileOptions::default()
    };
    let side = NativeValidator::bind(loaded, options)
        .compile_baseline()
        .unwrap_or_else(|e| panic!("provided: {e}"));
    (side, k_rust::kast::identifier::encode(&module))
}

/// A backend of `side` evaluated with `table`, its selected definition, and the exclusions read
/// from that definition, as `DefinitionExclusions::load_validated` reads them from a load with
/// the default table.
fn load_with(
    side: &ValidatedDefinition,
    module: &str,
    table: k_rust_hooks::HookTable,
) -> (
    Backend,
    std::sync::Arc<k_rust_backend::definition::BackendDefinition>,
    DefinitionExclusions,
) {
    let kore = parse_definition(&side.artifacts().definition_kore).unwrap();
    let mut backend = Backend::from_session(
        k_rust_backend::session::BackendSession::with_hook_table(kore.clone(), module, table),
        BackendOptions::default(),
        None,
    )
    .unwrap();
    let selected = backend.select_definition(None).unwrap();
    let exclusions = DefinitionExclusions::of(
        &kore,
        &selected,
        &side.compile_options().builtin_source_prefixes,
    );
    (backend, selected, exclusions)
}

/// One default run of `program` on `backend`.
fn run_on(backend: &mut Backend, program: Pattern) -> AdaptedExecution {
    ExecutionAdapter::with_profile(SolverProfile::BUILD)
        .execute(
            backend,
            &support::initial_state(program, "SortProg"),
            budget(),
        )
        .unwrap()
}

/// Whether every leaf of `execution` holds a domain value whose text is `value`, and there is
/// one.
fn ends_with_value(execution: &AdaptedExecution, value: &str) -> bool {
    !execution.leaves().is_empty()
        && execution.leaves().iter().all(|leaf| {
            let mut found = false;
            k_rust::kore::walk::for_each_post_order(&leaf.branch.state, |node| {
                found |= matches!(node, Pattern::DomainValue { value: held, .. }
                    if held.as_bytes() == value.as_bytes());
            });
            found
        })
}

/// Whether some leaf of `execution` holds an application of `symbol`.
fn holds_symbol(execution: &AdaptedExecution, symbol: &str) -> bool {
    execution.leaves().iter().any(|leaf| {
        let mut found = false;
        k_rust::kore::walk::for_each_post_order(&leaf.branch.state, |node| {
            found |= matches!(node, Pattern::Application { symbol: applied, .. }
                if applied.name == symbol);
        });
        found
    })
}

/// The hooks on the run's `unsupportedHooks` list.
fn unsupported(execution: &AdaptedExecution) -> Vec<String> {
    execution
        .facts()
        .unsupported_hooks
        .iter()
        .map(|entry| entry.hook.clone())
        .collect()
}

/// hook-modules HM-41b: what a definition's table serves is read from the table, as the host
/// serves it. On a load with the toy table every name the toy provider serves is provided
/// (`provided_hook`), and so is every name of the default table, whose providers come first; on
/// a load of the same definition with the default table none of the toy names is, nor, on
/// either, a name of a served namespace that no entry gives (`TOY.absent`) or a name of a host
/// namespace. The hooks a run of the definition evaluates are then the hooks k-rust's dispatch
/// evaluates (the dispatch scrape, which with the default table's names is
/// `K_RUST_EVALUATED_HOOKS`, pinned by `evaluated_hooks_no_builtin_file_documents_are_open`)
/// together with the definition's provided hooks: here exactly the toy names beyond k-rust's
/// own. None of them is on `UNDOCUMENTED_EVALUATED_HOOKS` or a census hook of the definition: a
/// provided hook's values are its provider's, which its entries describe (kink's `trust.md`).
#[test]
fn the_evaluated_set_of_a_definition_takes_the_names_its_table_serves() {
    on_a_big_stack(|| {
        let (side, module) = provided_fixture();
        let (_, served, served_exclusions) = load_with(&side, &module, toy_table());
        let (_, default, _) =
            load_with(&side, &module, k_rust_backend::hook_table::default_table());
        let provided = provided_hooks(&served)
            .map(str::to_owned)
            .collect::<BTreeSet<_>>();
        let expected = k_rust_backend::hook_table::default_table_names()
            .chain(TOY_HOOKS)
            .map(str::to_owned)
            .collect::<BTreeSet<_>>();
        assert_eq!(provided, expected);
        assert_eq!(
            provided_hooks(&default)
                .map(str::to_owned)
                .collect::<BTreeSet<_>>(),
            k_rust_backend::hook_table::default_table_names()
                .map(str::to_owned)
                .collect::<BTreeSet<_>>()
        );
        for hook in TOY_HOOKS {
            assert!(provided_hook(&served, hook), "{hook}");
            assert!(!provided_hook(&default, hook), "{hook}");
        }
        assert!(!provided_hook(&served, "TOY.absent"));
        assert!(!provided_hook(&served, "INT.add"));
        let evaluated = K_RUST_EVALUATED_HOOKS
            .iter()
            .map(|hook| (*hook).to_owned())
            .chain(provided_hooks(&served).map(str::to_owned))
            .collect::<BTreeSet<_>>();
        let k_rust = K_RUST_EVALUATED_HOOKS
            .iter()
            .map(|hook| (*hook).to_owned())
            .collect::<BTreeSet<_>>();
        assert_eq!(
            evaluated.difference(&k_rust).cloned().collect::<Vec<_>>(),
            TOY_HOOKS.map(str::to_owned)
        );
        for hook in TOY_HOOKS {
            assert!(!UNDOCUMENTED_EVALUATED_HOOKS.contains(&hook), "{hook}");
        }
        assert!(
            served_exclusions.implementation_chosen.is_empty(),
            "{:?}",
            served_exclusions.implementation_chosen
        );
        assert_eq!(served_exclusions.definition_exclusion(), None);
        // The census hooks are of host namespaces, which no table serves, so the census's
        // `provided_hook` condition excludes none of them on any load (v10 moves no census
        // verdict): what a provided hook takes off kink's lists is the initial-state check's.
        for hook in IMPLEMENTATION_CHOSEN_HOOKS {
            if census_hook(hook) {
                let namespace = hook.split_once('.').unwrap().0;
                assert!(
                    k_rust_backend::hook_table::HOST_NAMESPACES.contains(&namespace),
                    "{hook}"
                );
            }
        }
    });
}

/// hook-modules HM-41b: a hook a module serves is judged as `K_RUST_CRYPTO_CONTRACT_HOOKS` are.
/// A value whose outcome carries no class is the provider's, determined: `twice(3)` ends at
/// `done(6)` with no list entry and is judged, and so is `env("HOME")`, which ends at the
/// provider's "toy" although `KREFLECTION.getenv` is on kink's open lists (`RUN_LIST_HOOKS`),
/// whose premise, that a run takes no value of it, the provider ends. A test's initial state that
/// applies it is an initial-state exclusion on a load with the default table and none on a load
/// with the toy table. Loaded without the provider, the same definition leaves `toyTwice(3)` and
/// `toyEnv("HOME")` unevaluated on the run's `unsupportedHooks`, so that run is no evidence
/// (`unsupported-hook`): no kill rests on a project hook no module served.
#[test]
fn a_module_served_hook_is_determined_where_its_outcome_carries_no_class() {
    on_a_big_stack(|| {
        let (side, module) = provided_fixture();
        let (mut served_backend, served, served_exclusions) =
            load_with(&side, &module, toy_table());
        let (mut default_backend, default, default_exclusions) =
            load_with(&side, &module, k_rust_backend::hook_table::default_table());
        let twice = support::app("Lbltwice", vec![support::int(3)]);
        let env = parse_pattern(r#"Lblenv{}(\dv{SortString{}}("HOME"))"#).unwrap();
        let mut failures = Vec::new();
        for (name, program, value) in [
            ("twice(3)", twice.clone(), "6"),
            ("env", env.clone(), "toy"),
        ] {
            let execution = run_on(&mut served_backend, program);
            let listed = chosen(&execution);
            let exclusion = served_exclusions.run_exclusion(&execution);
            let ended = ends_with_value(&execution, value)
                && !holds_symbol(&execution, "LbltoyTwice")
                && !holds_symbol(&execution, "LbltoyEnv");
            eprintln!(
                "{name} served: {listed:?} {:?} {exclusion:?} ended {ended}",
                unsupported(&execution)
            );
            if !listed.is_empty()
                || !unsupported(&execution).is_empty()
                || exclusion.is_some()
                || !ended
            {
                failures.push(format!(
                    "{name} served: {listed:?} {:?} {exclusion:?} ended {ended}",
                    unsupported(&execution)
                ));
            }
        }
        for (name, program, hook) in [
            ("twice(3)", twice, "TOY.twice"),
            ("env", env, "KREFLECTION.getenv"),
        ] {
            let execution = run_on(&mut default_backend, program);
            let exclusion = default_exclusions.run_exclusion(&execution);
            eprintln!(
                "{name} unserved: {:?} {exclusion:?}",
                unsupported(&execution)
            );
            if unsupported(&execution) != [hook] || exclusion != Some(Exclusion::UnsupportedHook) {
                failures.push(format!(
                    "{name} unserved: {:?} {exclusion:?}",
                    unsupported(&execution)
                ));
            }
        }
        let seeded = support::initial_state(
            parse_pattern(
                r#"Lbldone{}(inj{SortString{}, SortKItem{}}(LbltoyEnv{}(\dv{SortString{}}("HOME"))))"#,
            )
            .unwrap(),
            "SortProg",
        );
        assert!(state_references_implementation_chosen(&default, &seeded));
        assert!(!state_references_implementation_chosen(&served, &seeded));
        assert!(failures.is_empty(), "{failures:#?}");
    });
}

/// hook-modules HM-41b: an outcome of a module-served hook that carries a class its entry
/// declares is taken by an execution and marked on the run's `implementationChosenValues` list
/// with the hook and the class, so the run is no evidence (`implementation-chosen-value`), as an
/// open crypto value is (`run_facts.rs` `every_crypto_open_value_is_judged_per_run`). The
/// definition that applies it is not excluded as a whole, and a test's initial state that applies
/// it is no initial-state exclusion: the state's normalization is part of the run, which marks
/// the value.
#[test]
fn a_module_served_hooks_chosen_outcome_is_marked_on_the_run_list() {
    on_a_big_stack(|| {
        let (side, module) = provided_fixture();
        let (mut backend, served, exclusions) = load_with(&side, &module, toy_table());
        assert_eq!(exclusions.definition_exclusion(), None);
        let execution = run_on(&mut backend, support::app("Lblpick", vec![support::int(3)]));
        let listed = chosen(&execution);
        let exclusion = exclusions.run_exclusion(&execution);
        eprintln!("pick(3): {listed:?} {exclusion:?}");
        assert_eq!(
            listed,
            [("TOY.pick".to_owned(), "outside-domain".to_owned())]
        );
        assert!(unsupported(&execution).is_empty());
        assert_eq!(exclusion, Some(Exclusion::ImplementationChosenValue));
        // The pick is taken: the run ends at `done(3)`, with no application of `toyPick` left.
        assert!(ends_with_value(&execution, "3"));
        assert!(!holds_symbol(&execution, "LbltoyPick"));
        let seeded = support::initial_state(
            parse_pattern(
                r#"Lbldone{}(inj{SortInt{}, SortKItem{}}(LbltoyPick{}(\dv{SortInt{}}("3"))))"#,
            )
            .unwrap(),
            "SortProg",
        );
        assert!(!state_references_implementation_chosen(&served, &seeded));
    });
}

/// The quoted strings of the Rust array literal `const {name}: ... = &[ ... ];` in `source`.
fn array_strings(source: &str, head: &str) -> Vec<String> {
    let start = source.find(head).unwrap_or_else(|| panic!("no {head}")) + head.len();
    let end = source[start..].find("\n];").expect("the array ends") + start;
    source[start..end]
        .split('"')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect()
}

/// The hooks of k-rust's test `unsupported_hook_positions.rs` `CASES`: the first string of each
/// `(hook, application)` entry, whether the entry is on one line or spread over several.
fn unsupported_hook_cases(source: &str) -> Vec<String> {
    let head = "pub const CASES: &[(&str, &str)] = &[";
    let start = source.find(head).expect("CASES") + head.len();
    let end = source[start..].find("\n];").expect("CASES ends") + start;
    let mut lines = source[start..end].lines().map(str::trim);
    let mut hooks = Vec::new();
    while let Some(line) = lines.next() {
        let entry = if line == "(" {
            lines.next().expect("an entry's hook")
        } else if let Some(rest) = line.strip_prefix('(') {
            rest
        } else {
            continue;
        };
        let hook = entry
            .strip_prefix('"')
            .and_then(|rest| rest.split('"').next())
            .unwrap_or_else(|| panic!("an entry starts with its hook: {entry}"));
        hooks.push(hook.to_owned());
    }
    hooks
}

/// KINK-CENSUS-RUNLIST (fz26): `RUN_LIST_HOOKS` is exactly the open hooks
/// (`IMPLEMENTATION_CHOSEN_HOOKS`) that k-rust cannot evaluate in an execute request, less those of
/// its `chosen_value` classes, derived from the k-rust source the workspace builds against:
/// - its hook capability inventory (`crates/k-rust/tests/fixtures/hook-capabilities.toml`, every
///   hook of the prelude and what it requires): `execution_only` (the console operations, which
///   need a console) and the `unsupported` groups (no evaluator);
/// - for an open hook the inventory does not hold (the builtin files the prelude does not require:
///   `substitution.md`, `unification.k`, `json.md`, `timer.md`, `ffi.md`), the evaluator's own
///   test: no evaluator for its namespace (`HookName::kind` is `Other`), or its name on
///   `NOT_EVALUATED` (k-rust-backend `builtin/evaluated.rs`).
///
/// For every open hook the inventory does hold, both readings agree. Every census hook has a
/// dispatch arm (`K_RUST_EVALUATED_HOOKS`), and a run-list hook has none unless it is a console
/// operation or on `NOT_EVALUATED` (an arm that answers unsupported, as `substMany`'s). What stays
/// in the census is exactly the hooks no builtin file documents (empty since rtb2 RTB2-1; the
/// `String2Bytes`/`Bytes2String` pair left it at definition-exclusion v11, its map decided by
/// KCore's registry then and settled by KCore's text since T461ROWS,
/// `the_text_settles_the_byte_conversions_map`): since kink27 R3-CENSUS-RUNLEVEL k-rust's `chosen_value` hooks are judged per run by
/// the run's `implementationChosenValues` list (`IO.read`, a console operation, by its
/// `unsupportedHooks` list where the request has no console), so each open hook is on exactly one
/// of the census, `RUN_LIST_HOOKS` and `K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`. Every run-list hook
/// is a case of k-rust's `unsupported_hook_positions.rs`, which checks the contract the list rests
/// on in each position (compatibility.md "Backend scope", the console paragraph, probed through
/// kink's run path below);
/// `IO.read` is a case there too.
#[test]
fn the_run_list_hooks_are_k_rusts_unevaluated_open_hooks() {
    use k_rust_backend::term::names::{HookName, HookNamespace};

    let backend = k_rust_backend();
    let inventory: toml::Value = toml::from_str(
        &std::fs::read_to_string(backend.join("../k-rust/tests/fixtures/hook-capabilities.toml"))
            .unwrap(),
    )
    .unwrap();
    let strings = |value: &toml::Value| {
        value
            .as_array()
            .unwrap()
            .iter()
            .map(|hook| hook.as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    let groups = |value: &toml::Value| {
        value
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|group| strings(&group["hooks"]))
            .collect::<Vec<_>>()
    };
    let execution_only = strings(&inventory["execution_only"])
        .into_iter()
        .collect::<BTreeSet<_>>();
    let unsupported = groups(&inventory["unsupported"])
        .into_iter()
        .chain(groups(&inventory["crypto"]["unsupported"]))
        .collect::<BTreeSet<_>>();
    let inventoried = strings(&inventory["implemented"])
        .into_iter()
        .chain(strings(&inventory["structural"]))
        .chain(groups(&inventory["equation_defined"]))
        .chain(strings(&inventory["crypto"]["implemented"]))
        .chain(execution_only.iter().cloned())
        .chain(unsupported.iter().cloned())
        .collect::<BTreeSet<_>>();
    assert_eq!(
        execution_only,
        BTreeSet::from(["IO.getc", "IO.putc", "IO.read", "IO.write"].map(str::to_owned))
    );
    let evaluated_rs = std::fs::read_to_string(backend.join("src/builtin/evaluated.rs")).unwrap();
    let not_evaluated = array_strings(&evaluated_rs, "const NOT_EVALUATED: &[&str] = &[")
        .into_iter()
        .collect::<BTreeSet<_>>();
    // The scrape reads the list (`Float2String` with a format is on it); `Float2String` with no
    // format left it at k-rust's Float conversions (`float2string_is_a_k_rust_class_float_spelling`).
    assert!(not_evaluated.contains("STRING.floatFormat"));
    assert!(!not_evaluated.contains("STRING.float2string"));
    // `JSON` is a namespace k-rust evaluates since its JSON conversions (krust-json-hooks
    // 25b9d89b13, `HookNamespace::Json`), and neither hook is on the list
    // (`json_conversions_are_k_rust_classes`).
    for hook in ["JSON.string2json", "JSON.json2string"] {
        assert!(!not_evaluated.contains(hook), "{hook}");
        assert_eq!(
            HookName::parse(hook).map(HookName::kind),
            Some(HookNamespace::Json),
            "{hook}"
        );
    }
    // k-rust's `evaluated::evaluates`, which is crate-private there.
    let evaluator_has_none = |hook: &str| {
        matches!(
            HookName::parse(hook).map(HookName::kind),
            None | Some(HookNamespace::Other)
        ) || not_evaluated.contains(hook)
    };
    let unevaluated = |hook: &str| {
        execution_only.contains(hook)
            || if inventoried.contains(hook) {
                assert_eq!(
                    unsupported.contains(hook),
                    evaluator_has_none(hook),
                    "{hook}: the inventory and the evaluator disagree"
                );
                unsupported.contains(hook)
            } else {
                evaluator_has_none(hook)
            }
    };
    let derived = IMPLEMENTATION_CHOSEN_HOOKS
        .iter()
        .copied()
        .filter(|hook| unevaluated(hook) && !K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.contains(hook))
        .collect::<Vec<_>>();
    assert_eq!(derived, RUN_LIST_HOOKS);
    for hook in RUN_LIST_HOOKS {
        assert!(!census_hook(hook), "{hook}");
        // A dispatch arm for one answers unsupported (`substMany`'s, which k-rust checks
        // `NOT_EVALUATED` against) or needs a console.
        assert!(
            execution_only.contains(*hook)
                || not_evaluated.contains(*hook)
                || !K_RUST_EVALUATED_HOOKS.contains(hook),
            "{hook} is evaluated"
        );
    }
    let census = IMPLEMENTATION_CHOSEN_HOOKS
        .iter()
        .copied()
        .filter(|hook| census_hook(hook))
        .collect::<BTreeSet<_>>();
    for hook in &census {
        assert!(
            execution_only.contains(*hook) || K_RUST_EVALUATED_HOOKS.contains(hook),
            "{hook} is not evaluated"
        );
    }
    assert_eq!(
        census,
        UNDOCUMENTED_EVALUATED_HOOKS
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
    );
    for hook in K_RUST_IMPLEMENTATION_CHOSEN_HOOKS {
        assert!(!census_hook(hook), "{hook}");
    }
    assert!(!census_hook("IO.read") && execution_only.contains("IO.read"));
    assert_eq!(
        census.len() + RUN_LIST_HOOKS.len() + K_RUST_IMPLEMENTATION_CHOSEN_HOOKS.len(),
        IMPLEMENTATION_CHOSEN_HOOKS.len()
    );
    // Every moved hook is a case of k-rust's per-position test.
    let cases = unsupported_hook_cases(
        &std::fs::read_to_string(backend.join("../k-rust/tests/all/unsupported_hook_positions.rs"))
            .unwrap(),
    );
    // 51 since k-rust b654198851: `RANGEMAP.choice` has an evaluator, so it is no case there, and
    // no run-list hook here (`rangemap_choice_at_several_keys_is_krusts_pick_and_a_k_rust_class`).
    // 49 since the RANGEMAP remainder: `keys_list` and `values` have evaluators too, so they are no
    // case and no run-list hook (`rangemap_keys_list_and_values_are_a_k_rust_class`).
    // 48 since k-rust's Float conversions: `Float2String` (no format) has an evaluator, so it is no
    // case and no run-list hook (`float2string_is_a_k_rust_class_float_spelling`).
    // 46 since k-rust's JSON conversions (krust-json-hooks 25b9d89b13): `String2JSON` and
    // `JSON2String` have evaluators, so they are no case and no run-list hook
    // (`json_conversions_are_k_rust_classes`).
    assert_eq!(cases.len(), 46, "{cases:?}");
    for hook in [
        "RANGEMAP.choice",
        "RANGEMAP.keys_list",
        "RANGEMAP.values",
        "STRING.float2string",
        "JSON.string2json",
        "JSON.json2string",
    ] {
        assert!(!cases.iter().any(|case| case == hook), "{hook}");
    }
    for hook in RUN_LIST_HOOKS {
        assert!(cases.iter().any(|case| case == hook), "{hook} has no case");
    }
    assert!(cases.iter().any(|case| case == "IO.read"));
}

/// KINK-CENSUS-RUNLIST (fz26): the k-rust behaviour `RUN_LIST_HOOKS` rests on,
/// `docs/compatibility.md` "Backend scope", the console paragraph (added by
/// K-RUST-CONSOLE-PIN): an execute request has no console, evaluates no console operation and no
/// hook without an evaluator, and lists an application of one whose value the run needs on
/// `unsupportedHooks`, wherever it sits. Pinned by the digest of the line without its newline
/// until the conversion below.
///
/// Re-pin kink27 R2-PIN-BY-ANCHOR: the passage is located by its anchor and opening
/// (`testdata/k/passage.rs`), not by line; its digest is unchanged, the passage found at 3ebd1f8f6
/// at line 117, where it was pinned.
///
/// GAP final fix round re-pin (text only): the line's first sentence (0e21af4d -> 997e7ef8, the
/// opening with it) now says what is determined given the files the request's console presents,
/// and points to k-rust's console contract; the sentences `RUN_LIST_HOOKS` rests on (an execute
/// request has no console, evaluates none of these hooks, and lists an application whose value
/// the run needs on `unsupportedHooks`) are byte-identical, so the run list reads the same.
///
/// Re-pin (text only, 997e7ef8 -> 98181af8): the execute request is named by the facade method
/// that remains, `Backend::execute_kore`, where it was named `Backend::execute`, which the facade
/// no longer has; the sentences `RUN_LIST_HOOKS` rests on are otherwise byte-identical, so the
/// run list reads the same.
///
/// Converted (pins are no evidence, the standing decision quoted in `tests/all/data.rs`: a digest of
/// k-rust text is a change trigger, never evidence, and is never bumped; when a pin moves, its
/// meaning is re-derived and the digest is replaced by a probe through krust of the behaviour
/// kink relies on). The digest moved at k-rust's Float conversions (krust-float-conversion
/// ed912ba901): the paragraph's example of a hook without an evaluator, `STRING.float2string`,
/// became `STRING.directionality`, since k-rust now evaluates `Float2String` (its string is the
/// class `float-spelling`, `float2string_is_a_k_rust_class_float_spelling`). Every other sentence
/// is byte-identical. Re-derived: what kink relies on is that a run kink requests (default mode,
/// no console) takes no value of a run-list hook without an evaluator, and lists an application
/// of one whose value the run needs on `unsupportedHooks`, so the run is excluded
/// (`unsupported-hook`) and no value of the hook steers it unrecorded. The probe runs
/// `testdata/k/noeval/noeval.k` the way kink runs (`ExecutionAdapter::execute`, the definition's
/// own exclusions): `directionalityChar("a")` needed in a right-hand side (`rhs`) and in a
/// `requires` (`cond`) lists `STRING.directionality`, alone, on the run's `unsupportedHooks`, notes
/// no class value, is `unsupported-hook`, and takes no value (no leaf holds a string the hook gave,
/// nor the `done(1)` the condition guards); the control `len("a")` reads an evaluated hook, ends at
/// `done(1)` and lists nothing. k-rust's `unsupported_hook_positions.rs` checks every run-list
/// hook in the four positions (`the_run_list_hooks_are_k_rusts_unevaluated_open_hooks` checks
/// each is a case there); this probe shows the behaviour on kink's own run path. The digest and
/// its passage entry are dropped.
#[test]
fn an_execute_request_takes_no_value_of_a_hook_without_an_evaluator() {
    on_a_big_stack(|| {
        let hook = "STRING.directionality";
        assert!(RUN_LIST_HOOKS.contains(&hook) && !census_hook(hook));
        let (side, module) = fixture("noeval", "noeval");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_eq!(exclusions.definition_exclusion(), None);
        let a = || parse_pattern(r#"\dv{SortString{}}("a")"#).unwrap();
        // Whether some leaf holds a String domain value other than the argument "a".
        let string = k_rust::kompile::initial_configuration::kore_sort("SortString");
        let holds_a_string = |execution: &AdaptedExecution| {
            execution.leaves().iter().any(|leaf| {
                let mut found = false;
                k_rust::kore::walk::for_each_post_order(&leaf.branch.state, |node| {
                    found |= matches!(node, Pattern::DomainValue { sort, value }
                        if *sort == string && value.as_bytes() != b"a");
                });
                found
            })
        };
        let mut failures = Vec::new();
        for name in ["rhs", "cond"] {
            let execution = run(
                &side,
                &module,
                support::app(&format!("Lbl{name}"), vec![a()]),
            );
            let exclusion = exclusions.run_exclusion(&execution);
            let listed = unsupported(&execution);
            let marks = chosen(&execution);
            let took = holds_a_string(&execution)
                || execution.leaves().iter().any(|leaf| {
                    let mut found = false;
                    k_rust::kore::walk::for_each_post_order(&leaf.branch.state, |node| {
                        found |= matches!(node, Pattern::DomainValue { value, .. }
                            if value.as_bytes() == b"1");
                    });
                    found
                });
            eprintln!("{name}: {listed:?} {marks:?} {exclusion:?} took a value {took}");
            if listed != [hook]
                || !marks.is_empty()
                || exclusion != Some(Exclusion::UnsupportedHook)
                || took
            {
                failures.push(format!(
                    "{name}: {listed:?} {marks:?} {exclusion:?} took a value {took}"
                ));
            }
        }
        let control = run(&side, &module, support::app("Lbllen", vec![a()]));
        let exclusion = exclusions.run_exclusion(&control);
        eprintln!(
            "len: {:?} {:?} {exclusion:?}",
            unsupported(&control),
            chosen(&control)
        );
        if !ends_with_value(&control, "1")
            || !unsupported(&control).is_empty()
            || !chosen(&control).is_empty()
            || exclusion.is_some()
        {
            failures.push(format!(
                "len: {:?} {:?} {exclusion:?}",
                unsupported(&control),
                chosen(&control)
            ));
        }
        assert!(failures.is_empty(), "{failures:#?}");
    });
}

/// What the Float admission rests on in k-rust's constant folding (`docs/compatibility.md`,
/// "Constant folding", the `FLOAT` fold paragraph), probed through kink's own run path. It replaces
/// that paragraph's digest in kink-native `representation.rs`
/// (`the_domain_value_passages_float_and_mint_admission_rests_on_are_pinned`; owner, 2026-11-28: a
/// digest of k-rust text is a change trigger, never evidence).
///
/// Admission reads a folded value in a compiled definition as the element a run computes there
/// (kink `trust.md`, P-F1 and P-F2). So kink relies on two things. A fold writes only a value that
/// the run computes unmarked. An application whose value the definition leaves open stays as
/// written, so the run that reaches it marks it. Otherwise a kill could rest on a value that k-rust
/// chose and nothing marked. k-rust's Float conversions (krust-float-conversion e32059f110) widened
/// the fold to other formats whose fields are at least 2 and to `String2Float` of a string of
/// Float's syntax, and made `Float2String` k-rust's class `float-spelling`, never folded.
///
/// On `testdata/k/floatfold/floatfold.k`:
/// - `spell()`, `Float2String(1.0)` written ground in a right-hand side, is marked by the run
///   (`float-spelling`, nothing on `unsupportedHooks`) and excluded as
///   `implementation-chosen-value`: the fold left it as written.
/// - `read()` (`String2Float("1.5")`) and `wide()` (`roundFloat(1.0, 113, 15)`), which the fold
///   may write, each end exactly as `readv("1.5")` and `widev(1.0)` do, where the run evaluates
///   the same application. Every one ends unmarked, with no exclusion.
#[test]
fn a_fold_writes_only_values_a_run_computes_unmarked() {
    on_a_big_stack(|| {
        let (side, module) = fixture("floatfold", "floatfold");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_eq!(exclusions.definition_exclusion(), None);
        let mut failures = Vec::new();
        let spell = run(&side, &module, support::app("Lblspell", vec![]));
        let exclusion = exclusions.run_exclusion(&spell);
        eprintln!(
            "spell: {:?} {:?} {exclusion:?}",
            chosen(&spell),
            unsupported(&spell)
        );
        if chosen(&spell)
            != [(
                "STRING.float2string".to_owned(),
                "float-spelling".to_owned(),
            )]
            || !unsupported(&spell).is_empty()
            || exclusion != Some(Exclusion::ImplementationChosenValue)
        {
            failures.push(format!(
                "spell: {:?} {:?} {exclusion:?}",
                chosen(&spell),
                unsupported(&spell)
            ));
        }
        let ends = |execution: &AdaptedExecution| {
            execution
                .leaves()
                .iter()
                .map(|leaf| leaf.branch.state.clone())
                .collect::<Vec<_>>()
        };
        for (folded, evaluated, argument) in [
            ("Lblread", "Lblreadv", r#"\dv{SortString{}}("1.5")"#),
            ("Lblwide", "Lblwidev", r#"\dv{SortFloat{}}("1.0")"#),
        ] {
            let folded_run = run(&side, &module, support::app(folded, vec![]));
            let evaluated_run = run(
                &side,
                &module,
                support::app(evaluated, vec![parse_pattern(argument).unwrap()]),
            );
            for (name, execution) in [(folded, &folded_run), (evaluated, &evaluated_run)] {
                let exclusion = exclusions.run_exclusion(execution);
                eprintln!(
                    "{name}: {:?} {:?} {exclusion:?} {:?}",
                    chosen(execution),
                    unsupported(execution),
                    ends(execution)
                );
                if !chosen(execution).is_empty()
                    || !unsupported(execution).is_empty()
                    || exclusion.is_some()
                    || execution.leaves().is_empty()
                {
                    failures.push(format!(
                        "{name}: {:?} {:?} {exclusion:?}",
                        chosen(execution),
                        unsupported(execution)
                    ));
                }
            }
            if ends(&folded_run) != ends(&evaluated_run) {
                failures.push(format!(
                    "{folded} and {evaluated} end differently: {:?} vs {:?}",
                    ends(&folded_run),
                    ends(&evaluated_run)
                ));
            }
        }
        assert!(failures.is_empty(), "{failures:#?}");
    });
}

/// kink27 R3-CENSUS-RUNLEVEL: the k-rust passages that let the census leave k-rust's classes
/// (`K_RUST_IMPLEMENTATION_CHOSEN_HOOKS`) to the run's `implementationChosenValues` list, located
/// by anchor and opening and pinned by digest (`testdata/k/passage.rs`):
/// - the constant fold leaves every application of a class unfolded, so no class value is in the
///   compiled definition a run starts from;
/// - outside `Execution` every class that is a value is withheld (left unevaluated as a defined
///   value; before GAP A1 except `read-count`, whose `#read` a request without a console leaves
///   unsupported);
/// - the evaluation mode belongs to the request: executions and searches run in `Execution`, every
///   load and proof route in `Proof`, whatever scope the caller holds;
/// - a search lists every mark it noted, a pattern's matching included, and a search with an empty
///   list has the same results and end in every model (the query's `no`, `kink-flow` `pattern`).
///
/// A re-pin that changes one, or moves it out of its section, fails here, and the census is read
/// again against it.
///
/// GAP K1 re-pin of the second passage: it now also lists the K1 classes (`hex-case`,
/// `byte-encoding`, `float-rounding` as defined values; `curve` and `outside-domain`, defined only
/// at a `total` symbol or for `isValidPoint`, of unknown definedness otherwise). What the census
/// rests on is unchanged: outside `Execution` every class but `read-count` is withheld, so no class
/// value enters the fold, the load, a proof route or kink's feasibility checks; a withheld
/// application of unknown definedness is not even taken as defined, which only takes less.
///
/// GAP A2 re-pin of the second passage (fd18c558 -> 80fa610a): `float-rounding` is now only a
/// `Float2Int` tie, the other conversions and the roots being IEEE 754's
/// (`docs/amendments.md` AM-4, AM-5), so the passage lists "a `Float2Int` tie (class
/// `float-rounding`)" where it listed "a conversion or root of class `float-rounding`". No class
/// left the withheld set, so the census reads the same.
///
/// GAP A1 re-pin of the second passage (80fa610a -> 1faa97a3; its opening with it, "withheld there
/// except" to "withheld there"): the classes `read-count`, `hex-case`, `byte-encoding` and `curve`
/// are gone (their values determined by k-rust's console contract and amendments AM-1, AM-2 and
/// AM-3), so the passage lists no exception and only `outside-domain` as a class of unknown
/// definedness. What the census rests on is unchanged, and stronger: outside `Execution` every
/// class that is a value is withheld, so no class value enters the fold, the load, a proof route or
/// kink's feasibility checks.
///
/// Re-pin of the third passage (cbe2700b -> 03833fe2): the facade's `prove_kore`, the pattern
/// form of `Backend::prove`, is named among the proof routes and among the routes that open a
/// `Proof` scope themselves. It is one more proof route, which kink does not call, and the
/// passage's evaluation modes are unchanged, so the census reads the same.
///
/// Re-pin of the third passage (text only, 03833fe2 -> ace409e2): the facade's proof routes are
/// named by the methods that remain (`prove_kore` and `prove_json`, the simplification,
/// implication and model functions by their pattern and JSON forms), where the passage named
/// `Backend::prove` and `get_model`, which the facade no longer has. No route changes mode, so
/// the census reads the same.
///
/// Re-pin of the second passage (1faa97a3 -> 4dac5537; k-rust `05e8bb7107` and `385c38172d`):
/// the list of withheld classes and how each is left are byte-identical; two sentences follow it.
/// The first says application is pointwise: a withheld application is defined only where every
/// argument is defined by its own construction, and over an unevaluated partial application among
/// its arguments it is of unknown definedness (`defined: false`). That takes fewer applications as
/// defined, which only takes less, as the GAP K1 re-pin above argued. The second says which of
/// these leftovers are warned of (`UnsupportedHookUnevaluated`), a diagnostic no part of the census
/// reads. Outside `Execution` every class that is a value is still withheld, so no class value
/// enters the fold, the load, a proof route or kink's feasibility checks, and the census reads the
/// same.
///
/// Re-pin of the second passage for the decided hook readings (4dac5537 -> d787a8dc; k-rust
/// krust-decided-hook-readings, text only): the list of withheld classes drops "`Base2String`
/// with a letter digit", whose letter case is no class now but the decided open point
/// `base2string-letter-case` (default `lowercase`), which work that takes no reading leaves
/// unevaluated and a default-mode run takes and records on its leaves, where kink reads it
/// (`trust.md`, "What every verdict holds under"). Every other class, how each is left and the
/// sentences after the list are byte-identical. So every class that remains is still withheld
/// outside `Execution`, no class value enters the fold, the load, a proof route or kink's
/// feasibility checks, and the census reads the same.
#[test]
fn the_passages_the_census_leaves_to_the_run_list_are_pinned() {
    let passage = |anchor, opening, lines, digest| passage::Passage {
        file: "docs/compatibility.md",
        anchor,
        opening,
        lines,
        digest,
    };
    passage::assert_pinned(
        &k_rust_backend().join("../.."),
        &[
            passage(
                "## Implementation-chosen hook values",
                "The constant fold leaves every application of a class unfolded",
                1,
                "2b988e6cd3aa7eebee37844394ee4ea4c30a2dcb65300fcf2b3a67af40fd7a3b",
            ),
            passage(
                "## Implementation-chosen hook values",
                "Every class that is a value is withheld there:",
                1,
                "d787a8dc1e29a8cb31bdb5c9182907c9c67ea977701514cf581a272b7cab7d8c",
            ),
            passage(
                "## Implementation-chosen hook values",
                "The mode belongs to the request",
                5,
                "ace409e293581ea1e92a299c3b8a7ef5c701be6ddf154fe40730efaf705186b6",
            ),
            passage(
                "### Marks in executions",
                "A search marks its results, witnesses, pattern matches",
                3,
                "fdf8ef9133b844f87d3cc910422140e0416a6ea38b8a550eed4943b02eeadaca",
            ),
        ],
    );
}

/// rtb2 RTB2-1: the premise on which the crypto hooks k-rust evaluates
/// (`K_RUST_CRYPTO_CONTRACT_HOOKS`) left the census and the initial-state check, pinned where it is
/// stated and where it is computed, so a re-pin that changes either is read again.
/// - The contract (`docs/compatibility.md`): "Cryptographic hooks" states the six names no K
///   source declares as aliases of their `KRYPTO` spelling; its "Values." table gives each digest
///   as a named standard hash function of the byte string, with the raw and hex forms and the ECDSA
///   key on its documented inputs; its BN128 paragraph gives the sum, product, pairing and
///   validity on points (AM-3); its "Open values." paragraph and bullets say that what remains
///   open is class `outside-domain` (the ECDSA failure values, the BN128 `\bottom` of a non-point
///   or of pairing lists of different lengths) and that an execution takes and marks it. Every hook
///   of the list is named in the section. "Implementation-chosen hook values" lists the digests,
///   the hex case and the ECDSA and BN128 values on their documented inputs among the values a
///   text fixes, and the `outside-domain` class among those an execution marks.
/// - The evaluator (k-rust-hooks-krypto's `digest.rs`, `ecdsa.rs` and `bn128.rs`, their non-test
///   parts: the provider k-rust-backend's default hook table holds under its default feature
///   `krypto`): each module's `entries`, which bind the names and aliases to their functions and
///   state their kinds, definedness, declared mismatch outcome and classes, and the digest, ECDSA
///   and BN128 functions, by digest. Every `\bottom` the provider gives is `Undescribed`, built in
///   one place (`undescribed`, which `non_point` and the pairing of lists of different lengths
///   give), whose class is `outside-domain`; it states no other `\bottom`.
/// - The classification (since hook-modules HM-10d, from the outcome, never from the name): the
///   host (k-rust-backend `hook_table`'s `outcome_result`, and `declared_class`, by digest) turns a
///   served outcome into the backend's result and leaves the class the outcome carries, one its
///   entry declares, for every value and `\bottom`; the composition hands that class to the
///   classifier as `HookOutcome::Served` (`builtin.rs`'s `composed_outcome`, by digest), on the
///   evaluation's own route (`evaluate_composed`) and on the route that classifies an outcome by
///   itself (`withheld_in_proof`), and `chosen_value` (whose text
///   `implementation_chosen_hooks_are_k_rusts` pins by digest) returns that class before any arm,
///   and names none of the list. Of the list, the entries declaring a class are exactly the six
///   hooks with open values: the BN128 sum, product and pairing, whose outcome is undescribed
///   exactly on a non-point or on pairing lists of different lengths, and the three ECDSA
///   spellings, whose outcome is a chosen value exactly at the failure value, all
///   `outside-domain`.
///
/// Re-pin hook-modules HM-10d: `builtin/krypto.rs`'s `is_failure_value` (d347eda4) is gone with
/// the ECDSA arm that read it, and the two exact texts of `chosen_value`'s crypto arms are
/// replaced by the check that no arm names a crypto hook and that the entries declare the six;
/// `outcome_result`, `declared_class` and `composed_outcome` are newly pinned.
///
/// Re-pin for the silent points and collection-member-order (k-rust `b4879e4fb`, `58cf0652cf`;
/// text only): the `outside-domain` row (0a673b92 -> b2fb1fba) no longer lists the `\bottom` of
/// `ordChar`, `L [ I <- V ]`, `range`, `updateList` and `replaceAtBytes`, now open points or a
/// refusal; its ECDSA clause (outside the documented inputs) and its BN128 clause (the `\bottom`
/// of `BN128Add`, `BN128Mul` and `BN128AtePairing` outside the inputs their descriptions cover) are
/// byte-identical. The "Not open" line (cad0ef9d -> b11e122b) changed only in its
/// `replaceAtBytes` clause ("up to the end of its `Bytes` (AM-7)" to "short of the end", the end
/// being the open point `replaceat-end-bound`); the digests, the hex case, the ECDSA and BN128
/// values on their documented inputs are listed as before. So the crypto hooks' open values are
/// still exactly class `outside-domain`, which an execution marks, and their other values a
/// text's, and the census reads the same.
///
/// Re-pin for floatrows (2026-11-28; k-rust `145fb4f50d`, merged by `7d80343976`; text only):
/// the `outside-domain` row (b2fb1fba -> 9cd367fe) adds, after the `findString` clause, the
/// `kk:t143-float-special-operands` rows `float-abs-infinity`, `float-neg-infinity`,
/// `float-floor-infinity` and `float-zero-divisor` and their reason; the "Not open" line
/// (b11e122b -> b7e6e172) excepts `-Float`'s zero difference and `/Float` at a zero divisor from
/// the one-format arithmetic, and `floorFloat` of an infinity from roundToIntegral. Every added
/// clause names a `FLOAT` hook, none of this list; the ECDSA and BN128 clauses of the row and the
/// digest, hex-case, ECDSA and BN128 clauses of the line are byte-identical. So the crypto hooks'
/// open values are still exactly class `outside-domain`, their other values a text's, and the
/// census reads the same.
///
/// Re-pin for the decided String rows (2026-11-28; k-rust `a9298024b9`, `96fa98522a`; text only):
/// the `outside-domain` row (9cd367fe -> 39c3bc24) drops its `substrString` and
/// `findString`/`rfindString` clause, those inputs now being decided registry rows
/// (`implementation_chosen_hooks_are_k_rusts`). The dropped clause names `STRING` hooks, none of
/// this list; the ECDSA and BN128 clauses of the row are byte-identical. So the crypto hooks' open
/// values are still exactly class `outside-domain`, and the census reads the same.
///
/// Re-pin for the decided t143 rows (2026-11-28; k-rust krust-float-rows; text only): the
/// `outside-domain` row (39c3bc24 -> 911afa44) drops its clause of `absFloat`, `--Float` and
/// `floorFloat` of an infinity and `/Float` at a zero divisor, with its reason, and the "Not
/// open" line (b7e6e172 -> cd16990f) names a zero result of `+Float` and `-Float`, `/Float` at a
/// zero divisor and `floorFloat` of an infinity as registry readings: those inputs are decided
/// rows (`implementation_chosen_hooks_are_k_rusts`). Both changes name `FLOAT` hooks, none of
/// this list; the ECDSA and BN128 clauses of the row and the crypto clauses of the line are
/// byte-identical. So the crypto hooks' open values are still exactly class `outside-domain`,
/// their other values a text's, and the census reads the same.
///
/// Re-pin for rel66 (2026-11-30; k-rust krust-rel66-str2token, re-pinned by e1 in `bff958a4e8`;
/// text only): the `outside-domain` row (911afa44 -> b92e0511) drops "a partial `String2Token`",
/// a text naming no element now being the decided row string-to-token-no-element
/// (`implementation_chosen_hooks_are_k_rusts`). The clause names a `STRING` hook, none of this
/// list; the ECDSA and BN128 clauses of the row are byte-identical. So the crypto hooks' open
/// values are still exactly class `outside-domain`, and the census reads the same.
///
/// Re-pin for PENDROWS (2026-11-30; k-rust krust-pending-settled `14cc9741d0`; text only): the
/// `outside-domain` row (b92e0511 -> 22ca3619) drops "`String2Int`, `String2Base`,
/// `Base2String`," from its list of `\bottom`s outside the inputs a description covers, and adds
/// after that list the parenthetical that the three off their stated domains are no class, no
/// value in every model (kk:t466-string-int-conversions-off-syntax, kk:t173-string2base-sign;
/// `implementation_chosen_hooks_are_k_rusts`). Both changes name `STRING` hooks, none of this
/// list; the ECDSA clause, the `rootFloat` clause and the BN128 clause (the `\bottom` of
/// `BN128Add`, `BN128Mul` and `BN128AtePairing` outside the inputs their descriptions cover) are
/// byte-identical, and so is the row's reason. So the crypto hooks' open values are still exactly
/// class `outside-domain`, and the census reads the same.
///
/// Re-pin for the decided hook readings (2026-11-28; k-rust krust-decided-hook-readings; text
/// only): the "Not open" line (cd16990f -> 4a67d066) drops its clause "`String2Bytes` and
/// `Bytes2String` (one byte per code point, AM-1)": AM-1 is retired and the map is the decided
/// open point `bytes-string-char-map`, a registry reading. The dropped clause names `BYTES`
/// hooks, none of this list; the digest, hex-case, ECDSA and BN128 clauses of the line are
/// byte-identical. So the crypto hooks' open values are still exactly class `outside-domain`,
/// their other values a text's, and the census reads the same. (Since KCore's T461ROWS that map
/// is no registry reading: the text settles it, kk:t461-bytes-string-char-map, latin1.)
///
/// Re-pin for k-rust's FLOATBATCH (2026-11-30; krust-floatbatch-2 `7a41bc7b13`; text only): the
/// "Not open" line (4a67d066 -> bc56f1e2) changes only in its `FLOAT` clauses. The one-format
/// `+Float`, `-Float`, `*Float` and `/Float` are listed at an exact result that is a datum of the
/// format (no longer by their `smt-hook`s' `roundNearestTiesToEven`), an inexact one being the
/// registry row `float-inexact-arithmetic-rounding`, a reading; `Int2Float` and `roundFloat` are
/// listed when exact, an inexact one being the row `float-inexact-conversion`, a reading; and
/// `Int2Float(0, P, E)` cites AM-5 alone. Every changed clause names a `FLOAT` hook, none of this
/// list; the digest, hex-case, ECDSA and BN128 clauses of the line are byte-identical. So the
/// crypto hooks' open values are still exactly class `outside-domain`, their other values a
/// text's, and the census reads the same.
///
/// Where these hold, a run that reads an open value of one of these hooks lists it on its
/// `implementationChosenValues` and is excluded by it (`every_crypto_open_value_is_judged_per_run`
/// in `tests/all/run_facts.rs` runs each), and every other value it reads is the contract's.
#[test]
fn the_crypto_contract_the_census_leaves_to_the_run_list_is_pinned() {
    let backend = k_rust_backend();
    let passage = |anchor, opening, lines, digest| passage::Passage {
        file: "docs/compatibility.md",
        anchor,
        opening,
        lines,
        digest,
    };
    passage::assert_pinned(
        &backend.join("../.."),
        &[
            passage(
                "## Cryptographic hooks",
                "For these six names this section is the whole contract",
                1,
                "1230652b0310e6297de5891b1a628e1c4d938aecd674046a289df92c843e1389",
            ),
            passage(
                "## Cryptographic hooks",
                "For a `Bytes` literal B, each digest is the value of a named standard hash",
                18,
                "9a417c3640699004290a1afcd157b6d91a7486780ebc4a0b95fd292637513e86",
            ),
            passage(
                "## Cryptographic hooks",
                "On that domain:",
                7,
                "6455368a137d66df4ac91a7025f2d93ab7bee38ed5d47c57eb1c222c7ee125ec",
            ),
            passage(
                "## Cryptographic hooks",
                "Open values.",
                6,
                "ecce4d60b539b662a2bcd06bba7eba4763b91c92b2f19fb579ed7a3dfc0f975c",
            ),
            // Re-derived after DECPART (`b07d841e2a`): `decodeBytes` left the row's class for its
            // own registry rows (`decodebytes-ill-formed-input`, `decodebytes-partial-code-unit`,
            // `no-value` recorded); the row's crypto members (`ECDSARecover`, `ECDSAPubKey`,
            // `BN128Add`, `BN128Mul`, `BN128AtePairing`) and their class are unchanged, so the
            // contract this test pins for the crypto hooks reads the same.
            passage(
                "## Implementation-chosen hook values",
                "| `outside-domain` |",
                1,
                "9677ccf398d43e486e24470f99c3ec240bd0e9e6ddf9d7e1aa472ba2bcb3cf2b",
            ),
            // Re-derived after FLOATNAN-K-2 (`b40c15573a`, main 5d3dc0ab8f): the sentence no longer
            // counts `minFloat`/`maxFloat` at one NaN operand or `rootFloat` at a NaN among the
            // values a text fixes (each now takes the declaration reading there and gives no value),
            // and names `floorFloat`, `ceilFloat` and `truncFloat` at a NaN. Its crypto, digest,
            // BN128 and console clauses, the ones this test reads, are word for word as before, and
            // a value leaving the list leaves no value for k-rust to pick, so no hook becomes a
            // class or a census hook (`implementation_chosen_hooks_are_k_rusts` is unmoved).
            passage(
                "## Implementation-chosen hook values",
                "Not open, because a text fixes them",
                1,
                "5f97340375b7ae50ce7e7e446e7fb2eec9bdeed579f7b24573040835f1edba58",
            ),
        ],
    );
    let compatibility =
        std::fs::read_to_string(backend.join("../../docs/compatibility.md")).unwrap();
    let section = &compatibility[compatibility
        .find("\n## Cryptographic hooks\n")
        .expect("the section")..];
    let section = &section[..section[1..].find("\n## ").expect("the next section") + 1];
    for hook in K_RUST_CRYPTO_CONTRACT_HOOKS {
        assert!(section.contains(&format!("`{hook}`")), "{hook}");
    }

    // Each file's non-test part.
    let source = |path: PathBuf| {
        let text = std::fs::read_to_string(&path).unwrap();
        let tests = text
            .find("#[cfg(test)]")
            .unwrap_or_else(|| panic!("{} has its tests", path.display()));
        text[..tests].to_owned()
    };
    let provider = backend.join("../k-rust-hooks-krypto/src");
    let files = [
        ("digest.rs", source(provider.join("digest.rs"))),
        ("ecdsa.rs", source(provider.join("ecdsa.rs"))),
        ("bn128.rs", source(provider.join("bn128.rs"))),
    ];
    let item = |file: &str, name: &str| {
        let text = &files
            .iter()
            .find(|(path, _)| *path == file)
            .expect("a pinned file")
            .1;
        let start = [format!("fn {name}("), format!("fn {name}<")]
            .iter()
            .find_map(|head| text.find(head.as_str()))
            .unwrap_or_else(|| panic!("{file} has no fn {name}"));
        let end = text[start..].find("\n}\n").expect("the function ends") + start;
        kink_patch::sha256(&text.as_bytes()[start..end]).to_string()
    };
    let digests = [
        ("digest.rs", "entries"),
        ("digest.rs", "hash_hex"),
        ("digest.rs", "hex_output"),
        ("digest.rs", "hash_raw"),
        ("digest.rs", "digest"),
        ("digest.rs", "read_bytes"),
        ("ecdsa.rs", "entries"),
        ("ecdsa.rs", "ecdsa_public_key"),
        ("ecdsa.rs", "failure_value"),
        ("ecdsa.rs", "ecdsa_recover"),
        ("ecdsa.rs", "failed_recovery"),
        ("ecdsa.rs", "read_int"),
        ("bn128.rs", "undescribed"),
        ("bn128.rs", "non_point"),
        ("bn128.rs", "entries"),
        ("bn128.rs", "validity"),
        ("bn128.rs", "bn128_valid"),
        ("bn128.rs", "bn128_g2_valid"),
        ("bn128.rs", "bn128_add"),
        ("bn128.rs", "bn128_mul"),
        ("bn128.rs", "bn128_ate"),
    ]
    .map(|(file, name)| (file, name, item(file, name)));
    assert_eq!(
        digests,
        [
            (
                "digest.rs",
                "entries",
                "925bfa70e8837432621956ebe781220b92aa14093e50b585de48bd7863905660",
            ),
            (
                "digest.rs",
                "hash_hex",
                "b57847abdbb4e01a96dd1bb2facb73be57a95c850b8a4383b0882a86644e882f",
            ),
            (
                "digest.rs",
                "hex_output",
                "235d92eac4cdf8831dad4faae2cf4f9a8e17004ae1454ff1e17ec7fa15072d73",
            ),
            (
                "digest.rs",
                "hash_raw",
                "8d1f2f92551d3282f5e75f26d5d045e07651f2c3d429c079c1d369896a8568c7",
            ),
            (
                "digest.rs",
                "digest",
                "24411a220397b596764f4847a828323b07faad67fe1e864e02e62c1b89f8f18f",
            ),
            (
                "digest.rs",
                "read_bytes",
                "fbafff3c2bcfce4ca62327826a7cf5937ec693aafe5cf42a46260d81110b5b16",
            ),
            (
                "ecdsa.rs",
                "entries",
                "ec902c88fb88ee1dbacd9ec26a9db69e406ccb650c8dc54d19bbe439d4010e77",
            ),
            (
                "ecdsa.rs",
                "ecdsa_public_key",
                "0a2ec039d595d97c31b8d435c74f9d9e34fe955634631ce1e578bb137980c0e3",
            ),
            (
                "ecdsa.rs",
                "failure_value",
                "7f031514613633f64da0134a7b3511c5dabe2e427d72277691e1b91fe89a5598",
            ),
            (
                "ecdsa.rs",
                "ecdsa_recover",
                "139a5ccb034333d46605e97d080ae53f62cb9b62beb75b3428439fd7714b3b22",
            ),
            (
                "ecdsa.rs",
                "failed_recovery",
                "29ada61b6531fba6d447f5d50ca75dcab36c567e287c9af6ab8fb59691f7abc9",
            ),
            (
                "ecdsa.rs",
                "read_int",
                "d4f1a102e4c49ca40bca950e4cf22e7070584061d31865d5302de4639a2fc827",
            ),
            (
                "bn128.rs",
                "undescribed",
                "6771bbca1a417299e45a00c2b843171165690ed8bf942b8a63a626b014e4a1db",
            ),
            (
                "bn128.rs",
                "non_point",
                "f820232be193fd3f3eb27e9ede0df21f8d1be746d2719fb71abe3a5aaca989b3",
            ),
            (
                "bn128.rs",
                "entries",
                "0b711697978c537e39292a6bcb82d94e7d9a4251701d5c5341d37873bdbc051f",
            ),
            (
                "bn128.rs",
                "validity",
                "f7cb8a9292bc28323679cbba68b6c8045c0995825c21a815150f4b37c511c74d",
            ),
            (
                "bn128.rs",
                "bn128_valid",
                "0164c51036ecd4dedd91fdb45cfd805503b5eb53a59d29160fa65cc18e837eeb",
            ),
            (
                "bn128.rs",
                "bn128_g2_valid",
                "b917720047a8aa8b38afe5a290afb9d23968f538df80b9cb97faa89791472dcb",
            ),
            (
                "bn128.rs",
                "bn128_add",
                "25ba50b10fffc486865464fc4d2ae34e6a2add24c5e6169c9997153c2538891e",
            ),
            (
                "bn128.rs",
                "bn128_mul",
                "56ebaa42ea60092a3d85232bf25279edf6d8cdf8ebb557df6aa873a0adaf49d9",
            ),
            (
                "bn128.rs",
                "bn128_ate",
                "274c47f6034ab306635735a6d38ee041939e73902438c7e389d4065ef1ee585f",
            ),
        ]
        .map(|(file, name, digest)| (file, name, digest.to_owned()))
    );
    // Every `\bottom` the provider gives is `Undescribed`, of class `outside-domain`: one
    // construction (`undescribed`), and no other undefinedness.
    let provided = files
        .iter()
        .map(|(_, text)| text.as_str())
        .collect::<String>();
    let bottoms = provided.matches("Outcome::Undefined(").count();
    assert_eq!(
        bottoms,
        provided
            .matches("Outcome::Undefined(Undefinedness::Undescribed")
            .count()
    );
    assert_eq!(bottoms, 1);
    assert_eq!(provided.matches("Undefinedness::Stated").count(), 0);
    // The host's classification of a served outcome, and the composition's hand-off of it to
    // the classifier, on both routes.
    let builtin = std::fs::read_to_string(backend.join("src/builtin.rs")).unwrap();
    let hook_table = std::fs::read_to_string(backend.join("src/hook_table.rs")).unwrap();
    let composed = function(&builtin, "composed_outcome");
    let classification = [
        (
            "hook_table.rs",
            "outcome_result",
            function(&hook_table, "outcome_result"),
        ),
        (
            "hook_table.rs",
            "declared_class",
            function(&hook_table, "declared_class"),
        ),
        ("builtin.rs", "composed_outcome", composed),
    ]
    .map(|(file, name, text)| (file, name, kink_patch::sha256(text.as_bytes()).to_string()));
    assert_eq!(
        classification,
        [
            (
                "hook_table.rs",
                "outcome_result",
                "6fc7420ff37d349332cd11b60fd93c28f72ce59c9649320cf27c4c51f4b99ae6",
            ),
            (
                "hook_table.rs",
                "declared_class",
                "a4f103e09e0be1d596cbfb28914e3244dda2f3a29eb9fa87870b9a2fc20280d0",
            ),
            (
                "builtin.rs",
                "composed_outcome",
                "23abfaea7f9815b362a14d451e42422bdfc4acf5f24c4e2172918996f7427597",
            ),
        ]
        .map(|(file, name, digest)| (file, name, digest.to_owned()))
    );
    for route in ["evaluate_composed", "withheld_in_proof"] {
        assert!(
            function(&builtin, route).contains("composed_outcome("),
            "{route} classifies through the served outcome"
        );
    }
    // The classifier names none of the list, and the entries that declare a class are exactly
    // the six hooks of the list with open values.
    let chosen = function(&builtin, "chosen_value");
    assert!(
        arm_hooks(chosen)
            .iter()
            .all(|hook| !K_RUST_CRYPTO_CONTRACT_HOOKS.contains(&hook.as_str())),
        "{chosen}"
    );
    assert!(
        chosen.contains("if let HookOutcome::Served(class) = outcome {"),
        "{chosen}"
    );
    assert_eq!(
        served_open_hooks(),
        [
            "KRYPTO.bn128add",
            "KRYPTO.bn128ate",
            "KRYPTO.bn128mul",
            "KRYPTO.ecdsaPubKey",
            "KRYPTO.ecdsaRecover",
            "SECP256K1.ecdsaRecover",
        ]
        .map(str::to_owned)
        .into_iter()
        .collect::<BTreeSet<_>>()
    );
    for hook in K_RUST_CRYPTO_CONTRACT_HOOKS {
        assert!(!census_hook(hook), "{hook}");
    }
}

/// Re-pin R0c-fix-1 deliverable 4 (R0c review 1 minor, decision 1): an undefined step of a rule
/// whose right-hand side applies a short-circuit operator over an operand that may be undefined
/// is excluded. On 0, `go` (`false andBool 10 /Int I >Int 0`), `fn` (the same through a function),
/// `at` and `oe` (`andThenBool`, `orElseBool`, which domains.md calls short-circuiting), `cond`
/// (`#if`) and `imp` (`impliesBool`) are each a `Trivial` leaf naming the rule in k-rust, where
/// a short-circuiting backend gives `res(..)`; before R0c-fix-1 each was a complete terminal. On
/// 1 each is a defined value and not excluded by its leaves. `rqa`, whose condition is a
/// top-level conjunction, `gd`, whose condition calls a conjunctive guard
/// (`I =/=Int 0 andBool 10 /Int I >Int 0`), and `ctl`, whose operands are total, are not
/// flagged. Since re-pin R0c-fix-2 the flagged rules exclude the definition as a whole.
#[test]
fn a_short_circuit_step_over_an_undefined_operand_is_excluded() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scrhs");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(
            exclusions.short_circuit_conditions.is_empty(),
            "{exclusions:?}"
        );
        // Re-pin R0c-fix-2 deliverable 6: any such rule excludes the whole definition too (an
        // undefined candidate beside a defined same-priority sibling leaves no leaf). Before:
        // no definition exclusion.
        // CF-03: what the analysis flags, read by routes without a run list; before,
        // `definition_exclusion`, which a run of a flagged definition no longer has.
        assert_eq!(
            exclusions.static_exclusion(),
            Some(Exclusion::ShortCircuitReading)
        );
        let catalog = backend(&side, &module).rule_catalog(None).unwrap();
        let id = |label: &str| {
            catalog
                .iter()
                .find(|rule| rule.label.as_deref() == Some(label))
                .unwrap_or_else(|| panic!("{label}"))
                .id
                .clone()
        };
        let flagged = ["go", "fn", "at", "oe", "cond", "imp"];
        assert_eq!(
            exclusions.short_circuit_rules,
            flagged
                .iter()
                .map(|label| id(&format!("SCRHS.{label}")))
                .collect::<BTreeSet<_>>()
        );
        assert_eq!(
            exclusions
                .short_circuit_results
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>(),
            exclusions.short_circuit_rules
        );
        // Facts without the definition's result list keep the rules flagged by id
        // (`short_circuit_rules`). Before CF-03 the leaf check excluded each undefined step here:
        // a Trivial leaf of a flagged rule names its rule. Since CF-03 the leaf check is no
        // longer read for a run; the run's `shortCircuitReadings` list, which holds the flagged
        // rule's undefined reading, excludes the same runs.
        let leaf_only = DefinitionExclusions {
            short_circuit_results: Vec::new(),
            ..exclusions.clone()
        };
        let mut moved = Vec::new();
        for label in flagged {
            let symbol = format!("Lbl{label}");
            let undefined = run(&side, &module, support::app(&symbol, vec![support::int(0)]));
            let [leaf] = undefined.leaves() else {
                panic!("{label}(0): one leaf")
            };
            assert_eq!(leaf.halt, HaltClass::Trivial, "{label}(0)");
            assert!(leaf.contradicted_total.is_none(), "{label}(0)");
            assert_eq!(
                leaf_only.run_exclusion(&undefined),
                Some(Exclusion::ShortCircuitReading),
                "{label}(0)"
            );
            let defined = run(&side, &module, support::app(&symbol, vec![support::int(1)]));
            assert_eq!(leaf_only.run_exclusion(&defined), None, "{label}(1)");
            moved.push((label, defined));
        }
        for label in ["rqa", "ctl", "gd"] {
            let symbol = format!("Lbl{label}");
            let execution = run(&side, &module, support::app(&symbol, vec![support::int(0)]));
            assert_eq!(leaf_only.run_exclusion(&execution), None, "{label}(0)");
        }
        // Re-pin CF-03 (reviewed by Sebastien, 2026-11-04): unknown to judged. On 1 the skipped
        // `10 /Int 1 >Int 0` is defined, so each run's `shortCircuitReadings` list is empty and
        // the short-circuiting reading gives the same run
        // (`a_flagged_definition_judges_each_run_by_its_short_circuit_readings`). Before: excluded
        // by the definition-wide exclusion, which a run of a flagged definition no longer has.
        for (label, defined) in &moved {
            assert_eq!(exclusions.run_exclusion(defined), None, "{label}(1)");
        }
    });
}

/// CF-03: on `scrhs.k`, whose analysis flags `go`, `fn`, `at`, `oe`, `cond` and `imp`, every run is
/// judged by k-rust's `shortCircuitReadings` list, and the definition is no longer excluded as a
/// whole (the analysis still flags it for routes without the list). On 0 each flagged rule's
/// successor reads the strict definedness of `10 /Int 0 >Int 0`, the operand after a deciding
/// `false`, `true` or `#if true`; k-rust lists it `undefined` under that rule, and the run is
/// `short-circuit-reading` with the step named. On 1 the operand is defined, the list is empty, and
/// the run is judged: the short-circuiting reading gives the same run. `rqa`'s condition `false
/// andBool 10 /Int I >Int 0` is a predicate's positive conjunct chain, on which k-rust notes no
/// reading (it holds in either reading exactly where every link is true). `gd`'s condition calls
/// `guard`, whose own work reads `10 /Int I >Int 0` beside `I =/=Int 0`: on 0 the attempt lists
/// the reading under the unflagged `gd`, which on a ground run counts not (the analysis shows `gd`
/// applies in the same cases in both readings); from a symbolic `I` it counts, since a symbolic run
/// can evaluate a term a flagged rule built under a later rule's path condition. An initial state that applies `f` is
/// normalized by no rule's work, whose entry counts; the state check of a run reads the same
/// entries (on 1 the list is empty and the state is judged; with no list it is excluded), and the
/// static state check is left to routes without a run. On `scmlat.k`, which the analysis clears,
/// `gp(-1, 0)` lists the reading of its `owise` guard's discarded `-1 /Int 0 ==Int 0` and is
/// judged: the list is not read there.
#[test]
fn a_flagged_definition_judges_each_run_by_its_short_circuit_readings() {
    use k_rust::backend::ReadingOutcomeOutput;
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scrhs");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(exclusions.short_circuit_flagged());
        assert!(exclusions.existential_rules.is_empty());
        assert_eq!(exclusions.definition_exclusion(), None);
        assert_eq!(
            exclusions.static_exclusion(),
            Some(Exclusion::ShortCircuitReading)
        );
        for label in ["go", "fn", "at", "oe", "cond", "imp"] {
            let symbol = format!("Lbl{label}");
            let undefined = run(&side, &module, support::app(&symbol, vec![support::int(0)]));
            assert!(undefined.facts().ground, "{label}(0)");
            let counting = exclusions.counting_short_circuit_readings(undefined.facts());
            assert!(!counting.is_empty(), "{label}(0): {:?}", undefined.facts());
            for entry in counting {
                assert_eq!(
                    (entry.rewrite_rule_label.as_deref(), entry.outcome),
                    (
                        Some(format!("SCRHS.{label}").as_str()),
                        ReadingOutcomeOutput::Undefined
                    ),
                    "{label}(0): {entry:?}"
                );
            }
            assert_eq!(
                exclusions.run_exclusion(&undefined),
                Some(Exclusion::ShortCircuitReading),
                "{label}(0)"
            );
            let defined = run(&side, &module, support::app(&symbol, vec![support::int(1)]));
            assert_eq!(
                defined.facts().short_circuit_readings,
                Some(Vec::new()),
                "{label}(1)"
            );
            assert_eq!(exclusions.run_exclusion(&defined), None, "{label}(1)");
        }
        // Re-pin SHORTCIRC-A (main d8549e6cbb): `rqa`'s requires `false andBool 10 /Int I >Int 0`
        // is a predicate's positive conjunct chain, which holds in either reading exactly where
        // every link is true, so k-rust notes no reading there, ground or symbolic. Before: the
        // attempt listed the strict reading under `rqa`, which counted on a symbolic `I` only.
        for argument in [support::int(0), support::var("VarI", "SortInt")] {
            let conjunct = run(&side, &module, support::app("Lblrqa", vec![argument]));
            assert_eq!(
                conjunct.facts().short_circuit_readings.as_deref(),
                Some(&[][..]),
                "{:?}",
                conjunct.facts()
            );
            assert_eq!(exclusions.run_exclusion(&conjunct), None);
        }
        // `gd`'s requires calls `guard`, whose own work evaluates `10 /Int I >Int 0` beside
        // `I =/=Int 0`: the reading is noted inside the function's work, under the unflagged
        // `gd`. On 0 the run is ground and the entry counts not (gd applies in neither reading);
        // from a symbolic `I` it counts, since a symbolic run can evaluate a term a flagged rule
        // built under a later rule's path condition.
        let conjunct = run(&side, &module, support::app("Lblgd", vec![support::int(0)]));
        let listed = conjunct.facts().short_circuit_readings.clone().unwrap();
        assert!(
            !listed.is_empty()
                && listed
                    .iter()
                    .all(|entry| entry.rewrite_rule_label.as_deref() == Some("SCRHS.gd")),
            "{listed:?}"
        );
        assert!(
            exclusions
                .counting_short_circuit_readings(conjunct.facts())
                .is_empty()
        );
        assert_eq!(exclusions.run_exclusion(&conjunct), None);
        let symbolic = run(
            &side,
            &module,
            support::app("Lblgd", vec![support::var("VarI", "SortInt")]),
        );
        assert!(!symbolic.facts().ground);
        assert!(
            !exclusions
                .counting_short_circuit_readings(symbolic.facts())
                .is_empty(),
            "{:?}",
            symbolic.facts()
        );
        assert_eq!(
            exclusions.run_exclusion(&symbolic),
            Some(Exclusion::ShortCircuitReading)
        );
        for label in ["ctl", "gd"] {
            let symbol = format!("Lbl{label}");
            let execution = run(&side, &module, support::app(&symbol, vec![support::int(0)]));
            assert_eq!(exclusions.run_exclusion(&execution), None, "{label}(0)");
        }
        let program = support::app("Lblres", vec![support::app("Lblf", vec![support::int(0)])]);
        let initial = run(&side, &module, program.clone());
        let counting = exclusions.counting_short_circuit_readings(initial.facts());
        assert!(
            !counting.is_empty() && counting.iter().all(|entry| entry.rewrite_rule_id.is_none()),
            "{:?}",
            initial.facts()
        );
        assert_eq!(
            exclusions.run_exclusion(&initial),
            Some(Exclusion::ShortCircuitReading)
        );
        let defined_program =
            support::app("Lblres", vec![support::app("Lblf", vec![support::int(1)])]);
        let defined = run(&side, &module, defined_program.clone());
        assert_eq!(
            defined.facts().short_circuit_readings.as_deref(),
            Some(&[][..]),
            "{:?}",
            defined.facts()
        );
        assert_eq!(exclusions.run_exclusion(&defined), None);
        let mut loaded = backend(&side, &module);
        let definition = loaded.select_definition(None).unwrap();
        let state = support::initial_state(program, "SortProg");
        assert_eq!(
            exclusions.static_state_exclusion(&definition, &state),
            Some(Exclusion::ShortCircuitReading)
        );
        // The state applies `f`, whose value depends on the reading: its run is judged by the
        // entries of its list that count against it, as on a definition the analysis clears.
        assert_eq!(
            exclusions.state_exclusion(&definition, &state, initial.facts()),
            Some(Exclusion::ShortCircuitReading)
        );
        let defined_state = support::initial_state(defined_program, "SortProg");
        assert_eq!(
            exclusions.static_state_exclusion(&definition, &defined_state),
            Some(Exclusion::ShortCircuitReading)
        );
        assert_eq!(
            exclusions.state_exclusion(&definition, &defined_state, defined.facts()),
            None
        );
        let unlisted = RunFacts {
            short_circuit_readings: None,
            ..defined.facts().clone()
        };
        assert_eq!(
            exclusions.state_exclusion(&definition, &defined_state, &unlisted),
            Some(Exclusion::ShortCircuitReading)
        );
        let (side, module) = fixture("r0c", "scmlat");
        let cleared = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(!cleared.short_circuit_flagged());
        let guarded = run(
            &side,
            &module,
            support::app("Lblgp", vec![support::int(-1), support::int(0)]),
        );
        assert!(
            guarded
                .facts()
                .short_circuit_readings
                .as_ref()
                .is_some_and(|listed| !listed.is_empty()),
            "{:?}",
            guarded.facts()
        );
        assert!(
            cleared
                .counting_short_circuit_readings(guarded.facts())
                .is_empty()
        );
        assert_eq!(cleared.run_exclusion(&guarded), None);
    });
}

/// Re-pin R0c-fix-1 deliverable 4: a condition that depends on the short-circuit reading leaves
/// no leaf to read. `rq`'s condition `true orBool 10 /Int I >Int 0` is undefined on 0 in k-rust,
/// so `rq(0)` is a Stuck leaf naming no rule, where a short-circuiting backend steps to
/// `res(true)`; `vg` applies `g`, whose first equation has that condition, so `vg(0)` gives
/// `num(2)` in k-rust and `num(1)` in the other reading, with complete leaves. Both rules are
/// named, and every run on the definition is excluded.
#[test]
fn a_condition_that_depends_on_the_short_circuit_reading_excludes_the_definition() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "screq");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        // CF-03: what the analysis flags, read by routes without a run list; before,
        // `definition_exclusion`, which a run of a flagged definition no longer has.
        assert_eq!(
            exclusions.static_exclusion(),
            Some(Exclusion::ShortCircuitReading)
        );
        let catalog = backend(&side, &module).rule_catalog(None).unwrap();
        let named = |label: &str| {
            let rule = catalog
                .iter()
                .find(|rule| rule.label.as_deref() == Some(label))
                .unwrap_or_else(|| panic!("{label}"));
            exclusions.short_circuit_conditions.contains(&rule.id)
        };
        assert!(named("SCREQ.rq") && named("SCREQ.vg"), "{exclusions:?}");
        assert!(exclusions.short_circuit_symbols.contains("Lblg"));
        let stuck = run(&side, &module, support::app("Lblrq", vec![support::int(0)]));
        let [leaf] = stuck.leaves() else {
            panic!("rq(0): one leaf")
        };
        assert_eq!(
            (leaf.halt, leaf.undefined_rule.is_none()),
            (HaltClass::Stuck, true)
        );
        assert_eq!(
            exclusions.run_exclusion(&stuck),
            Some(Exclusion::ShortCircuitReading)
        );
        let value = run(&side, &module, support::app("Lblvg", vec![support::int(0)]));
        let [leaf] = value.leaves() else {
            panic!("vg(0): one leaf")
        };
        assert_eq!(leaf.halt, HaltClass::Stuck);
        assert!(leaf.branch.state.to_string().contains(r#""2""#));
        assert_eq!(
            exclusions.run_exclusion(&value),
            Some(Exclusion::ShortCircuitReading)
        );
    });
}

/// KINK-SC-DEFINED (fz26 P7-SIMPLE-KINK design): the prelude equation of `findChar` skips
/// operands over the partial `findString` and `findChar`, but every such application in a
/// skipped operand is also evaluated by an operand that runs whenever it is skipped (an `#if`
/// condition or the other branch), so neither reading leaves one undefined where the other gives
/// a value: `findChar` does not depend on the reading, the rule applying it is not flagged, and
/// `fc("xb")` is evidence. Before KINK-SC-DEFINED `findChar` was reading-dependent and the
/// definition was excluded.
///
/// CF-01 re-pin: `replace` and `replaceAll` (prelude `STRING-COMMON`) no longer depend on the
/// reading. `replace`'s `owise` equation negates `Count >Int 0 andBool findString(Source,
/// ToReplace, 0) >=Int 0` under k-rust's guard `\not(\or(\exists.(\equals(C, true) /\ ..), ..))`;
/// that `C` is an `andBool` tree over atoms, which both readings make `true` exactly where every
/// atom is, differing only as `false` versus `\bottom`, and `\equals(false, true)` and
/// `\equals(\bottom, true)` are both `\bottom`, so the guard holds in both readings at the same
/// arguments. Before CF-01 the guard was read as a whole term, and the skippable `findString`
/// application, which no other operand evaluates, flagged both functions; the comment claimed
/// that k-rust's reading needs `findString` defined for the `owise` equation, which the guard's
/// meaning does not say. Neither function is applied here, so nothing was or is excluded.
#[test]
fn a_skipped_operand_whose_partial_terms_another_operand_evaluates_flags_nothing() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scstr");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let flagged = exclusions
            .short_circuit_symbols
            .iter()
            .map(|symbol| {
                symbol
                    .split_once("'LPar")
                    .map_or(symbol.as_str(), |(head, _)| head)
            })
            .collect::<BTreeSet<_>>();
        // CF-01: before, `{Lblreplace, LblreplaceAll}` (the conservative `owise` reading above).
        assert_eq!(flagged, BTreeSet::new(), "{exclusions:?}");
        assert!(
            exclusions.short_circuit_conditions.is_empty()
                && exclusions.short_circuit_results.is_empty(),
            "{exclusions:?}"
        );
        assert_eq!(exclusions.definition_exclusion(), None);
        let string = parse_pattern(r#"\dv{SortString{}}("xb")"#).unwrap();
        let execution = run(&side, &module, support::app("Lblfc", vec![string]));
        let [leaf] = execution.leaves() else {
            panic!("fc(\"xb\"): one leaf")
        };
        assert_eq!(leaf.halt, HaltClass::Stuck);
        assert!(leaf.branch.state.to_string().contains(r#""1""#));
        assert_eq!(exclusions.run_exclusion(&execution), None);
    });
}

/// KINK-SC-DEFINED: the prelude's stdin rules, which kompile copies into a definition with a
/// `stdin` stream cell, have `requires` clauses over `findChar`; with `findChar` no longer
/// reading-dependent, no rule of such a definition is a short-circuit row. Before, three rules
/// were (stock SIMPLE's `short-circuit-reading` exclusion). Since CF-01 the prelude's
/// `replace` and `replaceAll` no longer depend on the reading either (above); before, they did,
/// but no rule applies them. Since
/// KINK-CENSUS-RUNLIST the copied rules' console operation (`#getc`) is on the run list, so the
/// definition is not excluded at all; before, the census of `IO.getc` excluded it.
#[test]
fn the_prelude_stdin_rules_are_no_short_circuit_row() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scin");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(
            exclusions.short_circuit_conditions.is_empty()
                && exclusions.short_circuit_results.is_empty()
                // CF-01: before, every flagged symbol was `replace`'s or `replaceAll`'s.
                && exclusions.short_circuit_symbols.is_empty(),
            "{exclusions:?}"
        );
        assert_eq!(exclusions.definition_exclusion(), None, "{exclusions:?}");
    });
}

/// The exclusions of `side`'s compiled KORE after `edit`, loaded for `module` as
/// `DefinitionExclusions::load_validated` loads it unedited.
fn exclusions_after(
    side: &ValidatedDefinition,
    module: &str,
    edit: impl FnOnce(&mut Definition),
) -> DefinitionExclusions {
    let mut kore = parse_definition(&side.artifacts().definition_kore).unwrap();
    edit(&mut kore);
    let mut backend =
        Backend::from_definition(kore.clone(), module, BackendOptions::default()).unwrap();
    let selected = backend.select_definition(None).unwrap();
    DefinitionExclusions::of(
        &kore,
        &selected,
        &side.compile_options().builtin_source_prefixes,
    )
}

/// The label of an axiom, `MODULE.label`.
fn axiom_label(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::Axiom { attributes, .. } => attributes.string(KoreAttribute::Label).ok()?,
        _ => None,
    }
}

/// Drop the axioms labelled one of `labels`.
fn drop_axioms(kore: &mut Definition, labels: &[&str]) {
    for module in &mut kore.modules {
        module
            .sentences
            .retain(|sentence| !axiom_label(sentence).is_some_and(|label| labels.contains(&label)));
    }
}

/// Write the first `\implies` inside the antecedent of the equation labelled `label` as `\iff`
/// (K has no syntax for `\iff`, which a KORE definition can hold).
fn implies_to_iff(kore: &mut Definition, label: &str) {
    fn antecedent(pattern: &mut Pattern) -> Option<&mut Pattern> {
        match pattern {
            Pattern::Forall { body, .. } | Pattern::Exists { body, .. } => antecedent(body),
            Pattern::Implies { left, .. } => Some(left),
            _ => None,
        }
    }
    fn first(pattern: &mut Pattern) -> bool {
        if let Pattern::Implies { sort, left, right } = pattern {
            let iff = Pattern::Iff {
                sort: sort.clone(),
                left: left.clone(),
                right: right.clone(),
            };
            *pattern = iff;
            return true;
        }
        match pattern {
            Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => {
                arguments.iter_mut().any(first)
            }
            Pattern::Not { argument, .. } => first(argument),
            Pattern::Exists { body, .. } | Pattern::Forall { body, .. } => first(body),
            _ => false,
        }
    }
    let mut patched = 0;
    for module in &mut kore.modules {
        for sentence in &mut module.sentences {
            if axiom_label(sentence) == Some(label)
                && let Sentence::Axiom { pattern, .. } = sentence
            {
                assert!(
                    antecedent(pattern).is_some_and(first),
                    "{label}: no \\implies"
                );
                patched += 1;
            }
        }
    }
    assert_eq!(patched, 1, "{label}");
}

/// The matching-logic connectives a condition can hold, as the fixtures `scmlat.k` and
/// `scmloe.k` name their functions (`c<name>`) and rules (`r<name>`): `\and`, `\or`, `\not`,
/// `\implies`, `\exists`, `\forall` (and `\iff`, patched into `cimp1`).
const CONNECTIVES: [&str; 6] = ["and", "or", "not", "imp", "ex", "all"];

/// The rule ids of `labels` in `side`'s rule catalog.
fn rule_ids(side: &ValidatedDefinition, module: &str, labels: &[String]) -> BTreeSet<String> {
    let catalog = backend(side, module).rule_catalog(None).unwrap();
    labels
        .iter()
        .map(|label| {
            catalog
                .iter()
                .find(|rule| rule.label.as_deref() == Some(label.as_str()))
                .unwrap_or_else(|| panic!("{label}"))
                .id
                .clone()
        })
        .collect()
}

/// CF-01 (FB-01): a condition's `\equals(C, true)` leaves whose `C` is a tree of `andThenBool`
/// and `andBool` over reading-independent atoms have the same truth value in both readings, the
/// short-circuiting one and k-rust's strict one (they differ only as `false` versus `\bottom`,
/// and both are `\bottom` under `\equals(_, true)`), and so has every connective over them:
/// `\and`, `\or`, `\not`, `\implies`, `\exists`, `\forall`, `\iff`, and the `owise` guard
/// `\not(\or(\exists.(..), \bottom))` of each function. The skippable `X /Int Y` is undefined
/// where `Y` is 0. Nothing depends on the reading, so the definition is comparable; before CF-01
/// every function was flagged (each through its `owise` guard, read as one term), and so were
/// the rules `ror`, `rnot`, `rex` and `rall`, whose connective was read as one term, and `gp`
/// and `go`, which apply the functions (`rand` and `rimp` were not: `\and` and `\implies`
/// were walked into already). `plain` is Foldiboy's control, an `owise` over `X >=Int 0
/// andThenBool X /Int Y ==Int 0`: `gp(-1, 0)` gives `0` in both readings (`false` and
/// `\bottom` both leave the `owise` equation) and is evidence.
#[test]
fn a_connective_over_and_then_leaves_does_not_depend_on_the_reading() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scmlat");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(
            exclusions.short_circuit_symbols.is_empty()
                && exclusions.short_circuit_conditions.is_empty()
                && exclusions.short_circuit_results.is_empty(),
            "{exclusions:?}"
        );
        assert_eq!(exclusions.definition_exclusion(), None, "{exclusions:?}");
        let iff = exclusions_after(&side, &module, |kore| implies_to_iff(kore, "SCMLAT.cimp1"));
        assert!(iff.short_circuit_symbols.is_empty(), "\\iff: {iff:?}");
        assert_eq!(iff.definition_exclusion(), None, "\\iff: {iff:?}");
        for (x, y, value) in [(-1, 0, r#""0""#), (0, 5, r#""1""#)] {
            let execution = run(
                &side,
                &module,
                support::app("Lblgp", vec![support::int(x), support::int(y)]),
            );
            let [leaf] = execution.leaves() else {
                panic!("gp({x}, {y}): one leaf")
            };
            assert_eq!(leaf.halt, HaltClass::Stuck, "gp({x}, {y})");
            assert!(
                leaf.branch.state.to_string().contains(value),
                "gp({x}, {y}): {}",
                leaf.branch.state
            );
            assert_eq!(exclusions.run_exclusion(&execution), None, "gp({x}, {y})");
        }
    });
}

/// CF-01: the same connectives over a leaf whose `C` is `Y ==Int 0 orElseBool X /Int Y ..`
/// (`scmloe.k`). Where `Y` is 0 a short-circuiting backend gives `C = true` and k-rust's
/// reading `\bottom`, so the leaf itself differs and the predicate-truth argument does not
/// cover it: it keeps the operand-definedness analysis, and `X /Int Y` owes `Y =/=Int 0`, which
/// no other operand evaluates. Every function depends on the reading through its first
/// equation, and through its `owise` guard alone (the first equations dropped), every rule
/// whose condition holds such a leaf is flagged, and so is `\iff` (patched into `cimp1`, its
/// `owise` equation dropped).
#[test]
fn a_connective_over_an_or_else_leaf_with_an_undefined_skippable_operand_is_excluded() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scmloe");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let functions = CONNECTIVES
            .iter()
            .map(|name| format!("Lblc{name}"))
            .collect::<BTreeSet<_>>();
        assert_eq!(exclusions.short_circuit_symbols, functions);
        let rules = CONNECTIVES
            .iter()
            .map(|name| format!("SCMLOE.r{name}"))
            .chain(["SCMLOE.go".to_owned()])
            .collect::<Vec<_>>();
        assert_eq!(
            exclusions
                .short_circuit_conditions
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>(),
            rule_ids(&side, &module, &rules),
        );
        // CF-03: what the analysis flags, read by routes without a run list; before,
        // `definition_exclusion`, which a run of a flagged definition no longer has.
        assert_eq!(
            exclusions.static_exclusion(),
            Some(Exclusion::ShortCircuitReading)
        );
        let first = CONNECTIVES
            .iter()
            .map(|name| format!("SCMLOE.c{name}1"))
            .collect::<Vec<_>>();
        let first = first.iter().map(String::as_str).collect::<Vec<_>>();
        let owise = exclusions_after(&side, &module, |kore| drop_axioms(kore, &first));
        assert_eq!(owise.short_circuit_symbols, functions, "owise: {owise:?}");
        let iff = exclusions_after(&side, &module, |kore| {
            drop_axioms(kore, &["SCMLOE.cimp2"]);
            implies_to_iff(kore, "SCMLOE.cimp1");
        });
        assert!(
            iff.short_circuit_symbols.contains("Lblcimp"),
            "\\iff: {iff:?}"
        );
    });
}

/// CF-01's controls (`scctl.k`): a `notBool`, `orBool` or `orElseBool` shape whose skippable
/// operand is `X /Int Y`, `Y` a program input, stays excluded in a rule's condition (`rnb`,
/// `rob`, `roe`), in an equation's condition, and as the `owise` equation beside it reaches
/// that condition (the first equations dropped). Below those operators the readings can differ
/// as `true` versus `\bottom`, so the leaf keeps the operand-definedness analysis.
#[test]
fn a_skipped_division_below_not_or_or_else_stays_excluded() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scctl");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let functions = ["Lblnb", "Lblob", "Lbloe"]
            .map(str::to_owned)
            .into_iter()
            .collect::<BTreeSet<_>>();
        assert_eq!(exclusions.short_circuit_symbols, functions);
        let rules = ["SCCTL.rnb", "SCCTL.rob", "SCCTL.roe", "SCCTL.go"].map(str::to_owned);
        assert_eq!(
            exclusions
                .short_circuit_conditions
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>(),
            rule_ids(&side, &module, &rules),
        );
        // CF-03: what the analysis flags, read by routes without a run list; before,
        // `definition_exclusion`, which a run of a flagged definition no longer has.
        assert_eq!(
            exclusions.static_exclusion(),
            Some(Exclusion::ShortCircuitReading)
        );
        let owise = exclusions_after(&side, &module, |kore| {
            drop_axioms(kore, &["SCCTL.nb1", "SCCTL.ob1", "SCCTL.oe1"]);
        });
        assert_eq!(owise.short_circuit_symbols, functions, "owise: {owise:?}");
        // CF-03: what the analysis flags, read by routes without a run list; before,
        // `definition_exclusion`, which a run of a flagged definition no longer has.
        assert_eq!(
            owise.static_exclusion(),
            Some(Exclusion::ShortCircuitReading)
        );
    });
}

/// CF-01: a partial application in a skipped operand counts as possibly undefined only where the
/// loaded definition's ceil theory does not discharge it beyond its arguments (`scceil.k`, each
/// function `notBool (X >=Int 0 andThenBool OP ==Int 0)`, Foldiboy's conj-bitrange-explicit
/// shape). The ceil equations of `INT-SYMBOLIC-KORE` (`/Int`, `%Int`, `modInt`, `>>Int`,
/// `<<Int`) and of `INT-SYMBOLIC-KORE-AMENDMENTS` (`divInt`, `bitRangeInt`, `^Int`, `^%Int`) are
/// in that theory and discharge each at literal arguments that make their condition `\top`, so
/// none of those functions depends on the reading; `log2Int(X)` owes `X >Int 0` and `X /Int Y`
/// owes `Y =/=Int 0`, so `clog` and `cdy` do. Before CF-01 every function was flagged.
#[test]
fn a_skipped_application_the_ceil_theory_discharges_flags_nothing() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scceil");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_eq!(
            exclusions.short_circuit_symbols,
            ["Lblclog", "Lblcdy"]
                .map(str::to_owned)
                .into_iter()
                .collect::<BTreeSet<_>>(),
            "{exclusions:?}"
        );
        assert_eq!(exclusions.definition_exclusion(), None, "{exclusions:?}");
    });
}

/// The cause chains of `exclusions` are whole: one per rule of `short_circuit_conditions` (as
/// `Applicability`) and of `short_circuit_results` (as `Result`); the rule and each equation
/// named with its id, source and location; each function named one of
/// `short_circuit_symbols`, a function after an operator being that operator's term's head; the
/// last link an operator, with its hook and declaring module, whose term depends on no
/// function's reading; and every sentence the lists name has its link.
fn assert_causes_are_whole(exclusions: &DefinitionExclusions) {
    let named = |effect| {
        exclusions
            .short_circuit_causes
            .iter()
            .filter(|cause| cause.effect == effect)
            .map(|cause| cause.rule.name.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        named(ShortCircuitEffect::Applicability),
        exclusions.short_circuit_conditions,
        "{exclusions:?}"
    );
    assert_eq!(
        named(ShortCircuitEffect::Result),
        exclusions.short_circuit_results,
        "{exclusions:?}"
    );
    let placed = |link: &SentenceLink| {
        link.id.as_deref() == Some(link.name.as_str())
            && link
                .source
                .as_deref()
                .is_some_and(|source| source.ends_with(".k"))
            && link.location.is_some()
    };
    for cause in &exclusions.short_circuit_causes {
        assert!(placed(&cause.rule), "{cause:#?}");
        let mut after_operator: Option<&str> = None;
        for link in &cause.links {
            match link {
                CauseLink::Function {
                    function, equation, ..
                } => {
                    assert!(
                        exclusions.short_circuit_symbols.contains(&function.id)
                            && function.module.is_some()
                            && placed(equation),
                        "{cause:#?}"
                    );
                    if let Some(head) = after_operator.take() {
                        assert_eq!(head, function.id, "{cause:#?}");
                    }
                }
                CauseLink::Operator(operator) => {
                    assert!(
                        operator.operator.hook.is_some() && operator.operator.module.is_some(),
                        "{cause:#?}"
                    );
                    after_operator = Some(&operator.term_symbol.id);
                }
            }
        }
        let Some(CauseLink::Operator(last)) = cause.links.last() else {
            panic!("{cause:#?}: the chain ends with an operator")
        };
        assert!(
            !exclusions
                .short_circuit_symbols
                .contains(&last.term_symbol.id),
            "{cause:#?}"
        );
    }
    for name in exclusions
        .short_circuit_conditions
        .iter()
        .chain(&exclusions.short_circuit_results)
        .chain(&exclusions.equals_conditions)
        .chain(
            exclusions
                .role_rooted_axioms
                .iter()
                .filter(|name| *name != "an unnamed equation"),
        )
        .chain(exclusions.implementation_chosen.iter().map(|r| &r.sentence))
    {
        assert!(
            exclusions
                .sentences
                .get(name)
                .is_some_and(|link| &link.name == name),
            "{name}: {exclusions:?}"
        );
    }
}

/// The cause of the rule labelled `label` with `effect`.
fn cause_of<'e>(
    exclusions: &'e DefinitionExclusions,
    label: &str,
    effect: ShortCircuitEffect,
) -> &'e ShortCircuitCause {
    exclusions
        .short_circuit_causes
        .iter()
        .find(|cause| cause.rule.label.as_deref() == Some(label) && cause.effect == effect)
        .unwrap_or_else(|| panic!("{label} {effect:?}: {exclusions:#?}"))
}

/// The links of `cause` as `(function, equation label)` for a function and `(operator hook,
/// term hook or symbol)` for an operator.
fn chain(cause: &ShortCircuitCause) -> Vec<(String, String)> {
    cause
        .links
        .iter()
        .map(|link| match link {
            CauseLink::Function {
                function, equation, ..
            } => (
                function.id.clone(),
                equation.label.clone().unwrap_or_default(),
            ),
            CauseLink::Operator(operator) => (
                operator.operator.hook.clone().unwrap_or_default(),
                operator
                    .term_symbol
                    .hook
                    .clone()
                    .unwrap_or_else(|| operator.term_symbol.id.clone()),
            ),
        })
        .collect()
}

/// The 1-based line of `fixture` (`testdata/k/<dir>/<name>.k`) that holds `text`.
fn line_of(dir: &str, name: &str, text: &str) -> u32 {
    let source = std::fs::read_to_string(support::dir().join(format!("{dir}/{name}.k"))).unwrap();
    let index = source
        .lines()
        .position(|line| line.contains(text))
        .unwrap_or_else(|| panic!("{name}: {text}"));
    u32::try_from(index + 1).unwrap()
}

/// SM83's shape (`scfetch.k`), at a state that still depends on the reading: the rules `fetch`
/// and `fetch-halt-bug` apply `decode`, whose condition skips `bitRangeInt(Op, Off, 2) ==Int 0`
/// under `andThenBool` below `notBool`, and that application owes `Off >=Int 0`. Each rule's
/// cause names the rule, `decode` with its equation and the leaf there, `andThenBool` and the
/// `bitRangeInt` operand, each with its module, label, position and compiled id. With
/// `decode-inc` dropped, only `decode-unknown`'s `owise` guard holds the leaf, and the chain
/// names that equation.
#[test]
fn a_definition_exclusion_names_rule_function_equation_operator_and_operand() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scfetch");
        let full = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let owise = exclusions_after(&side, &module, |kore| {
            drop_axioms(kore, &["SCFETCH.decode-inc"]);
        });
        for (exclusions, equation) in [
            (&full, "SCFETCH.decode-inc"),
            (&owise, "SCFETCH.decode-unknown"),
        ] {
            // CF-03: what the analysis flags, read by routes without a run list; before,
            // `definition_exclusion`, which a run of a flagged definition no longer has.
            assert_eq!(
                exclusions.static_exclusion(),
                Some(Exclusion::ShortCircuitReading)
            );
            assert_eq!(
                exclusions.short_circuit_symbols,
                std::iter::once("Lbldecode".to_owned()).collect()
            );
            assert_eq!(
                exclusions
                    .short_circuit_conditions
                    .iter()
                    .cloned()
                    .collect::<BTreeSet<_>>(),
                rule_ids(
                    &side,
                    &module,
                    &[
                        "SCFETCH.fetch".to_owned(),
                        "SCFETCH.fetch-halt-bug".to_owned()
                    ]
                ),
            );
            assert_causes_are_whole(exclusions);
            for (rule, text) in [
                ("SCFETCH.fetch", "rule [fetch]:"),
                ("SCFETCH.fetch-halt-bug", "rule [fetch-halt-bug]:"),
            ] {
                let cause = cause_of(exclusions, rule, ShortCircuitEffect::Applicability);
                assert_eq!(cause.part, CausePart::RightSide, "{cause:#?}");
                assert_eq!(cause.rule.module, "SCFETCH");
                assert!(
                    cause
                        .rule
                        .source
                        .as_deref()
                        .is_some_and(|s| s.ends_with("scfetch.k")),
                    "{cause:#?}"
                );
                assert_eq!(
                    cause.rule.location.map(|location| location.start_line),
                    Some(line_of("r0c", "scfetch", text)),
                    "{cause:#?}"
                );
                assert_eq!(
                    chain(cause),
                    [
                        ("Lbldecode".to_owned(), equation.to_owned()),
                        ("BOOL.andThen".to_owned(), "INT.bitRange".to_owned()),
                    ],
                    "{cause:#?}"
                );
                let CauseLink::Function {
                    function,
                    dependence,
                    equation: link,
                    part,
                } = &cause.links[0]
                else {
                    panic!("{cause:#?}")
                };
                assert_eq!(*dependence, ReadingDependence::Valued);
                assert_eq!(function.module.as_deref(), Some("SCFETCH"));
                assert_eq!(
                    function.location.map(|location| location.start_line),
                    Some(line_of("r0c", "scfetch", "syntax Instr ::= decode")),
                    "{function:#?}"
                );
                assert_eq!(
                    link.location.map(|location| location.start_line),
                    Some(line_of(
                        "r0c",
                        "scfetch",
                        &format!("rule [{}]", equation.trim_start_matches("SCFETCH."))
                    )),
                    "{link:#?}"
                );
                let CausePart::Condition { leaf } = part else {
                    panic!("{cause:#?}: the equation's condition")
                };
                assert!(leaf.to_string().contains("notBool"), "{leaf}");
                let operator = cause.operator().unwrap();
                assert_eq!(operator.position, 1);
                assert!(
                    operator.operator.source.is_some() && operator.operator.location.is_some(),
                    "{operator:#?}"
                );
                assert!(
                    operator.operand.to_string().contains("LblbitRangeInt")
                        && operator.term.to_string().starts_with("LblbitRangeInt"),
                    "{operator:#?}"
                );
            }
        }
    });
}

/// The cause chains of CF-01's controls and of the earlier short-circuit fixtures, which give
/// the same verdicts as before: a rule's own condition (`scctl`'s `rnb`, `rob`, `roe` under
/// `andThenBool`, `orBool`, `orElseBool`; `scmloe`'s `rnot` under `\not`; `screq`'s `rq`), a
/// function its right-hand side applies (`scctl`'s and `scmloe`'s `go`, through each first
/// equation, or through the `owise` guard once those are dropped; `screq`'s `vg`), a result
/// (`scpd`'s `go` through `f`'s `#if`), and an operand that applies a function that can be
/// undefined (`scthru`'s `go`: `andBool`, then `h`, then `#if` over `pd(A)`).
#[test]
fn every_short_circuit_exclusion_names_its_cause_chain() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scctl");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_causes_are_whole(&exclusions);
        for (rule, hook) in [
            ("SCCTL.rnb", "BOOL.andThen"),
            ("SCCTL.rob", "BOOL.or"),
            ("SCCTL.roe", "BOOL.orElse"),
        ] {
            let cause = cause_of(&exclusions, rule, ShortCircuitEffect::Applicability);
            assert!(
                matches!(&cause.part, CausePart::Condition { .. }),
                "{cause:#?}"
            );
            assert_eq!(
                chain(cause),
                [(hook.to_owned(), "INT.tdiv".to_owned())],
                "{cause:#?}"
            );
        }
        let go = cause_of(&exclusions, "SCCTL.go", ShortCircuitEffect::Applicability);
        let [(function, equation), _] = &chain(go)[..] else {
            panic!("{go:#?}")
        };
        assert_eq!(
            equation,
            &format!("SCCTL.{}1", function.trim_start_matches("Lbl")),
            "{go:#?}"
        );
        let owise = exclusions_after(&side, &module, |kore| {
            drop_axioms(kore, &["SCCTL.nb1", "SCCTL.ob1", "SCCTL.oe1"]);
        });
        assert_causes_are_whole(&owise);
        let go = cause_of(&owise, "SCCTL.go", ShortCircuitEffect::Applicability);
        let [(function, equation), _] = &chain(go)[..] else {
            panic!("{go:#?}")
        };
        assert_eq!(
            equation,
            &format!("SCCTL.{}2", function.trim_start_matches("Lbl")),
            "{go:#?}"
        );

        let (side, module) = fixture("r0c", "scmloe");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_causes_are_whole(&exclusions);
        let rnot = cause_of(
            &exclusions,
            "SCMLOE.rnot",
            ShortCircuitEffect::Applicability,
        );
        assert_eq!(
            chain(rnot),
            [("BOOL.orElse".to_owned(), "INT.tdiv".to_owned())],
            "{rnot:#?}"
        );

        let (side, module) = fixture("r0c", "screq");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_causes_are_whole(&exclusions);
        let rq = cause_of(&exclusions, "SCREQ.rq", ShortCircuitEffect::Applicability);
        assert_eq!(
            chain(rq),
            [("BOOL.or".to_owned(), "INT.tdiv".to_owned())],
            "{rq:#?}"
        );
        let vg = cause_of(&exclusions, "SCREQ.vg", ShortCircuitEffect::Applicability);
        let [(function, _), operator] = &chain(vg)[..] else {
            panic!("{vg:#?}")
        };
        assert_eq!(
            (function.as_str(), operator),
            ("Lblg", &("BOOL.or".to_owned(), "INT.tdiv".to_owned())),
            "{vg:#?}"
        );

        let (side, module) = fixture("r0c", "scpd");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_causes_are_whole(&exclusions);
        let go = cause_of(&exclusions, "SCPD.go", ShortCircuitEffect::Result);
        let [(function, _), operator] = &chain(go)[..] else {
            panic!("{go:#?}")
        };
        assert_eq!(
            (function.as_str(), operator),
            ("Lblf", &("KEQUAL.ite".to_owned(), "Lblpd".to_owned())),
            "{go:#?}"
        );
        assert_eq!(go.operator().unwrap().position, 2, "{go:#?}");

        let (side, module) = fixture("r0c", "scthru");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert_causes_are_whole(&exclusions);
        let go = cause_of(&exclusions, "SCTHRU.go", ShortCircuitEffect::Result);
        let [first, (function, _), last] = &chain(go)[..] else {
            panic!("{go:#?}")
        };
        assert_eq!(
            (first, function.as_str(), last),
            (
                &("BOOL.and".to_owned(), "Lblh".to_owned()),
                "Lblh",
                &("KEQUAL.ite".to_owned(), "Lblpd".to_owned())
            ),
            "{go:#?}"
        );
        assert!(
            matches!(
                &go.links[1],
                CauseLink::Function {
                    dependence: ReadingDependence::Undefined,
                    part: CausePart::RightSide,
                    ..
                }
            ),
            "{go:#?}"
        );
    });
}

/// KINK-SC-DEFINED (fz26 P7-SIMPLE-KINK review B3 and round 2): `f(A) => #if A >=Int 0 #then A
/// #else pd(A) #fi`, with `pd` defined exactly on negatives, skips `pd(A)` where a guard holds,
/// and `pd(A)` occurs in no other operand: `f(3)` is undefined in k-rust's reading and `3` in a
/// short-circuiting one, so `f` stays reading-dependent whatever the guard says. In the covered
/// variant (`scpdc`, `#if pd(A) >Int 0 #then pd(A) #else 0 #fi`) the condition, evaluated on every
/// path, evaluates the skippable `pd(A)` too, so where it is undefined both readings are: `f` is
/// not flagged, `go(-3)` reaches `res(3)` and is evidence, and `go(3)`, where `pd(3)` is undefined
/// in both readings, is not excluded for the reading. Before KINK-SC-DEFINED the covered variant
/// was flagged too.
#[test]
fn a_skipped_operand_no_other_operand_evaluates_stays_flagged() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "scpd");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(
            exclusions.short_circuit_symbols.contains("Lblf"),
            "{exclusions:?}"
        );
        // CF-03: what the analysis flags, read by routes without a run list; before,
        // `definition_exclusion`, which a run of a flagged definition no longer has.
        assert_eq!(
            exclusions.static_exclusion(),
            Some(Exclusion::ShortCircuitReading)
        );
        let (side, module) = fixture("r0c", "scpdc");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(
            exclusions.short_circuit_symbols.is_empty(),
            "{exclusions:?}"
        );
        assert_eq!(exclusions.definition_exclusion(), None);
        let value = run(
            &side,
            &module,
            support::app("Lblgo", vec![support::int(-3)]),
        );
        let [leaf] = value.leaves() else {
            panic!("go(-3): one leaf")
        };
        assert_eq!(leaf.halt, HaltClass::Stuck);
        assert!(leaf.branch.state.to_string().contains(r#""3""#));
        assert_eq!(exclusions.run_exclusion(&value), None);
        let undefined = run(&side, &module, support::app("Lblgo", vec![support::int(3)]));
        // The leaf for the instances where `pd(3)` is undefined: an undefined step (`Trivial`)
        // with Z3, which shows that set nonempty (no equation decides `pd(3)`); without a solver
        // its emptiness is undecided and, since k-rust 10db054222, the step ends `Indeterminate`
        // rather than being kept on no evidence. The claim checked below, that the run is not
        // excluded for the short-circuit reading, holds of the run either way.
        let residue = if SolverProfile::BUILD == SolverProfile::Z3 {
            HaltClass::Trivial
        } else {
            HaltClass::Indeterminate
        };
        assert!(
            undefined.leaves().iter().any(|leaf| leaf.halt == residue),
            "go(3): {residue:?} for the undefined step: {:?}",
            undefined
                .leaves()
                .iter()
                .map(|leaf| leaf.halt)
                .collect::<Vec<_>>()
        );
        assert_ne!(
            exclusions.run_exclusion(&undefined),
            Some(Exclusion::ShortCircuitReading)
        );
    });
}

/// KINK-SC-DEFINED: the short-circuit analysis takes the terms every evaluation of an operator
/// evaluates as its non-skippable operands' plus, unless its deciding operand can decide alone,
/// those common to all its skippable ones. That under-approximates every evaluation only if each
/// operator of `SHORT_CIRCUIT_HOOKS` evaluates every position that is not skippable, and, where
/// it is not marked `decides_alone`, at least one skippable position. Checked here from each
/// operator's meaning, read on `Bool` (an instance of `#if`'s sort):
/// - its arity is that of the prelude production with its hook, and its skippable positions are
///   distinct positions of it;
/// - its one other position is the deciding operand, position 0 (CF-03: the reading kink admits
///   evaluates the deciding left operand and skips only what follows it, so no Boolean operator's
///   left operand is skippable), which every evaluation evaluates: by that reading for the
///   Boolean operators, and for `#if` because both prelude rules read its condition
///   (`requires C`, `requires notBool C`);
/// - `decides_alone` holds exactly where some value of the deciding operand makes the result a
///   constant of the skippable ones (`false andBool _`), so that a reading may skip them all;
///   where it does not hold, no evaluation can give the result without reading one of them;
/// - and for some value of the deciding operand the result is no such constant, so the
///   skippable operands are operands.
#[test]
fn every_short_circuit_operator_evaluates_a_skippable_operand_and_every_other_one() {
    type Meaning = fn(&[bool]) -> bool;
    let meaning = |hook: &str| -> Meaning {
        match hook {
            "BOOL.and" | "BOOL.andThen" => |v| v[0] && v[1],
            "BOOL.or" | "BOOL.orElse" => |v| v[0] || v[1],
            "BOOL.implies" => |v| !v[0] || v[1],
            "KEQUAL.ite" => |v| if v[0] { v[1] } else { v[2] },
            other => panic!("{other}: no meaning given; check the invariant for it first"),
        }
    };
    let domains =
        std::fs::read_to_string(k_rust_backend().join("../k-rust/builtin/domains.md")).unwrap();
    // The number of non-terminals of the production that declares `hook`.
    let arity = |hook: &str| -> usize {
        let line = domains
            .lines()
            .find(|line| line.contains(&format!("hook({hook})")))
            .unwrap_or_else(|| panic!("domains.md declares {hook}"));
        let body = line.split_once("::=").map_or(line, |(_, body)| body);
        let body = &body[..body.rfind('[').unwrap()];
        let mut quoted = false;
        let mut unquoted = String::new();
        for character in body.chars() {
            if character == '"' {
                quoted = !quoted;
            } else if !quoted {
                unquoted.push(character);
            }
        }
        unquoted
            .split_whitespace()
            .filter(|word| word.starts_with(|c: char| c.is_ascii_uppercase()))
            .count()
    };
    for operator in SHORT_CIRCUIT_HOOKS {
        let (hook, skippable) = (&operator.hook, operator.skippable);
        let n = arity(hook);
        let positions = skippable.iter().copied().collect::<BTreeSet<_>>();
        assert!(
            !positions.is_empty()
                && positions.len() == skippable.len()
                && positions.iter().all(|p| *p < n),
            "{hook}: {skippable:?} of arity {n}"
        );
        let meaning = meaning(hook);
        let others = (0..n)
            .filter(|p| !positions.contains(p))
            .collect::<Vec<_>>();
        assert_eq!(
            others,
            [0],
            "{hook}: the deciding operand alone is not skippable"
        );
        let mut constant = BTreeSet::new();
        for fixed in 0..1u32 << others.len() {
            let results = (0..1u32 << positions.len())
                .map(|free| {
                    let mut values = vec![false; n];
                    for (bit, position) in others.iter().enumerate() {
                        values[*position] = fixed >> bit & 1 == 1;
                    }
                    for (bit, position) in positions.iter().enumerate() {
                        values[*position] = free >> bit & 1 == 1;
                    }
                    meaning(&values)
                })
                .collect::<BTreeSet<_>>();
            constant.insert(results.len() == 1);
        }
        assert_eq!(
            constant.contains(&true),
            operator.decides_alone,
            "{hook}: whether the deciding operand decides alone"
        );
        assert!(
            constant.contains(&false),
            "{hook}: constant in its skippable positions at every value of the deciding one"
        );
        if *hook == "KEQUAL.ite" {
            for rule in [
                "rule #if C:Bool #then B1::K #else _ #fi => B1 requires C\n",
                "rule #if C:Bool #then _ #else B2::K #fi => B2 requires notBool C\n",
            ] {
                assert!(domains.contains(rule), "domains.md: {rule}");
            }
        }
    }
}

/// Re-pin R0c deliverable 2 (the R0b reviewer's probe): a rule that applies `Base2String`, whose
/// letter case domains.md leaves to the backend, excludes every run that reads a letter digit;
/// before R0c the census flagged nothing and the run of `start(255)` was one complete Stuck leaf
/// `str("ff")`. Re-pin kink27 R3-CENSUS-RUNLEVEL: `STRING.base2string` is a k-rust class
/// (`letter-case`), judged per run, so the census no longer flags the definition; `start(255)`
/// lists the class and is `implementation-chosen-value`, and `start(9)` (`"9"`, no letter digit)
/// reads a determined value and is not excluded. Before: both `implementation-chosen-hook`.
///
/// Re-pin for k-rust's base2string-letter-case (`cb493117ab`): the letter case is no class but
/// that decided open point (default `lowercase`), read where the result holds a digit from 10
/// up. So `start(255)` lists no mark and its list excludes nothing in either mode: a default-mode
/// run, as kink's are, takes `lowercase` and records it on its one Stuck leaf (`str("ff")`), so its
/// end holds under that decided reading (kink `trust.md`, "What every verdict holds under"), and a
/// strict run ends in one open-point leaf naming `base2string-letter-case`, which no verdict reads
/// as an end. `start(9)` is unchanged and records nothing. Renamed from
/// `a_base2string_rule_excludes_the_runs_that_read_a_letter_digit`, which no longer holds; that a
/// class value an execution marks excludes exactly the runs that read it is `run_facts.rs`'s
/// `an_open_value_on_the_run_list_excludes_the_run`.
#[test]
fn a_base2string_rule_records_the_decided_letter_case() {
    on_a_big_stack(|| {
        let (side, module) = fixture("r0c", "base16");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(
            exclusions.implementation_chosen.is_empty(),
            "{exclusions:?}"
        );
        for (argument, reads) in [(255, true), (9, false)] {
            let program = support::app("Lblstart", vec![support::int(argument)]);
            let execution = run(&side, &module, program.clone());
            assert_eq!(
                execution
                    .leaves()
                    .iter()
                    .map(|leaf| leaf.halt)
                    .collect::<Vec<_>>(),
                [HaltClass::Stuck]
            );
            assert!(chosen(&execution).is_empty(), "start({argument})");
            assert_eq!(
                exclusions.run_exclusion(&execution),
                None,
                "start({argument})"
            );
            let read = execution
                .leaves()
                .iter()
                .map(|leaf| {
                    leaf.readings
                        .iter()
                        .filter(|id| {
                            *id == "kk:t466-string-int-conversions-off-syntax/base2string-letter-case#lowercase"
                        })
                        .count()
                })
                .collect::<Vec<_>>();
            assert_eq!(
                read,
                [usize::from(reads)],
                "start({argument}): {execution:?}"
            );
            let execution = strict_run(&side, &module, program);
            assert!(chosen(&execution).is_empty(), "start({argument})");
            assert_eq!(
                exclusions.run_exclusion(&execution),
                None,
                "start({argument})"
            );
            assert_eq!(
                open_points(&execution),
                // Re-pin INTEG9 (T400-END (C), main 3cd3079e18): `start(9)`'s strict run reaches
                // `str("9")`, a rule-written selected constructor declared `functional{}()`, whose
                // claim to be a reached end rests on the count its path owes, so it stops there,
                // open at t397 and t400 together (registry order). Before: `(false, None)`, an end.
                // `start(255)` stops earlier, at the letter case, as before.
                if reads {
                    vec![(true, Some(vec!["base2string-letter-case"]))]
                } else {
                    vec![(
                        true,
                        Some(vec![
                            "functional-attribute-meaning",
                            "constructor-term-value-count",
                        ]),
                    )]
                },
                "start({argument}): {execution:?}"
            );
            // The strict run's open-point leaf is its only obstacle, so its determinacy is open
            // (kink `trust.md`, "What a determinacy kill trusts"). Re-pin INTEG9: `start(9)`'s
            // strict run now stops at its end's count too, so it is open as well. Before: decided.
            assert_eq!(
                exclusions.determinacy(&execution, None),
                Determinacy::Open,
                "start({argument})"
            );
        }
    });
}

/// A run's determinacy is open only where reading an open value is its one obstacle: an open
/// value beside any other exclusion, which [`DefinitionExclusions::exclusion_of`] can mask by
/// order (an allowance refusal, an unsupported hook, a passed stop come after it) or which masks
/// it (a stack stop, a contradicted claim), or beside an excluded initial state, is no evidence of
/// what every model computes; an open-point leaf alone is open; no obstacle is decided.
#[test]
fn a_runs_determinacy_is_open_only_where_an_open_value_is_its_one_obstacle() {
    let open = Exclusion::ImplementationChosenValue;
    assert_eq!(determinacy_of(&[], None, false), Determinacy::Decided);
    assert_eq!(determinacy_of(&[], None, true), Determinacy::Open);
    assert_eq!(determinacy_of(&[open], None, false), Determinacy::Open);
    assert_eq!(determinacy_of(&[open], None, true), Determinacy::Open);
    for other in [
        Exclusion::StackStop,
        Exclusion::LoadStackStop,
        Exclusion::ContradictedClaim,
        Exclusion::ImplementationChosenHook,
        Exclusion::ShortCircuitReading,
        Exclusion::AllowanceRefusal,
        Exclusion::EqualsCondition,
        Exclusion::UnsupportedHook,
        Exclusion::PassedStop,
    ] {
        for exclusions in [vec![other], vec![open, other], vec![other, open]] {
            for leaf in [false, true] {
                assert_eq!(
                    determinacy_of(&exclusions, None, leaf),
                    Determinacy::Unread,
                    "{exclusions:?}, open-point leaf {leaf}"
                );
            }
        }
        assert_eq!(
            determinacy_of(&[open], Some(other), false),
            Determinacy::Unread,
            "state {other:?}"
        );
    }
    // The set of exclusions starts with the one `exclusion_of` names: on facts with an open value
    // and an unsupported hook, both are listed, the open value first.
    let mut facts = RunFacts::default();
    facts
        .implementation_chosen_values
        .push(k_rust::backend::ChosenValueOutput {
            hook: "STRING.base2string".to_owned(),
            class: "letter-case".to_owned(),
            row: None,
        });
    facts
        .unsupported_hooks
        .push(k_rust::backend::UnevaluatedHookOutput {
            hook: "X.y".to_owned(),
            reason: "unsupported".to_owned(),
            resource_bound: false,
            observed_in: k_rust::backend::ObservedInOutput::Run,
        });
    let exclusions = DefinitionExclusions::default();
    assert_eq!(
        exclusions.exclusions_of(&facts, 0, &[]),
        [open, Exclusion::UnsupportedHook]
    );
    assert_eq!(exclusions.exclusion_of(&facts, 0, &[]), Some(open));
    assert_eq!(
        exclusions.exclusions_of(&facts, 1, &[]),
        [Exclusion::StackStop, open, Exclusion::UnsupportedHook]
    );
}

/// Decision 1, re-pinned by kink27 R3-CENSUS-RUNLEVEL: a rule that lists a map's keys excludes
/// the runs that read the listing's order, and only those. `MAP.keys_list` is a k-rust class
/// (`order`), judged per run by the run's `implementationChosenValues` list, so the census no
/// longer flags the definition: `start(1)` lists two keys and is `implementation-chosen-value`,
/// `count(3)` lists none and is not excluded (before: both `implementation-chosen-hook`). A
/// test's initial state that applies the hook is no longer flagged as such
/// (`state_references_implementation_chosen`): the seed's normalization is part of the run and
/// marks a listing of two or more keys; `keysfree`'s state lists one binding, a determined listing,
/// so its run is unmarked and not excluded (before: the state was flagged). A definition that only
/// imports MAP is not flagged.
///
/// Re-pin for k-rust's collection-member-order (`58cf0652cf`, `kk:t451-collection-member-order`):
/// the order in which `keys_list` lists two or more keys is no longer a class an execution marks;
/// it is that open point, decided `value-order`. So `start(1)` lists no mark and its list
/// excludes nothing in either mode. A strict run (kink's before KDEFRUN) stops before the step,
/// taking no reading: it ends in one open-point leaf naming `collection-member-order`, which no
/// verdict reads as an end (kink `trust.md`, one-sided v8), so it decides nothing (before: one
/// `implementation-chosen-value` leaf). A default-mode run, as kink's are since KDEFRUN, takes
/// `value-order` and records it on every leaf, none of which is open, so its ends hold under
/// that decided reading (kink `trust.md`, "What every verdict holds under").
/// `count(3)` and `keysfree` are unchanged: a listing of fewer than two keys is determined. The
/// sentence above that the seed's normalization marks a listing of two or more keys no longer
/// holds: it is the point there, as at a run's step, so the initial-state check still need not
/// flag such a seed (a seed listing two keys on `keysfree` stops in its normalization in strict
/// mode and reads `value-order` there in default mode, below). The
/// test is renamed from `an_implementation_chosen_hook_excludes_the_runs_that_read_its_value`,
/// which no longer holds of `keys_list`; that a class value an execution still marks excludes
/// exactly the runs that read it was `a_base2string_rule_excludes_the_runs_that_read_a_letter_digit`,
/// and since base2string-letter-case is `run_facts.rs`'s
/// `an_open_value_on_the_run_list_excludes_the_run`.
///
/// Re-pin for k-rust's T451RESID (`fcc789c0c0`, ruling a8 2026-11-30): `choice`, `keys_list`,
/// `Set2List` and `values` of two or more stored items are left unevaluated in every evaluation,
/// in every reading mode. Re-derivation: the text gives `keys_list((1 |-> 1) (2 |-> 1))` exactly
/// one value, a listing of the two keys, and names neither order; which order it is differs
/// between the models of every reading of `collection-member-order`, `value-order` included,
/// whose order on `KItem` the text does not name either. So no listing krust could compute holds
/// in every model, while the application itself denotes the right listing in each. A run
/// therefore takes no reading of the point and does not stop at it: `start(1)` steps to
/// `keys(keys_list((1 |-> 1) (2 |-> 1)))`, which no rule matches, and ends there, stuck, in both
/// modes alike, with no mark, no reading and no open-point leaf, so neither list excludes it.
/// What keeps that end from being read as the listing is the end check (TV-01): a compared end
/// is data, built from constructors, injections, identity-safe domain values and trusted
/// collections, and `keys_list` is a hooked function, neither a constructor nor a data head. So
/// the end has no terminal value and the path is incomplete: the run decides nothing, as the
/// strict stop did before. `count(3)`'s end `keys(ListItem(3))` has one, which shows that the
/// listing, not the collection around it, is what the check refuses. The same holds of a seed
/// that lists two keys on `keysfree`: its normalization leaves the listing in place, the run
/// ends stuck there, and its end is no value (before: a strict run stopped in the
/// normalization, an `indeterminate` open-point leaf, and a default-mode run took
/// `value-order`). The initial-state check still need not flag such a seed, for the same
/// reason. Renamed from `a_listing_of_two_keys_stops_at_collection_member_order`, which no
/// longer holds: nothing stops.
#[test]
fn a_listing_of_two_keys_ends_unevaluated_and_is_no_value() {
    on_a_big_stack(|| {
        let (side, module) = r0b("implchosen");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        assert!(
            exclusions.implementation_chosen.is_empty(),
            "{exclusions:?}"
        );
        assert_eq!(exclusions.definition_exclusion(), None);
        for (symbol, argument, listed) in [("Lblstart", 1, true), ("Lblcount", 3, false)] {
            let program = support::app(symbol, vec![support::int(argument)]);
            let initial = support::initial_state(program.clone(), "SortProg");
            let mut ends = Vec::new();
            for (strict, execution) in [
                (false, run(&side, &module, program.clone())),
                (true, strict_run(&side, &module, program.clone())),
            ] {
                assert!(chosen(&execution).is_empty(), "{symbol}({argument})");
                assert_eq!(
                    exclusions.run_exclusion(&execution),
                    None,
                    "{symbol}({argument})"
                );
                let read = listing_ends(&side, &module, &exclusions, &initial, &execution);
                // Re-pin INTEG9 (T400-END (C), main 3cd3079e18): the stuck end `keys(..)` is a
                // rule-written selected constructor, so a default-mode run records the end-count
                // pair on it and a strict run stops at that end, one open-point leaf at the same
                // state (`at: end`, open at t397 and t400 together); whether that state's term has
                // a value is the state's, the same in both modes. Neither reads
                // collection-member-order. Before: one stuck leaf recording nothing in both.
                let expected = if strict {
                    ListingEnd {
                        halt: HaltClass::Indeterminate,
                        open_point: true,
                        readings: Vec::new(),
                        unevaluated_listing: listed,
                        value: !listed,
                    }
                } else {
                    ListingEnd {
                        halt: HaltClass::Stuck,
                        open_point: false,
                        readings: END_COUNT.map(str::to_owned).to_vec(),
                        unevaluated_listing: listed,
                        value: !listed,
                    }
                };
                assert_eq!(read, [expected], "{symbol}({argument}): {execution:?}");
                ends.push(
                    execution
                        .leaves()
                        .iter()
                        .map(|leaf| leaf.branch.state.clone())
                        .collect::<Vec<_>>(),
                );
            }
            // The default-mode and the strict run reach the same state: the strict one stops at
            // the end the default-mode one records.
            assert_eq!(ends[0], ends[1], "{symbol}({argument})");
        }

        let (free, free_module) = r0b("keysfree");
        let exclusions = DefinitionExclusions::of_validated(&free, &free_module).unwrap();
        assert!(
            exclusions.implementation_chosen.is_empty(),
            "{exclusions:?}"
        );
        assert_eq!(exclusions.definition_exclusion(), None);
        let execution = run(
            &free,
            &free_module,
            support::app("Lblstart", vec![support::int(3)]),
        );
        assert_eq!(exclusions.run_exclusion(&execution), None);
        let keys = parse_pattern(
            r#"Lblkeys{}(Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))))"#,
        )
        .unwrap();
        let two = parse_pattern(
            r#"Lblkeys{}(Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map{}(Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))))))"#,
        )
        .unwrap();
        let plain = support::app("Lblstart", vec![support::int(3)]);
        let flagged = backend(&free, &free_module)
            .with_solver(None, |definition, _| {
                Ok::<_, k_rust::backend::BackendError>([&keys, &two, &plain].map(|program| {
                    state_references_implementation_chosen(
                        definition,
                        &support::initial_state(program.clone(), "SortProg"),
                    )
                }))
            })
            .unwrap();
        assert_eq!(flagged, [false; 3]);
        // One key: a determined listing, computed in the seed's normalization; the end is a
        // value. Two keys: the listing stays in place and the end is no value, in both modes.
        for (program, listed) in [(&keys, false), (&two, true)] {
            let initial = support::initial_state(program.clone(), "SortProg");
            for execution in [
                run(&free, &free_module, program.clone()),
                strict_run(&free, &free_module, program.clone()),
            ] {
                assert!(chosen(&execution).is_empty(), "{execution:?}");
                assert_eq!(exclusions.run_exclusion(&execution), None);
                assert_eq!(
                    listing_ends(&free, &free_module, &exclusions, &initial, &execution),
                    [ListingEnd {
                        halt: HaltClass::Stuck,
                        open_point: false,
                        readings: Vec::new(),
                        unevaluated_listing: listed,
                        value: !listed,
                    }],
                    "{execution:?}"
                );
            }
        }
    });
}

/// The readings a default-mode end at a rule-written selected constructor declared
/// `functional{}()` records since INTEG9 (T400-END (C), main 3cd3079e18), in k-rust's order:
/// the end's claim to be reached rests on the count its path owes. Both decided.
const END_COUNT: [&str; 2] = [
    "kk:t400-ctor-functional#one-value",
    "kk:t397-functional-attribute-alone#functional-axiom",
];

/// Of each leaf of `execution`, whether it stopped at an open point
/// (`kink_native::bridge::open_point_leaf`) and the parameter its `open(<parameter>)` cause names.
fn open_points(execution: &AdaptedExecution) -> Vec<(bool, Option<Vec<&str>>)> {
    execution
        .leaves()
        .iter()
        .map(|leaf| {
            (
                kink_native::bridge::open_point_leaf(leaf),
                match &leaf.cause {
                    Some(k_rust::backend::SearchFailureOutput::OpenPoint {
                        parameter,
                        parameters,
                        ..
                    }) => Some(k_rust::backend::OpenPointNames::read(
                        parameter.as_ref(),
                        parameters.as_ref(),
                    )),
                    _ => None,
                },
            )
        })
        .collect()
}

/// Decision 2 (finding A-13), k-rust's tdiv/td shape: an undefined step through a `total`
/// function whose equation is undefined there names the contradicted claim, and an undefined step
/// of a `preserves-definedness` rule names that rule; both runs are excluded. An undefined step of
/// a rule that makes no claim is a complete terminal and is not excluded, nor is a defined run.
#[test]
fn an_undefined_step_that_contradicts_a_claim_excludes_the_run() {
    on_a_big_stack(|| {
        let (side, module) = r0b("tdiv");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let catalog = backend(&side, &module).rule_catalog(None).unwrap();
        let id = |label: &str| {
            catalog
                .iter()
                .find(|rule| rule.label.as_deref() == Some(label))
                .unwrap_or_else(|| panic!("{label}"))
                .id
                .clone()
        };
        assert!(exclusions.preserves_definedness.contains(&id("TDIV.pd")));
        assert!(!exclusions.preserves_definedness.contains(&id("TDIV.half")));
        let leaf = |symbol: &str, argument: i64| {
            let execution = run(
                &side,
                &module,
                support::app(symbol, vec![support::int(argument)]),
            );
            let [leaf] = execution.leaves() else {
                panic!("{symbol}({argument}): {execution:?}")
            };
            (leaf.clone(), exclusions.run_exclusion(&execution))
        };
        let (td, excluded) = leaf("Lbltdiv", -1);
        assert_eq!(td.halt, HaltClass::Trivial);
        let contradicted = td.contradicted_total.as_ref().expect("names the claim");
        assert_eq!(contradicted.symbol, "Lbltd");
        assert_eq!(contradicted.rule_id, id("TDIV.tdeq"));
        assert_eq!(excluded, Some(Exclusion::ContradictedClaim));
        let (pd, excluded) = leaf("Lblpd", -1);
        assert_eq!(pd.halt, HaltClass::Trivial);
        assert_eq!(pd.contradicted_total, None);
        assert_eq!(
            pd.undefined_rule.as_ref().map(|rule| &rule.id),
            Some(&id("TDIV.pd"))
        );
        assert_eq!(excluded, Some(Exclusion::ContradictedClaim));
        let (half, excluded) = leaf("Lblhalf", 0);
        assert_eq!(half.halt, HaltClass::Trivial);
        assert_eq!(
            half.undefined_rule.as_ref().map(|rule| &rule.id),
            Some(&id("TDIV.half"))
        );
        assert_eq!(excluded, None);
        // The one reading of an undefined step's rule (fz26 FZ-COMPARABLE-B), which the leaf
        // predicates and kink-flow's witness filter share.
        assert_eq!(
            exclusions.undefined_step_exclusions(&id("TDIV.pd")),
            [Exclusion::ContradictedClaim]
        );
        assert!(
            exclusions
                .undefined_step_exclusions(&id("TDIV.half"))
                .is_empty()
        );
        assert!(exclusions.contradicts_a_claim(&pd) && !exclusions.contradicts_a_claim(&half));
        let short = DefinitionExclusions {
            short_circuit_rules: std::iter::once(id("TDIV.half")).collect(),
            ..exclusions.clone()
        };
        assert_eq!(
            short.undefined_step_exclusions(&id("TDIV.half")),
            [Exclusion::ShortCircuitReading]
        );
        assert!(short.short_circuit_step(&half) && !short.short_circuit_step(&pd));
        for (symbol, argument) in [("Lbltdiv", 0), ("Lblpd", 0)] {
            let (defined, excluded) = leaf(symbol, argument);
            assert_eq!(defined.halt, HaltClass::Stuck, "{symbol}");
            assert_eq!(excluded, None, "{symbol}");
        }
    });
}

/// `deep(N)` recurses `N` levels, not in tail position (k-rust tests/execution_stack_stops.rs).
const DEEP: &str = r#"[] module MAIN
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
    hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
    hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
    hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
        [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
    symbol deep{}(SortInt{}) : SortInt{} [function{}(), total{}()]
    sort SortS{} []
    symbol done{}(SortInt{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
    axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, \dv{SortInt{}}("0")), \top{R}())), \equals{SortInt{}, R}(deep{}(X0:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}()))) []
    axiom{R} \implies{R}(\and{R}(\equals{SortBool{}, R}(gtInt{}(VarN:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, VarN:SortInt{}), \top{R}())), \equals{SortInt{}, R}(deep{}(X0:SortInt{}), \and{SortInt{}}(addInt{}(deep{}(subInt{}(VarN:SortInt{}, \dv{SortInt{}}("1"))), \dv{SortInt{}}("1")), \top{SortInt{}}()))) []
endmodule []"#;

/// Finding A-06: a run that met a stop for lack of native stack reports it (`stackStops`), both
/// adapter entry points keep the count, and the run is excluded; the same run with the default
/// stack budget reports none and is not excluded.
///
/// `deep(12000)`: with a zero simplification stack budget the run first meets a stack stop at
/// 4,000 to 6,000 levels (measured 2026-10-22 at the dev profile's opt-level 1 on an 8 MiB
/// thread, after backend sorts became interned `Copy` handles, which more than halved a level's
/// frame: 4,000 levels do not stop, 6,000 do; about 2,000 before), so 12,000 keeps a factor of
/// two; the run with the default budget then costs less than half the former `deep(30000)`.
#[test]
fn a_run_with_a_stack_stop_is_excluded() {
    let result = |stack_budget: Option<usize>| {
        std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn(move || {
                let mut backend = Backend::new(DEEP, "MAIN", BackendOptions::default()).unwrap();
                if let Some(stack_budget) = stack_budget {
                    backend.set_simplification_stack_budget(stack_budget);
                }
                let state = parse_pattern(r#"done{}(deep{}(\dv{SortInt{}}("12000")))"#).unwrap();
                let bounds = ExecutionBudget {
                    max_depth: Some(0),
                    ..budget()
                };
                let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
                let unobserved = adapter
                    .execute_unobserved(&mut backend, &state, bounds)
                    .unwrap();
                let adapted = adapter.execute(&mut backend, &state, bounds).unwrap();
                (unobserved.stack_stops, adapted)
            })
            .unwrap()
            .join()
            .unwrap()
    };
    let (unobserved, stopped) = result(Some(0));
    assert!(unobserved >= 1 && stopped.stack_stops() >= 1, "{stopped:?}");
    assert_eq!(
        DefinitionExclusions::default().run_exclusion(&stopped),
        Some(Exclusion::StackStop)
    );
    let (unobserved, clean) = result(None);
    assert_eq!((unobserved, clean.stack_stops()), (0, 0));
    assert_eq!(DefinitionExclusions::default().run_exclusion(&clean), None);
}

/// k-rust's confluence_budget fixture (k-rust-backend tests/backend/confluence_budget.rs): a
/// partial `p` with the ceil equation `\ceil(p(X)) = (hk(n) == n)` and the rewrite rule
/// `state => done(p(0))`, whose definedness the load discharges by simplifying `hk(n) == n`, which
/// recurses `n` levels.
fn partial_definition(n: u64) -> String {
    let int = |value: u64| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
    let equation = |pattern: &str, right: &str, requires: &str| {
        format!(
            r"axiom{{R}} \implies{{R}}(\and{{R}}({requires}, \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, {pattern}), \top{{R}}())), \equals{{SortInt{{}}, R}}(hk{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}({right}, \top{{SortInt{{}}}}()))) []"
        )
    };
    let axioms = [
        equation(&int(0), &int(0), r"\top{R}()"),
        equation(
            "VarN:SortInt{}",
            &format!(
                "addInt{{}}(hk{{}}(subInt{{}}(VarN:SortInt{{}}, {})), {})",
                int(1),
                int(1)
            ),
            &format!(
                r#"\equals{{SortBool{{}}, R}}(gtInt{{}}(VarN:SortInt{{}}, {}), \dv{{SortBool{{}}}}("true"))"#,
                int(0)
            ),
        ),
        format!(
            r"axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{R, R}}(\ceil{{SortInt{{}}, R}}(p{{}}(X:SortInt{{}})), \equals{{SortInt{{}}, R}}(hk{{}}({}), {}))) []",
            int(n),
            int(n)
        ),
        r#"axiom{} \rewrites{SortS{}}(\and{SortS{}}(state{}(), \top{SortS{}}()), done{}(p{}(\dv{SortInt{}}("0")))) [label{}("advance")]"#.to_owned(),
    ];
    format!(
        r#"[] module MAIN
    hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
    hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
    hooked-symbol subInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
        [function{{}}(), total{{}}(), hook{{}}("INT.sub"), smt-hook{{}}("-")]
    hooked-symbol addInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
        [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
    hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
        [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
    hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
        [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
    hooked-symbol hk{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), hook{{}}("MYHOOK.hk")]
    symbol p{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
    sort SortS{{}} []
    symbol state{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
    symbol done{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
    {}
endmodule []"#,
        axioms.join("\n    ")
    )
}

/// Finding A-08: a load whose discharge of rewrite-rule definedness runs out of stack counts the
/// stop, read through `select_definition` on the backend, and excludes every run on it; a shallow
/// discharge on the same thread counts nothing.
#[test]
fn a_load_with_a_stack_stop_excludes_every_run() {
    let exclusions = |n: u64| {
        std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn(move || {
                let kore = parse_definition(&partial_definition(n)).unwrap();
                with_simplification_stack_budget(0, || {
                    let mut backend =
                        Backend::from_definition(kore.clone(), "MAIN", BackendOptions::default())
                            .unwrap();
                    let selected = backend.select_definition(None).unwrap();
                    DefinitionExclusions::of(&kore, &selected, &[])
                })
            })
            .unwrap()
            .join()
            .unwrap()
    };
    let deep = exclusions(100_000);
    assert!(deep.load_stack_stops >= 1, "{deep:?}");
    assert_eq!(deep.definition_exclusion(), Some(Exclusion::LoadStackStop));
    let shallow = exclusions(100);
    assert_eq!(shallow.load_stack_stops, 0);
    assert_eq!(shallow.definition_exclusion(), None);
}

/// A hooked division: partial with the ceil equation `\ceil(mydiv(X, Y)) = (Y =/= 0)`, or
/// declared `total`.
fn division(total: bool) -> String {
    format!(
        r#"[] module MAIN
    hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
    hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
    hooked-symbol mydiv{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}} [function{{}}(), {}hook{{}}("INT.tdiv"), smt-hook{{}}("div")]
    sort SortS{{}} []
    symbol done{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
    {}
endmodule []"#,
        if total { "total{}(), " } else { "" },
        if total {
            ""
        } else {
            r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortInt{}, R}(mydiv{}(X:SortInt{}, Y:SortInt{})), \not{R}(\equals{SortInt{}, R}(Y:SortInt{}, \dv{SortInt{}}("0"))))) []"#
        }
    )
}

/// Re-pin R0b deliverable 5 (finding A-12): since 501f18b9 k-rust's admission restates a
/// pattern's definedness from the admitting definition. A mutant that declares a partial hooked
/// division `total` can leave a leaf `done(X) /\ mydiv(X, 0) = 1`. Admitted under the baseline,
/// whose ceil equation makes `mydiv(X, 0)` undefined, the leaf gains the conjunct `false`, and
/// with Z3 it is refuted (`Unsat`, so the mutant leaf would be discarded) although the mutant has
/// instances of it. The decider for a mutant's leaves decides their feasibility on the mutant's
/// own definition, where the leaf is not refuted; the baseline's own leaves are still decided on
/// the baseline. Without a solver neither is decided.
#[test]
fn a_mutant_leaf_is_admitted_under_the_mutant_definition() {
    use kink_native::feasibility::LeafFeasibility;
    let state = parse_pattern(
        r#"\and{SortS{}}(done{}(VarX:SortInt{}), \equals{SortInt{}, SortS{}}(mydiv{}(VarX:SortInt{}, \dv{SortInt{}}("0")), \dv{SortInt{}}("1")))"#,
    )
    .unwrap();
    let mut baseline = Backend::new(&division(false), "MAIN", BackendOptions::default()).unwrap();
    let mut mutant = Backend::new(&division(true), "MAIN", BackendOptions::default()).unwrap();
    let initial = parse_pattern("done{}(VarX:SortInt{})").unwrap();
    let (own, shared) = baseline
        .with_solver(None, |definition, solver| {
            let own =
                ObservationDecider::new(definition, solver, TestInitialState::of_test(&initial))
                    .shared_leaf_feasibility(&state);
            let shared = mutant.with_solver(None, |leaf_definition, leaf_solver| {
                Ok::<_, k_rust::backend::BackendError>(
                    ObservationDecider::for_leaves_of(
                        definition,
                        leaf_definition,
                        leaf_solver,
                        TestInitialState::of_test(&initial),
                    )
                    .shared_leaf_feasibility(&state),
                )
            })?;
            Ok::<_, k_rust::backend::BackendError>((own, shared))
        })
        .unwrap();
    if SolverProfile::BUILD == SolverProfile::Z3 {
        assert_eq!(own, LeafFeasibility::Unsat);
        assert_ne!(shared, LeafFeasibility::Unsat, "{shared:?}");
    } else {
        assert_eq!(
            (own, shared),
            (LeafFeasibility::Unknown, LeafFeasibility::Unknown)
        );
    }
}

mod kink_tier {
    use super::*;

    /// Re-pin of decision 4 / finding C-09 after COLLROLE (kk:t794-collection-sort-keys): a symbol
    /// plays a collection role only by the role's hook. The well-sorted List whose `unit`,
    /// `element` and `concat` keys name symbols carrying no hook therefore has no symbol that plays
    /// a role: k-rust gives none of them the collection's description, and census rule C, which
    /// flags a symbol k-rust treats as a role when the role is not natural, has nothing to flag.
    /// Each is a plain function symbol of its own declaration, and the census is natural.
    #[test]
    #[ignore = "kink"]
    fn a_compiling_hookless_role_plays_no_role_so_the_census_is_natural() {
        on_a_big_stack(|| {
            let (side, _) = r0b("hooklessrole");
            let census = kink_native::declaration_census(&side).unwrap();
            assert_eq!(
                census.verdict(),
                kink_native::CensusVerdict::Natural,
                "{}",
                census.text()
            );
            assert!(census.findings().is_empty(), "{}", census.text());
        });
    }

    /// Decision 4 / finding C-09: census rule C stays exercised by a definition k-rust compiles
    /// (`r0b/playedconcat.k`). LI's `concat` key names `_LI_`, which carries no hook, so the one
    /// symbol at LI hooked `LIST.concat`, `cc(List, LI)`, plays the concatenation and carries LI's
    /// description (kk:t794-collection-sort-keys). k-rust refuses a key-named role symbol off the
    /// role's signature, but not the symbol that stands in for one, and the LIST.concat hook
    /// signature admits `cc` (each operand is a list whose elements are LI's). Rule C is reachable
    /// only through such a stand-in: `cc` is not at the concatenation's signature `LI LI -> LI`,
    /// so its role is not natural and the census flags it under rule C (`vi-t13`).
    #[test]
    #[ignore = "kink"]
    fn a_stand_in_role_off_the_role_signature_is_refused_by_census_rule_c() {
        on_a_big_stack(|| {
            let (side, _) = r0b("playedconcat");
            let census = kink_native::declaration_census(&side).unwrap();
            eprintln!("PLAYEDCONCAT {}", census.text());
            assert_eq!(
                census.verdict(),
                kink_native::CensusVerdict::Flagged,
                "{}",
                census.text()
            );
            let rule_c = census
                .findings()
                .iter()
                .filter(|finding| finding.class == kink_native::CensusClass::C)
                .map(|finding| finding.symbol.as_str())
                .collect::<Vec<_>>();
            assert_eq!(rule_c, ["Lblcc"], "{}", census.text());
        });
    }

    /// Re-pin R0c-fix-3 deliverable 5 (R0c-fix-2 review minor 3, `r0c/eqcond.k`): k-rust 501f18b9
    /// names an `\equals` between two possibly undefined terms in a rule or equation condition as a
    /// gap of its own answers ("Two gaps remain", `docs/compatibility.md`): its SMT translation has no
    /// model where both sides are undefined, so answers may wrongly be empty, `valid` or `proven`.
    /// `go`'s condition `{ 10 /Int I #Equals 10 /Int I }` is one, and excludes the definition; the K
    /// Bool conditions kompile states as `\equals(C, true)` are not.
    #[test]
    #[ignore = "kink"]
    fn a_condition_that_equates_two_terms_excludes_the_definition() {
        on_a_big_stack(|| {
            let (side, module) = fixture("r0c", "eqcond");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            let go = backend(&side, &module)
                .rule_catalog(None)
                .unwrap()
                .into_iter()
                .find(|rule| rule.label.as_deref() == Some("EQCOND.go"))
                .expect("go")
                .id;
            assert_eq!(exclusions.equals_conditions, std::slice::from_ref(&go));
            assert_eq!(
                exclusions.sentences[&go].label.as_deref(),
                Some("EQCOND.go"),
                "{exclusions:?}"
            );
            assert_eq!(
                exclusions.definition_exclusion(),
                Some(Exclusion::EqualsCondition)
            );
            let (side, module) = fixture("r0c", "nomatch");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert!(exclusions.equals_conditions.is_empty());
            assert_eq!(exclusions.definition_exclusion(), None);
        });
    }

    /// Re-pin R0c-fix-2 deliverable 6 (R0c-fix-1 review major, the reviewer's `scsib.k`): `siba`'s
    /// right-hand side applies `andBool` over `10 /Int (I -Int 1) >Int 0` beside the same-priority
    /// sibling `sibb`. On `sib(1)` k-rust drops `siba`'s undefined candidate and the run is one
    /// complete Stuck leaf `other()` with no undefined-step leaf to read, where a short-circuiting
    /// backend also reaches `res(false)`: the leaf check misses it, and the definition-level rule
    /// excluded it. Before R0c-fix-2 the run was evidence. Since CF-03 the run's own
    /// `shortCircuitReadings` list names `siba`'s reading of the dropped candidate and excludes it.
    #[test]
    #[ignore = "kink"]
    fn a_short_circuit_candidate_beside_a_sibling_excludes_the_definition() {
        on_a_big_stack(|| {
            let (side, module) = fixture("r0c", "scsib");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            let siba = backend(&side, &module)
                .rule_catalog(None)
                .unwrap()
                .into_iter()
                .find(|rule| rule.label.as_deref() == Some("SCSIB.siba"))
                .expect("siba")
                .id;
            assert_eq!(exclusions.short_circuit_results, [siba]);
            assert_causes_are_whole(&exclusions);
            assert_eq!(
                chain(cause_of(
                    &exclusions,
                    "SCSIB.siba",
                    ShortCircuitEffect::Result
                )),
                [("BOOL.and".to_owned(), "INT.tdiv".to_owned())]
            );
            // CF-03: what the analysis flags, read by routes without a run list; before,
            // `definition_exclusion`, which a run of a flagged definition no longer has.
            assert_eq!(
                exclusions.static_exclusion(),
                Some(Exclusion::ShortCircuitReading)
            );
            let execution = run(
                &side,
                &module,
                support::app("Lblsib", vec![support::int(1)]),
            );
            let [leaf] = execution.leaves() else {
                panic!("sib(1): one leaf")
            };
            assert_eq!(leaf.halt, HaltClass::Stuck);
            let leaf_only = DefinitionExclusions {
                short_circuit_results: Vec::new(),
                ..exclusions.clone()
            };
            // CF-03: a run is judged by its `shortCircuitReadings` list, which holds what no leaf
            // shows: the dropped candidate's reading of `10 /Int 0 >Int 0` after `false andBool`,
            // under `siba`, which stays flagged by its id in the facts without the definition's
            // result list.
            let counting = leaf_only.counting_short_circuit_readings(execution.facts());
            assert!(
                !counting.is_empty()
                    && counting
                        .iter()
                        .all(|entry| entry.rewrite_rule_label.as_deref() == Some("SCSIB.siba")),
                "{:?}",
                execution.facts()
            );
            assert_eq!(
                exclusions.run_exclusion(&execution),
                Some(Exclusion::ShortCircuitReading)
            );
            // Re-pin CF-03 (reviewed by Sebastien, 2026-11-04): judged to `short-circuit-reading`
            // for the facts without the definition's result list. The leaf check is no longer read
            // for a run; the run's list holds `siba`'s reading of the dropped candidate, on which
            // the run's result depends, where the leaf check alone saw nothing. Before: None.
            assert_eq!(
                leaf_only.run_exclusion(&execution),
                Some(Exclusion::ShortCircuitReading)
            );
        });
    }

    /// Re-pin R0c-fix-1 deliverable 2 (R0c review 1 major 3, the reviewer's alpha-equivalence probe):
    /// beta reduction through `SUBSTITUTION.substOne`. On `run(app(lam(x, lam(y, x)), y))` the
    /// baseline gives `out(lam(y0, y))` and the mutant, which routes the substitution through `y0`,
    /// the alpha-equivalent `out(lam(y1, y))`: the two differ only in the suffix k-rust mints
    /// (substitution.md 83-88 leaves it to the backend). Neither run is evidence; before R0c-fix-1
    /// neither was flagged and the pair distinguished. Re-pin kink27 R3-CENSUS-RUNLEVEL:
    /// `SUBSTITUTION.substOne` is a k-rust class (`fresh-name`), judged per run, so the census no
    /// longer flags either definition; each run lists the class and is `implementation-chosen-value`
    /// (before: `implementation-chosen-hook`).
    #[test]
    #[ignore = "kink"]
    fn a_substitution_rule_excludes_its_runs_by_their_list() {
        on_a_big_stack(|| {
            let program = parse_pattern(
                r#"Lblrun{}(Lblapp{}(Lbllam{}(\dv{SortKVar{}}("x"), Lbllam{}(\dv{SortKVar{}}("y"), inj{SortKVar{}, SortExp{}}(\dv{SortKVar{}}("x")))), inj{SortKVar{}, SortExp{}}(\dv{SortKVar{}}("y"))))"#,
            )
            .unwrap();
            let mut finals = Vec::new();
            for name in ["lam", "lamm"] {
                let (side, module) = fixture("r0c", name);
                let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
                assert!(
                    exclusions.implementation_chosen.is_empty(),
                    "{name}: {exclusions:?}"
                );
                let execution = run(&side, &module, program.clone());
                let [leaf] = execution.leaves() else {
                    panic!("{name}: one leaf")
                };
                assert_eq!(leaf.halt, HaltClass::Stuck, "{name}");
                finals.push(leaf.branch.state.to_string());
                assert_eq!(
                    chosen(&execution),
                    [("SUBSTITUTION.substOne".to_owned(), "fresh-name".to_owned())],
                    "{name}"
                );
                assert_eq!(
                    exclusions.run_exclusion(&execution),
                    Some(Exclusion::ImplementationChosenValue),
                    "{name}"
                );
            }
            // The two finals differ, by the minted suffix alone.
            assert!(finals[0].contains(r#""y0""#), "{}", finals[0]);
            assert!(finals[1].contains(r#""y1""#), "{}", finals[1]);
            assert_eq!(finals[0].replace(r#""y0""#, r#""y1""#), finals[1]);
        });
    }

    /// Finding C-10: an equation rooted at a collection role symbol (reported by the load as
    /// `IndexedAt(List)`) or a simplification rooted at one (which the load does not report) makes no
    /// collection term of the definition a terminal value; without the flag the same decider gives
    /// the canonical value.
    #[test]
    #[ignore = "kink"]
    fn an_axiom_rooted_at_a_role_symbol_distrusts_collection_terminals() {
        on_a_big_stack(|| {
            for (name, element) in [("rolerooted", "LblListItem"), ("rolesimp", "LblSetItem")] {
                let (side, module) = r0b(name);
                let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
                assert!(!exclusions.collections_trusted(), "{name}: {exclusions:?}");
                assert_eq!(exclusions.definition_exclusion(), None, "{name}");
                let execution = run(
                    &side,
                    &module,
                    support::app("Lblstart", vec![support::int(5)]),
                );
                assert_eq!(exclusions.run_exclusion(&execution), None, "{name}");
                let [leaf] = execution.leaves() else {
                    panic!("{name}: {execution:?}")
                };
                let state = leaf.branch.state.clone();
                let term = match &state {
                    Pattern::And { arguments, .. } => arguments[0].clone(),
                    term => term.clone(),
                };
                assert!(format!("{term:?}").contains(element), "{name}: {term:?}");
                let initial = support::initial_state(
                    support::app("Lblstart", vec![support::int(5)]),
                    "SortProg",
                );
                backend(&side, &module)
                    .with_solver(None, |definition, solver| {
                        let trusted = ObservationDecider::new(
                            definition,
                            solver,
                            TestInitialState::of_test(&initial),
                        );
                        assert!(trusted.terminal_value(&term).is_some(), "{name}");
                        let distrusted = ObservationDecider::new(
                            definition,
                            solver,
                            TestInitialState::of_test(&initial),
                        )
                        .trusting_collections(exclusions.collections_trusted());
                        assert_eq!(distrusted.terminal_value(&term), None, "{name}");
                        Ok::<_, k_rust::backend::BackendError>(())
                    })
                    .unwrap();
            }
        });
    }

    /// Re-pin R0c-fix-4 (R0c-fix-3 review minor 6, `r0c/eqlemma.k`): the scan reads every axiom's
    /// antecedents and both sides of its conclusion, whatever its left-hand side: the requires of a
    /// `#Ceil` lemma, an equation's `ensures` and a rewrite rule's `ensures` each hold
    /// `{ I #Equals .. }`, and each is listed; the equation `f` without one is not.
    #[test]
    #[ignore = "kink"]
    fn an_equality_in_a_lemma_or_an_ensures_excludes_the_definition() {
        on_a_big_stack(|| {
            let (side, module) = fixture("r0c", "eqlemma");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            let catalog = backend(&side, &module).rule_catalog(None).unwrap();
            let id = |label: &str| {
                catalog
                    .iter()
                    .find(|rule| rule.label.as_deref() == Some(label))
                    .unwrap_or_else(|| panic!("{label}"))
                    .id
                    .clone()
            };
            let mut expected = ["EQLEMMA.fceil", "EQLEMMA.g", "EQLEMMA.go"]
                .map(id)
                .to_vec();
            expected.sort();
            let mut found = exclusions.equals_conditions.clone();
            found.sort();
            assert_eq!(found, expected);
            assert!(!found.contains(&id("EQLEMMA.f")));
            assert_eq!(
                exclusions.definition_exclusion(),
                Some(Exclusion::EqualsCondition)
            );
        });
    }

    /// Re-pin R0-tail (R0c-fix-4 review minor 1, `r0c/eqexists.k`): a rewrite rule with an
    /// existential variable has its right-hand side under `\exists ?Y`, and the scan reads its
    /// `ensures` there too. `go`'s `{ ?Y #Equals 10 /Int I }` and `gy`'s two equalities are each
    /// listed, and `plain` is not. At 1ee9955 the scan read only an `\and` at the top of the right-hand
    /// side, and this definition was compared (the reviewer's probe: `equals_conditions []`).
    #[test]
    #[ignore = "kink"]
    fn an_equality_in_an_existential_ensures_excludes_the_definition() {
        on_a_big_stack(|| {
            let (side, module) = fixture("r0c", "eqexists");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            let catalog = backend(&side, &module).rule_catalog(None).unwrap();
            let id = |label: &str| {
                catalog
                    .iter()
                    .find(|rule| rule.label.as_deref() == Some(label))
                    .unwrap_or_else(|| panic!("{label}"))
                    .id
                    .clone()
            };
            let mut expected = ["EQEXISTS.go", "EQEXISTS.gy"].map(id).to_vec();
            expected.sort();
            let mut found = exclusions.equals_conditions.clone();
            found.sort();
            assert_eq!(found, expected);
            assert!(!found.contains(&id("EQEXISTS.plain")));
            assert_eq!(
                exclusions.definition_exclusion(),
                Some(Exclusion::EqualsCondition)
            );
        });
    }

    /// Re-pin R0c-fix-1 deliverable 3 (R0c review 1 minor, the reviewer's probe): a definition with a
    /// `stdout` stream cell gets the prelude's stream rules, which apply `#write` (`IO.write`) and
    /// `Float2String`, with their prelude `Source`. The census reads every rewrite rule whatever its
    /// source; R0c-fix-1 flagged the definition (before, the rules' source,
    /// `krust-builtin://domains.md`, hid them). Since KINK-CENSUS-RUNLIST both hooks are on the run
    /// list: k-rust cannot evaluate either in an execute request, and a run that needs one lists it
    /// on `unsupportedHooks`. So the census holds neither, and the definition is not excluded,
    /// though the copied rules are still there (the stdout rules of the compiled definition apply
    /// both hooks). Since k-rust's Float conversions `Float2String` is k-rust's class
    /// `float-spelling` instead, judged by the run's `implementationChosenValues` list, and still
    /// no census hook.
    #[test]
    #[ignore = "kink"]
    fn prelude_stream_rules_no_longer_flag_a_stream_definition() {
        on_a_big_stack(|| {
            let (side, module) = fixture("r0c", "outs");
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            assert!(
                exclusions.implementation_chosen.is_empty(),
                "{exclusions:?}"
            );
            assert_eq!(exclusions.definition_exclusion(), None);
            let rules = backend(&side, &module).rule_catalog(None).unwrap();
            assert!(
                rules
                    .iter()
                    .any(|rule| rule.label.as_deref() == Some("STDOUT-STREAM.stdoutWrite")),
                "{rules:?}"
            );
        });
    }

    /// KINK-CENSUS-RUNLIST (fz26): the census reads only the open hooks k-rust evaluates without a
    /// run-level record. Fixtures in `testdata/k/runlist` (also run end to end by kink-flow's
    /// `census_runlist` tests):
    /// - `iopw` applies `#write` and `#getc` in right-hand sides: nothing in the census, no
    ///   definition exclusion (before: `IO.getc` and `IO.write`, `implementation-chosen-hook`);
    /// - `lhsio` applies `#getc` in a left-hand-side map key: the same (before: `IO.getc`);
    /// - `iop` (`iopw` with a rule applying `Bytes2String(String2Bytes("ab"))`) and `lhs` (the pair
    ///   in a left-hand-side map key): nothing in the census, no definition exclusion (before
    ///   definition-exclusion v11: the bytes pair, `implementation-chosen-hook`; KCore's registry
    ///   decided the pair's map, `bytes-string-char-map` = `latin1`, which KCore's text settles
    ///   since T461ROWS, kk:t461-bytes-string-char-map, and k-rust evaluates exactly it, so a run
    ///   is judged by its own lists);
    /// - stock SIMPLE (untyped, K's pl-tutorial `simple-untyped.md`, unedited), whose stream cells
    ///   get the prelude's stream rules: no definition exclusion (before: `IO.getc`, `IO.write` and
    ///   `STRING.float2string` in the copied rules).
    #[test]
    #[ignore = "kink"]
    fn the_census_reads_only_open_hooks_k_rust_evaluates_without_a_record() {
        on_a_big_stack(|| {
            let census = |side: &ValidatedDefinition, module: &str| {
                let exclusions = DefinitionExclusions::of_validated(side, module).unwrap();
                let hooks = exclusions
                    .implementation_chosen
                    .iter()
                    .map(|reference| reference.hook.clone())
                    .collect::<BTreeSet<_>>();
                (hooks, exclusions.definition_exclusion())
            };
            for name in ["iopw", "lhsio", "iop", "lhs"] {
                let (side, module) = fixture("runlist", name);
                let (hooks, exclusion) = census(&side, &module);
                assert!(hooks.is_empty(), "{name}: {hooks:?}");
                assert_eq!(exclusion, None, "{name}");
            }
            let loaded = support::load_path(
                &support::dir().join("runlist/simple-untyped.md"),
                "SIMPLE-UNTYPED",
            );
            let side = NativeValidator::bind(loaded, CompileOptions::default())
                .compile_baseline()
                .unwrap();
            let module = k_rust::kast::identifier::encode("SIMPLE-UNTYPED");
            let (hooks, exclusion) = census(&side, &module);
            assert!(hooks.is_empty(), "{hooks:?}");
            assert_eq!(exclusion, None);
        });
    }
}

/// KINK-PATHSET-FALLBACK (D39), the counterexample of k-rust's merge differential at kink's
/// level (`testdata/k/stateset/remainder.k`; k-rust
/// `a_refuted_remainder_below_a_merged_state_names_the_witness_paths_producing_rule`). The
/// remainder of `pr` below the merged `p(X)` is refuted by its own normalization, so its `Trivial`
/// leaf names the rule that produced `p(X)`: the state set names the witness path's `g1`, the path
/// set `g1` and `g2`. `g2` carries `preserves-definedness`, so the path set's leaf rule reads a
/// contradiction that nothing shows (`g2`'s result is defined); the state set reads none.
///
/// - REMAINDER (no record on the list): the path set is excluded with a leaf contradiction; the
///   state set is not excluded, which is the first-principles answer.
/// - REMAINDER-RECORD (a covered candidate contradicts `tz`'s `total` claim, a record on the list
///   that no leaf carries): both are excluded; only the path set has a leaf contradiction, so
///   kink-campaign keeps a path-set baseline per test and refuses a state-set one (fail-closed).
///
/// A remainder exists only where the solver finds it satisfiable, so the test is Z3-only.
#[cfg(feature = "z3")]
#[test]
fn a_refuted_remainder_below_a_merged_state_is_read_on_the_state_set() {
    use kink_native::execution::{ResultModality, ResultRun};
    on_a_big_stack(|| {
        for (module, record) in [("REMAINDER", false), ("REMAINDER-RECORD", true)] {
            let loaded = support::load_path(&support::dir().join("stateset/remainder.k"), module);
            let side = NativeValidator::bind(loaded, CompileOptions::default())
                .compile_baseline()
                .unwrap_or_else(|e| panic!("{module}: {e}"));
            let module = k_rust::kast::identifier::encode(module);
            let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
            let catalog = backend(&side, &module).rule_catalog(None).unwrap();
            let label = |id: &str| {
                catalog
                    .iter()
                    .find(|rule| rule.id == id)
                    .and_then(|rule| rule.label.clone())
                    .unwrap_or_default()
            };
            let condition = parse_pattern(
                r#"\equals{SortBool{}, SortGeneratedTopCell{}}(\dv{SortBool{}}("true"), Lbl'UndsEqlsSlshEqls'Int'Unds'{}(Lblh{}(VarX:SortInt{}), \dv{SortInt{}}("3")))"#,
            )
            .unwrap();
            let state = Pattern::And {
                sort: k_rust::kore::ast::Sort::Application {
                    name: "SortGeneratedTopCell".into(),
                    arguments: Vec::new(),
                },
                arguments: vec![
                    support::initial_state(
                        support::app("Lblx", vec![support::var("VarX", "SortInt")]),
                        "SortProg",
                    ),
                    condition,
                ],
            };
            let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
            let read = |modality| {
                let execution = adapter
                    .execute_result(
                        &mut backend(&side, &module),
                        &state,
                        budget(),
                        ResultRun {
                            guards: false,
                            bindings: false,
                            modality,
                            max_work: None,
                            max_polls: None,
                        },
                    )
                    .unwrap();
                assert_eq!(execution.modality(), modality, "{module}");
                let named = execution
                    .leaves()
                    .iter()
                    .filter(|leaf| leaf.halt == HaltClass::Trivial)
                    .map(|leaf| label(&leaf.undefined_rule.as_ref().expect("names a rule").id))
                    .collect::<Vec<_>>();
                (
                    named,
                    exclusions.contradiction_on_a_leaf(&execution),
                    exclusions.run_exclusion(&execution),
                )
            };
            let excluded = record.then_some(Exclusion::ContradictedClaim);
            assert_eq!(
                read(ResultModality::StateSet),
                (vec!["REMAINDER.g1".to_owned()], false, excluded),
                "{module}"
            );
            assert_eq!(
                read(ResultModality::PathSet),
                (
                    vec!["REMAINDER.g1".to_owned(), "REMAINDER.g2".to_owned()],
                    true,
                    Some(Exclusion::ContradictedClaim)
                ),
                "{module}"
            );
        }
    });
}

/// fz26 KINK-PATHSET-FALLBACK, the soundness guards (`testdata/k/stateset/guards.k`): each leaf
/// kind kink reads, reached by two converging paths, gives the same exclusion and the same leaf
/// contradiction (which admission reads) on the state set as on the path set of the same request,
/// and every state-set leaf without a configuration is one of the path set's.
/// - `two(0)`: one `Trivial` leaf naming the `preserves-definedness` rule `join` (no producing
///   rule) against two; excluded with a leaf contradiction.
/// - `tc(0)`: one `Trivial` leaf with `contradictedTotal` against two; excluded with a leaf
///   contradiction.
/// - `ab(0)`: the record is on an absorbed arrival's prefix only: the state set's one leaf is clean
///   and the run's list holds the record, so the run is excluded with no leaf contradiction, as the
///   path set's, whose leaf of that path carries the record only as a diagnostic.
#[test]
fn a_state_set_with_converging_undefined_leaves_is_excluded_as_its_path_set() {
    use kink_native::execution::{ResultModality, ResultRun};
    on_a_big_stack(|| {
        let (side, module) = fixture("stateset", "guards");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let catalog = backend(&side, &module).rule_catalog(None).unwrap();
        let label = |id: &str| {
            catalog
                .iter()
                .find(|rule| rule.id == id)
                .and_then(|rule| rule.label.clone())
                .unwrap_or_default()
        };
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        for (symbol, leaves, rule, leaf_contradiction) in [
            ("Lbltwo", 1, Some("GUARDS.join"), true),
            ("Lbltc", 1, Some("GUARDS.tmv"), true),
            ("Lblab", 1, None, false),
        ] {
            let state =
                support::initial_state(support::app(symbol, vec![support::int(0)]), "SortProg");
            let read = |modality| {
                adapter
                    .execute_result(
                        &mut backend(&side, &module),
                        &state,
                        budget(),
                        ResultRun {
                            guards: false,
                            bindings: false,
                            modality,
                            max_work: None,
                            max_polls: None,
                        },
                    )
                    .unwrap()
            };
            let (state_set, path_set) = (
                read(ResultModality::StateSet),
                read(ResultModality::PathSet),
            );
            assert_eq!(state_set.modality(), ResultModality::StateSet, "{symbol}");
            assert_eq!(state_set.leaves().len(), leaves, "{symbol}");
            assert_eq!(path_set.leaves().len(), 2 * leaves, "{symbol}");
            for leaf in state_set.leaves() {
                assert_eq!(
                    leaf.undefined_rule
                        .as_ref()
                        .map(|r| label(&r.id))
                        .as_deref(),
                    rule,
                    "{symbol}"
                );
                if leaf.halt == HaltClass::Trivial {
                    assert!(path_set.leaves().contains(leaf), "{symbol}: {leaf:?}");
                }
            }
            for execution in [&state_set, &path_set] {
                assert_eq!(
                    exclusions.contradiction_on_a_leaf(execution),
                    leaf_contradiction,
                    "{symbol} {:?}",
                    execution.modality()
                );
                assert_eq!(
                    exclusions.run_exclusion(execution),
                    Some(Exclusion::ContradictedClaim),
                    "{symbol} {:?}",
                    execution.modality()
                );
                assert!(
                    !execution.facts().contradicted_claims.is_empty(),
                    "{symbol}"
                );
            }
            if symbol == "Lbltc" {
                assert!(state_set.leaves()[0].contradicted_total.is_some());
            }
        }
    });
}

/// fz26 KINK-PATHSET-FALLBACK, the `Vacuous` guard (`testdata/k/stateset/remainder.k` with the
/// initial condition `f(X) =/=Int 3` for a total `f` that is 3 at 0): `pr`'s remainder below the
/// merged `p(X)` is `X ==Int 0` beside that condition, which the definition refutes; neither run
/// is excluded, whichever stage refutes it.
/// - `g`, whose equation `g0` is `concrete`: it stays an axiom of the definition (`g(0) = 3`),
///   and no solver summary reads it only because summary admission refuses a `concrete` equation
///   (a summary admission policy, `Rejected::Restricted`, not the meaning of `concrete`), so the
///   solver finds the remainder satisfiable and its normalization refutes it with no undefined
///   term. It is a `Vacuous` leaf, one in the state set and one per path in the path set, beside
///   the `Stuck` `q(X)`; the bridge discards it.
/// - `gs`, the same function with an unconstrained equation: the solver's summary of `gs` reads
///   `gs0` as `gs(X) = 3` where `X = 0` (and `gs`'s own value elsewhere), so the remainder is
///   unsatisfiable and is no leaf: only the `Stuck` `q(X)` is left, once per run.
///
/// Z3-only, as the remainder needs a solver.
#[cfg(feature = "z3")]
#[test]
fn a_vacuous_remainder_below_a_merged_state_excludes_neither_run() {
    use kink_native::execution::{ResultModality, ResultRun};
    on_a_big_stack(|| {
        let loaded = support::load_path(&support::dir().join("stateset/remainder.k"), "REMAINDER");
        let side = NativeValidator::bind(loaded, CompileOptions::default())
            .compile_baseline()
            .unwrap();
        let module = k_rust::kast::identifier::encode("REMAINDER");
        let exclusions = DefinitionExclusions::of_validated(&side, &module).unwrap();
        let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
        // (function, modality, Vacuous leaves, Stuck leaves)
        for (function, modality, vacuous, stuck) in [
            ("Lblg", ResultModality::StateSet, 1, 1),
            ("Lblg", ResultModality::PathSet, 2, 2),
            ("Lblgs", ResultModality::StateSet, 0, 1),
            ("Lblgs", ResultModality::PathSet, 0, 2),
        ] {
            let condition = parse_pattern(&format!(
                r#"\equals{{SortBool{{}}, SortGeneratedTopCell{{}}}}(\dv{{SortBool{{}}}}("true"), Lbl'UndsEqlsSlshEqls'Int'Unds'{{}}({function}{{}}(VarX:SortInt{{}}), \dv{{SortInt{{}}}}("3")))"#,
            ))
            .unwrap();
            let state = Pattern::And {
                sort: k_rust::kore::ast::Sort::Application {
                    name: "SortGeneratedTopCell".into(),
                    arguments: Vec::new(),
                },
                arguments: vec![
                    support::initial_state(
                        support::app("Lblx", vec![support::var("VarX", "SortInt")]),
                        "SortProg",
                    ),
                    condition,
                ],
            };
            let execution = adapter
                .execute_result(
                    &mut backend(&side, &module),
                    &state,
                    budget(),
                    ResultRun {
                        guards: false,
                        bindings: false,
                        modality,
                        max_work: None,
                        max_polls: None,
                    },
                )
                .unwrap();
            let count = |halt| {
                execution
                    .leaves()
                    .iter()
                    .filter(|leaf| leaf.halt == halt)
                    .count()
            };
            assert_eq!(
                (count(HaltClass::Vacuous), count(HaltClass::Stuck)),
                (vacuous, stuck),
                "{function} {modality:?}"
            );
            assert_eq!(
                execution.leaves().len(),
                vacuous + stuck,
                "{function} {modality:?}"
            );
            assert!(!exclusions.contradiction_on_a_leaf(&execution));
            assert_eq!(
                exclusions.run_exclusion(&execution),
                None,
                "{function} {modality:?}"
            );
        }
    });
}

/// A KNOWN GAP, not desired behaviour (KINK-PD-SYMBOLIC-INSTANCE, D40; the KINK-PATHSET-FALLBACK
/// review's probe, `testdata/k/stateset/rpd.k`). `g1` carries `preserves-definedness` but its
/// result is undefined at X = 0. On the symbolic `a(X)` (RPD-LATER) the run reaches that
/// instance only through `pz`'s narrowing, one step later: its leaves are a `Trivial` leaf naming
/// `pz` and a `Stuck` leaf, it carries no contradicted-claim record, no leaf names a
/// `preserves-definedness` rule, and so it is not excluded, though g1's claim is false on an
/// instance it reaches. On the ground `a(0)` (RPD-GROUND) g1's own step shows the `\bottom`, and
/// the record excludes the run. Both readings are the same in either modality, so the gap does
/// not depend on the state set. This test pins today's behaviour so that a fix (k-rust recording
/// the contradiction, or kink deciding it) shows up here; it is a gap to close, not a guarantee.
/// Z3-only: the `Stuck` remainder needs a solver.
///
/// GAP K18 (kink27's gap round, K18 C6 bcec7f4dd, the revert of fb8d4d58a's rule): the gap is
/// not closed (no record, no exclusion), but RPD-LATER's `Trivial` leaf naming `pz` is gone, and
/// its one leaf is the `Stuck` `p(X, h(X))` with no constraint. `pz` binds `Y` to `h(X)`, so
/// its applicability is `⌈h(X)⌉ ∧ X = 0`; a top-level `\ceil` conjunct is now simplified under
/// its sibling equality, to `⌈h(0)⌉`, which `h0` makes `⌈1 /Int 0⌉`, `\bottom`: `pz` applies to
/// no instance. The leaf set means what it meant: the `Trivial` leaf's constraint
/// `⌈h(X)⌉ ∧ X = 0` had no instance, and the `Stuck` remainder `\not(⌈h(X)⌉ ∧ X = 0)` was
/// `\top`. At X = 0 the configuration `p(0, h(0))` is `\bottom`, so it is no state, as before;
/// what the symbolic run no longer shows is a leaf that names a rule at that instance.
#[cfg(feature = "z3")]
#[test]
fn known_gap_a_pd_claim_false_at_a_narrowed_symbolic_instance_is_not_excluded() {
    use kink_native::execution::{ResultModality, ResultRun};
    on_a_big_stack(|| {
        for (module, argument, excluded) in [
            ("RPD-LATER", support::var("VarX", "SortInt"), None),
            (
                "RPD-GROUND",
                support::int(0),
                Some(Exclusion::ContradictedClaim),
            ),
        ] {
            let loaded = support::load_path(&support::dir().join("stateset/rpd.k"), module);
            let side = NativeValidator::bind(loaded, CompileOptions::default())
                .compile_baseline()
                .unwrap_or_else(|e| panic!("{module}: {e}"));
            let encoded = k_rust::kast::identifier::encode(module);
            let exclusions = DefinitionExclusions::of_validated(&side, &encoded).unwrap();
            let catalog = backend(&side, &encoded).rule_catalog(None).unwrap();
            let label = |id: &str| {
                catalog
                    .iter()
                    .find(|rule| rule.id == id)
                    .and_then(|rule| rule.label.clone())
                    .unwrap_or_default()
            };
            let state =
                support::initial_state(support::app("Lbla", vec![argument.clone()]), "SortProg");
            let adapter = ExecutionAdapter::with_profile(SolverProfile::BUILD);
            let read = |modality| {
                let execution = adapter
                    .execute_result(
                        &mut backend(&side, &encoded),
                        &state,
                        budget(),
                        ResultRun {
                            guards: false,
                            bindings: false,
                            modality,
                            max_work: None,
                            max_polls: None,
                        },
                    )
                    .unwrap();
                let mut leaves = execution
                    .leaves()
                    .iter()
                    .map(|leaf| {
                        (
                            leaf.halt,
                            leaf.undefined_rule.as_ref().map(|rule| label(&rule.id)),
                        )
                    })
                    .collect::<Vec<_>>();
                leaves.sort_by_key(|(halt, _)| format!("{halt:?}"));
                (
                    leaves,
                    execution.facts().contradicted_claims.len(),
                    exclusions.contradiction_on_a_leaf(&execution),
                    exclusions.run_exclusion(&execution),
                )
            };
            let state_set = read(ResultModality::StateSet);
            assert_eq!(state_set, read(ResultModality::PathSet), "{module}");
            assert_eq!(state_set.3, excluded, "{module}: {state_set:?}");
            if module == "RPD-LATER" {
                assert_eq!(
                    state_set,
                    // GAP K18: no `Trivial` leaf naming `pz` (its applicability is `\bottom`).
                    (vec![(HaltClass::Stuck, None)], 0, false, None),
                    "{module}"
                );
            } else {
                assert!(state_set.1 > 0, "{module}: the record");
            }
        }
    });
}
