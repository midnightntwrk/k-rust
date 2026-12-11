//! Runs through the open point `bytes-negative-start` (`kk:t447-replaceat-memset-negative-start`),
//! in kink's reading mode, k-rust's default mode (kink-native `execution::READING_MODE`): a step
//! whose successors depend on a decided parameter of KCore's registry takes its default or
//! policy pick and records it, and one whose successors depend on an undecided parameter takes
//! no reading of it, and its leaf is `Indeterminate`, so the path is incomplete. Since k-rust's
//! DECIDE4 every registry row is decided, `bytes-negative-start` at `no-value`, so no run here
//! stops: each expects the default-mode answer, the decided path end to end, and the reading the
//! mutant's leaves record. Every test was written for a stop at the then undecided point; what
//! each pinned of the open-point handling is pinned at unit level on synthetic inputs, which its
//! doc names (kink `trust.md`, "What every verdict holds under"):
//!
//! - one-sided kills beside open-point leaves (v8), and the runs they are not taken from: kink-native
//!   `bridge::tests::work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run`;
//! - the clause a cause names an open point by: kink-flow
//!   `report::tests::a_census_names_each_open_point_its_leaves_stopped_at`;
//! - the open-point leaf of a guard at the point, and the `owise` equation a strict run leaves
//!   untried beside it: kink-native `tests/run_facts.rs`,
//!   `a_guard_at_an_open_point_stops_and_neither_guard_lists_an_unsupported_hook`, strict half.
//!
//! `mid(I)` steps to `lengthBytes(replaceAtBytes(b"abc", I -Int 7, b"xy"))`, at `I = 5` (and 6) a
//! nonempty replacement at the negative index -2 (-1) whose end, 0 (1), is below the length 3:
//! under `no-value` the application has no value, so `mid`'s step has no successor and `mid(5)`
//! is a `Trivial` end recording the reading, and `applied-blocks` of
//! `rule-blocks-with-undefined-result` since k-rust's t03 (`APPLIED_BLOCKS`). An undefined step a lower rule may take reads
//! `rule-blocks-with-undefined-result` at its decided default `applied-blocks` (a strict run
//! stopped there, v10)
//! (`an_undefined_step_a_lower_rule_may_take_reads_the_decided_applied_blocks`). (Before KDEFRUN
//! the point was `mint-literal-out-of-range`, guarding `mid`'s two rules with `511p8 ==K 255p8`;
//! default mode decides it as `residue`, and the fixture needed Z3's sort inference for `MInt{8}`.
//! It reads no machine integer now, so it runs in every profile.)

use kink_flow::{
    FlowManifest, MutationList,
    search::{RunMode, RunOptions, run_with},
};
use serde_json::Value;
use std::{fs, path::Path, path::PathBuf};

/// The open application over the variable `var`: `replaceAtBytes` at the index `var - 7`, which
/// at 5 and at 6 (`forks`) is negative with the end in range, the point `bytes-negative-start`
/// (decided `no-value` since DECIDE4: the application has no value). The index is the rule's
/// variable, so `forks`' second path, at 6, meets the point too.
fn open(var: &str) -> String {
    format!("lengthBytes(replaceAtBytes(b\"abc\", {var} -Int 7, b\"xy\"))")
}

/// `mid(I)`'s one rule, whose right-hand side is the open application: under `no-value` the step
/// from `mid(5)` has no successor, so `mid(5)` is an end recording the reading (a strict run
/// stops in the successor's normalization at the point, and `mid(5)` has no end there). A rule
/// guarded by the open application stops a strict run the same way: its leaf's `OpenPoint` cause
/// names the parameter, and k-rust lists nothing on the run's `unsupportedHooks`, so the run is
/// not excluded (kink-native `tests/run_facts.rs`,
/// `a_guard_at_an_open_point_stops_and_neither_guard_lists_an_unsupported_hook`).
fn open_rules() -> String {
    let open = open("I");
    format!("  rule [a]: <k> mid(I:Int) => {open} ...</k>\n")
}

/// `go(5)` steps to `keep(5)` and ends in 5. Each mutation of `mutations` replaces `keep(I)` in
/// rule `go` by its text, one of the specification's other terms:
/// - `mid(I)`, whose step has no successor under `no-value`;
/// - `fork(I)`, which ends in 9 on one path and steps to `mid(5)` on the other;
/// - `forks(I)`, which ends in 9 and steps to `mid(5)` and to `mid(6)`;
/// - `deep(I)`, which is `fork(I)` with a third path that climbs past `[budget] max_depth`;
/// - `calc(I)`, which steps to `mid(5)` and to `f(5)`, a function whose one equation gives the
///   open application, which has no value at 5 (with [`Function::Open`]), or whose equation
///   guarded by the open application stands beside an `owise` one, which applies at 5 since the
///   guard is not true there (with [`Function::Guarded`]);
/// - `lit(I)`, which steps to `mid(5)` and to `wide(5)`, whose rule's right-hand side is the
///   open application itself;
/// - `undef(I)`, which is `fork(I)` with a third path to `zap(5)`, whose one step's result is
///   undefined (`I /Int 0`), a `Trivial` leaf (an undefined candidate beside a defined one of the
///   same step is rolled back, and leaves none);
/// - `zop(I)`, whose rule's result is undefined beside an `owise` rule that would apply, so its
///   step depends on `rule-blocks-with-undefined-result`, which is decided;
/// - `lg(I)`, whose rule's result `g(I)` a false ceil lemma states defined (`g(I) = I /Int 0`
///   beside `#Ceil(g(_)) => #Top`), beside an `owise` rule that gives `I`;
/// - `lh(I)`, the same with `I %Int 0`, which a false ceil lemma over the hooked `%Int` states
///   defined.
fn ends(mutations: &[(&str, &str)], function: Function) -> (String, String, String) {
    let flow = "[spec]\nentry = \"open.k\"\nmain_module = \"OPEN\"\nsyntax_module = \
                \"OPEN-SYNTAX\"\n\n[budget]\nmax_depth = 4\n\n[[program]]\nid = \
                \"five\"\nfile = \"programs/five.open\"\n"
        .to_owned();
    let function = f_rules(function);
    let specification = format!(
        "{}  syntax Exp ::= keep(Int) | mid(Int) | fork(Int) | forks(Int) | deep(Int) | \
         climb(Int) | calc(Int) | lit(Int) | wide(Int) | undef(Int) | zap(Int) | zop(Int) | lg(Int) \
         | lh(Int)\n  rule [go]: <k> go(I:Int) => keep(I) ...</k>\n  rule [keep]: <k> \
         keep(I:Int) => I ...</k>\n  rule [fork-mid]: <k> fork(I:Int) => mid(I) ...</k>\n  rule \
         [fork-nine]: <k> fork(_:Int) => 9 ...</k>\n  rule [forks-mid]: <k> forks(I:Int) => \
         mid(I) ...</k>\n  rule [forks-next]: <k> forks(I:Int) => mid(I +Int 1) ...</k>\n  rule \
         [forks-nine]: <k> forks(_:Int) => 9 ...</k>\n  rule [deep-fork]: <k> deep(I:Int) => \
         fork(I) ...</k>\n  rule [deep-climb]: <k> deep(_:Int) => climb(0) ...</k>\n  rule \
         [climb]: <k> climb(N:Int) => climb(N +Int 1) ...</k>\n  rule [calc-mid]: <k> \
         calc(I:Int) => mid(I) ...</k>\n{function}  rule [lit-mid]: <k> lit(I:Int) => mid(I) ...</k>\n  rule [lit-wide]: <k> \
         lit(I:Int) => wide(I) ...</k>\n  rule [wide]: <k> wide(I:Int) => {wide} ...</k>\n  rule \
         [undef-fork]: <k> undef(I:Int) => fork(I) ...</k>\n  rule [undef-zap]: <k> \
         undef(I:Int) => zap(I) ...</k>\n  rule [zap]: <k> zap(I:Int) => I /Int 0 ...</k>\n  rule [zop]: <k> zop(I:Int) => I /Int 0 \
         ...</k>\n  rule [zop-owise]: <k> zop(_:Int) => 7 ...</k> [owise]\n\
         {LATE_RULES}{open_rules}endmodule\n",
        header(""),
        open_rules = open_rules(),
        wide = open("I")
    );
    let mutations = mutations
        .iter()
        .map(|(id, replace)| {
            format!(
                "[[mutation]]\nid = \"{id}\"\nmisunderstanding = \"a test mutation\"\n  \
                 [[mutation.edit]]\n  rule = \"go\"\n  find = \"keep(I)\"\n  replace = \
                 \"{replace}\"\n\n"
            )
        })
        .collect();
    (flow, specification, mutations)
}

/// `lg` and `lh`: each step's right-hand side is undefined at 5, and a false unconditional ceil
/// lemma states it defined, so the step commits and blocks its `owise` rule, and only the
/// successor's normalization finds `\bottom` (a "late bottom", kink `trust.md`). An equation
/// of the definition refutes `g`'s lemma; only `%Int`'s hook refutes `%Int`'s.
const LATE_RULES: &str = "  syntax Int ::= g(Int) [function]\n  rule [g]: g(I:Int) => I /Int 0\n  \
                          rule [g-defined]: #Ceil(g(_:Int)) => #Top [simplification]\n  rule \
                          [lg]: <k> lg(I:Int) => g(I) ...</k>\n  rule [lg-owise]: <k> lg(I:Int) \
                          => I ...</k> [owise]\n  rule [rem-defined]: #Ceil(_:Int %Int _:Int) => \
                          #Top [simplification(10)]\n  rule [lh]: <k> lh(I:Int) => I %Int 0 \
                          ...</k>\n  rule [lh-owise]: <k> lh(I:Int) => I ...</k> [owise]\n";

/// Which function `f` the fixture declares for `calc` to step to.
#[derive(Clone, Copy)]
enum Function {
    /// No `f`, and no step of `calc` to it.
    None,
    /// `f`'s one equation gives the open application.
    Open,
    /// `f`'s equation `f-open` gives `I` where the open application is positive, beside the
    /// `owise` equation `f-owise`, which gives 0 where `f-open` does not apply: at 5 its guard
    /// has no value under `no-value`, so `f-owise` gives 0 (a strict run leaves both untried
    /// there, the guard being open).
    Guarded,
}

/// `f`, `calc`'s step to it, and `f`'s equations as `function` says, if any. (Until KDEFRUN the
/// guarded equation's guard was the open literal `511p8 ==K 255p8`.)
fn f_rules(function: Function) -> String {
    let equations = match function {
        Function::None => return String::new(),
        Function::Open => format!("  rule [f-open]: f(I:Int) => {}\n", open("I")),
        Function::Guarded => format!(
            "  rule [f-open]: f(I:Int) => I requires {} >Int 0\n  rule [f-owise]: f(_:Int) => 0 \
             [owise]\n",
            open("I")
        ),
    };
    format!(
        "  syntax Int ::= f(Int) [function]\n  rule [calc-f]: <k> calc(I:Int) => f(I) \
         ...</k>\n{equations}"
    )
}

/// `go(5)` appends 5 to the observed log `out`, passes the point `said` and ends in 5.
/// `say-louder` makes it append 6, pass `said` and step to `mid(5)`, whose step has no successor
/// under `no-value`.
fn channel() -> (String, String, String) {
    let flow = "[spec]\nentry = \"open.k\"\nmain_module = \"OPEN\"\nsyntax_module = \
                \"OPEN-SYNTAX\"\n\n[[observe.point]]\nname = \"said\"\nbefore = [\"OPEN.keep\", \
                \"OPEN.settle\"]\nstutter = \"collapse\"\n\n[[observe.log]]\nname = \"out\"\ncell = \
                \"out\"\nat = [\"said\"]\n\n[[program]]\nid = \"five\"\nfile = \
                \"programs/five.open\"\n";
    let specification = format!(
        "{}  syntax Exp ::= say(Int) | loud(Int) | keep(Int) | settle(Int) | mid(Int)\n  rule \
         [go]: <k> go(I:Int) => say(I) ...</k>\n  rule [say]: <k> say(I:Int) => keep(I) ...</k> \
         <out> L => L ListItem(I) </out>\n  rule [loud]: <k> loud(I:Int) => settle(I) ...</k> \
         <out> L => L ListItem(I +Int 1) </out>\n  rule [keep]: <k> keep(I:Int) => I ...</k>\n  \
         rule [settle]: <k> settle(I:Int) => mid(I) ...</k>\n{open_rules}endmodule\n",
        header(" <out> .List </out>"),
        open_rules = open_rules()
    );
    let mutations = "[[mutation]]\nid = \"say-louder\"\nmisunderstanding = \"a test \
                     mutation\"\n  [[mutation.edit]]\n  rule = \"go\"\n  find = \"say(I)\"\n  \
                     replace = \"loud(I)\"\n";
    (flow.to_owned(), specification, mutations.to_owned())
}

/// The modules up to the main module's own sorts and rules, with `cells` after `<k>`.
fn header(cells: &str) -> String {
    format!(
        "module OPEN-SYNTAX\n  imports INT-SYNTAX\n  syntax Exp ::= Int | \"go\" \"(\" Int \
         \")\"\nendmodule\n\nmodule OPEN\n  imports OPEN-SYNTAX\n  imports INT\n  imports LIST\n  \
         imports BYTES\n  imports BOOL\n  imports K-EQUAL\n  configuration <k> $PGM:Exp \
         </k>{cells}\n  syntax KResult ::= Int\n"
    )
}

/// The rows of one `run` of the flow `(flow, specification, mutations)` in a directory of its
/// own.
fn rows(name: &str, fixture: (String, String, String)) -> Vec<Value> {
    let mut runs = runs(name, fixture, &[RunMode::Search]);
    runs.pop().unwrap().0
}

/// The rows of each run of `modes`, one after another, of the flow `(flow, specification,
/// mutations)` in a directory of its own, so that each later run reads the cache the earlier
/// ones wrote, and whether each found no error and no `--verify` mismatch.
fn runs(
    name: &str,
    (flow, specification, mutations): (String, String, String),
    modes: &[RunMode],
) -> Vec<(Vec<Value>, bool)> {
    let dir = flow_dir(name, (flow, specification, mutations));
    let runs = modes.iter().map(|mode| rows_in(&dir, *mode)).collect();
    let _ = fs::remove_dir_all(&dir);
    runs
}

/// A fresh directory named `name` holding the flow `(flow, specification, mutations)`.
fn flow_dir(name: &str, (flow, specification, mutations): (String, String, String)) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-open-points-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("programs")).unwrap();
    fs::write(dir.join("FLOW.toml"), flow).unwrap();
    fs::write(dir.join("MUTATIONS.toml"), mutations).unwrap();
    fs::write(dir.join("open.k"), specification).unwrap();
    fs::write(dir.join("programs/five.open"), "go(5)\n").unwrap();
    dir
}

/// The leaves of the mutant `id`'s run of the program `five`, in the flow `fixture`, as kink's
/// adapter gives them (kink-native `ExecutionAdapter::execute`, a state set in kink's reading
/// mode) under the flow's budget: a run of its own, not the campaign's run a row reads, made
/// alike. (A mutation row carries no readings of the mutant's ends.)
fn mutant_leaves(
    name: &str,
    fixture: (String, String, String),
    id: &str,
) -> Vec<kink_native::execution::AdaptedLeaf> {
    let dir = flow_dir(name, fixture);
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let admission = kink_flow::admit::admit(&manifest);
    let spec = admission.spec.as_ref().expect("admitted");
    let five = admission
        .programs
        .iter()
        .find(|program| program.id == "five")
        .and_then(|program| program.outcome.as_ref().ok())
        .expect("five admitted")
        .initial_state
        .clone();
    let mutation = MutationList::read(&dir.join("MUTATIONS.toml"))
        .unwrap()
        .mutations
        .into_iter()
        .find(|mutation| mutation.id == id)
        .unwrap();
    let mutation = kink_flow::mutation::resolve(&manifest, &spec.loaded, &mutation).unwrap();
    let mutant = spec.validator.validate(&mutation.patch).unwrap();
    let mut backend =
        kink_corpus::admission::input_backend(&mutant, &manifest.spec.main_module).unwrap();
    let execution = kink_native::execution::ExecutionAdapter::with_profile(
        kink_native::execution::SolverProfile::BUILD,
    )
    .execute(
        &mut backend,
        &five,
        kink_flow::results::execution_budget(manifest.budget),
    )
    .unwrap();
    let _ = fs::remove_dir_all(&dir);
    execution.leaves().to_vec()
}

fn rows_in(dir: &Path, mode: RunMode) -> (Vec<Value>, bool) {
    let manifest = FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
    let mutations = MutationList::read(&dir.join("MUTATIONS.toml")).unwrap();
    let options = RunOptions {
        programs: Vec::new(),
        programs_from: None,
        try_killers: Vec::new(),
        poll_floor: None,
        candidates: None,
        jobs: None,
        memory_reserve_kib: None,
        only: Vec::new(),
        cache: None,
        compile_workers: None,
        memo: kink_flow::memo::MemoUse::On,
        prune: None,
        schedule: kink_campaign::ScheduleMode::FirstKill,
        lock: None,
        locked: false,
        from: Vec::new(),
    };
    let (document, clean) = run_with(&manifest, &mutations, &options, mode);
    assert_eq!(document["spec"]["outcome"], "admitted", "{document:#}");
    (document["mutations"].as_array().unwrap().clone(), clean)
}

fn row<'r>(rows: &'r [Value], id: &str) -> &'r Value {
    rows.iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("no row {id}: {rows:#?}"))
}

/// The cause of the row's one executed entry, on the program `five`.
fn cause(row: &Value) -> &str {
    let executed = row["executed"].as_array().unwrap();
    assert_eq!(executed.len(), 1, "{row:#}");
    assert_eq!(executed[0]["program"], "five", "{row:#}");
    executed[0]["cause"].as_str().unwrap_or_default()
}

/// `bytes-negative-start`'s decided reading, as a leaf records it.
const NO_VALUE: &str = "kk:t447-replaceat-memset-negative-start#no-value";

/// `rule-blocks-with-undefined-result`'s decided reading, as a leaf records it. Since k-rust's t03
/// (`6a9299ab82`) every step whose rule applies with a right-hand side of no value records it,
/// whether or not a rule of a larger priority number may apply: under `applied-blocks` the state
/// has no successor and is not final, under `undefined-rhs-does-not-block` it is final where no
/// other rule applies (`kk:t06-final-configuration`), so the leaf rests on the reading.
const APPLIED_BLOCKS: &str = "kk:t03-applied-rule-blocks#applied-blocks";

/// The reading every leaf of a run from the admitted start lists (kink-native
/// `execution::admitted_start`): the start writes `<generatedCounter>`'s content, which takes
/// kk:t439-kompiled-start's `initializer-value`. Each leaf lists it after its own readings, in the
/// sorted order a leaf keeps.
const START: &str = "kk:t439-kompiled-start#initializer-value";

/// The readings a stuck end at a state a rule's step wrote records (k-rust INTEG9, T400-END), in
/// the order the leaf lists them: the end is one reached configuration only if the selected
/// constructor the step wrote denotes one value (`constructor-term-value-count`, `one-value`),
/// which a default-mode run reads by the meaning of its `functional` attribute
/// (`functional-attribute-meaning`, `functional-axiom`). The `Trivial` leaves of these fixtures
/// record neither.
const END_COUNT: [&str; 2] = [
    "kk:t400-ctor-functional#one-value",
    "kk:t397-functional-attribute-alone#functional-axiom",
];

/// The clause a cause names an open point by (kink-flow `report::open_point_clause`), which no
/// default-mode run gives since DECIDE4.
const STOPPED: &str = "taking no reading of it";

/// The halt and the readings of each of the mutant `id`'s leaves on `five`.
fn leaf_readings(
    name: &str,
    fixture: (String, String, String),
    id: &str,
) -> Vec<(kink_native::execution::HaltClass, Vec<String>)> {
    mutant_leaves(name, fixture, id)
        .into_iter()
        .map(|leaf| (leaf.halt, leaf.readings))
        .collect()
}

/// The mutant's executed entry is killed two-sidedly by `five`: its whole-term slot
/// distinguishes with the mutant's side complete, its cause names no open point, and it has
/// `ends` final configurations.
#[track_caller]
fn killed_with_ends(row: &Value, ends: usize) {
    assert_eq!(row["status"], "killed", "{row:#}");
    assert_eq!(row["killer"], "five", "{row:#}");
    let slot = whole_term(row);
    assert_eq!(slot["outcome"], "distinguish", "{row:#}");
    assert_eq!(
        slot["subjects"]["mutant"]["complete"],
        Value::Null,
        "{row:#}"
    );
    assert_eq!(
        slot["subjects"]["mutant"]["final_configurations"], ends,
        "{row:#}"
    );
    let difference = &row["executed"][0]["difference"];
    assert_eq!(difference["mutant"]["complete"], true, "{row:#}");
    assert!(!cause(row).contains(STOPPED), "{row:#}");
}

/// `mid(5)`'s rule gives the open application, which has no value under `no-value`, so the step
/// has no successor and `mid(5)` is the mutant's one end, a `Trivial` leaf recording the reading,
/// against the baseline's 5. The open-point half of the test's name before DECIDE4 (a mutant
/// whose end is open is no kill, and its cause names the point) is pinned without a run: no
/// one-sided terminal comes of open-point leaves alone (kink-native
/// `bridge::tests::work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run`,
/// "only open points"), the clause naming the point at kink-flow
/// `report::tests::a_census_names_each_open_point_its_leaves_stopped_at`, and the strict run's
/// open-point leaf at kink-native `tests/run_facts.rs`
/// `a_guard_at_an_open_point_stops_and_neither_guard_lists_an_unsupported_hook`.
#[test]
fn a_mutant_ending_under_the_decided_no_value_is_killed_and_its_end_records_the_reading() {
    use kink_native::execution::HaltClass::Trivial;
    let fixture = || ends(&[("to-open", "mid(I)")], Function::None);
    assert_eq!(
        leaf_readings("open-leaves", fixture(), "to-open"),
        [(
            Trivial,
            vec![
                NO_VALUE.to_owned(),
                APPLIED_BLOCKS.to_owned(),
                START.to_owned()
            ]
        )]
    );
    let rows = rows("open", fixture());
    let open = row(&rows, "to-open");
    killed_with_ends(open, 1);
    let difference = &open["executed"][0]["difference"];
    assert_eq!(
        difference["mutant"]["end"]["head"]["text"], "mid ( 5 )",
        "{open:#}"
    );
}

/// The whole-term slot of the row's one executed entry.
fn whole_term(row: &Value) -> &Value {
    &row["executed"][0]["slots"]["whole-term"]
}

/// `fork(5)` ends in 9 and in `mid(5)` (a `Trivial` leaf recording `no-value`); `forks(5)` in 9,
/// `mid(5)` and `mid(6)`. Each is killed two-sidedly, cold, warm (from the outcome cache: the run
/// no bound cut is served at every bound at least its count, `outcomes::RunPolls::serves`) and
/// under `--verify`, which re-proves the cached kill. Before DECIDE4 the `mid` paths stopped at
/// the point and each kill was one-sided (v8); that rule beside open-point leaves, anywhere among
/// the leaves and with or without a bound leaf last, is pinned at kink-native
/// `bridge::tests::work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run`
/// (its one-sided v8 rows). A one-sided kill's warm and `--verify` serving has no fixture now.
#[test]
fn a_settled_end_beside_ends_under_the_decided_no_value_kills_cold_warm_and_verified() {
    use kink_native::execution::HaltClass::{Stuck, Trivial};
    let fixture = || {
        ends(
            &[("to-fork", "fork(I)"), ("to-forks", "forks(I)")],
            Function::None,
        )
    };
    assert_eq!(
        leaf_readings("fork-leaves", fixture(), "to-fork"),
        [
            (
                Trivial,
                vec![
                    NO_VALUE.to_owned(),
                    APPLIED_BLOCKS.to_owned(),
                    START.to_owned()
                ]
            ),
            (
                Stuck,
                vec![
                    END_COUNT[0].to_owned(),
                    END_COUNT[1].to_owned(),
                    START.to_owned()
                ]
            )
        ]
    );
    let runs = runs(
        "fork",
        fixture(),
        &[RunMode::Search, RunMode::Search, RunMode::Verify],
    );
    for (run, (rows, clean)) in runs.iter().enumerate() {
        assert!(clean, "run {run}: {rows:#?}");
    }
    for (id, ends) in [("to-fork", 2), ("to-forks", 3)] {
        let cold = row(&runs[0].0, id);
        let warm = row(&runs[1].0, id);
        assert_eq!(warm["status"], "killed", "{warm:#}");
        assert_eq!(warm["executed"][0]["cached"], true, "{warm:#}");
        assert_eq!(
            warm["executed"][0]["difference"],
            cold["executed"][0]["difference"]
        );
        assert_eq!(row(&runs[2].0, id)["status"], "killed");
        killed_with_ends(cold, ends);
        let difference = &cold["executed"][0]["difference"];
        assert_eq!(difference["outside"], "mutant", "{cold:#}");
        assert_eq!(
            difference["baseline"]["end"]["head"]["text"], "5",
            "{cold:#}"
        );
    }
}

/// `deep(5)` ends in 9 and in `mid(5)` (under `no-value`) and climbs past `max_depth` on its
/// third path: the run is incomplete, so no two-sided comparison is made, and a depth-bound leaf
/// is no incompleteness the one-sided rule reads, so the row is `unknown`, its cause the depth
/// bound and no open point. Before DECIDE4 the `mid` path stopped at the point; that an open point
/// beside a depth bound gives no one-sided terminal is pinned at kink-native
/// `bridge::tests::work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run`
/// ("an open point and a depth bound").
#[test]
fn a_path_cut_by_depth_beside_settled_ends_is_no_kill() {
    let rows = rows("deep", ends(&[("to-deep", "deep(I)")], Function::None));
    let deep = row(&rows, "to-deep");
    assert_eq!(deep["status"], "unknown", "{deep:#}");
    assert!(cause(deep).contains("max_depth"), "{deep:#}");
    assert!(!cause(deep).contains(STOPPED), "{deep:#}");
}

/// `calc(5)` steps to `mid(5)` and to `f(5)`, whose one equation gives the open application:
/// under `no-value` `f(5)` has no value, so that candidate is undefined beside the defined one
/// and is rolled back, leaving no end, and the mutant's one end is `mid(5)`. Before DECIDE4 both
/// paths stopped at the point (an open value beside an open path, no kill), which is the
/// bridge's "only open points" row (kink-native
/// `bridge::tests::work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run`).
#[test]
fn a_function_value_with_no_value_under_the_decided_reading_leaves_no_end() {
    let rows = rows("calc", ends(&[("to-calc", "calc(I)")], Function::Open));
    killed_with_ends(row(&rows, "to-calc"), 1);
}

/// `f(5)`'s equation `f-open` is guarded by the open application beside the `owise` equation
/// `f-owise`: under `no-value` the guard is not true, so `f-open` does not apply and `f-owise`
/// does, giving 0, and the mutant ends in 0 and in `mid(5)`. A strict run leaves `f-owise`
/// untried and stops at the point, which the cause names; that is pinned on the strict run at
/// kink-native `tests/run_facts.rs`,
/// `a_guard_at_an_open_point_stops_and_neither_guard_lists_an_unsupported_hook` (whose default
/// run ends at its `owise` equation's value too), and the clause at kink-flow
/// `report::tests::a_census_names_each_open_point_its_leaves_stopped_at`.
#[test]
fn an_owise_equation_beside_a_guard_with_no_value_under_the_decided_reading_applies() {
    let rows = rows(
        "calc-guarded",
        ends(&[("to-calc", "calc(I)")], Function::Guarded),
    );
    killed_with_ends(row(&rows, "to-calc"), 2);
}

/// `lit(5)` steps to `mid(5)` and to `wide(5)`, whose rule's right-hand side is the open
/// application itself: under `no-value` neither step has a successor, so both are `Trivial`
/// ends recording the reading. Before DECIDE4 both paths stopped at the point, the bridge's
/// "only open points" row (kink-native
/// `bridge::tests::work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run`).
#[test]
fn a_right_hand_side_with_no_value_under_the_decided_reading_ends_its_step() {
    use kink_native::execution::HaltClass::Trivial;
    let fixture = || ends(&[("to-lit", "lit(I)")], Function::None);
    let no_value = || {
        (
            Trivial,
            vec![
                NO_VALUE.to_owned(),
                APPLIED_BLOCKS.to_owned(),
                START.to_owned(),
            ],
        )
    };
    assert_eq!(
        leaf_readings("lit-leaves", fixture(), "to-lit"),
        [no_value(), no_value()]
    );
    let rows = rows("lit", fixture());
    killed_with_ends(row(&rows, "to-lit"), 2);
}

/// `zap(5)`'s one rule has an undefined result and no rule of a larger priority number stands
/// beside it. Under `applied-blocks` the step has no successor and `zap(5)` is not final; under
/// `undefined-rhs-does-not-block` no rule applies and it is final. So its `Trivial` leaf records
/// `applied-blocks` ([`APPLIED_BLOCKS`]; until k-rust `6a9299ab82` the readings were taken to agree
/// there and it recorded none), and `mid(5)`'s records `no-value` and `applied-blocks`. The mutant ends in `mid(5)`, 9 and `zap(5)`, and the 9 kills. Before DECIDE4
/// `mid(5)` stopped at the point and the kill was one-sided beside it; that a `Trivial` leaf
/// beside an open point is settled is pinned at kink-native
/// `bridge::tests::work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run`
/// ("an open point beside an undefined step").
#[test]
fn a_settled_end_beside_undefined_steps_kills() {
    use kink_native::execution::HaltClass::{Stuck, Trivial};
    let fixture = || ends(&[("to-undef", "undef(I)")], Function::None);
    assert_eq!(
        leaf_readings("undef-leaves", fixture(), "to-undef"),
        [
            (
                Trivial,
                vec![
                    NO_VALUE.to_owned(),
                    APPLIED_BLOCKS.to_owned(),
                    START.to_owned()
                ]
            ),
            (
                Stuck,
                vec![
                    END_COUNT[0].to_owned(),
                    END_COUNT[1].to_owned(),
                    START.to_owned()
                ]
            ),
            (Trivial, vec![APPLIED_BLOCKS.to_owned(), START.to_owned()])
        ]
    );
    let rows = rows("undef", fixture());
    killed_with_ends(row(&rows, "to-undef"), 3);
}

/// `zop(5)`'s rule has an undefined result and its `owise` rule would apply there: under
/// `applied-blocks` the step has no successor, under `undefined-rhs-does-not-block` it steps to
/// 7. `rule-blocks-with-undefined-result` is decided, `applied-blocks` its registry default, so
/// kink's default-mode run takes it and records it on the step's undefined sub-case (k-rust-backend
/// `rewrite/step.rs` `with_blocking_reading`): the mutant's run is complete, its one end the
/// `Trivial` leaf's pre-step configuration `zop(5)`, which the baseline's 5 does not match, so the
/// mutation is killed under that decided reading (kink `trust.md`, "What every verdict holds
/// under"). The mutant's one leaf records that reading, `applied-blocks` of
/// `rule-blocks-with-undefined-result` (`kk:t03-applied-rule-blocks`). A strict run, kink's until
/// KDEFRUN (v10), stopped there instead, taking no reading, and the row was `unknown` naming the
/// point.
#[test]
fn an_undefined_step_a_lower_rule_may_take_reads_the_decided_applied_blocks() {
    let leaves = mutant_leaves(
        "zop-leaves",
        ends(&[("to-zop", "zop(I)")], Function::None),
        "to-zop",
    );
    let [leaf] = leaves.as_slice() else {
        panic!("{leaves:#?}")
    };
    assert_eq!(leaf.halt, kink_native::execution::HaltClass::Trivial);
    assert_eq!(
        leaf.readings,
        ["kk:t03-applied-rule-blocks#applied-blocks", START]
    );
    let rows = rows("zop", ends(&[("to-zop", "zop(I)")], Function::None));
    let zop = row(&rows, "to-zop");
    assert_eq!(zop["status"], "killed", "{zop:#}");
    assert_eq!(zop["killer"], "five", "{zop:#}");
    let slot = whole_term(zop);
    assert_eq!(slot["outcome"], "distinguish", "{zop:#}");
    assert!(
        !cause(zop).contains("rule-blocks-with-undefined-result"),
        "{zop:#}"
    );
}

/// `lg(5)` steps by `lg(I) => g(I)` beside `lg-owise`, with `g(I) => I /Int 0` and the unhooked
/// lemma `#Ceil(g(_)) => #Top`. Until MAINFIX the step committed on that false lemma, read no
/// `rule-blocks-with-undefined-result`, and the late `\bottom` of `5 /Int 0` was recorded as the
/// lemma's contradiction (`ceil-equation`), which excluded the run. Since MAINFIX (a8 Q-M3) an
/// unhooked `simplification` ceil equation is withheld in every mode: a claim no site applies
/// (kk:t217), so the step does not commit on it. It finds `g(5)`'s result undefined by `/Int`'s
/// row, reads the decided `applied-blocks` and records it on the leaf, as `zop(5)` and `lh(5)` do:
/// the run ends at `lg(5)`, which the baseline's 5 does not match, so the mutation is killed under
/// that decided reading. The withheld lemma's record is a specification diagnostic that excludes
/// nothing (a8 ruling A).
#[test]
fn a_withheld_false_ceil_lemma_leaves_the_decided_undefined_step() {
    let rows = rows("lg", ends(&[("to-lg", "lg(I)")], Function::None));
    let lg = row(&rows, "to-lg");
    assert_eq!(lg["status"], "killed", "{lg:#}");
    assert_eq!(lg["killer"], "five", "{lg:#}");
    assert_eq!(whole_term(lg)["outcome"], "distinguish", "{lg:#}");
    assert!(!cause(lg).contains("contradicted-claim"), "{lg:#}");
}

/// `lh(5)` is `lg(5)` with `%Int`'s hook and the lemma `rem-defined` over it: no equation applies
/// to `5 %Int 0` and the hook gives it no value at defined arguments. Before k-rust `4bd9b03e3`
/// the step committed on the lemma, read no `rule-blocks-with-undefined-result`, and its late
/// `Trivial` leaf was compared and killed resting on the false lemma (kink `trust.md`, "Known
/// defects, not hypotheses"); from then until EXECGATE-3 k-rust recorded the contradiction and
/// the run was excluded. Since EXECGATE-3 the lemma is withheld: a `simplification` ceil equation
/// at a hooked head no host-domain row decides is a claim no site applies (kk:t217), so the step
/// does not commit on it. It finds `5 %Int 0` undefined by the hook, reads the decided
/// `applied-blocks` of `rule-blocks-with-undefined-result` and records it on the leaf, exactly as
/// `zop(5)` does (`an_undefined_step_a_lower_rule_may_take_reads_the_decided_applied_blocks`): the
/// run ends at `lh(5)`, which the baseline's 5 does not match, so the mutation is killed under
/// that decided reading. The withheld lemma's record is listed on the leaf and the run as a
/// specification diagnostic carrying `withheld_claim`, and bears on no verdict (a8 ruling A).
#[test]
fn a_withheld_false_ceil_lemma_on_a_hook_leaves_the_decided_undefined_step() {
    let rows = rows("lh", ends(&[("to-lh", "lh(I)")], Function::None));
    let lh = row(&rows, "to-lh");
    assert_eq!(lh["status"], "killed", "{lh:#}");
    assert_eq!(lh["killer"], "five", "{lh:#}");
    assert_eq!(whole_term(lh)["outcome"], "distinguish", "{lh:#}");
    assert!(!cause(lh).contains("contradicted-claim"), "{lh:#}");
}

/// `say-louder` appends 6 where the baseline appends 5, then steps to `mid(5)`, whose step has no
/// successor under `no-value`: the mutant's run is one `Trivial` leaf recording the reading, and
/// the observed element kills. The end slots decide nothing here (`unknown`), so the kill rests
/// on the element alone. Before DECIDE4 `mid(5)` stopped at the point, and the test pinned that an
/// element settled before an open point kills; no unit test pins that on an open-point leaf, and
/// a later undecided row gives it a fixture again.
#[test]
fn a_difference_settled_on_a_channel_before_the_mutants_end_kills() {
    use kink_native::execution::HaltClass::Trivial;
    assert_eq!(
        leaf_readings("channel-leaves", channel(), "say-louder"),
        [(
            Trivial,
            vec![
                NO_VALUE.to_owned(),
                APPLIED_BLOCKS.to_owned(),
                START.to_owned()
            ]
        )]
    );
    let rows = rows("channel", channel());
    let louder = row(&rows, "say-louder");
    assert_eq!(louder["status"], "killed", "{louder:#}");
    assert_eq!(louder["killer"], "five", "{louder:#}");
    let slots = &louder["executed"][0]["slots"];
    assert_eq!(
        slots["observations"]["outcome"], "distinguish",
        "{louder:#}"
    );
    assert_eq!(
        slots["observations"]["position"],
        serde_json::json!({"at_end": false, "channel": "out", "index": 0}),
        "{louder:#}"
    );
    assert_eq!(
        slots["observations"]["subjects"]["baseline"]["item"]["text"],
        "5"
    );
    assert_eq!(
        slots["observations"]["subjects"]["mutant"]["item"]["text"],
        "6"
    );
    // The end slots decide nothing: the kill is the element's.
    assert_eq!(slots["whole-term"]["outcome"], "unknown", "{louder:#}");
    assert_eq!(slots["exit-stop"]["outcome"], "unknown", "{louder:#}");
}
