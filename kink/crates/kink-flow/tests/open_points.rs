//! A run that stops at an open point (k-rust's reading modes). kink reads every request in
//! k-rust's default mode (kink-native `execution::READING_MODE`): a step whose successors depend
//! on a decided parameter of KCore's registry takes its default or policy pick and records it,
//! and one whose successors depend on an undecided parameter takes no reading of it, and its
//! leaf is `Indeterminate`, so the path is incomplete.
//!
//! - A mutant whose end is open is no kill on that program: the row is `unknown`, and the
//!   executed entry's cause names the parameter (`a_mutant_whose_end_is_open_...`).
//! - A difference the mutant settled before the open point still kills: here an observed
//!   channel's element, as any incomplete run's observed prefix does
//!   (`a_difference_settled_before_the_open_point_still_kills`).
//! - A final configuration settled on another path kills one-sidedly (kink-campaign `OneSided`,
//!   v8): every step the run took is the same under every reading of the parameter it stopped
//!   at, so the settled end is an end of the mutant under every such reading, and an open path
//!   can only add ends (`a_settled_end_beside_open_paths_kills_one_sidedly`). It does not when
//!   another path is cut by a bound the rule does not read, when the would-be killing value is
//!   itself open, or when the other path reaches the open point through a right-hand side. An
//!   `owise` equation beside an equation guarded at the point is left untried, so a value it
//!   would give is no kill either
//!   (`an_owise_equation_beside_a_guard_at_an_open_point_is_left_untried`). It does beside a
//!   `Trivial` leaf no rule of a larger priority number may take.
//! - An undefined step a lower rule may take reads `rule-blocks-with-undefined-result` at its
//!   decided default `applied-blocks` (a strict run stopped there, v10), so the step has no
//!   successor and its pre-step configuration is an end the mutant settled
//!   (`an_undefined_step_a_lower_rule_may_take_reads_the_decided_applied_blocks`).
//!
//! The fixture's open point is `bytes-negative-start` (`kk:t447-replaceat-memset-negative-start`),
//! undecided in the registry, so a default-mode run stops at it as a strict one does. `mid(I)`
//! steps to `lengthBytes(replaceAtBytes(b"abc", I -Int 7, b"xy"))`, at `I = 5` (and 6) a nonempty
//! replacement at the negative index -2 (-1) whose end, 0 (1), is below the length 3, so what the
//! application denotes is open, and the successor's normalization stops there. (Before KDEFRUN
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
/// at 5 and at 6 (`forks`) is negative with the end in range, the undecided point
/// `bytes-negative-start`. The index is the rule's variable, so `forks`' second path, at 6, meets
/// the point too.
fn open(var: &str) -> String {
    format!("lengthBytes(replaceAtBytes(b\"abc\", {var} -Int 7, b\"xy\"))")
}

/// `mid(I)`'s one rule, whose right-hand side is the open application: the successor of `mid(5)`
/// stops in its normalization at the point, so `mid(5)` has no end. (Not a rule guarded by the
/// open application: in a run of this fixture so guarded, every mutant that reached `mid` was
/// `unknown` for `unsupported-hook`, not for the open point. Checked in kink-native
/// `tests/run_facts.rs`, `a_guard_at_an_open_point_stops_and_a_rule_guard_also_lists_an_unsupported_hook`:
/// the rule's leaf is an open-point stop naming the parameter, but k-rust also lists the
/// application on the run's `unsupportedHooks`, untyped, and kink's run exclusion reads that list
/// before the leaf, a k-rust gap.)
fn open_rules() -> String {
    let open = open("I");
    format!("  rule [a]: <k> mid(I:Int) => {open} ...</k>\n")
}

/// `go(5)` steps to `keep(5)` and ends in 5. Each mutation of `mutations` replaces `keep(I)` in
/// rule `go` by its text, one of the specification's other terms:
/// - `mid(I)`, whose end is open;
/// - `fork(I)`, which ends in 9 on one path and steps to `mid(5)` on the other;
/// - `forks(I)`, which ends in 9 and steps to `mid(5)` and to `mid(6)`;
/// - `deep(I)`, which is `fork(I)` with a third path that climbs past `[budget] max_depth`;
/// - `calc(I)`, which steps to `mid(5)` and to `f(5)`, a function whose one equation gives the
///   open application, so the value of `f(5)` is open (with [`Function::Open`]), or whose
///   equation guarded by the open application stands beside an `owise` one, neither of which
///   applies at 5 (with [`Function::Guarded`]);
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
    let flow = format!(
        "[spec]\nentry = \"open.k\"\nmain_module = \"OPEN\"\nsyntax_module = \
                \"OPEN-SYNTAX\"\n\n[budget]\nmax_depth = 4\n\n[[program]]\nid = \
                \"five\"\nfile = \"programs/five.open\"\n"
    );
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
    /// `owise` equation `f-owise`, which gives 0: `f-owise` applies only where `f-open`'s guard
    /// is false, which at 5 is open, so neither applies there.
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
/// `say-louder` makes it append 6, pass `said` and step to `mid(5)`, whose end is open.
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
        only: Vec::new(),
        cache: None,
        compile_workers: None,
        memo: kink_flow::memo::MemoUse::On,
        schedule: kink_campaign::ScheduleMode::FirstKill,
        lock: None,
        locked: false,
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

const STOPPED: &str = "1 leaf stopped at a step depending on bytes-negative-start, taking no \
                       reading of it";

#[test]
fn a_mutant_whose_end_is_open_is_no_kill_and_its_cause_names_the_open_point() {
    let rows = rows("open", ends(&[("to-open", "mid(I)")], Function::None));
    let open = row(&rows, "to-open");
    assert_eq!(open["status"], "unknown", "{open:#}");
    assert_eq!(open["killer"], Value::Null, "{open:#}");
    assert!(cause(open).contains(STOPPED), "{open:#}");
}

/// The whole-term slot of the row's one executed entry.
fn whole_term(row: &Value) -> &Value {
    &row["executed"][0]["slots"]["whole-term"]
}

/// Cold, warm (from the outcome cache: the run no bound cut is served at every bound at least
/// its count, `outcomes::RunPolls::serves`) and under `--verify`, which re-proves the cached kill.
#[test]
fn a_settled_end_beside_open_paths_kills_one_sidedly() {
    let runs = runs(
        "fork",
        ends(
            &[("to-fork", "fork(I)"), ("to-forks", "forks(I)")],
            Function::None,
        ),
        &[RunMode::Search, RunMode::Search, RunMode::Verify],
    );
    for (run, (rows, clean)) in runs.iter().enumerate() {
        assert!(clean, "run {run}: {rows:#?}");
    }
    for id in ["to-fork", "to-forks"] {
        let cold = row(&runs[0].0, id);
        let warm = row(&runs[1].0, id);
        assert_eq!(warm["status"], "killed", "{warm:#}");
        assert_eq!(warm["executed"][0]["cached"], true, "{warm:#}");
        assert_eq!(
            warm["executed"][0]["difference"],
            cold["executed"][0]["difference"]
        );
        assert_eq!(row(&runs[2].0, id)["status"], "killed");
        let fork = cold;
        assert_eq!(fork["status"], "killed", "{fork:#}");
        assert_eq!(fork["killer"], "five", "{fork:#}");
        let slot = whole_term(fork);
        assert_eq!(slot["outcome"], "distinguish", "{fork:#}");
        // Only the slot distinguishes: the mutant's side stays incomplete.
        assert_eq!(slot["subjects"]["mutant"]["complete"], false, "{fork:#}");
        let difference = &fork["executed"][0]["difference"];
        assert_eq!(difference["outside"], "mutant", "{fork:#}");
        assert_eq!(difference["mutant"]["complete"], false, "{fork:#}");
        assert_eq!(difference["mutant"]["end"]["head"]["text"], "9", "{fork:#}");
        assert_eq!(
            difference["baseline"]["end"]["head"]["text"], "5",
            "{fork:#}"
        );
    }
}

#[test]
fn an_open_path_beside_a_path_cut_by_depth_is_no_one_sided_kill() {
    let rows = rows("deep", ends(&[("to-deep", "deep(I)")], Function::None));
    let deep = row(&rows, "to-deep");
    assert_eq!(deep["status"], "unknown", "{deep:#}");
    assert!(cause(deep).contains(STOPPED), "{deep:#}");
    assert!(cause(deep).contains("max_depth"), "{deep:#}");
}

#[test]
fn an_open_value_beside_an_open_path_is_no_kill() {
    // `f(5)`'s evaluation stops at the undecided point: a kill on its value would rest on a
    // reading of `bytes-negative-start`.
    let rows = rows("calc", ends(&[("to-calc", "calc(I)")], Function::Open));
    let calc = row(&rows, "to-calc");
    assert_eq!(calc["status"], "unknown", "{calc:#}");
    assert_eq!(calc["killer"], Value::Null, "{calc:#}");
    assert!(cause(calc).contains("bytes-negative-start"), "{calc:#}");
}

/// `f(5)`'s equation `f-open` is guarded by the open application beside the `owise` equation
/// `f-owise`: whether `f-open`'s guard holds at 5 is open, and so is whether `f-owise` applies,
/// so the run leaves `f-owise` untried and stops at the point, which the cause names. Taking
/// `f-owise` would give 0 against the baseline's 5, a kill resting on a reading of
/// `bytes-negative-start`. (An equation's guard keeps the typed point on its leaf with nothing
/// on the run's `unsupportedHooks`; a rewrite rule's guard at the point also lists an unsupported
/// hook, which excludes the run before its leaf is read: kink-native `tests/run_facts.rs`,
/// `a_guard_at_an_open_point_stops_and_a_rule_guard_also_lists_an_unsupported_hook`.)
#[test]
fn an_owise_equation_beside_a_guard_at_an_open_point_is_left_untried() {
    let rows = rows(
        "calc-guarded",
        ends(&[("to-calc", "calc(I)")], Function::Guarded),
    );
    let calc = row(&rows, "to-calc");
    assert_eq!(calc["status"], "unknown", "{calc:#}");
    assert_eq!(calc["killer"], Value::Null, "{calc:#}");
    assert!(cause(calc).contains(STOPPED), "{calc:#}");
}

#[test]
fn an_open_value_through_a_right_hand_side_is_no_kill() {
    let rows = rows("lit", ends(&[("to-lit", "lit(I)")], Function::None));
    let lit = row(&rows, "to-lit");
    assert_eq!(lit["status"], "unknown", "{lit:#}");
    assert_eq!(lit["killer"], Value::Null, "{lit:#}");
    assert!(cause(lit).contains("bytes-negative-start"), "{lit:#}");
}

/// `zap(5)`'s one rule has an undefined result and no rule of a larger priority number stands
/// beside it, so the step has no successor under either reading of
/// `rule-blocks-with-undefined-result`: its `Trivial` leaf is settled, and the 9 kills.
#[test]
fn a_settled_end_beside_an_open_path_and_an_undefined_step_kills_one_sidedly() {
    let rows = rows("undef", ends(&[("to-undef", "undef(I)")], Function::None));
    let undef = row(&rows, "to-undef");
    assert_eq!(undef["status"], "killed", "{undef:#}");
    assert_eq!(undef["killer"], "five", "{undef:#}");
    let slot = whole_term(undef);
    assert_eq!(slot["outcome"], "distinguish", "{undef:#}");
    assert_eq!(slot["subjects"]["mutant"]["complete"], false, "{undef:#}");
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
    assert_eq!(leaf.readings, ["kk:t03-applied-rule-blocks#applied-blocks"]);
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

/// `lg(5)` commits its step to `g(5)` on `g`'s false lemma and blocks `lg-owise`, so the step
/// has no undefined sub-case and reads no `rule-blocks-with-undefined-result`, and `g(5)`'s
/// normalization finds `5 /Int 0` undefined. Under `undefined-rhs-does-not-block` `lg-owise`
/// gives 5, the baseline's end. k-rust records the lemma's contradiction (`ceil-equation`, k-rust
/// `317798eb2`), so the mutant's run is excluded and the mutation is no kill.
#[test]
fn a_late_bottom_through_a_false_ceil_lemma_is_no_kill() {
    let rows = rows("lg", ends(&[("to-lg", "lg(I)")], Function::None));
    let lg = row(&rows, "to-lg");
    assert_eq!(lg["status"], "unknown", "{lg:#}");
    assert_eq!(lg["killer"], Value::Null, "{lg:#}");
    assert!(cause(lg).contains("contradicted-claim"), "{lg:#}");
}

/// `lh(5)` is `lg(5)` with `%Int`'s hook refuting the lemma `rem-defined`: no equation applies
/// to `5 %Int 0` and the hook gives it no value at defined arguments. Before k-rust
/// `4bd9b03e3` no record named that, so the mutant's `Trivial` leaf was compared and killed,
/// where under `undefined-rhs-does-not-block` it ends in 5 as the baseline does (kink
/// `trust.md`, "Known defects, not hypotheses"). k-rust now records the lemma's contradiction
/// (`ceil-equation`), so the mutant's run is excluded and the mutation is no kill, as `to-lg` is.
#[test]
fn a_late_bottom_through_a_false_ceil_lemma_on_a_hook_is_no_kill() {
    let rows = rows("lh", ends(&[("to-lh", "lh(I)")], Function::None));
    let lh = row(&rows, "to-lh");
    assert_eq!(lh["status"], "unknown", "{lh:#}");
    assert_eq!(lh["killer"], Value::Null, "{lh:#}");
    assert!(cause(lh).contains("contradicted-claim"), "{lh:#}");
}

#[test]
fn a_difference_settled_before_the_open_point_still_kills() {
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
    // The mutant's end is open: its end slots decide nothing.
    assert_eq!(slots["whole-term"]["outcome"], "unknown", "{louder:#}");
    assert_eq!(slots["exit-stop"]["outcome"], "unknown", "{louder:#}");
}
