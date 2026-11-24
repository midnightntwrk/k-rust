//! What `owise` states, on every route.
//!
//! An `owise` equation gives its function's value wherever no other equation of the function
//! applies, and an `owise` transition applies wherever no other rule applies. For an equation
//! that is a statement about every argument, symbolic ones included, so it is emitted as
//! `owise` itself, never as the rank 200 that orders it: both the emitted K and the native
//! KORE carry `owise`, and the native `owise` axiom holds the condition that no other equation
//! of its function applies. K gives `owise` the number 200, so an `owise` sentence comes after a
//! sentence of a smaller number, before one of a larger, and beside one of 200 with no order
//! between them, where the overlap check of one priority judges the two.

use std::fs;
use std::path::{Path, PathBuf};

use krs_compiler::testing::assert_lowering_contract;
use krs_ir::SentenceKind;
use krs_ir_levels::{DefinitionSentence, SemanticTheory};
use krs_test_support::{
    default_labels, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
    without_source_comments,
};

const PREAMBLE: &str = r#"
use k::builtin::{Bool, Int, KSequence, int};
use k::{KItem, Term};

k::sorts! {
    Exp: KItem;
    impl Exp for Int;
    impl Exp for Bool;
}

#[k::constructors(sort = Exp, result = k::KResult)]
#[k::precedence((Go, Pick, Toss))]
#[rustfmt::skip]
pub enum ExpSyntax {
    #[k::syntax("go({value})")] Go { value: Int },
    #[k::syntax("pick({value})")] Pick { value: Int },
    #[k::syntax("toss({value})")] Toss { value: Int },
}

#[k::function(total, sort = Bool, syntax = "isOne({value})")]
pub struct IsOne {
    pub value: Term<Int>,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self { k: k::k![pgm] }
    }
}

#[k::rule(label = "go")]
fn go(k::term![ExpSyntax::Go { value }]: Term<Exp>) -> Term<Exp> {
    value
}

#[k::rule(owise, label = "pick-other")]
fn pick_other(k::term![ExpSyntax::Pick { .. }]: Term<Exp>) -> Term<Exp> {
    0
}

#[k::equation(owise)]
fn is_not_one(k::term![IsOne(_)]: Term<Bool>) -> Term<Bool> {
    false
}
"#;

/// The `isOne` equation and the `pick` transition that `owise` falls back from, and claims
/// whose truth depends on `owise` over a symbolic argument.
const SIBLINGS: &str = r#"
#[k::requires(int::eq(value, 1))]
#[k::equation]
fn is_one(k::term![IsOne(value)]: Term<Bool>) -> Term<Bool> {
    true
}

#[k::rule(label = "pick-one")]
#[k::requires(int::eq(value, 1))]
fn pick_one(k::term![ExpSyntax::Pick { value }]: Term<Exp>) -> Term<Exp> {
    1
}

#[k::rule(label = "toss-one")]
#[k::requires(int::eq(value, 1))]
fn toss_one(
    value: Term<Int>,
    k::cells! { k: k::configuration::KCell(ExpSyntax::Toss(value), tail @ ..), state @ .. }: Machine,
) -> Machine {
    k::cells! { k: k::configuration::KCell(1, ..tail), ..state }
}

/// A configuration rule, which the emitter writes apart from a term rule.
#[k::rule(owise, label = "toss-other")]
fn toss_other(
    value: Term<Int>,
    k::cells! { k: k::configuration::KCell(ExpSyntax::Toss(value), tail @ ..), state @ .. }: Machine,
) -> Machine {
    k::cells! { k: k::configuration::KCell(0, ..tail), ..state }
}

#[k::claim(all_paths, label = "one-reaches-one")]
#[k::requires(IsOne(i))]
pub fn one_reaches_one(
    i: Term<Int>,
    k::cells! { k: k::configuration::KCell(ExpSyntax::Go(i), tail @ ..), state @ .. }: Machine,
) -> Machine {
    k::cells! { k: k::configuration::KCell(1, ..tail), ..state }
}

#[k::claim(all_paths, label = "one-reaches-two")]
#[k::requires(IsOne(i))]
pub fn one_reaches_two(
    i: Term<Int>,
    k::cells! { k: k::configuration::KCell(ExpSyntax::Go(i), tail @ ..), state @ .. }: Machine,
) -> Machine {
    k::cells! { k: k::configuration::KCell(2, ..tail), ..state }
}
"#;

fn krs_path() -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    serde_json::to_string(krs.to_str().unwrap()).unwrap()
}

/// A one-package workspace named `owise` whose library is the preamble and `source`.
fn package(root: &Path, source: &str) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), format!("{PREAMBLE}{source}")).unwrap();
    let manifest = root.join("Cargo.toml");
    fs::write(
        &manifest,
        format!(
            "[package]\nname = \"owise\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-OWISE\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
            krs_path(),
        ),
    )
    .unwrap();
    manifest
}

/// Runs `krs <command>` on the package's `main` definition: whether it passed, its stdout and
/// its stderr.
fn krs(target: &Path, manifest: &Path, command: &str, extra: &[&str]) -> (bool, String, String) {
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    let output = process
        .args([command, "--manifest-path"])
        .arg(manifest)
        .args(["--package", "owise", "--definition", "main"])
        .args(extra)
        .env("NO_COLOR", "1")
        .env("KRS_STAGE_CACHE_DIR", target.join("stages"))
        .output()
        .unwrap();
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// The KORE axioms of `kore` that carry `attribute`, each up to the next axiom.
fn axioms_with<'a>(kore: &'a str, attribute: &str) -> Vec<&'a str> {
    kore.split("axiom{")
        .skip(1)
        .filter(|axiom| axiom.contains(attribute))
        .collect()
}

/// The emitted K and the native KORE state `owise` itself, and the native `owise` equation's
/// axiom holds the condition that no other equation of `isOne` applies; no sentence carries
/// the rank 200.
#[test]
fn owise_is_emitted_as_itself_on_both_routes() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(temporary.path(), SIBLINGS);
    let emitted = manifest.with_file_name("emitted");
    let (success, _, stderr) = krs(
        target.path(),
        &manifest,
        "emit-k",
        &["--output", emitted.to_str().unwrap()],
    );
    assert!(success, "{stderr}");
    // A default label spells the item path, which holds the namespace `org_krs_owise`.
    // The source comments name the package `owise`, so the count reads the sentences alone.
    let k = default_labels(&without_source_comments(
        &fs::read_to_string(emitted.join("definition.k")).unwrap(),
    ));
    let owise = k
        .lines()
        .map(str::trim)
        .filter(|line| line.contains("owise"))
        .map(|line| line.split(", label(").next().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        owise,
        [
            "rule isOne ( _:Int ) => false [owise",
            "rule pick ( _:Int ) => 0 [owise",
            "[owise]"
        ],
        "{k}"
    );
    // The configuration rule's attributes close its sentence on a line of their own.
    assert!(
        k.contains(
            "rule [toss-other]:\n    <k> toss ( Value:Int ) ~> Tail:K => 0 ~> Tail:K </k>\n    [owise]\n"
        ),
        "{k}"
    );
    assert!(!k.contains("priority("), "{k}");

    let built = manifest.with_file_name("built");
    let (success, _, stderr) = krs(
        target.path(),
        &manifest,
        "build",
        &["--output", built.to_str().unwrap()],
    );
    assert!(success, "{stderr}");
    let kore = fs::read_to_string(built.join("definition.kore")).unwrap();
    // The builtin modules have `owise` equations of their own; these are the package's.
    let owise = axioms_with(&kore, "owise{}()")
        .into_iter()
        .filter(|axiom| {
            axiom.contains("isOne") || axiom.contains("pick-other") || axiom.contains("toss-other")
        })
        .collect::<Vec<_>>();
    assert_eq!(owise.len(), 3, "{owise:#?}");
    let equation = owise
        .iter()
        .find(|axiom| axiom.contains("\\equals"))
        .expect("the owise equation's axiom");
    assert!(
        equation.contains("\\not"),
        "the owise equation's axiom holds no condition that the other equation does not apply:\n{equation}"
    );
    assert!(
        axioms_with(&kore, "priority{}(\"200\")")
            .iter()
            .all(|axiom| ["isOne", "pick", "toss"]
                .iter()
                .all(|name| !axiom.contains(name))),
        "an `owise` sentence carries the rank 200"
    );
}

/// `krs prove` of the package: the status line of each claim.
fn statuses(target: &Path, manifest: &Path) -> Vec<String> {
    let (success, stdout, stderr) = krs(target, manifest, "prove", &[]);
    assert!(!success, "{stdout}\n{stderr}");
    stdout
        .lines()
        .filter(|line| line.starts_with("ORG-KRS-OWISE-SPEC."))
        .map(str::to_owned)
        .collect()
}

/// Over a symbolic argument the `owise` equation gives `false` only where `V =/=Int 1` is
/// known: `isOne(V)` holds only at 1, so `go(V)` reaches 1, and the claim that it reaches 2,
/// which a vacuous `isOne(V) = false` would prove, fails.
#[test]
fn owise_decides_a_claim_over_a_symbolic_argument() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(temporary.path(), SIBLINGS);
    assert_eq!(
        statuses(target.path(), &manifest),
        [
            "ORG-KRS-OWISE-SPEC.one-reaches-one: proven",
            "ORG-KRS-OWISE-SPEC.one-reaches-two: failed"
        ]
    );
}

/// A written `priority = 200` shares its value with `owise`, so only the `owise` origin the
/// semantic lowering writes tells them apart. Lowering Semantic IR to Definition IR keeps it on
/// every `owise` equation and transition, configuration rules included, and on no written
/// priority, and the emitted K states each accordingly.
#[test]
fn definition_ir_tells_owise_from_a_written_priority_200() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    // `isTwo` has no `owise` equation, so its written 200 is beside no `owise` one.
    let source = format!(
        "{SIBLINGS}{}",
        r#"
#[k::function(total, sort = Bool, syntax = "isTwo({value})")]
pub struct IsTwo {
    pub value: Term<Int>,
}

#[k::requires(int::eq(value, 2))]
#[k::equation(priority = 200)]
fn is_two(k::term![IsTwo(value)]: Term<Bool>) -> Term<Bool> {
    true
}

#[k::equation(priority = 210)]
fn is_not_two(k::term![IsTwo(_)]: Term<Bool>) -> Term<Bool> {
    false
}
"#
    );
    let manifest = package(temporary.path(), &source);
    // `go` overlaps no `owise` transition, so a written 200 on it is accepted.
    let library = manifest.with_file_name("src/lib.rs");
    let text = fs::read_to_string(&library).unwrap();
    let text = text.replacen(
        "#[k::rule(label = \"go\")]",
        "#[k::rule(priority = 200, label = \"go\")]",
        1,
    );
    fs::write(&library, text).unwrap();
    let emitted = manifest.with_file_name("emitted");
    let (success, _, stderr) = krs(
        target.path(),
        &manifest,
        "emit-k",
        &["--ir", "--output", emitted.to_str().unwrap()],
    );
    assert!(success, "{stderr}");
    let theory: SemanticTheory =
        serde_json::from_slice(&fs::read(emitted.join("semantic-ir.json")).unwrap()).unwrap();
    let (lowered, _) = assert_lowering_contract(&theory);
    let mut priorities = lowered
        .definition()
        .modules()
        .iter()
        .flat_map(krs_ir_levels::DefinitionModule::sentences)
        .filter_map(|sentence| match sentence {
            DefinitionSentence::Rule(rule) => rule
                .priority()
                .map(|priority| (rule.kind(), priority.value(), priority.is_owise())),
            _ => None,
        })
        .collect::<Vec<_>>();
    priorities.sort();
    assert_eq!(
        priorities,
        [
            (SentenceKind::Transition, 200, false),
            (SentenceKind::Transition, 200, true),
            (SentenceKind::Transition, 200, true),
            (SentenceKind::Equation, 200, false),
            (SentenceKind::Equation, 200, true),
            (SentenceKind::Equation, 210, false),
        ]
    );
    let k = default_labels(&without_source_comments(
        &fs::read_to_string(emitted.join("definition.k")).unwrap(),
    ));
    assert_eq!(k.matches("priority(200)").count(), 2, "{k}");
    assert_eq!(k.matches("priority(210)").count(), 1, "{k}");
    assert_eq!(k.matches("owise").count(), 3, "{k}");

    assert_owise_is_a_field_of_every_priority(&fs::read(emitted.join("semantic-ir.json")).unwrap());
}

/// The IR states `owise` as a field of every priority, never as a reading of its value or its
/// origin, so a priority whose field is dropped fails to load rather than reading as a written
/// 200. `semantic_ir` is the Semantic IR of the test above: five priorities of 200, three of
/// them `owise`, and one of 210.
fn assert_owise_is_a_field_of_every_priority(semantic_ir: &[u8]) {
    let mut json: serde_json::Value = serde_json::from_slice(semantic_ir).unwrap();
    let mut stated = Vec::new();
    priority_objects(&mut json, &mut |priority| {
        stated.push((
            priority["value"].as_u64().unwrap(),
            priority["owise"].clone(),
        ));
    });
    stated.sort_by_key(|(value, owise)| (*value, owise.to_string()));
    assert_eq!(
        stated,
        [
            (200, serde_json::Value::Bool(false)),
            (200, serde_json::Value::Bool(false)),
            (200, serde_json::Value::Bool(true)),
            (200, serde_json::Value::Bool(true)),
            (200, serde_json::Value::Bool(true)),
            (210, serde_json::Value::Bool(false)),
        ]
    );
    let mut dropped = json.clone();
    let mut first = true;
    priority_objects(&mut dropped, &mut |priority| {
        if std::mem::take(&mut first) {
            priority.as_object_mut().unwrap().remove("owise");
        }
    });
    let error = serde_json::from_value::<SemanticTheory>(dropped)
        .expect_err("a priority without `owise` does not load")
        .to_string();
    assert!(error.contains("missing field `owise`"), "{error}");
}

/// Calls `visit` on every rule priority object of an IR JSON document: an object holding exactly
/// `origin`, `value` and `owise`.
fn priority_objects(value: &mut serde_json::Value, visit: &mut impl FnMut(&mut serde_json::Value)) {
    match value {
        serde_json::Value::Object(object) => {
            let mut keys = object.keys().map(String::as_str).collect::<Vec<_>>();
            keys.sort_unstable();
            if keys == ["origin", "owise", "value"] {
                visit(value);
                return;
            }
            for child in object.values_mut() {
                priority_objects(child, visit);
            }
        }
        serde_json::Value::Array(items) => {
            for child in items {
                priority_objects(child, visit);
            }
        }
        _ => {}
    }
}

/// `krs check` of the package: its `error[..]` headlines with the locations they point at and
/// their help lines.
fn check(target: &Path, manifest: &Path) -> Vec<String> {
    let (success, _, stderr) = krs(target, manifest, "check", &[]);
    assert!(!success, "{stderr}");
    let directory = format!("{}/", manifest.parent().unwrap().display());
    stderr
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            line.starts_with("error") || line.starts_with("--> ") || line.starts_with("= help: ")
        })
        .map(|line| line.trim().replace(&directory, ""))
        .collect()
}

/// An `isOne` equation at priority `priority`, which can apply where the preamble's `owise`
/// equation does, at `isOne(1)`.
fn equation_beside_owise(priority: u32) -> String {
    format!(
        "#[k::requires(int::eq(value, 1))]\n#[k::equation(priority = {priority})]\nfn is_one(k::term![IsOne(value)]: Term<Bool>) -> Term<Bool> {{\n    true\n}}\n"
    )
}

/// A `pick` transition at priority `priority`, which can apply where the preamble's `owise`
/// transition does.
fn transition_beside_owise(priority: u32) -> String {
    format!(
        "#[k::rule(priority = {priority}, label = \"pick-numbered\")]\nfn pick_numbered(k::term![ExpSyntax::Pick {{ .. }}]: Term<Exp>) -> Term<Exp> {{\n    1\n}}\n"
    )
}

/// An `owise` equation and one of priority 250 whose patterns no one argument matches.
const DISJOINT_EQUATIONS: &str = r#"
#[k::function(partial, sort = Int, syntax = "kind({value})")]
pub struct Kind {
    pub value: Term<Exp>,
}

#[k::equation(owise)]
fn kind_go(k::term![Kind(ExpSyntax::Go { .. })]: Term<Int>) -> Term<Int> {
    0
}

#[k::equation(priority = 250)]
fn kind_pick(k::term![Kind(ExpSyntax::Pick { .. })]: Term<Int>) -> Term<Int> {
    1
}
"#;

/// `krs run` of `pick(1)` on the package: the final computation, as `--output pretty` prints it.
fn pick_one(target: &Path, manifest: &Path) -> String {
    let program = manifest.with_file_name("pick.txt");
    fs::write(&program, "pick(1)").unwrap();
    let (success, stdout, stderr) = krs(
        target,
        manifest,
        "run",
        &[program.to_str().unwrap(), "--output", "pretty"],
    );
    assert!(success, "{stdout}\n{stderr}");
    stdout.trim().to_owned()
}

/// K gives `owise` the number 200, for a rewrite rule and an equation alike: an `owise` sentence
/// is tried after one of a smaller number (kk:t04-rule-priority-owise, kk:t12-eq-priority-owise),
/// beside one of 200 with no order between them (kk:t248-owise-beside-prio200), and before one of
/// a number above 200 (kk:t211-eq-owise-prio250, kk:t426-eq-owise-beside-numbered-sibling).
///
/// - Above 200 the `owise` transition is tried first: the package is accepted and `pick(1)` steps
///   by the `owise` rule to 0. An `owise` equation is tried first too, but the premise kompile
///   writes for it excludes every other equation of its function (kk:t211-eq-owise-prio250's
///   frontend difference), so an equation above 200 that can apply where it does is refused: in
///   the definition kompile builds from the emitted K that equation gives the value there. One
///   whose pattern it cannot match is accepted.
/// - At 200 the two are of one priority and go through the overlap check, which refuses an
///   overlap of two rules, and of two equations with different results.
/// - Below 200 the `owise` sentence comes after: accepted, and `pick(1)` steps to 1.
#[test]
fn owise_is_ordered_as_the_number_200() {
    let target = shared_fixture_target();
    let temporary = temp_dir();

    let above = package(
        &temporary.path().join("above"),
        &format!("{}{DISJOINT_EQUATIONS}", transition_beside_owise(250)),
    );
    let (success, _, stderr) = krs(target.path(), &above, "check", &[]);
    assert!(success, "{stderr}");
    let refused = [
        (
            "above-equation",
            package(
                &temporary.path().join("above-equation"),
                &equation_beside_owise(250),
            ),
        ),
        (
            "at-equation",
            package(
                &temporary.path().join("at-equation"),
                "#[k::requires(int::eq(value, 1))]\n#[k::equation(priority = 200)]\nfn is_one(k::term![IsOne(value)]: Term<Bool>) -> Term<Bool> {\n    true\n}\n",
            ),
        ),
        (
            "at-transition",
            package(
                &temporary.path().join("at-transition"),
                "#[k::rule(priority = 200, label = \"pick-numbered\")]\nfn pick_numbered(k::term![ExpSyntax::Pick { .. }]: Term<Exp>) -> Term<Exp> {\n    1\n}\n",
            ),
        ),
    ]
    .map(|(name, manifest)| format!("{name}:\n{}", check(target.path(), &manifest).join("\n")))
    .join("\n");
    expect_test::expect![[r"
        above-equation:
        error[krs::analysis::owise-route-split]: equation `is_one` of `IsOne` has priority 250 and can apply where the `owise` equation `is_not_one` does; K tries the `owise` equation, of number 200, first, but the premise kompile writes for an `owise` equation excludes every other equation of `IsOne`, so in the definition kompile builds from the emitted K `is_one` gives the value there, and in the native definition `is_not_one` does (kk:t211-eq-owise-prio250): the two definitions disagree
        --> src/lib.rs:53:26
        = help: give the equation a priority below 200, or make the two patterns disjoint
        at-equation:
        error[krs::analysis::overlapping-equations]: equations `is_not_one` and `is_one` of `IsOne` both apply to `IsOne(1)` at the same priority and give it different results, `false` and `true`; equations are unordered, so the definition would state that these are equal. Make the equations disjoint (a pattern, or a `requires` that excludes the argument), or give one of them another priority (`owise` or `priority = N`).
        --> src/lib.rs:54:20
        at-transition:
        error[krs::analysis::overlapping-rule-heads]: rules `pick_numbered` and `pick_other` can both apply to the same configuration at the same priority; K would take either one (nondeterminism). If that is intended, put both in one group with `#[k::rule(nondet = NAME)]`; otherwise refine a pattern, add disjoint `where` sorts or complementary requires guards, or order them with `owise` or `priority = N`.
        --> src/lib.rs:44:24"]].assert_eq(&refused);

    let below = package(
        &temporary.path().join("below"),
        &format!(
            "{}{}",
            equation_beside_owise(150),
            transition_beside_owise(150)
        ),
    );
    let (success, _, stderr) = krs(target.path(), &below, "check", &[]);
    assert!(success, "{stderr}");

    let runs = format!(
        "above: {}\nbelow: {}",
        pick_one(target.path(), &above),
        pick_one(target.path(), &below)
    );
    expect_test::expect![[r"
        above: <k>
          0 ~> .K
        </k>
        below: <k>
          1 ~> .K
        </k>"]]
    .assert_eq(&runs);
}

/// A `concrete` equation is checked against the equations ordered after it, and `owise` is
/// ordered as the number 200 (kk:t211-eq-owise-prio250): an equation of 250 comes after it, not
/// before.
/// - A `concrete` equation of 250 beside the unrestricted `owise` one has no equation after it;
///   it can apply where the `owise` one does, which the route split refuses.
/// - A `concrete` `owise` equation beside an unrestricted one of 250 has that one after it, which
///   applies where the restriction skips the `owise` one.
#[test]
fn a_restricted_equation_is_ordered_against_owise_as_200() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let restricted_above = package(
        &temporary.path().join("restricted-above"),
        &equation_beside_owise(250).replace("priority = 250", "priority = 250, concrete"),
    );
    let restricted_owise = package(
        &temporary.path().join("restricted-owise"),
        &equation_beside_owise(250),
    );
    let library = restricted_owise.with_file_name("src/lib.rs");
    let text = fs::read_to_string(&library).unwrap();
    fs::write(
        &library,
        text.replacen(
            "#[k::equation(owise)]",
            "#[k::equation(owise, concrete)]",
            1,
        ),
    )
    .unwrap();
    let refused = [
        ("restricted-above", restricted_above),
        ("restricted-owise", restricted_owise),
    ]
    .map(|(name, manifest)| format!("{name}:\n{}", check(target.path(), &manifest).join("\n")))
    .join("\n");
    expect_test::expect![[r"
        restricted-above:
        error[krs::analysis::owise-route-split]: equation `is_one` of `IsOne` has priority 250 and can apply where the `owise` equation `is_not_one` does; K tries the `owise` equation, of number 200, first, but the premise kompile writes for an `owise` equation excludes every other equation of `IsOne`, so in the definition kompile builds from the emitted K `is_one` gives the value there, and in the native definition `is_not_one` does (kk:t211-eq-owise-prio250): the two definitions disagree
        --> src/lib.rs:53:26
        = help: give the equation a priority below 200, or make the two patterns disjoint
        restricted-owise:
        error[krs::analysis::invalid-match-restriction]: equation `is_not_one` is `concrete`, so it is skipped where a binder it restricts is not ground, though it still holds there; equation `is_one`, ordered after it (`priority = 250`), applies wherever `is_not_one` does not, so there it would give the function a value `is_not_one` need not agree with: make `is_one` bare `concrete` too, which skips it wherever `is_not_one` is skipped, or make `is_not_one` a #[k::simplification]
        --> src/lib.rs:48:22"]].assert_eq(&refused);
}

/// K's text sets a priority no largest value; KRS's IR carries every `u32`, and nothing between
/// the source and the native backend narrows it: the largest is accepted, emitted in the K and in
/// the native KORE, and a transition of it is ranked after `owise`.
#[test]
fn a_priority_of_2_pow_32_minus_1_reaches_every_route() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(
        temporary.path(),
        &format!(
            "{}{}",
            transition_beside_owise(u32::MAX),
            r#"
#[k::function(total, sort = Bool, syntax = "isTwo({value})")]
pub struct IsTwo {
    pub value: Term<Int>,
}

#[k::equation(priority = 4294967295)]
fn is_two(k::term![IsTwo(_)]: Term<Bool>) -> Term<Bool> {
    false
}
"#
        ),
    );
    let emitted = manifest.with_file_name("emitted");
    let (success, _, stderr) = krs(
        target.path(),
        &manifest,
        "emit-k",
        &["--output", emitted.to_str().unwrap()],
    );
    assert!(success, "{stderr}");
    let k = fs::read_to_string(emitted.join("definition.k")).unwrap();
    assert_eq!(k.matches("priority(4294967295)").count(), 2, "{k}");
    let built = manifest.with_file_name("built");
    let (success, _, stderr) = krs(
        target.path(),
        &manifest,
        "build",
        &["--output", built.to_str().unwrap()],
    );
    assert!(success, "{stderr}");
    let kore = fs::read_to_string(built.join("definition.kore")).unwrap();
    assert_eq!(
        axioms_with(&kore, "priority{}(\"4294967295\")").len(),
        2,
        "the equation's and the transition's axioms carry the priority"
    );
    assert_eq!(pick_one(target.path(), &manifest), "<k>\n  0 ~> .K\n</k>");
}
