//! A function application where a rule's or an equation's pattern matches a term
//! (`krs::analysis::function-in-pattern`), and a name a map key or a set element reads below one
//! (`krs::expand::unbound-name`), end to end: authored packages through `krs check`. The class
//! tests cover the computation cell of every sentence form below its root; these cover the roots
//! of the slots a rule matches, the other places a rule matches, the places the application is
//! the meaning, and the instances of a cell collection.

use std::fs;
use std::path::{Path, PathBuf};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};

const PREAMBLE: &str = r#"
use k::builtin::{Int, KSequence, List, Map};
use k::{KItem, KResult, Term};

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for Int;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("load({n})")]
    Load { n: Int },
    #[k::syntax("wrap({e})")]
    Wrap { e: KItem },
    #[k::syntax("done")]
    Done(),
}

#[k::function(partial, sort = Int, syntax = "size({a})")]
pub struct Size {
    pub a: Term<KItem>,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub acc: Exp,
    #[k::cell]
    pub env: Map,
    #[k::cell]
    pub stack: List,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self {
            k: k::k![pgm],
            acc: ExpSyntax::Done(),
            env: k::map![],
            stack: k::builtin::list::empty(),
        }
    }
}
"#;

fn krs_path() -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    serde_json::to_string(krs.to_str().unwrap()).unwrap()
}

/// A one-package workspace named `patterns` whose library is `preamble` and `source`.
fn package(root: &Path, preamble: &str, source: &str) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), format!("{preamble}{source}")).unwrap();
    let manifest = root.join("Cargo.toml");
    fs::write(
        &manifest,
        format!(
            "[package]\nname = \"patterns\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-FUNCTION-PATTERNS\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
            krs_path(),
        ),
    )
    .unwrap();
    manifest
}

/// `krs check` of the package: whether it passed, and its `error[..]` headlines with the
/// locations they point at.
fn check(target: &Path, manifest: &Path) -> (bool, Vec<String>) {
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    let output = process
        .args(["check", "--manifest-path"])
        .arg(manifest)
        .args(["--package", "patterns", "--definition", "main"])
        .env("NO_COLOR", "1")
        .env("KRS_STAGE_CACHE_DIR", target.join("stages"))
        .output()
        .unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    let directory = format!("{}/", manifest.parent().unwrap().display());
    let errors = stderr
        .lines()
        .filter(|line| line.starts_with("error") || line.trim_start().starts_with("--> "))
        .map(|line| line.trim().replace(&directory, ""))
        .collect();
    (output.status.success(), errors)
}

/// Each case's package and its `krs check` outcome.
fn outcomes<const N: usize>(
    cases: [(&'static str, &str); N],
) -> [(&'static str, (bool, Vec<String>)); N] {
    outcomes_after(PREAMBLE, cases)
}

/// [`outcomes`] with each case after `preamble`.
fn outcomes_after<const N: usize>(
    preamble: &str,
    cases: [(&'static str, &str); N],
) -> [(&'static str, (bool, Vec<String>)); N] {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    cases.map(|(name, source)| {
        let manifest = package(&temporary.path().join(name), preamble, source);
        (name, check(target.path(), &manifest))
    })
}

/// A function at the root of each slot a rule or an equation matches that the class tests do not
/// generate: an anywhere rule's and a single-body rule's subject, a cell's content, and a
/// function-context cell. The class tests' term family covers a fn rule's subject root, a `for
/// Sort` clause's, and a readable and a `cells!` computation item (`terms/rule/subject-root/Size(x)`,
/// `terms/sort-rule/subject-root/..`, `terms/readable/item-root/..`, `terms/cells/item-root/..`),
/// whose messages the cases here share.
const ROOT_CASES: [(&str, &str); 5] = [
    (
        "anywhere-subject",
        "#[k::rule(anywhere, label = \"twist\")]\nfn twist(k::term![Size(x)]: Term<Int>) -> Term<Int> {\n    0\n}\n",
    ),
    (
        "single-body-subject",
        "#[k::rule(label = \"twist\")]\nfn twist(k::term![Size(k::rewrite!(x => ExpSyntax::Done()))]: Term<Int>) {}\n",
    ),
    (
        "readable-cell",
        "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    reset: { k: [Wrap(x), ..], acc: Size(x) } => { k: [..], acc: Done() };\n}\n",
    ),
    (
        "cells-cell",
        "#[k::rule(label = \"clear\")]\npub fn clear(\n    x: KItem,\n    k::cells! { k: k::configuration::KCell(ExpSyntax::Wrap(x), tail @ ..), acc: k::configuration::Cell(Size(x)), state @ .. }: Machine,\n) -> Machine {\n    k::cells! { k: k::configuration::KCell(..tail), acc: k::configuration::Cell(ExpSyntax::Done()), ..state }\n}\n",
    ),
    (
        "function-context",
        "#[k::equation]\nfn probe(\n    x: Term<KItem>,\n    k::term![Size(x)]: Term<Int>,\n    k::cells! { acc: k::configuration::Cell(Size(x)), .. }: Machine,\n) -> Term<Int> {\n    0\n}\n",
    ),
];

#[test]
fn a_function_at_the_root_of_any_slot_a_rule_matches_is_refused() {
    let outcomes = outcomes(ROOT_CASES);
    expect_test::expect![[r#"
        [
            (
                "anywhere-subject",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable and relate it to the application in a guard (`requires`), or, to define the function, write an equation (`#[k::equation]`, or a `k::equations!` row)",
                        "--> src/lib.rs:50:19",
                    ],
                ),
            ),
            (
                "single-body-subject",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:50:19",
                    ],
                ),
            ),
            (
                "readable-cell",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:52:37",
                    ],
                ),
            ),
            (
                "cells-cell",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:52:104",
                    ],
                ),
            ),
            (
                "function-context",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:53:45",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// That a head is a function is a fact of what it resolves to, judged of a term whose names and
/// sorts resolve: a binder declared `KItem` as `int::add`'s operand is a sort mistake, told first,
/// and with the binder declared `Int` the function in the pattern is told.
#[test]
fn a_sort_mistake_is_told_before_a_function_in_a_pattern() {
    let rule = |sort: &str| {
        format!(
            "#[k::rule(label = \"clear\")]\npub fn clear(\n    x: {sort},\n    k::cells! {{ k: k::configuration::KCell(ExpSyntax::Load {{ n: k::builtin::int::add(x, 1) }}, tail @ ..), state @ .. }}: Machine,\n) -> Machine {{\n    k::cells! {{ k: k::configuration::KCell(..tail), ..state }}\n}}\n"
        )
    };
    let (kitem, int) = (rule("KItem"), rule("Int"));
    let outcomes = outcomes([("kitem-operand", &kitem), ("int-operand", &int)]);
    expect_test::expect![[r#"
        [
            (
                "kitem-operand",
                (
                    false,
                    [
                        "error[krs::analysis::incompatible-binder]: binder `x` is declared `KItem`, but an occurrence needs `Int`",
                        "--> src/lib.rs:51:8",
                    ],
                ),
            ),
            (
                "int-operand",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the builtin function `k::builtin::int::add` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:52:65",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// Which mistake a sentence's refusal tells depends on that sentence alone: a function in a
/// pattern whose operand is a binder of the wrong sort is told as the sort mistake whether
/// another item that fails sorts before or after it (lowering stops at the first item that
/// fails, so the refused item is judged on its own).
#[test]
fn a_sentence_tells_its_own_sort_mistake_whatever_another_item_holds() {
    let other = |name: &str| {
        format!(
            "#[k::rule(label = \"{name}\")]\npub fn {name}(\n    x: k::builtin::Bool,\n    k::cells! {{ k: k::configuration::KCell(ExpSyntax::Load {{ n: x }}, tail @ ..), state @ .. }}: Machine,\n) -> Machine {{\n    k::cells! {{ k: k::configuration::KCell(..tail), ..state }}\n}}\n"
        )
    };
    let held = |name: &str| {
        format!(
            "#[k::rule(label = \"{name}\")]\npub fn {name}(\n    y: KItem,\n    k::cells! {{ k: k::configuration::KCell(ExpSyntax::Load {{ n: k::builtin::int::add(y, 1) }}, tail @ ..), state @ .. }}: Machine,\n) -> Machine {{\n    k::cells! {{ k: k::configuration::KCell(..tail), ..state }}\n}}\n"
        )
    };
    let other_first = format!("{}{}", other("a_r"), held("z_r"));
    let held_first = format!("{}{}", held("a_r"), other("z_r"));
    let outcomes = outcomes([("other-first", &other_first), ("held-first", &held_first)]);
    expect_test::expect![[r#"
        [
            (
                "other-first",
                (
                    false,
                    [
                        "error[krs::analysis::incompatible-binder]: binder `y` is declared `KItem`, but an occurrence needs `Int`",
                        "--> src/lib.rs:58:8",
                    ],
                ),
            ),
            (
                "held-first",
                (
                    false,
                    [
                        "error[krs::analysis::incompatible-binder]: binder `y` is declared `KItem`, but an occurrence needs `Int`",
                        "--> src/lib.rs:51:8",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

#[test]
fn a_function_below_the_root_of_any_pattern_a_rule_matches_is_refused() {
    let outcomes = outcomes([
        (
            "readable-cell",
            "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    reset: { k: [Done(), ..], acc: Wrap(Size(x)) } => { k: [..], acc: Done() };\n}\n",
        ),
        (
            "cells-cell",
            "#[k::rule(label = \"clear\")]\npub fn clear(\n    x: KItem,\n    k::cells! { k: k::configuration::KCell(ExpSyntax::Done(), tail @ ..), acc: k::configuration::Cell(ExpSyntax::Wrap(Size(x))), state @ .. }: Machine,\n) -> Machine {\n    k::cells! { k: k::configuration::KCell(..tail), acc: k::configuration::Cell(ExpSyntax::Done()), ..state }\n}\n",
        ),
        (
            "function-context",
            "#[k::equation]\nfn probe(\n    x: Term<KItem>,\n    k::term![Size(x)]: Term<Int>,\n    k::cells! { acc: k::configuration::Cell(ExpSyntax::Wrap(Size(x))), .. }: Machine,\n) -> Term<Int> {\n    0\n}\n",
        ),
        (
            "collection-function",
            "#[k::rule(label = \"count\")]\nfn count(k::term![ExpSyntax::Load(k::builtin::list::size(l))]: Term<Exp>) -> Term<Exp> {\n    ExpSyntax::Done()\n}\n",
        ),
    ]);
    expect_test::expect![[r#"
        [
            (
                "readable-cell",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:52:41",
                    ],
                ),
            ),
            (
                "cells-cell",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:52:119",
                    ],
                ),
            ),
            (
                "function-context",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:53:61",
                    ],
                ),
            ),
            (
                "collection-function",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the builtin function `k::builtin::list::size` stands where the pattern matches a term; a function application denotes the value evaluation produces, and every term a rule, an equation or a context is applied to has its functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`), or state a fact about the unevaluated application as a `#[k::simplification]`",
                        "--> src/lib.rs:50:35",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// The application is the meaning at an equation's root (a fn's and a table row's), anywhere in a
/// simplification's and a claim's subject, in a map key whose names the pattern binds elsewhere,
/// and in a result.
#[test]
fn an_application_that_is_the_meaning_is_accepted() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let source = r"
#[k::equation]
fn size_wrap(k::term![Size(ExpSyntax::Wrap(x))]: Term<Int>) -> Term<Int> {
    Size(x)
}

#[k::simplification]
fn size_of_size(k::term![Size(ExpSyntax::Wrap(Size(x)))]: Term<Int>) -> Term<Int> {
    Size(x)
}

k::rules! {
    for Machine;
    use ExpSyntax::*;
    read: { k: [Load(n), ..], env: { Size(n) -> v, .. } } => { k: [Wrap(v), ..] };
}

k::equations! {
    for Size;

    size_done: (ExpSyntax::Done()) => 0;
}

#[k::simplification]
fn size_root(k::term![Size(x)]: Term<Int>) -> Term<Int> {
    Size(x)
}

k::claims! {
    for Machine;
    use ExpSyntax::*;
    #[k::claim(all_paths)]
    sized: { k: [Wrap(Size(x)), ..] } => { k: [..] };
    #[k::claim(all_paths)]
    sized_root: { k: [Size(x), ..] } => { k: [..] };
}
";
    let manifest = package(&temporary.path().join("accepted"), PREAMBLE, source);
    let (success, errors) = check(target.path(), &manifest);
    assert!(success, "{errors:#?}");
}

/// A collection's construction as a rule's whole subject (decision NT-11-2): the subject is the
/// computation's first item, which the construction matches where the item is that collection,
/// so the rule is stated over the computation cell, for a set and a list, in a fn rule and a
/// single-body one. A context's subject root names the production whose argument the context
/// evaluates, which a collection is not, so a collection there is refused. A set's element is
/// what the set is looked up by, as a map's key is, so a rewrite inside one is refused as in a
/// key: replacing an element may meet one the set already holds.
#[test]
fn a_collection_at_a_rule_root_matches_the_computation_item_and_no_context_heats_one() {
    let outcomes = outcomes([
        (
            "rule-set",
            "#[k::rule]\nfn sone(x: Term<KItem>, k::term![k::builtin::set::item(x)]: Term<KItem>) -> Term<KItem> {\n    ExpSyntax::Wrap(x)\n}\n",
        ),
        (
            "rule-list",
            "#[k::rule]\nfn lone(x: Term<KItem>, k::term![[x, ..]]: Term<List>) -> Term<KItem> {\n    ExpSyntax::Done()\n}\n",
        ),
        (
            "local-rule-set",
            "#[k::rule]\nfn sloc(x: Term<KItem>, r: Term<k::builtin::Set>, k::term![k::builtin::set::concat(k::rewrite!(k::builtin::set::item(x) => k::builtin::set::empty()), r)]: Term<KItem>) {}\n",
        ),
        (
            "local-rule-set-element",
            "#[k::rule]\nfn sel(x: Term<KItem>, k::term![k::builtin::set::item(k::rewrite!(x => ExpSyntax::Done()))]: Term<KItem>) {}\n",
        ),
        (
            "context-set",
            "#[k::context(hole = x)]\nfn ctx(k::term![k::builtin::set::item(x)]: Term<KItem>) {}\n",
        ),
        (
            "context-list",
            "#[k::context(hole = x)]\nfn ctxl(k::term![k::builtin::list::item(x)]: Term<KItem>) {}\n",
        ),
    ]);
    expect_test::expect![[r#"
        [
            (
                "rule-set",
                (
                    true,
                    [],
                ),
            ),
            (
                "rule-list",
                (
                    true,
                    [],
                ),
            ),
            (
                "local-rule-set",
                (
                    true,
                    [],
                ),
            ),
            (
                "local-rule-set-element",
                (
                    false,
                    [
                        "error[krs::syntax::invalid-local-rewrite]: a map key is what the map is looked up by, as a set's element is what the set is, and a rewrite there would move the entry to another key, or replace the element by another, a removal and an insertion that may meet a key or an element the collection already holds: a rewrite in a map changes a value, `key -> k::rewrite!(old => new)`, and a rule with a result moves an entry with `map::remove` and `map::update`; here it stands in a set's element in the subject of a single-body `#[k::rule]` fn",
                        "--> src/lib.rs:50:55",
                    ],
                ),
            ),
            (
                "context-set",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: `k::builtin::set::item`, a collection's construction, stands at the root of a context's subject: a context names the production whose argument is evaluated before the term it stands in, and a collection is a value its elements make up, not a production with an argument awaiting evaluation, so the context would evaluate nothing: root the context at the production whose argument it evaluates, and match the collection below that root",
                        "--> src/lib.rs:50:17",
                    ],
                ),
            ),
            (
                "context-list",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: `k::builtin::list::item`, a collection's construction, stands at the root of a context's subject: a context names the production whose argument is evaluated before the term it stands in, and a collection is a value its elements make up, not a production with an argument awaiting evaluation, so the context would evaluate nothing: root the context at the production whose argument it evaluates, and match the collection below that root",
                        "--> src/lib.rs:50:18",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// A map key is evaluated, so a name only a function application in a key reads binds nothing.
#[test]
fn a_name_only_a_function_in_a_map_key_reads_is_unbound() {
    let outcomes = outcomes([
        (
            "readable-builtin",
            "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    read: { k: [Done(), ..], env: { k::builtin::int::add(x, 1) -> v, .. } } => { k: [Wrap(v), ..] };\n}\n",
        ),
        (
            "readable-function",
            "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    read: { k: [Done(), ..], env: { Size(ExpSyntax::Wrap(n)) -> v, .. } } => { k: [Wrap(v), ..] };\n}\n",
        ),
        (
            "cells",
            "#[k::rule(label = \"read\")]\npub fn read(\n    n: KItem,\n    v: KItem,\n    k::cells! { k: k::configuration::KCell(ExpSyntax::Done(), tail @ ..), env: k::configuration::Cell(k::map![Size(n) -> v, ..]), state @ .. }: Machine,\n) -> Machine {\n    k::cells! { k: k::configuration::KCell(ExpSyntax::Wrap(v), ..tail), ..state }\n}\n",
        ),
    ]);
    expect_test::expect![[r#"
        [
            (
                "readable-builtin",
                (
                    false,
                    [
                        "error[krs::expand::unbound-name]: `x` is not bound in this sentence: it stands only below the builtin function `k::builtin::int::add` in a map key, and a key is evaluated to look its entry up, so the key reads `x` and binds nothing; bind `x` elsewhere in the pattern",
                        "--> src/lib.rs:52:58",
                    ],
                ),
            ),
            (
                "readable-function",
                (
                    false,
                    [
                        "error[krs::expand::unbound-name]: `n` is not bound in this sentence: it stands only below the function `Size` in a map key, and a key is evaluated to look its entry up, so the key reads `n` and binds nothing; bind `n` elsewhere in the pattern",
                        "--> src/lib.rs:52:58",
                    ],
                ),
            ),
            (
                "cells",
                (
                    false,
                    [
                        "error[krs::expand::unbound-name]: `n` is not bound in this sentence: it stands only below the function `Size` in a map key, and a key is evaluated to look its entry up, so the key reads `n` and binds nothing; bind `n` elsewhere in the pattern",
                        "--> src/lib.rs:53:116",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// A name a key reads is bound by the rest of the pattern, in any cell order, and a name a key
/// matches as it stands binds there.
#[test]
fn a_name_a_map_key_reads_may_be_bound_elsewhere() {
    let source = r#"
k::rules! {
    for Machine;
    use ExpSyntax::*;
    after: { env: { Size(n) -> v, .. }, k: [Wrap(n), ..] } => { k: [Load(1), ..] };
    matched: { k: [Done(), ..], env: { Wrap(n) -> v, .. } } => { k: [Wrap(n), ..] };
}

#[k::rule(label = "read")]
pub fn read(
    n: Int,
    v: KItem,
    k::cells! { k: k::configuration::KCell(ExpSyntax::Load(n), tail @ ..), env: k::configuration::Cell(k::map![k::builtin::int::add(n, 1) -> v, ..]), state @ .. }: Machine,
) -> Machine {
    k::cells! { k: k::configuration::KCell(ExpSyntax::Wrap(v), ..tail), ..state }
}
"#;
    let [(_, (success, errors))] = outcomes([("bound", source)]);
    assert!(success, "{errors:#?}");
}

/// A constructor holding a set, for the set-element cases.
const BAG: &str = "#[k::constructors(sort = Exp, result = KResult)]\npub enum BagSyntax {\n    #[k::syntax(\"bag({s})\")]\n    Bag { s: k::builtin::Set },\n}\n";

/// A set is looked up by its elements as a map by its keys, so a name only a function
/// application in a set element reads binds nothing, in a fn rule's subject, a readable cell and
/// a `cells!` cell alike.
#[test]
fn a_name_only_a_function_in_a_set_element_reads_is_unbound() {
    let outcomes = outcomes([
        (
            "rule-subject",
            &format!(
                "{BAG}#[k::rule(label = \"has\")]\nfn has(BagSyntax::Bag {{ s: k::builtin::set::concat(k::builtin::set::item(Size(n)), rest) }}: Term<Exp>) -> Term<Exp> {{\n    BagSyntax::Bag {{ s: rest }}\n}}\n"
            ),
        ),
        (
            "readable",
            &format!(
                "{BAG}k::rules! {{\n    for Machine;\n    use ExpSyntax::*;\n    pick: {{ k: [Done(), ..], acc: BagSyntax::Bag {{ s: k::builtin::set::concat(k::builtin::set::item(Size(n)), rest) }} }} => {{ k: [..], acc: BagSyntax::Bag {{ s: rest }} }};\n}}\n"
            ),
        ),
        (
            "cells",
            &format!(
                "{BAG}#[k::rule(label = \"pick\")]\npub fn pick(\n    n: KItem,\n    rest: k::builtin::Set,\n    k::cells! {{ k: k::configuration::KCell(ExpSyntax::Done(), tail @ ..), acc: k::configuration::Cell(BagSyntax::Bag {{ s: k::builtin::set::concat(k::builtin::set::item(Size(n)), rest) }}), state @ .. }}: Machine,\n) -> Machine {{\n    k::cells! {{ k: k::configuration::KCell(..tail), acc: k::configuration::Cell(BagSyntax::Bag {{ s: rest }}), ..state }}\n}}\n"
            ),
        ),
    ]);
    expect_test::expect![[r#"
        [
            (
                "rule-subject",
                (
                    false,
                    [
                        "error[krs::expand::unbound-name]: `n` is not bound in this sentence: it stands only below the function `Size` in a set element, and an element is evaluated to look it up in the set, so the element reads `n` and binds nothing; bind `n` elsewhere in the pattern",
                        "--> src/lib.rs:55:79",
                    ],
                ),
            ),
            (
                "readable",
                (
                    false,
                    [
                        "error[krs::expand::unbound-name]: `n` is not bound in this sentence: it stands only below the function `Size` in a set element, and an element is evaluated to look it up in the set, so the element reads `n` and binds nothing; bind `n` elsewhere in the pattern",
                        "--> src/lib.rs:57:106",
                    ],
                ),
            ),
            (
                "cells",
                (
                    false,
                    [
                        "error[krs::expand::unbound-name]: `n` is not bound in this sentence: it stands only below the function `Size` in a set element, and an element is evaluated to look it up in the set, so the element reads `n` and binds nothing; bind `n` elsewhere in the pattern",
                        "--> src/lib.rs:58:174",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// A name a set element reads is bound by the rest of the pattern, and a name an element
/// matches as it stands binds there.
#[test]
fn a_name_a_set_element_reads_may_be_bound_elsewhere() {
    let source = format!(
        "{BAG}k::rules! {{\n    for Machine;\n    use ExpSyntax::*;\n    after: {{ acc: BagSyntax::Bag {{ s: k::builtin::set::concat(k::builtin::set::item(Size(n)), rest) }}, k: [Wrap(n), ..] }} => {{ k: [Load(1), ..], acc: BagSyntax::Bag {{ s: rest }} }};\n    matched: {{ k: [Done(), ..], acc: BagSyntax::Bag {{ s: k::builtin::set::concat(k::builtin::set::item(Wrap(n)), rest) }} }} => {{ k: [Wrap(n), ..], acc: BagSyntax::Bag {{ s: rest }} }};\n}}\n"
    );
    let [(_, (success, errors))] = outcomes([("bound", source.as_str())]);
    assert!(success, "{errors:#?}");
}

/// A configuration of a Set, a Map and a List collection, each its parent's only child.
const COLLECTIONS: &str = r#"
use k::builtin::{Int, KSequence};
use k::{KItem, KResult, Term};

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for Int;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("wrap({e})")]
    Wrap { e: KItem },
    #[k::syntax("done")]
    Done(),
}

#[k::function(partial, sort = Int, syntax = "size({a})")]
pub struct Size {
    pub a: Term<KItem>,
}

#[k::cell]
pub struct Pool {
    #[k::cell(multiplicity = "*", cell_type = "Set", nested)]
    pub member: Member,
}

#[k::cell]
pub struct Member {
    #[k::cell]
    pub item: Exp,
}

#[k::cell]
pub struct Table {
    #[k::cell(multiplicity = "*", cell_type = "Map", nested)]
    pub row: Row,
}

#[k::cell]
pub struct Row {
    #[k::cell]
    pub id: Exp,
    #[k::cell]
    pub value: Exp,
}

#[k::cell]
pub struct Queue {
    #[k::cell(multiplicity = "*", cell_type = "List", nested)]
    pub job: Job,
}

#[k::cell]
pub struct Job {
    #[k::cell]
    pub payload: Exp,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell(nested)]
    pub pool: Pool,
    #[k::cell(nested)]
    pub table: Table,
    #[k::cell(nested)]
    pub queue: Queue,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self {
            k: k::k![pgm],
            pool: Pool { member: Member { item: ExpSyntax::Done() } },
            table: Table { row: Row { id: ExpSyntax::Done(), value: ExpSyntax::Done() } },
            queue: Queue { job: Job { payload: ExpSyntax::Done() } },
        }
    }
}
"#;

/// A cell collection's instance is matched as the collection holds it: a List collection's
/// instance is its element, and a Map collection pairs an instance's key cell with the whole
/// instance, key cell included, as the value it maps to, so a function in any of their cells never
/// matches (decision D1). A Set collection is looked up by its instances as by its elements, so an
/// instance whose every cell is written and whose names the pattern binds elsewhere is computed
/// (decision NT-Q6, `set_instances.rs`).
#[test]
fn a_cell_collection_matches_the_cells_of_its_instances() {
    let outcomes = outcomes_after(
        COLLECTIONS,
        [
            (
                "list-child",
                "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    take: { k: [Wrap(n), ..], job: [Job { payload: Size(n) }, ..] } => { k: [..] };\n}\n",
            ),
            (
                "map-key",
                "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    take: { k: [Wrap(n), ..], row: { Row { id: Size(n), value: Done() }, .. } } => { k: [..] };\n}\n",
            ),
            (
                "map-value",
                "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    take: { k: [Wrap(n), ..], row: { Row { id: n, value: Size(n) }, .. } } => { k: [..] };\n}\n",
            ),
            (
                "set-instance",
                "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    take: { k: [Wrap(n), ..], member: { Member { item: Size(n) }, .. } } => { k: [..] };\n}\n",
            ),
            (
                "constructor",
                "k::rules! {\n    for Machine;\n    use ExpSyntax::*;\n    take: { k: [Wrap(n), ..], member: { Member { item: Wrap(n) }, .. } } => { k: [..] };\n}\n",
            ),
        ],
    );
    expect_test::expect![[r#"
        [
            (
                "list-child",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a List collection's instance, which the pattern matches against the instances the collection holds: a List collection's instance is its element, matched as a list's element is (decision D1); those cells have their functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:88:52",
                    ],
                ),
            ),
            (
                "map-key",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a Map collection's instance, which the pattern matches against the instances the collection holds: a Map collection pairs an instance's key cell with the whole instance, key cell included, as the value it maps to, so its cells are values a match compares (decision D1), where a Set collection's computed instance is looked up as the set's element; those cells have their functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:88:48",
                    ],
                ),
            ),
            (
                "map-value",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a Map collection's instance, which the pattern matches against the instances the collection holds: a Map collection pairs an instance's key cell with the whole instance, key cell included, as the value it maps to, so its cells are values a match compares (decision D1), where a Set collection's computed instance is looked up as the set's element; those cells have their functions evaluated, so this pattern describes a term that never occurs and the sentence never applies: match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:88:58",
                    ],
                ),
            ),
            (
                "set-instance",
                (
                    true,
                    [],
                ),
            ),
            (
                "constructor",
                (
                    true,
                    [],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// A configuration of two Map cells and a cell holding a set, for the reading of keys.
const KEYS: &str = r#"
use k::builtin::{Int, KSequence, Map, Set};
use k::{KItem, KResult, Term};

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for Int;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("pair({a}, {b})")]
    Pair { a: KItem, b: KItem },
    #[k::syntax("wrap({e})")]
    Wrap { e: KItem },
    #[k::syntax("done")]
    Done(),
    #[k::syntax("bag({s})")]
    Bag { s: Set },
}

#[k::function(partial, sort = Int, syntax = "size({a})")]
pub struct Size {
    pub a: Term<KItem>,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub env: Map,
    #[k::cell]
    pub env2: Map,
    #[k::cell]
    pub acc: Exp,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self {
            k: k::k![pgm],
            env: k::map![],
            env2: k::map![],
            acc: ExpSyntax::Done(),
        }
    }
}
"#;

/// A readable rule `r` of `KEYS` from `subject` to `result`.
fn keys_rule(subject: &str, result: &str) -> String {
    format!(
        "k::rules! {{\n    for Machine;\n    use ExpSyntax::*;\n    r: {subject} => {result};\n}}\n"
    )
}

/// A `cells!` rule `r` of `KEYS` over `env`, whose map is `map`, binding `binders`.
fn keys_cells_rule(binders: &str, map: &str) -> String {
    format!(
        "#[k::rule(label = \"r\")]\npub fn r(\n{binders}    k::cells! {{ k: k::configuration::KCell(ExpSyntax::Done(), tail @ ..), env: k::configuration::Cell(k::map![{map}]), state @ .. }}: Machine,\n) -> Machine {{\n    k::cells! {{ k: k::configuration::KCell(..tail), ..state }}\n}}\n"
    )
}

/// A `cells!` rule `r` of `KEYS` that reads `item` at the front of the computation cell and the
/// entry `entry` of `env`'s map, binding `binders`, and writes `v` wrapped to `acc`: the spelling
/// of the readable `{ k: [item, ..], env: { entry, .. }, acc: _ } => { acc: Wrap(v) }`.
fn keys_cells_store(binders: &str, item: &str, entry: &str) -> String {
    format!(
        "#[k::rule(label = \"r\")]\npub fn r(\n{binders}    k::cells! {{ k: k::configuration::KCell({item}, ..), env: k::configuration::Cell(k::map![{entry}, ..]), acc: k::configuration::Cell(_), state @ .. }}: Machine,\n) -> Machine {{\n    k::cells! {{ acc: k::configuration::Cell(ExpSyntax::Wrap(v)), ..state }}\n}}\n"
    )
}

/// The rule `r` that `krs emit-k` writes for the package, one line each.
fn emitted_rule(target: &Path, manifest: &Path) -> Vec<String> {
    let output_dir = manifest.parent().unwrap().join("emitted");
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    let output = process
        .args(["emit-k", "--manifest-path"])
        .arg(manifest)
        .args(["--package", "patterns", "--definition", "main", "--output"])
        .arg(&output_dir)
        .env("NO_COLOR", "1")
        .env("KRS_STAGE_CACHE_DIR", target.join("stages"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let definition = fs::read_to_string(output_dir.join("definition.k")).unwrap();
    definition
        .lines()
        .skip_while(|line| line.trim() != "rule [r]:")
        .take_while(|line| !line.trim().is_empty() && line.trim() != "endmodule")
        .map(|line| line.trim().to_owned())
        .collect()
}

/// A map key or a set element is computed and looked up when every name it reads is bound first,
/// in an order of matching: outside the keys, by a key that matches, by the value of an entry
/// already found. Otherwise it is a selection, where a function never matches, or its names follow
/// no order (a cycle), or a name it reads is bound nowhere; below what it computes, a
/// pattern-only construct is built.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One case per reading of a key, and the expected diagnostic of each."
)]
fn a_key_is_computed_in_an_order_of_lookups_or_a_selection() {
    let outcomes = outcomes_after(
        KEYS,
        [
            (
                "selection-function",
                &keys_rule(
                    "{ k: [Wrap(n), ..], env: { Pair { a: Size(n), b: y } -> v, .. } }",
                    "{ k: [..] }",
                ),
            ),
            (
                "selection-operator",
                &keys_rule(
                    "{ k: [Wrap(n), ..], env: { Pair { a: n + 1, b: y } -> v, .. } }",
                    "{ k: [..] }",
                ),
            ),
            (
                "selection-sort-test",
                &keys_rule(
                    "{ k: [Wrap(n), ..], env: { Pair { a: k::is!(Int, n), b: y } -> v, .. } }",
                    "{ k: [..] }",
                ),
            ),
            (
                "selection-only-name",
                &keys_rule(
                    "{ k: [Done(), ..], env: { Pair { a: n, b: Size(n) } -> v, .. } }",
                    "{ k: [..] }",
                ),
            ),
            (
                "selection-wildcard-below-function",
                &keys_cells_rule(
                    "    y: KItem,\n    v: KItem,\n",
                    "ExpSyntax::Pair { a: Size(_), b: y } -> v, ..",
                ),
            ),
            (
                "built-wildcard",
                &keys_cells_rule("    v: KItem,\n", "Size(_) -> v, .."),
            ),
            (
                "built-alias",
                &keys_cells_rule(
                    "    y: KItem,\n    v: KItem,\n",
                    "Size(y @ ExpSyntax::Done()) -> v, ..",
                ),
            ),
            (
                "built-open-record",
                &keys_rule(
                    "{ k: [Wrap(n), ..], env: { Size(Pair { a: n, .. }) -> v, .. } }",
                    "{ k: [..] }",
                ),
            ),
            // `cells!` writes no open record: it names every field of a record, `_` for one a
            // pattern leaves out.
            (
                "built-open-record-cells",
                &keys_cells_rule(
                    "    n: KItem,\n    v: KItem,\n",
                    "Size(ExpSyntax::Pair { a: n, .. }) -> v, ..",
                ),
            ),
            // An open record is a selection, even with every field named.
            (
                "selection-open-record-every-field",
                &keys_rule(
                    "{ k: [Wrap(n), ..], env: { Pair { a: Size(n), b: n, .. } -> v, .. } }",
                    "{ k: [..] }",
                ),
            ),
            (
                "self-cycle",
                &keys_rule(
                    "{ k: [Done(), ..], env: { Size(v) -> v, .. } }",
                    "{ k: [..] }",
                ),
            ),
            (
                "two-key-cycle",
                &keys_rule(
                    "{ k: [Done(), ..], env: { Size(y) -> x, Size(x) -> y, .. } }",
                    "{ k: [..] }",
                ),
            ),
            (
                "bound-only-in-the-result",
                &keys_rule(
                    "{ k: [Done(), ..], env: { Size(n) -> v, .. } }",
                    "{ k: [Wrap(n), ..] }",
                ),
            ),
        ],
    );
    expect_test::expect![[r#"
        [
            (
                "selection-function",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a map key that also holds the name `y`, which nothing else binds, so the key selects an entry by matching the evaluated keys the map holds rather than computing the key looked up; the function `Size` denotes the value evaluation produces, which no evaluated key is, so the key never matches: bind the selected part elsewhere in the pattern to look the entry up, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:54:45",
                    ],
                ),
            ),
            (
                "selection-operator",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the operator `+`, a builtin function, stands in a map key that also holds the name `y`, which nothing else binds, so the key selects an entry by matching the evaluated keys the map holds rather than computing the key looked up; the operator `+`, a builtin function, denotes the value evaluation produces, which no evaluated key is, so the key never matches: bind the selected part elsewhere in the pattern to look the entry up, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:54:47",
                    ],
                ),
            ),
            (
                "selection-sort-test",
                (
                    false,
                    [
                        "error[krs::analysis::invalid-sort-test]: a sort test stands in a map key that also holds the name `y`, which nothing else binds, so the key selects an entry by matching the evaluated keys the map holds rather than computing the key looked up; a sort test denotes the value evaluation produces, which no evaluated key is, so the key never matches: bind the selected part elsewhere in the pattern to look the entry up, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:54:45",
                    ],
                ),
            ),
            (
                "selection-only-name",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a map key that also holds the name `n`, which nothing else binds, so the key selects an entry by matching the evaluated keys the map holds rather than computing the key looked up; the function `Size` denotes the value evaluation produces, which no evaluated key is, so the key never matches: bind the selected part elsewhere in the pattern to look the entry up, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:54:50",
                    ],
                ),
            ),
            (
                "selection-wildcard-below-function",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a map key that also holds the name `y`, which nothing else binds, so the key selects an entry by matching the evaluated keys the map holds rather than computing the key looked up; the function `Size` denotes the value evaluation produces, which no evaluated key is, so the key never matches: bind the selected part elsewhere in the pattern to look the entry up, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:55:132",
                    ],
                ),
            ),
            (
                "built-wildcard",
                (
                    false,
                    [
                        "error[krs::syntax::unsupported-term-expression]: `_` stands below the function `Size` in a map key, which computes the value looked up, so the position is built: `_` matches any term, and names none to build",
                        "--> src/lib.rs:54:116",
                    ],
                ),
            ),
            (
                "built-alias",
                (
                    false,
                    [
                        "error[krs::syntax::invalid-pattern-as]: an alias `name @ pattern` stands below the function `Size` in a map key, which computes the value looked up, so the position is built: an alias names the term a pattern matched, and nothing is matched there",
                        "--> src/lib.rs:55:116",
                    ],
                ),
            ),
            (
                "built-open-record",
                (
                    false,
                    [
                        "error[krs::syntax::invalid-record-update]: an open record `Ctor { f: e, .. }` stands below the function `Size` in a map key, which computes the value looked up, so the position is built: `..` stands in a pattern, where it leaves the fields the record does not name unconstrained, and in the group record a cell's entry writes for its cell, where they keep the content of a group that is there or take a created instance's defaults, and a `..` after every child is the exact record; a term built anywhere else, inside a cell's entry too, names every field of the record it builds, so it holds no `..`, even with every field named",
                        "--> src/lib.rs:54:40",
                    ],
                ),
            ),
            (
                "built-open-record-cells",
                (
                    false,
                    [
                        "error[krs::analysis::invalid-record-update]: a `cells!` term, the reference notation, names every field of a record, `_` for one a pattern leaves unconstrained, and only a pattern's group record leaves its other children open (`k::fragment![G { c: e, .. }]`); `..base` and `..` are readable-record notation; here it stands in a map key in the subject of a `cells!` rule",
                        "--> src/lib.rs:55:116",
                    ],
                ),
            ),
            (
                "selection-open-record-every-field",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a map key that also holds an open record `Ctor { .. }`, so the key selects an entry by matching the evaluated keys the map holds rather than computing the key looked up; the function `Size` denotes the value evaluation produces, which no evaluated key is, so the key never matches: bind the selected part elsewhere in the pattern to look the entry up, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:54:45",
                    ],
                ),
            ),
            (
                "self-cycle",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a map key that reads `v`, which only the values of the collection's entries this key or another computed key looks up bind: no order of lookups gives a computed key the names it reads, so matching would choose an entry and evaluate the function `Size` on each, a selection holding a function, which never matches an evaluated key; bind those names elsewhere in the pattern, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:54:34",
                    ],
                ),
            ),
            (
                "two-key-cycle",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the function `Size` stands in a map key that reads `x`, `y`, which only the values of the collection's entries this key or another computed key looks up bind: no order of lookups gives a computed key the names it reads, so matching would choose an entry and evaluate the function `Size` on each, a selection holding a function, which never matches an evaluated key; bind those names elsewhere in the pattern, or match a variable here and relate it to the application in a guard (`requires`)",
                        "--> src/lib.rs:54:34",
                    ],
                ),
            ),
            (
                "bound-only-in-the-result",
                (
                    false,
                    [
                        "error[krs::expand::unbound-name]: `n` is not bound in this sentence: it stands only below the function `Size` in a map key, and a key is evaluated to look its entry up, so the key reads `n` and binds nothing; bind `n` elsewhere in the pattern",
                        "--> src/lib.rs:54:39",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// Keys whose names follow an order of lookups are accepted, and emitted as the map patterns that
/// order denotes: a key read by the value of an entry found before it, by a key that matches, in
/// another map cell, and a set's element after the element that binds its name.
#[test]
fn keys_in_an_order_of_lookups_are_accepted() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let cases = [
        (
            "value",
            keys_rule(
                "{ k: [Done(), ..], env: { x -> v, Size(v) -> w, .. } }",
                "{ k: [Wrap(w), ..] }",
            ),
        ),
        (
            "key",
            keys_rule(
                "{ k: [Done(), ..], env: { x -> v, Size(x) -> w, .. } }",
                "{ k: [Wrap(w), ..] }",
            ),
        ),
        (
            "other-cell",
            keys_rule(
                "{ k: [Done(), ..], env: { x -> v, .. }, env2: { Size(v) -> w, .. } }",
                "{ k: [Wrap(w), ..] }",
            ),
        ),
        (
            "set",
            keys_rule(
                "{ k: [Done(), ..], acc: Bag { s: k::builtin::set::concat(k::builtin::set::item(x), k::builtin::set::concat(k::builtin::set::item(Size(x)), rest)) } }",
                "{ k: [Wrap(x), ..] }",
            ),
        ),
    ];
    let emitted = cases.map(|(name, source)| {
        let manifest = package(&temporary.path().join(name), KEYS, &source);
        (name, emitted_rule(target.path(), &manifest))
    });
    expect_test::expect![[r#"
        [
            (
                "value",
                [
                    "rule [r]:",
                    "<k> done => wrap ( W:KItem ) ... </k>",
                    "<env> X:KItem |-> V:KItem size ( V:KItem ) |-> W:KItem ... </env>",
                ],
            ),
            (
                "key",
                [
                    "rule [r]:",
                    "<k> done => wrap ( W:KItem ) ... </k>",
                    "<env> X:KItem |-> V:KItem size ( X:KItem ) |-> W:KItem ... </env>",
                ],
            ),
            (
                "other-cell",
                [
                    "rule [r]:",
                    "<k> done => wrap ( W:KItem ) ... </k>",
                    "<env> X:KItem |-> V:KItem ... </env>",
                    "<env2> size ( V:KItem ) |-> W:KItem ... </env2>",
                ],
            ),
            (
                "set",
                [
                    "rule [r]:",
                    "<k> done => wrap ( X:KItem ) ... </k>",
                    "<acc> bag ( SetItem(X:KItem) SetItem(size ( X:KItem )) Rest:Set ) </acc>",
                ],
            ),
        ]
    "#]]
    .assert_debug_eq(&emitted);
}

/// A readable key that the readable check admits while it holds an open record, an update or an
/// alias's name is judged again in the elaborated rule, where each record is closed (`_` for each
/// field it leaves out) and an update takes its fields from its base. The second judgement refuses
/// nothing the first admitted: a key holding an open record that the first admits holds no
/// function, so each `_` the closing adds stands in a selection key, and an update's fields are
/// terms its base's pattern binds. Each rule is accepted, and emits the rule its closed `cells!`
/// form emits.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One case per construct the readable check reads in a key, its `cells!` form, and the K both emit."
)]
fn a_readable_key_the_readable_check_admits_emits_the_k_of_its_closed_cells_form() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let cases = [
        (
            "selection-open-record",
            keys_rule(
                "{ k: [Done(), ..], env: { Pair { a: n, .. } -> v, .. }, acc: _ }",
                "{ acc: Wrap(v) }",
            ),
            keys_cells_store(
                "    n: KItem,\n    v: KItem,\n",
                "ExpSyntax::Done()",
                "ExpSyntax::Pair { a: n, b: _ } -> v",
            ),
        ),
        (
            "selection-open-record-bound",
            keys_rule(
                "{ k: [Wrap(x), ..], env: { Pair { a: x, .. } -> v, .. }, acc: _ }",
                "{ acc: Wrap(v) }",
            ),
            keys_cells_store(
                "    x: KItem,\n    v: KItem,\n",
                "ExpSyntax::Wrap(x)",
                "ExpSyntax::Pair { a: x, b: _ } -> v",
            ),
        ),
        (
            "computed-update",
            keys_rule(
                "{ k: [Wrap(p @ Pair { a: x, .. }), ..], env: { Size(Pair { b: Done(), ..p }) -> v, .. }, acc: _ }",
                "{ acc: Wrap(v) }",
            ),
            keys_cells_store(
                "    x: KItem,\n    v: KItem,\n",
                "ExpSyntax::Wrap(ExpSyntax::Pair { a: x, b: _ })",
                "Size(ExpSyntax::Pair { a: x, b: ExpSyntax::Done() }) -> v",
            ),
        ),
        (
            "alias-name",
            keys_rule(
                "{ k: [Wrap(p @ Pair { a: x, .. }), ..], env: { p -> v, .. }, acc: _ }",
                "{ acc: Wrap(v) }",
            ),
            keys_cells_store(
                "    p: Exp,\n    x: KItem,\n    v: KItem,\n",
                "ExpSyntax::Wrap(p @ ExpSyntax::Pair { a: x, b: _ })",
                "p -> v",
            ),
        ),
    ];
    let emitted = cases.map(|(name, readable, cells)| {
        let readable_rule = emitted_rule(
            target.path(),
            &package(&temporary.path().join(name), KEYS, &readable),
        );
        let cells_rule = emitted_rule(
            target.path(),
            &package(
                &temporary.path().join(format!("{name}-cells")),
                KEYS,
                &cells,
            ),
        );
        assert_eq!(readable_rule, cells_rule, "{name}");
        (name, readable_rule)
    });
    expect_test::expect![[r#"
        [
            (
                "selection-open-record",
                [
                    "rule [r]:",
                    "<k> done ... </k>",
                    "<env> pair ( N:KItem , _:KItem ) |-> V:KItem ... </env>",
                    "<acc> _:Exp => wrap ( V:KItem ) </acc>",
                ],
            ),
            (
                "selection-open-record-bound",
                [
                    "rule [r]:",
                    "<k> wrap ( X:KItem ) ... </k>",
                    "<env> pair ( X:KItem , _:KItem ) |-> V:KItem ... </env>",
                    "<acc> _:Exp => wrap ( V:KItem ) </acc>",
                ],
            ),
            (
                "computed-update",
                [
                    "rule [r]:",
                    "<k> wrap ( pair ( X:KItem , _:KItem ) ) ... </k>",
                    "<env> size ( pair ( X:KItem , done ) ) |-> V:KItem ... </env>",
                    "<acc> _:Exp => wrap ( V:KItem ) </acc>",
                ],
            ),
            (
                "alias-name",
                [
                    "rule [r]:",
                    "<k> wrap ( ( pair ( X:KItem , _:KItem ) #as P:Exp ) ) ... </k>",
                    "<env> P:Exp |-> V:KItem ... </env>",
                    "<acc> _:Exp => wrap ( V:KItem ) </acc>",
                ],
            ),
        ]
    "#]]
    .assert_debug_eq(&emitted);
}

/// Constructors `anywhere` rules rewrite (`Halt`, `F` at `0`, `R`, `Seq` led by an atom or by
/// `Done`), and a constructor no anywhere rule rewrites (`Wrap`).
const ANYWHERE_PREAMBLE: &str = r#"
use k::builtin::{Int, KSequence, Map};
use k::Term;

k::sorts! {
    Stmt;
    Atom: Stmt;
}

#[k::constructors(sort = Atom, result = k::KResult)]
pub enum AtomSyntax {
    #[k::syntax("a")]
    A(),
}

#[k::constructors(sort = Stmt, result = k::KResult)]
pub enum StmtSyntax {
    #[k::syntax("halt")]
    Halt(),
    #[k::syntax("halted")]
    Halted(),
    #[k::syntax("done")]
    Done(),
    #[k::syntax("f({n})")]
    F { n: Int },
    #[k::syntax("zero")]
    Zero(),
    #[k::syntax("one")]
    One(),
    #[k::syntax("go")]
    Go(),
    #[k::syntax("r({first}, {second})")]
    R { first: Stmt, second: Stmt },
    #[k::syntax("seq({lhs}, {rhs})")]
    Seq { lhs: Stmt, rhs: Stmt },
    #[k::syntax("wrap({s})")]
    Wrap { s: Stmt },
    #[k::syntax("look({n})")]
    Look { n: Int },
    #[k::syntax("found({n})")]
    Found { n: Int },
    #[k::syntax("test({s})")]
    Test { s: Stmt },
}

#[k::function(partial, sort = Int, syntax = "probe({s})")]
pub struct Probe {
    pub s: Term<Stmt>,
}

#[k::function(total, sort = Stmt, syntax = "id({s})")]
pub struct Id {
    pub s: Term<Stmt>,
}

#[k::equation]
fn id_any(s: Term<Stmt>, k::term![Id(s)]: Term<Stmt>) -> Term<Stmt> {
    s
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub env: Map,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Stmt) -> Self {
        Self { k: k::k![pgm], env: k::map![] }
    }
}

#[k::rule(anywhere, label = "halt-anywhere")]
fn halt_anywhere(k::term![StmtSyntax::Halt()]: Term<Stmt>) -> Term<Stmt> {
    StmtSyntax::Halted()
}

#[k::rule(anywhere, label = "f-zero")]
fn f_zero(k::term![StmtSyntax::F { n: 0 }]: Term<Stmt>) -> Term<Stmt> {
    StmtSyntax::Zero()
}

#[k::rule(anywhere, label = "stutter")]
fn stutter(k::term![StmtSyntax::R { first: _, second: y }]: Term<Stmt>) -> Term<Stmt> {
    StmtSyntax::R { first: StmtSyntax::Go(), second: y }
}

#[k::rule(anywhere, label = "reassociate")]
fn reassociate(
    s1: Term<Atom>,
    s2: Term<Stmt>,
    s3: Term<Stmt>,
    k::term![StmtSyntax::Seq { lhs: StmtSyntax::Seq { lhs: s1, rhs: s2 }, rhs: s3 }]: Term<Stmt>,
) -> Term<Stmt> {
    StmtSyntax::Seq { lhs: s1, rhs: StmtSyntax::Seq { lhs: s2, rhs: s3 } }
}

#[k::rule(anywhere, label = "drop-done")]
fn drop_done(k::term![StmtSyntax::Seq { lhs: StmtSyntax::Done(), rhs: s }]: Term<Stmt>) -> Term<Stmt> {
    s
}
"#;

/// Where a step's pattern applies a constructor an `anywhere` rule rewrites, so that some or all
/// of the terms it describes there are ones the rule rewrites: the `halt` shape in each notation,
/// below a constructor, a context, and a step whose application `f(0)` covers in part. The native
/// runs at the base binary (ANYWHERE-IN-PATTERN's progress log) show such steps accepted there and
/// never applying where the rule rewrites.
const ANYWHERE_REFUSED_STEPS: [(&str, &str); 7] = [
    (
        "fn-rule",
        "#[k::rule(label = \"halt-step\")]\nfn halt_step(k::term![StmtSyntax::Halt()]: Term<Stmt>) -> Term<Stmt> {\n    StmtSyntax::Done()\n}\n",
    ),
    (
        "sort-clause",
        "k::rules! {\n    for Stmt;\n    use StmtSyntax::*;\n    halt: Halt() => Done();\n}\n",
    ),
    (
        "readable",
        "k::rules! {\n    for Machine;\n    use StmtSyntax::*;\n    halt: { k: [Halt(), ..] } => { k: [Done(), ..] };\n}\n",
    ),
    (
        "cells",
        "#[k::rule(label = \"halt-step\")]\npub fn halt_step(\n    k::cells! { k: k::configuration::KCell(StmtSyntax::Halt(), tail @ ..), state @ .. }: Machine,\n) -> Machine {\n    k::cells! { k: k::configuration::KCell(StmtSyntax::Done(), ..tail), ..state }\n}\n",
    ),
    (
        "below-constructor",
        "#[k::rule(label = \"unwrap\")]\nfn unwrap(k::term![StmtSyntax::Wrap { s: StmtSyntax::Halt() }]: Term<Stmt>) -> Term<Stmt> {\n    StmtSyntax::Done()\n}\n",
    ),
    (
        "context",
        "#[k::context(hole = h)]\nfn f_value(k::term![StmtSyntax::F { n: h }]: Term<Stmt>) {}\n",
    ),
    (
        "overlap",
        "#[k::rule(label = \"f-step\")]\nfn f_step(k::term![StmtSyntax::F { n }]: Term<Stmt>) -> Term<Stmt> {\n    StmtSyntax::Wrap { s: StmtSyntax::F { n } }\n}\n",
    ),
];

/// The same outside a step: an equation's argument and an anywhere subject's argument that the
/// `halt` rule covers whole (an equation states nothing a run uses there), a `k::matches!` pattern
/// that `f(0)` covers in part, a `let` pattern alike, and a map key with no function, which is
/// matched as written; and a step whose binder's declared sort (`Stmt`) is above the sort of the
/// constructor the subject has there (`A`, an `Atom`), which may be that constructor.
const ANYWHERE_REFUSED_ELSEWHERE: [(&str, &str); 6] = [
    (
        "equation-argument",
        "#[k::equation]\nfn probe_halt(k::term![Probe(StmtSyntax::Halt())]: Term<Int>) -> Term<Int> {\n    1\n}\n",
    ),
    (
        "anywhere-argument",
        "#[k::rule(anywhere, label = \"unwrap\")]\nfn unwrap(k::term![StmtSyntax::Wrap { s: StmtSyntax::Halt() }]: Term<Stmt>) -> Term<Stmt> {\n    StmtSyntax::Done()\n}\n",
    ),
    (
        "matches",
        "#[k::rule(label = \"test\")]\n#[k::requires(k::matches!(s, StmtSyntax::F { n: _ }))]\nfn test(k::term![StmtSyntax::Test { s }]: Term<Stmt>) -> Term<Stmt> {\n    StmtSyntax::Done()\n}\n",
    ),
    (
        "let",
        "#[k::rule(label = \"test\")]\nfn test(k::term![StmtSyntax::Test { s }]: Term<Stmt>) -> Term<Stmt> {\n    {\n        let StmtSyntax::F { n: m } = s;\n        StmtSyntax::Found { n: m }\n    }\n}\n",
    ),
    (
        "supersort-binder",
        "#[k::rule(anywhere, label = \"wrap-a\")]\nfn wrap_a(k::term![StmtSyntax::Wrap { s: AtomSyntax::A() }]: Term<Stmt>) -> Term<Stmt> {\n    StmtSyntax::Done()\n}\n\n#[k::rule(label = \"unwrap\")]\nfn unwrap(x: Term<Stmt>, k::term![StmtSyntax::Wrap { s: x }]: Term<Stmt>) -> Term<Stmt> {\n    x\n}\n",
    ),
    (
        "map-key",
        "#[k::rule(label = \"look\")]\npub fn look(\n    n: Term<Int>,\n    v: Term<Int>,\n    k::cells! { k: k::configuration::KCell(StmtSyntax::Look { n }, tail @ ..), env: k::configuration::Cell(k::map![StmtSyntax::F { n } -> v, ..]), state @ .. }: Machine,\n) -> Machine {\n    k::cells! { k: k::configuration::KCell(StmtSyntax::Found { n: v }, ..tail), ..state }\n}\n",
    ),
];

#[test]
fn a_constructor_an_anywhere_rule_rewrites_where_a_step_matches_a_term_is_refused() {
    let outcomes = outcomes_after(ANYWHERE_PREAMBLE, ANYWHERE_REFUSED_STEPS);
    expect_test::expect![[r#"
        [
            (
                "fn-rule",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Halt` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `halt_anywhere`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `halt_anywhere` writes instead, or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:106:23",
                    ],
                ),
            ),
            (
                "sort-clause",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Halt` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `halt_anywhere`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `halt_anywhere` writes instead, or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:108:11",
                    ],
                ),
            ),
            (
                "readable",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Halt` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `halt_anywhere`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `halt_anywhere` writes instead, or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:108:17",
                    ],
                ),
            ),
            (
                "cells",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Halt` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `halt_anywhere`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `halt_anywhere` writes instead, or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:107:44",
                    ],
                ),
            ),
            (
                "below-constructor",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Halt` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `halt_anywhere`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `halt_anywhere` writes instead, or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:106:42",
                    ],
                ),
            ),
            (
                "context",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `F` stands where a step's pattern matches a term, and some terms this application describes are instances of the subject of the `anywhere` rule `f_zero`, which states that each equals the term it writes and rewrites it wherever it occurs, so a configuration never holds them; a step applies to every configuration equal to one its pattern matches, so by `f_zero`'s equation it would also apply where `f_zero` has rewritten such a term, which a run, matching the evaluated terms, never does: write a constructor or a literal here where `f_zero`'s subject has another, or a binder declared at a sort no term `f_zero`'s subject has there is of, so that no term this application describes is one `f_zero` rewrites (a condition is not read for this), or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:106:21",
                    ],
                ),
            ),
            (
                "overlap",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `F` stands where a step's pattern matches a term, and some terms this application describes are instances of the subject of the `anywhere` rule `f_zero`, which states that each equals the term it writes and rewrites it wherever it occurs, so a configuration never holds them; a step applies to every configuration equal to one its pattern matches, so by `f_zero`'s equation it would also apply where `f_zero` has rewritten such a term, which a run, matching the evaluated terms, never does: write a constructor or a literal here where `f_zero`'s subject has another, or a binder declared at a sort no term `f_zero`'s subject has there is of, so that no term this application describes is one `f_zero` rewrites (a condition is not read for this), or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:106:20",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

#[test]
fn a_constructor_an_anywhere_rule_rewrites_in_an_equation_a_local_pattern_or_a_key_is_refused() {
    let outcomes = outcomes_after(ANYWHERE_PREAMBLE, ANYWHERE_REFUSED_ELSEWHERE);
    expect_test::expect![[r#"
        [
            (
                "equation-argument",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Halt` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `halt_anywhere`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `halt_anywhere` writes instead, or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:106:30",
                    ],
                ),
            ),
            (
                "anywhere-argument",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Halt` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `halt_anywhere`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `halt_anywhere` writes instead, or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:106:42",
                    ],
                ),
            ),
            (
                "matches",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `F` stands in a `let` or `k::matches!` pattern, and some values this application describes are instances of the subject of the `anywhere` rule `f_zero`, which states that each equals the term it writes and rewrites it wherever it occurs, so a computed value is never one of them; the pattern holds of every value equal to one it matches, so by `f_zero`'s equation it holds of what `f_zero` writes there too, which the computed value, matched as it is, never shows: write a constructor or a literal here where `f_zero`'s subject has another, or a binder declared at a sort no term `f_zero`'s subject has there is of, so that no term this application describes is one `f_zero` rewrites (a condition is not read for this), or match a variable here and compare it with a term (`==`)",
                        "--> src/lib.rs:106:30",
                    ],
                ),
            ),
            (
                "let",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `F` stands in a `let` or `k::matches!` pattern, and some values this application describes are instances of the subject of the `anywhere` rule `f_zero`, which states that each equals the term it writes and rewrites it wherever it occurs, so a computed value is never one of them; the pattern holds of every value equal to one it matches, so by `f_zero`'s equation it holds of what `f_zero` writes there too, which the computed value, matched as it is, never shows: write a constructor or a literal here where `f_zero`'s subject has another, or a binder declared at a sort no term `f_zero`'s subject has there is of, so that no term this application describes is one `f_zero` rewrites (a condition is not read for this), or match a variable here and compare it with a term (`==`)",
                        "--> src/lib.rs:108:13",
                    ],
                ),
            ),
            (
                "supersort-binder",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `Wrap` stands where a step's pattern matches a term, and some terms this application describes are instances of the subject of the `anywhere` rule `wrap_a`, which states that each equals the term it writes and rewrites it wherever it occurs, so a configuration never holds them; a step applies to every configuration equal to one its pattern matches, so by `wrap_a`'s equation it would also apply where `wrap_a` has rewritten such a term, which a run, matching the evaluated terms, never does: write a constructor or a literal here where `wrap_a`'s subject has another, or a binder declared at a sort no term `wrap_a`'s subject has there is of, so that no term this application describes is one `wrap_a` rewrites (a condition is not read for this), or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:111:35",
                    ],
                ),
            ),
            (
                "map-key",
                (
                    false,
                    [
                        "error[krs::analysis::function-in-pattern]: the constructor `F` stands where a step's pattern matches a term, and some terms this application describes are instances of the subject of the `anywhere` rule `f_zero`, which states that each equals the term it writes and rewrites it wherever it occurs, so a configuration never holds them; a step applies to every configuration equal to one its pattern matches, so by `f_zero`'s equation it would also apply where `f_zero` has rewritten such a term, which a run, matching the evaluated terms, never does: write a constructor or a literal here where `f_zero`'s subject has another, or a binder declared at a sort no term `f_zero`'s subject has there is of, so that no term this application describes is one `f_zero` rewrites (a condition is not read for this), or match a variable here and relate it to the term in a guard (`requires`)",
                        "--> src/lib.rs:109:116",
                    ],
                ),
            ),
        ]
    "#]].assert_debug_eq(&outcomes);
}

/// Where the application of a constructor an `anywhere` rule rewrites is the meaning, or describes
/// no term the rule rewrites: the anywhere rules' own subjects (the preamble alone), a
/// simplification's and a claim's subject, below a function in a looked-up key, `f(1)` beside
/// `f(0)`, a step at the terms `stutter` gives back, a step whose binder's sort no subject's term
/// is of, and an equation and an anywhere subject that only overlap one, a critical pair
/// (ANYWHERE-IN-PATTERN finding F-1). The native runs at the base binary show the near miss, the
/// fixed point, the sorted step and the computed key running as written.
const ANYWHERE_ADMITTED: [(&str, &str); 9] = [
    ("anywhere-subjects", ""),
    (
        "simplification",
        "#[k::simplification]\nfn probe_halt(k::term![Probe(StmtSyntax::Halt())]: Term<Int>) -> Term<Int> {\n    1\n}\n",
    ),
    (
        "claim",
        "k::claims! {\n    for Machine;\n    use StmtSyntax::*;\n    #[k::claim(all_paths)]\n    halts: { k: [Halt(), ..] } => { k: [Halted(), ..] };\n}\n",
    ),
    (
        "computed-key",
        "#[k::rule(label = \"look\")]\npub fn look(\n    n: Term<Int>,\n    v: Term<Int>,\n    k::cells! { k: k::configuration::KCell(StmtSyntax::Look { n }, tail @ ..), env: k::configuration::Cell(k::map![Id(StmtSyntax::F { n }) -> v, ..]), state @ .. }: Machine,\n) -> Machine {\n    k::cells! { k: k::configuration::KCell(StmtSyntax::Found { n: v }, ..tail), ..state }\n}\n",
    ),
    (
        "near-miss",
        "#[k::rule(label = \"f-one\")]\nfn f_one(k::term![StmtSyntax::F { n: 1 }]: Term<Stmt>) -> Term<Stmt> {\n    StmtSyntax::One()\n}\n",
    ),
    (
        "fixed-point",
        "#[k::rule(label = \"r-step\")]\nfn r_step(k::term![StmtSyntax::R { first: StmtSyntax::Go(), second: y }]: Term<Stmt>) -> Term<Stmt> {\n    y\n}\n",
    ),
    (
        "sorted-binder",
        "#[k::rule(label = \"seq-step\")]\nfn seq_step(\n    a: Term<Atom>,\n    rest: Term<Stmt>,\n    k::term![StmtSyntax::Seq { lhs: a, rhs: rest }]: Term<Stmt>,\n) -> Term<Stmt> {\n    rest\n}\n",
    ),
    (
        "equation-overlap",
        "#[k::equation]\nfn probe_seq(k::term![Probe(StmtSyntax::Seq { lhs: s1, rhs: s2 })]: Term<Int>) -> Term<Int> {\n    k::builtin::int::add(Probe(s1), Probe(s2))\n}\n",
    ),
    (
        "anywhere-overlap",
        "#[k::rule(anywhere, label = \"flatten\")]\nfn flatten(\n    k::term![StmtSyntax::Seq { lhs: StmtSyntax::Seq { lhs: x, rhs: y }, rhs: z }]: Term<Stmt>,\n) -> Term<Stmt> {\n    StmtSyntax::Seq { lhs: x, rhs: StmtSyntax::Seq { lhs: y, rhs: z } }\n}\n",
    ),
];

#[test]
fn a_constructor_an_anywhere_rule_rewrites_is_accepted_where_it_is_the_meaning_or_rewrites_nothing()
{
    let outcomes = outcomes_after(ANYWHERE_PREAMBLE, ANYWHERE_ADMITTED);
    let refused = outcomes
        .iter()
        .filter(|(_, (success, _))| !success)
        .collect::<Vec<_>>();
    assert!(refused.is_empty(), "{refused:#?}");
}
