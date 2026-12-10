//! A user list prints in its program spelling: its elements with its separator, and the empty
//! list as no text, which is how a program writes it and how the grammar reads it back. K's
//! spelling of the terminator (`.Ints`) is rule syntax, which no program grammar reads, so where
//! no text writes an empty list (a `NeList`'s, one beside another list's text, or a list's one
//! element, whose text would be the enclosing list's empty one too) the print falls back to it and
//! says so.
//!
//! One package declares a list per shape the grammar tests use: `Ints` (`,`), the `NeList`
//! `Alts` (`|`), `Gaps` (no separator) and `Rows`, a list of `Ints` (`;`), each at an argument
//! of a call form, beside one at the end of a production (`tail`) and two side by side (`two`),
//! and the recursive alias `nest`, whose clauses write the list. Each program is printed by
//! `krs parse --output program` (the program grammar's text) and by `krs run` (a configuration
//! value's); rules build the terms no text writes. Every command runs with
//! `KRS_CHECK_PRINTS=1` ([`krs_test_support::CHECK_PRINTS`]), so each print that claims to be
//! the term is read back as it.

use std::fs;
use std::path::{Path, PathBuf};

use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};

const LIBRARY: &str = r#"use k::builtin::{Int, KSequence};
use k::{KResult, Term};

k::sorts! {
    Stmt: KResult;
}

/// `1, 2, 3`.
#[k::syntax_list(separator = ",")]
pub enum Ints {
    Cons { head: Int, tail: Ints },
    Nil(),
}

/// `1 | 2`, never empty.
#[k::syntax_list(separator = "|", non_empty)]
pub enum Alts {
    Cons { head: Int, tail: Alts },
    Nil(),
}

/// `1 2 3`, juxtaposed.
#[k::syntax_list(separator = "")]
pub enum Gaps {
    Cons { head: Int, tail: Gaps },
    Nil(),
}

/// `1, 2; 3`: a list of lists.
#[k::syntax_list(separator = ";")]
pub enum Rows {
    Cons { head: Ints, tail: Rows },
    Nil(),
}

#[k::constructors(sort = Stmt, result = KResult)]
#[rustfmt::skip]
pub enum Program {
    #[k::syntax("ints({items})")] IntsStmt { items: Ints },
    #[k::syntax("alts({items})")] AltsStmt { items: Alts },
    #[k::syntax("gaps({items})")] GapsStmt { items: Gaps },
    #[k::syntax("rows({items})")] RowsStmt { items: Rows },
    #[k::syntax("tail {items}")] Tail { items: Ints },
    #[k::syntax("two {a} {b}")] Two { a: Ints, b: Ints },
    #[k::syntax("make({n})")] Make { n: Int },
    #[k::syntax("nil")] NilV(),
    #[k::syntax("pair({head}, {tail})")] Pair { head: Int, tail: Stmt },
    #[k::syntax("nest({items})")] #[k::alias(recursive)] Nest { items: Ints },
}

#[k::alias]
fn nest_nil(k::term![Program::Nest(Ints::Nil())]: Term<Stmt>) -> Term<Stmt> {
    Program::NilV()
}

#[k::alias]
fn nest_cons(k::term![Program::Nest(Ints::Cons(i, is))]: Term<Stmt>) -> Term<Stmt> {
    Program::Pair(i, Program::Nest(is))
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub items: Ints,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Stmt) -> Self {
        Self { k: k::k![pgm], items: Ints::Cons(1, Ints::Nil()) }
    }
}

k::rules! {
    for Stmt;
    use Program::*;

    one_empty_row: Make(1) => RowsStmt(Rows::Cons(Ints::Nil(), Rows::Nil()));
    no_alts: Make(2) => AltsStmt(Alts::Nil());
    beside: Make(3) => Two(Ints::Nil(), Ints::Cons(1, Ints::Nil()));
    no_rows: Make(5) => RowsStmt(Rows::Nil());
    pairs: Make(6) => Pair(1, Pair(2, NilV()));
}

k::rules! {
    for Machine;
    use Program::*;

    empty_cell: { k: [Make(4), ..], items: _ } => { k: [..], items: Ints::Nil() };
}
"#;

/// Each program, and how both commands print it: the list in its program spelling, which reads
/// back.
const PROGRAMS: [(&str, &str); 20] = [
    ("ints()", "ints()"),
    ("ints(7)", "ints(7)"),
    ("ints(1, 2, 3)", "ints(1 , 2 , 3)"),
    ("alts(4)", "alts(4)"),
    ("alts(1 | 2 | 3)", "alts(1 | 2 | 3)"),
    ("gaps()", "gaps()"),
    ("gaps(7)", "gaps(7)"),
    ("gaps(1 2 3)", "gaps(1  2  3)"),
    ("rows(1)", "rows(1)"),
    ("rows(1, 2; 3)", "rows(1 , 2 ; 3)"),
    ("rows(; 1)", "rows( ; 1)"),
    ("rows(1;)", "rows(1 ; )"),
    ("rows(;)", "rows( ; )"),
    // The empty list at the end of the text is no text after the production's space.
    ("tail", "tail "),
    ("tail 1, 2", "tail 1 , 2"),
    ("two 1 2", "two 1 2"),
    // The alias clauses write the list: `nest(..)` prints back through them.
    ("nest(1, 2)", "nest(1 , 2)"),
    ("nest()", "nest()"),
    ("nil", "nest()"),
    ("pair(1, nil)", "nest(1)"),
];

/// Each term a rule builds, as `krs run` prints it, and the sort of the empty list no text
/// writes where it stands, if any.
const BUILT: [(&str, &str, Option<&str>); 5] = [
    // The one element of a list: no text, which would read as the empty `Rows`.
    ("make(1)", "rows(.Ints)", Some("Ints")),
    // A `NeList` has no empty text.
    ("make(2)", "alts(.Alts)", Some("Alts")),
    // Beside another list's text, which the empty text cannot be told from.
    ("make(3)", "two .Ints 1", Some("Ints")),
    // `Rows` reads no text as `[]` and as `[[]]`, since its elements can be no text.
    ("make(5)", "rows(.Rows)", Some("Rows")),
    ("make(6)", "nest(1 , 2)", None),
];

fn krs_path() -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    serde_json::to_string(krs.to_str().unwrap()).unwrap()
}

/// A package of `library` with the K namespace `namespace`.
fn package(root: &Path, library: &str, namespace: &str) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), library).unwrap();
    let manifest = root.join("Cargo.toml");
    fs::write(
        &manifest,
        format!(
            "[package]\nname = \"lists\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"{namespace}\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
            krs_path(),
        ),
    )
    .unwrap();
    manifest
}

/// `krs <command>` on the package's `main` definition, with `input` as FILE and the options
/// `extra`: whether it passed, its stdout and its stderr.
fn krs(
    target: &Path,
    manifest: &Path,
    command: &str,
    input: Option<&Path>,
    extra: &[&str],
) -> (bool, String, String) {
    let mut process = krs_command!();
    fixture_build_env(&mut process, target);
    process
        .args([command, "--manifest-path"])
        .arg(manifest)
        .args(["--package", "lists", "--definition", "main"]);
    if command == "parse" {
        process.args(["--output", "program"]);
    }
    process.args(extra);
    if let Some(input) = input {
        process.arg(input);
    }
    let output = process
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

/// The `warning:` lines of `stderr`.
fn warnings(stderr: &str) -> Vec<&str> {
    stderr
        .lines()
        .filter(|line| line.starts_with("warning:"))
        .collect()
}

/// The warning for an empty list of sort `sort` that no text writes where it stands.
fn empty_list(sort: &str) -> String {
    format!(
        "warning: an empty list of sort `{sort}` stands where no text writes it: a program writes an empty list, and the end of a list after its last element, as no text, which does not read back as the term there (beside other text, where the text has another reading, or before text that would continue the list), and writes no empty `NeList`; printed as its terminator, which neither a program nor a configuration value reads"
    )
}

/// The `<k>` cell's content in `state`, a printed configuration.
fn computation(state: &str) -> &str {
    state
        .lines()
        .map(str::trim)
        .find(|line| line.ends_with("~> .K"))
        .unwrap_or_else(|| panic!("{state}"))
}

/// Each list shape a program writes prints in its program spelling, read back by both commands;
/// a term a rule built that holds an empty list where no text writes it prints K's terminator
/// there and says so, its other parts still read back; an empty list that stands alone in a
/// cell prints as no text and reads back.
#[test]
fn a_user_list_prints_in_its_program_spelling() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(
        &temporary.path().join("lists"),
        LIBRARY,
        "ORG-KRS-USER-LIST-PRINTS",
    );
    let (checked, _, stderr) = krs(target.path(), &manifest, "check", None, &[]);
    assert!(checked, "{stderr}");
    let program = temporary.path().join("program.txt");
    for (written, printed) in PROGRAMS {
        fs::write(&program, format!("{written}\n")).unwrap();
        let (parsed, parse_out, parse_err) =
            krs(target.path(), &manifest, "parse", Some(&program), &[]);
        assert!(parsed, "{written}: {parse_err}");
        assert_eq!(
            (
                parse_out.strip_suffix('\n').unwrap_or(&parse_out),
                warnings(&parse_err)
            ),
            (printed, vec![]),
            "{written}"
        );
        let (ran, state, run_err) = krs(target.path(), &manifest, "run", Some(&program), &[]);
        assert!(ran, "{written}: {state}{run_err}");
        assert_eq!(
            (computation(&state), warnings(&run_err)),
            (format!("{printed} ~> .K").as_str(), vec![]),
            "{written}"
        );
    }
    for (written, printed, unwritten) in BUILT {
        fs::write(&program, format!("{written}\n")).unwrap();
        let (ran, state, stderr) = krs(target.path(), &manifest, "run", Some(&program), &[]);
        assert!(ran, "{written}: {state}{stderr}");
        let expected = unwritten.map(empty_list).into_iter().collect::<Vec<_>>();
        assert_eq!(
            (computation(&state), warnings(&stderr)),
            (
                format!("{printed} ~> .K").as_str(),
                expected.iter().map(String::as_str).collect::<Vec<_>>()
            ),
            "{written}"
        );
    }
    fs::write(&program, "make(4)\n").unwrap();
    let (ran, state, stderr) = krs(target.path(), &manifest, "run", Some(&program), &[]);
    assert!(ran, "{state}{stderr}");
    let items = state
        .split("<items>")
        .nth(1)
        .and_then(|rest| rest.split("</items>").next())
        .unwrap_or_else(|| panic!("{state}"));
    assert_eq!((items.trim(), warnings(&stderr)), ("", vec![]), "{state}");
}

/// K's `Vals` idiom: the strict list `Exps` and its value list `Vals`, a subsort of it in the
/// same overload family.
const STRICT: &str = r#"use k::KResult;
use k::Term;
use k::builtin::{Id, Int, KSequence, int};

k::sorts! {
    Exp;
    Val: Exp + KResult;
    impl Val for Int;
    impl Exps for Vals;
    impl KResult for Vals;
}

#[k::syntax_list(separator = ",", result = KResult)]
pub enum Exps {
    #[k::seqstrict]
    Cons { head: Exp, tail: Exps },
    Nil(),
}

#[k::syntax_list(separator = ",")]
pub enum Vals {
    Cons { head: Val, tail: Vals },
    Nil(),
}

#[k::constructors(sort = Exp, result = KResult)]
#[k::precedence((Tick, Call))]
#[rustfmt::skip]
pub enum Syntax {
    #[k::syntax("tick")] Tick(),
    #[k::syntax("{callee}({args})")] #[k::strict(args)]
    Call { callee: Id, args: Exps },
}

#[k::function(partial, sort = Int, syntax = "count({values}, {acc})")]
pub struct Count {
    pub values: Term<Vals>,
    pub acc: Term<Int>,
}

#[k::equation]
fn count_done(acc: Term<Int>, k::term![Count(Vals::Nil(), acc)]: Term<Int>) -> Term<Int> {
    acc
}

#[k::equation]
fn count_more(
    value: Term<Val>,
    rest: Term<Vals>,
    acc: Term<Int>,
    k::term![Count(Vals::Cons(value, rest), acc)]: Term<Int>,
) -> Term<Int> {
    Count(rest, int::add(acc, 1))
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub counter: Int,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self { k: k::k![pgm], counter: 1 }
    }
}

k::rules! {
    for Machine;
    use Syntax::*;

    tick: { k: [Tick(), ..], counter: c } => { k: [c, ..], counter: int::add(c, 1) };
}

k::rules! {
    for Exp;
    use Syntax::*;

    call: Call { callee: _, args } => crate::Count(args, 0) where args: Vals;
}
"#;

/// Every state a strict list's evaluation passes through reads back. Evaluating an argument
/// list leaves an `Exps` whose evaluated tail is a `Vals` (`expsCons(tick, inj(valsCons(2,
/// valsNil)))`), which the list's program spelling, `tick , 2`, writes only as an `Exps`
/// throughout: the definition's overload axioms equate the two, so the print is the state, and
/// its last element is the one before the injected `Vals` terminator.
///
/// Ignored (OVLTAIL, 2026-12-11): the backend marks both of the text's overload families,
/// `{expsCons, valsCons}` and `{expsNil, valsNil}`, not clean
/// (`SymbolAttributes::overload_family_clean`). So the first step, which separates the call's
/// argument by kk:t407's overload-equal reading, stops indeterminate after 0 steps
/// (overload-uncovered-arguments). That is a refusal, not a wrong answer: with both families
/// forced clean (a local probe at `f(tick, 2)`), the run reaches `tick , 2 ~> ...` at depth 1, as
/// asserted below, and steps on at depth 3. That the families are clean in fact is expected, not
/// shown. About a hundred sentences each make them unclean on their own, so no single
/// refinement clears it:
/// - Bool, Int, List, Map and Set reach K by the hooked symbols counted one way (`_==K_`,
///   `_>Int_`, `_inList_`, the `size` functions), and K reaches every member below `KItem`
///   through `kseq`. Every equation at those sorts counts;
/// - KSEQ's `append` is not a use head. Its two equations are apart (`dotk` against
///   `kseq(K, KS)`) only by kk:t396's constructors-unless-equated reading; the text appears to
///   write no such apartness. Where `dotk = kseq(k0, ks0)`, the two give
///   `T = kseq(k0, append(ks0, T))` at every `T`, which collapses `KItem`. So each of the two
///   equations counts at K: `append(dotk, TAIL) = TAIL` by its bare variable `TAIL`, its left
///   side and its premise `X0 \in dotk()`, and the recursive equation by its sides and its
///   premise `X0 \in kseq(K, KS)`;
/// - the `isS` and `project:S` equations (premises read, `\dv` right sides), the collections'
///   unit and assoc laws, this text's `count` equations (premise memberships `X0 \in valsNil()`
///   and `X0 \in valsCons(..)`), and the rewrite rules (`tick`, `call` and the strictness
///   heating and cooling rules), each read as a pair with `\top`.
///
/// The sound criterion for the identity shape `h(args) = X`, where `X` is bound by the
/// constructor patterns of `args`, is a paper argument with no control run: its right side is a
/// use where `h` is a use head (OVLCLEAN-7: the equations clash by written apartness, one
/// instance per argument), and `h`'s reach includes every family at or below `X`'s sort. A
/// chain `h(dotk, p(one())) = c()` beside `h(dotk, T) = T` breaks the clash and stays unclean,
/// as do c4955 (`g(Y) = c()`, a member's side) and c4956 (`d()`'s two equations do not clash).
/// `append` needs three things on top of that:
/// - its clash must rest on kk:t396, recorded as a reading the clean verdict rests on, the way
///   `overload_family_clean_rests` records kk:t397 and kk:t400;
/// - its identity equation's `TAIL` must be exempt with the reach above;
/// - its premises must be exempt: `premise_exempt_heads` drops a head one of whose equations
///   names it twice, as the recursive equation does.
///
/// The parity work picks this up once each cause above has its refinement.
#[test]
#[ignore = "OVLTAIL: overload families unclean by over-caution (hooked symbols reach K; append's clash rests on kk:t396 and its premises count; isS/project/count premises; collection laws; rewrite rules); indeterminate where forced-clean gives the asserted value; see doc comment"]
fn a_strict_lists_evaluated_tail_prints_and_reads_back_through_its_overloads() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(
        &temporary.path().join("strict"),
        STRICT,
        "ORG-KRS-USER-LIST-OVERLOADS",
    );
    let program = temporary.path().join("program.txt");
    let mut heads = Vec::new();
    for written in ["f(tick, 2)", "g(f(tick, 2), tick)", "g(tick, f(), tick)"] {
        fs::write(&program, format!("{written}\n")).unwrap();
        for depth in 0..12 {
            let depth = depth.to_string();
            let (ran, state, stderr) = krs(
                target.path(),
                &manifest,
                "run",
                Some(&program),
                &["--depth", &depth],
            );
            assert!(ran, "{written} at depth {depth}: {state}{stderr}");
            assert_eq!(warnings(&stderr), Vec::<&str>::new(), "{written}");
            heads.push(format!("{written} {depth}: {}", computation(&state)));
        }
    }
    let heads = heads.join("\n");
    assert!(heads.contains("f(tick, 2) 1: tick , 2 ~> "), "{heads}");
    assert!(
        heads.contains("g(f(tick, 2), tick) 1: f(tick , 2) , tick ~> "),
        "{heads}"
    );
    assert!(
        heads.contains("g(tick, f(), tick) 1: tick , f() , tick ~> "),
        "{heads}"
    );
}

/// The shapes where no text, or a list's end without its terminator, reads back as another term
/// too: `f()` is also a production of its own (`CallNone`); a list of `W`, a production that
/// writes only its `Ints`, reads no text as `[]` and as `[[]]`; `juxt 1 2 3` splits two
/// juxtaposed lists either way; `Seq` holds two unrelated lists, each read from no text; a map's
/// value is a `KItem`, which every list is. Beside them, the shapes that read back: two empty
/// `W`s between their separator, a `NeList` whose one element is an empty list, a cell whose
/// production the program grammar lacks (a `Map` field), read with the main module's grammar.
const SHAPES: &str = r#"use k::builtin::{Int, KSequence, Map};
use k::KResult;

k::sorts! {
    Stmt: KResult;
    W: KResult;
    Seq;
    Frame: KResult;
    impl Seq for Ints;
    impl Seq for Gaps;
}

#[k::syntax_list(separator = ",")]
pub enum Ints {
    Cons { head: Int, tail: Ints },
    Nil(),
}

#[k::syntax_list(separator = "")]
pub enum Gaps {
    Cons { head: Int, tail: Gaps },
    Nil(),
}

#[k::syntax_list(separator = ";", non_empty)]
pub enum Bands {
    Cons { head: Ints, tail: Bands },
    Nil(),
}

#[k::constructors(sort = W, result = KResult)]
#[rustfmt::skip]
pub enum Wrapper {
    #[k::syntax("{items}")] Wrap { items: Ints },
}

#[k::syntax_list(separator = ";")]
pub enum Ws {
    Cons { head: W, tail: Ws },
    Nil(),
}

#[k::constructors(sort = Frame, result = KResult)]
#[rustfmt::skip]
pub enum Frames {
    #[k::syntax("frame({items}, {env})")] Framed { items: Ints, env: Map },
}

#[k::constructors(sort = Stmt, result = KResult)]
#[rustfmt::skip]
pub enum Program {
    #[k::syntax("f({args})")] Call { args: Ints },
    #[k::syntax("f()")] CallNone(),
    #[k::syntax("ws({items})")] WsStmt { items: Ws },
    #[k::syntax("juxt {a} {b}")] Juxt { a: Gaps, b: Gaps },
    #[k::syntax("seq({s})")] SeqStmt { s: Seq },
    #[k::syntax("bands({items})")] BandsStmt { items: Bands },
    #[k::syntax("make({n})")] Make { n: Int },
    #[k::syntax("done")] Done(),
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub frame: Frame,
    #[k::cell]
    pub m: Map,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Stmt) -> Self {
        Self {
            k: k::k![pgm],
            frame: Frames::Framed(Ints::Cons(1, Ints::Nil()), k::map![]),
            m: k::map![],
        }
    }
}

k::rules! {
    for Stmt;
    use Program::*;

    alternative: Make(1) => Call(Ints::Nil());
    wrapped_one: Make(2) => WsStmt(Ws::Cons(Wrapper::Wrap(Ints::Nil()), Ws::Nil()));
    wrapped_two: Make(3) => WsStmt(Ws::Cons(Wrapper::Wrap(Ints::Nil()), Ws::Cons(Wrapper::Wrap(Ints::Nil()), Ws::Nil())));
    juxtaposed: Make(4) => Juxt(Gaps::Cons(1, Gaps::Nil()), Gaps::Cons(2, Gaps::Cons(3, Gaps::Nil())));
    two_lists: Make(5) => SeqStmt(Ints::Nil());
    one_band: Make(6) => BandsStmt(Bands::Cons(Ints::Nil(), Bands::Nil()));
}

k::rules! {
    for Machine;
    use Program::*;

    main_grammar: { k: [Make(7), ..], frame: _ } => { k: [Done(), ..], frame: Frames::Framed(Ints::Nil(), k::map![]) };
    collection: { k: [Make(8), ..], m: _ } => { k: [Done(), ..], m: k::map![1 -> Ints::Nil()] };
}
"#;

/// Each term a rule builds, as `krs run` prints the cell it is in (spaces collapsed), and the
/// sort of the empty list no text writes where it stands, if any; every other print reads back
/// (`KRS_CHECK_PRINTS`).
const SHAPED: [(&str, &str, &str, Option<&str>); 9] = [
    // `f()` is `CallNone`'s text too.
    ("make(1)", "k", "f(.Ints) ~> .K", Some("Ints")),
    // No text in `ws(..)` reads as `[]` and as `[wrap([])]`.
    ("make(2)", "k", "ws(.Ints) ~> .K", Some("Ints")),
    ("make(3)", "k", "ws( ; ) ~> .K", None),
    // `1 2 3` splits either way; the second list ends at the end of the text.
    ("make(4)", "k", "juxt 1 .Gaps 2 3 ~> .K", Some("Gaps")),
    // `Seq` reads no text as `Ints`'s terminator and as `Gaps`'s.
    ("make(5)", "k", "seq(.Ints) ~> .K", Some("Ints")),
    // A `NeList` reads no text only as its one empty element.
    ("make(6)", "k", "bands() ~> .K", None),
    // After the separator, a `Map` is no element: the list ends there. The cell holds a `Map`
    // field, which only the main module's grammar writes.
    ("make(6)", "frame", "frame(1, .Map)", None),
    ("make(7)", "frame", "frame(, .Map)", None),
    // A map's value is a `KItem`.
    ("make(8)", "m", "1 |-> .Ints", Some("Ints")),
];

/// The content of the cell `cell` in `state`, a printed configuration, its spaces collapsed.
fn cell_text(state: &str, cell: &str) -> String {
    let content = state
        .split(&format!("<{cell}>"))
        .nth(1)
        .and_then(|rest| rest.split(&format!("</{cell}>")).next())
        .unwrap_or_else(|| panic!("{state}"));
    content.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// An empty list prints as no text only where no other reading of that text competes, and a
/// list's last element stands alone only where nothing after it continues the list; elsewhere
/// the print keeps K's terminator and says so, its other parts reading back.
#[test]
fn an_empty_list_prints_as_no_text_only_where_no_other_reading_competes() {
    let target = shared_fixture_target();
    let temporary = temp_dir();
    let manifest = package(
        &temporary.path().join("shapes"),
        SHAPES,
        "ORG-KRS-USER-LIST-SHAPES",
    );
    let program = temporary.path().join("program.txt");
    for (written, cell, printed, unwritten) in SHAPED {
        fs::write(&program, format!("{written}\n")).unwrap();
        let (ran, state, stderr) = krs(target.path(), &manifest, "run", Some(&program), &[]);
        assert!(ran, "{written}: {state}{stderr}");
        let expected = unwritten.map(empty_list).into_iter().collect::<Vec<_>>();
        assert_eq!(
            (cell_text(&state, cell), warnings(&stderr)),
            (
                printed.to_owned(),
                expected.iter().map(String::as_str).collect::<Vec<_>>()
            ),
            "{written}"
        );
    }
}
