//! `krs kink` on a definition that declares ends (`#[k::end(finished)]`, `#[k::end(refused)]`):
//! each end of a baseline run where no rule applies has its declared class, a case's expectation
//! may state it, an end in no declared class is a finding of `coverage`, `compare` judges a
//! program the definition refuses at every end by acceptance, an acceptance view compares whether
//! each side accepts each program (and the refusal a `rejected` answer names), and the functions
//! of the ends are no obligation of `coverage`'s families. Also the record (`kink.lock`): it states the
//! definition's assumed totalities in each section it writes, and a change of them makes the
//! section stale.
//!
//! The fixture starts from `#start` and the input `n`: `n <= 0` goes to `halt` (declared
//! `finished` by `halted`), `n = 1` to `trap` (declared `refused` by `trapped`, whose reason is
//! `n`, under a condition `n > 0`), and `n >= 2` to `rest`, which no rule executes and no end
//! declares: a gap.

#![cfg(feature = "kink")]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::{Value, json};

const PACKAGE: &str = "krs-cli-kink-declared-ends";

const LIBRARY: &str = r##"use k::builtin::{Int, KSequence};
use k::{KItem, Term};

k::sorts! {
    Op: KItem;
}

#[k::constructors(sort = Op, result = k::KResult)]
pub enum Step {
    #[k::syntax("#start")]
    Start(),
    #[k::syntax("#halt")]
    Halt(),
    #[k::syntax("#trap")]
    Trap(),
    #[k::syntax("#rest")]
    Rest(),
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub n: Int,
}

impl Machine {
    #[k::init]
    pub fn init(n: Int) -> Self {
        Self {
            k: k::k![Step::Start()],
            n,
        }
    }
}

/// The program asked to stop.
#[k::end(finished)]
pub fn halted(
    k::cells! {
        k: k::configuration::KCell(Step::Halt(), ..),
        ..
    }: Machine,
) {
}

/// A trap is refused, with `n`.
#[k::end(refused)]
#[k::requires(n > 0)]
pub fn trapped(
    n: Term<Int>,
    k::cells! {
        k: k::configuration::KCell(Step::Trap(), ..),
        n: k::configuration::Cell(n),
        ..
    }: Machine,
) -> Term<Int> {
    n
}

/*ASSUMED*/

k::rules! {
    for Machine;
    use Step::*;

    #[k::requires(n <= 0)]
    halt: { k: [Start(), ..], n } => { k: [Halt(), ..] };

    #[k::requires(n > 0 && n < 2)]
    trap: { k: [Start(), ..], n } => { k: [Trap(), ..] };

    #[k::requires(n >= 2)]
    rest: { k: [Start(), ..], n } => { k: [Rest(), ..] };
}
"##;

/// A function total on the author's word, with `REASON` as its reason.
const ASSUMED: &str = r#"
#[k::function(total, internal, assumed = "REASON")]
pub fn Same(x: Term<Int>) -> Term<Int> {
    x
}
"#;

/// The implementations, one script whose argument says how it answers: `final` ends every
/// program on its own with the input `n` in `n`; `rejects` does so for `n <= 0`, rejects `n = 1`
/// naming the definition's refusal (`crate::trapped`, reason 1) with a message, and rejects
/// `n >= 2` with a message alone; `wrong-reason` names the reason 2 for `n = 1`; `misnamed` names
/// the finished end `crate::halted` as its refusal for `n = 1`; `crash` exits 3; `off` ends every
/// program on its own with `n + 1` in `n`; `call` names the reason `Same(1)`, an application of
/// the function [`ASSUMED`] declares, for `n = 1`.
const FAKE: &str = r#"#!/bin/sh
mode=${1:-final}
request=$(cat)
n=$(printf '%s' "$request" | sed -n 's/.*"inputs":{"n":\(-\{0,1\}[0-9]*\)}.*/\1/p')
if [ "$mode" = crash ]; then echo "fake: crashed" >&2; exit 3; fi
if [ "$mode" = off ]; then printf '{"end":"final","readings":[],"cells":{"n":%s}}\n' "$((n + 1))"; exit 0; fi
if [ "$mode" = final ] || [ "$n" -le 0 ]; then
  printf '{"end":"final","readings":[],"cells":{"n":%s}}\n' "$n"; exit 0
fi
case "$mode:$n" in
  rejects:1) printf '{"end":"rejected","readings":[],"message":"trap at %s","refused":{"end":"crate::trapped","reason":1}}\n' "$n";;
  wrong-reason:1) printf '{"end":"rejected","readings":[],"refused":{"end":"crate::trapped","reason":2}}\n';;
  misnamed:1) printf '{"end":"rejected","readings":[],"refused":{"end":"crate::halted"}}\n';;
  call:1) printf '{"end":"rejected","readings":[],"refused":{"end":"crate::trapped","reason":{"$call":{"Same":{"x":1}}}}}\n';;
  *) printf '{"end":"rejected","readings":[],"message":"no rule for %s"}\n' "$n";;
esac
"#;

/// The corpus's implementations ([`FAKE`]): `fake`, compared on its end (required);
/// `accepting`, on acceptance alone; `rejecting`, on acceptance (required) and on its end
/// (reported); `wrong-reason`, `misnamed` and `crash`, on acceptance alone.
const IMPLEMENTATIONS: &str = "[[implementation]]\nname = \"fake\"\ncommand = [\"sh\", \"fake.sh\"]\n\
     given = \"inputs\"\nomits = [\"k\"]\nviews = [{ name = \"whole\", required = true }]\n\n\
     [[implementation]]\nname = \"accepting\"\ncommand = [\"sh\", \"fake.sh\", \"final\"]\n\
     given = \"inputs\"\nomits = [\"k\"]\nviews = [{ name = \"accepts\", kind = \"accepts\", \
     required = true }]\n\n\
     [[implementation]]\nname = \"rejecting\"\n\
     command = [\"sh\", \"fake.sh\", \"rejects\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
     views = [{ name = \"accepts\", kind = \"accepts\", required = true }, { name = \"whole\" }]\n\n\
     [[implementation]]\nname = \"wrong-reason\"\n\
     command = [\"sh\", \"fake.sh\", \"wrong-reason\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
     views = [{ name = \"accepts\", kind = \"accepts\", required = true }]\n\n\
     [[implementation]]\nname = \"misnamed\"\n\
     command = [\"sh\", \"fake.sh\", \"misnamed\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
     views = [{ name = \"accepts\", kind = \"accepts\", required = true }]\n\n\
     [[implementation]]\nname = \"crash\"\n\
     command = [\"sh\", \"fake.sh\", \"crash\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
     views = [{ name = \"accepts\", kind = \"accepts\", required = true }]\n";

/// The package with its corpus, and the fixture target `krs` builds in.
struct Package {
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Package {
    /// The package, with `assumed` as the reason of an assumed totality (none for `None`), and
    /// its corpus `kink` of `cases` (a name and the case document's text).
    fn new(assumed: Option<&str>, cases: &[(&str, &str)]) -> Self {
        Self::with_implementations(cases, IMPLEMENTATIONS, assumed)
    }

    /// The package of [`Self::new`], its corpus declaring `implementations` (`[[implementation]]`
    /// tables, as TOML text).
    fn with_implementations(
        cases: &[(&str, &str)],
        implementations: &str,
        assumed: Option<&str>,
    ) -> Self {
        let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krs")
            .canonicalize()
            .unwrap();
        let package = Self {
            directory: temp_dir(),
            target: shared_fixture_target(),
        };
        package.library(assumed);
        package.write(
            "Cargo.toml",
            &format!(
                "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n[package.metadata.krs]\nk-namespace = \"DECLARED-ENDS\"\n\n[package.metadata.krs.definitions.main]\n\n[workspace]\nresolver = \"3\"\n",
                serde_json::to_string(krs.to_str().unwrap()).unwrap(),
            ),
        );
        package.write(
            "kink/FLOW.toml",
            &format!(
                "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[budget]\ntime_ms = 600000\n\n\
                 [[program]]\ncases = \"cases/*.toml\"\n\n{implementations}"
            ),
        );
        package.write("kink/fake.sh", FAKE);
        for (name, text) in cases {
            package.write(&format!("kink/cases/{name}.toml"), text);
        }
        package
    }

    fn library(&self, assumed: Option<&str>) {
        let assumed = assumed.map_or_else(String::new, |reason| ASSUMED.replace("REASON", reason));
        self.write("src/lib.rs", &LIBRARY.replace("/*ASSUMED*/", &assumed));
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.directory.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn read(&self, relative: &str) -> String {
        fs::read_to_string(self.directory.path().join(relative)).unwrap()
    }

    /// `krs kink VERB ARGUMENTS` on the corpus.
    fn kink(&self, verb: &str, arguments: &[&str]) -> Output {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        process
            .current_dir(self.directory.path())
            .args(["kink", verb])
            .args(arguments)
            .args(["--package", PACKAGE, "--definition", "main"]);
        process.output().unwrap()
    }
}

fn json_of(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "stdout is not JSON ({error}):\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

#[track_caller]
fn assert_status(output: &Output, code: i32) {
    assert_eq!(
        output.status.code(),
        Some(code),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The program row of `id`.
fn program<'d>(document: &'d Value, id: &str) -> &'d Value {
    document["programs"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("no program {id}: {document:#}"))
}

/// The cases of the main test: a finished end, a refused one stated in full, a gap the case does
/// not expect, and one it does.
const CASES: &[(&str, &str)] = &[
    (
        "halt",
        "[inputs]\nn = 0\n\n[expect]\nhalt = \"stuck\"\nclass = \"finished\"\ncompare = [\"n\"]\ncells = { n = 0 }\n",
    ),
    (
        "trap",
        "[inputs]\nn = 1\n\n[expect]\nhalt = \"stuck\"\nclass = \"refused\"\nend = \"crate::trapped\"\nreason = 1\ncompare = [\"n\"]\ncells = { n = 1 }\n",
    ),
    ("rest", "[inputs]\nn = 2\n"),
    (
        "gap",
        "[inputs]\nn = 3\n\n[expect]\nhalt = \"stuck\"\nclass = \"none\"\ncompare = [\"n\"]\ncells = { n = 3 }\n",
    ),
    (
        "wrong",
        "[inputs]\nn = 0\n\n[expect]\nhalt = \"stuck\"\nclass = \"refused\"\ncompare = [\"n\"]\ncells = { n = 0 }\n",
    ),
];

/// `coverage` reads each end's declared class from the definition's own end functions, an
/// expectation that states a class is met by the baseline's ends where they are of that class
/// (and unmet where not), an end in no declared class is a finding unless the case expects it,
/// and the functions of the ends are no obligation, so no flip is derived from them. `compare`
/// judges each program by acceptance where asked ([`assert_acceptance`]).
#[test]
fn declared_classes_are_read_stated_and_compared() {
    let package = Package::new(None, CASES);
    let output = package.kink("coverage", &[]);
    let document = json_of(&output);
    // The gap nobody expects is a finding, and so is the unmet expectation.
    assert_status(&output, 1);

    let halt = program(&document, "cases/halt.toml");
    assert_eq!(halt["ends"][0]["declared"], "finished", "{halt:#}");
    assert_eq!(halt["ends"][0]["declared_by"], "crate::halted", "{halt:#}");
    assert_eq!(halt["expectation"]["verdict"], "holds", "{halt:#}");
    assert_eq!(halt.get("declared_end"), None, "{halt:#}");

    let trap = program(&document, "cases/trap.toml");
    assert_eq!(trap["ends"][0]["declared"], "refused", "{trap:#}");
    assert_eq!(trap["ends"][0]["declared_by"], "crate::trapped", "{trap:#}");
    assert_eq!(trap["ends"][0]["reason"], 1, "{trap:#}");
    assert_eq!(trap["ends"][0]["reason_text"], "1", "{trap:#}");
    assert_eq!(trap["expectation"]["verdict"], "holds", "{trap:#}");
    assert_eq!(trap.get("declared_end"), None, "{trap:#}");

    let rest = program(&document, "cases/rest.toml");
    assert_eq!(rest["ends"][0]["declared"], "none", "{rest:#}");
    assert_eq!(rest["ends"][0].get("declared_by"), None, "{rest:#}");
    assert_eq!(
        rest["declared_end"]["finding"], "undeclared-end",
        "{rest:#}"
    );

    let gap = program(&document, "cases/gap.toml");
    assert_eq!(gap["ends"][0]["declared"], "none", "{gap:#}");
    assert_eq!(gap["expectation"]["verdict"], "holds", "{gap:#}");
    assert_eq!(gap.get("declared_end"), None, "{gap:#}");

    let wrong = program(&document, "cases/wrong.toml");
    assert_eq!(
        wrong["expectation"]["verdict"], "does-not-hold",
        "{wrong:#}"
    );

    // The ends' functions are applied by no step: no obligation, and no flip of their guard.
    let rules = document["families"]["rules"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"));
    let declared = rules
        .iter()
        .filter(|rule| rule["status"] == "declared-end")
        .collect::<Vec<_>>();
    assert!(!declared.is_empty(), "{:#}", document["families"]["rules"]);
    assert!(
        rules
            .iter()
            .filter(|rule| rule["status"] == "unmatched")
            .all(|rule| !rule.to_string().contains("trapped")
                && !rule.to_string().contains("halted")),
        "{:#}",
        document["families"]["rules"]
    );
    let flips = &document["families"]["flips"];
    assert!(
        flips["not_generated"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|flip| flip["reason"] == "declared-end"
                && flip["sentences"].to_string().contains("trapped")),
        "{flips:#}"
    );
    assert!(
        flips["items"]
            .as_array()
            .into_iter()
            .flatten()
            .all(|flip| !flip.to_string().contains("trapped")),
        "{flips:#}"
    );

    assert_acceptance(&package);
}

/// A second refused end at the trap, with `trapped`'s reason `n` (a krs `refused` end returns
/// its reason), declared after `trapped` but before it in the order of item names (`caught` <
/// `trapped`), the order krs declares ends in.
const CAUGHT: &str = r#"
/// A trap is refused here too, with `n`.
#[k::end(refused)]
pub fn caught(
    n: Term<Int>,
    k::cells! {
        k: k::configuration::KCell(Step::Trap(), ..),
        n: k::configuration::Cell(n),
        ..
    }: Machine,
) -> Term<Int> {
    n
}
"#;

/// Where two refused ends hold at one end, each is a refusal of its own (its end and its
/// reason), even where the reasons are one value: the end is `several-ends`, listing every
/// refusal in the definition's order, and names no one end as the one that holds.
#[test]
fn several_refused_ends_that_hold_list_every_refusal() {
    let package = Package::new(None, &[("trap", "[inputs]\nn = 1\n")]);
    package.write("src/lib.rs", &LIBRARY.replace("/*ASSUMED*/", CAUGHT));
    let output = package.kink("coverage", &[]);
    let document = json_of(&output);

    let trap = program(&document, "cases/trap.toml");
    let end = &trap["ends"][0];
    assert_eq!(end["declared"], "several-ends", "{trap:#}");
    assert_eq!(end.get("declared_by"), None, "{trap:#}");
    let refusals = end["declared_ends"]
        .as_array()
        .unwrap_or_else(|| panic!("{trap:#}"));
    assert_eq!(refusals.len(), 2, "{trap:#}");
    assert_eq!(refusals[0]["declared_by"], "crate::caught", "{trap:#}");
    assert_eq!(refusals[0]["reason_text"], "1", "{trap:#}");
    assert_eq!(refusals[1]["declared_by"], "crate::trapped", "{trap:#}");
    assert_eq!(refusals[1]["reason_text"], "1", "{trap:#}");
    // Several refusals of one class contradict nothing: no declared-end finding.
    assert_eq!(trap.get("declared_end"), None, "{trap:#}");
}

/// A third refused end, `idle`, which holds at a rest alone, not at the trap.
const IDLE: &str = r#"
/// A rest is refused, with `n`.
#[k::end(refused)]
pub fn idle(
    n: Term<Int>,
    k::cells! {
        k: k::configuration::KCell(Step::Rest(), ..),
        n: k::configuration::Cell(n),
        ..
    }: Machine,
) -> Term<Int> {
    n
}
"#;

/// An implementation that rejects every program naming `crate::idle`.
const ELSEWHERE: &str = "#!/bin/sh\ncat >/dev/null\nprintf '{\"end\":\"rejected\",\"readings\":[],\"refused\":{\"end\":\"crate::idle\"}}\\n'\n";

/// On acceptance alone: `rejecting` ([`FAKE`]) names `crate::trapped` with reason 1 at `n = 1`,
/// `wrong-reason` names it with reason 2, and `elsewhere` ([`ELSEWHERE`]) names `crate::idle`.
const THREE_REJECTIONS: &str = "[[implementation]]\nname = \"rejecting\"\n\
     command = [\"sh\", \"fake.sh\", \"rejects\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
     views = [{ name = \"accepts\", kind = \"accepts\", required = true }]\n\n\
     [[implementation]]\nname = \"wrong-reason\"\n\
     command = [\"sh\", \"fake.sh\", \"wrong-reason\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
     views = [{ name = \"accepts\", kind = \"accepts\", required = true }]\n\n\
     [[implementation]]\nname = \"elsewhere\"\n\
     command = [\"sh\", \"elsewhere.sh\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
     views = [{ name = \"accepts\", kind = \"accepts\", required = true }]\n";

/// Where two refused ends hold at one end (`crate::caught` and `crate::trapped`, each reason
/// 1), the declared class an expectation and an answer's refusal are compared with is every
/// refusal:
/// - an expectation is checked as `krs run --case` checks it: listing every refusal holds,
///   each entry's reason compared where it states one; naming a single refusal does not, even
///   one of them with its reason, since the end's answer is both; stating the class alone
///   holds;
/// - a rejection that agrees with one of them is not compared (one answer against several
///   refusals is inclusion), and the compare summary counts it (`krs.several_ends`); one naming
///   one of them with another reason, or naming a refused end that does not hold there, is
///   different.
#[test]
fn several_refused_ends_are_compared_as_every_refusal() {
    let expect = |stated: &str| {
        format!(
            "[inputs]\nn = 1\n\n[expect]\nhalt = \"stuck\"\n{stated}compare = [\"n\"]\ncells = {{ n = 1 }}\n"
        )
    };
    let package = Package::with_implementations(
        &[
            (
                "trap",
                &expect(
                    "refusals = [{ end = \"crate::trapped\", reason = 1 }, { end = \"crate::caught\", reason = 1 }]\n",
                ),
            ),
            (
                "partial",
                &expect(
                    "refusals = [{ end = \"crate::trapped\", reason = 1 }, { end = \"crate::caught\" }]\n",
                ),
            ),
            ("one", &expect("end = \"crate::trapped\"\nreason = 1\n")),
            ("other", &expect("end = \"crate::trapped\"\nreason = 2\n")),
            ("class", &expect("class = \"refused\"\n")),
        ],
        THREE_REJECTIONS,
        None,
    );
    package.write(
        "src/lib.rs",
        &LIBRARY.replace("/*ASSUMED*/", &format!("{CAUGHT}{IDLE}")),
    );
    package.write("kink/elsewhere.sh", ELSEWHERE);

    let document = json_of(&package.kink("coverage", &[]));
    for (case, verdict) in [
        ("trap", "holds"),
        ("partial", "holds"),
        ("one", "does-not-hold"),
        ("other", "does-not-hold"),
        ("class", "holds"),
    ] {
        let row = program(&document, &format!("cases/{case}.toml"));
        assert_eq!(row["ends"][0]["declared"], "several-ends", "{row:#}");
        assert_eq!(row["expectation"]["verdict"], verdict, "{case}: {row:#}");
    }

    let document = json_of(&package.kink("compare", &[]));
    let accepts = |implementation: &str| {
        document["rows"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"))
            .iter()
            .find(|row| {
                row["implementation"] == implementation && row["program"] == "cases/trap.toml"
            })
            .and_then(|row| row["views"].as_array())
            .and_then(|views| views.iter().find(|view| view["view"] == "accepts"))
            .unwrap_or_else(|| panic!("no accepts view of {implementation}: {document:#}"))
            .clone()
    };
    let among = accepts("rejecting");
    assert_eq!(among["verdict"], "not-compared", "{among:#}");
    assert_eq!(among["reason"], "several-ends", "{among:#}");
    assert!(
        among["detail"]
            .as_str()
            .is_some_and(|detail| detail
                .contains("`crate::trapped` agrees with one of the several refusals")),
        "{among:#}"
    );
    // The summary counts the views not compared at several ends: `rejecting`'s on each case,
    // every one at the trap, its view required.
    let cases = document["programs"].as_array().map_or(0, Vec::len);
    assert_eq!(cases, 5, "{document:#}");
    assert_eq!(
        document["summary"]["krs"]["several_ends"],
        json!({"not_compared": cases, "required": cases}),
        "{:#}",
        document["summary"]
    );
    let text = String::from_utf8(package.kink("compare", &["--output", "text"]).stdout).unwrap();
    assert!(
        text.contains(&format!(
            "not compared at several ends (one answer against several of the definition's, \
             which compare does not decide): {cases} ({cases} required)"
        )),
        "{text}"
    );
    let wrong = accepts("wrong-reason");
    assert_eq!(wrong["verdict"], "different", "{wrong:#}");
    assert_eq!(wrong["difference"]["at"], "class", "{wrong:#}");
    let elsewhere = accepts("elsewhere");
    assert_eq!(elsewhere["verdict"], "different", "{elsewhere:#}");
    assert_eq!(elsewhere["difference"]["at"], "class", "{elsewhere:#}");
    // The definition's side states every refusal, in the definition's order.
    for different in [&wrong, &elsewhere] {
        let refusals = &different["difference"]["left"]["class"]["refusals"];
        assert_eq!(refusals[0]["end"], "crate::caught", "{different:#}");
        assert_eq!(refusals[1]["end"], "crate::trapped", "{different:#}");
    }
}

/// A gap is no finding where an expectation the flow checks states `class = "none"`, the
/// expectation scoped to the flow's facet (`expect_for.main`) as well as `expect`; one scoped to
/// another facet is not read, so the gap it expects stays a finding.
#[test]
fn a_gap_expected_by_the_flow_s_scoped_expectation_is_no_finding() {
    let gap = |n: i64| {
        format!("halt = \"stuck\"\nclass = \"none\"\ncompare = [\"n\"]\ncells = {{ n = {n} }}\n")
    };
    let scoped = format!("[inputs]\nn = 3\n\n[expect_for.main]\n{}", gap(3));
    let both = format!(
        "[inputs]\nn = 5\n\n[expect]\nhalt = \"stuck\"\ncompare = [\"n\"]\ncells = {{ n = 5 }}\n\n[expect_for.main]\n{}",
        gap(5)
    );
    let foreign = format!("[inputs]\nn = 4\n\n[expect_for.other]\n{}", gap(4));
    let package = Package::new(
        None,
        &[("scoped", &scoped), ("both", &both), ("foreign", &foreign)],
    );
    let output = package.kink("coverage", &[]);
    let document = json_of(&output);
    // The gap only another facet's expectation expects is a finding.
    assert_status(&output, 1);

    let scoped = program(&document, "cases/scoped.toml");
    assert_eq!(scoped["ends"][0]["declared"], "none", "{scoped:#}");
    assert_eq!(scoped["expectation"]["verdict"], "holds", "{scoped:#}");
    assert_eq!(scoped.get("declared_end"), None, "{scoped:#}");

    let both = program(&document, "cases/both.toml");
    assert_eq!(both["expectation"]["verdict"], "holds", "{both:#}");
    assert_eq!(both.get("declared_end"), None, "{both:#}");

    let foreign = program(&document, "cases/foreign.toml");
    assert_eq!(foreign["ends"][0]["declared"], "none", "{foreign:#}");
    assert_eq!(foreign.get("expectation"), None, "{foreign:#}");
    assert_eq!(
        foreign["declared_end"]["finding"], "undeclared-end",
        "{foreign:#}"
    );
}

/// The readings the definition's side of each compared case took: the start's (kk:t439), and
/// kk:t397's and kk:t400's.
const DEFINITION_READINGS: [&str; 3] = [
    "kk:t397-functional-attribute-alone#functional-axiom",
    "kk:t400-ctor-functional#one-value",
    "kk:t439-kompiled-start#initializer-value",
];

/// `compare` on the declared ends' corpus (projections PJ-02):
///
/// - an end view of a program the definition refuses at every end (`trap`) is judged by
///   acceptance: an implementation that ends it differs, one that rejects it is equal;
/// - an acceptance view: the definition accepts `halt` and `wrong` (a declared finished end) and
///   rejects `trap` (refused) and `rest` and `gap` (no declared end holds: a gap); an answer that
///   ends accepts, one that is `rejected` rejects;
/// - a rejection that names the definition's refusal is compared with it on the parts both
///   state, and recorded where it agrees; its message never is;
/// - a refusal that names no declared refused end makes the answer malformed;
/// - a crash is `different` on the acceptance view and keeps its failure (status 1, decided).
fn assert_acceptance(package: &Package) {
    let output = package.kink("compare", &[]);
    let document = json_of(&output);
    // `misnamed`'s malformed answer fails a required view.
    assert_status(&output, 2);
    let row = |implementation: &str, case: &str| {
        document["rows"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"))
            .iter()
            .find(|row| {
                row["implementation"] == implementation
                    && row["program"] == format!("cases/{case}.toml").as_str()
            })
            .unwrap_or_else(|| panic!("no row of {implementation} {case}: {document:#}"))
            .clone()
    };
    let view = |implementation: &str, case: &str, view: &str| {
        row(implementation, case)["views"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["view"] == view)
            .unwrap_or_else(|| panic!("no view {view}: {:#}", row(implementation, case)))
            .clone()
    };
    let accepts = |definition: &str, implementation: &str| {
        serde_json::json!({"format": "kink-accepts/1", "definition": definition,
                           "implementation": implementation,
                           "readings": {"definition": DEFINITION_READINGS, "implementation": []}})
    };

    // The end view of a program the definition refuses at every end: no longer a pass.
    let trap = view("fake", "trap", "whole");
    assert_eq!(trap["verdict"], "different", "{trap:#}");
    assert_eq!(
        trap["difference"],
        accepts("rejects", "accepts"),
        "{trap:#}"
    );
    assert!(trap["distance"].is_null(), "{trap:#}");
    for case in ["halt", "rest", "gap", "wrong"] {
        assert_eq!(view("fake", case, "whole")["verdict"], "equal", "{case}");
    }

    for (case, verdict) in [
        ("halt", "equal"),
        ("trap", "different"),
        ("rest", "different"),
        ("gap", "different"),
        ("wrong", "equal"),
    ] {
        let entry = view("accepting", case, "accepts");
        assert_eq!(entry["verdict"], verdict, "{case}: {entry:#}");
        if verdict == "different" {
            assert_eq!(
                entry["difference"],
                accepts("rejects", "accepts"),
                "{entry:#}"
            );
        }
    }

    for case in ["halt", "trap", "rest", "gap", "wrong"] {
        let entry = view("rejecting", case, "accepts");
        assert_eq!(entry["verdict"], "equal", "{case}: {entry:#}");
    }
    let rejected = row("rejecting", "trap");
    assert_eq!(rejected["answer"]["end"], "rejected", "{rejected:#}");
    assert_eq!(rejected["answer"]["message"], "trap at 1", "{rejected:#}");
    assert_eq!(
        view("rejecting", "trap", "accepts")["refused"],
        serde_json::json!({"end": "crate::trapped", "reason": 1})
    );
    // Its end view: the trap is judged by acceptance, the gap compares words.
    assert_eq!(view("rejecting", "trap", "whole")["verdict"], "equal");
    let gap = view("rejecting", "gap", "whole");
    assert_eq!(gap["difference"]["format"], "kink-end/1", "{gap:#}");
    assert_eq!(gap["difference"]["implementation"], "rejected", "{gap:#}");

    let wrong = view("wrong-reason", "trap", "accepts");
    assert_eq!(wrong["verdict"], "different", "{wrong:#}");
    assert_eq!(wrong["difference"]["at"], "class", "{wrong:#}");
    assert!(wrong.get("refused").is_none_or(Value::is_null), "{wrong:#}");

    let misnamed = row("misnamed", "trap");
    assert_eq!(misnamed["failure"]["kind"], "malformed", "{misnamed:#}");
    assert!(
        misnamed["failure"]["detail"]
            .as_str()
            .unwrap()
            .contains("`refused`"),
        "{misnamed:#}"
    );

    let crash = row("crash", "trap");
    assert_eq!(crash["failure"]["kind"], "exit", "{crash:#}");
    assert_eq!(crash["failure"]["decided"], true, "{crash:#}");
    assert_eq!(
        crash["views"][0]["difference"],
        {
            // A crash gave no answer, so its difference lists no readings.
            let mut crashed = accepts("rejects", "crashed");
            crashed.as_object_mut().unwrap().remove("readings");
            crashed
        },
        "{crash:#}"
    );

    assert_acceptance_record(package);
}

/// Each implementation's exit status alone, and the record of [`assert_acceptance`]'s run: the
/// agreed refusal is recorded, no message, and a crash's acceptance rows.
fn assert_acceptance_record(package: &Package) {
    for (implementation, status) in [
        ("rejecting", 0),
        ("accepting", 1),
        ("wrong-reason", 1),
        ("crash", 1),
        ("misnamed", 2),
    ] {
        let output = package.kink("compare", &["--only", implementation]);
        assert_status(&output, status);
    }

    let record = package.read("kink/kink.lock");
    assert!(
        record.contains(
            "implementation = \"rejecting\"\nprogram = \"cases/trap.toml\"\nview = \
             \"accepts\"\nrequired = true\nverdict = \"equal\"\n\
             refused = '{\"end\":\"crate::trapped\",\"reason\":1}'\n"
        ),
        "{record}"
    );
    assert!(
        !record.contains("trap at 1") && !record.contains("no rule for"),
        "{record}"
    );
    assert!(
        record.contains(
            "implementation = \"crash\"\nprogram = \"cases/trap.toml\"\nview = \"accepts\"\n\
             required = true\nverdict = \"different\"\n"
        ),
        "{record}"
    );
}

/// `krs kink compare` prints the lines of the committed answer records on stderr, as kink-flow's
/// own front end does: under `--locked`, a record missing from `answers` is named with its
/// implementation and program, the answer is read from the cache and written nowhere, and the
/// run exits 1. Without `--locked` the record is written again, and `--locked` then passes with
/// no such line.
#[test]
fn compare_names_a_missing_answer_record() {
    const RECORDED: &str = "[[implementation]]\nname = \"recorded\"\n\
         command = [\"sh\", \"fake.sh\", \"rejects\"]\n\
         given = \"inputs\"\nomits = [\"k\"]\nidentity = { file = \"fake.sh\" }\n\
         answers = \"answers\"\n\
         views = [{ name = \"accepts\", kind = \"accepts\", required = true }]\n";
    let package = Package::with_implementations(&CASES[..2], RECORDED, None);
    let output = package.kink("compare", &[]);
    assert_status(&output, 0);
    let document = json_of(&output);
    let written = document["records"]["written"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .clone();
    assert_eq!(written.len(), 2, "{document:#}");
    let trap = written
        .iter()
        .find(|entry| entry["program"] == "cases/trap.toml")
        .unwrap_or_else(|| panic!("{document:#}"));
    let record = trap["record"].as_str().unwrap().to_owned();
    let bytes = fs::read(package.directory.path().join("kink").join(&record)).unwrap();
    fs::remove_file(package.directory.path().join("kink").join(&record)).unwrap();

    let output = package.kink("compare", &["--locked"]);
    assert_status(&output, 1);
    let document = json_of(&output);
    assert_eq!(
        document["records"]["missing"].as_array().map(Vec::len),
        Some(1),
        "{document:#}"
    );
    assert!(!package.directory.path().join("kink").join(&record).exists());
    let stderr = String::from_utf8_lossy(&output.stderr);
    let lines = stderr
        .lines()
        .filter(|line| line.contains("no record of"))
        .collect::<Vec<_>>();
    assert_eq!(
        lines,
        [format!(
            "krs kink: {record}: no record of recorded's answer to cases/trap.toml (--locked \
             writes none: run compare without it and commit the record)"
        )],
        "{stderr}"
    );

    assert_status(&package.kink("compare", &[]), 0);
    assert_eq!(
        fs::read(package.directory.path().join("kink").join(&record)).unwrap(),
        bytes
    );
    let output = package.kink("compare", &["--locked"]);
    assert_status(&output, 0);
    assert!(
        !String::from_utf8_lossy(&output.stderr).contains("no record of"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// One implementation of the checks' corpus ([`FAKE`] in `mode`), given the inputs, omitting
/// `omits`, with `identity` (so its answers are cached) and the views `views`.
fn subject(name: &str, mode: &str, omits: &str, views: &str) -> String {
    format!(
        "[[implementation]]\nname = \"{name}\"\n\
         command = [\"sh\", \"fake.sh\", \"{mode}\"]\ngiven = \"inputs\"\nomits = {omits}\n\
         identity = {{ file = \"fake.sh\" }}\nviews = [{views}]\n\n"
    )
}

/// The projections the checks compare under: acceptance, and the cell `n` of an end. (A
/// projection without `compare` compares every observable cell, `k` among them, which every
/// implementation here omits.)
const PROJECTIONS: &str = "[[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n\n\
     [[projection]]\nname = \"n\"\ncompare = [\"n\"]\n\n";

/// Views of the acceptance projection and of `n`.
const ACCEPTS: &str = "{ projection = \"accepts\" }";
const N: &str = "{ projection = \"n\" }";

/// A `[[check]]` `name` of `subjects` (as written) under `projection`.
fn check(name: &str, projection: &str, subjects: &str) -> String {
    format!(
        "[[check]]\nname = \"{name}\"\nprojection = \"{projection}\"\nsubjects = {subjects}\n\n"
    )
}

/// The checks' corpus: `first` rejects as the definition does; `same` answers alike; `off` ends
/// every program with `n + 1` in `n`; `reason` names the reason 2 for `n = 1`; each compared with
/// `first` under each projection it has a view of, and the specification, `first` and `off`
/// compared under `n`.
fn checks() -> String {
    let all = format!("{ACCEPTS}, {N}");
    [
        PROJECTIONS.to_owned(),
        subject("first", "rejects", "[\"k\"]", &all),
        subject("same", "rejects", "[\"k\"]", &all),
        subject("off", "off", "[\"k\"]", &all),
        subject("reason", "wrong-reason", "[\"k\"]", ACCEPTS),
        check("same-accepts", "accepts", "[\"first\", \"same\"]"),
        check("same-n", "n", "[\"first\", \"same\"]"),
        check("off-accepts", "accepts", "[\"first\", \"off\"]"),
        check("off-n", "n", "[\"first\", \"off\"]"),
        check("reason-accepts", "accepts", "[\"first\", \"reason\"]"),
        check("legs", "n", "[\"specification\", \"first\", \"off\"]"),
    ]
    .concat()
}

/// The row of the check `name` on `case`.
fn check_row<'d>(document: &'d Value, name: &str, case: &str) -> &'d Value {
    document["checks"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"))
        .iter()
        .find(|row| row["check"] == name && row["program"] == format!("cases/{case}.toml").as_str())
        .unwrap_or_else(|| panic!("no row of {name} on {case}: {document:#}"))
}

/// Each class's subjects of a check row.
fn classes(row: &Value) -> Value {
    row["classes"]
        .as_array()
        .unwrap_or_else(|| panic!("{row:#}"))
        .iter()
        .map(|class| class["subjects"].clone())
        .collect()
}

/// `krs kink compare` compares the answers of a check's subjects with each other under the
/// check's projection, as it compares an answer with the definition: whether each accepts the
/// program, the refusals of two rejections, and under an end projection the cells, read as end
/// documents and compared through the projection. Two implementations that answer alike are one
/// class on every projection; one that ends where the other rejects stands apart on acceptance,
/// and one that ends with another `n` apart at the cell `n` (the first difference
/// `kink-answers/1`, its sides `first` and `second`). Two refusals of one end whose reasons are
/// other values (1 and 2, both data) split. The specification is compared through each
/// implementation's view of the projection. The record keeps each row's classes.
#[test]
fn compare_compares_the_answers_of_a_check() {
    let package = Package::with_implementations(&CASES[..2], &checks(), None);
    let output = package.kink("compare", &[]);
    let document = json_of(&output);

    for case in ["halt", "trap"] {
        for name in ["same-accepts", "same-n"] {
            let row = check_row(&document, name, case);
            assert_eq!(row["verdict"], "holds", "{row:#}");
            assert_eq!(classes(row), json!([["first", "same"]]), "{row:#}");
        }
    }

    let accepts = check_row(&document, "off-accepts", "trap");
    assert_eq!(accepts["verdict"], "does-not-hold", "{accepts:#}");
    assert_eq!(
        accepts["detail"],
        json!({"subjects": ["first", "off"], "difference": {"format": "kink-answers/1",
               "at": "accepts", "first": "rejects", "second": "accepts"}}),
        "{accepts:#}"
    );
    assert_eq!(accepts["status"], 1, "{accepts:#}");
    assert_eq!(
        check_row(&document, "off-accepts", "halt")["verdict"],
        "holds"
    );
    let cell = check_row(&document, "off-n", "halt");
    assert_eq!(cell["verdict"], "does-not-hold", "{cell:#}");
    assert_eq!(cell["status"], 1, "{cell:#}");
    let difference = &cell["detail"]["difference"];
    assert_eq!(
        (
            &difference["format"],
            &difference["at"],
            &difference["cell"],
            &difference["path"]
        ),
        (
            &json!("kink-answers/1"),
            &json!("cell"),
            &json!("n"),
            &json!("n")
        ),
        "{cell:#}"
    );
    assert_eq!(difference["first"]["document"], 0, "{cell:#}");
    assert_eq!(difference["second"]["document"], 1, "{cell:#}");

    let refused = check_row(&document, "reason-accepts", "trap");
    assert_eq!(refused["verdict"], "does-not-hold", "{refused:#}");
    assert_eq!(
        refused["detail"]["difference"],
        json!({"format": "kink-answers/1", "at": "refused",
               "first": {"end": "crate::trapped", "reason": 1},
               "second": {"end": "crate::trapped", "reason": 2}}),
        "{refused:#}"
    );
    assert_eq!(
        check_row(&document, "reason-accepts", "halt")["verdict"],
        "holds"
    );

    // The specification against each leg is that leg's view of `n`: on `halt` an end, on `trap`
    // a refusal compared with the definition's.
    for case in ["halt", "trap"] {
        let legs = check_row(&document, "legs", case);
        assert_eq!(
            classes(legs),
            json!([["specification", "first"], ["off"]]),
            "{legs:#}"
        );
        assert_eq!(legs["specification_apart"], false, "{legs:#}");
    }

    assert_status(&output, 1);
    let record = package.read("kink/kink.lock");
    assert!(
        record.contains(
            "[[compare.check]]\ncheck = \"off-n\"\nprogram = \"cases/halt.toml\"\n\
             required = true\nverdict = \"does-not-hold\"\nclasses = [[\"first\"], [\"off\"]]\n"
        ),
        "{record}"
    );
}

/// A check compares each subject through its projection, so a subject that omits a cell the
/// projection compares (`silent`, omitting `n`) would compare nothing of it there: the manifest is
/// refused, naming the subject and the cell.
#[test]
fn a_check_refuses_a_subject_that_omits_a_cell_its_projection_compares() {
    let implementations = [
        PROJECTIONS.to_owned(),
        subject("first", "rejects", "[\"k\"]", N),
        subject("silent", "rejects", "[\"k\", \"n\"]", N),
        check("quiet", "n", "[\"first\", \"silent\"]"),
    ]
    .concat();
    let package = Package::with_implementations(&CASES[..1], &implementations, None);
    let output = package.kink("compare", &[]);
    assert_status(&output, 2);
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        said.contains(
            "check[0].subjects[1]: `silent` omits `n`, which the projection `n` compares"
        ),
        "{said}"
    );
}

/// A reason that applies a function (`$call`) states a computation, whose value another
/// spelling may state: where the two reasons of a check's refusals are other terms and one of
/// them applies a function, the row is `inconclusive` (`undecided`, status 3 for a required
/// check), never a split.
#[test]
fn a_check_whose_reason_applies_a_function_is_undecided() {
    let implementations = [
        PROJECTIONS.to_owned(),
        subject("first", "rejects", "[\"k\"]", ACCEPTS),
        subject("call", "call", "[\"k\"]", ACCEPTS),
        check("called", "accepts", "[\"first\", \"call\"]"),
    ]
    .concat();
    let package =
        Package::with_implementations(&CASES[1..2], &implementations, Some("the identity"));
    let output = package.kink("compare", &[]);
    let document = json_of(&output);
    let undecided = check_row(&document, "called", "trap");
    assert_eq!(undecided["verdict"], "inconclusive", "{undecided:#}");
    assert_eq!(undecided["reason"], "undecided", "{undecided:#}");
    assert_eq!(undecided["status"], 3, "{undecided:#}");
    assert!(
        undecided["detail"]
            .as_str()
            .is_some_and(|detail| detail.contains("applies a function")),
        "{undecided:#}"
    );
}

/// Every file under `dir` with its bytes, by its path relative to `dir`.
fn files_under(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut found = BTreeMap::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(at) = pending.pop() {
        for entry in fs::read_dir(&at).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else {
                let bytes = fs::read(&path).unwrap();
                found.insert(path.strip_prefix(dir).unwrap().to_path_buf(), bytes);
            }
        }
    }
    found
}

/// `krs kink admit FILE --compare` on a flow with implementations: each is run on the admitted
/// candidate as `compare` runs it on a program, and the candidate's `compare` has their rows and
/// the checks' rows. A `different` verdict and a check's `does-not-hold` are the answer asked of
/// the candidate, so the command exits 0. Nothing is written but the implementations' answers
/// in the cache (`.kink-flow/implementation-answers/`): no case file, no record.
#[test]
fn admit_compares_a_candidate_and_writes_only_the_answers() {
    let views = format!("{ACCEPTS}, {N}");
    let implementations = [
        PROJECTIONS.to_owned(),
        subject("first", "rejects", "[\"k\"]", &views),
        subject("off", "off", "[\"k\"]", &views),
        check("off-n", "n", "[\"first\", \"off\"]"),
    ]
    .concat();
    let package = Package::with_implementations(&CASES[..2], &implementations, None);
    // Every file a command keeps fresh (`definition.k`, the record) is written before.
    assert_status(&package.kink("compare", &[]), 1);
    package.write("kink/cand/found.toml", "[inputs]\nn = -5\n");
    let before = files_under(package.directory.path());

    let output = package.kink("admit", &["kink/cand/found.toml", "--compare"]);
    assert_status(&output, 0);
    let document = json_of(&output);
    let candidate = &document["candidates"][0];
    assert_eq!(candidate["outcome"], "accepted", "{candidate:#}");
    let compare = &candidate["compare"];
    let row = compare["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{candidate:#}"))
        .iter()
        .find(|row| row["implementation"] == "off")
        .unwrap_or_else(|| panic!("{candidate:#}"));
    let whole = row["views"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["view"] == "n")
        .unwrap_or_else(|| panic!("{row:#}"));
    assert_eq!(whole["verdict"], "different", "{row:#}");
    let disagreed = compare["checks"]
        .as_array()
        .unwrap_or_else(|| panic!("{candidate:#}"))
        .iter()
        .find(|row| row["check"] == "off-n")
        .unwrap_or_else(|| panic!("{candidate:#}"));
    assert_eq!(disagreed["verdict"], "does-not-hold", "{disagreed:#}");

    let after = files_under(package.directory.path());
    assert!(
        before.keys().all(|path| after.contains_key(path)),
        "removed: {:?}",
        before
            .keys()
            .filter(|path| !after.contains_key(*path))
            .collect::<Vec<_>>()
    );
    let written = after
        .iter()
        .filter(|(path, bytes)| before.get(*path) != Some(*bytes))
        .map(|(path, _)| path)
        .collect::<Vec<_>>();
    assert!(!written.is_empty());
    assert!(
        written
            .iter()
            .all(|path| path.starts_with("kink/.kink-flow/implementation-answers")),
        "{written:?}"
    );
}

/// The record states only reachable assumed totalities in each section it writes (excluding
/// unreachable ones like an uncalled `Same`), and a change of a reachable assumed totality makes
/// the section stale under `--locked`, naming the line only; a definition with no reachable
/// assumed totality writes no such table.
#[test]
fn the_record_states_the_assumed_totalities() {
    let cases: &[(&str, &str)] = &[("halt", "[inputs]\nn = 0\n")];
    let package = Package::new(None, cases);
    assert_status(&package.kink("coverage", &[]), 0);
    let without = package.read("kink/kink.lock");
    assert!(!without.contains("assumed_totals"), "{without}");

    // Unreachable `Same` is excluded from `kink.lock` and editing its reason does not churn it.
    package.library(Some("dead reason"));
    assert_status(&package.kink("coverage", &[]), 0);
    let with_dead = package.read("kink/kink.lock");
    assert!(
        !with_dead.contains("assumed_totals") && !with_dead.contains("dead reason"),
        "{with_dead}"
    );
    package.library(Some("dead reason edited"));
    assert_status(&package.kink("coverage", &["--locked"]), 0);
    assert_eq!(package.read("kink/kink.lock"), with_dead);

    // Making `Same` reachable writes `[coverage.assumed_totals]` to `kink.lock`.
    let with_reachable = |reason: &str| {
        let source = LIBRARY
            .replace("/*ASSUMED*/", &ASSUMED.replace("REASON", reason))
            .replace(
                "halt: { k: [Start(), ..], n } => { k: [Halt(), ..] };",
                "halt: { k: [Start(), ..], n } => { k: [Halt(), ..], n: Same(0) };",
            );
        package.write("src/lib.rs", &source);
    };
    with_reachable("the first reason");
    let output = package.kink("coverage", &[]);
    assert_status(&output, 0);
    let written = package.read("kink/kink.lock");
    assert!(
        written.contains("[coverage.assumed_totals]") && written.contains("= \"the first reason\""),
        "{written}"
    );
    assert_status(&package.kink("coverage", &["--locked"]), 0);

    with_reachable("another reason");
    let output = package.kink("coverage", &["--locked"]);
    assert_status(&output, 1);
    let document = json_of(&output);
    assert_eq!(
        document["lock"]["status"], "stale",
        "{:#}",
        document["lock"]
    );
    assert_eq!(
        document["lock"]["difference"]["kind"], "assumed_totals",
        "{:#}",
        document["lock"]
    );
    // Lock JSON and `krs kink` stderr notes name the line only (not the reason).
    let stderr = String::from_utf8_lossy(&output.stderr);
    let shown = format!(
        "{}\n{}",
        document["lock"],
        stderr
            .lines()
            .filter(|line| line.starts_with("krs kink"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        !shown.contains("the first reason") && !shown.contains("another reason"),
        "{shown}"
    );
    // The lock is still the one written, until a command without --locked rewrites it.
    assert_eq!(package.read("kink/kink.lock"), written);
}

/// `run` judges an `accepts` projection by the declared ends (projections PJ-11): a mutation
/// is killed under it where the mutant and the baseline differ in whether they accept the
/// program, each end classed by the baseline definition's own end functions. `trap-halts` sends
/// `n = 1` to `halt` (finished) where the definition traps it (refused): killed under `accepts`
/// by `trap`. `trap-rests` sends it to `rest`, which no end declares (a gap): the search kills it
/// (the computation differs), yet both sides reject the program, so it survives under `accepts`.
/// Neither changes `n`, so both survive under `n`. A second run reads every program from the
/// stores and gives the same, and so does `--full`.
#[test]
fn run_judges_acceptance_by_the_declared_ends() {
    let package = Package::new(None, &[("halt", "[inputs]\nn = 0\n")]);
    package.write(
        "accepts/FLOW.toml",
        &format!(
            "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[budget]\n\
             time_ms = 600000\n\n[[program]]\ncases = \"cases/*.toml\"\n\n[[projection]]\nname = \
             \"accepts\"\nkind = \"accepts\"\n\n[[projection]]\nname = \"n\"\ncompare = [\"n\"]\n"
        ),
    );
    package.write("accepts/cases/halt.toml", "[inputs]\nn = 0\n");
    package.write("accepts/cases/trap.toml", "[inputs]\nn = 1\n");
    let mutation = |id: &str, into: &str| {
        format!(
            "[[mutation]]\nid = \"{id}\"\nmisunderstanding = \"a trap is {into}\"\n\n  \
             [[mutation.edit]]\n  rule = \"trap\"\n  find = \"=> # trap\"\n  replace = \
             \"=> # {into}\"\n\n"
        )
    };
    package.write(
        "accepts/mutations/trap.toml",
        &format!(
            "{}{}",
            mutation("trap-halts", "halt"),
            mutation("trap-rests", "rest")
        ),
    );
    let run = |schedule: &[&str]| {
        let mut arguments = vec!["--corpus", "accepts"];
        arguments.extend_from_slice(schedule);
        json_of(&package.kink("run", &arguments))
    };
    let expected = json!({
        "trap/trap-halts": [
            {"name": "accepts", "status": "killed", "killer": "cases/trap.toml", "reason": null},
            {"name": "n", "status": "survived", "killer": null, "reason": null},
        ],
        "trap/trap-rests": [
            {"name": "accepts", "status": "survived", "killer": null, "reason": null},
            {"name": "n", "status": "survived", "killer": null, "reason": null},
        ],
    });
    for document in [run(&[]), run(&[]), run(&["--full"])] {
        let rows = document["mutations"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"));
        assert_eq!(rows.len(), 2, "{document:#}");
        for row in rows {
            let id = row["id"].as_str().unwrap();
            assert_eq!(row["status"], "killed", "{row:#}");
            assert_eq!(row["projections"], expected[id], "{row:#}");
        }
    }
}

/// Foldiboy round 2, R2-1: an `accepts` projection is decided past the search's first decided
/// difference. The point channel `steps` records `<k>` after `trap` (and `halt`), so both
/// mutations of the trap differ there first: `trap-halts` leaves `#halt` where the baseline
/// leaves `#trap`, `trap-rests` `#rest`. The search kills both at that difference. An `accepts`
/// projection reads the ends alone, so it empties the program's stop set and the mutant's request
/// goes on to its end: `trap-halts` ends at `halt` with `n = 1` (finished) where the definition
/// traps it (refused), killed under `accepts` by `trap`; `trap-rests` ends at the gap `rest`, and
/// both sides reject the program, so it survives under `accepts`. `n`, an `end` projection that
/// reads no channel, sees `n` unchanged: both survive. Before the request went on past the first
/// difference, each was `unknown` under both projections. A second run reads every program from
/// the stores and gives the same.
#[test]
fn run_judges_acceptance_past_the_first_difference() {
    let package = Package::new(None, &[("halt", "[inputs]\nn = 0\n")]);
    package.write(
        "past/FLOW.toml",
        &format!(
            "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[budget]\n\
             time_ms = 600000\n\n[[program]]\ncases = \"cases/*.toml\"\n\n\
             [[observe.point]]\nname = \"steps\"\nafter = [\"crate::halt\", \"crate::trap\"]\n\
             cells = [\"k\"]\nstutter = \"count\"\n\n\
             [[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n\n\
             [[projection]]\nname = \"n\"\ncompare = [\"n\"]\n"
        ),
    );
    package.write("past/cases/halt.toml", "[inputs]\nn = 0\n");
    package.write("past/cases/trap.toml", "[inputs]\nn = 1\n");
    let mutation = |id: &str, into: &str| {
        format!(
            "[[mutation]]\nid = \"{id}\"\nmisunderstanding = \"a trap is {into}\"\n\n  \
             [[mutation.edit]]\n  rule = \"trap\"\n  find = \"=> # trap\"\n  replace = \
             \"=> # {into}\"\n\n"
        )
    };
    package.write(
        "past/mutations/trap.toml",
        &format!(
            "{}{}",
            mutation("trap-halts", "halt"),
            mutation("trap-rests", "rest")
        ),
    );
    let expected = json!({
        "trap/trap-halts": [
            {"name": "accepts", "status": "killed", "killer": "cases/trap.toml", "reason": null},
            {"name": "n", "status": "survived", "killer": null, "reason": null},
        ],
        "trap/trap-rests": [
            {"name": "accepts", "status": "survived", "killer": null, "reason": null},
            {"name": "n", "status": "survived", "killer": null, "reason": null},
        ],
    });
    for round in 0..2 {
        let document = json_of(&package.kink("run", &["--corpus", "past"]));
        let rows = document["mutations"]
            .as_array()
            .unwrap_or_else(|| panic!("{document:#}"));
        assert_eq!(rows.len(), 2, "{document:#}");
        for row in rows {
            let id = row["id"].as_str().unwrap();
            assert_eq!(row["status"], "killed", "{row:#}");
            assert_eq!(row["killer"], "cases/trap.toml", "{row:#}");
            assert_eq!(row["projections"], expected[id], "{row:#}");
            if round == 1 {
                assert!(
                    row["executed"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(|entry| entry["cached"] == true),
                    "{row:#}"
                );
            }
        }
    }
}

/// Under `[stop]` an end some path reached at the stop is accepted, a fact no slot of the search
/// compares (projections PJ-11): the corpus stops before `halt`'s step, so the definition accepts
/// `n = 0` at `#start`. `halt-narrowed` keeps `halt` from applying at `n = 0`, so the mutant is
/// stuck at the same configuration, where no declared end holds (a gap): every slot agrees and
/// the search lets it survive, yet it rejects the program the definition accepts, so `accepts`
/// kills it, by `halt`. The same from the stores, and the lock it writes is confirmed by a
/// `--locked` run.
#[test]
fn run_judges_acceptance_at_the_stop_where_no_slot_differs() {
    let package = Package::new(None, &[("halt", "[inputs]\nn = 0\n")]);
    package.write(
        "stopped/FLOW.toml",
        &format!(
            "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[budget]\n\
             time_ms = 600000\n\n[stop]\nbefore = [\"crate::halt\"]\ncount = 1\n\n[[program]]\n\
             cases = \"cases/*.toml\"\n\n[[projection]]\nname = \"accepts\"\nkind = \"accepts\"\n"
        ),
    );
    package.write("stopped/cases/halt.toml", "[inputs]\nn = 0\n");
    package.write("stopped/cases/trap.toml", "[inputs]\nn = 1\n");
    package.write(
        "stopped/mutations/halt.toml",
        "[[mutation]]\nid = \"halt-narrowed\"\nmisunderstanding = \"only a negative n halts\"\n\n  \
         [[mutation.edit]]\n  rule = \"halt\"\n  find = \"<=Int 0\"\n  replace = \"<Int 0\"\n",
    );
    let run = |arguments: &[&str]| {
        let mut all = vec!["--corpus", "stopped"];
        all.extend_from_slice(arguments);
        json_of(&package.kink("run", &all))
    };
    for document in [run(&[]), run(&[])] {
        let row = &document["mutations"][0];
        assert_eq!(row["status"], "survived", "{document:#}");
        assert_eq!(
            row["projections"],
            json!([{"name": "accepts", "status": "killed", "killer": "cases/halt.toml",
                    "reason": null}]),
            "{row:#}"
        );
    }
    let locked = run(&["--locked"]);
    assert_eq!(
        locked["lock"]["status"], "unchanged",
        "{:#}",
        locked["lock"]
    );
}

/// An implementation that declares no trace view, and whose answers state `metrics` and no
/// `observations`: `n <= 0` ends (`final`, its `n`), `n = 1` is rejected naming the definition's
/// refusal (`crate::trapped`, reason 1); it appends each request to `requests.log`.
const METERED: &str = r#"#!/bin/sh
request=$(cat)
printf '%s\n' "$request" >> requests.log
n=$(printf '%s' "$request" | sed -n 's/.*"inputs":{"n":\(-\{0,1\}[0-9]*\)}.*/\1/p')
if [ "$n" -le 0 ]; then
  printf '{"end":"final","readings":[],"cells":{"n":%s},"metrics":{"steps":1}}\n' "$n"
else
  printf '{"end":"rejected","readings":[],"refused":{"end":"crate::trapped","reason":1},"metrics":{"steps":2}}\n'
fi
"#;

/// Reply W5 (6b): a `kink-implementation/6` request carries `observe` only for a trace view, so an
/// implementation that declares none is never asked for a trace, even in a flow that declares
/// `[observe]`, and its answers, which state no `observations`, are read and compared under its
/// end, acceptance and metric views. A request names no program.
#[test]
fn an_answer_with_no_trace_view_states_no_observations() {
    let package = Package::new(None, &[("halt", "[inputs]\nn = 0\n")]);
    package.write(
        "metered/FLOW.toml",
        &format!(
            "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[budget]\n\
             time_ms = 600000\n\n[[program]]\ncases = \"cases/*.toml\"\n\n\
             [[observe.point]]\nname = \"starts\"\nbefore = [\"crate::halt\", \"crate::trap\"]\n\
             stutter = \"count\"\ncells = [\"n\"]\n\n\
             [[projection]]\nname = \"default\"\n\n\
             [[projection]]\nname = \"steps\"\nkind = \"metric\"\nmetric = \"steps\"\n\
             direction = \"lower\"\n\n\
             [[implementation]]\nname = \"metered\"\n\
             command = [\"sh\", \"metered.sh\"]\ngiven = \"inputs\"\nomits = [\"k\"]\n\
             views = [{{ name = \"whole\", required = true }}, {{ name = \"accepts\", kind = \
             \"accepts\", required = true }}, {{ projection = \"steps\" }}]\n"
        ),
    );
    package.write("metered/metered.sh", METERED);
    package.write("metered/cases/halt.toml", "[inputs]\nn = 0\n");
    package.write("metered/cases/trap.toml", "[inputs]\nn = 1\n");
    let output = package.kink("compare", &["--corpus", "metered"]);
    let document = json_of(&output);
    let requests = package.read("metered/requests.log");
    let requests = requests
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(requests.len(), 2, "{requests:#?}");
    for request in &requests {
        assert_eq!(request["protocol"], "kink-implementation/6", "{request:#}");
        assert_eq!(request.get("observe"), None, "{request:#}");
        assert_eq!(request.get("program"), None, "{request:#}");
    }
    let rows = document["rows"]
        .as_array()
        .unwrap_or_else(|| panic!("{document:#}"));
    assert_eq!(rows.len(), 2, "{document:#}");
    for row in rows {
        assert_eq!(row["failure"], Value::Null, "{row:#}");
        let verdicts = row["views"]
            .as_array()
            .unwrap_or_else(|| panic!("{row:#}"))
            .iter()
            .map(|entry| {
                (
                    entry["view"].as_str().unwrap().to_owned(),
                    entry["verdict"].as_str().unwrap().to_owned(),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>();
        let expected = [
            ("accepts".to_owned(), "equal".to_owned()),
            ("steps".to_owned(), "pending".to_owned()),
            ("whole".to_owned(), "equal".to_owned()),
        ];
        assert_eq!(verdicts, expected.into_iter().collect(), "{row:#}");
    }
    // No required view disagrees and no answer failed (the metric view, pending, is required by
    // none).
    assert_status(&output, 0);
}

/// Decoupling declared ends from `[[projection]] compare`: when a spec's `#[k::end(finished)]` and
/// `#[k::end(refused)]` inspect `<k>` and `<n>`, a corpus with only a single projection
/// `compare = ["n"]` and a native implementation omitting `k` classifies finished and refused ends
/// (including typed refusal reasons) without needing a dummy projection that compares `k` — both
/// on a cold run and on a cached re-run. By contrast, an explicitly `#[k::cell(unobservable)]`
/// cell inspected by a declared end still leaves that end `undecided`.
#[test]
fn compare_classifies_declared_ends_when_projection_omits_control_cell() {
    let package = Package::new(None, &[("halt", "[inputs]\nn = 0\n")]);
    package.write(
        "narrow/FLOW.toml",
        &format!(
            "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[budget]\n\
             time_ms = 600000\n\n[[program]]\ncases = \"cases/*.toml\"\n\n\
             [[projection]]\nname = \"result\"\ncompare = [\"n\"]\n\n\
             [[implementation]]\nname = \"rejecting\"\ncommand = [\"sh\", \"fake.sh\", \"rejects\"]\n\
             given = \"inputs\"\nomits = [\"k\"]\n\
             views = [{{ projection = \"result\", required = true }}]\n\n\
             [[implementation]]\nname = \"wrong-reason\"\ncommand = [\"sh\", \"fake.sh\", \"wrong-reason\"]\n\
             given = \"inputs\"\nomits = [\"k\"]\n\
             views = [{{ projection = \"result\" }}]\n"
        ),
    );
    package.write("narrow/fake.sh", FAKE);
    package.write(
        "narrow/cases/halt.toml",
        "[inputs]\nn = 0\n\n[expect]\nhalt = \"stuck\"\nclass = \"finished\"\ncompare = [\"n\"]\ncells = { n = 0 }\n",
    );
    package.write(
        "narrow/cases/trap.toml",
        "[inputs]\nn = 1\n\n[expect]\nhalt = \"stuck\"\nclass = \"refused\"\nend = \"crate::trapped\"\nreason = 1\ncompare = [\"n\"]\ncells = { n = 1 }\n",
    );
    // Run `compare` and `coverage` twice: first cold (live baseline), second warm (cached
    // `observable_ends` record).
    for _ in 0..2 {
        let output = package.kink("compare", &["--corpus", "narrow"]);
        assert_status(&output, 0);
        let document = json_of(&output);
        let row = |implementation: &str, case: &str| {
            document["rows"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| {
                    row["implementation"] == implementation
                        && row["program"] == format!("cases/{case}.toml")
                })
                .unwrap_or_else(|| panic!("no row for {implementation} on {case}: {document:#}"))
        };
        assert_eq!(row("rejecting", "halt")["views"][0]["verdict"], "equal");
        assert_eq!(row("rejecting", "trap")["views"][0]["verdict"], "equal");
        assert_eq!(
            row("wrong-reason", "trap")["views"][0]["verdict"],
            "different"
        );

        let covered = json_of(&package.kink("coverage", &["--corpus", "narrow"]));
        let halt = program(&covered, "cases/halt.toml");
        assert_eq!(halt["ends"][0]["declared"], "finished", "{halt:#}");
        assert_eq!(halt["ends"][0]["declared_by"], "crate::halted", "{halt:#}");
        assert_eq!(halt["expectation"]["verdict"], "holds", "{halt:#}");
        assert_eq!(halt.get("declared_end"), None, "{halt:#}");

        let trap = program(&covered, "cases/trap.toml");
        assert_eq!(trap["ends"][0]["declared"], "refused", "{trap:#}");
        assert_eq!(trap["ends"][0]["declared_by"], "crate::trapped", "{trap:#}");
        assert_eq!(trap["ends"][0]["reason"], json!(1), "{trap:#}");
        assert_eq!(trap["expectation"]["verdict"], "holds", "{trap:#}");
        assert_eq!(trap.get("declared_end"), None, "{trap:#}");
    }

    // Explicitly marking `<n>` unobservable leaves `trapped` (which inspects `n`) undecided.
    let unobs_lib = LIBRARY.replace(
        "    #[k::cell]\n    pub n: Int,",
        "    #[k::cell(unobservable)]\n    pub n: Int,",
    );
    package.write("src/lib.rs", &unobs_lib);
    package.write(
        "unobs/FLOW.toml",
        &format!(
            "[spec]\nkrs = {{ package = \"{PACKAGE}\", definition = \"main\" }}\n\n[budget]\n\
             time_ms = 600000\n\n[[program]]\ncases = \"cases/*.toml\"\n\n\
             [[projection]]\nname = \"k\"\ncompare = [\"k\"]\n"
        ),
    );
    package.write("unobs/cases/trap.toml", "[inputs]\nn = 1\n");
    let output = package.kink("coverage", &["--corpus", "unobs"]);
    let document = json_of(&output);
    let trap = program(&document, "cases/trap.toml");
    assert_eq!(trap["ends"][0]["declared"], "undecided", "{trap:#}");
    assert_eq!(
        trap["declared_end"]["finding"], "end-undecided",
        "{trap:#}"
    );
    let detail = trap["ends"][0]["declared_detail"].as_str().unwrap();
    assert!(detail.contains("unobservable"), "{detail}");
}

/// `kink coverage` surfaces reachable `assumed` and `underspecified` functions (with Rust item,
/// `file`, `line`, and `reason`) in both JSON (`assumptions`) and `--output text`, excludes
/// unreachable ones, keeps `--output verdicts` free of them, and leaves `kink.lock` compatible.
#[test]
fn coverage_reports_reachable_assumptions_and_excludes_unreachable() {
    let cases: &[(&str, &str)] = &[("halt", "[inputs]\nn = 0\n")];
    let package = Package::new(None, cases);
    let extra = r#"
#[k::function(total, internal, assumed = "reachable assumed check")]
pub fn ReachableAssumed(x: Term<Int>) -> Term<Int> {
    10 / x
}

#[k::function(total, internal, assumed = "dead assumed check")]
pub fn DeadAssumed(x: Term<Int>) -> Term<Int> {
    10 / x
}

#[k::function(total, internal, underspecified = "reachable underspec check")]
pub fn ReachableUnderspec(x: Term<Int>) -> Term<Int>;

k::equations! {
    for ReachableUnderspec;
    #[k::requires(x > 0)]
    ru_pos: x => x;
}

#[k::function(total, internal, underspecified = "dead underspec check")]
pub fn DeadUnderspec(x: Term<Int>) -> Term<Int>;

k::equations! {
    for DeadUnderspec;
    #[k::requires(x > 0)]
    du_pos: x => x;
}
"#;
    let source = LIBRARY
        .replace("/*ASSUMED*/", extra)
        .replace(
            "halt: { k: [Start(), ..], n } => { k: [Halt(), ..] };",
            "halt: { k: [Start(), ..], n } => { k: [Halt(), ..], n: ReachableAssumed(1) + ReachableUnderspec(1) };",
        );
    package.write("src/lib.rs", &source);

    let json_output = package.kink("coverage", &["--tier", "1"]);
    assert_status(&json_output, 0);
    let doc = json_of(&json_output);
    let assumptions = &doc["assumptions"];
    assert_eq!(assumptions["counts"]["assumed_totals"], 1, "{assumptions:#}");
    assert_eq!(assumptions["counts"]["underspecified"], 1, "{assumptions:#}");
    let assumed = assumptions["assumed_totals"].as_array().unwrap();
    assert_eq!(assumed.len(), 1, "{assumed:#?}");
    assert_eq!(assumed[0]["item"], "crate::ReachableAssumed");
    assert_eq!(assumed[0]["package"], PACKAGE);
    assert_eq!(assumed[0]["label"], "reachableAssumed");
    assert_eq!(assumed[0]["reason"], "reachable assumed check");
    assert_eq!(assumed[0]["file"], "src/lib.rs");
    assert!(assumed[0]["line"].as_u64().is_some(), "{:#}", assumed[0]);
    let underspec = assumptions["underspecified"].as_array().unwrap();
    assert_eq!(underspec.len(), 1, "{underspec:#?}");
    assert_eq!(underspec[0]["item"], "crate::ReachableUnderspec");
    assert_eq!(underspec[0]["package"], PACKAGE);
    assert_eq!(underspec[0]["label"], "reachableUnderspec");
    assert_eq!(underspec[0]["reason"], "reachable underspec check");
    assert_eq!(underspec[0]["file"], "src/lib.rs");
    assert!(underspec[0]["line"].as_u64().is_some(), "{:#}", underspec[0]);
    let json_text = String::from_utf8_lossy(&json_output.stdout);
    assert!(
        !json_text.contains("dead assumed check") && !json_text.contains("dead underspec check"),
        "{json_text}"
    );

    let text_output = package.kink("coverage", &["--tier", "1", "--output", "text"]);
    assert_status(&text_output, 0);
    let text_stdout = String::from_utf8_lossy(&text_output.stdout);
    assert!(
        text_stdout.contains("assumed totals (1):")
            && text_stdout.contains("crate::ReachableAssumed (src/lib.rs:")
            && text_stdout.contains("reachable assumed check"),
        "{text_stdout}"
    );
    assert!(
        text_stdout.contains("underspecified functions (1):")
            && text_stdout.contains("crate::ReachableUnderspec (src/lib.rs:")
            && text_stdout.contains("reachable underspec check"),
        "{text_stdout}"
    );
    assert!(
        !text_stdout.contains("DeadAssumed") && !text_stdout.contains("DeadUnderspec"),
        "{text_stdout}"
    );

    // `--output verdicts` stays deterministic and omits assumptions.
    let verdicts_output = package.kink("coverage", &["--tier", "1", "--output", "verdicts"]);
    assert_status(&verdicts_output, 0);
    let verdicts_stdout = String::from_utf8_lossy(&verdicts_output.stdout);
    assert!(
        !verdicts_stdout.contains("reachable assumed check")
            && !verdicts_stdout.contains("reachable underspec check"),
        "{verdicts_stdout}"
    );

    assert_coverage_lock_persists_reachable_assumptions(&package, &source);
}

fn assert_coverage_lock_persists_reachable_assumptions(package: &Package, source: &str) {
    // Full `coverage` writes reachable `[coverage.assumed_totals]` AND
    // `[coverage.underspecified]` (excluding unreachable functions) to `kink.lock` and passes
    // `--locked`.
    assert_status(&package.kink("coverage", &[]), 0);
    let lock = package.read("kink/kink.lock");
    assert!(
        lock.contains("[coverage.assumed_totals]")
            && lock.contains("\"reachableAssumed\" = \"reachable assumed check\"")
            && lock.contains("[coverage.underspecified]")
            && lock.contains("\"reachableUnderspec\" = \"reachable underspec check\"")
            && !lock.contains("deadAssumed")
            && !lock.contains("dead assumed check")
            && !lock.contains("deadUnderspec")
            && !lock.contains("dead underspec check"),
        "{lock}"
    );
    assert!(
        lock.find("[coverage.assumed_totals]") < lock.find("[coverage.underspecified]"),
        "{lock}"
    );
    assert_status(&package.kink("coverage", &["--locked"]), 0);

    // Changing only unreachable functions does not churn `kink.lock`.
    let dead_edited = source
        .replace("dead assumed check", "dead assumed edited")
        .replace("dead underspec check", "dead underspec edited");
    package.write("src/lib.rs", &dead_edited);
    assert_status(&package.kink("coverage", &["--locked"]), 0);
    assert_eq!(package.read("kink/kink.lock"), lock);

    // Changing a reachable `underspecified` reason makes `--locked` fail with
    // `difference.kind == "underspecified"`.
    let underspec_edited =
        dead_edited.replace("reachable underspec check", "reachable underspec updated");
    package.write("src/lib.rs", &underspec_edited);
    let stale_underspec = package.kink("coverage", &["--locked"]);
    assert_status(&stale_underspec, 1);
    let stale_doc = json_of(&stale_underspec);
    assert_eq!(stale_doc["lock"]["status"], "stale", "{:#}", stale_doc["lock"]);
    assert_eq!(
        stale_doc["lock"]["difference"]["kind"], "underspecified",
        "{:#}",
        stale_doc["lock"]
    );
}

/// `krs kink coverage --deny-assumed` fails (exit 1) when a reachable `assumed` function exists,
/// leaves `kink.lock` unchanged, and exits 0 when no reachable `assumed` function exists (even if
/// reachable `underspecified` or unreachable `assumed` functions exist).
#[test]
fn coverage_deny_assumed_gate_enforces_only_reachable_assumed() {
    let cases: &[(&str, &str)] = &[("halt", "[inputs]\nn = 0\n")];
    let package = Package::new(None, cases);
    let extra = r#"
#[k::function(total, internal, assumed = "reachable assumed gate")]
pub fn ReachableAssumed(x: Term<Int>) -> Term<Int> {
    10 / x
}

#[k::function(total, internal, assumed = "dead assumed gate")]
pub fn DeadAssumed(x: Term<Int>) -> Term<Int> {
    10 / x
}

#[k::function(total, internal, underspecified = "reachable underspec gate")]
pub fn ReachableUnderspec(x: Term<Int>) -> Term<Int>;

k::equations! {
    for ReachableUnderspec;
    #[k::requires(x > 0)]
    ru_pos: x => x;
}
"#;
    let with_assumed = LIBRARY
        .replace("/*ASSUMED*/", extra)
        .replace(
            "halt: { k: [Start(), ..], n } => { k: [Halt(), ..] };",
            "halt: { k: [Start(), ..], n } => { k: [Halt(), ..], n: ReachableAssumed(1) + ReachableUnderspec(1) };",
        );
    package.write("src/lib.rs", &with_assumed);

    // Baseline write without `--deny-assumed` succeeds and populates `kink.lock`.
    assert_status(&package.kink("coverage", &[]), 0);
    let lock_before = package.read("kink/kink.lock");

    // With `--deny-assumed`, JSON exits 1 with `assumptions.denied = true`, stderr lists the
    // reachable assumed totality, and `kink.lock` stays byte-identical.
    let denied_json = package.kink("coverage", &["--deny-assumed"]);
    assert_status(&denied_json, 1);
    let doc = json_of(&denied_json);
    assert_eq!(doc["assumptions"]["denied"], true, "{:#}", doc["assumptions"]);
    let stderr = String::from_utf8_lossy(&denied_json.stderr);
    assert!(
        stderr.contains("--deny-assumed")
            && stderr.contains("crate::ReachableAssumed")
            && !stderr.contains("DeadAssumed")
            && !stderr.contains("ReachableUnderspec"),
        "{stderr}"
    );
    assert_eq!(package.read("kink/kink.lock"), lock_before);

    // `--locked --deny-assumed` also exits 1 on a clean lock when a reachable assumed totality exists.
    let denied_locked = package.kink("coverage", &["--locked", "--deny-assumed"]);
    assert_status(&denied_locked, 1);
    let denied_locked_doc = json_of(&denied_locked);
    assert_eq!(denied_locked_doc["lock"]["status"], "unchanged");
    assert_eq!(denied_locked_doc["assumptions"]["denied"], true);
    assert_eq!(package.read("kink/kink.lock"), lock_before);

    // `--deny-assumed --output text` also exits 1 and renders the finding clearly.
    let denied_text = package.kink("coverage", &["--tier", "1", "--deny-assumed", "--output", "text"]);
    assert_status(&denied_text, 1);
    let stdout = String::from_utf8_lossy(&denied_text.stdout);
    assert!(
        stdout.contains("finding: --deny-assumed rejected 1 reachable assumed totality"),
        "{stdout}"
    );

    // Remove the call to `ReachableAssumed` so only `ReachableUnderspec` + unreachable `DeadAssumed`
    // remain: `--deny-assumed` must exit 0.
    let underspec_only = LIBRARY
        .replace("/*ASSUMED*/", extra)
        .replace(
            "halt: { k: [Start(), ..], n } => { k: [Halt(), ..] };",
            "halt: { k: [Start(), ..], n } => { k: [Halt(), ..], n: ReachableUnderspec(1) };",
        );
    package.write("src/lib.rs", &underspec_only);
    let allowed = package.kink("coverage", &["--deny-assumed"]);
    assert_status(&allowed, 0);
    let allowed_doc = json_of(&allowed);
    assert!(
        allowed_doc["assumptions"].get("denied").is_none(),
        "{:#}",
        allowed_doc["assumptions"]
    );
    assert_eq!(allowed_doc["assumptions"]["counts"]["assumed_totals"], 0);
    assert_eq!(allowed_doc["assumptions"]["counts"]["underspecified"], 1);
    assert_status(&package.kink("coverage", &["--locked", "--deny-assumed"]), 0);
}
