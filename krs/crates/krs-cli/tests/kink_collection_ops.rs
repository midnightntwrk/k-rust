//! End-to-end regression tests for order-independent `Map`/`Set` operations and canonical ordered
//! projection in pure K 7.1.337 (zero custom hooks):
//! 1. Order-independent universal checks (`map![k -> _, ..]` and `set![x, ..]` + `[owise]`),
//! 2. Order-independent `Map -> Map` and `Map -> Set` filter/transform over `Map<String, _>`,
//!    `Map<Int, _>`, and arbitrary ADT-keyed `Map<SymKey, _>` (commuting AC self-pairs +
//!    complementary Stage-2 cross-pairs + `O(log n)` first-entry fast path),
//! 3. Canonical ordered `List` projection over `Map<String, _>` and `Map<Int, _>` via pure-K
//!    `extractMin` (`set![x, rest @ ..]` + `AllGtInt`/`AllGtStr` guard-contradiction proof).
//!
//! Exercised through `krs run`, `krs kink run --baselines-only`, and `krs kink query`.

#![cfg(feature = "kink")]

use std::fs;
use std::path::Path;
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};
use serde_json::Value;

const SPEC: &str = r#"use k::KResult;
use k::Term;
use k::builtin::{Bool, Int, KSequence, List, Map, Set, String as KString, map, set, string};

k::sorts! {
    Action: k::KItem;
    SymKey: KResult;
}

#[k::constructors(sort = Action, result = KResult)]
pub enum ActionSyntax {
    #[k::syntax("eval")]
    Eval(),
    #[k::syntax("done")]
    Done(),
}

#[k::constructors(sort = SymKey, result = KResult)]
pub enum SymKeySyntax {
    #[k::syntax("tag({name})")]
    Tag { name: KString },
}

/// Operation #1 (Map): order-independent universal check — every Int key lies in `0..=max`.
#[k::function(total, internal)]
pub fn AllIntKeysInRange(m: Term<Map<Int, Int>>, max: Term<Int>) -> Term<Bool> {
    match m {
        map![k -> _, ..] if k < 0 || k > max => false,
        _ => true,
    }
}

/// Operation #1 (Set): order-independent universal check using `set![x, ..]` pattern syntax.
#[k::function(total, internal)]
pub fn AllStringsNonEmpty(s: Term<Set<KString>>) -> Term<Bool> {
    match s {
        set![x, ..] if x == "" => false,
        _ => true,
    }
}

/// Helper predicate: whether `s` starts with `"host_"`.
#[k::function(total, internal)]
pub fn IsHostName(s: Term<KString>) -> Term<Bool> {
    if 5 <= string::length(s) {
        string::substr(s, 0, 5) == "host_"
    } else {
        false
    }
}

/// Operation #2 (`Map<String, Int> -> Map<String, Int>` filter via idiomatic `match` + `if/else`):
/// lowers to complementary guarded equations whose self-pairs and Stage-2 cross-pair join.
#[k::function(total, internal)]
pub fn FilterHostCatalog(m: Term<Map<KString, Int>>) -> Term<Map<KString, Int>> {
    match m {
        map![k -> v, rest @ ..] => {
            if IsHostName(k) {
                FilterHostCatalog(rest).update(k, v)
            } else {
                FilterHostCatalog(rest)
            }
        }
        map![] => map![],
    }
}

/// Operation #2 (`Map<Int, Int> -> Map<Int, Int>` transform): unconditional single-entry AC
/// homomorphism (uses `O(log n)` first-entry fast path).
#[k::function(total, internal)]
pub fn DoubleIntMap(m: Term<Map<Int, Int>>) -> Term<Map<Int, Int>> {
    match m {
        map![k -> v, rest @ ..] => DoubleIntMap(rest).update(k, v * 2),
        map![] => map![],
    }
}

/// Operation #2 (arbitrary ADT-keyed `Map<SymKey, Int> -> Set<Int>`): order-independent even
/// without any total order on `SymKey`.
#[k::function(total, internal)]
pub fn AdtValuesToSet(m: Term<Map<SymKey, Int>>) -> Term<Set<Int>> {
    match m {
        map![_ -> v, rest @ ..] => set::union(set![v], AdtValuesToSet(rest)),
        map![] => set![],
    }
}

/// Exercises `branches.rs` binder/wildcard tracking inside `set![..]` patterns with a nested
/// `match` on the bound element, plus complementary `Set` Stage-2 cross-pair confluence.
#[k::function(total, internal)]
pub fn SumNonZeroSet(s: Term<Set<Int>>) -> Term<Int> {
    match s {
        set![x, rest @ ..] => match x {
            0 => SumNonZeroSet(rest),
            _ => x + SumNonZeroSet(rest),
        },
        set![] => 0,
    }
}

/// Operation #3 helper (Int): non-reading universal check `∀ y ∈ s. y > x`.
#[k::function(total, internal)]
pub fn AllGtInt(s: Term<Set<Int>>, x: Term<Int>) -> Term<Bool> {
    match s {
        set![y, ..] if y <= x => false,
        _ => true,
    }
}

/// Operation #3 (`Set<Int> -> List<Int>`): pure-K `extractMin` ordered ascending by `<Int`.
#[k::function(partial, internal)]
pub fn SortIntSet(s: Term<Set<Int>>) -> Term<List<Int>>;

k::equations! {
    for SortIntSet;
    int_empty: (set![]) => [];
    #[k::requires(AllGtInt(rest, x))]
    int_step: (set![x, rest @ ..]) => [x, ..SortIntSet(rest)];
}

/// Operation #3 helper (String): non-reading universal check `∀ y ∈ s. y >String x`.
#[k::function(total, internal)]
pub fn AllGtStr(s: Term<Set<KString>>, x: Term<KString>) -> Term<Bool> {
    match s {
        set![y, ..] if y <= x => false,
        _ => true,
    }
}

/// Operation #3 (`Set<String> -> List<String>`): pure-K `extractMin` ordered by `<String`.
#[k::function(partial, internal)]
pub fn SortStrSet(s: Term<Set<KString>>) -> Term<List<KString>>;

k::equations! {
    for SortStrSet;
    str_empty: (set![]) => [];
    #[k::requires(AllGtStr(rest, x))]
    str_step: (set![x, rest @ ..]) => [x, ..SortStrSet(rest)];
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
    #[k::cell(name = "catalog")]
    pub catalog: Map<KString, Int>,
    #[k::cell(name = "table")]
    pub table: Map<Int, Int>,
    #[k::cell(name = "adt")]
    pub adt: Map<SymKey, Int>,
    #[k::cell(name = "keysOk")]
    pub keys_ok: Bool,
    #[k::cell(name = "namesOk")]
    pub names_ok: Bool,
    #[k::cell(name = "filtered")]
    pub filtered: Map<KString, Int>,
    #[k::cell(name = "doubled")]
    pub doubled: Map<Int, Int>,
    #[k::cell(name = "adtVals")]
    pub adt_vals: Set<Int>,
    #[k::cell(name = "sumKeys")]
    pub sum_keys: Int,
    #[k::cell(name = "sortedInts")]
    pub sorted_ints: List<Int>,
    #[k::cell(name = "sortedStrs")]
    pub sorted_strs: List<KString>,
}

impl Machine {
    #[k::init]
    pub fn init(
        #[k::config_var(name = "CATALOG")] catalog: Map<KString, Int>,
        #[k::config_var(name = "TABLE")] table: Map<Int, Int>,
        #[k::config_var(name = "ADT")] adt: Map<SymKey, Int>,
    ) -> Self {
        Self {
            k: k::k![ActionSyntax::Eval()],
            catalog,
            table,
            adt,
            keys_ok: false,
            names_ok: false,
            filtered: map![],
            doubled: map![],
            adt_vals: set![],
            sum_keys: 0,
            sorted_ints: [],
            sorted_strs: [],
        }
    }
}

k::rules! {
    for Machine;
    use ActionSyntax::*;

    eval: {
        k: [Eval(), ..],
        catalog,
        table,
        adt,
        keys_ok: _,
        names_ok: _,
        filtered: _,
        doubled: _,
        adt_vals: _,
        sum_keys: _,
        sorted_ints: _,
        sorted_strs: _,
    } => {
        k: [Done(), ..],
        catalog,
        table,
        adt,
        keys_ok: AllIntKeysInRange(table, 100),
        names_ok: AllStringsNonEmpty(catalog.keys()),
        filtered: FilterHostCatalog(catalog),
        doubled: DoubleIntMap(table),
        adt_vals: AdtValuesToSet(adt),
        sum_keys: SumNonZeroSet(table.keys()),
        sorted_ints: SortIntSet(table.keys()),
        sorted_strs: SortStrSet(catalog.keys()),
    };
}
"#;

const CASE_VALID: &str = r#"[inputs]
catalog = { z_fn = 3, host_b = 20, host_a = 10 }
table = { "20" = 2, "2" = 5, "10" = 7 }
adt = [
  [{ Tag = { name = "b" } }, 2],
  [{ Tag = { name = "a" } }, 1],
]

[expect]
halt = "stuck"
compare = ["keys_ok", "names_ok", "filtered", "doubled", "adt_vals", "sum_keys", "sorted_ints", "sorted_strs"]

[expect.cells]
keys_ok = true
names_ok = true
filtered = { host_a = 10, host_b = 20 }
doubled = { "2" = 10, "10" = 14, "20" = 4 }
adt_vals = [1, 2]
sum_keys = 32
sorted_ints = [2, 10, 20]
sorted_strs = ["host_a", "host_b", "z_fn"]
"#;

const CASE_OUT_OF_RANGE: &str = r#"[inputs]
catalog = { "" = 1, host_x = 9 }
table = { "200" = 1, "5" = 3 }
adt = [
  [{ Tag = { name = "x" } }, 7],
  [{ Tag = { name = "y" } }, 8],
]

[expect]
halt = "stuck"
compare = ["keys_ok", "names_ok", "filtered", "doubled", "adt_vals", "sum_keys", "sorted_ints", "sorted_strs"]

[expect.cells]
keys_ok = false
names_ok = false
filtered = { host_x = 9 }
doubled = { "5" = 6, "200" = 2 }
adt_vals = [7, 8]
sum_keys = 205
sorted_ints = [5, 200]
sorted_strs = ["", "host_x"]
"#;

const PATTERNS: &str = r#"k::patterns! {
    for spec::Machine;
    use spec::ActionSyntax::*;

    /// The valid case finishes with both order-independent checks true and canonical sorted lists.
    #[k::cases("cases/valid.toml")]
    valid_sorted: {
        k: [Done(), ..],
        keys_ok: true,
        names_ok: true,
        sorted_ints: [2, 10, 20],
        sorted_strs: ["host_a", "host_b", "z_fn"],
    };

    /// No case ever sorts `[20, 2, 10]` in ASCII decimal order (`[10, 2, 20]`).
    #[k::expect(no)]
    never_ascii_int_order: {
        k: [Done(), ..],
        sorted_ints: [10, 2, 20],
    };
}
"#;

const FLOW: &str = r#"[spec]
krs = { package = "spec", definition = "main" }

[budget]
time_ms = 600000

[[program]]
cases = "cases/valid.toml"

[[program]]
cases = "cases/out_of_range.toml"

[[patterns]]
krs = "pats"
"#;

struct Workspace {
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Workspace {
    fn new() -> Self {
        let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../krs")
            .canonicalize()
            .unwrap();
        let krs = serde_json::to_string(krs.to_str().unwrap()).unwrap();
        let workspace = Self {
            directory: temp_dir(),
            target: shared_fixture_target(),
        };
        let manifest = |name: &str, dependencies: &str| {
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\nk = {{ package = \"krs\", path = {krs} }}\n{dependencies}\n[package.metadata.krs]\nk-namespace = \"ORG-KRS-COL-OPS-{}\"\n\n[package.metadata.krs.definitions.main]\n",
                name.to_ascii_uppercase()
            )
        };
        workspace.write("spec/Cargo.toml", &manifest("spec", ""));
        workspace.write("spec/src/lib.rs", SPEC);
        workspace.write("spec/kink/FLOW.toml", FLOW);
        workspace.write("spec/kink/cases/valid.toml", CASE_VALID);
        workspace.write("spec/kink/cases/out_of_range.toml", CASE_OUT_OF_RANGE);
        workspace.write(
            "pats/Cargo.toml",
            &manifest("pats", "spec = { path = \"../spec\" }\n"),
        );
        workspace.write("pats/src/lib.rs", PATTERNS);
        workspace.write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"spec\", \"pats\"]\nresolver = \"3\"\n",
        );
        workspace
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.directory.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn run_krs(&self, args: &[&str]) -> Output {
        let mut process = krs_command!();
        fixture_build_env(&mut process, self.target.path());
        process
            .current_dir(self.directory.path())
            .args(args)
            .env("NO_COLOR", "1");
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

#[test]
fn concrete_multi_entry_maps_and_sets_run_baseline_and_query_deterministically() {
    let ws = Workspace::new();

    // 1. `krs run --case` verifies exact concrete ends for both 2+ entry cases.
    for case in ["spec/kink/cases/valid.toml", "spec/kink/cases/out_of_range.toml"] {
        let output = ws.run_krs(&[
            "run",
            "--package",
            "spec",
            "--definition",
            "main",
            "--case",
            case,
        ]);
        assert_status(&output, 0);
    }

    // 2. `krs kink run --baselines-only` passes with exit 0, zero confluence findings, and every
    //    program classified `comparable` with `holds` expectations.
    let baseline = ws.run_krs(&[
        "kink",
        "run",
        "--baselines-only",
        "--package",
        "spec",
        "--definition",
        "main",
    ]);
    assert_status(&baseline, 0);
    let baseline_doc = json_of(&baseline);
    assert_eq!(
        baseline_doc["data"]["findings"],
        serde_json::json!([]),
        "zero confluence findings expected:\n{baseline_doc:#}\ndefinition.k:\n{}",
        fs::read_to_string(ws.directory.path().join("spec/kink/definition.k")).unwrap_or_default()
    );
    let programs = baseline_doc["programs"].as_array().unwrap();
    assert_eq!(programs.len(), 2, "{baseline_doc:#}");
    for program in programs {
        assert_eq!(program["class"], "comparable", "{program:#}");
        assert_eq!(program["expectation"]["verdict"], "holds", "{program:#}");
    }

    // 3. `krs kink query` passes with exit 0: `valid-sorted` hits on `cases/valid.toml`, and
    //    `never-ascii-int-order` (`expect = "no"`) is open with expectation `holds` (requiring
    //    clean `data.has_data()`).
    let query = ws.run_krs(&[
        "kink",
        "query",
        "--package",
        "spec",
        "--definition",
        "main",
    ]);
    assert_status(&query, 0);
    let query_doc = json_of(&query);
    let rows = query_doc["rows"].as_array().unwrap();
    let valid_row = rows
        .iter()
        .find(|row| row["pattern"] == "valid-sorted" && row["program"] == "cases/valid.toml")
        .unwrap_or_else(|| panic!("missing valid-sorted row: {query_doc:#}"));
    assert_eq!(valid_row["answer"], "hit", "{valid_row:#}");
    assert_eq!(valid_row["claim"], "holds", "{valid_row:#}");

    let obligations = query_doc["obligations"].as_array().unwrap();
    let find_ob = |id: &str| {
        obligations
            .iter()
            .find(|ob| ob["id"] == id)
            .unwrap_or_else(|| panic!("missing obligation {id}: {query_doc:#}"))
    };
    let valid_ob = find_ob("valid-sorted");
    assert_eq!(valid_ob["status"], "hit", "{valid_ob:#}");
    let neg_ob = find_ob("never-ascii-int-order");
    assert_eq!(neg_ob["status"], "open", "{neg_ob:#}");
    assert_eq!(neg_ob["expect"], "no", "{neg_ob:#}");
    assert_eq!(neg_ob["expectation"]["verdict"], "holds", "{neg_ob:#}");
}

const RAW_KEYS_LIST_SPEC: &str = r#"use k::KResult;
use k::builtin::{Int, KSequence, List, Map, map};

k::sorts! {
    Action: k::KItem;
}

#[k::constructors(sort = Action, result = KResult)]
pub enum ActionSyntax {
    #[k::syntax("eval")]
    Eval(),
    #[k::syntax("done")]
    Done(),
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
    #[k::cell(name = "table")]
    pub table: Map<Int, Int>,
    #[k::cell(name = "rawKeys")]
    pub raw_keys: List<Int>,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "TABLE")] table: Map<Int, Int>) -> Self {
        Self {
            k: k::k![ActionSyntax::Eval()],
            table,
            raw_keys: [],
        }
    }
}

k::rules! {
    for Machine;
    use ActionSyntax::*;

    eval: { k: [Eval(), ..], table, raw_keys: _ } => {
        k: [Done(), ..],
        table,
        raw_keys: map::keys_list(table),
    };
}
"#;

/// Soundness preservation: raw `map::keys_list` on a concrete 2+ entry `Map` MUST continue to
/// report `indeterminate` (order open point) under `krs kink run --baselines-only`.
#[test]
fn raw_keys_list_still_reports_order_indeterminacy() {
    let ws = Workspace::new();
    ws.write("spec/src/lib.rs", RAW_KEYS_LIST_SPEC);
    ws.write(
        "spec/kink/FLOW.toml",
        "[spec]\nkrs = { package = \"spec\", definition = \"main\" }\n\n[budget]\ntime_ms = 600000\n\n[[program]]\ncases = \"cases/two.toml\"\n",
    );
    ws.write(
        "spec/kink/cases/two.toml",
        "[inputs]\ntable = { \"20\" = 2, \"2\" = 5 }\n",
    );
    let baseline = ws.run_krs(&[
        "kink",
        "run",
        "--baselines-only",
        "--package",
        "spec",
        "--definition",
        "main",
    ]);
    let baseline_doc = json_of(&baseline);
    assert_ne!(
        baseline.status.code(),
        Some(0),
        "raw MAP.keys_list on 2+ entries must fail baseline admission: {baseline_doc:#}"
    );
    let programs = baseline_doc["programs"].as_array().unwrap();
    assert_eq!(programs.len(), 1, "{baseline_doc:#}");
    assert_eq!(
        programs[0]["class"], "unknown",
        "raw MAP.keys_list on 2+ entries must not evaluate deterministically: {baseline_doc:#}"
    );
    assert_eq!(
        programs[0]["determination"], "inconclusive",
        "{baseline_doc:#}"
    );
    assert!(
        programs[0]["cause"]
            .as_str()
            .is_some_and(|c| c.contains("keys_list")),
        "expected unevaluated keys_list in cause: {baseline_doc:#}"
    );
}
