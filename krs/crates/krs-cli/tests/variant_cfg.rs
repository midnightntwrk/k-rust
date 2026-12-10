//! End-to-end integration tests for per-variant `#[cfg(...)]` attributes on
//! `#[k::constructors]` enums:
//! 1. Exhaustiveness (`uncovered-total-function`), cfg-gated field types, and `#[k::end]`
//!    propagation when a variant's cfg is off vs on.
//! 2. `#[k::desugar]` variant + clause gated under the same `#[cfg]`, verifying
//!    `invalid-static-clause` passes and desugar-only helper functions are pruned by
//!    `helper-modules` when the cfg is off.
//! 3. `#[k::precedence(...)]` enums where one variant in a tier is cfg'd out, an entire
//!    middle or trailing tier is cfg'd out (preserving transitivity and surviving tier
//!    `krsgroup-<hash>` identities), all but one tier is cfg'd out, and all variants of an
//!    enum are cfg'd out — verified under both `krs emit-k` and `krs expand`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use krs_test_support::{
    SharedFixtureTarget, TempDir, fixture_build_env, krs_command, shared_fixture_target, temp_dir,
};

fn krs_path() -> String {
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    serde_json::to_string(krs.to_str().unwrap()).unwrap()
}

struct Fixture {
    name: String,
    directory: TempDir,
    target: SharedFixtureTarget,
}

impl Fixture {
    fn new(name: &str, features: &str, extra_facet_lines: &str, source: &str) -> Self {
        let fixture = Self {
            name: name.to_owned(),
            directory: temp_dir(),
            target: shared_fixture_target(),
        };
        let manifest = format!(
            "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
             [features]\n{features}\n\n\
             [dependencies]\nk = {{ package = \"krs\", path = {} }}\n\n\
             [package.metadata.krs]\nk-namespace = \"ORG-KRS-VARIANT-CFG\"\n\n\
             [package.metadata.krs.definitions.main]\n{extra_facet_lines}\n\n\
             [workspace]\nresolver = \"3\"\n",
            krs_path(),
        );
        fixture.write("Cargo.toml", &manifest);
        fixture.write("src/lib.rs", source);
        fixture
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.directory.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn manifest(&self) -> PathBuf {
        self.directory.path().join("Cargo.toml")
    }

    fn run_krs(&self, args: &[&str]) -> Output {
        let mut command = krs_command(env!("CARGO_BIN_EXE_krs"));
        command.current_dir(self.directory.path()).args(args);
        fixture_build_env(&mut command, self.target.path());
        command.output().unwrap()
    }

    fn emit_k(&self, out_name: &str) -> (Output, String) {
        let out_dir = self.directory.path().join(out_name);
        let manifest = self.manifest();
        let output = self.run_krs(&[
            "emit-k",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            &self.name,
            "--definition",
            "main",
            "--output",
            out_dir.to_str().unwrap(),
        ]);
        let definition = fs::read_to_string(out_dir.join("definition.k")).unwrap_or_default();
        (output, definition)
    }

    fn expand(&self, out_name: &str) -> (Output, String) {
        let out_dir = self.directory.path().join(out_name);
        let manifest = self.manifest();
        let output = self.run_krs(&[
            "expand",
            "--manifest-path",
            manifest.to_str().unwrap(),
            "--package",
            &self.name,
            "--definition",
            "main",
            "--output",
            out_dir.to_str().unwrap(),
        ]);
        let expanded = fs::read_to_string(out_dir.join("src/lib.rs")).unwrap_or_default();
        (output, expanded)
    }
}

fn extract_group_tag(definition_k: &str, production_needle: &str) -> String {
    let line = definition_k
        .lines()
        .find(|line| line.contains(production_needle) && line.contains("group("))
        .unwrap_or_else(|| {
            panic!("could not find grouped production `{production_needle}` in:\n{definition_k}")
        });
    let start = line.find("group(").unwrap() + "group(".len();
    let end = line[start..].find(')').unwrap() + start;
    line[start..end].to_owned()
}

#[test]
fn variant_cfg_controls_emission_exhaustiveness_field_types_and_ends() {
    const SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::{KResult, Term};

k::sorts! {
    Value: KResult;
}

#[cfg(feature = "extra")]
k::sorts! {
    ExtraPayload: KResult;
}

#[cfg(feature = "extra")]
#[k::constructors(sort = ExtraPayload, result = KResult)]
pub enum ExtraPayloadSyntax {
    #[k::syntax("payload({tag})")]
    Payload { tag: Int },
}

#[k::constructors(sort = Value, result = KResult)]
pub enum ValueSyntax {
    #[k::syntax("base({n})")]
    Base { n: Int },
    #[cfg(feature = "extra")]
    #[k::syntax("legacy({payload})")]
    Legacy { payload: ExtraPayload },
    #[k::end(finished)]
    #[k::syntax("done")]
    Done,
    #[cfg(feature = "extra")]
    #[k::end(finished)]
    #[k::syntax("legacy_done")]
    LegacyDone,
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Value) -> Self {
        Self { k: k::k![pgm] }
    }
}

/// Complete under both feature configurations because its extra equations share the same cfg.
#[k::function(total, internal)]
pub fn EvalComplete(v: Term<Value>) -> Term<Int>;

k::equations! {
    for EvalComplete;
    use ValueSyntax::*;
    eval_base: Base { n } => n;
    eval_done: Done() => 0;
    #[cfg(feature = "extra")]
    eval_legacy: Legacy { payload: ExtraPayloadSyntax::Payload { tag } } => tag;
    #[cfg(feature = "extra")]
    eval_legacy_done: LegacyDone() => 1;
}

/// Only covers the unconditional variants: exhaustive when `extra` is off, uncovered when on.
#[k::function(total, internal)]
pub fn EvalBaseOnly(v: Term<Value>) -> Term<Int>;

k::equations! {
    for EvalBaseOnly;
    use ValueSyntax::*;
    base_only_base: Base { n } => n;
    base_only_done: Done() => 0;
}
"#;

    // 1. Feature OFF: Legacy and LegacyDone do not exist anywhere.
    let off = Fixture::new("vc_exh_off", "default = []\nextra = []", "", SOURCE);
    let (emit_off, def_off) = off.emit_k("emitted");
    let stderr_off = String::from_utf8_lossy(&emit_off.stderr);
    assert_eq!(
        emit_off.status.code(),
        Some(0),
        "emit-k (extra off) failed:\nstderr:\n{stderr_off}"
    );
    assert!(
        !stderr_off.contains("uncovered-total-function"),
        "unexpected uncovered-total-function when extra is off:\n{stderr_off}"
    );
    assert!(def_off.contains("Base"), "expected Base in definition.k");
    assert!(
        !def_off.contains("Legacy") && !def_off.contains("ExtraPayload"),
        "cfg'd-out variants/types leaked into definition.k:\n{def_off}"
    );

    let (exp_off, expanded_off) = off.expand("expanded");
    assert_eq!(
        exp_off.status.code(),
        Some(0),
        "expand (extra off) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_off.stderr)
    );
    assert!(
        !expanded_off.contains("Legacy") && !expanded_off.contains("legacy_done"),
        "cfg'd-out variant or its end fn leaked into expanded output:\n{expanded_off}"
    );

    // 2. Feature ON: Legacy and LegacyDone exist, EvalComplete is covered, EvalBaseOnly warns.
    let on = Fixture::new("vc_exh_on", "default = [\"extra\"]\nextra = []", "", SOURCE);
    let (emit_on, def_on) = on.emit_k("emitted");
    let stderr_on = String::from_utf8_lossy(&emit_on.stderr);
    assert_eq!(
        emit_on.status.code(),
        Some(0),
        "emit-k (extra on) failed:\nstderr:\n{stderr_on}"
    );
    assert!(
        def_on.contains("Legacy") && def_on.contains("ExtraPayload"),
        "expected Legacy and ExtraPayload when extra is on:\n{def_on}"
    );
    assert!(
        stderr_on.contains("uncovered-total-function") && stderr_on.contains("EvalBaseOnly"),
        "expected EvalBaseOnly to warn with uncovered-total-function when extra is on:\n{stderr_on}"
    );
    assert!(
        !stderr_on.contains("EvalComplete"),
        "EvalComplete should remain fully covered when extra is on:\n{stderr_on}"
    );

    let (exp_on, expanded_on) = on.expand("expanded");
    assert_eq!(
        exp_on.status.code(),
        Some(0),
        "expand (extra on) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_on.stderr)
    );
    assert!(
        expanded_on.contains("Legacy") && expanded_on.contains("LegacyDone"),
        "expected Legacy and LegacyDone in expanded output when extra is on:\n{expanded_on}"
    );
}

#[test]
fn variant_cfg_desugar_clause_and_helper_module_pruning() {
    const SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::{KResult, Term};

k::sorts! {
    Expr: KResult;
}

pub mod helpers {
    use k::Term;
    use k::builtin::Int;

    #[k::function(total, internal)]
    pub fn CoreHelper(x: Term<Int>) -> Term<Int> {
        x + 1
    }

    #[k::function(total, internal)]
    pub fn DesugarOnlyHelper(x: Term<Int>) -> Term<Int> {
        x + 42
    }
}

#[k::constructors(sort = Expr, result = KResult)]
pub enum ExprSyntax {
    #[k::syntax("num({n})")]
    Num { n: Int },
    #[cfg(feature = "parse_sugar")]
    #[k::desugar]
    #[k::syntax("sugar({n})")]
    Sugar { n: Int },
}

#[cfg(feature = "parse_sugar")]
#[k::desugar]
fn desugar_sugar(k::term![ExprSyntax::Sugar { n }]: Term<Expr>) -> Term<Expr> {
    ExprSyntax::Num {
        n: helpers::DesugarOnlyHelper(n),
    }
}

#[k::function(total, internal)]
pub fn Eval(e: Term<Expr>) -> Term<Int>;

k::equations! {
    for Eval;
    use ExprSyntax::*;
    eval_num: Num { n } => helpers::CoreHelper(n);
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;

    // 1. parse_sugar OFF: no invalid-static-clause, Sugar absent, DesugarOnlyHelper pruned.
    let off = Fixture::new(
        "vc_desugar_off",
        "default = []\nparse_sugar = []",
        "helper-modules = [\"helpers\"]",
        SOURCE,
    );
    let (emit_off, def_off) = off.emit_k("emitted");
    let stderr_off = String::from_utf8_lossy(&emit_off.stderr);
    assert_eq!(
        emit_off.status.code(),
        Some(0),
        "emit-k (parse_sugar off) failed:\nstderr:\n{stderr_off}"
    );
    assert!(
        !stderr_off.contains("invalid-static-clause")
            && !stderr_off.contains("uncovered-total-function"),
        "unexpected diagnostics when parse_sugar is off:\n{stderr_off}"
    );
    assert!(
        def_off.contains("CoreHelper"),
        "expected CoreHelper in definition.k:\n{def_off}"
    );
    assert!(
        !def_off.contains("DesugarOnlyHelper") && !def_off.contains("Sugar"),
        "expected DesugarOnlyHelper and Sugar to be absent when parse_sugar is off:\n{def_off}"
    );

    // 2. parse_sugar ON: desugar clause validates cleanly and roots DesugarOnlyHelper.
    let on = Fixture::new(
        "vc_desugar_on",
        "default = [\"parse_sugar\"]\nparse_sugar = []",
        "helper-modules = [\"helpers\"]",
        SOURCE,
    );
    let (emit_on, def_on) = on.emit_k("emitted");
    let stderr_on = String::from_utf8_lossy(&emit_on.stderr);
    assert_eq!(
        emit_on.status.code(),
        Some(0),
        "emit-k (parse_sugar on) failed:\nstderr:\n{stderr_on}"
    );
    assert!(
        def_on.contains("CoreHelper") && def_on.contains("DesugarOnlyHelper"),
        "expected both CoreHelper and DesugarOnlyHelper when parse_sugar is on:\n{def_on}"
    );
}

#[test]
fn variant_cfg_precedence_partial_and_empty_tiers_preserve_transitivity_and_hashes() {
    const SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::{KResult, Term};

k::sorts! {
    Expr: KResult;
    Dead: KResult;
}

#[k::constructors(sort = Expr, result = KResult)]
#[k::precedence(
    left(Atom, Neg) >
    left(Mul, Div) >
    left(Add, Sub) >
    non_assoc(Eq)
)]
pub enum ExprSyntax {
    #[cfg(feature = "atom")]
    #[k::syntax("atom({n})")]
    Atom { n: Int },
    #[cfg(feature = "neg")]
    #[k::syntax("- {x}")]
    Neg { x: Expr },
    #[cfg(feature = "mul_tier")]
    #[k::syntax("{a} * {b}")]
    Mul { a: Expr, b: Expr },
    #[cfg(feature = "mul_tier")]
    #[k::syntax("{a} / {b}")]
    Div { a: Expr, b: Expr },
    #[k::syntax("{a} + {b}")]
    Add { a: Expr, b: Expr },
    #[k::syntax("{a} - {b}")]
    Sub { a: Expr, b: Expr },
    #[cfg(feature = "eq_tier")]
    #[k::syntax("{a} == {b}")]
    Eq { a: Expr, b: Expr },
}

/// An enum whose every variant is cfg'd out when `dead` is off, with a precedence chain.
#[k::constructors(sort = Dead, result = KResult)]
#[k::precedence(left(A) > left(B))]
pub enum DeadSyntax {
    #[cfg(feature = "dead")]
    #[k::syntax("da")]
    A,
    #[cfg(feature = "dead")]
    #[k::syntax("db")]
    B,
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;

    // 1. All ExprSyntax tiers active (DeadSyntax off to also verify all-variants-off enum!).
    let all_on = Fixture::new(
        "vc_prec_all",
        "default = [\"atom\", \"neg\", \"mul_tier\", \"eq_tier\"]\natom = []\nneg = []\nmul_tier = []\neq_tier = []\ndead = []",
        "",
        SOURCE,
    );
    let (emit_all, def_all) = all_on.emit_k("emitted");
    assert_eq!(
        emit_all.status.code(),
        Some(0),
        "emit-k (all tiers on) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&emit_all.stderr)
    );
    let tier0_all = extract_group_tag(&def_all, "symbol(exprSyntaxAtom)");
    let tier1_all = extract_group_tag(&def_all, "symbol(exprSyntaxMul)");
    let tier2_all = extract_group_tag(&def_all, "symbol(exprSyntaxAdd)");
    let tier3_all = extract_group_tag(&def_all, "symbol(exprSyntaxEq)");
    assert!(
        def_all.contains(&format!("syntax priority {tier0_all} > {tier1_all}")),
        "expected tier0 > tier1 in:\n{def_all}"
    );
    assert!(
        def_all.contains(&format!("syntax priority {tier1_all} > {tier2_all}")),
        "expected tier1 > tier2 in:\n{def_all}"
    );
    assert!(
        def_all.contains(&format!("syntax priority {tier2_all} > {tier3_all}")),
        "expected tier2 > tier3 in:\n{def_all}"
    );
    assert!(
        !def_all.contains("\"da\"") && !def_all.contains("\"db\""),
        "all-off DeadSyntax leaked into definition.k:\n{def_all}"
    );

    // 2. Partial tier 0 (`Neg` off), entire middle tier 1 (`Mul`, `Div` off),
    //    and entire last tier 3 (`Eq` off). Only tier 0 (`Atom`) and tier 2 (`Add`, `Sub`) survive.
    let pruned = Fixture::new(
        "vc_prec_pruned",
        "default = [\"atom\"]\natom = []\nneg = []\nmul_tier = []\neq_tier = []\ndead = []",
        "",
        SOURCE,
    );
    let (emit_pruned, def_pruned) = pruned.emit_k("emitted");
    assert_eq!(
        emit_pruned.status.code(),
        Some(0),
        "emit-k (pruned tiers) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&emit_pruned.stderr)
    );
    let tier0_pruned = extract_group_tag(&def_pruned, "symbol(exprSyntaxAtom)");
    let tier2_pruned = extract_group_tag(&def_pruned, "symbol(exprSyntaxAdd)");
    // Surviving tier hashes must be preserved identically!
    assert_eq!(tier0_pruned, tier0_all, "tier0 group hash changed");
    assert_eq!(tier2_pruned, tier2_all, "tier2 group hash changed");
    // Transitive edge tier0 > tier2 must be emitted, and empty tiers must not appear.
    assert!(
        def_pruned.contains(&format!("syntax priority {tier0_pruned} > {tier2_pruned}")),
        "expected transitive priority {tier0_pruned} > {tier2_pruned} in:\n{def_pruned}"
    );
    assert!(
        !def_pruned.contains(&tier1_all) && !def_pruned.contains(&tier3_all),
        "empty tier groups leaked into definition.k:\n{def_pruned}"
    );
    assert!(
        !def_pruned.contains("Neg")
            && !def_pruned.contains("Mul")
            && !def_pruned.contains("Div")
            && !def_pruned.contains("Eq"),
        "cfg'd-out variants leaked into definition.k:\n{def_pruned}"
    );

    // Verify `krs expand` drops cfg'd-out variants and empty tiers cleanly.
    let (exp_pruned, expanded_pruned) = pruned.expand("expanded");
    assert_eq!(
        exp_pruned.status.code(),
        Some(0),
        "expand (pruned tiers) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_pruned.stderr)
    );
    assert!(
        expanded_pruned.contains("exprsyntax_tier0 > exprsyntax_tier2"),
        "expected transitive chain in expanded output:\n{expanded_pruned}"
    );
    assert!(
        !expanded_pruned.contains("exprsyntax_tier1")
            && !expanded_pruned.contains("exprsyntax_tier3")
            && !expanded_pruned.contains("Neg")
            && !expanded_pruned.contains("Mul")
            && !expanded_pruned.contains("Eq"),
        "cfg'd-out variants or tiers leaked into expanded output:\n{expanded_pruned}"
    );
    // DeadSyntax has all variants cfg'd out, so it must not emit dangling precedence/constructors.
    assert!(
        !expanded_pruned.contains("deadsyntax_tier0")
            && !expanded_pruned.contains("deadsyntax_tier1"),
        "all-off enum precedence leaked into expanded output:\n{expanded_pruned}"
    );

    // 3. Only ONE tier survives (`Add`, `Sub`): 0 precedence relations, associativity preserved.
    let single_tier = Fixture::new(
        "vc_prec_single",
        "default = []\natom = []\nneg = []\nmul_tier = []\neq_tier = []\ndead = []",
        "",
        SOURCE,
    );
    let (emit_single, def_single) = single_tier.emit_k("emitted");
    assert_eq!(
        emit_single.status.code(),
        Some(0),
        "emit-k (single surviving tier) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&emit_single.stderr)
    );
    let tier2_single = extract_group_tag(&def_single, "symbol(exprSyntaxAdd)");
    assert_eq!(tier2_single, tier2_all, "tier2 group hash changed");
    assert!(
        !def_single.contains("syntax priority"),
        "expected no syntax priority when only one tier survives:\n{def_single}"
    );
    assert!(
        def_single.contains(&format!("syntax left {tier2_single}")),
        "expected surviving tier associativity in:\n{def_single}"
    );
    let (exp_single, expanded_single) = single_tier.expand("expanded");
    assert_eq!(
        exp_single.status.code(),
        Some(0),
        "expand (single surviving tier) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_single.stderr)
    );
    assert!(
        !expanded_single.contains("k::precedence!"),
        "expected no k::precedence! when only one tier survives:\n{expanded_single}"
    );
    assert!(
        expanded_single.contains("left : exprsyntax_tier2;")
            || expanded_single.contains("left: exprsyntax_tier2;"),
        "expected surviving tier associativity in expanded output:\n{expanded_single}"
    );
}

#[test]
fn enum_level_cfg_with_precedence_and_roundtrip_expand_compile_cleanly() {
    const SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::KResult;

k::sorts! {
    Base: KResult;
    Extra: KResult;
}

#[k::constructors(sort = Base, result = KResult)]
#[k::precedence(left(A) > left(B) > left(C))]
pub enum BaseSyntax {
    #[k::syntax("a({n})")]
    A { n: Int },
    #[cfg(feature = "mid")]
    #[k::syntax("{x} * {y}")]
    B { x: Base, y: Base },
    #[k::syntax("{x} + {y}")]
    C { x: Base, y: Base },
}

/// Whole enum gated off under `#[k::constructors]` + `#[k::precedence]`:
/// both the precedence/associativity factory AND its `__register_host_descriptor!`
/// call must carry the enum's `#[cfg]`.
#[k::constructors(sort = Extra, result = KResult)]
#[cfg(feature = "extra_enum")]
#[k::precedence(left(X) > left(Y))]
pub enum ExtraSyntax {
    #[k::syntax("x")]
    X,
    #[k::syntax("y")]
    Y,
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Base) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;

    let fixture = Fixture::new(
        "vc_roundtrip",
        "default = []\nmid = []\nextra_enum = []",
        "",
        SOURCE,
    );
    let (emit, def) = fixture.emit_k("emitted");
    assert_eq!(
        emit.status.code(),
        Some(0),
        "emit-k failed:\nstderr:\n{}",
        String::from_utf8_lossy(&emit.stderr)
    );
    assert!(
        !def.contains("ExtraSyntax") && !def.contains("\"x\"") && !def.contains("\"y\""),
        "cfg'd-out ExtraSyntax leaked into definition.k:\n{def}"
    );

    let (expand, expanded) = fixture.expand("expanded");
    assert_eq!(
        expand.status.code(),
        Some(0),
        "expand failed:\nstderr:\n{}",
        String::from_utf8_lossy(&expand.stderr)
    );
    // Re-emit from the expanded reference package to verify round-trip equivalence!
    let roundtrip = Fixture::new(
        "vc_roundtrip",
        "default = []\nmid = []\nextra_enum = []",
        "",
        &expanded,
    );
    let (rt_emit, rt_def) = roundtrip.emit_k("emitted_rt");
    assert_eq!(
        rt_emit.status.code(),
        Some(0),
        "roundtrip emit-k from expanded reference source failed:\nexpanded:\n{expanded}\nstderr:\n{}",
        String::from_utf8_lossy(&rt_emit.stderr)
    );
    let tier0 = extract_group_tag(&def, "symbol(baseSyntaxA)");
    let tier2 = extract_group_tag(&def, "symbol(baseSyntaxC)");
    let rt_tier0 = extract_group_tag(&rt_def, "symbol(baseSyntaxA)");
    let rt_tier2 = extract_group_tag(&rt_def, "symbol(baseSyntaxC)");
    assert_eq!(rt_tier0, tier0, "roundtrip tier0 hash mismatch");
    assert_eq!(rt_tier2, tier2, "roundtrip tier2 hash mismatch");
    assert!(
        rt_def.contains(&format!("syntax priority {rt_tier0} > {rt_tier2}")),
        "roundtrip lost transitive priority:\n{rt_def}"
    );
}

#[test]
fn freestanding_owner_precedence_still_rejects_typos_and_mutually_exclusive_enums_expand() {
    // 1. Freestanding `k::precedence! { for Owner; ... }` and `k::associativity! { for Owner; ... }`
    //    must STILL fail with DanglingProductionGroup on unknown/typo'd groups (never masked!).
    const TYPO_SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::KResult;

k::sorts! {
    Expr: KResult;
}

#[k::constructors(sort = Expr, reference)]
pub enum ExprSyntax {
    #[k::syntax("a({n})", group = "expr_tier0", format = "a({n})")]
    A { n: k::Term<Int> },
    #[k::syntax("{x} + {y}", group = "expr_tier1", format = "{x} + {y}")]
    Add { x: k::Term<dyn ExprSort>, y: k::Term<dyn ExprSort> },
}

k::precedence! { for ExprSyntax; expr_tier0 > expr_teir1 }

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;
    let typo = Fixture::new("vc_typo", "default = []", "", TYPO_SOURCE);
    let (emit_typo, _) = typo.emit_k("emitted");
    let stderr_typo = String::from_utf8_lossy(&emit_typo.stderr);
    assert_ne!(
        emit_typo.status.code(),
        Some(0),
        "expected freestanding `for Owner;` precedence typo to fail"
    );
    assert!(
        stderr_typo.contains("expr_teir1"),
        "expected diagnostic naming typo'd group `expr_teir1`:\n{stderr_typo}"
    );

    // 1b. Freestanding `k::associativity! { for Owner; ... }` typo must ALSO fail.
    const ASSOC_TYPO_SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::KResult;

k::sorts! {
    Expr: KResult;
}

#[k::constructors(sort = Expr, reference)]
pub enum ExprSyntax {
    #[k::syntax("{x} + {y}", group = "expr_tier1", format = "{x} + {y}")]
    Add { x: k::Term<dyn ExprSort>, y: k::Term<dyn ExprSort> },
}

k::associativity! { for ExprSyntax; left: expr_teir1; }

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;
    let assoc_typo = Fixture::new("vc_assoc_typo", "default = []", "", ASSOC_TYPO_SOURCE);
    let (emit_assoc_typo, _) = assoc_typo.emit_k("emitted");
    let stderr_assoc_typo = String::from_utf8_lossy(&emit_assoc_typo.stderr);
    assert_ne!(
        emit_assoc_typo.status.code(),
        Some(0),
        "expected freestanding `for Owner;` associativity typo to fail"
    );
    assert!(
        stderr_assoc_typo.contains("expr_teir1"),
        "expected diagnostic naming typo'd group `expr_teir1`:\n{stderr_assoc_typo}"
    );

    // 2. Two mutually exclusive `#[cfg]` enums of the SAME name sharing a variant name `A`
    //    with different field counts must expand cleanly under `krs expand` without colliding.
    const MUTEX_SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::KResult;

k::sorts! {
    Expr: KResult;
}

#[cfg(feature = "v1")]
#[k::constructors(sort = Expr, result = KResult)]
pub enum Op {
    #[k::syntax("a({x})")]
    A { x: Int },
}

#[cfg(not(feature = "v1"))]
#[k::constructors(sort = Expr, result = KResult)]
pub enum Op {
    #[k::end(finished)]
    #[k::syntax("a({x}, {y})")]
    A { x: Int, y: Int },
    #[k::syntax("b")]
    B,
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;
    let mutex = Fixture::new("vc_mutex", "default = [\"v1\"]\nv1 = []", "", MUTEX_SOURCE);
    let (exp_mutex, expanded_mutex) = mutex.expand("expanded");
    assert_eq!(
        exp_mutex.status.code(),
        Some(0),
        "expand failed on mutually exclusive same-name enums:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_mutex.stderr)
    );
    assert!(
        !expanded_mutex.contains("fn a("),
        "inactive enum's #[k::end] leaked into expanded output:\n{expanded_mutex}"
    );
    // Re-emit from expanded output to verify round-trip compiles cleanly!
    let mutex_rt = Fixture::new(
        "vc_mutex",
        "default = [\"v1\"]\nv1 = []",
        "",
        &expanded_mutex,
    );
    let (rt_emit, rt_def) = mutex_rt.emit_k("emitted_rt");
    assert_eq!(
        rt_emit.status.code(),
        Some(0),
        "roundtrip emit-k failed for mutually exclusive enums:\nexpanded:\n{expanded_mutex}\nstderr:\n{}",
        String::from_utf8_lossy(&rt_emit.stderr)
    );
    assert!(
        rt_def.contains("opA") && !rt_def.contains("opB"),
        "expected only v1 Op::A in roundtrip definition.k:\n{rt_def}"
    );

    // 2b. Same MUTEX_SOURCE with `v1` OFF: exercises active `#[k::end(finished)]` on the second `Op`
    //     and dropping the first `Op`.
    let mutex_off = Fixture::new("vc_mutex_off", "default = []\nv1 = []", "", MUTEX_SOURCE);
    let (exp_mutex_off, expanded_mutex_off) = mutex_off.expand("expanded");
    assert_eq!(
        exp_mutex_off.status.code(),
        Some(0),
        "expand (v1 off) failed on mutually exclusive same-name enums:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_mutex_off.stderr)
    );
    assert!(
        expanded_mutex_off.contains("fn a("),
        "expected active v2 Op::A's #[k::end] in expanded output:\n{expanded_mutex_off}"
    );
    let mutex_off_rt = Fixture::new(
        "vc_mutex_off",
        "default = []\nv1 = []",
        "",
        &expanded_mutex_off,
    );
    let (rt_off_emit, rt_off_def) = mutex_off_rt.emit_k("emitted_rt");
    assert_eq!(
        rt_off_emit.status.code(),
        Some(0),
        "roundtrip emit-k (v1 off) failed:\nexpanded:\n{expanded_mutex_off}\nstderr:\n{}",
        String::from_utf8_lossy(&rt_off_emit.stderr)
    );
    assert!(
        rt_off_def.contains("opA") && rt_off_def.contains("opB"),
        "expected v2 Op::A and Op::B in roundtrip definition.k:\n{rt_off_def}"
    );

    // 3. `krs expand` on `#[cfg]`-disabled `#[k::syntax_list]` (standalone and mutually exclusive).
    const SYNTAX_LIST_CFG: &str = r#"
use k::builtin::{Int, KSequence};
use k::KResult;

k::sorts! {
    Expr: KResult;
}

#[k::constructors(sort = Expr, result = KResult)]
pub enum ExprSyntax {
    #[k::syntax("lit({n})")]
    Lit { n: Int },
}

#[cfg(feature = "comma_items")]
#[k::syntax_list(separator = ",")]
pub enum Items {
    Cons { head: Expr, tail: Items },
    Nil(),
}

#[cfg(not(feature = "comma_items"))]
#[k::syntax_list(separator = ";")]
pub enum Items {
    Cons { head: Expr, tail: Items },
    Nil(),
}

#[cfg(feature = "extra_list")]
#[k::syntax_list(separator = "|")]
pub enum ExtraItems {
    Cons { head: Expr, tail: ExtraItems },
    Nil(),
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;
    let sl = Fixture::new(
        "vc_syntax_list_cfg",
        "default = [\"comma_items\"]\ncomma_items = []\nextra_list = []",
        "",
        SYNTAX_LIST_CFG,
    );
    let (exp_sl, expanded_sl) = sl.expand("expanded");
    assert_eq!(
        exp_sl.status.code(),
        Some(0),
        "expand failed on cfg-gated syntax_list enums:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_sl.stderr)
    );
    let sl_rt = Fixture::new(
        "vc_syntax_list_cfg",
        "default = [\"comma_items\"]\ncomma_items = []\nextra_list = []",
        "",
        &expanded_sl,
    );
    let (sl_rt_emit, sl_rt_def) = sl_rt.emit_k("emitted_rt");
    assert_eq!(
        sl_rt_emit.status.code(),
        Some(0),
        "roundtrip emit-k failed for cfg-gated syntax_list:\nexpanded:\n{expanded_sl}\nstderr:\n{}",
        String::from_utf8_lossy(&sl_rt_emit.stderr)
    );
    assert!(
        sl_rt_def.contains("List{Expr, \",\"}") && !sl_rt_def.contains("ExtraItems"),
        "expected only active comma Items list in definition.k:\n{sl_rt_def}"
    );
}

#[test]
fn cfg_gated_strict_result_sort_refused_end_and_missing_precedence_chain() {
    // 1. Cfg-gated `result = EvalVal` alongside a cfg-gated `#[k::strict]` variant,
    //    `#[k::end(refused)]` on a cfg-gated variant, `#[cfg_attr(..., non_exhaustive)]` on
    //    an unconditional `#[k::end]` variant, and a typed collection field `Map<ExtraPayload, Int>`.
    const SOURCE: &str = r#"
use k::builtin::{Int, KSequence, Map};
use k::KResult;

k::sorts! {
    Expr: KResult;
}

#[cfg(feature = "eval")]
k::sorts! {
    EvalVal: KResult;
    ExtraKey: KResult;
}

#[k::constructors(sort = Expr, result = EvalVal)]
pub enum ExprSyntax {
    #[k::syntax("lit({n})")]
    Lit { n: Int },
    #[cfg(feature = "eval",)]
    #[k::strict]
    #[k::syntax("add({a}, {b})")]
    Add { a: Expr, b: Expr },
    #[cfg(feature = "eval",)]
    #[k::strict]
    #[k::syntax("sub({a}, {b})")]
    Sub { a: Expr, b: Expr },
    #[cfg(feature = "eval")]
    #[k::syntax("table({m})")]
    Table { m: Map<ExtraKey, Int> },
    #[cfg_attr(feature = "strict_match", non_exhaustive)]
    #[k::end(finished)]
    #[k::syntax("ok")]
    OkEnd,
    #[cfg(feature = "eval")]
    #[k::end(refused)]
    #[k::syntax("err({code})")]
    ErrEnd { code: Int },
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;
    // With `eval` OFF and `strict_match` ON:
    // - `EvalVal` and `ExtraKey` do NOT exist (must compile with zero E0412!).
    // - `#[cfg_attr(feature = "strict_match", non_exhaustive)]` must NOT be copied onto `fn ok_end`!
    let off = Fixture::new(
        "vc_strict_off",
        "default = [\"strict_match\"]\neval = []\nstrict_match = []",
        "",
        SOURCE,
    );
    let (emit_off, def_off) = off.emit_k("emitted");
    assert_eq!(
        emit_off.status.code(),
        Some(0),
        "emit-k (eval off) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&emit_off.stderr)
    );
    assert!(
        !def_off.contains("ErrEnd")
            && !def_off.contains("EvalVal")
            && !def_off.contains("ExtraKey"),
        "cfg'd-out items leaked when eval is off:\n{def_off}"
    );
    let (exp_off, expanded_off) = off.expand("expanded");
    assert_eq!(
        exp_off.status.code(),
        Some(0),
        "expand (eval off) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_off.stderr)
    );
    // Round-trip `expanded_off` with `strict_match` enabled: proves `non_exhaustive` was NOT copied onto `fn ok_end`!
    let off_rt = Fixture::new(
        "vc_strict_off",
        "default = [\"strict_match\"]\neval = []\nstrict_match = []",
        "",
        &expanded_off,
    );
    let (rt_off, _) = off_rt.emit_k("emitted_rt");
    assert_eq!(
        rt_off.status.code(),
        Some(0),
        "roundtrip emit-k (eval off, strict_match on) failed:\nexpanded:\n{expanded_off}\nstderr:\n{}",
        String::from_utf8_lossy(&rt_off.stderr)
    );

    // With `eval` ON: `Add` (strict), `Table` (Map<ExtraKey, Int>), and `ErrEnd` (refused end) all work
    // AND `krs expand` -> `krs emit-k` round-trips cleanly!
    let on = Fixture::new(
        "vc_strict_on",
        "default = [\"eval\", \"strict_match\"]\neval = []\nstrict_match = []",
        "",
        SOURCE,
    );
    let (emit_on, def_on) = on.emit_k("emitted");
    assert_eq!(
        emit_on.status.code(),
        Some(0),
        "emit-k (eval on) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&emit_on.stderr)
    );
    assert!(
        def_on.contains("exprSyntaxAdd") && def_on.contains("exprSyntaxErrEnd"),
        "expected Add and ErrEnd when eval is on:\n{def_on}"
    );
    let (exp_on, expanded_on) = on.expand("expanded");
    assert_eq!(
        exp_on.status.code(),
        Some(0),
        "expand (eval on) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&exp_on.stderr)
    );
    let on_rt = Fixture::new(
        "vc_strict_on",
        "default = [\"eval\", \"strict_match\"]\neval = []\nstrict_match = []",
        "",
        &expanded_on,
    );
    let (rt_on, _) = on_rt.emit_k("emitted_rt");
    assert_eq!(
        rt_on.status.code(),
        Some(0),
        "roundtrip emit-k (eval on) failed:\nexpanded:\n{expanded_on}\nstderr:\n{}",
        String::from_utf8_lossy(&rt_on.stderr)
    );

    // 2. `missing-precedence-chain` when an edge-recursive variant is cfg-gated:
    //    passes when off, errors with missing-precedence-chain when on.
    const EDGE_REC_SOURCE: &str = r#"
use k::builtin::{Int, KSequence};
use k::KResult;

k::sorts! {
    Expr: KResult;
}

#[k::constructors(sort = Expr, result = KResult)]
pub enum ExprSyntax {
    #[k::syntax("lit({n})")]
    Lit { n: Int },
    #[cfg(feature = "binop")]
    #[k::syntax("{a} + {b}")]
    Add { a: Expr, b: Expr },
}

#[k::configuration]
pub struct Machine {
    #[k::cell(name = "k")]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Expr) -> Self {
        Self { k: k::k![pgm] }
    }
}
"#;
    let rec_off = Fixture::new(
        "vc_rec_off",
        "default = []\nbinop = []",
        "",
        EDGE_REC_SOURCE,
    );
    let (emit_rec_off, _) = rec_off.emit_k("emitted");
    assert_eq!(
        emit_rec_off.status.code(),
        Some(0),
        "expected chainless enum to pass when edge-recursive variant is cfg'd off:\nstderr:\n{}",
        String::from_utf8_lossy(&emit_rec_off.stderr)
    );

    let rec_on = Fixture::new(
        "vc_rec_on",
        "default = [\"binop\"]\nbinop = []",
        "",
        EDGE_REC_SOURCE,
    );
    let (emit_rec_on, _) = rec_on.emit_k("emitted");
    let stderr_rec_on = String::from_utf8_lossy(&emit_rec_on.stderr);
    assert_ne!(
        emit_rec_on.status.code(),
        Some(0),
        "expected missing-precedence-chain when edge-recursive variant is cfg'd on"
    );
    assert!(
        stderr_rec_on.contains("missing-precedence-chain"),
        "expected missing-precedence-chain diagnostic:\n{stderr_rec_on}"
    );
}
