//! End-to-end tests for the typed `STRING.*` builtins (`string::replace_all`,
//! `string::to_int_base`, `string::from_int_base`) and the polymorphic token
//! conversion builtins (`token::to_string`, `token::from_string`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use krs_exec::{ConfigInputs, ProgramInput, RunOptions, Semantics};
use krs_ir_levels::DefinitionIr;
use krs_test_support::{fixture_build_env, krs_command, shared_fixture_target, temp_dir};

fn write_package(dir: &Path, package: &str, namespace: &str, strict: bool, source: &str) -> PathBuf {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/lib.rs"), source).unwrap();
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    let krs_literal = serde_json::to_string(krs.to_str().unwrap()).unwrap();
    let profile_line = if strict { "profile = \"strict\"\n" } else { "" };
    let manifest = dir.join("Cargo.toml");
    fs::write(
        &manifest,
        format!(
            "[package]\nname = \"{package}\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
             [dependencies]\nk = {{ package = \"krs\", path = {krs_literal} }}\n\n\
             [package.metadata.krs]\nk-namespace = \"{namespace}\"\n{profile_line}\n\
             [package.metadata.krs.definitions.main]\n\n[workspace]\n"
        ),
    )
    .unwrap();
    manifest
}

fn run_krs(dir: &Path, manifest: &Path, args: &[&str]) -> Output {
    let target = shared_fixture_target();
    let mut process = krs_command!();
    fixture_build_env(&mut process, target.path());
    process
        .current_dir(dir)
        .args(args)
        .arg("--manifest-path")
        .arg(manifest)
        .output()
        .unwrap()
}

fn emit_and_compile(dir: &Path, manifest: &Path, package: &str) -> (String, DefinitionIr) {
    let emitted = dir.join("emitted");
    let target = shared_fixture_target();
    let mut process = krs_command!();
    fixture_build_env(&mut process, target.path());
    let output = process
        .current_dir(dir)
        .args(["emit-k", "--ir", "--manifest-path"])
        .arg(manifest)
        .args(["--package", package, "--definition", "main", "--output"])
        .arg(&emitted)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "emit-k failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !stderr.contains("krs::expand::raw-hook"),
        "unexpected raw-hook warning:\n{stderr}"
    );
    let emitted_k = fs::read_to_string(emitted.join("definition.k")).unwrap();
    let definition: DefinitionIr =
        serde_json::from_slice(&fs::read(emitted.join("definition-ir.json")).unwrap()).unwrap();
    (emitted_k, definition)
}

fn run_program(semantics: &mut Semantics, program: &str) -> String {
    let state = semantics
        .configure(&ConfigInputs {
            program: Some(ProgramInput {
                name: "<test>".to_owned(),
                text: program.to_owned(),
            }),
            ..ConfigInputs::default()
        })
        .unwrap();
    let report = semantics.run(&state, RunOptions::default()).unwrap();
    format!("{:?}", report.state)
}

#[test]
#[expect(clippy::too_many_lines)]
fn string_builtins_emit_guard_and_execute_in_strict_profile() {
    const SOURCE: &str = r#"
use k::builtin::{Bool, Int, KSequence, string};
use k::{KResult, Term};

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for Int;
    impl Value for Bool;
    impl Value for string::String;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("rep({h}, {n}, {r})")]
    Rep { h: string::String, n: string::String, r: string::String },
    #[k::syntax("parseBase({s}, {b})")]
    ParseBase { s: string::String, b: Int },
    #[k::syntax("fmtBase({n}, {b})")]
    FmtBase { n: Int, b: Int },
    #[k::syntax("guarded({n}, {b})")]
    Guarded { n: Int, b: Int },
}

#[k::function(total, internal)]
pub fn ReplaceAllTotal(
    h: Term<string::String>,
    n: Term<string::String>,
    r: Term<string::String>,
) -> Term<string::String>;

k::equations! {
    for ReplaceAllTotal;
    replace_total: (h, n, r) => string::replace_all(h, n, r);
}

#[k::function(total, internal)]
pub fn SafeFmtBase(n: Term<Int>, b: Term<Int>) -> Term<string::String>;

k::equations! {
    for SafeFmtBase;
    #[k::requires(2 <= b && b <= 36)]
    in_range: (n, b) => string::from_int_base(n, b);
    #[k::equation(owise)]
    out_of_range: (_, _) => "bad-base";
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

k::rules! {
    for Exp;
    use ExpSyntax::*;

    do_rep: Rep(h, n, r) => ReplaceAllTotal(h, n, r);
    do_parse: ParseBase(s, b) => string::to_int_base(s, b);
    do_fmt: FmtBase(n, b) => SafeFmtBase(n, b);
    #[k::requires(string::from_int_base(n, b) == "101")]
    do_guarded: Guarded(n, b) => true;
}
"#;
    let temporary = temp_dir();
    let package = "krs-cli-string-builtins-fixture";
    let manifest = write_package(
        temporary.path(),
        package,
        "ORG-KRS-STRING-BUILTINS",
        true,
        SOURCE,
    );

    let check = run_krs(
        temporary.path(),
        &manifest,
        &[
            "check",
            "--profile",
            "strict",
            "--package",
            package,
            "--definition",
            "main",
        ],
    );
    assert!(
        check.status.success(),
        "strict check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
    assert!(
        !String::from_utf8_lossy(&check.stderr).contains("krs::expand::raw-hook"),
        "unexpected raw-hook warning"
    );

    let (emitted_k, definition) = emit_and_compile(temporary.path(), &manifest, package);
    assert!(emitted_k.contains("replaceAll("), "{emitted_k}");
    assert!(emitted_k.contains("String2Base("), "{emitted_k}");
    assert!(emitted_k.contains("Base2String("), "{emitted_k}");
    // Definedness pass guards `Base2String(N, B)` in `do_guarded`'s `requires` with `2 <=Int B` and `B <=Int 36`.
    assert!(
        emitted_k.contains("2 <=Int") && emitted_k.contains("<=Int 36"),
        "expected radix definedness guards in emitted K:\n{emitted_k}"
    );

    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let mut semantics = Semantics::compile(&definition).unwrap();

            let replaced = run_program(&mut semantics, r#"rep("abab", "ab", "x")"#);
            assert!(replaced.contains("\"xx\""), "replace_all result: {replaced}");

            // Empty needle replaces between every code point and at both ends (matches K/LLVM).
            let replaced_empty = run_program(&mut semantics, r#"rep("ab", "", "x")"#);
            assert!(
                replaced_empty.contains("\"xaxbx\""),
                "replace_all empty needle: {replaced_empty}"
            );

            let parsed_hex = run_program(&mut semantics, r#"parseBase("ff", 16)"#);
            assert!(parsed_hex.contains("\"255\""), "to_int_base hex: {parsed_hex}");

            let parsed_neg = run_program(&mut semantics, r#"parseBase("-101", 2)"#);
            assert!(parsed_neg.contains("\"-5\""), "to_int_base neg: {parsed_neg}");

            // Invalid digits / out-of-range radix for `to_int_base` must stay stuck on `parseBase`,
            // never producing an `Int` result.
            let bad_digits = run_program(&mut semantics, r#"parseBase("zz", 10)"#);
            assert!(
                bad_digits.contains("LblexpSyntaxParseBase"),
                "to_int_base invalid digits must stay stuck on parseBase: {bad_digits}"
            );
            let bad_radix = run_program(&mut semantics, r#"parseBase("10", 1)"#);
            assert!(
                bad_radix.contains("LblexpSyntaxParseBase"),
                "to_int_base invalid radix must stay stuck on parseBase: {bad_radix}"
            );

            let formatted = run_program(&mut semantics, "fmtBase(5, 2)");
            assert!(formatted.contains("\"101\""), "from_int_base: {formatted}");

            let bad_base = run_program(&mut semantics, "fmtBase(5, 1)");
            assert!(bad_base.contains("\"bad-base\""), "from_int_base bad base: {bad_base}");

            let guarded_ok = run_program(&mut semantics, "guarded(5, 2)");
            assert!(guarded_ok.contains("\"true\""), "guarded ok: {guarded_ok}");

            // Out-of-domain radix `1` must not match `do_guarded` (guarded to false, stays `guarded(5, 1)`).
            let guarded_oob = run_program(&mut semantics, "guarded(5, 1)");
            assert!(!guarded_oob.contains("\"true\""), "guarded oob: {guarded_oob}");
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn string_partial_base_builtins_rejected_unguarded_in_total_functions() {
    let cases = [
        (
            "unguarded_from_int_base",
            r"
use k::builtin::{Int, KSequence, string};
use k::Term;

#[k::function(total, internal)]
pub fn BadFmt(n: Term<Int>, b: Term<Int>) -> Term<string::String>;

k::equations! {
    for BadFmt;
    bad: (n, b) => string::from_int_base(n, b);
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init() -> Self {
        Self { k: k::k![BadFmt(5, 2)] }
    }
}
",
            "krs::analysis::total-without-value",
        ),
        (
            "unguarded_to_int_base",
            r#"
use k::builtin::{Int, KSequence, string};
use k::Term;

#[k::function(total, internal)]
pub fn BadParse(s: Term<string::String>, b: Term<Int>) -> Term<Int>;

k::equations! {
    for BadParse;
    bad: (s, b) => string::to_int_base(s, b);
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init() -> Self {
        Self { k: k::k![BadParse("101", 2)] }
    }
}
"#,
            "krs::analysis::total-without-value",
        ),
    ];

    for (name, source, expected_code) in cases {
        let temporary = temp_dir();
        let package = format!("krs-cli-{name}-fixture");
        let manifest = write_package(
            temporary.path(),
            &package,
            "ORG-KRS-STRING-TOTAL-CHECK",
            true,
            source,
        );
        let output = run_krs(
            temporary.path(),
            &manifest,
            &["check", "--package", &package, "--definition", "main"],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "{name} unexpectedly succeeded:\n{stderr}"
        );
        assert!(
            stderr.contains(expected_code),
            "{name}: expected {expected_code}, got:\n{stderr}"
        );
    }
}

#[test]
#[expect(clippy::too_many_lines)]
fn token_builtins_id_and_user_tokens_strict_execute_and_pass_kink_census() {
    const SOURCE: &str = r#"
use k::builtin::{Bool, Id, KSequence, string, token};
use k::{KResult, Term};

#[k::token(regex = r"\$[a-z][a-z0-9_]*")]
pub struct Ident(pub String);

#[k::token(regex = r"@[a-z]+")]
pub struct Tag(pub String);

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for Bool;
    impl Value for string::String;
    impl Exp for Id;
    impl Exp for Ident;
    impl Exp for Tag;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("idToStr({x})")]
    IdToStr { x: Id },
    #[k::syntax("idFromStr({s})")]
    IdFromStr { s: string::String },
    #[k::syntax("idRoundTrip({s})")]
    IdRoundTrip { s: string::String },
    #[k::syntax("identToStr({x})")]
    IdentToStr { x: Ident },
    #[k::syntax("identFromStr({s})")]
    IdentFromStr { s: string::String },
    #[k::syntax("identInferred({s})")]
    IdentInferred { s: string::String },
    #[k::syntax("identBang({x})")]
    IdentBang { x: Ident },
    #[k::syntax("identRoundTrip({s})")]
    IdentRoundTrip { s: string::String },
    #[k::syntax("tagToStr({t})")]
    TagToStr { t: Tag },
}

#[k::function(total, internal)]
pub fn MakeId(s: Term<string::String>) -> Term<Id>;

k::equations! {
    for MakeId;
    use k::builtin::token::from_string;
    make_id: s => from_string(s);
}

#[k::function(total, internal)]
pub fn MakeIdent(s: Term<string::String>) -> Term<Ident>;

k::equations! {
    for MakeIdent;
    make_ident: s => token::from_string(s);
}

#[k::function(total, internal)]
pub fn ReadId(x: Term<Id>) -> Term<string::String>;

k::equations! {
    for ReadId;
    use k::builtin::token::to_string;
    read_id: x => to_string::<Id>(x);
}

#[k::function(total, internal)]
pub fn ReadIdentTwice(x: Term<Ident>) -> Term<string::String>;

k::equations! {
    for ReadIdentTwice;
    read_ident: x => token::to_string(x) + ":" + token::to_string(x);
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

k::rules! {
    for Exp;
    use ExpSyntax::*;

    r_id_to_str: IdToStr(x) => ReadId(x);
    r_id_from_str: IdFromStr(s) => token::from_string::<Id>(s);
    r_id_rt: IdRoundTrip(s) => token::to_string(MakeId(s));
    r_ident_to_str: IdentToStr(x) => token::to_string(x);
    r_ident_from_str: IdentFromStr(s) => token::from_string::<Ident>(s);
    r_ident_inferred: IdentInferred(s) => MakeIdent(s);
    r_ident_bang: IdentBang(x) => token::to_string(x) + "!";
    r_ident_rt: IdentRoundTrip(s) => ReadIdentTwice(token::from_string::<Ident>(s));
    r_tag_to_str: TagToStr(t) => token::to_string(t);
}
"#;
    let temporary = temp_dir();
    let package = "krs-cli-token-builtins-fixture";
    let manifest = write_package(
        temporary.path(),
        package,
        "ORG-KRS-TOKEN-BUILTINS",
        true,
        SOURCE,
    );

    let check = run_krs(
        temporary.path(),
        &manifest,
        &[
            "check",
            "--profile",
            "strict",
            "--package",
            package,
            "--definition",
            "main",
        ],
    );
    assert!(
        check.status.success(),
        "strict check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
    assert!(
        !String::from_utf8_lossy(&check.stderr).contains("krs::expand::raw-hook"),
        "unexpected raw-hook warning"
    );

    // `krs expand` must render `token::to_string` and `token::from_string` cleanly.
    let expanded = run_krs(
        temporary.path(),
        &manifest,
        &["expand", "--package", package, "--definition", "main"],
    );
    assert!(
        expanded.status.success(),
        "krs expand failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&expanded.stdout),
        String::from_utf8_lossy(&expanded.stderr),
    );
    let expanded_stdout = String::from_utf8_lossy(&expanded.stdout);
    assert!(
        expanded_stdout.contains("to_string") && expanded_stdout.contains("from_string"),
        "expected token conversion references in krs expand output:\n{expanded_stdout}"
    );

    let (emitted_k, definition) = emit_and_compile(temporary.path(), &manifest, package);

    // `Id` lowers directly to K prelude `Id2String` / `String2Id` and imports `ID`.
    assert!(emitted_k.contains("imports ID\n"), "{emitted_k}");
    assert!(emitted_k.contains("Id2String("), "{emitted_k}");
    assert!(emitted_k.contains("String2Id("), "{emitted_k}");

    // User `[token]` sorts synthesize deduplicated private monomorphic hooked productions:
    // - 2 `STRING.token2string` productions (one for `Ident`, one for `Tag`)
    // - 1 `STRING.string2token` production (one for `Ident`)
    assert_eq!(
        emitted_k.matches("hook(STRING.token2string)").count(),
        2,
        "expected exactly 2 deduplicated token2string productions:\n{emitted_k}"
    );
    assert_eq!(
        emitted_k.matches("hook(STRING.string2token)").count(),
        1,
        "expected exactly 1 deduplicated string2token production:\n{emitted_k}"
    );
    for line in emitted_k.lines().filter(|line| {
        line.contains("hook(STRING.token2string)") || line.contains("hook(STRING.string2token)")
    }) {
        assert!(
            line.contains("function") && line.contains("total") && line.contains("private"),
            "synthesized token conversion production must be [function, total, private]: {line}"
        );
    }
    // Program syntax module must not declare any synthesized token conversion production.
    let syntax_section = emitted_k
        .split("endmodule")
        .next()
        .expect("syntax module section");
    assert!(
        !syntax_section.contains("hook(STRING."),
        "program syntax module must not contain synthesized token hooks:\n{syntax_section}"
    );

    // Execute all conversions natively.
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let mut semantics = Semantics::compile(&definition).unwrap();

            let id_rt = run_program(&mut semantics, r#"idRoundTrip("beta")"#);
            assert!(id_rt.contains("\"beta\""), "Id round-trip: {id_rt}");

            let ident_to_str = run_program(&mut semantics, "identToStr($hello)");
            assert!(
                ident_to_str.contains("\"$hello\""),
                "Ident to_string: {ident_to_str}"
            );

            let ident_from_str = run_program(&mut semantics, r#"identFromStr("$world")"#);
            assert!(
                ident_from_str.contains("SortIdent") && ident_from_str.contains("\"$world\""),
                "Ident from_string: {ident_from_str}"
            );

            let ident_inferred = run_program(&mut semantics, r#"identInferred("$inferred")"#);
            assert!(
                ident_inferred.contains("SortIdent") && ident_inferred.contains("\"$inferred\""),
                "Ident inferred from_string: {ident_inferred}"
            );

            let ident_bang = run_program(&mut semantics, "identBang($abc)");
            assert!(
                ident_bang.contains("\"$abc!\""),
                "Ident to_string + operator: {ident_bang}"
            );

            let ident_rt = run_program(&mut semantics, r#"identRoundTrip("$foo")"#);
            assert!(
                ident_rt.contains("\"$foo:$foo\""),
                "Ident deduplicated round-trip: {ident_rt}"
            );

            let tag_to_str = run_program(&mut semantics, "tagToStr(@tag)");
            assert!(
                tag_to_str.contains("\"@tag\""),
                "Tag to_string: {tag_to_str}"
            );
        })
        .unwrap()
        .join()
        .unwrap();

    // Verify kink-native admission & declaration census pass on the emitted K definition.
    #[cfg(feature = "kink")]
    {
        let kink_dir = temporary.path().join("kink");
        fs::create_dir_all(kink_dir.join("cases")).unwrap();
        fs::write(kink_dir.join("cases/t1.prog"), "identToStr($hello)\n").unwrap();
        fs::write(
            kink_dir.join("FLOW.toml"),
            format!(
                "[spec]\nkrs = {{ package = \"{package}\", definition = \"main\" }}\n\n\
                 [[program]]\nid = \"t1\"\nfile = \"cases/t1.prog\"\n"
            ),
        )
        .unwrap();
        let kink_check = run_krs(
            temporary.path(),
            &manifest,
            &["kink", "check", "--package", package, "--definition", "main"],
        );
        let document: serde_json::Value = serde_json::from_slice(&kink_check.stdout)
            .unwrap_or_else(|error| {
                panic!(
                    "kink check invalid json ({error}):\nstdout:\n{}\nstderr:\n{}",
                    String::from_utf8_lossy(&kink_check.stdout),
                    String::from_utf8_lossy(&kink_check.stderr),
                )
            });
        assert!(
            kink_check.status.success(),
            "krs kink check (including kink-native census) failed:\n{document:#}\nstderr:\n{}",
            String::from_utf8_lossy(&kink_check.stderr),
        );
        assert_eq!(
            document["spec"]["outcome"], "admitted",
            "expected kink-native admission + natural census:\n{document:#}"
        );
        // Also run `krs kink coverage` to exercise native execution + lifting on token builtins.
        let kink_cov = run_krs(
            temporary.path(),
            &manifest,
            &["kink", "coverage", "--package", package, "--definition", "main"],
        );
        let cov_doc: serde_json::Value = serde_json::from_slice(&kink_cov.stdout)
            .unwrap_or_else(|error| {
                panic!(
                    "kink coverage invalid json ({error}):\nstdout:\n{}\nstderr:\n{}",
                    String::from_utf8_lossy(&kink_cov.stdout),
                    String::from_utf8_lossy(&kink_cov.stderr),
                )
            });
        assert!(
            kink_cov.status.success(),
            "krs kink coverage failed:\n{cov_doc:#}\nstderr:\n{}",
            String::from_utf8_lossy(&kink_cov.stderr),
        );
        assert_eq!(
            cov_doc["spec"]["outcome"], "admitted",
            "expected kink coverage admitted:\n{cov_doc:#}"
        );
    }
}

#[test]
#[expect(clippy::too_many_lines)]
fn token_builtins_reject_hooked_non_token_parametric_and_ambiguous_sorts() {
    let cases = [
        (
            "from_string_int",
            r#"
use k::builtin::{Int, KSequence, string, token};
use k::Term;

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<Int>;

k::equations! {
    for Bad;
    bad: s => token::from_string::<Int>(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("1")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_string",
            r#"
use k::builtin::{KSequence, string, token};
use k::Term;

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<string::String>;

k::equations! {
    for Bad;
    bad: s => token::from_string::<string::String>(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("a")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_bytes",
            r#"
use k::builtin::{Bytes, KSequence, string, token};
use k::Term;

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<Bytes>;

k::equations! {
    for Bad;
    bad: s => token::from_string::<Bytes>(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("a")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "to_string_int",
            r"
use k::builtin::{Int, KSequence, string, token};
use k::Term;

#[k::function(total, internal)]
pub fn Bad(n: Term<Int>) -> Term<string::String>;

k::equations! {
    for Bad;
    bad: n => token::to_string(n);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad(1)] } } }
",
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_constructor_sort",
            r#"
use k::builtin::{Int, KSequence, string, token};
use k::{KResult, Term};

k::sorts! { Boxed; }

#[k::constructors(sort = Boxed, result = KResult)]
pub enum BoxedSyntax {
    #[k::syntax("box({n})")]
    Wrap { n: Int },
}

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<Boxed>;

k::equations! {
    for Bad;
    bad: s => token::from_string::<dyn BoxedSort>(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("a")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "to_string_constructor_sort",
            r#"
use k::builtin::{Int, KSequence, string, token};
use k::{KResult, Term};

k::sorts! { Boxed; }

#[k::constructors(sort = Boxed, result = KResult)]
pub enum BoxedSyntax {
    #[k::syntax("box({n})")]
    Wrap { n: Int },
}

#[k::function(total, internal)]
pub fn Bad(b: Term<Boxed>) -> Term<string::String>;

k::equations! {
    for Bad;
    bad: b => token::to_string(b);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad(BoxedSyntax::Wrap(1))] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_ambiguous_supersort",
            r#"
use k::builtin::{KSequence, string, token};
use k::Term;

#[k::token(regex = r"[a-z]+")]
pub struct Ident(pub String);

k::sorts! {
    Exp;
    impl Exp for Ident;
}

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<Exp>;

k::equations! {
    for Bad;
    bad: s => token::from_string(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("a")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_ambiguous_no_expected_sort",
            r#"
use k::builtin::{Bool, KSequence, kequal, string, token};
use k::Term;

#[k::token(regex = r"[a-z]+")]
pub struct Ident(pub String);

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>, x: Term<Ident>) -> Term<Bool>;

k::equations! {
    for Bad;
    bad: (s, x) => kequal::eq(token::from_string(s), x);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("a", k::lexeme!(Ident, "a"))] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_float",
            r#"
use k::builtin::{Float, KSequence, string, token};
use k::Term;

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<Float>;

k::equations! {
    for Bad;
    bad: s => token::from_string::<Float>(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("1.0")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_bool",
            r#"
use k::builtin::{Bool, KSequence, string, token};
use k::Term;

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<Bool>;

k::equations! {
    for Bad;
    bad: s => token::from_string::<Bool>(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("true")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "to_string_in_pattern_rejected",
            r#"
use k::builtin::{KSequence, string, token};
use k::Term;

#[k::token(regex = r"[a-z]+")]
pub struct Ident(pub String);

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<string::String>;

k::equations! {
    for Bad;
    bad: token::to_string::<Ident>(x) => "ok";
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("a")] } } }
"#,
            "krs::analysis::function-in-pattern",
        ),
        (
            "to_string_subsort_rejected",
            r##"
use k::builtin::{KSequence, string, token};
use k::Term;

k::sorts! {
    SuperTok;
    SubTok: SuperTok;
}

#[k::token(regex = r"@[a-z]+")]
pub type SuperTokLex = SuperTok;

#[k::token(regex = r"#[a-z]+")]
pub type SubTokLex = SubTok;

#[k::function(total, internal)]
pub fn Bad(x: Term<SubTok>) -> Term<string::String>;

k::equations! {
    for Bad;
    bad: x => token::to_string::<dyn SuperTokSort>(x);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad(k::lexeme!(SubTok, "#a"))] } } }
"##,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "to_string_super_token_with_subsort_rejected",
            r##"
use k::builtin::{KSequence, string, token};
use k::Term;

k::sorts! {
    SuperTok;
    SubTok: SuperTok;
}

#[k::token(regex = r"@[a-z]+")]
pub type SuperTokLex = SuperTok;

#[k::token(regex = r"#[a-z]+")]
pub type SubTokLex = SubTok;

#[k::function(total, internal)]
pub fn ReadSuper(x: Term<SuperTok>) -> Term<string::String>;

k::equations! {
    for ReadSuper;
    read_super: x => token::to_string(x);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![ReadSuper(k::lexeme!(SubTok, "#a"))] } } }
"##,
            "krs::analysis::invalid-token-sort",
        ),
        (
            "from_string_sort_parameter_rejected",
            r#"
use k::builtin::{KSequence, string, token};
use k::Term;

#[k::function(total, internal)]
pub fn Bad<S>(s: Term<string::String>) -> Term<S> {
    token::from_string::<S>(s)
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("a")] } } }
"#,
            "krs::",
        ),
        (
            "to_string_wrong_token_sort_rejected",
            r#"
use k::builtin::{KSequence, string, token};
use k::Term;

#[k::token(regex = r"\$[a-z]+")]
pub struct Ident(pub String);

#[k::token(regex = r"@[a-z]+")]
pub struct Tag(pub String);

#[k::function(total, internal)]
pub fn Bad(x: Term<Ident>) -> Term<string::String>;

k::equations! {
    for Bad;
    bad: x => token::to_string::<Tag>(x);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad(k::lexeme!(Ident, "$a"))] } } }
"#,
            "krs::analysis::",
        ),
        (
            "from_string_non_string_arg_rejected",
            r#"
use k::builtin::{Int, KSequence, token};
use k::Term;

#[k::token(regex = r"\$[a-z]+")]
pub struct Ident(pub String);

#[k::function(total, internal)]
pub fn Bad(n: Term<Int>) -> Term<Ident>;

k::equations! {
    for Bad;
    bad: n => token::from_string::<Ident>(n);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad(42)] } } }
"#,
            "krs::analysis::",
        ),
        (
            "spec_only_token_sort_rejected",
            r#"
use k::builtin::{KSequence, string, token};
use k::Term;

k::sorts! {
    SpecTok;
}

#[k::spec_module(name = "ORG-KRS-TOKEN-REJECT-SPEC", imports = [crate])]
mod spec_only_tokens {
    #[k::token(regex = r"~[a-z]+")]
    pub type SpecTokLex = super::SpecTok;
}

#[k::function(total, internal)]
pub fn Bad(s: Term<string::String>) -> Term<SpecTok>;

k::equations! {
    for Bad;
    bad: s => token::from_string::<dyn SpecTokSort>(s);
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![Bad("~a")] } } }
"#,
            "krs::analysis::invalid-token-sort",
        ),
    ];

    for (name, source, expected_code) in cases {
        let temporary = temp_dir();
        let package = format!("krs-cli-{name}-fixture");
        let manifest = write_package(
            temporary.path(),
            &package,
            "ORG-KRS-TOKEN-REJECT",
            true,
            source,
        );
        let output = run_krs(
            temporary.path(),
            &manifest,
            &["check", "--package", &package, "--definition", "main"],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "{name} unexpectedly succeeded:\n{stderr}"
        );
        assert!(
            stderr.contains(expected_code),
            "{name}: expected {expected_code}, got:\n{stderr}"
        );
    }
}

/// Regression tests for C1 (collection lookup projection guards under `token::to_string` /
/// `token::from_string`) and M3 (`let x: Ident = token::from_string(s)` inference).
#[test]
#[expect(clippy::too_many_lines)]
fn token_conversions_preserve_collection_projection_guards_and_let_ascription() {
    // 1. Unguarded `token::to_string(m[k])` and `token::from_string::<Ident>(m[k])` in total
    //    functions must be rejected by `krs::analysis::total-without-value` (not suppressed).
    let unguarded_cases = [
        (
            "unguarded_map_to_string",
            r#"
use k::builtin::{Int, KSequence, Map, string, token};
use k::Term;

#[k::token(regex = r"\$[a-z]+")]
pub struct Ident(pub String);

#[k::function(total, internal)]
pub fn ReadMap(m: Term<Map>, k: Term<Int>) -> Term<string::String>;

k::equations! {
    for ReadMap;
    #[k::requires(m.contains_key(k))]
    read_one: (m, k) => token::to_string::<Ident>(m[k]);
    #[k::equation(owise)]
    read_other: (_, _) => "";
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![ReadMap(k::map![], 0)] } } }
"#,
        ),
        (
            "unguarded_map_from_string",
            r#"
use k::builtin::{Int, KSequence, Map, token};
use k::Term;

#[k::token(regex = r"\$[a-z]+")]
pub struct Ident(pub String);

#[k::function(total, internal)]
pub fn ParseMap(m: Term<Map>, k: Term<Int>) -> Term<Ident>;

k::equations! {
    for ParseMap;
    #[k::requires(m.contains_key(k))]
    parse_one: (m, k) => token::from_string::<Ident>(m[k]);
    #[k::equation(owise)]
    parse_other: (_, _) => k::lexeme!(Ident, "$none");
}

#[k::configuration]
pub struct Machine { #[k::cell] pub k: KSequence }
impl Machine { #[k::init] pub fn init() -> Self { Self { k: k::k![ParseMap(k::map![], 0)] } } }
"#,
        ),
    ];
    for (name, source) in unguarded_cases {
        let temporary = temp_dir();
        let package = format!("krs-cli-{name}-fixture");
        let manifest = write_package(
            temporary.path(),
            &package,
            "ORG-KRS-TOKEN-GUARD-REJECT",
            true,
            source,
        );
        let output = run_krs(
            temporary.path(),
            &manifest,
            &["check", "--package", &package, "--definition", "main"],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "{name} unexpectedly succeeded:\n{stderr}"
        );
        assert!(
            stderr.contains("krs::analysis::total-without-value"),
            "{name}: expected total-without-value, got:\n{stderr}"
        );
    }

    // 2. Guarded total function + rule `requires` projection guard + `let x: Ident = token::from_string(s)`.
    let source = r#"
use k::builtin::{Bool, Int, KSequence, Map, string, token};
use k::{KResult, Term};

#[k::token(regex = r"\$[a-z]+")]
pub struct Ident(pub String);

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for Bool;
    impl Value for string::String;
    impl Exp for Ident;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("letIdent({s})")]
    LetIdent { s: string::String },
    #[k::syntax("guardedLookup({n})")]
    GuardedLookup { n: Int },
    #[k::syntax("safeRead({n})")]
    SafeRead { n: Int },
}

#[k::function(total, internal)]
pub fn SafeReadMap(m: Term<Map>, key: Term<Int>) -> Term<string::String>;

k::equations! {
    for SafeReadMap;
    #[k::requires(m.contains_key(key) && k::is!(Ident, m[key]))]
    present: (m, key) => token::to_string::<Ident>(m[key]);
    #[k::equation(owise)]
    absent: (_, _) => "missing";
}

#[k::function(total, internal)]
pub fn ViaLet(s: Term<string::String>) -> Term<string::String>;

k::equations! {
    for ViaLet;
    via_let: s => {
        let x: Ident = token::from_string(s);
        token::to_string(x)
    };
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub store: Map,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Exp) -> Self {
        Self {
            k: k::k![pgm],
            store: k::map![1 -> k::lexeme!(Ident, "$ok"), 2 -> 99],
        }
    }
}

k::rules! {
    for Machine;
    use ExpSyntax::*;

    do_let: { k: [LetIdent(s), ..] } => { k: [ViaLet(s), ..] };
    do_safe: { k: [SafeRead(n), ..], store: m } => { k: [SafeReadMap(m, n), ..], store: m };
    #[k::requires(token::to_string::<Ident>(m[n]) == "$ok")]
    do_guarded: { k: [GuardedLookup(n), ..], store: m } => { k: [true, ..], store: m };
}
"#;
    let temporary = temp_dir();
    let package = "krs-cli-token-guards-let-fixture";
    let manifest = write_package(
        temporary.path(),
        package,
        "ORG-KRS-TOKEN-GUARDS-LET",
        true,
        source,
    );
    let (emitted_k, definition) = emit_and_compile(temporary.path(), &manifest, package);
    assert!(
        emitted_k.contains("isIdent("),
        "expected isIdent projection guard in emitted K:\n{emitted_k}"
    );
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let mut semantics = Semantics::compile(&definition).unwrap();
            let via_let = run_program(&mut semantics, r#"letIdent("$hi")"#);
            assert!(via_let.contains("\"$hi\""), "let ascription: {via_let}");

            let safe_ok = run_program(&mut semantics, "safeRead(1)");
            assert!(safe_ok.contains("\"$ok\""), "safeRead hit: {safe_ok}");

            let safe_wrong_sort = run_program(&mut semantics, "safeRead(2)");
            assert!(
                safe_wrong_sort.contains("\"missing\""),
                "safeRead wrong sort: {safe_wrong_sort}"
            );

            let guarded_hit = run_program(&mut semantics, "guardedLookup(1)");
            assert!(
                guarded_hit.contains("\"true\""),
                "guardedLookup hit: {guarded_hit}"
            );

            // Key 2 holds Int `99`, not `Ident`, so `isIdent` guard prevents match.
            let guarded_miss = run_program(&mut semantics, "guardedLookup(2)");
            assert!(
                !guarded_miss.contains("\"true\""),
                "guardedLookup wrong sort: {guarded_miss}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Regression tests for C2 (`#[k::config_var(default = token::from_string::<Ident|Id>(..))]`),
/// H1 (loose `k::claims!` using user token conversions emits non-private conversion), and L2
/// (no redundant `imports ID-SYNTAX` beside `imports ID`).
#[test]
#[expect(clippy::too_many_lines)]
fn token_conversions_in_input_defaults_and_loose_claims() {
    const SOURCE: &str = r#"
use k::builtin::{Id, KSequence, string, token};
use k::KResult;

#[k::token(regex = r"\$[a-z]+")]
pub struct Ident(pub String);

#[k::token(regex = r"@[a-z]+")]
pub struct Tag(pub String);

k::sorts! {
    Exp;
    Value: Exp + KResult;
    impl Value for string::String;
    impl Exp for Id;
    impl Exp for Ident;
    impl Exp for Tag;
}

#[k::constructors(sort = Exp, result = KResult)]
pub enum ExpSyntax {
    #[k::syntax("readDefaults")]
    ReadDefaults(),
    #[k::syntax("readTag({t})")]
    ReadTag { t: Tag },
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub ident: Ident,
    #[k::cell]
    pub id: Id,
}

impl Machine {
    #[k::init]
    pub fn init(
        #[k::config_var(name = "PGM", main)] pgm: Exp,
        #[k::config_var(name = "DEF_IDENT", default = token::from_string::<Ident>("$def"))]
        ident: Ident,
        #[k::config_var(name = "DEF_ID", default = token::from_string::<Id>("def_id"))]
        id: Id,
    ) -> Self {
        Self {
            k: k::k![pgm],
            ident,
            id,
        }
    }
}

k::rules! {
    for Machine;
    use ExpSyntax::*;

    read_defaults: { k: [ReadDefaults(), ..], ident: x, id: y }
        => { k: [token::to_string(x) + ":" + token::to_string(y), ..], ident: x, id: y };
    read_tag: { k: [ReadTag(t), ..] } => { k: [token::to_string(t), ..] };
}

k::claims! {
    for Machine;
    use ExpSyntax::*;

    #[k::claim(one_path)]
    claim_tag_round_trip: {
        k: [ReadTag(token::from_string::<Tag>("@claim"))],
        ident: x,
        id: y
    } => {
        k: ["@claim"],
        ident: x,
        id: y
    };
}
"#;
    let temporary = temp_dir();
    let package = "krs-cli-token-defaults-claims-fixture";
    let manifest = write_package(
        temporary.path(),
        package,
        "ORG-KRS-TOKEN-DEFAULTS-CLAIMS",
        true,
        SOURCE,
    );
    let check = run_krs(
        temporary.path(),
        &manifest,
        &[
            "check",
            "--profile",
            "strict",
            "--package",
            package,
            "--definition",
            "main",
        ],
    );
    assert!(
        check.status.success(),
        "strict check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );
    let (emitted_k, definition) = emit_and_compile(temporary.path(), &manifest, package);
    assert!(emitted_k.contains("imports ID\n"), "{emitted_k}");
    // L2: The main semantics module importing `ID` should not also emit redundant `imports ID-SYNTAX`.
    let main_mod = emitted_k
        .split("module ORG-KRS-TOKEN-DEFAULTS-CLAIMS\n")
        .nth(1)
        .and_then(|rest| rest.split("endmodule").next())
        .expect("main module in emitted K");
    assert!(
        main_mod.contains("imports ID\n") && !main_mod.contains("imports ID-SYNTAX\n"),
        "expected `imports ID` without redundant `imports ID-SYNTAX`:\n{main_mod}"
    );
    // H1: `Tag`'s synthesized `STRING.string2token` conversion is used in a loose claim (emitted in
    // `<MAIN>-SPEC`), so it MUST NOT be `private`.
    let tag_from_line = emitted_k
        .lines()
        .find(|line| line.contains("syntax Tag ::=") && line.contains("hook(STRING.string2token)"))
        .unwrap_or_else(|| panic!("expected synthesized Tag string2token:\n{emitted_k}"));
    assert!(
        !tag_from_line.contains("private"),
        "loose-claim token conversion must not be private: {tag_from_line}"
    );

    // Execute with defaults unbound to verify `DEF_IDENT` and `DEF_ID` defaults evaluate natively.
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let mut semantics = Semantics::compile(&definition).unwrap();
            let result = run_program(&mut semantics, "readDefaults");
            assert!(
                result.contains("\"$def:def_id\""),
                "expected evaluated token input defaults: {result}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Regression test for C3: multi-crate `ConfigurationSplit` where a dependency crate declares
/// a `#[k::token]` sort + cell group (forcing `MAIN-CONFIGURATION`) and a transitive non-reaching
/// leaf crate declares another `#[k::token]` sort, both used in `main`'s configuration.
#[test]
#[expect(clippy::too_many_lines)]
fn token_conversions_across_multi_crate_configuration_split() {
    let temporary = temp_dir();
    let root = temporary.path();
    let krs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../krs")
        .canonicalize()
        .unwrap();
    let krs_literal = serde_json::to_string(krs.to_str().unwrap()).unwrap();

    // Workspace root Cargo.toml
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"leaf\", \"dep\", \"app\"]\nresolver = \"2\"\n",
    )
    .unwrap();

    // 1. `leaf`: pure non-reaching dependency declaring `LeafTok`
    fs::create_dir_all(root.join("leaf/src")).unwrap();
    fs::write(
        root.join("leaf/Cargo.toml"),
        format!(
            "[package]\nname = \"tok-split-leaf\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
             [dependencies]\nk = {{ package = \"krs\", path = {krs_literal} }}\n\n\
             [package.metadata.krs]\nk-namespace = \"ORG-TOK-SPLIT-LEAF\"\n\n\
             [package.metadata.krs.definitions.main]\n"
        ),
    )
    .unwrap();
    fs::write(
        root.join("leaf/src/lib.rs"),
        r#"
#[k::token(regex = r"@[a-z]+")]
pub struct LeafTok(pub String);
"#,
    )
    .unwrap();

    // 2. `dep`: reaching dependency declaring `Ident` + `Core` cell group + rule `for Core`
    fs::create_dir_all(root.join("dep/src")).unwrap();
    fs::write(
        root.join("dep/Cargo.toml"),
        format!(
            "[package]\nname = \"tok-split-dep\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
             [dependencies]\nk = {{ package = \"krs\", path = {krs_literal} }}\n\
             tok-split-leaf = {{ path = \"../leaf\" }}\n\n\
             [package.metadata.krs]\nk-namespace = \"ORG-TOK-SPLIT-DEP\"\n\n\
             [package.metadata.krs.definitions.main]\n"
        ),
    )
    .unwrap();
    fs::write(
        root.join("dep/src/lib.rs"),
        r#"
use k::builtin::{KSequence, string, token};
use k::KResult;
pub use tok_split_leaf::LeafTok;

#[k::token(regex = r"\$[a-z]+")]
pub struct Ident(pub String);

k::sorts! {
    Cmd;
    Value: Cmd + KResult;
    impl Value for string::String;
    impl Cmd for Ident;
    impl Cmd for LeafTok;
}

#[k::constructors(sort = Cmd, result = KResult)]
pub enum CmdSyntax {
    #[k::syntax("show")]
    Show(),
}

#[k::cell]
pub struct Core {
    #[k::cell]
    pub k: KSequence,
    #[k::cell]
    pub ident: Ident,
    #[k::cell]
    pub leaf: LeafTok,
}

k::rules! {
    for Core;
    use CmdSyntax::*;

    show: { k: [Show(), ..], ident: x, leaf: y }
        => { k: [token::to_string(x) + ":" + token::to_string(y), ..], ident: x, leaf: y };
}
"#,
    )
    .unwrap();

    // 3. `app`: main definition holding `Core` and calling `token::from_string` on BOTH
    //    `dep::Ident` (in `split.reaching`) and `dep::LeafTok` (transitive non-reaching `leaf`)
    //    inside `Machine::init`.
    fs::create_dir_all(root.join("app/src")).unwrap();
    fs::write(
        root.join("app/Cargo.toml"),
        format!(
            "[package]\nname = \"tok-split-app\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
             [dependencies]\nk = {{ package = \"krs\", path = {krs_literal} }}\n\
             tok-split-dep = {{ path = \"../dep\" }}\n\n\
             [package.metadata.krs]\nk-namespace = \"ORG-TOK-SPLIT-APP\"\nprofile = \"strict\"\n\n\
             [package.metadata.krs.definitions.main]\n"
        ),
    )
    .unwrap();
    fs::write(
        root.join("app/src/lib.rs"),
        r#"
use k::builtin::token;
use tok_split_dep::{Cmd, Core, Ident, LeafTok};

#[k::configuration]
pub struct Machine {
    #[k::cell(nested)]
    pub core: Core,
}

impl Machine {
    #[k::init]
    pub fn init(#[k::config_var(name = "PGM", main)] pgm: Cmd) -> Self {
        Self {
            core: Core {
                k: k::k![pgm],
                ident: token::from_string::<Ident>("$boot"),
                leaf: token::from_string::<LeafTok>("@leaf"),
            },
        }
    }
}
"#,
    )
    .unwrap();

    let manifest = root.join("Cargo.toml");
    let emitted = root.join("emitted");
    let target = shared_fixture_target();
    let mut process = krs_command!();
    fixture_build_env(&mut process, target.path());
    let output = process
        .current_dir(root)
        .args(["emit-k", "--ir", "--manifest-path"])
        .arg(&manifest)
        .args([
            "--package",
            "tok-split-app",
            "--definition",
            "main",
            "--dependency",
            "tok-split-dep:main",
            "--dependency",
            "tok-split-leaf:main",
            "--output",
        ])
        .arg(&emitted)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "multi-crate ConfigurationSplit emit-k failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let emitted_k = fs::read_to_string(emitted.join("definition.k")).unwrap();
    assert!(
        emitted_k.contains("module ORG-TOK-SPLIT-APP-CONFIGURATION\n"),
        "expected split configuration module:\n{emitted_k}"
    );
    let definition: DefinitionIr =
        serde_json::from_slice(&fs::read(emitted.join("definition-ir.json")).unwrap()).unwrap();
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let mut semantics = Semantics::compile(&definition).unwrap();
            let shown = run_program(&mut semantics, "show");
            assert!(
                shown.contains("\"$boot:@leaf\""),
                "multi-crate ConfigurationSplit execution: {shown}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
