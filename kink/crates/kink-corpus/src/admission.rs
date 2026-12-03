//! Ordered corpus refusals. The baseline check has no candidate to execute.

use crate::{
    InputAssembler, InputGrammar, LoadedSource, ProgramSource, SourceFile, TestInputSpec,
    assemble_input_with,
    manifest::{
        BELOW_FLOOR, CorpusInput, CorpusManifest, DefinitionSpec, RefusedCase, case_applies,
        normalized, path_in_case,
    },
};
use k_rust::{
    backend::Backend,
    builtin,
    kast::identifier::{decode_sort_name, label_or_name},
    kompile::{CompilationBackend, CompileOptions},
    kore::{ast::Pattern, codec::from_value},
    outer::{LoadOptions, ResolvedSource, SourceResolver},
};
use kink_campaign::{Campaign, CampaignFailureKind, CampaignOptions, TestCase, run_campaign_multi};
use kink_native::{
    CensusClass, CensusError, CensusVerdict, DeclarationCensus, NativeValidator,
    ValidatedDefinition,
    bridge::validate_test_initial_state,
    declaration_census,
    execution::SolverProfile,
    representation::{RepresentationError, validate_representation},
};
use kink_patch::{
    Baseline, Discovery, SelectionPolicy, SemanticInput, canonical_json, select, sha256,
};
use kink_pattern::ExecutionTerminalKind;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Component, Path, PathBuf},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmissionRefusal {
    pub stage: String,
    pub reason: String,
    pub detail: String,
}
impl AdmissionRefusal {
    fn new(stage: &str, reason: &str, detail: impl ToString) -> Self {
        Self {
            stage: stage.into(),
            reason: reason.into(),
            detail: detail.to_string(),
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KompileWarning {
    pub code: String,
    pub message: String,
}
#[derive(Clone, Debug)]
pub struct AdmissionRecord {
    pub definition: String,
    pub refusal: Option<AdmissionRefusal>,
    pub files: Vec<SourceFile>,
    pub census: Option<DeclarationCensus>,
    pub representation: Option<Value>,
    /// Compile fidelity only; no admission decision reads this list.
    pub kompile_warnings: Option<Vec<KompileWarning>>,
    /// The hook modules the definition is declared to be run with, each by the path it was read
    /// from (`name`) and its identity (`sha256`: the SHA-256 of its bytes, which is
    /// `k_rust_hook_validate::Identity` and the digest `krust --hook-module` reports, since the
    /// validator admits only a module whose bytes are already stripped). A module computes the
    /// values of the hooks its namespace serves, so a verdict about the definition is about it
    /// too, and the record names it. Empty for a definition without modules (every corpus
    /// manifest's), whose record then has no `hook_modules` member.
    pub hook_modules: Vec<SourceFile>,
}
impl AdmissionRecord {
    /// An empty record for `definition`: no refusal and no stage output yet.
    pub fn new(definition: &str) -> Self {
        Self {
            definition: definition.into(),
            refusal: None,
            files: Vec::new(),
            census: None,
            representation: None,
            kompile_warnings: None,
            hook_modules: Vec::new(),
        }
    }
    /// The record as documents print it and the store holds it (`runner::stored_admission`).
    /// `hook_modules` is a member only when there are modules, sorted by identity then path, so
    /// the declared order does not change the record, and a record without modules has the text
    /// it had before modules existed.
    pub fn value(&self) -> Value {
        let mut value = self.base_value();
        if !self.hook_modules.is_empty() {
            let mut modules = self
                .hook_modules
                .iter()
                .map(|module| (module.sha256.to_string(), module.name.clone()))
                .collect::<Vec<_>>();
            modules.sort();
            value["hook_modules"] = modules
                .into_iter()
                .map(|(sha256, name)| json!({"name": name, "sha256": sha256}))
                .collect();
        }
        value
    }
    fn base_value(&self) -> Value {
        json!({"definition": self.definition, "outcome": if self.refusal.is_some() { "refused" } else { "admitted" },
            "stage": self.refusal.as_ref().map(|r| &r.stage), "reason": self.refusal.as_ref().map(|r| &r.reason), "detail": self.refusal.as_ref().map(|r| &r.detail),
            "files": self.files.iter().map(|f| json!({"name": f.name, "sha256": f.sha256.to_string()})).collect::<Vec<_>>(),
            "census": self.census.as_ref().map(DeclarationCensus::value), "representation": self.representation,
            "kompile_warnings": self.kompile_warnings.as_ref().map(|w| w.iter().map(|d| json!({"code":d.code,"message":d.message})).collect::<Vec<_>>())})
    }
    pub fn text(&self) -> String {
        canonical_json(&self.value())
    }
}
#[derive(Clone, Debug)]
pub struct AdmittedDefinition {
    pub loaded: LoadedSource,
    pub semantic_input: SemanticInput,
    pub compiled: ValidatedDefinition,
    /// The validator `compiled` came from (`loaded`'s baseline under `CompileOptions::default()`),
    /// with its baseline compile memoised, so the campaign compiles the baseline no more (re-pin
    /// L1-4; the runner bound a fresh validator and compiled it again).
    pub validator: NativeValidator,
    pub tests: Vec<TestCase>,
}
#[derive(Clone, Debug)]
pub struct AdmissionResult {
    pub record: AdmissionRecord,
    pub admitted: Option<AdmittedDefinition>,
}

/// The semantic-input stage, shared by admission and callers validating artifact text.
pub fn check_semantic_input(text: &str) -> Result<SemanticInput, AdmissionRefusal> {
    let (input, _) = SemanticInput::read(text)
        .map_err(|e| AdmissionRefusal::new("semantic-input", "non-canonical", e))?;
    if input.text() != text {
        return Err(AdmissionRefusal::new(
            "semantic-input",
            "non-canonical",
            "SemanticInput bytes differ",
        ));
    }
    Ok(input)
}
/// Admit the named definition of an immutable, validated manifest.
pub fn admit_definition(
    manifest: &CorpusManifest,
    definition_id: &str,
    workspace: &Path,
) -> AdmissionResult {
    let mut record = AdmissionRecord::new(definition_id);
    let result = manifest
        .definitions
        .iter()
        .find(|d| d.id == definition_id)
        .ok_or_else(|| {
            AdmissionRefusal::new(REFUSED_CASE_STAGE, "other", "definition is not listed")
        })
        .and_then(|d| admit(manifest, d, workspace, &mut record));
    match result {
        Ok(admitted) => AdmissionResult {
            record,
            admitted: Some(admitted),
        },
        Err(refusal) => {
            record.refusal = Some(refusal);
            AdmissionResult {
                record,
                admitted: None,
            }
        }
    }
}
fn admit(
    manifest: &CorpusManifest,
    d: &DefinitionSpec,
    workspace: &Path,
    record: &mut AdmissionRecord,
) -> Result<AdmittedDefinition, AdmissionRefusal> {
    check_refused_cases(
        &manifest.refused_cases,
        &workspace.join(&d.root.path).join(&d.entry),
        |case| case_applies(d, case),
    )?;
    if d.requires_profile
        .is_some_and(|p| p != SolverProfile::BUILD)
    {
        return Err(AdmissionRefusal::new(
            "profile",
            "profile",
            "definition requires z3",
        ));
    }
    let (loaded, input_texts) = pinned_load(d, workspace, record)?;
    // Every file the load read, not only the entry (corpus-scale CS-12 review 1, flow F-16):
    // a wrapper entry cannot bring a below-floor source in by a require or an include dir.
    // The record's file list holds the definition sources and the file-backed test inputs
    // (program files and kore_state files), so both are checked; the resume binding
    // (cli.rs `verify_sources`) checks the same set (flow F-17).
    check_loaded_refused_cases(
        &manifest.refused_cases,
        Path::new(&d.root.path),
        &loaded.root,
        &record.files,
    )?;
    let semantic_input = check_loaded_semantic_input(&loaded)?;
    let validator = NativeValidator::bind(loaded.baseline.clone(), CompileOptions::default());
    let compiled = compile_definition(&validator, record)?;
    let mut backend = input_backend(&compiled, &d.main_module)?;
    plain_one_value_refusal(&mut backend)?;
    // One grammar and one assembler serve every program of the definition, built on the first
    // (`InputAssembler::assemble` gives what a fresh assembly gives).
    let grammar = std::cell::OnceCell::new();
    let mut assembler = None;
    let mut tests = Vec::new();
    for test in &d.tests {
        let (initial_state, start_readings) = match &test.input {
            CorpusInput::Program(spec) => {
                let text = spec.program.as_ref().map(|program| match program {
                    ProgramSource::File(file) => input_texts[file].as_str(),
                    ProgramSource::Text(text) => text.as_str(),
                });
                let grammar = grammar
                    .get_or_init(|| InputGrammar::prepare(&loaded, Some(&compiled)))
                    .as_ref()
                    .map_err(|e| input_refusal(e.clone()))?;
                assembler
                    .get_or_insert_with(|| InputAssembler::new(grammar))
                    .assemble_start(
                        text.map(|text| (text, spec.start_sort.as_deref())),
                        &spec.variables,
                    )
                    .map(|start| (start.pattern, start.content_readings))
                    .map_err(input_refusal)?
            }
            CorpusInput::KoreState { file, .. } => {
                // kink-patch `parse_json`: a concrete state nests two JSON levels per KORE level,
                // so serde_json's limit of 128 refused a state about 64 levels deep, a list of a
                // few dozen elements, as an unparsable input (re-pin L1-3-fix-2). A state deeper
                // than kink's limit is refused as such (`too-deep`), not as unparsable, and a
                // state whose parse needs a stack the host refuses as the host's limit
                // (`host-stack-refused`), never as a fault of the input (re-pin L1-3-tail, review
                // L1-3-fix-2-1 D1).
                let value = kink_patch::parse_json(&input_texts[file])
                    .map_err(|e| AdmissionRefusal::new("inputs", kore_input_reason(&e), e))?;
                (
                    from_value(&value).map_err(|e| AdmissionRefusal::new("inputs", "parse", e))?,
                    Vec::new(),
                )
            }
        };
        check_initial_state(&mut backend, &initial_state)?;
        tests.push(TestCase {
            start_readings,
            id: test.id.clone(),
            initial_state,
            oracles: test.oracles.clone(),
        });
    }
    baseline_only(manifest, d, &validator, &tests)?;
    Ok(AdmittedDefinition {
        loaded,
        semantic_input,
        compiled,
        validator,
        tests,
    })
}

/// The admission stage that refuses a definition the manifest lists as a refused case (its id,
/// or a conformance case directory that encloses its entry or a file its load reads), with the
/// case's reason and citation; also the stage of a definition id the manifest does not list.
/// A refused case is not an exclusion: kink's exclusions are runs that are no evidence
/// (kink-native `exclusion`), and a refused case is never admitted, so it has no runs.
pub const REFUSED_CASE_STAGE: &str = "refused-case";

/// The citation every corpus manifest gives for a below-floor case
/// (manifest.rs requires exactly this text for each `BELOW_FLOOR` case).
pub const BELOW_FLOOR_CITATION: &str = "../k-rust-927b9ce6-intake/findings/verify.md section 4";

/// The below-floor cases a corpus manifest must list, in `BELOW_FLOOR` order, for
/// callers that admit a definition without a corpus manifest.
pub fn below_floor_cases() -> Vec<RefusedCase> {
    BELOW_FLOOR
        .iter()
        .map(|case| RefusedCase {
            case: (*case).into(),
            reason: "below-floor".into(),
            citation: BELOW_FLOOR_CITATION.into(),
        })
        .collect()
}

/// Whether `path`, normalized lexically (a leading root is ignored and no link is
/// resolved), lies inside the full conformance case directory `case`: the lexical identity
/// match that `case_applies` makes for a manifest's root and entry.
pub fn path_names_case(path: &Path, case: &str) -> bool {
    let relative = path
        .components()
        .filter(|c| !matches!(c, Component::RootDir | Component::Prefix(_)))
        .collect::<PathBuf>();
    relative
        .to_str()
        .and_then(|p| normalized(p).ok())
        .is_some_and(|parts| path_in_case(&parts, case))
}

/// Refused-case stage: the first refused case that `applies` (the caller's identity match), or
/// whose conformance case directory encloses `path` once links are resolved, refuses with
/// its reason and citation. Only path identities are inspected: an alias cannot hide a
/// below-floor source.
pub fn check_refused_cases(
    cases: &[RefusedCase],
    path: &Path,
    applies: impl Fn(&RefusedCase) -> bool,
) -> Result<(), AdmissionRefusal> {
    for case in cases {
        if applies(case) || resolved_names_case(path, &case.case) {
            return Err(case_refusal(case));
        }
    }
    Ok(())
}

/// Refused-case stage over the files a load read (corpus-scale CS-12 review 1, flow F-16): the
/// first refused case, in list order, whose conformance case directory encloses one of `files`
/// refuses with its reason and citation, exactly as for a refused entry. Each file is named
/// by its logical name under the definition root and is matched both lexically under
/// `lexical_root` (the root as the manifest names it) and once links are resolved under
/// `canonical_root`. A file's name is the one its caller records: a source under the name
/// the load gave it, a kink-corpus test input under its resolved name (its link target
/// stripped of the root), so an input declared inside a case directory that links to a file
/// outside every case directory passes, as its bytes are not below the floor. kink-corpus's
/// admission and resume binding pass the same set (flow F-17): every file admission read,
/// that is the definition's sources and its file-backed test inputs (program files and
/// kore_state files). So there no require, include directory, link or test input can bring a
/// below-floor file into a definition whose entry lies outside every case directory.
/// kink-flow passes its definition's sources only; its program files are not checked here
/// (flow F-17 review 1, minor 1).
pub fn check_loaded_refused_cases(
    cases: &[RefusedCase],
    lexical_root: &Path,
    canonical_root: &Path,
    files: &[SourceFile],
) -> Result<(), AdmissionRefusal> {
    for case in cases {
        if files.iter().any(|file| {
            path_names_case(&lexical_root.join(&file.name), &case.case)
                || resolved_names_case(&canonical_root.join(&file.name), &case.case)
        }) {
            return Err(case_refusal(case));
        }
    }
    Ok(())
}

fn case_refusal(case: &RefusedCase) -> AdmissionRefusal {
    AdmissionRefusal::new(REFUSED_CASE_STAGE, &case.reason, &case.citation)
}

/// Whether `path`, once links are resolved, lies inside the full conformance case directory
/// `case` (false when it cannot be resolved).
fn resolved_names_case(path: &Path, case: &str) -> bool {
    fs::canonicalize(path).ok().is_some_and(|p| {
        let parts = p
            .components()
            .filter_map(|c| match c {
                Component::Normal(n) => n.to_str().map(str::to_owned),
                _ => None,
            })
            .collect::<Vec<_>>();
        path_in_case(&parts, case)
    })
}

/// Semantic-input stage of a loaded definition: its generated SemanticInput must be canonical.
pub fn check_loaded_semantic_input(
    loaded: &LoadedSource,
) -> Result<SemanticInput, AdmissionRefusal> {
    let generated = SemanticInput::of(&loaded.baseline)
        .map_err(|e| AdmissionRefusal::new("semantic-input", "non-canonical", e))?;
    check_semantic_input(generated.text())
}

/// Compile stage, then the representation gate (TB-03) and the declaration census (VI-T13).
/// The kompile warnings, the representation verdict and the census are written to `record`.
pub fn compile_definition(
    validator: &NativeValidator,
    record: &mut AdmissionRecord,
) -> Result<ValidatedDefinition, AdmissionRefusal> {
    compile_definition_with(validator, record, declaration_census)
}

/// [`compile_definition`] whose census of the compiled baseline is `census` instead of
/// kink-native `declaration_census`. `census` must give `declaration_census`'s value for that
/// compile: kink-flow passes a memo of it keyed on every input of the census (re-pin L1-4), and
/// `run --verify` there compares the memo with a census computed here.
pub fn compile_definition_with(
    validator: &NativeValidator,
    record: &mut AdmissionRecord,
    census: impl FnOnce(&ValidatedDefinition) -> Result<DeclarationCensus, CensusError>,
) -> Result<ValidatedDefinition, AdmissionRefusal> {
    let compiled = validator
        .compile_baseline()
        .map_err(|e| AdmissionRefusal::new("compile", "compile-error", e))?;
    let warnings = compiled
        .artifacts()
        .diagnostics
        .iter()
        .map(|d| (format!("{:?}", d.code), d.message.clone()))
        .collect::<std::collections::BTreeSet<_>>();
    record.kompile_warnings = Some(
        warnings
            .into_iter()
            .map(|(code, message)| KompileWarning { code, message })
            .collect(),
    );
    if let Err(e) = validate_representation(&compiled) {
        let clause = match &e {
            RepresentationError::Finding(f) => f.clause.to_string(),
            RepresentationError::KoreParse(_) => "kore-parse".into(),
        };
        record.representation = Some(json!({"refused": clause}));
        return Err(AdmissionRefusal::new("representation", &clause, e));
    }
    record.representation = Some(json!("admitted"));
    let census = census(&compiled)
        .map_err(|e| AdmissionRefusal::new("declaration-census", "census-error", e))?;
    let flagged = (census.verdict() == CensusVerdict::Flagged).then(|| census_detail(&census));
    record.census = Some(census);
    if let Some(detail) = flagged {
        return Err(AdmissionRefusal::new(
            "declaration-census",
            "vi-t13",
            detail,
        ));
    }
    Ok(compiled)
}

/// `text` with each KORE symbol or sort name written as the K name it encodes (KINK-R4 review N3):
/// a token of identifier characters and quotes that starts with `Lbl` is a symbol, decoded by
/// k-rust's [`label_or_name`], and one that starts with `Sort` is a sort, decoded by
/// [`decode_sort_name`]; a token that does not decode, and every other character, is kept. The
/// census records the KORE names (the admission record keeps them); only the detail an author
/// reads beside the K source is rewritten. K's KORE identifier encoding writes every character a
/// K name may hold outside letters and digits as a quoted mnemonic of letters and digits, so an
/// encoded name is one such token.
fn k_names(text: &str) -> String {
    let decode = |token: &str| {
        if token.starts_with("Lbl") {
            label_or_name(token)
        } else if token.starts_with("Sort") {
            decode_sort_name(token).unwrap_or_else(|_| token.to_owned())
        } else {
            token.to_owned()
        }
    };
    let mut out = String::with_capacity(text.len());
    let mut token = String::new();
    for c in text.chars() {
        if c.is_ascii_alphanumeric() || c == '\'' {
            token.push(c);
        } else {
            out.push_str(&decode(&token));
            token.clear();
            out.push(c);
        }
    }
    out.push_str(&decode(&token));
    out
}

/// The most census findings a refusal's detail names; the admission record's `census` holds them
/// all.
const CENSUS_DETAIL_FINDINGS: usize = 8;

/// The detail of a census refusal: the census's findings, each with its rule, symbol, hook,
/// declared signature, what the rule expected and where it is declared, so that an author whose
/// document shows only the refusal (`kink-flow check`) can tell which declaration to fix
/// (GUIDE-USABILITY 1: the detail used to say "see census findings", which that document does
/// not print).
fn census_detail(census: &DeclarationCensus) -> String {
    let findings = census.findings();
    let rule = |class: CensusClass| match class {
        CensusClass::N => "N (sort name)",
        CensusClass::H => "H (signature)",
        CensusClass::C => "C (role)",
        CensusClass::U => "U (unknown hook)",
    };
    let mut detail = format!(
        "{} non-natural declaration finding(s) of the declaration census:",
        findings.len()
    );
    for finding in findings.iter().take(CENSUS_DETAIL_FINDINGS) {
        // The compiled KORE's `source` attribute value, `Source(FILE)`, as the census reads it.
        let source = finding.source.as_deref().map(|source| {
            source
                .strip_prefix("Source(")
                .and_then(|inner| inner.strip_suffix(')'))
                .unwrap_or(source)
        });
        detail.push_str(&format!(
            "\n  rule {}: {}{} declared ({}) -> {}{}{}",
            rule(finding.class),
            k_names(&finding.symbol),
            finding
                .hook
                .as_deref()
                .map_or_else(String::new, |hook| format!(" [hook {hook}]")),
            finding
                .arguments
                .iter()
                .map(|sort| k_names(sort))
                .collect::<Vec<_>>()
                .join(", "),
            k_names(&finding.result),
            finding
                .expected
                .as_deref()
                .map_or_else(String::new, |expected| format!(
                    ", expected {}",
                    k_names(expected)
                )),
            match (source, finding.location) {
                (Some(source), Some([line, column, _, _])) => {
                    format!(" at {source}:{line}:{column}")
                }
                (Some(source), None) => format!(" in {source}"),
                (None, _) => String::new(),
            },
        ));
    }
    if findings.len() > CENSUS_DETAIL_FINDINGS {
        detail.push_str(&format!(
            "\n  and {} more (the admission record's census lists every finding)",
            findings.len() - CENSUS_DETAIL_FINDINGS
        ));
    }
    detail
}

/// The backend that gates test inputs of the compiled definition's `main_module`, with the
/// compiled side's hook table (`ValidatedDefinition::backend`).
pub fn input_backend(
    compiled: &ValidatedDefinition,
    main_module: &str,
) -> Result<Backend, AdmissionRefusal> {
    let parsed = k_rust::kore::parser::parse_definition(&compiled.artifacts().definition_kore)
        .map_err(|e| {
            AdmissionRefusal::new(
                "inputs",
                "input-refused",
                format!("could not parse KORE definition: {e}"),
            )
        })?;
    compiled
        .backend(
            parsed,
            k_rust::kast::identifier::encode(main_module),
            kink_native::BACKEND_OPTIONS,
        )
        .map_err(|e| AdmissionRefusal::new("inputs", "input-refused", e))
}

/// The plain-symbol withhold at the `inputs` stage, the first where admission holds the loaded
/// definition (the input backend's, which every run executes on): a definition that declares a
/// plain symbol no written sentence states to have one value is refused with reason
/// `plain-one-value`, naming each such symbol (kink-native [`kink_native::plain`]). A backend
/// whose definition does not select refuses nothing here: what it did before is unchanged.
///
/// # Errors
///
/// The `inputs`/`plain-one-value` refusal.
pub fn plain_one_value_refusal(backend: &mut Backend) -> Result<(), AdmissionRefusal> {
    let Ok(definition) = backend.select_definition(None) else {
        return Ok(());
    };
    let plain = kink_native::plain::plain_without_one_value(&definition);
    if plain.is_empty() {
        return Ok(());
    }
    Err(AdmissionRefusal::new(
        "inputs",
        kink_native::plain::PLAIN_ONE_VALUE_REASON,
        kink_native::plain::plain_one_value_detail(&plain),
    ))
}

/// Input assembly of one program: a parse failure refuses with reason `parse`, a binding of `$IO`
/// on a definition with stream cells with `stream-mode`, any other assembly failure with
/// `assemble`. `compiled` is the admission's compile of `loaded`'s
/// baseline ([`compile_definition`]), so assembling costs no compile (re-pin L1-4;
/// [`crate::assemble_input_with`]).
pub fn program_input(
    loaded: &LoadedSource,
    compiled: &ValidatedDefinition,
    spec: &TestInputSpec,
) -> Result<Pattern, AdmissionRefusal> {
    assemble_input_with(loaded, Some(compiled), spec).map_err(input_refusal)
}

/// The refusal of a program whose input assembly failed with `e`: reason `parse` for a parse
/// failure and for a grammar that gives no parser (`InputError::Grammar`), `stream-mode` for a binding of `$IO` on a definition with stream cells,
/// `stray-program` for a program text given to a definition without `$PGM`,
/// `inference-disagreement` for a parse k-rust's checked inference did not decide
/// (`InputError::InferenceDisagreement`), `lexing-halt` for a parse whose lexing k-rust stopped
/// at a token that may depend on an open point of K's text (`InputError::LexingHalt`), `assemble`
/// for any other failure. Neither undecided parse is reason `parse`.
pub fn input_refusal(e: crate::InputError) -> AdmissionRefusal {
    let reason = match e {
        crate::InputError::Parse(_) | crate::InputError::Grammar(_) => "parse",
        crate::InputError::StreamMode(_) => "stream-mode",
        crate::InputError::StrayProgram(_) => "stray-program",
        crate::InputError::InferenceDisagreement(_) => "inference-disagreement",
        crate::InputError::LexingHalt(_) => "lexing-halt",
        _ => "assemble",
    };
    AdmissionRefusal::new("inputs", reason, e)
}

/// The most free variables a concrete-state refusal's detail names.
const FREE_VARIABLE_DETAIL: usize = 8;

/// The concrete-state check and the input check of one initial state.
///
/// kink runs programs from concrete configurations only: a configuration with a free variable
/// is a set of starts, not one, so it is refused, naming its free variables (in variable order,
/// the first `FREE_VARIABLE_DETAIL` of them).
pub fn check_initial_state(
    backend: &mut Backend,
    initial_state: &Pattern,
) -> Result<(), AdmissionRefusal> {
    let free = initial_state.free_variables();
    if !free.is_empty() {
        let mut names = free
            .iter()
            .take(FREE_VARIABLE_DETAIL)
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        if free.len() > FREE_VARIABLE_DETAIL {
            names.push_str(&format!(" and {} more", free.len() - FREE_VARIABLE_DETAIL));
        }
        let noun = if free.len() == 1 {
            "variable"
        } else {
            "variables"
        };
        return Err(AdmissionRefusal::new(
            "inputs",
            "input-refused",
            format!(
                "the initial configuration is not concrete: it holds the {noun} {names}; kink runs \
                 programs from concrete configurations only, so give every input a value, or make \
                 the given state concrete"
            ),
        ));
    }
    validate_test_initial_state(backend, initial_state)
        .map_err(|e| AdmissionRefusal::new("inputs", "input-refused", format!("{e:?}")))
}
fn all_normal(_: &Pattern) -> ExecutionTerminalKind {
    ExecutionTerminalKind::Normal
}
fn baseline_only(
    manifest: &CorpusManifest,
    d: &DefinitionSpec,
    validator: &NativeValidator,
    tests: &[TestCase],
) -> Result<(), AdmissionRefusal> {
    // The runner requires a generation. This checked empty discovery yields zero
    // candidates, so neither operator code nor candidate execution can be reached.
    let discovery = Discovery::empty(validator.baseline(), false, false);
    let selection = select(&discovery, SelectionPolicy::Each, 1)
        .map_err(|e| AdmissionRefusal::new("baseline", "invalid-declaration", e))?;
    let generation = selection
        .fold("kink-corpus/baseline-only/v1", |_| {
            unreachable!("an empty discovery has no fold calls")
        })
        .map_err(|e| AdmissionRefusal::new("baseline", "invalid-declaration", e))?;
    assert!(generation.candidates().is_empty());
    let mut budget = manifest.campaign.budget;
    if let Some(depth) = d.max_depth {
        budget.max_depth = Some(depth);
    }
    let module = k_rust::kast::identifier::encode(&d.main_module);
    let campaign = Campaign {
        validator,
        module: &module,
        observation: &d.observation,
        classify: &all_normal,
        tickets: None,
        tests,
        budget,
    };
    let options = CampaignOptions {
        schedule: manifest.campaign.schedule,
        selection: manifest.campaign.selection,
        share_evidence: true,
        run: crate::runner::corpus_run_options(),
        compile_workers: 1,
    };
    run_campaign_multi(&campaign, &[generation], &options)
        .map(|run| {
            assert!(run.mutants.is_empty());
        })
        .map_err(|e| {
            let reason = match e.kind() {
                CampaignFailureKind::InvalidManifest => "invalid-manifest",
                CampaignFailureKind::InvalidDeclaration => "invalid-declaration",
                CampaignFailureKind::ForeignGeneration => "foreign-generation",
                CampaignFailureKind::FabricatedSkip => "fabricated-skip",
                CampaignFailureKind::BaselineInvalid => "baseline-invalid",
                CampaignFailureKind::BaselineOracleFailed => "baseline-oracle-failed",
                CampaignFailureKind::BaselineError => "baseline-error",
            };
            AdmissionRefusal::new("baseline", reason, e)
        })
}

// The CS-02 resolver has no pin callback. This local adapter follows that exact
// lookup order but verifies bytes before handing any source to k-rust's loader.
struct PinnedResolver<'a> {
    root: PathBuf,
    includes: &'a [String],
    pins: BTreeMap<String, kink_patch::Sha256Digest>,
    files: BTreeMap<String, kink_patch::Sha256Digest>,
    failure: Option<AdmissionRefusal>,
}
impl PinnedResolver<'_> {
    fn read(&mut self, name: &str) -> Result<ResolvedSource, AdmissionRefusal> {
        let path = fs::canonicalize(self.root.join(name)).map_err(|_| {
            AdmissionRefusal::new("load", "load-error", format!("cannot resolve {name}"))
        })?;
        let relative = path.strip_prefix(&self.root).map_err(|_| {
            AdmissionRefusal::new("load", "load-error", "source escapes definition root")
        })?;
        let logical = relative
            .to_str()
            .ok_or_else(|| AdmissionRefusal::new("load", "load-error", "non-UTF-8 path"))?
            .to_owned();
        let digest = self.pins.get(&logical).ok_or_else(|| {
            AdmissionRefusal::new("load", "source-pin", format!("unlisted source {logical}"))
        })?;
        let bytes = fs::read(path).map_err(|_| {
            AdmissionRefusal::new("load", "load-error", format!("cannot read {logical}"))
        })?;
        let actual = sha256(&bytes);
        self.files.insert(logical.clone(), actual);
        if actual != *digest {
            return Err(AdmissionRefusal::new(
                "load",
                "source-pin",
                format!("source digest differs: {logical}"),
            ));
        }
        let text =
            String::from_utf8(bytes).map_err(|e| AdmissionRefusal::new("load", "load-error", e))?;
        Ok(ResolvedSource::new(logical, text))
    }
    fn lookup(
        &mut self,
        requiring: &str,
        required: &str,
    ) -> Result<ResolvedSource, AdmissionRefusal> {
        if Path::new(required).is_absolute() {
            return Err(AdmissionRefusal::new(
                "load",
                "load-error",
                "absolute require path",
            ));
        }
        let mut candidates = self
            .includes
            .iter()
            .map(|dir| Some(Path::new(dir).join(required)))
            .collect::<Vec<_>>();
        candidates.push(None);
        if !requiring.starts_with("krust-builtin://")
            && let Some(parent) = Path::new(requiring).parent()
        {
            candidates.insert(1.min(candidates.len()), Some(parent.join(required)));
        }
        for candidate in candidates {
            match candidate {
                None => {
                    if let Some(source) = builtin::embedded(required) {
                        return Ok(source);
                    }
                }
                Some(path) => match fs::canonicalize(self.root.join(&path)) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                    Err(_) => {
                        return Err(AdmissionRefusal::new(
                            "load",
                            "load-error",
                            format!("cannot resolve {required}"),
                        ));
                    }
                    Ok(p) if !p.starts_with(&self.root) => {
                        return Err(AdmissionRefusal::new(
                            "load",
                            "load-error",
                            "source escapes definition root",
                        ));
                    }
                    Ok(_) => {
                        return self.read(path.to_str().ok_or_else(|| {
                            AdmissionRefusal::new("load", "load-error", "non-UTF-8 path")
                        })?);
                    }
                },
            }
        }
        Err(AdmissionRefusal::new(
            "load",
            "load-error",
            format!("{required} not found from {requiring}"),
        ))
    }
}
impl SourceResolver for PinnedResolver<'_> {
    fn resolve(&mut self, requiring: &str, required: &str) -> Result<ResolvedSource, String> {
        self.lookup(requiring, required).map_err(|e| {
            let text = e.detail.clone();
            self.failure = Some(e);
            text
        })
    }
}
type InputTexts = BTreeMap<String, String>;
fn pinned_load(
    d: &DefinitionSpec,
    workspace: &Path,
    record: &mut AdmissionRecord,
) -> Result<(LoadedSource, InputTexts), AdmissionRefusal> {
    let root = fs::canonicalize(workspace.join(&d.root.path))
        .map_err(|_| AdmissionRefusal::new("load", "load-error", "definition root unavailable"))?;
    let mut resolver = PinnedResolver {
        root: root.clone(),
        includes: &d.include_dirs,
        pins: d.files.iter().map(|f| (f.name.clone(), f.sha256)).collect(),
        files: BTreeMap::new(),
        failure: None,
    };
    let md_selector = d.md_selector.clone().unwrap_or_else(|| "k".into());
    let result = (|| {
        let entry = resolver.read(&d.entry)?;
        let options = LoadOptions {
            markdown_selector: md_selector.clone(),
            implicit_sources: vec![
                builtin::embedded("kast.md").expect("embedded kast"),
                builtin::embedded("prelude.md").expect("embedded prelude"),
            ],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        };
        let loaded = kink_patch::load_for_compilation_cached(
            entry,
            &d.main_module,
            d.syntax_module.as_deref(),
            &mut resolver,
            &options,
        );
        if let Some(e) = resolver.failure.take() {
            return Err(e);
        }
        let (loaded, syntax_module) =
            loaded.map_err(|e| AdmissionRefusal::new("load", "load-error", e))?;
        let mut texts = BTreeMap::new();
        for test in &d.tests {
            let file = match &test.input {
                CorpusInput::Program(s) => match &s.program {
                    Some(ProgramSource::File(f)) => Some((f, None)),
                    _ => None,
                },
                CorpusInput::KoreState { file, sha256 } => Some((file, Some(*sha256))),
            };
            if let Some((file, own_pin)) = file {
                if let Some(digest) = own_pin {
                    let target = fs::canonicalize(root.join(file)).map_err(|_| {
                        AdmissionRefusal::new("load", "load-error", "input file unavailable")
                    })?;
                    let relative = target.strip_prefix(&root).map_err(|_| {
                        AdmissionRefusal::new("load", "load-error", "input escapes definition root")
                    })?;
                    let name = relative.to_str().ok_or_else(|| {
                        AdmissionRefusal::new("load", "load-error", "non-UTF-8 path")
                    })?;
                    if resolver.pins.get(name).is_some_and(|p| *p != digest) {
                        return Err(AdmissionRefusal::new(
                            "load",
                            "source-pin",
                            "inconsistent input pins",
                        ));
                    }
                    resolver.pins.insert(name.into(), digest);
                }
                let input = resolver.read(file)?;
                texts.insert(file.clone(), input.text);
            }
        }
        Ok((loaded, syntax_module, texts))
    })();
    record.files = resolver
        .files
        .into_iter()
        .map(|(name, sha256)| SourceFile { name, sha256 })
        .collect();
    let (loaded, syntax_module, texts) = result?;
    Ok((
        LoadedSource {
            baseline: Baseline::new(loaded),
            files: record.files.clone(),
            root,
            syntax_module,
            md_selector: Some(md_selector),
        },
        texts,
    ))
}

/// The `inputs` reason of a file-backed KORE test input that [`kink_patch::parse_json`] refuses:
/// `too-deep` past kink's limit, `host-stack-refused` when the host refused the stack its depth
/// needs (the host's limit, not a fault of the input; re-pin L1-3-tail, review L1-3-fix-2-1 D1),
/// and `parse` only for text that is not JSON.
fn kore_input_reason(error: &kink_patch::JsonError) -> &'static str {
    match error {
        kink_patch::JsonError::TooDeep { .. } => "too-deep",
        kink_patch::JsonError::Stack(_) => "host-stack-refused",
        kink_patch::JsonError::Syntax(_) => "parse",
    }
}

#[cfg(test)]
mod tests {
    use super::kore_input_reason;
    use k_rust::k_rust_backend::nesting::SegmentRefused;
    use kink_patch::{JsonError, MAX_JSON_DEPTH, StackRefusal};

    /// Re-pin L1-3-tail (review L1-3-fix-2-1 D1): a KORE input whose parse the host refuses the
    /// stack for is refused as the host's limit, never as unparsable; past kink's limit it is
    /// `too-deep`; only text that is not JSON is `parse`. Under `ulimit -v` the deep inputs the
    /// L1-3-tail probe built exhausted the heap first (an `error`/`process` outcome), so the
    /// refusal is pinned here.
    #[test]
    fn a_refused_stack_never_blames_the_kore_input() {
        let refused = JsonError::Stack(StackRefusal::Refused(SegmentRefused { size: 1 << 30 }));
        assert_eq!(kore_input_reason(&refused), "host-stack-refused");
        assert_eq!(
            kore_input_reason(&JsonError::TooDeep {
                depth: MAX_JSON_DEPTH + 1,
                limit: MAX_JSON_DEPTH
            }),
            "too-deep"
        );
        let syntax = kink_patch::parse_json("{").unwrap_err();
        assert_eq!(kore_input_reason(&syntax), "parse");
    }

    /// hook-modules HM-41a: a record names each hook module by path and identity, in an order
    /// that does not depend on the declaration's, and a record without modules has exactly the
    /// members it had before modules existed, so stored admissions keep comparing equal.
    #[test]
    fn the_record_names_hook_modules_only_when_there_are_some() {
        use super::{AdmissionRecord, SourceFile};
        let plain = AdmissionRecord::new("spec");
        let mut members = plain
            .value()
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect::<Vec<_>>();
        members.sort();
        assert_eq!(
            members,
            [
                "census",
                "definition",
                "detail",
                "files",
                "kompile_warnings",
                "outcome",
                "reason",
                "representation",
                "stage",
            ]
        );
        let module = |name: &str, bytes: &[u8]| SourceFile {
            name: name.into(),
            sha256: kink_patch::sha256(bytes),
        };
        let (a, b) = (module("a.wasm", b"one"), module("b.wasm", b"two"));
        let mut forward = AdmissionRecord::new("spec");
        forward.hook_modules = vec![a.clone(), b.clone()];
        let mut backward = AdmissionRecord::new("spec");
        backward.hook_modules = vec![b.clone(), a.clone()];
        assert_eq!(forward.text(), backward.text());
        assert_ne!(forward.text(), plain.text());
        let named = forward.value()["hook_modules"].clone();
        assert_eq!(named.as_array().unwrap().len(), 2);
        for module in [&a, &b] {
            assert!(
                named.as_array().unwrap().contains(&serde_json::json!({
                    "name": module.name,
                    "sha256": module.sha256.to_string(),
                })),
                "{named}"
            );
        }
        let mut changed = AdmissionRecord::new("spec");
        changed.hook_modules = vec![a, module("b.wasm", b"three")];
        assert_ne!(changed.text(), forward.text());
    }
}
