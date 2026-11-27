//! Fail-closed native/reference KORE comparison for the complete IMP gate.
//!
//! The comparator canonicalizes constructor-tagged no-confusion pairs and no-junk alternatives under k-rust's dependency-first declaration-order contract (`docs/compatibility.md`, Comparison contract; `scripts/reference-normalisations.toml`, N6/N13/N30; upstream k-rust/constructor-axiom-order, declined, so the canonicalization is permanent).
//! Beyond metadata, per-sentence alpha normalization and compiler errata, it excludes no sentence: a named field projection (`project:<owner>:<field>`) on either route is compared like any other sentence, so one that only one route declares is a difference.
//! A compiler erratum is a sentence that `k_rust::kore::errata::matching` reads as one in its own definition, the form kcompile leaves out; each side's are left out of that side right after it is parsed, and `run` prints each side's count by erratum id as `{side}: accepted as {id}: {count}` (`errata`), after the PASS line or before a failure's report.
//! It also applies four declared k-rust differences, `scripts/reference-normalisations.toml` N33, N37, N51 and N52.
//! N33 withholds `injective` from a reference equation-head declaration that the native route declares without it; N37 removes the private configuration-value transport from the native module.
//! N51 removes from the native module each selector domain and inverse that equals the pair rebuilt from its projection's identity equation; N52 removes five exactly named definedness rules of k-rust's builtin `domains.md` (`divInt` and `bitRangeInt`, and AM-12's `^Int`, `^%Int`, and `log2Int`).
//! It names the generated lambda symbols of `#fun`, `#let`, and `:=K` after their definitions and uses rather than by the `#lambda<hints>_<n>` spelling each frontend chooses (`lambda_labels`).
//! It pairs the freezer symbols of contexts by the labels of the heating and cooling rules that use them rather than by the `#freezer<hint>_<n>` spelling each frontend chooses (`freezer_labels`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::fs;
use std::{ffi::OsString, path::PathBuf};

use k_rust::kore::ast::{Attributes, Definition, Module, Pattern, Sentence};
use k_rust::kore::canonical::{
    alpha_normalize_sentence, normalize_sort_variables, order_connective_operands,
    order_module_sentences, renumber_generated_variables, sentence_multiset, sort_attributes,
};
use k_rust::kore::parser::parse_definition;
use k_rust::kore::printer::Printer;
use k_rust::kore::query::{sentence_attributes_mut, sentence_patterns, sentence_patterns_mut};

pub use errata::AcceptedErrata;

mod declared_differences;
mod errata;
mod freezer_labels;
mod lambda_labels;
mod source_root;
mod store_paths;

/// Compare the requested module using the command-line arguments after `kore-compare`.
///
/// # Errors
///
/// Returns an error for invalid arguments, malformed KORE, or a comparison difference.
pub fn run(
    mut arguments: impl Iterator<Item = OsString>,
) -> Result<(), Box<dyn std::error::Error>> {
    let reference_path = PathBuf::from(arguments.next().ok_or("missing reference KORE path")?);
    let actual_path = PathBuf::from(arguments.next().ok_or("missing native KORE path")?);
    let module_name = utf8_argument(
        arguments.next().ok_or("missing module name")?,
        "module name",
    )?;
    let mut label_map = BTreeMap::new();
    let mut reference_claims = None;
    while let Some(argument) = arguments.next() {
        let argument = utf8_argument(argument, "option")?;
        if argument == "--reference-claims" {
            let path = PathBuf::from(
                arguments
                    .next()
                    .ok_or("--reference-claims needs PATH MODULE")?,
            );
            let module = utf8_argument(
                arguments
                    .next()
                    .ok_or("--reference-claims needs PATH MODULE")?,
                "reference claims module",
            )?;
            if reference_claims.replace((path, module)).is_some() {
                return Err("--reference-claims occurs more than once".into());
            }
            continue;
        }
        if argument != "--label" {
            return Err(format!("unknown argument {argument:?}").into());
        }
        let mapping = utf8_argument(
            arguments.next().ok_or("--label needs FROM=CANONICAL")?,
            "label mapping",
        )?;
        let (actual, reference) = mapping
            .split_once('=')
            .ok_or("--label needs FROM=CANONICAL")?;
        if actual.is_empty()
            || reference.is_empty()
            || label_map.insert(actual.into(), reference.into()).is_some()
        {
            return Err(format!("invalid or duplicate label mapping {mapping:?}").into());
        }
    }
    let reference = fs::read_to_string(&reference_path)?;
    let actual = fs::read_to_string(&actual_path)?;
    let policy = ComparePolicy { label_map };
    let outcome = if let Some((path, claims_module)) = reference_claims {
        let claims = fs::read_to_string(path)?;
        compare_kore_with_reference_claims(
            &reference,
            &claims,
            &claims_module,
            &actual,
            &module_name,
            &policy,
        )
    } else {
        compare_kore(&reference, &actual, &module_name, &policy)
    };
    // The PASS summary stays the first line; a failure's report goes to standard error.
    let report = outcome.inspect_err(|error| {
        for line in error.errata().lines() {
            println!("{line}");
        }
    })?;
    println!(
        "PASS native KORE: reference={} native={} reference_injective_withheld={} native_transport_rewrites={} \
         native_selector_contracts={} native_builtin_definedness_rules={} reference_lambda_symbols={} native_lambda_symbols={}",
        report.reference_sentences,
        report.actual_sentences,
        report.reference_injective_withheld,
        report.native_transport_rewrites,
        report.native_selector_contracts,
        report.native_builtin_definedness_rules,
        report.reference_lambda_symbols,
        report.actual_lambda_symbols,
    );
    for line in report.errata.lines() {
        println!("{line}");
    }
    Ok(())
}

/// Write [`canonicalize_definition`] of one KORE definition file.
///
/// The arguments after `kore-canonicalize` are the options `--compact` and `--source-root DIR`, in either order, then the input and output paths.
/// The output is printed pretty at width 100, or with `--compact` one sentence per line.
/// `--source-root DIR` names the directory the definition was compiled in, whose path [`canonicalize_definition`] replaces in `Source` attributes.
///
/// # Errors
///
/// Returns an error for invalid arguments, unreadable or malformed KORE, a `Source` path that names neither the source root, a Nix store object, nor a krust embedded file `krust-builtin://NAME` (with `--source-root`), or lambda symbols that [`canonicalize_definition`] cannot number.
pub fn run_canonicalize(
    arguments: impl Iterator<Item = OsString>,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut arguments = arguments.peekable();
    let mut compact = false;
    let mut source_root = None;
    while let Some(option) = arguments.next_if(|argument| {
        argument
            .to_str()
            .is_some_and(|argument| argument.starts_with("--"))
    }) {
        let option = utf8_argument(option, "option")?;
        if option == "--compact" && !compact {
            compact = true;
        } else if option == "--source-root" && source_root.is_none() {
            source_root = Some(utf8_argument(
                arguments.next().ok_or("--source-root needs DIR")?,
                "source root",
            )?);
        } else {
            return Err(format!("unknown or repeated option {option:?}").into());
        }
    }
    let input = PathBuf::from(arguments.next().ok_or("missing input KORE path")?);
    let output = PathBuf::from(arguments.next().ok_or("missing output KORE path")?);
    if let Some(argument) = arguments.next() {
        return Err(format!("unknown argument {}", argument.display()).into());
    }
    let printer = if compact {
        Printer::compact()
    } else {
        Printer::pretty(100)
    };
    fs::write(
        output,
        canonicalize_definition(&fs::read_to_string(input)?, source_root.as_deref(), printer)?,
    )?;
    Ok(())
}

/// Rewrite a KORE definition a K tool wrote into a form that does not depend on the order in which the tool met its sentences, on the names it gave the variables it generated, or on where K is installed.
///
/// Each Nix store object path in an attribute string becomes `NIX-STORE` (`store_paths`).
/// Given `source_root`, the directory the tool compiled the definition in, each `Source` attribute path at or below it becomes `SOURCE-ROOT` followed by the path below it, and any `Source` path left that begins with neither `NIX-STORE` nor `SOURCE-ROOT` is an error naming it (`source_root`), so that the result names no host path; without it, `Source` paths other than store paths are kept as written.
/// In each sentence, the generated variables (`Var'Unds'Gen<n>`) are renamed in order of first occurrence, as the comparator's per-sentence alpha normalization names them.
/// Within each module, the generated lambda symbols of each `#lambda<hint1>_<hint2>_` family are renumbered by content, as the comparator pairs them, and the sentences are put in the one canonical sentence order (`order_module_sentences`): the imports first, then the other sentences, each part ordered by printed form.
/// Imports come first because a module whose import follows another sentence is not valid KORE (kk:t415-import-order), and the stored form must stay valid.
/// The comparator drops source attributes, reads a module as a sentence multiset of alpha-normalized sentences, and names lambdas by content, so it reads the result as it reads the input.
/// The result is the stored form of a K tool's KORE, whose digest a gate pins, so none of these may vary between runs of one tool invocation.
/// Java K numbers a lambda family by a hash that includes the source path, so the numbering differs between checkouts (upstream k/resolvefun-lambda-label-nondeterminism); it also writes a module's imports, and numbers the generated variables of a sentence such as an `owise` rule's negated condition, in an order that can differ between runs; and `kprove` writes claims in an order that differs between runs.
///
/// `output` prints the result. The pretty print breaks a line by the width of what it holds, so its layout follows the lengths of the paths in source attributes; the compact print, one sentence per line, does not.
/// The order is the same in either print: within the imports and within the other sentences, it compares sentences printed pretty at width 100.
///
/// # Errors
///
/// Returns an error when the definition is malformed, two lambda symbols cannot be numbered by content, or, given `source_root`, a `Source` path names neither it, a Nix store object, nor a krust embedded file.
pub fn canonicalize_definition(
    source: &str,
    source_root: Option<&str>,
    output: Printer,
) -> Result<String, CompareError> {
    let mut definition = parse_definition(source)
        .map_err(|error| CompareError::new(format!("cannot parse KORE: {error}")))?;
    store_paths::replace_store_paths(&mut definition);
    if let Some(root) = source_root {
        source_root::replace_source_root(&mut definition, root)?;
    }
    let printer = Printer::pretty(100);
    for module in &mut definition.modules {
        for sentence in &mut module.sentences {
            renumber_generated_variables(sentence);
        }
        let mut normalized = module.clone();
        normalize_module(&mut normalized, &ComparePolicy::default())?;
        lambda_labels::renumber_lambda_families(module, &normalized)?;
        // Order by the normalized sentence first, so that the paths in source
        // attributes order only sentences that are otherwise equal.
        let mut normalized = module.clone();
        normalize_module(&mut normalized, &ComparePolicy::default())?;
        let keyed = std::mem::take(&mut module.sentences)
            .into_iter()
            .zip(normalized.sentences)
            .map(|(sentence, normal)| {
                (
                    (
                        printer.print_sentence(&normal),
                        printer.print_sentence(&sentence),
                    ),
                    sentence,
                )
            })
            .collect::<Vec<_>>();
        module.sentences = order_module_sentences(keyed);
    }
    Ok(output.print_definition(&definition))
}

fn utf8_argument(value: OsString, name: &str) -> Result<String, Box<dyn std::error::Error>> {
    value
        .into_string()
        .map_err(|_| format!("{name} must be UTF-8").into())
}

/// An explicitly reviewed label rewrite.
/// Label spelling is semantic, so the default map is empty.
#[derive(Clone, Debug, Default)]
pub struct ComparePolicy {
    /// Map native labels to their reviewed reference labels.
    pub label_map: BTreeMap<String, String>,
}

/// Sentence and declared-difference counts after normalization and comparison.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComparisonReport {
    /// Number of retained reference sentences.
    pub reference_sentences: usize,
    /// Number of retained native sentences.
    pub actual_sentences: usize,
    /// Number of reference equation-head declarations whose `injective` was withheld (k-rust N33).
    pub reference_injective_withheld: usize,
    /// Number of native configuration-value transport sentences, alternatives, and reads removed or translated (k-rust N37).
    pub native_transport_rewrites: usize,
    /// Number of native selector domain and inverse axioms removed (k-rust N51).
    pub native_selector_contracts: usize,
    /// Number of native builtin definedness rules removed (k-rust N52).
    pub native_builtin_definedness_rules: usize,
    /// Number of reference generated lambda symbols named by content.
    pub reference_lambda_symbols: usize,
    /// Number of native generated lambda symbols named by content.
    pub actual_lambda_symbols: usize,
    /// The sentences each side left out as compiler errata.
    pub errata: AcceptedErrata,
}

/// A malformed input or a visible KORE comparison difference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompareError {
    message: String,
    errata: AcceptedErrata,
}

impl CompareError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            errata: AcceptedErrata::default(),
        }
    }

    /// The sentences each side left out as compiler errata before the comparison failed.
    #[must_use]
    pub fn errata(&self) -> &AcceptedErrata {
        &self.errata
    }
}

impl fmt::Display for CompareError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.message.fmt(formatter)
    }
}

impl std::error::Error for CompareError {}

/// Parse, validate, normalize, and compare one explicitly named module.
///
/// Each side's compiler errata are left out of its whole definition right after it is parsed,
/// and counted in [`ComparisonReport::errata`] or [`CompareError::errata`].
///
/// # Errors
///
/// Returns an error when either definition is malformed, the named module is
/// not unique, a fail-closed normalization condition is violated, or the
/// normalized sentence multisets differ.
pub fn compare_kore(
    reference_source: &str,
    actual_source: &str,
    module_name: &str,
    policy: &ComparePolicy,
) -> Result<ComparisonReport, CompareError> {
    if module_name.is_empty() {
        return Err(CompareError::new("module name must not be empty"));
    }
    let reference = parse_definition(reference_source)
        .map_err(|error| CompareError::new(format!("cannot parse reference KORE: {error}")))?;
    let actual = parse_definition(actual_source)
        .map_err(|error| CompareError::new(format!("cannot parse native KORE: {error}")))?;
    compare_definitions(reference, actual, module_name, policy)
}

/// [`compare_kore`] of two parsed definitions.
fn compare_definitions(
    reference: Definition,
    actual: Definition,
    module_name: &str,
    policy: &ComparePolicy,
) -> Result<ComparisonReport, CompareError> {
    compare_without_errata(reference, actual, |reference, actual| {
        let reference = select_module(&reference.modules, module_name, "reference")?;
        let actual = select_module(&actual.modules, module_name, "native")?;
        compare_modules(reference, actual, policy)
    })
}

/// Compare a native definition that embeds claims against an executable
/// reference definition plus the separately compiled reference specification.
///
/// # Errors
///
/// Returns an error under the same conditions as [`compare_kore`], or when the
/// reference specification does not contain exactly one import of the named
/// semantic module and one or more claims.
pub fn compare_kore_with_reference_claims(
    reference_source: &str,
    reference_claims_source: &str,
    reference_claims_module: &str,
    actual_source: &str,
    module_name: &str,
    policy: &ComparePolicy,
) -> Result<ComparisonReport, CompareError> {
    if module_name.is_empty() || reference_claims_module.is_empty() {
        return Err(CompareError::new(
            "module and reference claims module names must not be empty",
        ));
    }
    let reference = parse_definition(reference_source)
        .map_err(|error| CompareError::new(format!("cannot parse reference KORE: {error}")))?;
    let claims = parse_definition(reference_claims_source).map_err(|error| {
        CompareError::new(format!("cannot parse reference claims KORE: {error}"))
    })?;
    let actual = parse_definition(actual_source)
        .map_err(|error| CompareError::new(format!("cannot parse native KORE: {error}")))?;
    compare_without_errata(reference, actual, |reference, actual| {
        let mut reference = select_module(&reference.modules, module_name, "reference")?;
        let claims = select_module(&claims.modules, reference_claims_module, "reference claims")?;
        let actual = select_module(&actual.modules, module_name, "native")?;
        merge_reference_claims(&mut reference, claims, module_name)?;
        compare_modules(reference, actual, policy)
    })
}

fn merge_reference_claims(
    reference: &mut Module,
    claims_module: Module,
    module_name: &str,
) -> Result<(), CompareError> {
    let mut imports = 0_usize;
    let mut claims = Vec::new();
    for sentence in claims_module.sentences {
        match sentence {
            Sentence::Import { module, .. } if module == module_name => imports += 1,
            Sentence::Import { module, .. } => {
                return Err(CompareError::new(format!(
                    "reference claims module imports unexpected module {module:?}"
                )));
            }
            sentence @ Sentence::Claim { .. } => claims.push(sentence),
            _ => {
                return Err(CompareError::new(
                    "reference claims module contains a non-import, non-claim sentence",
                ));
            }
        }
    }
    if imports != 1 {
        return Err(CompareError::new(format!(
            "reference claims module must import {module_name:?} exactly once; found {imports}"
        )));
    }
    if claims.is_empty() {
        return Err(CompareError::new(
            "reference claims module contains no claims",
        ));
    }
    reference.sentences.extend(claims);
    Ok(())
}

fn compare_modules(
    mut reference: Module,
    mut actual: Module,
    policy: &ComparePolicy,
) -> Result<ComparisonReport, CompareError> {
    let native_transport_rewrites =
        declared_differences::remove_configuration_value_transport(&reference, &mut actual)?;
    let native_selector_contracts = declared_differences::remove_selector_contracts(&mut actual);
    let native_builtin_definedness_rules =
        declared_differences::remove_builtin_definedness_rules(&mut actual)?;
    let reference_injective_withheld =
        declared_differences::withhold_reference_injective(&mut reference, &actual);
    // Before normalization, which orders a freezer's no-confusion pairs by its name.
    freezer_labels::pair_freezer_labels(&reference, &mut actual, policy)?;
    normalize_module_for_comparison(&mut reference, policy)?;
    normalize_module_for_comparison(&mut actual, policy)?;
    // Renaming a symbol leaves the per-sentence variable and sort-variable
    // normalization unchanged, and no constructor axiom mentions a lambda.
    let reference_lambda_symbols =
        lambda_labels::canonicalize_lambda_labels(&mut reference, "reference")?;
    let actual_lambda_symbols = lambda_labels::canonicalize_lambda_labels(&mut actual, "native")?;
    validate_claims(&reference, "reference")?;
    validate_claims(&actual, "native")?;

    let reference_sentences = reference.sentences.len();
    let actual_sentences = actual.sentences.len();

    let reference_multiset = sentence_multiset(&reference.sentences);
    let actual_multiset = sentence_multiset(&actual.sentences);
    let missing = difference(&reference_multiset, &actual_multiset);
    let extra = difference(&actual_multiset, &reference_multiset);
    if !missing.is_empty() || !extra.is_empty() {
        return Err(CompareError::new(format_difference(
            reference_sentences,
            actual_sentences,
            &missing,
            &extra,
        )));
    }

    Ok(ComparisonReport {
        reference_sentences,
        actual_sentences,
        reference_injective_withheld,
        native_transport_rewrites,
        native_selector_contracts,
        native_builtin_definedness_rules,
        reference_lambda_symbols,
        actual_lambda_symbols,
        errata: AcceptedErrata::default(),
    })
}

/// Leave each side's compiler errata out of its whole definition, read before any module is
/// selected or normalized, then compare as `compare`; the counts go into the report or the error.
fn compare_without_errata(
    mut reference: Definition,
    mut actual: Definition,
    compare: impl FnOnce(Definition, Definition) -> Result<ComparisonReport, CompareError>,
) -> Result<ComparisonReport, CompareError> {
    let errata = AcceptedErrata {
        reference: errata::accept_errata(&mut reference),
        native: errata::accept_errata(&mut actual),
    };
    match compare(reference, actual) {
        Ok(report) => Ok(ComparisonReport { errata, ..report }),
        Err(error) => Err(CompareError { errata, ..error }),
    }
}

fn select_module(modules: &[Module], name: &str, route: &str) -> Result<Module, CompareError> {
    let matches = modules
        .iter()
        .filter(|module| module.name == name)
        .collect::<Vec<_>>();
    match matches.as_slice() {
        [module] => Ok((*module).clone()),
        [] => Err(CompareError::new(format!(
            "{route} KORE module {name:?} is absent"
        ))),
        _ => Err(CompareError::new(format!(
            "{route} KORE module {name:?} occurs more than once"
        ))),
    }
}

/// [`normalize_module`], after ordering the operands of each sentence's connectives
/// (`canonical::order_connective_operands`). Only a comparison takes that step: the stored form
/// of a K tool's KORE orders its sentences by [`normalize_module`] alone, so the step moves no
/// stored file.
fn normalize_module_for_comparison(
    module: &mut Module,
    policy: &ComparePolicy,
) -> Result<(), CompareError> {
    for sentence in &mut module.sentences {
        order_connective_operands(sentence);
    }
    normalize_module(module, policy)
}

fn normalize_module(module: &mut Module, policy: &ComparePolicy) -> Result<(), CompareError> {
    normalize_attributes(&mut module.attributes);
    for sentence in &mut module.sentences {
        normalize_attributes(sentence_attributes_mut(sentence));
        normalize_labels(sentence_attributes_mut(sentence), policy)?;
        alpha_normalize_sentence(sentence);
        normalize_sort_variables(sentence);
    }
    Ok(())
}

fn normalize_attributes(attributes: &mut Attributes) {
    attributes.0.retain(|attribute| {
        !matches!(
            attribute,
            Pattern::Application { symbol, .. }
                if matches!(
                    symbol.name.as_str(),
                    "org'Stop'kframework'Stop'attributes'Stop'Location"
                        | "org'Stop'kframework'Stop'attributes'Stop'Source"
                        | "UNIQUE'Unds'ID"
                        | "contentStartLine"
                        | "digest"
                        // The source frontend copies this keyword metadata
                        // onto generated axioms. Symbol identity remains
                        // exact in declarations and patterns on both routes.
                        | "symbol'Kywd'"
                        // The structured frontend retains this context-alias
                        // marker on the generated cool rule after using it;
                        // the source frontend consumes and removes it.
                        | "cool-like"
                        // Native claims state this explicitly because they do
                        // not inherit kprove's all-path spec-module default.
                        // The compiled weakAlwaysFinally pattern remains exact.
                        | "all-path"
                )
        )
    });
    sort_attributes(attributes);
}

fn normalize_labels(
    attributes: &mut Attributes,
    policy: &ComparePolicy,
) -> Result<(), CompareError> {
    for attribute in &mut attributes.0 {
        let Pattern::Application { symbol, arguments } = attribute else {
            continue;
        };
        if symbol.name != "label" {
            continue;
        }
        let [Pattern::String(label)] = arguments.as_mut_slice() else {
            return Err(CompareError::new(
                "label attribute is not exactly one string",
            ));
        };
        let mapped = label
            .as_utf8()
            .ok()
            .and_then(|name| policy.label_map.get(name));
        if let Some(mapped) = mapped {
            *label = mapped.as_str().into();
        }
    }
    sort_attributes(attributes);
    Ok(())
}

/// Normalize one standalone proof-result pattern using the same reviewed
/// variable policy as the native/reference sentence comparator
/// ([`k_rust::kore::canonical::normalize_standalone_pattern`]).
pub fn normalize_standalone_pattern(pattern: &mut Pattern) {
    k_rust::kore::canonical::normalize_standalone_pattern(pattern);
}

fn validate_claims(module: &Module, route: &str) -> Result<(), CompareError> {
    let mut labels = BTreeSet::new();
    for sentence in &module.sentences {
        let Sentence::Claim {
            pattern,
            attributes,
            ..
        } = sentence
        else {
            continue;
        };
        if !matches!(pattern.as_ref(), Pattern::Implies { .. }) {
            return Err(CompareError::new(format!(
                "{route} claim body is not an implication"
            )));
        }
        for forbidden in ["priority", "owise"] {
            if has_attribute(attributes, forbidden) {
                return Err(CompareError::new(format!(
                    "{route} claim carries forbidden {forbidden:?} metadata"
                )));
            }
        }
        let label = string_attribute(attributes, "label")?
            .ok_or_else(|| CompareError::new(format!("{route} claim has no exact string label")))?;
        if !labels.insert(label.to_owned()) {
            return Err(CompareError::new(format!(
                "{route} claim label {label:?} occurs more than once"
            )));
        }
    }
    Ok(())
}

fn string_attribute<'a>(
    attributes: &'a Attributes,
    name: &str,
) -> Result<Option<&'a str>, CompareError> {
    use crate::kore_attributes::StringAttributeError;
    crate::kore_attributes::string_attribute(attributes, name).map_err(|error| {
        CompareError::new(match error {
            StringAttributeError::NonUtf8 => format!("{name} attribute is not UTF-8"),
            StringAttributeError::NotOneString => {
                format!("{name} attribute is not exactly one string")
            }
            StringAttributeError::Duplicate => format!("{name} attribute occurs more than once"),
        })
    })
}

fn has_attribute(attributes: &Attributes, name: &str) -> bool {
    attributes.0.iter().any(
        |attribute| matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == name),
    )
}

fn has_nullary_attribute(attributes: &Attributes, name: &str) -> bool {
    attributes.0.iter().any(|attribute| {
        matches!(
            attribute,
            Pattern::Application { symbol, arguments }
                if symbol.name == name && arguments.is_empty()
        )
    })
}

fn is_application_over_variables(pattern: &Pattern) -> bool {
    matches!(
        pattern,
        Pattern::Application { arguments, .. }
            if arguments.iter().all(|argument| matches!(argument, Pattern::Variable(_)))
    )
}

fn visit_sentence_symbols(sentence: &Sentence, visitor: &mut impl FnMut(&str)) {
    for pattern in sentence_patterns(sentence) {
        visit_pattern_symbols(pattern, visitor);
    }
}

fn visit_pattern_symbols(pattern: &Pattern, visitor: &mut impl FnMut(&str)) {
    match pattern {
        Pattern::Application { symbol, arguments }
        | Pattern::AssociativeApplication {
            symbol, arguments, ..
        } => {
            visitor(&symbol.name);
            for argument in arguments {
                visit_pattern_symbols(argument, visitor);
            }
        }
        Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => {
            for argument in arguments {
                visit_pattern_symbols(argument, visitor);
            }
        }
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. }
        | Pattern::Exists { body: argument, .. }
        | Pattern::Forall { body: argument, .. }
        | Pattern::Mu { body: argument, .. }
        | Pattern::Nu { body: argument, .. } => visit_pattern_symbols(argument, visitor),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            visit_pattern_symbols(left, visitor);
            visit_pattern_symbols(right, visitor);
        }
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => {}
    }
}

fn difference(
    left: &BTreeMap<String, usize>,
    right: &BTreeMap<String, usize>,
) -> Vec<(String, usize)> {
    left.iter()
        .filter_map(|(sentence, left_count)| {
            let count = left_count.saturating_sub(right.get(sentence).copied().unwrap_or_default());
            (count != 0).then(|| (sentence.clone(), count))
        })
        .collect()
}

fn format_difference(
    reference_count: usize,
    actual_count: usize,
    missing: &[(String, usize)],
    extra: &[(String, usize)],
) -> String {
    const LIMIT: usize = 8;
    let mut output = format!(
        "KORE sentence multisets differ: reference={reference_count}, native={actual_count}, missing={}, extra={}",
        missing.iter().map(|(_, count)| count).sum::<usize>(),
        extra.iter().map(|(_, count)| count).sum::<usize>()
    );
    for (side, values) in [("missing", missing), ("extra", extra)] {
        for (sentence, count) in values.iter().take(LIMIT) {
            write!(output, "\n{side} x{count}: {sentence}")
                .expect("writing to a String cannot fail");
        }
        if values.len() > LIMIT {
            write!(
                output,
                "\n{side}: {} more distinct sentences",
                values.len() - LIMIT
            )
            .expect("writing to a String cannot fail");
        }
    }
    output
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust::kore::ast::Symbol;

    /// An `owise` equation's competitors are a disjunction under a negation: the order in which
    /// a frontend lists them, and how it nests the disjunction, state nothing.
    #[test]
    fn owise_competitor_order_is_normalized() {
        let competitor = |value: &str| {
            format!(
                "\\and{{R}}(\\top{{R}}(), \\in{{SortInt{{}}, R}}(X0:SortInt{{}}, \\dv{{SortInt{{}}}}(\"{value}\")))"
            )
        };
        let module = |disjunction: &str, marker: &str| {
            format!(
                "[] module M axiom{{R}} \\implies{{R}}(\\and{{R}}(\\not{{R}}({disjunction}), \\in{{SortInt{{}}, R}}(X0:SortInt{{}}, VarN:SortInt{{}})), \\equals{{SortInt{{}}, R}}(Lblf{{}}(X0:SortInt{{}}), \\dv{{SortInt{{}}}}(\"0\"))) [{marker}] endmodule []"
            )
        };
        let normalized = |source: &str| {
            let mut definition = parse_definition(source).unwrap();
            let mut module = definition.modules.remove(0);
            normalize_module(&mut module, &ComparePolicy::default()).unwrap();
            module
        };
        let (one, minus) = (competitor("1"), competitor("-1"));
        let first = format!("\\or{{R}}({one}, \\or{{R}}({minus}, \\bottom{{R}}()))");
        let second = format!("\\or{{R}}({minus}, \\or{{R}}({one}, \\bottom{{R}}()))");
        assert_eq!(
            normalized(&module(&first, "owise{}()")),
            normalized(&module(&second, "owise{}()"))
        );
        // Only an `owise` axiom's competitors are reordered.
        assert_ne!(
            normalized(&module(&first, "")),
            normalized(&module(&second, ""))
        );
    }

    #[test]
    fn predicate_simplification_sort_variables_are_alpha_normalized() {
        let java = "[] module M axiom{R, Q0} \\implies{R}(\\top{R}(), \\equals{Q0, R}(\\ceil{SortInt{}, Q0}(VarX : SortInt{}), \\top{Q0}())) [simplification{}()] endmodule []";
        let native = "[] module M axiom{QSortParam, R} \\implies{R}(\\top{R}(), \\equals{QSortParam, R}(\\ceil{SortInt{}, QSortParam}(VarX : SortInt{}), \\top{QSortParam}())) [simplification{}()] endmodule []";
        let normalized = |source: &str| {
            let mut definition = parse_definition(source).unwrap();
            let mut module = definition.modules.remove(0);
            normalize_module(&mut module, &ComparePolicy::default()).unwrap();
            module
        };
        assert_eq!(normalized(java), normalized(native));
        let other = "[] module M axiom{R, Q0} \\implies{R}(\\top{R}(), \\equals{R, Q0}(\\ceil{SortInt{}, R}(VarX : SortInt{}), \\top{R}())) [simplification{}()] endmodule []";
        assert_ne!(normalized(java), normalized(other));
    }

    /// A module with one context's freezer `freezer`, its constructor axiom, and the heating
    /// and cooling rules that use it, the heated term headed by `heated`.
    fn freezer_module(freezer: &str, heated: &str) -> String {
        format!(
            "[] module M \
             symbol Lbl'Hash'freezer{freezer}{{}}() : SortKItem{{}} [constructor{{}}(), functional{{}}()] \
             axiom{{}} \\not{{SortKItem{{}}}}(\\and{{SortKItem{{}}}}(Lbl'Hash'freezer{freezer}{{}}(), Lblother{{}}())) [constructor{{}}()] \
             axiom{{}} \\rewrites{{SortK{{}}}}(Lbl{heated}{{}}(), Lbl'Hash'freezer{freezer}{{}}()) [label{{}}(\"M.ctx-heat\")] \
             axiom{{}} \\rewrites{{SortK{{}}}}(Lbl'Hash'freezer{freezer}{{}}(), Lbl{heated}{{}}()) [label{{}}(\"M.ctx-cool\")] \
             endmodule []"
        )
    }

    /// Two routes that name one context's freezer differently compare equal, its declaration,
    /// constructor axiom and rules paired by the labels of the rules; rules that differ beyond
    /// the freezer's name still differ.
    #[test]
    fn context_freezers_pair_by_their_heating_and_cooling_labels() {
        let reference = freezer_module("opHop0'Unds'", "hop");
        let native = freezer_module("'Unds'2", "hop");
        compare_kore(&reference, &native, "M", &ComparePolicy::default()).unwrap();
        let other = freezer_module("'Unds'2", "jump");
        let error = compare_kore(&reference, &other, "M", &ComparePolicy::default()).unwrap_err();
        assert!(
            error.to_string().contains("KORE sentence multisets differ"),
            "{error}"
        );
    }

    #[cfg(unix)]
    /// A module with two `:=K` lambdas that share both hints, numbered `first` and `second`.
    ///
    /// `isPair` uses a lambda whose pattern is `pair(_, _)`; `twin` uses one whose pattern is `pair(X, X)`.
    fn lambda_module(first: &str, second: &str) -> String {
        let declare = |suffix: &str| {
            format!(
                "symbol Lbl'Hash'lambdaE'Unds'pair'Unds'{suffix}{{}}(SortExp{{}}) : SortBool{{}} [function{{}}()]"
            )
        };
        let define = |suffix: &str, pattern: &str| {
            format!(
                "axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\in{{SortExp{{}}, R}}(X0:SortExp{{}}, {pattern})),                  \\equals{{SortBool{{}}, R}}(Lbl'Hash'lambdaE'Unds'pair'Unds'{suffix}{{}}(X0:SortExp{{}}), \\dv{{SortBool{{}}}}(\"true\"))) []"
            )
        };
        let apply = |head: &str, suffix: &str| {
            format!(
                "axiom{{R}} \\implies{{R}}(\\and{{R}}(\\top{{R}}(), \\in{{SortExp{{}}, R}}(X0:SortExp{{}}, VarE:SortExp{{}})),                  \\equals{{SortBool{{}}, R}}(Lbl{head}{{}}(X0:SortExp{{}}), Lbl'Hash'lambdaE'Unds'pair'Unds'{suffix}{{}}(VarE:SortExp{{}}))) []"
            )
        };
        format!(
            "[] module M {} {} {} {} {} {} endmodule []",
            declare(first),
            declare(second),
            define(first, "Lblpair{}(VarA:SortExp{}, VarB:SortExp{})"),
            define(second, "Lblpair{}(VarX:SortExp{}, VarX:SortExp{})"),
            apply("isPair", first),
            apply("twin", second),
        )
    }

    #[test]
    fn generated_lambda_symbols_pair_by_definition_and_use() {
        let reference = lambda_module("", "2");
        let native = lambda_module("2", "");
        assert!(
            reference != native,
            "the routes number the two lambdas in opposite orders"
        );
        let report = compare_kore(&reference, &native, "M", &ComparePolicy::default()).unwrap();
        assert_eq!(
            (
                report.reference_lambda_symbols,
                report.actual_lambda_symbols
            ),
            (2, 2)
        );
    }

    #[test]
    fn generated_lambda_symbols_with_different_uses_still_differ() {
        let reference = lambda_module("", "2");
        // `isPair` now applies the `pair(X, X)` lambda: a real difference.
        let native = lambda_module("2", "").replace(
            "LblisPair{}(X0:SortExp{}), Lbl'Hash'lambdaE'Unds'pair'Unds'2{}",
            "LblisPair{}(X0:SortExp{}), Lbl'Hash'lambdaE'Unds'pair'Unds'{}",
        );
        assert!(native.contains("LblisPair{}(X0:SortExp{}), Lbl'Hash'lambdaE'Unds'pair'Unds'{}"));
        let error = compare_kore(&reference, &native, "M", &ComparePolicy::default()).unwrap_err();
        assert!(
            error.to_string().contains("KORE sentence multisets differ"),
            "{error}"
        );
    }

    #[test]
    fn canonical_definitions_do_not_depend_on_lambda_numbering() {
        let with_ids = |first: &str, second: &str| {
            lambda_module(first, second).replace(
                "VarE:SortExp{}))) []",
                "VarE:SortExp{}))) [UNIQUE'Unds'ID{}(\"run-dependent\")]",
            )
        };
        let first =
            canonicalize_definition(&with_ids("", "2"), None, Printer::pretty(100)).unwrap();
        let second =
            canonicalize_definition(&with_ids("2", ""), None, Printer::pretty(100)).unwrap();
        assert_eq!(first, second);
        assert!(!first.contains("UNIQUE'Unds'ID"));
        assert!(first.contains("Lbl'Hash'lambdaE'Unds'pair'Unds'2"));
        let report =
            compare_kore(&first, &with_ids("2", ""), "M", &ComparePolicy::default()).unwrap();
        assert_eq!(report.reference_lambda_symbols, 2);
    }

    fn compact_canonical(source: &str) -> String {
        canonicalize_definition(source, None, Printer::compact()).unwrap()
    }

    #[test]
    fn canonical_definitions_do_not_depend_on_import_or_claim_order() {
        let module =
            |sentences: &[&str]| format!("[] module M-SPEC {} endmodule []", sentences.join(" "));
        let b = r#"claim{} \top{SortK{}}() [label{}("b")]"#;
        let a = r#"claim{} \bottom{SortK{}}() [label{}("a")]"#;
        let written = module(&["import Z []", "import B []", b, a]);
        let other = module(&["import B []", a, "import Z []", b]);
        assert_eq!(compact_canonical(&written), compact_canonical(&other));
        // The imports come first, so the canonical text stays valid KORE.
        let canonical = parse_definition(&compact_canonical(&written)).unwrap();
        let imports = canonical.modules[0]
            .sentences
            .iter()
            .map(|sentence| matches!(sentence, Sentence::Import { .. }))
            .collect::<Vec<_>>();
        assert_eq!(imports, [true, true, false, false]);
        assert_eq!(
            canonicalize_definition(&written, None, Printer::pretty(100)).unwrap(),
            canonicalize_definition(&other, None, Printer::pretty(100)).unwrap()
        );
    }

    #[test]
    fn canonical_definitions_renumber_generated_variables_per_sentence_by_first_occurrence() {
        let module = |first: &str, second: &str, third: &str| {
            format!(
                "[] module M \
                 axiom{{R}} \\equals{{SortS{{}}, R}}(Lblf{{}}(Var'Unds'Gen{first}:SortS{{}}, Var'Unds'Gen{second}:SortS{{}}, Var'Unds'Gen{first}:SortS{{}}), \
                 Lblg{{}}(Var'Unds'Gen10'Unds':SortS{{}}, Var'Ques'Unds'Gen2:SortS{{}}, VarAlpha0:SortS{{}})) [] \
                 axiom{{R}} \\equals{{SortS{{}}, R}}(Lblh{{}}(Var'Unds'Gen{third}:SortS{{}}), Lblh{{}}(Var'Unds'Gen{third}:SortT{{}})) [] \
                 endmodule []"
            )
        };
        let canonical = compact_canonical(&module("3", "1", "1"));
        assert_eq!(canonical, compact_canonical(&module("0", "1", "0")));
        assert_eq!(canonical, compact_canonical(&module("7", "12", "4")));
        assert_eq!(compact_canonical(&canonical), canonical);
        // Only generated names are renamed, each to a generated name: `Var'Unds'Gen10'Unds'`,
        // `Var'Ques'Unds'Gen2` and `VarAlpha0` are kept, and nothing merges with them.
        assert!(
            canonical.contains(
                "Lblf{}(Var'Unds'Gen0:SortS{}, Var'Unds'Gen1:SortS{}, Var'Unds'Gen0:SortS{})"
            ),
            "{canonical}"
        );
        assert!(canonical.contains(
            "Lblg{}(Var'Unds'Gen10'Unds':SortS{}, Var'Ques'Unds'Gen2:SortS{}, VarAlpha0:SortS{})"
        ), "{canonical}");
        // A variable is its name and sort: one name at two sorts is two variables.
        assert!(
            canonical.contains("Lblh{}(Var'Unds'Gen0:SortS{}), Lblh{}(Var'Unds'Gen1:SortT{})"),
            "{canonical}"
        );
    }

    #[test]
    fn canonical_definitions_name_no_store_object_in_attributes() {
        let object = format!("/nix/store/{}-k-7.1.337-4a46d123", "a".repeat(32));
        let source = format!(
            "[] module M axiom{{}} \\equals{{SortString{{}}, SortString{{}}}}(\\dv{{SortString{{}}}}(\"{object}/x\"), \\dv{{SortString{{}}}}(\"y\")) \
             [org'Stop'kframework'Stop'attributes'Stop'Source{{}}(\"Source({object}/include/kframework/builtin/domains.md)\")] \
             endmodule []"
        );
        let canonical = compact_canonical(&source);
        assert!(
            canonical.contains(
                "org'Stop'kframework'Stop'attributes'Stop'Source{}(\"Source(NIX-STORE/include/kframework/builtin/domains.md)\")"
            ),
            "{canonical}"
        );
        // A string in a pattern is what the sentence says, and is kept.
        assert!(
            canonical.contains(&format!("\\dv{{SortString{{}}}}(\"{object}/x\")")),
            "{canonical}"
        );
    }

    /// A module of one axiom whose `Source` attribute names `path`.
    fn sourced_module(path: &str) -> String {
        format!(
            "[] module M axiom{{}} \\top{{SortK{{}}}}() \
             [org'Stop'kframework'Stop'attributes'Stop'Source{{}}(\"Source({path})\")] endmodule []"
        )
    }

    fn source_rooted(source: &str, root: &str) -> Result<String, CompareError> {
        canonicalize_definition(source, Some(root), Printer::compact())
    }

    #[test]
    fn a_source_path_under_the_source_root_names_the_placeholder() {
        let canonical = source_rooted(&sourced_module("/work/run/def.k"), "/work/run/").unwrap();
        assert!(
            canonical.contains("Source{}(\"Source(SOURCE-ROOT/def.k)\")"),
            "{canonical}"
        );
        assert!(!canonical.contains("/work/run"), "{canonical}");
        // Without a source root the path is kept as written.
        assert!(
            compact_canonical(&sourced_module("/work/run/def.k"))
                .contains("Source(/work/run/def.k)")
        );
    }

    #[test]
    fn a_store_path_is_replaced_as_without_a_source_root() {
        let object = format!("/nix/store/{}-k-7.1.337-4a46d123", "a".repeat(32));
        let source = sourced_module(&format!("{object}/include/kframework/builtin/domains.md"));
        let canonical = source_rooted(&source, "/work/run").unwrap();
        assert_eq!(canonical, compact_canonical(&source));
        assert!(
            canonical.contains("Source(NIX-STORE/include/kframework/builtin/domains.md)"),
            "{canonical}"
        );
    }

    #[test]
    fn a_source_path_neither_under_the_root_nor_in_the_store_is_an_error() {
        for stray in [
            "/work/run-old/def.k",
            "/elsewhere/def.k",
            "/nix/store/short/def.k",
            "def.k",
            "krust-builtin:/domains.md",
        ] {
            let error = source_rooted(&sourced_module(stray), "/work/run").unwrap_err();
            assert!(
                error.to_string().contains(&format!("Source({stray})")),
                "{stray}: {error}"
            );
        }
        let error = source_rooted(&sourced_module("/work/run/def.k"), "/").unwrap_err();
        assert!(error.to_string().contains("absolute directory"), "{error}");
    }

    #[test]
    fn a_krust_embedded_file_is_kept_as_written() {
        let source = sourced_module("krust-builtin://domains.md");
        let canonical = source_rooted(&source, "/work/run").unwrap();
        assert_eq!(canonical, compact_canonical(&source));
        assert!(
            canonical.contains("Source(krust-builtin://domains.md)"),
            "{canonical}"
        );
    }

    #[test]
    fn canonicalizing_with_a_source_root_twice_changes_nothing() {
        let object = format!("/nix/store/{}-k-7.1.337-4a46d123", "a".repeat(32));
        let source = format!(
            "[] module M axiom{{}} \\top{{SortK{{}}}}() \
             [org'Stop'kframework'Stop'attributes'Stop'Source{{}}(\"Source(/work/run/def.k)\")] \
             axiom{{}} \\bottom{{SortK{{}}}}() \
             [org'Stop'kframework'Stop'attributes'Stop'Source{{}}(\"Source({object}/include/kframework/builtin/domains.md)\")] \
             endmodule []"
        );
        for compact in [true, false] {
            let printer = || {
                if compact {
                    Printer::compact()
                } else {
                    Printer::pretty(100)
                }
            };
            let once = canonicalize_definition(&source, Some("/work/run"), printer()).unwrap();
            let twice = canonicalize_definition(&once, Some("/work/run"), printer()).unwrap();
            assert_eq!(once, twice);
            assert!(once.contains("Source(SOURCE-ROOT/def.k)"), "{once}");
        }
    }

    #[test]
    fn the_compact_canonical_print_holds_one_sentence_per_line() {
        let source = lambda_module("", "2");
        let compact = compact_canonical(&source);
        let pretty = canonicalize_definition(&source, None, Printer::pretty(100)).unwrap();
        assert_eq!(compact.lines().count(), 1 + 1 + 6 + 1, "{compact}");
        assert_eq!(
            parse_definition(&compact).unwrap(),
            parse_definition(&pretty).unwrap()
        );
    }

    #[test]
    fn interchangeable_generated_lambda_symbols_are_named_in_either_order() {
        // Two identical lambdas, each used once by the same rule, are exchanged by an automorphism.
        let module = |first: &str, second: &str| {
            lambda_module(first, second)
                .replace(
                    "VarX:SortExp{}, VarX:SortExp{}",
                    "VarA:SortExp{}, VarB:SortExp{}",
                )
                .replace("LblisPair{}", "Lblsame{}")
                .replace("Lbltwin{}", "Lblsame{}")
        };
        let report = compare_kore(
            &module("", "2"),
            &module("2", ""),
            "M",
            &ComparePolicy::default(),
        )
        .unwrap();
        assert_eq!(report.actual_lambda_symbols, 2);
    }

    #[test]
    fn indistinguishable_but_not_interchangeable_lambda_symbols_fail_closed() {
        // Rewrites between nine lambdas form one 3-cycle and one 6-cycle.
        // Every lambda occurs once on each side of a rewrite whose other
        // side is another lambda, so refinement cannot tell any two apart,
        // but exchanging a 3-cycle lambda with a 6-cycle lambda changes
        // the module.
        let lambda =
            |index: usize| format!("Lbl'Hash'lambda'UndsUnds'{index}{{}}(VarE:SortExp{{}})");
        let edge = |from: usize, to: usize| {
            format!(
                "axiom{{}} \\rewrites{{SortExp{{}}}}({}, {}) []",
                lambda(from),
                lambda(to)
            )
        };
        let mut sentences = (1..=9)
            .map(|index| {
                format!("symbol Lbl'Hash'lambda'UndsUnds'{index}{{}}(SortExp{{}}) : SortExp{{}} [function{{}}()]")
            })
            .collect::<Vec<_>>();
        sentences.extend([edge(1, 2), edge(2, 3), edge(3, 1)]);
        sentences.extend((4..=9).map(|index| edge(index, if index == 9 { 4 } else { index + 1 })));
        let source = format!("[] module M {} endmodule []", sentences.join(" "));
        let error = compare_kore(&source, &source, "M", &ComparePolicy::default()).unwrap_err();
        assert!(error.to_string().contains("not interchangeable"), "{error}");
    }

    #[test]
    fn non_utf8_text_arguments_return_errors() {
        use std::os::unix::ffi::OsStringExt;

        let invalid = OsString::from_vec(vec![0xff]);
        for (trailing, expected) in [
            (vec![invalid.clone()], "module name must be UTF-8"),
            (vec!["M".into(), invalid.clone()], "option must be UTF-8"),
            (
                vec!["M".into(), "--label".into(), invalid],
                "label mapping must be UTF-8",
            ),
        ] {
            let arguments = ["reference".into(), "native".into()]
                .into_iter()
                .chain(trailing);
            assert_eq!(run(arguments).unwrap_err().to_string(), expected);
        }
    }

    fn application(name: &str, arguments: Vec<Pattern>) -> Pattern {
        Pattern::Application {
            symbol: Symbol {
                name: name.to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments,
        }
    }

    /// A module that declares `box(S)`, plus K's named field projection `project:box:value` when `projector` holds.
    fn box_module(projector: bool) -> String {
        let projection = if projector {
            "symbol Lblproject'Coln'box'Coln'value{}(SortS{}) : SortS{} [function{}()] \
             axiom{R} \\implies{R}(\\and{R}(\\top{R}(), \\in{SortS{}, R}(X0:SortS{}, Lblbox{}(VarK:SortS{}))), \
             \\equals{SortS{}, R}(Lblproject'Coln'box'Coln'value{}(X0:SortS{}), VarK:SortS{})) []"
        } else {
            ""
        };
        format!(
            "[] module M symbol Lblbox{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()] {projection} endmodule []"
        )
    }

    #[test]
    fn named_projector_pairs_are_compared_like_any_sentence() {
        let report = compare_kore(
            &box_module(true),
            &box_module(true),
            "M",
            &ComparePolicy::default(),
        )
        .unwrap();
        assert_eq!(
            (report.reference_sentences, report.actual_sentences),
            (3, 3)
        );
        for (reference, native) in [(false, true), (true, false)] {
            let error = compare_kore(
                &box_module(reference),
                &box_module(native),
                "M",
                &ComparePolicy::default(),
            )
            .unwrap_err();
            assert!(
                error.to_string().contains("KORE sentence multisets differ"),
                "{error}"
            );
        }
    }

    #[test]
    fn source_frontend_markers_are_nonsemantic_metadata() {
        let mut attributes = Attributes(vec![
            application(
                "symbol'Kywd'",
                vec![Pattern::String("source-spelling".into())],
            ),
            application("cool-like", Vec::new()),
            application("all-path", Vec::new()),
        ]);
        normalize_attributes(&mut attributes);
        assert!(attributes.0.is_empty());
    }
}
