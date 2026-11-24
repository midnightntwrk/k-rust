//! Parsed KORE support for the IMP native proof lane.
//!
//! The split operation extracts requested claims from a native definition into independently parseable one-claim specifications.
//! It emits a claim-free executable definition and classifies backend results only after parsing them as KORE.
//! Neither output carries a `Location` attribute: a sentence's place is no input to a proof, and
//! a whitespace edit of the Rust a definition is written in moves it, which must not change the
//! inputs a pinned proof run is keyed by.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use k_rust::kore::ast::{Attributes, Definition, Module, Pattern, Sentence};
use k_rust::kore::canonical::normalize_with_context;
use k_rust::kore::parser::{parse_definition, parse_pattern};
use k_rust::kore::printer::Printer;

/// Run one proof-support command with arguments after `proof`.
///
/// # Errors
///
/// Returns an error for invalid arguments, malformed KORE, or failed proof checks.
pub fn run(mut arguments: impl Iterator<Item = OsString>) -> Result<(), Box<dyn Error>> {
    match utf8(arguments.next(), "missing command")?.as_str() {
        "split" => {
            let input = path(arguments.next(), "missing native definition.kore")?;
            let output = path(arguments.next(), "missing output directory")?;
            let module = utf8(arguments.next(), "missing semantic module")?;
            let spec_module = utf8(arguments.next(), "missing specification module")?;
            let labels = arguments
                .map(|value| utf8(Some(value), "claim label is not UTF-8"))
                .collect::<Result<Vec<_>, _>>()?;
            split(&input, &output, &module, &spec_module, &labels)
        }
        "classify" => {
            let result = path(arguments.next(), "missing proof result")?;
            no_more(arguments)?;
            classify(&result)
        }
        "assert-spec" => {
            let input = path(arguments.next(), "missing specification KORE")?;
            let spec_module = utf8(arguments.next(), "missing specification module")?;
            let semantic_module = utf8(arguments.next(), "missing semantic module")?;
            let claim_label = utf8(arguments.next(), "missing claim label")?;
            no_more(arguments)?;
            assert_spec(&input, &spec_module, &semantic_module, &claim_label)
        }
        "compare-patterns" => {
            let left = path(arguments.next(), "missing left proof result")?;
            let right = path(arguments.next(), "missing right proof result")?;
            let left_spec = path(arguments.next(), "missing left proof's spec.kore")?;
            let right_spec = path(arguments.next(), "missing right proof's spec.kore")?;
            no_more(arguments)?;
            compare_patterns(&left, &right, &left_spec, &right_spec)
        }
        command => Err(failure(format!(
            "unknown command {command:?}; expected split, classify, assert-spec, or compare-patterns"
        ))),
    }
}

fn assert_spec(
    input: &Path,
    spec_module: &str,
    semantic_module: &str,
    claim_label: &str,
) -> Result<(), Box<dyn Error>> {
    let definition = parse_definition(&fs::read_to_string(input)?)?;
    let [module] = definition.modules.as_slice() else {
        return Err(failure(format!(
            "specification must contain exactly one module; found {}",
            definition.modules.len()
        )));
    };
    if module.name != spec_module {
        return Err(failure(format!(
            "specification module differs: expected {spec_module:?}, found {:?}",
            module.name
        )));
    }

    let mut imports = 0_usize;
    let mut claims = 0_usize;
    for sentence in &module.sentences {
        match sentence {
            Sentence::Import { module, .. } if module == semantic_module => imports += 1,
            Sentence::Import { module, .. } => {
                return Err(failure(format!(
                    "specification imports unexpected module {module:?}"
                )));
            }
            Sentence::Claim { attributes, .. } => {
                let label = string_attribute(attributes, "label")?.ok_or_else(|| {
                    failure("specification claim has no exact string label attribute")
                })?;
                if label != claim_label {
                    return Err(failure(format!(
                        "specification claim label differs: expected {claim_label:?}, found {label:?}"
                    )));
                }
                claims += 1;
            }
            _ => {
                return Err(failure(
                    "specification contains a non-import, non-claim sentence",
                ));
            }
        }
    }
    if imports != 1 || claims != 1 {
        return Err(failure(format!(
            "specification must contain one semantic import and one claim; imports={imports}, claims={claims}"
        )));
    }
    println!("PASS proof spec: module={spec_module} claim={claim_label}");
    Ok(())
}

/// Compare two proofs' residuals, each with the claim its run proved (the one claim of its
/// `spec.kore`).
///
/// A residual's free variables are its claim's: each stands for the value the claim gave it, so
/// two residuals agree only where they say the same of the same claim variables. Each residual is
/// therefore renamed with its own claim as context ([`normalize_with_context`]): a claim variable
/// is named by its first free occurrence in the claim, whatever each run wrote it as (a claim's
/// anonymous variable has no name of its own, and each frontend gives it one). That pairs the two
/// residuals' claim variables only if the two claims are one claim in those names, which is
/// checked first.
fn compare_patterns(
    left: &Path,
    right: &Path,
    left_spec: &Path,
    right_spec: &Path,
) -> Result<(), Box<dyn Error>> {
    let left_claim = only_claim(left_spec)?;
    let right_claim = only_claim(right_spec)?;
    if residual_form(&left_claim, &left_claim) != residual_form(&right_claim, &right_claim) {
        return Err(failure(
            "the two proofs' claims differ, so their residuals' claim variables cannot be paired",
        ));
    }
    let left_pattern = parse_pattern(&fs::read_to_string(left)?)?;
    let right_pattern = parse_pattern(&fs::read_to_string(right)?)?;
    if residual_form(&left_pattern, &left_claim) != residual_form(&right_pattern, &right_claim) {
        return Err(failure("normalized parsed proof-result patterns differ"));
    }
    println!("PASS proof patterns: normalized parsed results are identical");
    Ok(())
}

/// `pattern` renamed with `claim` as its context, then with its conjunctions and maps ordered.
fn residual_form(pattern: &Pattern, claim: &Pattern) -> Pattern {
    let mut pattern = pattern.clone();
    normalize_with_context(&mut pattern, claim);
    normalize_residual_pattern(&mut pattern);
    pattern
}

/// The pattern of the one claim of the definition in `spec`.
fn only_claim(spec: &Path) -> Result<Pattern, Box<dyn Error>> {
    let definition = parse_definition(&fs::read_to_string(spec)?)?;
    let mut claims = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Claim { pattern, .. } => Some(pattern.as_ref().clone()),
            _ => None,
        });
    match (claims.next(), claims.next()) {
        (Some(claim), None) => Ok(claim),
        _ => Err(failure(format!(
            "{} does not hold exactly one claim",
            spec.display()
        ))),
    }
}

fn normalize_residual_pattern(pattern: &mut Pattern) {
    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::Or { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => {
            for argument in arguments {
                normalize_residual_pattern(argument);
            }
        }
        Pattern::And { arguments, sort } => {
            for argument in arguments.iter_mut() {
                normalize_residual_pattern(argument);
            }
            let mut flattened = Vec::new();
            for mut argument in std::mem::take(arguments) {
                match &mut argument {
                    Pattern::And {
                        sort: child_sort,
                        arguments: child_arguments,
                    } if *child_sort == *sort => {
                        flattened.extend(std::mem::take(child_arguments));
                    }
                    _ => flattened.push(argument),
                }
            }
            flattened.sort();
            *arguments = flattened;
        }
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => normalize_residual_pattern(argument),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            normalize_residual_pattern(left);
            normalize_residual_pattern(right);
        }
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => normalize_residual_pattern(body),
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => {}
    }

    let Pattern::Application { symbol, arguments } = pattern else {
        return;
    };
    if symbol.name != "Lbl'Unds'Map'Unds'" {
        return;
    }
    let symbol = symbol.clone();
    let mut leaves = Vec::new();
    flatten_application(std::mem::take(arguments), &symbol, &mut leaves);
    leaves.sort();
    let Some(first) = leaves.first().cloned() else {
        return;
    };
    let mut rebuilt = leaves
        .into_iter()
        .skip(1)
        .fold(first, |left, right| Pattern::Application {
            symbol: symbol.clone(),
            arguments: vec![left, right],
        });
    if let Pattern::Application {
        arguments: rebuilt_arguments,
        ..
    } = &mut rebuilt
    {
        *arguments = std::mem::take(rebuilt_arguments);
    } else {
        *arguments = vec![rebuilt];
    }
}

fn flatten_application(
    arguments: Vec<Pattern>,
    symbol: &k_rust::kore::ast::Symbol,
    output: &mut Vec<Pattern>,
) {
    for mut argument in arguments {
        match &mut argument {
            Pattern::Application {
                symbol: child_symbol,
                arguments: child_arguments,
            } if *child_symbol == *symbol => {
                flatten_application(std::mem::take(child_arguments), symbol, output);
            }
            _ => output.push(argument),
        }
    }
}

fn split(
    input: &Path,
    output: &Path,
    semantic_module: &str,
    spec_module: &str,
    labels: &[String],
) -> Result<(), Box<dyn Error>> {
    if output.exists() {
        return Err(failure(format!(
            "refusing to overwrite output directory {}",
            output.display()
        )));
    }
    if labels.is_empty() || labels.iter().any(String::is_empty) {
        return Err(failure("split requires one or more nonempty claim labels"));
    }
    let expected = labels.iter().cloned().collect::<BTreeSet<_>>();
    if expected.len() != labels.len() {
        return Err(failure("split claim labels are not unique"));
    }
    let label_prefix = format!("{semantic_module}.");

    let mut definition = parse_definition(&fs::read_to_string(input)?)?;
    let matches = definition
        .modules
        .iter()
        .enumerate()
        .filter_map(|(index, module)| (module.name == semantic_module).then_some(index))
        .collect::<Vec<_>>();
    let [module_index] = matches.as_slice() else {
        return Err(failure(format!(
            "expected one semantic module {semantic_module:?}, found {}",
            matches.len()
        )));
    };

    let mut claims = BTreeMap::<String, Sentence>::new();
    for (index, module) in definition.modules.iter_mut().enumerate() {
        let mut retained = Vec::new();
        for sentence in module.sentences.drain(..) {
            if let Sentence::Claim { attributes, .. } = &sentence {
                let qualified_label = string_attribute(attributes, "label")?.ok_or_else(|| {
                    failure("native proof claim has no exact string label attribute")
                })?;
                let label = qualified_label
                    .strip_prefix(&label_prefix)
                    .filter(|label| !label.is_empty() && !label.contains('.'))
                    .ok_or_else(|| {
                        failure(format!(
                            "native proof claim {qualified_label:?} is not exactly qualified by {semantic_module:?}"
                        ))
                    })?
                    .to_owned();
                if index != *module_index {
                    return Err(failure(format!(
                        "native claim {label:?} occurs outside {semantic_module:?}"
                    )));
                }
                if !expected.contains(&label) {
                    return Err(failure(format!(
                        "unaccounted native claim {label:?}; split is fail-closed"
                    )));
                }
                if claims.insert(label.clone(), sentence).is_some() {
                    return Err(failure(format!("duplicate native claim {label:?}")));
                }
            } else {
                retained.push(sentence);
            }
        }
        module.sentences = retained;
    }
    let present = claims.keys().cloned().collect::<BTreeSet<_>>();
    if present != expected {
        let absent = expected.difference(&present).collect::<Vec<_>>();
        return Err(failure(format!("native claims are absent: {absent:?}")));
    }

    without_locations(&mut definition);
    for claim in claims.values_mut() {
        if let Sentence::Claim { attributes, .. } = claim {
            attributes.0.retain(|attribute| !is_location(attribute));
        }
    }
    fs::create_dir_all(output.join("specs"))?;
    let printer = Printer::pretty(100);
    write_kore(
        &output.join("definition.kore"),
        printer.print_definition(&definition),
    )?;
    for label in labels {
        let sentence = claims
            .remove(label)
            .ok_or_else(|| failure(format!("native claim disappeared: {label:?}")))?;
        let spec = claim_spec(semantic_module, spec_module, sentence);
        write_kore(
            &output.join("specs").join(format!("{label}.kore")),
            printer.print_definition(&spec),
        )?;
    }
    println!(
        "PASS native split: module={semantic_module} claims={} output={}",
        labels.len(),
        output.display()
    );
    Ok(())
}

const LOCATION_ATTRIBUTE: &str = "org'Stop'kframework'Stop'attributes'Stop'Location";

/// Whether `attribute` is a `Location`: a place in the text a sentence was read from.
fn is_location(attribute: &Pattern) -> bool {
    matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == LOCATION_ATTRIBUTE)
}

/// Removes every `Location` attribute of `definition`'s modules and sentences.
fn without_locations(definition: &mut Definition) {
    definition
        .attributes
        .0
        .retain(|attribute| !is_location(attribute));
    for module in &mut definition.modules {
        module
            .attributes
            .0
            .retain(|attribute| !is_location(attribute));
        for sentence in &mut module.sentences {
            let (Sentence::Import { attributes, .. }
            | Sentence::SortDeclaration { attributes, .. }
            | Sentence::SymbolDeclaration { attributes, .. }
            | Sentence::AliasDeclaration { attributes, .. }
            | Sentence::Axiom { attributes, .. }
            | Sentence::Claim { attributes, .. }) = sentence;
            attributes.0.retain(|attribute| !is_location(attribute));
        }
    }
}

fn claim_spec(semantic_module: &str, spec_module: &str, sentence: Sentence) -> Definition {
    Definition {
        attributes: Attributes::default(),
        modules: vec![Module {
            name: spec_module.to_owned(),
            sentences: vec![
                Sentence::Import {
                    module: semantic_module.to_owned(),
                    attributes: Attributes::default(),
                },
                sentence,
            ],
            attributes: Attributes::default(),
        }],
    }
}

fn classify(path: &Path) -> Result<(), Box<dyn Error>> {
    let pattern = parse_pattern(&fs::read_to_string(path)?)?;
    let status = match pattern {
        Pattern::Top { .. } => "proved",
        Pattern::Bottom { .. } => "failed",
        _ => "incomplete",
    };
    println!("{status}");
    Ok(())
}

fn string_attribute<'a>(
    attributes: &'a Attributes,
    name: &str,
) -> Result<Option<&'a str>, Box<dyn Error>> {
    use crate::kore_attributes::StringAttributeError;
    crate::kore_attributes::string_attribute(attributes, name).map_err(|error| {
        failure(match error {
            StringAttributeError::NonUtf8 => format!("attribute {name:?} is not UTF-8"),
            StringAttributeError::NotOneString => {
                format!("attribute {name:?} is not exactly one string")
            }
            StringAttributeError::Duplicate => format!("duplicate attribute {name:?}"),
        })
    })
}

fn write_kore(path: &Path, mut text: String) -> Result<(), Box<dyn Error>> {
    if !text.ends_with('\n') {
        text.push('\n');
    }
    fs::write(path, text)?;
    Ok(())
}

fn path(value: Option<OsString>, message: &str) -> Result<PathBuf, Box<dyn Error>> {
    value.map(PathBuf::from).ok_or_else(|| failure(message))
}

fn utf8(value: Option<OsString>, message: &str) -> Result<String, Box<dyn Error>> {
    value
        .ok_or_else(|| failure(message))?
        .into_string()
        .map_err(|_| failure(message))
}

fn no_more(mut arguments: impl Iterator<Item = OsString>) -> Result<(), Box<dyn Error>> {
    if arguments.next().is_none() {
        Ok(())
    } else {
        Err(failure("too many arguments"))
    }
}

fn failure(message: impl Into<String>) -> Box<dyn Error> {
    Box::new(io::Error::other(message.into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust::kore::ast::{Sort, Symbol};

    fn sort() -> Sort {
        Sort::Application {
            name: "SortGeneratedTopCell".to_owned(),
            arguments: Vec::new(),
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

    #[test]
    fn residual_normalization_is_narrowly_and_map_associative_commutative() {
        let map = "Lbl'Unds'Map'Unds'";
        let a = Pattern::String("a".into());
        let b = Pattern::String("b".into());
        let c = Pattern::String("c".into());
        let mut left = Pattern::And {
            sort: sort(),
            arguments: vec![
                application(map, vec![b.clone(), a.clone()]),
                Pattern::And {
                    sort: sort(),
                    arguments: vec![c.clone(), a.clone()],
                },
            ],
        };
        let mut right = Pattern::And {
            sort: sort(),
            arguments: vec![a.clone(), c, application(map, vec![a.clone(), b])],
        };
        normalize_residual_pattern(&mut left);
        normalize_residual_pattern(&mut right);
        assert_eq!(left, right);

        let mut ordered = application("ordinary", vec![a.clone(), Pattern::String("b".into())]);
        let mut reversed = application("ordinary", vec![Pattern::String("b".into()), a]);
        normalize_residual_pattern(&mut ordered);
        normalize_residual_pattern(&mut reversed);
        assert_ne!(ordered, reversed);
    }

    /// The split writes no `Location`, so a whitespace edit of the definition's Rust, which moves
    /// every place after it, leaves the split definition and specifications byte for byte.
    #[test]
    fn the_split_writes_no_location() {
        let kore = |line: u32| {
            format!(
                "[]\nmodule MAIN\n  sort SortFoo{{}} [org'Stop'kframework'Stop'attributes'Stop'Location{{}}(\"Location({line},1,{line},5)\"), org'Stop'kframework'Stop'attributes'Stop'Source{{}}(\"Source(p/src/lib.rs)\")]\n  claim{{}} \\top{{SortFoo{{}}}}() [label{{}}(\"MAIN.c\"), org'Stop'kframework'Stop'attributes'Stop'Location{{}}(\"Location({line},1,{line},9)\")]\nendmodule [org'Stop'kframework'Stop'attributes'Stop'Location{{}}(\"Location(1,1,{line},1)\")]\n"
            )
        };
        let temporary = krs_test_support::temp_dir();
        let directory = temporary.path();
        let mut outputs = Vec::new();
        for line in [3, 4] {
            let input = directory.join(format!("in-{line}.kore"));
            fs::write(&input, kore(line)).unwrap();
            let output = directory.join(format!("out-{line}"));
            split(&input, &output, "MAIN", "SPEC", &["c".to_owned()]).unwrap();
            let definition = fs::read_to_string(output.join("definition.kore")).unwrap();
            let spec = fs::read_to_string(output.join("specs/c.kore")).unwrap();
            assert!(!definition.contains("Location") && !spec.contains("Location"));
            assert!(definition.contains("Source(p/src/lib.rs)"));
            outputs.push((definition, spec));
        }
        assert_eq!(outputs[0], outputs[1]);
    }

    /// Residuals compare in their claims' names: a claim variable is paired by its place in the
    /// claim, whatever each side writes it as, and two different claims pair nothing.
    #[test]
    fn residuals_compare_in_their_claims_names() {
        let temporary = krs_test_support::temp_dir();
        let directory = temporary.path();
        let write = |name: &str, text: String| {
            let path = directory.join(name);
            fs::write(&path, text).unwrap();
            path
        };
        let spec = |name: &str, claims: &[&str]| {
            let mut sentences = String::new();
            for claim in claims {
                sentences.push_str("  claim{} ");
                sentences.push_str(claim);
                sentences.push_str(" []\n");
            }
            write(
                name,
                format!(
                    "[]\nmodule M\n  sort SortS{{}} []\n  symbol Lblf{{}}(SortS{{}}, SortS{{}}) : SortS{{}} []\n{sentences}endmodule []\n"
                ),
            )
        };
        let claim = |first: &str, second: &str, right: &str| {
            format!(
                "\\equals{{SortS{{}}, SortS{{}}}}(Lblf{{}}({first}:SortS{{}}, {second}:SortS{{}}), {right}:SortS{{}})"
            )
        };
        let residual = |name: &str, first: &str, second: &str| {
            write(
                name,
                format!("Lblf{{}}({first}:SortS{{}}, {second}:SortS{{}})"),
            )
        };
        let named = spec("named.kore", &[&claim("VarX", "VarY", "VarX")]);
        let ordered = residual("ordered.kore", "VarX", "VarY");
        let swapped = residual("swapped.kore", "VarY", "VarX");
        assert!(compare_patterns(&ordered, &ordered, &named, &named).is_ok());
        let error = compare_patterns(&ordered, &swapped, &named, &named).unwrap_err();
        assert!(error.to_string().contains("patterns differ"));

        // One claim whose second variable each side writes otherwise.
        let generated = spec("generated.kore", &[&claim("VarX", "VarGen0", "VarX")]);
        let counted = spec("counted.kore", &[&claim("VarX", "VarCounter7", "VarX")]);
        let left = residual("left.kore", "VarGen0", "VarX");
        let right = residual("right.kore", "VarCounter7", "VarX");
        assert!(compare_patterns(&left, &right, &generated, &counted).is_ok());

        let other = spec("other.kore", &[&claim("VarX", "VarY", "VarY")]);
        let error = compare_patterns(&ordered, &ordered, &named, &other).unwrap_err();
        assert!(error.to_string().contains("claims differ"));

        for (name, claims) in [
            ("none.kore", Vec::new()),
            (
                "two.kore",
                vec![claim("VarX", "VarY", "VarX"), claim("VarX", "VarY", "VarY")],
            ),
        ] {
            let claims: Vec<&str> = claims.iter().map(String::as_str).collect();
            let path = spec(name, &claims);
            let error = compare_patterns(&ordered, &ordered, &path, &named).unwrap_err();
            assert!(error.to_string().contains("exactly one claim"));
        }
    }
}
