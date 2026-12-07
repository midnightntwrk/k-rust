//! Inner parsing is a six-layer pipeline: grammar construction, global-winner scanning,
//! agenda-driven Earley recognition, packed-forest normalization, sort inference, and
//! tree disambiguation/lowering. Bubble drivers count work with
//! `Counter::KompileRuleBubblesParsed`; each algorithm module documents its own cost.

mod bubble_cache;
mod config;
mod location;
mod parser;
mod programs;
mod rules;
mod sort_universe;

pub use bubble_cache::{BubbleParseCache, BubbleParseCacheStats, with_bubble_parse_cache};
pub use config::{ConfigError, resolve_configuration_bubbles};
pub(crate) use parser::TokenRegex;
#[cfg(feature = "cli")]
pub(crate) use parser::exclusion::{Exclusions, NodeShape};
pub use parser::{
    AmbiguityPlace, AmbiguousParse, BuiltinLayoutKind, CyclicDerivation, DiagnosticWork, Grammar,
    HaltReason, LISTED_READINGS, LITERAL_FIRST, LayoutObservation, LayoutPatternInfo, LayoutSpan,
    LexingHalt, LexingView, NoParseInput, NoParseNotes, PER_PRODUCTION, PER_PRODUCTION_TOKEN,
    ParseError, ProgramTextConstruct, ProgramTextPhrase, ShadowedToken, TokenPrecedenceDeclaration,
};
#[cfg(feature = "cli")]
pub(crate) use parser::{
    DEFAULT_LAYOUT, LiteralMention, beside_regex_halt_message, concretize_parametric_productions,
    parse_apply_priority, two_precedences_halt_message,
};
pub(crate) use programs::LOCATION_LABEL;
pub use programs::{
    ParseProvenance, ParsedProgram, PresentedProgram, ProductionField, ProductionMetadata,
    ProgramError, ProgramParseError, ProgramParser, TermOccurrence, UNNAMED_PROGRAM,
    definition_with_named_projections, parse_program, program_file_name,
};
#[cfg(feature = "cli")]
pub(crate) use programs::{
    prepared_bison_program_sentences, program_lexeme_view, program_start_sort,
};
pub use rules::{
    RuleError, RuleParseError, Z3Pick, Z3RequiredAmbiguity, Z3RequiredSentence, parse_rule_content,
    resolve_rule_bubbles,
};
pub(crate) use rules::{
    grammar_injectable_sentences, grammar_injected_sentences, helper_productions,
    resolve_rule_bubbles_with_resolved, rule_language_productions,
};
pub(crate) use sort_universe::unbound_sorts;

use crate::definition::{AttributeKey, Attributes};
use k_rust_backend::open_point::ParameterReading;

/// Write on `attributes` the readings of registry rows a parse of its sentence took
/// ([`AttributeKey::ParseReadings`]), adding each not already listed, in order; nothing where
/// `readings` is empty.
pub(crate) fn record_parse_readings(attributes: &mut Attributes, readings: &[ParameterReading]) {
    if readings.is_empty() {
        return;
    }
    let mut listed = parse_readings(attributes);
    for reading in readings {
        let pair = (reading.parameter.to_owned(), reading.reading.to_owned());
        if !listed.contains(&pair) {
            listed.push(pair);
        }
    }
    attributes.set(
        AttributeKey::ParseReadings,
        serde_json::Value::Array(
            listed
                .into_iter()
                .map(|(parameter, reading)| serde_json::json!([parameter, reading]))
                .collect(),
        ),
    );
}

/// The readings of registry rows a parse of the sentence carrying `attributes` took, as
/// `(parameter, reading)` names ([`AttributeKey::ParseReadings`]); empty without the key.
#[must_use]
pub fn parse_readings(attributes: &Attributes) -> Vec<(String, String)> {
    attributes
        .value(AttributeKey::ParseReadings)
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|pair| match pair.as_array()?.as_slice() {
            [parameter, reading] => Some((
                parameter.as_str()?.to_owned(),
                reading.as_str()?.to_owned(),
            )),
            _ => None,
        })
        .collect()
}

/// [`parse_readings`], each as the registry row's reading a KORE list carries
/// (`k_rust_backend::open_point::Parameter::listed`): what an emitted axiom's
/// `kRustAxiomReadings`, a claim's `kRustClaimReadings` and a start's readings list of the
/// sentence's parse. Every pair is one the parse wrote from a row's own reading
/// ([`record_parse_readings`]), so each names one.
pub(crate) fn listed_parse_readings(attributes: &Attributes) -> Vec<ParameterReading> {
    parse_readings(attributes)
        .iter()
        .filter_map(|(parameter, reading)| {
            let row = k_rust_backend::open_point::Parameter::listed(parameter);
            let listed = row.and_then(|row| {
                let reading = row.readings.iter().copied().find(|known| known == reading)?;
                Some(ParameterReading {
                    parameter: row.name,
                    reading,
                })
            });
            debug_assert!(listed.is_some(), "{parameter}={reading} names a registry reading");
            listed
        })
        .collect()
}
