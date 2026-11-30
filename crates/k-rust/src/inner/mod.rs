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
    AmbiguityPlace, AmbiguousParse, CyclicDerivation, DiagnosticWork, Grammar, HaltReason,
    LISTED_READINGS, LITERAL_FIRST, LexingHalt, LexingView, NoParseInput, NoParseNotes,
    PER_PRODUCTION, PER_PRODUCTION_TOKEN, ParseError, ProgramTextConstruct, ProgramTextPhrase,
    ShadowedToken, TokenPrecedenceDeclaration,
};
#[cfg(feature = "cli")]
pub(crate) use parser::{
    DEFAULT_LAYOUT, LiteralMention, beside_regex_halt_message, concretize_parametric_productions,
    parse_apply_priority, two_precedences_halt_message,
};
pub(crate) use programs::LOCATION_LABEL;
pub use programs::{
    ParsedProgram, PresentedProgram, ProgramError, ProgramParseError, ProgramParser,
    UNNAMED_PROGRAM, definition_with_named_projections, parse_program, program_file_name,
};
#[cfg(feature = "cli")]
pub(crate) use programs::{
    prepared_bison_program_sentences, program_lexeme_view, program_start_sort,
};
pub use rules::{RuleError, RuleParseError, parse_rule_content, resolve_rule_bubbles};
pub(crate) use rules::{
    grammar_injectable_sentences, grammar_injected_sentences, helper_productions,
    resolve_rule_bubbles_with_resolved, rule_language_productions,
};
pub(crate) use sort_universe::unbound_sorts;
