//! ```toml algorithm
//! id = "definition.outer.requires"
//! name = "source loading by traversal of the require graph"
//! sites = ["Loader::visit", "load_impl"]
//! variable = "F = source files; E = require edges; B = source bytes; P = provided sources; F_b = sources in the prepared base's source table, 0 without a base; T_b = size of that table with its offset maps"
//! counters = []
//! no_counter = "source-require traversal has no dedicated counter"
//! consumes = [{ type = "k_rust::outer::ResolvedSource", role = "resolved source text" }]
//! produces = [{ type = "k_rust::outer::LoadedDefinition", role = "loaded definition" }]
//!
//! [[cost]]
//! mode = "Loader::visit over the require graph"
//! bound = "O(F x (F + F_b) + E x P + B) plus definition.outer.parse for each file"
//!
//! [[cost]]
//! mode = "load_impl"
//! bound = "the Loader::visit cost plus one O(T_b) copy of the base's source table, plus lower_files and finish_load, whose phases are bounded by definition.outer.lower, definition.outer.select_modules, definition.configuration.expand, definition.resolve.imports, and parser.bubble.rules"
//! ```
//!
//! Source loading follows the `requires` DFS, lowers the parsed files, and then runs the ordered load phases that select modules, expand configurations, resolve sorts, and parse rule bubbles.
//! Complexity: O(F x (F + F_b) + E x P + B) over files, base sources, require edges, provided sources, and source bytes: the source table starts as a copy of the prepared base's, `SourceTable::intern_extraction` finds each visited extraction by a linear scan of the interned sources, comparing offset maps only for an equal raw source, and each require edge scans `provided_sources`.
//! Each source is visited once and each selection scans reachable modules; phase timings measure the driver.
//!
//! Recursive, host-independent loading of outer-syntax source graphs.

use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    ffi::OsStr,
    fmt,
    path::Path,
};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::definition::AttributeKey;
use crate::kast::Sort;
use crate::{
    builtin,
    definition::{
        ConfigurationError, Definition, FlatImport, Location, ResolveError, ResolvedDefinition,
        Sentence, apply_sort_synonyms_with_resolved, check_outer_modules, check_sort_synonyms,
        check_sorts, json::ProvenanceDefinition,
    },
    diagnostic::{Diagnostic, DiagnosticCode, DiagnosticPolicy, Severity},
    inner::{
        ConfigError, RuleError, resolve_configuration_bubbles, resolve_rule_bubbles_with_resolved,
    },
    kast::WellKnownModule,
    kompile::{
        SortInjectionError,
        pipeline::{DeepestTerm, load_phase},
    },
    provenance::{
        InputSpace, LogicalSourceId, SourceTable, input_sentence_kinds, stamp_input_addresses,
    },
    timings::PhaseTimings,
};

use super::{MarkdownError, extract_fenced_k_code_with_map};
use super::{
    ParseError, Position, Sentence as OuterSentence, SourceFile, Span, SyntaxBody,
    lower::lower_files, parse,
};

mod selection;
pub use selection::{SyntaxModule, resolve_syntax_module};

/// Source text returned by a host resolver.
///
/// `source` is both the diagnostic name and the canonical identity used for
/// deduplication. Native callers should use a canonical path; browser callers
/// can use a stable URL or virtual-file identifier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedSource {
    pub source: String,
    pub logical: String,
    pub text: String,
}

impl ResolvedSource {
    pub fn new(source: impl Into<String>, text: impl Into<String>) -> Self {
        let source = source.into();
        Self {
            logical: source.clone(),
            source,
            text: text.into(),
        }
    }

    pub fn with_logical(mut self, logical: impl Into<String>) -> Self {
        self.logical = logical.into();
        self
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoadOptions {
    pub markdown_selector: String,
    /// Additional roots loaded before the entry source, such as K's implicit prelude.
    pub implicit_sources: Vec<ResolvedSource>,
    /// Module attributes excluded by the selected backend before configuration and rule parsing.
    pub excluded_module_attributes: Vec<String>,
    /// Module that owns the configuration when it differs from the selected main module.
    pub configuration_module: Option<String>,
    /// Concrete checkout root stripped from resolver paths to form stable logical names.
    pub project_root: Option<String>,
    /// Filtering and severity policy for diagnostics produced while loading sources.
    pub diagnostics: DiagnosticPolicy,
}

impl Default for LoadOptions {
    fn default() -> Self {
        Self {
            markdown_selector: "k".into(),
            implicit_sources: Vec::new(),
            excluded_module_attributes: Vec::new(),
            configuration_module: None,
            project_root: None,
            diagnostics: DiagnosticPolicy::default(),
        }
    }
}

/// Resolves a `requires` path without coupling the portable frontend to a filesystem, URL loader, editor workspace, or JavaScript host.
///
/// `requiring_source` is the stable identity returned for the source containing the requirement.
/// The loader normalizes deprecated builtin `.k` names to their current `.md` names before passing `required` to the resolver.
pub trait SourceResolver {
    fn resolve(&mut self, requiring_source: &str, required: &str)
    -> Result<ResolvedSource, String>;
}

impl<F> SourceResolver for F
where
    F: FnMut(&str, &str) -> Result<ResolvedSource, String>,
{
    fn resolve(
        &mut self,
        requiring_source: &str,
        required: &str,
    ) -> Result<ResolvedSource, String> {
        self(requiring_source, required)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LoadError {
    Markdown {
        source: String,
        error: MarkdownError,
    },
    Parse {
        source: String,
        error: ParseError,
    },
    ResolveRequire {
        source: String,
        required: String,
        span: Span,
        message: String,
    },
    DuplicateModule {
        name: String,
        first_source: String,
        second_source: String,
    },
    PreparedModuleMismatch {
        name: String,
        first_source: String,
        first_location: [u32; 4],
        second_source: String,
        second_location: [u32; 4],
    },
    ExcludedMainModule {
        module: String,
        attribute: String,
    },
    ExcludedSyntaxModule {
        module: String,
        attribute: String,
    },
    MissingSyntaxModule(String),
    MissingConfigurationModule(String),
    SourceDiagnostics(Vec<Diagnostic>),
    DefinitionResolution(ResolveError),
    Configuration(ConfigError),
    ConfigurationExpansion(ConfigurationError),
    /// The program grammar of the compiled syntax or main module stops at an open point of how
    /// its tokens lex ([`crate::inner::ParseError::LiteralBesideRegexOpen`]): a refusal at an
    /// open point, not a judgement that the text is invalid.
    ProgramLexing(Box<crate::inner::ParseError>),
    RuleParsing(RuleError),
    /// A structured rule-like sentence whose labels carry sort parameters, which are inferred;
    /// the error names the sentence by its module and index in the caller's definition.
    LabelParameters(SortInjectionError),
    /// A [`Sentence::Configuration`] in parts passed to [`LoadedDefinition::from_loaded_parts`],
    /// named by its module and index; only a loader route expands configurations.
    UnexpandedConfiguration {
        module: String,
        sentence: usize,
    },
    /// A [`Sentence::Bubble`] in a definition at the loaded stage: text that no inner parser
    /// read, so it denotes no sentence. `sentence` is its index among the module's local
    /// sentences of the checked definition: `parts.definition` for
    /// [`LoadedDefinition::from_loaded_parts`], the loaded definition on a loader route.
    /// `source` and `location` are the bubble's own source attributes.
    UnparsedBubble {
        module: String,
        sentence: usize,
        sentence_type: String,
        source: Option<String>,
        location: Option<Location>,
    },
    /// A sentence whose visible sort synonyms have not been applied to its operands or attributes.
    UnappliedSortSynonym {
        module: String,
        sentence: usize,
        attribute: Option<AttributeKey>,
        synonym: Box<Sort>,
        sort: Box<Sort>,
        source: Option<String>,
        location: Option<Location>,
    },
    /// A placeholder cell-sort declaration that loading removes after configuration expansion.
    TemporaryCellSort {
        module: String,
        sentence: usize,
        sort: Box<Sort>,
        source: Option<String>,
        location: Option<Location>,
    },
}

impl fmt::Display for LoadError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Markdown { source, error } => {
                write!(
                    formatter,
                    "failed to extract K code from {source:?}: {error}"
                )
            }
            Self::Parse { source, error } => {
                write!(formatter, "failed to parse {source:?}: {error}")
            }
            Self::ResolveRequire {
                source,
                required,
                message,
                ..
            } => write!(
                formatter,
                "could not resolve {required:?} required by {source:?}: {message}"
            ),
            Self::DuplicateModule {
                name,
                first_source,
                second_source,
            } => write!(
                formatter,
                "module {name:?} is declared by both {first_source:?} and {second_source:?}"
            ),
            Self::PreparedModuleMismatch {
                name,
                first_source,
                first_location,
                second_source,
                second_location,
            } => {
                write!(
                    formatter,
                    "module {name:?} differs from previous declaration at {first_source:?} and {first_location:?}; redeclared at {second_source:?} and {second_location:?}"
                )?;
                if second_source.ends_with(".md") {
                    write!(
                        formatter,
                        ". This can happen if --md-selector differs for kompile and kprove"
                    )?;
                }
                Ok(())
            }
            Self::ExcludedMainModule { module, attribute } => {
                write!(
                    formatter,
                    "main module {module} has excluded attribute [{attribute}]"
                )
            }
            Self::MissingConfigurationModule(module) => {
                write!(
                    formatter,
                    "definition has no configuration module `{module}`"
                )
            }
            Self::ExcludedSyntaxModule { module, attribute } => write!(
                formatter,
                "syntax module {module} has excluded attribute [{attribute}]"
            ),
            Self::MissingSyntaxModule(module) => write!(
                formatter,
                "Could not find main syntax module with name {module} in definition."
            ),
            Self::SourceDiagnostics(diagnostics) => {
                write!(
                    formatter,
                    "outer source checks produced {} errors",
                    diagnostics.len()
                )
            }
            Self::DefinitionResolution(error) => error.fmt(formatter),
            Self::Configuration(error) => error.fmt(formatter),
            Self::ConfigurationExpansion(error) => error.fmt(formatter),
            Self::ProgramLexing(error) => error.fmt(formatter),
            Self::RuleParsing(error) => error.fmt(formatter),
            Self::LabelParameters(error) => error.fmt(formatter),
            Self::UnexpandedConfiguration { module, sentence } => write!(
                formatter,
                "sentence {sentence} of module {module:?} is an unexpanded configuration; a loaded definition has its configurations expanded, so load a structured definition with load_structured"
            ),
            Self::UnparsedBubble {
                module,
                sentence,
                sentence_type,
                source,
                location,
            } => {
                write_location(formatter, source, location)?;
                write!(
                    formatter,
                    "sentence {sentence} of module {module:?} is an unparsed {sentence_type:?} bubble; a loaded definition has every bubble parsed, and the loader parses only config, rule, claim, context and alias bubbles"
                )
            }
            Self::UnappliedSortSynonym {
                module,
                sentence,
                attribute,
                synonym,
                sort,
                source,
                location,
            } => {
                write_location(formatter, source, location)?;
                match attribute {
                    Some(key) => write!(
                        formatter,
                        "sentence {sentence} of module {module:?} names sort synonym {synonym} of {sort} in its `{}` attribute; a loaded definition has its sort synonyms applied",
                        key.as_str()
                    ),
                    None => write!(
                        formatter,
                        "sentence {sentence} of module {module:?} is a production over sort synonym {synonym} of {sort}; a loaded definition has its sort synonyms applied"
                    ),
                }
            }
            Self::TemporaryCellSort {
                module,
                sentence,
                sort,
                source,
                location,
            } => {
                write_location(formatter, source, location)?;
                write!(
                    formatter,
                    "sentence {sentence} of module {module:?} declares {sort} with the internal temporary-cell-sort-decl attribute, which loading removes once configuration expansion has declared the cell sorts"
                )
            }
        }
    }
}

impl Error for LoadError {}

fn write_location(
    formatter: &mut fmt::Formatter<'_>,
    source: &Option<String>,
    location: &Option<Location>,
) -> fmt::Result {
    match (source, location) {
        (Some(source), Some(location)) => write!(
            formatter,
            "{source}:{}:{}: ",
            location.start_line, location.start_column
        ),
        (Some(source), None) => write!(formatter, "{source}: "),
        _ => Ok(()),
    }
}

/// A completely loaded and import-resolved source graph, at the stage compilation is defined on.
///
/// Every value satisfies, by construction:
/// - [`resolved()`](Self::resolved) is the resolution of [`definition()`](Self::definition);
/// - `definition()` has no [`Sentence::Configuration`]: configuration expansion has run;
/// - `definition()` has no [`Sentence::Bubble`]: every bubble has been parsed;
/// - synonym application leaves every production unchanged in its module's visible view;
/// - no [`Sentence::SyntaxSort`] carries [`AttributeKey::TemporaryCellSortDecl`];
/// - no rule-like sentence carries a label with a written sort parameter;
/// - [`addressing()`](Self::addressing) names the input space of the sentences' input addresses.
///
/// The loader routes ([`load`], [`load_structured`] and their variants) and
/// [`from_loaded_parts`](Self::from_loaded_parts) are the only constructors, and every one of
/// them runs the same stage check in one constructor body, so compilation receives no value that
/// a caller assembled without these facts. A struct literal is rejected:
///
/// ```compile_fail,E0451
/// # use k_rust::{definition::{Definition, ResolvedDefinition}, outer::LoadedDefinition};
/// # fn build(definition: Definition, resolved: ResolvedDefinition) -> LoadedDefinition {
/// LoadedDefinition { files: Vec::new(), source_table: Default::default(), definition,
///     resolved, diagnostics: Vec::new() } // 2984df64
/// # }
/// ```
///
/// Naming every field does not help: the fields are private outside `outer::loader`.
///
/// ```compile_fail,E0451
/// # use k_rust::{definition::{Definition, ResolvedDefinition}, outer::{InputAddressing,
/// # LoadedDefinition}};
/// # fn build(definition: Definition, resolved: ResolvedDefinition) -> LoadedDefinition {
/// LoadedDefinition { files: Vec::new(), source_table: Default::default(), definition,
///     resolved, diagnostics: Vec::new(), addressing: InputAddressing::Compile }
/// # }
/// ```
///
/// The same parts go through the constructor, which establishes the facts:
///
/// ```
/// # use k_rust::{definition::Definition, outer::{LoadError, LoadedDefinition, LoadedParts}};
/// # fn build(definition: Definition) -> Result<LoadedDefinition, LoadError> {
/// LoadedDefinition::from_loaded_parts(LoadedParts { files: Vec::new(),
///     source_table: Default::default(), definition, diagnostics: Vec::new() })
/// # }
/// ```
///
/// A `LoadedDefinition` is `Send + Sync`, and nothing reads it but its methods and the compile
/// entry points, which take it by shared reference: one value, behind an `Arc`, may serve
/// [`Self::with_definition`] and [`crate::kompile::compile_loaded_definition`] on several
/// threads at once. Its lazily computed tables (those of [`ResolvedDefinition`]) are filled
/// idempotently from the definition, so which thread fills one does not change what it holds
/// (`docs/compatibility.md`, "Determinism and concurrency").
#[derive(Clone, Debug)]
pub struct LoadedDefinition {
    /// Parsed files in dependency-first `requires` order.
    files: Vec<SourceFile>,
    source_table: SourceTable,
    definition: Definition,
    resolved: ResolvedDefinition,
    /// Load-time warnings retained by the selected diagnostic policy.
    diagnostics: Vec<Diagnostic>,
    addressing: InputAddressing,
}

/// Which input space the input addresses of a [`LoadedDefinition`]'s sentences name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputAddressing {
    /// Positions in the argument of [`load_structured`]
    /// ([`InputSpace::Structured`]): the value is the
    /// unedited result of that call.
    Structured,
    /// Compilation addresses each sentence by its position in
    /// [`LoadedDefinition::definition`]
    /// ([`InputSpace::Compile`]).
    Compile,
}

/// The parts a [`LoadedDefinition`] is rebuilt from with [`LoadedDefinition::from_loaded_parts`].
#[derive(Clone, Debug)]
pub struct LoadedParts {
    /// Parsed files in dependency-first `requires` order.
    pub files: Vec<SourceFile>,
    pub source_table: SourceTable,
    /// A definition at the loaded stage: configurations expanded, bubbles parsed, no written
    /// label parameter, sort synonyms applied, no temporary cell-sort declaration.
    pub definition: Definition,
    /// Load-time warnings retained by the selected diagnostic policy.
    pub diagnostics: Vec<Diagnostic>,
}

impl LoadedDefinition {
    /// Rebuild a loaded definition from parts already at the loaded stage: an edit of a loaded
    /// definition, or one read back from a provenance artifact.
    ///
    /// Rejects a [`Sentence::Configuration`] with [`LoadError::UnexpandedConfiguration`]: the
    /// constructor does not expand, and a structured definition with a configuration goes
    /// through [`load_structured`], which does. Rejects a [`Sentence::Bubble`] with
    /// [`LoadError::UnparsedBubble`]: the constructor does not parse, and a definition with
    /// unparsed text goes through [`load_structured`], which does. Rejects a label with a written
    /// sort parameter with [`LoadError::LabelParameters`] and a temporary cell-sort declaration
    /// with [`LoadError::TemporaryCellSort`]. Resolves the definition and rejects unapplied
    /// synonyms in production operands or sort-valued attributes with [`LoadError::UnappliedSortSynonym`]. The
    /// addressing is [`InputAddressing::Compile`]: the parts are not the unedited result of
    /// [`load_structured`], so compilation addresses each sentence by its position in
    /// `parts.definition`.
    ///
    /// ```
    /// # use k_rust::{definition::{Definition, FlatModule, Sentence}, kast::{Sort, Term},
    /// #     outer::{LoadError, LoadedDefinition, LoadedParts}};
    /// # use std::sync::Arc;
    /// let configuration = Sentence::Configuration {
    ///     body: Term::apply("#cells", Vec::new()),
    ///     ensures: Term::Token { token: "true".into(), sort: Sort::new("Bool") },
    ///     attributes: Default::default(),
    /// };
    /// let module = FlatModule {
    ///     name: "MAIN".into(),
    ///     imports: Vec::new(),
    ///     local_sentences: vec![Arc::new(configuration)],
    ///     attributes: Default::default(),
    /// };
    /// let definition = Definition {
    ///     main_module: "MAIN".into(),
    ///     modules: vec![module],
    ///     attributes: Default::default(),
    /// };
    /// let error = LoadedDefinition::from_loaded_parts(LoadedParts {
    ///     files: Vec::new(),
    ///     source_table: Default::default(),
    ///     definition,
    ///     diagnostics: Vec::new(),
    /// })
    /// .unwrap_err();
    /// assert_eq!(
    ///     error,
    ///     LoadError::UnexpandedConfiguration { module: "MAIN".into(), sentence: 0 }
    /// );
    /// ```
    ///
    /// A configuration still in text form is a bubble, one stage earlier, and is rejected too:
    ///
    /// ```
    /// # use k_rust::{definition::{Definition, FlatModule, Sentence},
    /// #     outer::{LoadError, LoadedDefinition, LoadedParts}};
    /// # use std::sync::Arc;
    /// let bubble = Sentence::Bubble {
    ///     sentence_type: "config".into(),
    ///     contents: "<k> $PGM:K </k>".into(),
    ///     attributes: Default::default(),
    /// };
    /// let module = FlatModule {
    ///     name: "MAIN".into(),
    ///     imports: Vec::new(),
    ///     local_sentences: vec![Arc::new(bubble)],
    ///     attributes: Default::default(),
    /// };
    /// let definition = Definition {
    ///     main_module: "MAIN".into(),
    ///     modules: vec![module],
    ///     attributes: Default::default(),
    /// };
    /// let error = LoadedDefinition::from_loaded_parts(LoadedParts {
    ///     files: Vec::new(),
    ///     source_table: Default::default(),
    ///     definition,
    ///     diagnostics: Vec::new(),
    /// })
    /// .unwrap_err();
    /// assert_eq!(
    ///     error,
    ///     LoadError::UnparsedBubble {
    ///         module: "MAIN".into(),
    ///         sentence: 0,
    ///         sentence_type: "config".into(),
    ///         source: None,
    ///         location: None,
    ///     }
    /// );
    /// ```
    pub fn from_loaded_parts(parts: LoadedParts) -> Result<Self, LoadError> {
        Self::at_loaded_stage(parts, None)
    }

    /// The one constructor body: it holds the only struct literal of `LoadedDefinition`, and
    /// every route ends here. It decides the sentence-level facts of the loaded stage
    /// (`check_loaded_sentences`) before resolving, then resolves `parts.definition` unless the
    /// caller passes the resolution it already computed of exactly that definition. With that
    /// resolution, it also checks the fixpoint of synonym application in each module's view.
    fn at_loaded_stage(
        parts: LoadedParts,
        resolved: Option<ResolvedDefinition>,
    ) -> Result<Self, LoadError> {
        check_loaded_sentences(&parts.definition)?;
        let resolved = match resolved {
            Some(resolved) => resolved,
            None => ResolvedDefinition::resolve(&parts.definition)
                .map_err(LoadError::DefinitionResolution)?,
        };
        check_loaded_synonyms(&parts.definition, &resolved)?;
        Ok(Self {
            files: parts.files,
            source_table: parts.source_table,
            definition: parts.definition,
            resolved,
            diagnostics: parts.diagnostics,
            addressing: InputAddressing::Compile,
        })
    }

    /// The stage facts of this value, sentence-level and synonym application, decided again;
    /// compile entry asserts them in debug builds.
    pub(crate) fn check_stage(&self) -> Result<(), LoadError> {
        check_loaded_sentences(&self.definition)?;
        check_loaded_synonyms(&self.definition, &self.resolved)
    }

    /// [`from_loaded_parts`](Self::from_loaded_parts) of `definition` with this value's files,
    /// source table and diagnostics.
    ///
    /// It reads only `self` and `definition`, so several threads may relink mutants from one
    /// shared value at once, and each call returns what it returns alone on one thread
    /// (`docs/compatibility.md`, "Determinism and concurrency").
    pub fn with_definition(&self, definition: Definition) -> Result<Self, LoadError> {
        Self::from_loaded_parts(LoadedParts {
            files: self.files.clone(),
            source_table: self.source_table.clone(),
            definition,
            diagnostics: self.diagnostics.clone(),
        })
    }

    /// Consume the loaded definition and return the parts it can be rebuilt from.
    pub fn into_parts(self) -> LoadedParts {
        LoadedParts {
            files: self.files,
            source_table: self.source_table,
            definition: self.definition,
            diagnostics: self.diagnostics,
        }
    }

    /// The parsed files in dependency-first `requires` order.
    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }

    /// The source table for the loaded definition.
    pub fn source_table(&self) -> &SourceTable {
        &self.source_table
    }

    /// The definition compilation is defined on.
    pub fn definition(&self) -> &Definition {
        &self.definition
    }

    /// The resolution of the loaded definition.
    pub fn resolved(&self) -> &ResolvedDefinition {
        &self.resolved
    }

    /// The load-time diagnostics retained by the diagnostic policy.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// The input space the sentences' input addresses name.
    pub fn addressing(&self) -> InputAddressing {
        self.addressing
    }

    /// Append load-time diagnostics; they do not bear on the definition's stage.
    pub fn extend_diagnostics(&mut self, diagnostics: impl IntoIterator<Item = Diagnostic>) {
        self.diagnostics.extend(diagnostics)
    }

    /// Consume the loaded definition and return its definition.
    pub fn into_definition(self) -> Definition {
        self.definition
    }
}

/// The sentence-level facts of the loaded stage, decided once for every constructor.
///
/// A [`Sentence::Configuration`] has not been expanded into cell syntax and initializer rules,
/// and a [`Sentence::Bubble`] is text that no inner parser read: neither denotes what the
/// compile passes and KORE emission are defined on, which skip both, so either would vanish from
/// the compiled definition. Every other variant is a parsed sentence. The match names every
/// variant, so a new one does not compile until the loaded stage decides on it. Then rejects a
/// written label parameter. Temporary cell-sort declarations are lowering placeholders,
/// not declarations supplied by the expanded configuration, and must have been removed.
#[deny(clippy::wildcard_enum_match_arm)]
fn check_loaded_sentences(definition: &Definition) -> Result<(), LoadError> {
    for module in &definition.modules {
        for (index, sentence) in module.local_sentences.iter().enumerate() {
            match &**sentence {
                Sentence::Configuration { .. } => {
                    return Err(LoadError::UnexpandedConfiguration {
                        module: module.name.clone(),
                        sentence: index,
                    });
                }
                Sentence::Bubble {
                    sentence_type,
                    attributes,
                    ..
                } => {
                    return Err(LoadError::UnparsedBubble {
                        module: module.name.clone(),
                        sentence: index,
                        sentence_type: sentence_type.clone(),
                        source: attributes.source().map(str::to_owned),
                        location: attributes.location(),
                    });
                }
                Sentence::SyntaxSort {
                    sort, attributes, ..
                } if attributes.has(AttributeKey::TemporaryCellSortDecl) => {
                    return Err(LoadError::TemporaryCellSort {
                        module: module.name.clone(),
                        sentence: index,
                        sort: Box::new(sort.clone()),
                        source: attributes.source().map(str::to_owned),
                        location: attributes.location(),
                    });
                }
                Sentence::SyntaxSort { .. }
                | Sentence::SortSynonym { .. }
                | Sentence::SyntaxLexical { .. }
                | Sentence::Production { .. }
                | Sentence::SyntaxAssociativity { .. }
                | Sentence::SyntaxPriority { .. }
                | Sentence::ContextAlias { .. }
                | Sentence::Context { .. }
                | Sentence::Rule { .. }
                | Sentence::Claim { .. } => {}
            }
        }
    }
    reject_label_parameters(definition)
}

/// Check the normalization under the same visible synonyms used by application.
fn check_loaded_synonyms(
    definition: &Definition,
    resolved: &ResolvedDefinition,
) -> Result<(), LoadError> {
    if let Some(found) = crate::definition::first_unapplied_synonym(definition, resolved) {
        let module = definition
            .modules
            .iter()
            .find(|module| module.name == found.module)
            .expect("the unapplied sentence belongs to the checked definition");
        let attributes = module.local_sentences[found.sentence].attributes();
        return Err(LoadError::UnappliedSortSynonym {
            module: found.module,
            sentence: found.sentence,
            attribute: found.attribute,
            synonym: Box::new(found.synonym),
            sort: Box::new(found.sort),
            source: attributes.source().map(str::to_owned),
            location: attributes.location(),
        });
    }
    Ok(())
}

/// Reject the first rule-like sentence of `definition` whose label carries a written sort
/// parameter: label parameters are inferred, never written.
fn reject_label_parameters(definition: &Definition) -> Result<(), LoadError> {
    crate::definition::checks::reject_label_parameters_in_definition(definition).map_err(|error| {
        LoadError::LabelParameters(SortInjectionError::sentence_label_parameters(error))
    })
}

/// Identity of one authored module retained in a prepared definition.
///
/// The source basename and outer location preserve K's declaration identity, while the digest is
/// computed from the normalized parsed module rather than raw source formatting.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct PreparedModuleDeclaration {
    pub name: String,
    pub source: String,
    pub location: [u32; 4],
    pub digest: String,
}

/// Record the authored declarations that survived source-graph selection into `definition`.
pub fn prepared_module_declarations(
    files: &[SourceFile],
    definition: &Definition,
) -> Vec<PreparedModuleDeclaration> {
    definition
        .modules
        .iter()
        .filter_map(|selected| {
            let source = selected.attributes.source()?;
            let file = files.iter().find(|file| file.source == source)?;
            let module = file
                .modules
                .iter()
                .find(|module| module.name == selected.name)?;
            Some(prepared_module_declaration(file, module))
        })
        .collect()
}

/// Load one entry source, recursively resolve `requires`, lower all files with
/// one global tag index, and resolve the resulting module-import graph.
///
/// If the selected configuration module has no visible configuration, this text-loading route imports `DEFAULT-CONFIGURATION` when that module is present in the loaded graph.
pub fn load(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    resolver: &mut impl SourceResolver,
) -> Result<LoadedDefinition, LoadError> {
    load_with_options(entry, main_module, resolver, &LoadOptions::default())
}

pub fn load_with_options(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
) -> Result<LoadedDefinition, LoadError> {
    load_with_options_timed(entry, main_module, resolver, options).map(|(loaded, _)| loaded)
}

/// [`load_with_options`] that also returns the wall-clock duration of every load phase in
/// execution order.
pub fn load_with_options_timed(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
) -> Result<(LoadedDefinition, PhaseTimings), LoadError> {
    load_impl(
        entry,
        main_module,
        resolver,
        options,
        None,
        &SourceTable::default(),
        &[],
        &[],
        None,
    )
    .map(|(loaded, _, timings)| (loaded, timings))
}

/// Load a fresh compilation: the modules compilation processes, with their inner syntax parsed.
///
/// The loader keeps the following roots and their transitive imports, and drops every other
/// module before inner parsing:
/// - the main module;
/// - the syntax module: `syntax_module` when given, else `<MAIN>-SYNTAX` when the definition has
///   it, else the main module (with a fallback warning);
/// - the configuration module ([`LoadOptions::configuration_module`], else the main module);
/// - `K-REFLECTION`, `STDIN-STREAM`, `STDOUT-STREAM` and `MAP` when the definition has them;
/// - every module that has no bubble (rule, claim, context or configuration) and imports none
///   that has one;
/// - `DEFAULT-CONFIGURATION` when the configuration module's closure holds no configuration
///   after backend exclusion.
///
/// A retained module may lie outside the main module's import closure (an unimported syntax
/// module, for example). [`compile_loaded_definition`](crate::kompile::compile_loaded_definition)
/// runs every compile stage on the sentences of every retained module and emits only those of
/// the main module's import closure, so such a module's sentences can stop compilation without
/// contributing to the compiled theory: a rewrite rule of a module that sees no configuration is
/// refused at cell concretization with an error that names the rule and says it lies outside the
/// main module's import closure (`docs/compatibility.md`, beside the acceptance boundary).
///
/// Selection follows full outer validation and precedes backend exclusion and inner parsing.
/// [`load_import_closure_timed`] keeps the same modules for named roots without a syntax module;
/// generic, structured, and prepared-definition loading retain their separate policies.
/// The returned syntax name was resolved before backend exclusion; its fallback warning is
/// included in the loaded diagnostics under the supplied diagnostic policy.
pub fn load_for_compilation(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    syntax_module: Option<&str>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
) -> Result<(LoadedDefinition, String), LoadError> {
    load_for_compilation_timed(entry, main_module, syntax_module, resolver, options)
        .map(|(loaded, syntax, _)| (loaded, syntax))
}

/// [`load_for_compilation`] that also returns the wall-clock duration of every load phase in
/// execution order.
pub fn load_for_compilation_timed(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    syntax_module: Option<&str>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
) -> Result<(LoadedDefinition, String, PhaseTimings), LoadError> {
    let (loaded, syntax, timings) = load_impl(
        entry,
        main_module,
        resolver,
        options,
        None,
        &SourceTable::default(),
        &[],
        &[],
        Some(selection::ModuleSelection::Compilation { syntax_module }),
    )?;
    Ok((
        loaded,
        syntax.expect("compilation loading selects a syntax module"),
        timings,
    ))
}

/// Load the modules a command reads from a source definition, with their inner syntax parsed:
/// the main module, the configuration module ([`LoadOptions::configuration_module`], else the
/// main module), each module of `roots` that the definition has, the modules
/// [`load_for_compilation`] keeps whatever its roots, and the transitive imports of all of these.
/// Every other module is dropped before inner parsing.
///
/// A name of `roots` the definition lacks selects nothing; the caller reports it when it looks
/// the module up in the loaded definition. A module of `roots` that carries an excluded attribute
/// is removed by backend exclusion as from [`load_with_options`], so a lookup after the load finds
/// it exactly when an unselected load would.
///
/// Errors and warnings of the dropped modules are not reported, as fresh compilation does not
/// report them; outer validation still covers every module of every loaded file. Also returns the
/// wall-clock duration of every load phase in execution order.
pub fn load_import_closure_timed(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    roots: &[&str],
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
) -> Result<(LoadedDefinition, PhaseTimings), LoadError> {
    load_impl(
        entry,
        main_module,
        resolver,
        options,
        None,
        &SourceTable::default(),
        &[],
        &[],
        Some(selection::ModuleSelection::Roots(roots)),
    )
    .map(|(loaded, _, timings)| (loaded, timings))
}

/// Load a new source graph against a prepared definition and validate any re-read declarations.
///
/// `base` carries the source table that its term spans and origin receipts index. The loaded
/// definition's table starts as a copy of that table and interns the new graph's sources after it,
/// so every source identity of `base` keeps its meaning and a re-read source that is byte-identical
/// under the same logical name keeps its identity.
pub fn load_with_prepared_base(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
    base: &ProvenanceDefinition,
    provided_sources: &[String],
    prepared_modules: &[PreparedModuleDeclaration],
) -> Result<LoadedDefinition, LoadError> {
    load_with_prepared_base_timed(
        entry,
        main_module,
        resolver,
        options,
        base,
        provided_sources,
        prepared_modules,
    )
    .map(|(loaded, _)| loaded)
}

/// [`load_with_prepared_base`] with wall-clock timings for each load phase.
pub fn load_with_prepared_base_timed(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
    base: &ProvenanceDefinition,
    provided_sources: &[String],
    prepared_modules: &[PreparedModuleDeclaration],
) -> Result<(LoadedDefinition, PhaseTimings), LoadError> {
    load_impl(
        entry,
        main_module,
        resolver,
        options,
        Some(&base.definition),
        &base.source_table,
        provided_sources,
        prepared_modules,
        None,
    )
    .map(|(loaded, _, timings)| (loaded, timings))
}

#[allow(clippy::too_many_arguments)]
fn load_impl(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
    base: Option<&Definition>,
    base_sources: &SourceTable,
    provided_sources: &[String],
    prepared_modules: &[PreparedModuleDeclaration],
    selection: Option<selection::ModuleSelection<'_>>,
) -> Result<(LoadedDefinition, Option<String>, PhaseTimings), LoadError> {
    let main_module = main_module.into();
    let span_started = web_time::Instant::now();
    let mut timings = PhaseTimings::default();
    let mut loader = Loader {
        resolver,
        options,
        provided_sources,
        required_prepared_sources: BTreeSet::new(),
        states: BTreeMap::new(),
        files: Vec::new(),
        // The base's spans and receipts index its own table; new sources are interned after it,
        // so those identities need no remapping.
        source_table: base_sources.clone(),
        diagnostics: Vec::new(),
    };
    timings.time(load_phase::PARSE_SOURCES, || {
        for source in &options.implicit_sources {
            loader.visit(source.clone())?;
        }
        loader.visit(entry)
    })?;
    let selected_files = timings.time(load_phase::SELECT_SOURCE_FILES, || {
        validate_prepared_modules(&loader.files, prepared_modules)?;
        validate_and_select_modules(&loader.files)
    })?;
    let files_to_lower = selected_files.as_deref().unwrap_or(&loader.files);
    // Prepared sources are parsed again solely to validate their declarations under the current
    // selector. Their modules already exist in `base`; lowering any other module from the same
    // source would also reintroduce frontend utility modules that compilation deliberately left
    // outside the prepared semantic closure.
    let unprepared_files = (!loader.required_prepared_sources.is_empty()).then(|| {
        files_to_lower
            .iter()
            .cloned()
            .map(|mut file| {
                if loader.required_prepared_sources.contains(&file.source) {
                    file.modules.clear();
                }
                file
            })
            .collect::<Vec<_>>()
    });
    let files_to_lower = unprepared_files.as_deref().unwrap_or(files_to_lower);

    let mut definition = timings.time(load_phase::LOWER_FILES, || {
        lower_files(files_to_lower, &main_module).map_err(LoadError::SourceDiagnostics)
    })?;
    if let Some(base) = base {
        let base_modules = base
            .modules
            .iter()
            .map(|module| module.name.as_str())
            .collect::<std::collections::BTreeSet<_>>();
        // Invariant: the modules of `definition.modules` already decided are kept exactly when they are not both named in `base_modules` and sourced from one of `provided_sources`; each closure call decides one module with a `base_modules` lookup and a linear scan of `provided_sources`.
        definition.modules.retain(|module| {
            !base_modules.contains(module.name.as_str())
                || !module.attributes.source().is_some_and(|source| {
                    provided_sources.iter().any(|provided| provided == source)
                })
        });
        let mut modules = base.modules.clone();
        modules.append(&mut definition.modules);
        definition.modules = modules;
        definition.main_module = main_module;
    }
    let (loaded, syntax_module) = finish_load(
        definition,
        loader.files,
        loader.source_table,
        loader.diagnostics,
        options,
        false,
        selection,
        &mut timings,
    )?;
    timings.set_span_seconds(span_started.elapsed().as_secs_f64());
    Ok((loaded, syntax_module, timings))
}

/// Prepare an already-structured definition with the embedded builtin source closure.
///
/// `implicit_sources` are parsed and lowered before their modules are merged with `definition`; their `requires` paths resolve through [`builtin::embedded`].
/// `markdown_selector` therefore applies only to those implicit sources, never to the structured definition.
/// If the authored graph has a visible configuration, the unused `DEFAULT-CONFIGURATION` module and its imports are removed before the shared configuration and rule pipeline runs.
/// A structured definition without an authored configuration retains the ordinary fallback policy.
///
/// A `bracket` production may carry a label, as a source bracket with `symbol(...)` does.
/// That label names the bracket's `syntaxDefinition.kore` symbol and the tag priority and associativity blocks refer to it by; it never names a term symbol, because every parser erases the bracket before a term exists.
/// A bracket without a label may instead carry a `bracketLabel` attribute naming its syntax-module symbol.
///
/// Every sentence of `definition` is stamped with its
/// [`InputAddress`](crate::provenance::InputAddress) in [`InputSpace::Structured`] (its module and
/// index in `definition`, replacing any address it already carried) before configurations are
/// expanded, so compilation relates what it emits to the caller's own sentence positions. The
/// result's [`addressing()`](LoadedDefinition::addressing) is [`InputAddressing::Structured`], so
/// compilation keeps those addresses; a value rebuilt from its parts
/// ([`LoadedDefinition::from_loaded_parts`], [`LoadedDefinition::with_definition`]) is addressed in
/// the compile space.
pub fn load_structured(
    mut definition: Definition,
    options: &LoadOptions,
) -> Result<LoadedDefinition, LoadError> {
    // Configuration expansion recognizes cell wrappers by name, so a parameter on one would be
    // dropped before the loaded-stage check at the end of `finish_load`: reject on exactly the
    // caller's sentences.
    reject_label_parameters(&definition)?;
    stamp_input_addresses(&mut definition, InputSpace::Structured, false);
    let kinds = input_sentence_kinds(&definition, InputSpace::Structured);
    let mut resolver = |_: &str, required: &str| {
        builtin::embedded(required)
            .ok_or_else(|| format!("embedded builtin source {required:?} was not found"))
    };
    let mut loader = Loader {
        resolver: &mut resolver,
        options,
        provided_sources: &[],
        required_prepared_sources: BTreeSet::new(),
        states: BTreeMap::new(),
        files: Vec::new(),
        source_table: SourceTable::default(),
        diagnostics: Vec::new(),
    };
    let mut timings = PhaseTimings::default();
    timings.time(load_phase::PARSE_SOURCES, || {
        for source in &options.implicit_sources {
            loader.visit(source.clone())?;
        }
        Ok::<_, LoadError>(())
    })?;
    let selected_files = timings.time(load_phase::SELECT_SOURCE_FILES, || {
        validate_and_select_modules(&loader.files)
    })?;
    let files_to_lower = selected_files.as_deref().unwrap_or(&loader.files);

    let mut implicit = timings.time(load_phase::LOWER_FILES, || {
        lower_files(files_to_lower, definition.main_module.clone())
            .map_err(LoadError::SourceDiagnostics)
    })?;
    implicit.modules.append(&mut definition.modules);
    implicit.main_module = definition.main_module;
    implicit.attributes = definition.attributes;
    finish_load(
        implicit,
        loader.files,
        loader.source_table,
        loader.diagnostics,
        options,
        true,
        None,
        &mut timings,
    )
    .map(|(mut loaded, _)| {
        loaded.source_table.set_input_sentence_kinds(kinds);
        loaded.addressing = InputAddressing::Structured;
        loaded
    })
}

#[allow(clippy::too_many_arguments)]
fn finish_load(
    definition: Definition,
    files: Vec<SourceFile>,
    source_table: SourceTable,
    diagnostics: Vec<Diagnostic>,
    options: &LoadOptions,
    remove_unused_default_configuration: bool,
    selection: Option<selection::ModuleSelection<'_>>,
    timings: &mut PhaseTimings,
) -> Result<(LoadedDefinition, Option<String>), LoadError> {
    let (definition, resolved) = timings.time(load_phase::APPLY_SORT_SYNONYMS, || {
        apply_sort_synonyms_with_resolved(&definition).map_err(LoadError::DefinitionResolution)
    })?;
    let mut diagnostics = diagnostics;
    let outer_diagnostics = timings.time(load_phase::CHECK_OUTER_MODULES, || {
        check_outer_modules(&resolved)
    });
    let has_outer_errors = outer_diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Error);
    diagnostics.extend(outer_diagnostics);
    if has_outer_errors {
        return Err(LoadError::SourceDiagnostics(
            options.diagnostics.apply(diagnostics),
        ));
    }

    let (definition, syntax_module) = timings.time(load_phase::SELECT_MODULES, || {
        let (definition, syntax_module) = match selection {
            Some(selection::ModuleSelection::Compilation { syntax_module }) => {
                let syntax = resolve_syntax_module(&resolved, syntax_module)?;
                if let Some(warning) = syntax.fallback_warning {
                    diagnostics.push(warning);
                }
                let definition = selection::select_modules(
                    definition,
                    &resolved,
                    Some(&syntax.name),
                    &[],
                    options,
                )?;
                (definition, Some(syntax.name))
            }
            Some(selection::ModuleSelection::Roots(named)) => (
                selection::select_modules(definition, &resolved, None, named, options)?,
                None,
            ),
            None => (definition, None),
        };
        drop(resolved);
        let mut definition =
            exclude_modules_by_attributes(definition, &options.excluded_module_attributes)?;
        if remove_unused_default_configuration {
            definition = without_unused_default_configuration(
                definition,
                options.configuration_module.as_deref(),
            )?;
        }
        let definition = add_implicit_configuration_imports(
            definition,
            options.configuration_module.as_deref(),
        )?;
        Ok::<_, LoadError>((definition, syntax_module))
    })?;
    // Implicit configuration imports (MAP and DEFAULT-CONFIGURATION) widen module views after
    // the outer checks. The configuration grammar is built from these widened views, so reject
    // any new second meaning of a synonym alias before constructing that grammar.
    if definition.modules.iter().any(|module| {
        module
            .local_sentences
            .iter()
            .any(|sentence| matches!(sentence.as_ref(), Sentence::SortSynonym { .. }))
    }) {
        let synonym_diagnostics = timings.time(load_phase::CHECK_OUTER_MODULES, || {
            let resolved = ResolvedDefinition::resolve(&definition)
                .map_err(LoadError::DefinitionResolution)?;
            Ok::<_, LoadError>(check_sort_synonyms(&resolved))
        })?;
        if synonym_diagnostics
            .iter()
            .any(|diagnostic| diagnostic.severity == Severity::Error)
        {
            diagnostics.extend(synonym_diagnostics);
            return Err(LoadError::SourceDiagnostics(
                options.diagnostics.apply(diagnostics),
            ));
        }
    }
    let definition = timings.time(load_phase::RESOLVE_CONFIGURATION_BUBBLES, || {
        resolve_configuration_bubbles(&definition).map_err(LoadError::Configuration)
    })?;
    // Configuration expansion recurses once per level of a configuration's cells and
    // initializers, and copies each initializer into a generated rule that the rest of the load
    // walks, all before any compile stage has measured them. They run on a stack measured from
    // the deepest term of the definition so far, which includes every configuration (rule bodies
    // read from source are still unparsed bubbles here).
    match DeepestTerm::of(&definition).run_located(|| {
        finish_expanded_load(
            definition,
            files,
            source_table,
            &mut diagnostics,
            options,
            syntax_module,
            timings,
        )
    }) {
        Ok(loaded) => loaded,
        Err(refused) => {
            diagnostics.extend(refused.at);
            Err(LoadError::SourceDiagnostics(
                options.diagnostics.apply(diagnostics),
            ))
        }
    }
}

/// [`finish_load`] from configuration expansion on: expand the configurations, check the sorts
/// they declare, and parse the rule bubbles.
fn finish_expanded_load(
    definition: Definition,
    files: Vec<SourceFile>,
    source_table: SourceTable,
    diagnostics: &mut Vec<Diagnostic>,
    options: &LoadOptions,
    syntax_module: Option<String>,
    timings: &mut PhaseTimings,
) -> Result<(LoadedDefinition, Option<String>), LoadError> {
    let (mut definition, configuration_diagnostics) =
        timings.time(load_phase::EXPAND_CONFIGURATIONS, || {
            crate::definition::expand_configurations_with_diagnostics(&definition)
                .map_err(LoadError::ConfigurationExpansion)
        })?;
    diagnostics.extend(configuration_diagnostics);
    remove_temporary_cell_sort_declarations(&mut definition);
    let (resolved, expanded_diagnostics) =
        timings.time(load_phase::RESOLVE_AND_CHECK_SORTS, || {
            let resolved = ResolvedDefinition::resolve(&definition)
                .map_err(LoadError::DefinitionResolution)?;
            // Expansion creates concrete cell sorts after synonym application. Check their
            // meanings before the rule grammars turn these positions into cast families.
            let mut expanded_diagnostics = check_sort_synonyms(&resolved);
            for (module_id, module) in resolved.modules() {
                expanded_diagnostics.extend(check_sorts(module, &resolved.sort_catalog(module_id)));
            }
            Ok::<_, LoadError>((resolved, expanded_diagnostics))
        })?;
    let has_expanded_errors = expanded_diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Error);
    diagnostics.extend(expanded_diagnostics);
    if has_expanded_errors {
        return Err(LoadError::SourceDiagnostics(
            options.diagnostics.apply(std::mem::take(diagnostics)),
        ));
    }

    let (definition, resolved) =
        timings.time_nested(load_phase::RESOLVE_RULE_BUBBLES, |nested| {
            // Before any rule is parsed: a rule that writes the literal would otherwise fail to
            // parse where the rule grammar orders it by its precedence, and report that instead.
            if let Some(syntax_module) = &syntax_module {
                refuse_program_lexing_open_point(&definition, &resolved, syntax_module)?;
            }
            resolve_rule_bubbles_with_resolved(&definition, &resolved, Some(nested))
                .map_err(LoadError::RuleParsing)
        })?;
    let diagnostics = options.diagnostics.apply(std::mem::take(diagnostics));
    if diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Error)
    {
        return Err(LoadError::SourceDiagnostics(diagnostics));
    }
    // Configuration expansion moves configuration content into generated rules; the stage check
    // walks those rules as well as every authored sentence, so no route yields a written label
    // parameter or a bubble that neither parsing phase read.
    let loaded = LoadedDefinition::at_loaded_stage(
        LoadedParts {
            files,
            source_table,
            definition,
            diagnostics,
        },
        Some(resolved),
    )?;
    Ok((loaded, syntax_module))
}

/// Refuse a compilation whose syntax module's or main module's program grammar stops at a
/// literal token production's own precedence beside a regex (`kk:t433-literal-own-prec-before-regex`,
/// `kk:t434-literal-equal-prec-regex`): programs are read with the syntax module's grammar, and
/// configuration values with the syntax or the main module's, so a definition compiled past that
/// open point would read no program at all. The grammars are built only when the definition
/// holds a literal token production that writes `prec`.
fn refuse_program_lexing_open_point(
    definition: &Definition,
    resolved: &ResolvedDefinition,
    syntax_module: &str,
) -> Result<(), LoadError> {
    if !definition.modules.iter().any(|module| {
        module
            .local_sentences
            .iter()
            .any(|sentence| crate::inner::is_literal_token_with_precedence(sentence))
    }) {
        return Ok(());
    }
    let mut modules = vec![syntax_module];
    if definition.main_module != syntax_module {
        modules.push(&definition.main_module);
    }
    for module in modules {
        let Some(module_id) = resolved.module_id(module) else {
            continue;
        };
        if let Some(refusal) = crate::inner::literal_beside_regex_refusal(resolved, module_id) {
            return Err(LoadError::ProgramLexing(Box::new(refusal)));
        }
    }
    Ok(())
}

fn remove_temporary_cell_sort_declarations(definition: &mut Definition) {
    for module in &mut definition.modules {
        module.local_sentences.retain(|sentence| {
            !matches!(&**sentence, Sentence::SyntaxSort { attributes, .. }
                if attributes.has(AttributeKey::TemporaryCellSortDecl))
        });
    }
}

fn without_unused_default_configuration(
    definition: Definition,
    configuration_module: Option<&str>,
) -> Result<Definition, LoadError> {
    if !definition
        .modules
        .iter()
        .any(|module| module.name == WellKnownModule::DefaultConfiguration.as_str())
    {
        return Ok(definition);
    }

    let mut without_default = definition.clone();
    without_default
        .modules
        .retain(|module| module.name != WellKnownModule::DefaultConfiguration.as_str());
    for module in &mut without_default.modules {
        module
            .imports
            .retain(|import| import.name != WellKnownModule::DefaultConfiguration.as_str());
    }
    let resolved =
        ResolvedDefinition::resolve(&without_default).map_err(LoadError::DefinitionResolution)?;
    let configuration_module = configuration_module.unwrap_or(&without_default.main_module);
    let configuration_module_id = resolved
        .module_id(configuration_module)
        .ok_or_else(|| LoadError::MissingConfigurationModule(configuration_module.into()))?;
    if resolved
        .sentences(configuration_module_id)
        .into_iter()
        .any(is_configuration_sentence)
    {
        Ok(without_default)
    } else {
        Ok(definition)
    }
}

fn exclude_modules_by_attributes(
    mut definition: Definition,
    excluded_attributes: &[String],
) -> Result<Definition, LoadError> {
    for attribute in excluded_attributes {
        if definition
            .main_module()
            .is_some_and(|module| module.attributes.get(attribute).is_some())
        {
            return Err(LoadError::ExcludedMainModule {
                module: definition.main_module.clone(),
                attribute: attribute.clone(),
            });
        }
    }
    let excluded_names = definition
        .modules
        .iter()
        .filter(|module| {
            // Invariant: `module` enters `excluded_names` exactly when it carries some attribute of `excluded_attributes`; the filter visits each module of `definition.modules` once and `any` scans `excluded_attributes`, so the pass is O(modules x excluded attributes).
            excluded_attributes
                .iter()
                .any(|attribute| module.attributes.get(attribute).is_some())
        })
        .map(|module| module.name.clone())
        .collect::<std::collections::BTreeSet<_>>();
    definition
        .modules
        .retain(|module| !excluded_names.contains(&module.name));
    for module in &mut definition.modules {
        module
            .imports
            .retain(|import| !excluded_names.contains(&import.name));
    }
    Ok(definition)
}

fn add_implicit_configuration_imports(
    mut definition: Definition,
    configuration_module: Option<&str>,
) -> Result<Definition, LoadError> {
    if let Some(configuration_module) = configuration_module
        && !definition
            .modules
            .iter()
            .any(|module| module.name == configuration_module)
    {
        return Err(LoadError::MissingConfigurationModule(
            configuration_module.into(),
        ));
    }
    let has_default = definition
        .modules
        .iter()
        .any(|module| module.name == WellKnownModule::DefaultConfiguration.as_str());
    let has_map = definition
        .modules
        .iter()
        .any(|module| module.name == WellKnownModule::Map.as_str());

    if has_default {
        let configuration_module = configuration_module.unwrap_or(&definition.main_module);
        let has_visible_configuration =
            definition_has_visible_configuration(&definition, configuration_module).ok_or_else(
                || LoadError::MissingConfigurationModule(configuration_module.into()),
            )?;
        if !has_visible_configuration {
            let module = definition
                .modules
                .iter_mut()
                .find(|module| module.name == configuration_module)
                .expect("the resolved configuration module exists");
            if !module
                .imports
                .iter()
                .any(|import| import.name == WellKnownModule::DefaultConfiguration.as_str())
            {
                module.imports.push(FlatImport {
                    name: WellKnownModule::DefaultConfiguration.as_str().into(),
                    public: true,
                });
            }
        }
    }

    if has_map {
        // Invariant: every entry of `definition.modules` before `module` that has a local configuration sentence imports `MAP`; each iteration consumes one module and scans its `local_sentences` and `imports` once.
        for module in &mut definition.modules {
            let has_local_configuration = module
                .local_sentences
                .iter()
                .any(|sentence| is_configuration_sentence(sentence));
            if has_local_configuration
                && !module
                    .imports
                    .iter()
                    .any(|import| import.name == WellKnownModule::Map.as_str())
            {
                module.imports.push(FlatImport {
                    name: WellKnownModule::Map.as_str().into(),
                    public: true,
                });
            }
        }
    }

    Ok(definition)
}

/// Whether a module or any transitively imported module contains a configuration sentence.
fn definition_has_visible_configuration(definition: &Definition, module: &str) -> Option<bool> {
    let modules = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect::<BTreeMap<_, _>>();
    modules.get(module)?;
    let mut pending = vec![module];
    let mut visited = BTreeSet::new();
    // Invariant: no module name in `visited` has a local configuration sentence, and every module reachable by imports from `module` is in `visited` or reachable from a name in `pending`; each name enters `visited` at most once, so the imports of the named modules bound the pushes.
    while let Some(name) = pending.pop() {
        if !visited.insert(name) {
            continue;
        }
        let Some(module) = modules.get(name) else {
            continue;
        };
        if module
            .local_sentences
            .iter()
            .any(|sentence| is_configuration_sentence(sentence))
        {
            return Some(true);
        }
        pending.extend(module.imports.iter().map(|import| import.name.as_str()));
    }
    Some(false)
}

fn is_configuration_sentence(sentence: &Sentence) -> bool {
    matches!(sentence, Sentence::Configuration { .. })
        || matches!(sentence, Sentence::Bubble { sentence_type, .. } if sentence_type == "config")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum VisitState {
    Visiting,
    Complete,
}

struct Loader<'a, R> {
    resolver: &'a mut R,
    options: &'a LoadOptions,
    provided_sources: &'a [String],
    required_prepared_sources: BTreeSet<String>,
    states: BTreeMap<String, VisitState>,
    files: Vec<SourceFile>,
    source_table: SourceTable,
    diagnostics: Vec<Diagnostic>,
}

impl<R: SourceResolver> Loader<'_, R> {
    // stack-accepted(import-chain): one level per file of a `requires` chain; real chains are tens deep, 4,000 modules pass on 8 MiB, and compile time is already about n^1.6. See docs/backend-port.md#stack-bounds.
    // Invariant: on entry `states` marks every source whose visit has started (`Visiting`) or finished (`Complete`), and `files` holds the parsed sources of finished visits in post-order; a source already in `states` returns at once, so each resolvable source is parsed once and each require edge makes at most one call.
    fn visit(&mut self, source: ResolvedSource) -> Result<(), LoadError> {
        match self.states.get(&source.source) {
            Some(VisitState::Complete | VisitState::Visiting) => return Ok(()),
            None => {}
        }

        self.states
            .insert(source.source.clone(), VisitState::Visiting);
        let logical = self
            .options
            .project_root
            .as_deref()
            .and_then(|root| logical_below(root, &source.source))
            .unwrap_or_else(|| source.logical.clone());
        let identity = LogicalSourceId::new(logical, source.text.as_bytes());
        let (text, offset_map) = if source.source.ends_with(".md") {
            let extracted =
                extract_fenced_k_code_with_map(&source.text, &self.options.markdown_selector)
                    .map_err(|error| LoadError::Markdown {
                        source: source.source.clone(),
                        error,
                    })?;
            self.diagnostics
                .extend(extracted.warnings.iter().map(|warning| {
                    Diagnostic::warning_at_location(
                        DiagnosticCode::MarkdownWarning,
                        warning.message.clone(),
                        source.source.clone(),
                        location_at_offset(&source.text, warning.offset),
                    )
                }));
            (extracted.text, Some(extracted.offset_map))
        } else {
            (source.text, None)
        };
        // Spans index the extracted text, so the identity is the raw source together with its
        // extraction: a prepared base may hold the same file extracted under another Markdown
        // selector, and that entry keeps describing the base's spans.
        let source_id = self.source_table.intern_extraction(identity, offset_map);
        let mut parsed = parse(source.source.clone(), &text).map_err(|error| LoadError::Parse {
            source: source.source.clone(),
            error,
        })?;
        parsed.source_id = source_id;

        // Invariant: the requirements of `parsed` before `requirement` have been resolved, each was visited unless it names a provided source with empty text, and each provided one with text is in `required_prepared_sources`; each iteration handles one require edge, and its `provided_sources.contains` check scans `provided_sources`.
        for requirement in &parsed.requires {
            let (required_name, legacy) = builtin::source_name_with_flag(&requirement.path);
            if legacy {
                self.diagnostics.push(Diagnostic::warning_at_location(
                    DiagnosticCode::FutureError,
                    format!(
                        "Requiring a K file in the K builtin directory via a deprecated filename. Please replace \"{}\" with \"{required_name}\".",
                        requirement.path
                    ),
                    source.source.clone(),
                    location(requirement.span),
                ));
            }
            let required = self
                .resolver
                .resolve(&source.source, required_name)
                .map_err(|message| LoadError::ResolveRequire {
                    source: source.source.clone(),
                    required: requirement.path.clone(),
                    span: requirement.span,
                    message,
                })?;
            if self.provided_sources.contains(&required.source) {
                if required.text.is_empty() {
                    continue;
                }
                self.required_prepared_sources
                    .insert(required.source.clone());
            }
            self.visit(required)?;
        }

        self.states.insert(source.source, VisitState::Complete);
        self.files.push(parsed);
        Ok(())
    }
}

fn location(span: Span) -> Location {
    Location {
        start_line: span.start.line,
        start_column: span.start.column,
        end_line: span.end.line,
        end_column: span.end.column,
    }
}

fn location_at_offset(source: &str, offset: usize) -> Location {
    let prefix = source
        .get(..offset)
        .expect("Markdown warning offsets are source character boundaries");
    let line_start = prefix.rfind('\n').map_or(0, |index| index + 1);
    let line = prefix.bytes().filter(|byte| *byte == b'\n').count() as u32 + 1;
    let column = prefix[line_start..].chars().count() as u32 + 1;
    Location {
        start_line: line,
        start_column: column,
        end_line: line,
        end_column: column,
    }
}

fn logical_below(project_root: &str, source: &str) -> Option<String> {
    Path::new(source)
        .strip_prefix(project_root)
        .ok()
        .map(|relative| relative.to_string_lossy().replace('\\', "/"))
}

struct FirstModule<'a> {
    source: &'a str,
    basename: Option<&'a OsStr>,
    location: Location,
    module: &'a super::Module,
    normalized: Option<super::Module>,
}

fn prepared_module_declaration(
    file: &SourceFile,
    module: &super::Module,
) -> PreparedModuleDeclaration {
    let span = module.span;
    let normalized = normalize_module(module);
    let digest = Sha256::digest(format!("{normalized:?}").as_bytes())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    PreparedModuleDeclaration {
        name: module.name.clone(),
        source: file.source.clone(),
        location: [
            span.start.line,
            span.start.column,
            span.end.line,
            span.end.column,
        ],
        digest,
    }
}

fn validate_prepared_modules(
    files: &[SourceFile],
    prepared: &[PreparedModuleDeclaration],
) -> Result<(), LoadError> {
    let mut by_name = BTreeMap::<&str, Vec<&PreparedModuleDeclaration>>::new();
    for declaration in prepared {
        by_name
            .entry(declaration.name.as_str())
            .or_default()
            .push(declaration);
    }
    for file in files {
        for module in &file.modules {
            let Some(previous) = by_name.get(module.name.as_str()) else {
                continue;
            };
            let current = prepared_module_declaration(file, module);
            let current_basename = Path::new(&current.source).file_name();
            let equivalent = previous.iter().any(|candidate| {
                Path::new(&candidate.source).file_name() == current_basename
                    && candidate.location == current.location
                    && candidate.digest == current.digest
            });
            if !equivalent {
                let first = previous[0];
                return Err(LoadError::PreparedModuleMismatch {
                    name: module.name.clone(),
                    first_source: first.source.clone(),
                    first_location: first.location,
                    second_source: current.source,
                    second_location: current.location,
                });
            }
        }
    }
    Ok(())
}

/// Validate same-named declarations and build a lowering view only when equivalent copies exist.
///
/// K permits copied modules from distinct directories when their final filename, outer location,
/// and canonical module contents agree. The original files remain the provenance record; only the
/// later equivalent declaration is omitted from lowering.
fn validate_and_select_modules(files: &[SourceFile]) -> Result<Option<Vec<SourceFile>>, LoadError> {
    let mut modules = BTreeMap::<&str, FirstModule<'_>>::new();
    let mut equivalent_duplicates = BTreeSet::new();
    // Invariant: `modules` maps each module name to its first declaration in the files before `file`, and `equivalent_duplicates` holds the `(file_index, module_index)` of every later declaration equivalent to that first one; each iteration consumes one file of `files`, and a non-equivalent repeated name returns `DuplicateModule`.
    for (file_index, file) in files.iter().enumerate() {
        let basename = Path::new(&file.source).file_name();
        for (module_index, module) in file.modules.iter().enumerate() {
            let Some(first) = modules.get_mut(module.name.as_str()) else {
                modules.insert(
                    module.name.as_str(),
                    FirstModule {
                        source: &file.source,
                        basename,
                        location: location(module.span),
                        module,
                        normalized: None,
                    },
                );
                continue;
            };

            let normalized = normalize_module(module);
            let first_normalized = first
                .normalized
                .get_or_insert_with(|| normalize_module(first.module));
            let equivalent = first.basename.is_some()
                && first.basename == basename
                && first.location == location(module.span)
                && *first_normalized == normalized;
            if !equivalent {
                return Err(LoadError::DuplicateModule {
                    name: module.name.clone(),
                    first_source: first.source.to_owned(),
                    second_source: file.source.clone(),
                });
            }
            equivalent_duplicates.insert((file_index, module_index));
        }
    }

    if equivalent_duplicates.is_empty() {
        return Ok(None);
    }
    Ok(Some(
        files
            .iter()
            .enumerate()
            .map(|(file_index, file)| {
                let mut selected = file.clone();
                selected.modules = file
                    .modules
                    .iter()
                    .enumerate()
                    .filter(|(module_index, _)| {
                        !equivalent_duplicates.contains(&(file_index, *module_index))
                    })
                    .map(|(_, module)| module.clone())
                    .collect();
                selected
            })
            .collect(),
    ))
}

const IGNORED_SPAN: Span = Span {
    start: Position {
        offset: 0,
        line: 0,
        column: 0,
    },
    end: Position {
        offset: 0,
        line: 0,
        column: 0,
    },
};

fn normalize_module(module: &super::Module) -> super::Module {
    let mut module = module.clone();
    module.span = IGNORED_SPAN;
    sort_attributes(&mut module.attributes);
    for import in &mut module.imports {
        import.span = IGNORED_SPAN;
    }
    for sentence in &mut module.sentences {
        match sentence {
            OuterSentence::Syntax(syntax) => {
                syntax.span = IGNORED_SPAN;
                if matches!(&syntax.body, SyntaxBody::Synonym { .. }) {
                    // The legacy KIL SortSynonym keeps only the new and old sorts; declaration
                    // parameters parsed before the new sort do not participate in Module.digest().
                    syntax.parameters.clear();
                }
                match &mut syntax.body {
                    SyntaxBody::Sort(attributes) => sort_attributes(attributes),
                    SyntaxBody::Productions(blocks) => {
                        for block in blocks {
                            block.span = IGNORED_SPAN;
                            for production in &mut block.productions {
                                production.span = IGNORED_SPAN;
                                sort_attributes(&mut production.attributes);
                            }
                        }
                    }
                    SyntaxBody::Synonym { attributes, .. } => sort_attributes(attributes),
                }
            }
            OuterSentence::Priority(priority) => priority.span = IGNORED_SPAN,
            OuterSentence::Associativity(associativity) => {
                associativity.span = IGNORED_SPAN;
            }
            OuterSentence::Lexical(lexical) => {
                lexical.span = IGNORED_SPAN;
                sort_attributes(&mut lexical.attributes);
            }
            OuterSentence::Bubble(bubble) => {
                bubble.content_span = IGNORED_SPAN;
                bubble.span = IGNORED_SPAN;
                sort_attributes(&mut bubble.attributes);
            }
        }
    }
    module
}

fn sort_attributes(attributes: &mut [super::Attribute]) {
    for attribute in &mut *attributes {
        if attribute.value.as_deref() == Some("") {
            attribute.value = None;
        }
    }
    attributes.sort_by(|left, right| (&left.key, &left.value).cmp(&(&right.key, &right.value)));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        definition::{Attributes, FlatImport, FlatModule},
        kast::{Sort, Term},
    };
    use std::sync::Arc;

    fn configuration_fixture(configuration: Sentence) -> Definition {
        Definition {
            main_module: "MAIN".into(),
            modules: vec![
                FlatModule {
                    name: "MAP".into(),
                    imports: vec![],
                    local_sentences: vec![],
                    attributes: Attributes::default(),
                },
                FlatModule {
                    name: "DEFAULT-CONFIGURATION".into(),
                    imports: vec![],
                    local_sentences: vec![],
                    attributes: Attributes::default(),
                },
                FlatModule {
                    name: "MAIN".into(),
                    imports: vec![],
                    local_sentences: vec![Arc::new(configuration)],
                    attributes: Attributes::default(),
                },
            ],
            attributes: Attributes::default(),
        }
    }

    fn assert_configuration_controls_implicit_imports(configuration: Sentence) {
        let transformed =
            add_implicit_configuration_imports(configuration_fixture(configuration.clone()), None)
                .expect("the fixture is a valid definition");
        let main = transformed.main_module().expect("MAIN exists");

        assert_eq!(main.local_sentences, [Arc::new(configuration)]);
        assert!(
            !main
                .imports
                .iter()
                .any(|import| import.name == "DEFAULT-CONFIGURATION"),
            "a visible configuration must suppress the default configuration"
        );
        assert!(
            main.imports
                .iter()
                .any(|import| import.name == "MAP" && import.public),
            "a local configuration must receive a public MAP import"
        );
    }

    #[test]
    fn structured_configuration_controls_implicit_imports() {
        assert_configuration_controls_implicit_imports(Sentence::Configuration {
            body: Term::variable("CONFIG"),
            ensures: Term::Token {
                token: "true".into(),
                sort: Sort::new("Bool"),
            },
            attributes: Attributes::default(),
        });
    }

    #[test]
    fn configuration_bubble_controls_implicit_imports() {
        assert_configuration_controls_implicit_imports(Sentence::Bubble {
            sentence_type: "config".into(),
            contents: "<k> $PGM:K </k>".into(),
            attributes: Attributes::default(),
        });
    }

    #[test]
    fn imported_configurations_suppress_default_but_do_not_import_map() {
        let configuration = Sentence::Configuration {
            body: Term::variable("CONFIG"),
            ensures: Term::Token {
                token: "true".into(),
                sort: Sort::new("Bool"),
            },
            attributes: Attributes::default(),
        };
        let definition = Definition {
            main_module: "MAIN".into(),
            modules: vec![
                FlatModule {
                    name: "MAP".into(),
                    imports: vec![],
                    local_sentences: vec![],
                    attributes: Attributes::default(),
                },
                FlatModule {
                    name: "DEFAULT-CONFIGURATION".into(),
                    imports: vec![],
                    local_sentences: vec![],
                    attributes: Attributes::default(),
                },
                FlatModule {
                    name: "HELPER".into(),
                    imports: vec![],
                    local_sentences: vec![Arc::new(configuration)],
                    attributes: Attributes::default(),
                },
                FlatModule {
                    name: "MAIN".into(),
                    imports: vec![FlatImport {
                        name: "HELPER".into(),
                        public: true,
                    }],
                    local_sentences: vec![],
                    attributes: Attributes::default(),
                },
            ],
            attributes: Attributes::default(),
        };

        let transformed = add_implicit_configuration_imports(definition, None).unwrap();
        let main = transformed.main_module().unwrap();
        // DEFAULT-CONFIGURATION observes transitively visible sentences, whereas MAP is attached
        // only to the module that locally owns a configuration. This asymmetry is intentional.
        assert!(
            !main
                .imports
                .iter()
                .any(|import| { matches!(import.name.as_str(), "DEFAULT-CONFIGURATION" | "MAP") })
        );
        let helper = transformed
            .modules
            .iter()
            .find(|module| module.name == "HELPER")
            .unwrap();
        assert!(
            helper
                .imports
                .iter()
                .any(|import| import.name == "MAP" && import.public)
        );
    }
}
