//! The initial configuration of a compiled definition: `$PGM`, configuration variables parsed
//! with their cell's parser module, `$IO`/`$STDIN` stream defaults, and the
//! `initGeneratedTopCell` application.
//!
//! [`ConfigurationAssembler`] composes these steps. The bindings it collects and the builder of
//! the application are private to the crate, so every `$X` entry it emits comes from a
//! macro-expanded value or a stream default: an embedder cannot place an unexpanded program in
//! the configuration map.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::OnceLock,
};

use crate::{
    definition::{
        AttributeKey, Definition, DefinitionViews, ResolveError, ResolvedDefinition, Sentence,
    },
    inner::{
        LOCATION_LABEL, ParseError, ParsedProgram, ProgramError, ProgramParseError, ProgramParser,
        UNNAMED_PROGRAM, definition_with_named_projections,
    },
    k_rust_backend::{
        definition::BackendDefinition,
        open_point::{ParameterReading, ReadingMode},
    },
    kast::{
        GeneratedLabel, InternalLabel, ProductionIdentity, Sort as KastSort, Term, WellKnownModule,
    },
    kompile::{
        ExpandedProgram, MacroExpansionDefinition, ProgramExpansion, SortInjectionError,
        SortInjector, TermConversionError, TermConverter,
    },
    kore::ast::{KoreString, Pattern, Sort, Symbol},
    names::BuiltinSort,
};

/// One `$X` entry of `initGeneratedTopCell`: its name and normalized K payload.
///
/// The value is built only from a macro-expanded program or configuration value
/// ([`ConfigurationAssembler::program`], [`ConfigurationAssembler::bind`]) or a stream default
/// ([`stream_defaults`]).
#[derive(Debug)]
pub(crate) struct ConfigurationBinding {
    name: String,
    value: ConfigurationValue,
}

/// The grammar that concrete inputs to a compiled definition are parsed and converted against.
///
/// It is the frontend definition extended with the named-field projection productions of every
/// production ([`definition_with_named_projections`]): a program or configuration value may apply
/// such a projection, and that application needs a production for sort injection and KORE
/// conversion. The resolution is exposed so that other consumers of the same grammar, such as a
/// search-pattern compiler, share it instead of resolving the definition again.
///
/// The macro-expansion definition of the grammar is prepared on first use and kept, so every
/// assembler of the grammar shares it.
pub struct ProgramGrammar {
    definition: Definition,
    resolved: ResolvedDefinition,
    macro_definition: OnceLock<Result<MacroExpansionDefinition, String>>,
}

impl ProgramGrammar {
    pub fn new(frontend: &Definition) -> Result<Self, ConfigurationError> {
        let definition = definition_with_named_projections(frontend);
        let resolved =
            ResolvedDefinition::resolve(&definition).map_err(ConfigurationError::Definition)?;
        Ok(Self {
            definition,
            resolved,
            macro_definition: OnceLock::new(),
        })
    }

    pub fn definition(&self) -> &Definition {
        &self.definition
    }

    pub fn resolved(&self) -> &ResolvedDefinition {
        &self.resolved
    }

    /// The definition that programs and configuration values of this grammar are
    /// macro-expanded against ([`MacroExpansionDefinition::prepare`] of [`Self::definition`]),
    /// prepared on first use. It depends on the grammar alone, so a failure is kept and
    /// returned again.
    pub fn macro_definition(&self) -> Result<&MacroExpansionDefinition, String> {
        self.macro_definition
            .get_or_init(|| MacroExpansionDefinition::prepare(&self.definition))
            .as_ref()
            .map_err(Clone::clone)
    }
}

/// Why an initial configuration could not be assembled.
///
/// The messages name configuration variables with their `$` and say nothing about how a caller
/// collected its inputs; a command-line front end adds its own hints.
#[derive(Debug)]
#[non_exhaustive]
pub enum ConfigurationError {
    /// A configuration variable name that is empty after its optional `$`.
    EmptyName,
    /// `$PGM` given as a configuration variable; the program binds it.
    ProgramVariable,
    /// A variable, `$PGM` included, bound twice in one configuration.
    Duplicate {
        name: String,
    },
    /// A variable the definition does not declare. `available` lists the declared variables
    /// other than `$PGM`, each with its `$`.
    UnknownVariable {
        name: String,
        available: Vec<String>,
    },
    /// Declared variables, each with its `$`, that `finish` found unbound: `$PGM` first when
    /// the definition declares it, then the others in name order.
    Missing {
        names: Vec<String>,
    },
    /// The module named by a cell's parser attribute, or `STRING-SYNTAX` for a stream variable,
    /// is not part of the definition.
    ParserModuleNotFound {
        variable: String,
        module: String,
    },
    /// A configuration value that does not parse at its declared sort. `error` is the failure of
    /// the last grammar tried; where the variable was read with the syntax module's grammar first
    /// ([`variable_reading_modules`]), `syntax_attempt` is that grammar's failure and `error` the
    /// main module's.
    Parse {
        variable: String,
        sort: KastSort,
        error: Box<ProgramParseError>,
        syntax_attempt: Option<Box<ProgramParseError>>,
    },
    /// Lexing a configuration value with one of the grammars that read it stopped at a token
    /// whose lexing may depend on an open point of K's text (`ParseError::LexingHalt`): that
    /// grammar's reading of the text is undecided, so no later grammar reads it, and krust takes
    /// no reading. No failure to parse, and no judgement that the text is invalid.
    LexingHalt {
        variable: String,
        sort: KastSort,
        error: Box<ProgramParseError>,
    },
    /// The constructor start cannot be built from the definition's initializers, and a strict
    /// run takes no reading that would name the start otherwise ([`KompiledStart::admit`]).
    StartUnsupported(StartRefusal),
    /// The program text does not parse at the requested start sort.
    Program(ProgramParseError),
    /// A malformed cell `parser` attribute.
    ParserAttribute(String),
    Parser(ProgramError),
    MacroExpansion(String),
    /// A ground value whose label instance the parsed sort and arguments do not determine.
    UndeterminedInstance {
        variable: String,
        error: Box<SortInjectionError>,
    },
    SortInjection(SortInjectionError),
    /// A value holding a located term while the main module's view does not declare `#location`.
    UnlocatableTerm(Box<UnlocatableTerm>),
    Conversion(TermConversionError),
    Definition(ResolveError),
    Unplaceable {
        variable: String,
        sort: KastSort,
    },
    /// A value bound without the parser ([`ConfigurationAssembler::bind_term`]) whose sort is
    /// not at most the variable's declared sort.
    ValueSort(Box<ValueSortMismatch>),
    /// A value whose parse or expansion rests on `reading` (`ExpandedProgram::readings`), given where
    /// nothing records the readings it rests on ([`ConfigurationAssembler::program_kore`]): it
    /// is refused rather than given under the reading silently.
    UnrecordedReading {
        variable: String,
        reading: ParameterReading,
    },
}

/// A value bound without the parser whose sort is not at most its variable's declared sort.
#[derive(Debug)]
pub struct ValueSortMismatch {
    /// The variable, with its `$`.
    pub variable: String,
    /// The variable's declared sort.
    pub declared: KastSort,
    /// The value's sort.
    pub actual: KastSort,
}

impl fmt::Display for ConfigurationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyName => f.write_str("configuration variable name cannot be empty"),
            Self::ProgramVariable => f.write_str(
                "$PGM is supplied by the program and cannot be bound as a configuration variable",
            ),
            Self::Duplicate { name } => {
                write!(
                    f,
                    "configuration variable `${name}` was provided more than once"
                )
            }
            Self::UnknownVariable { name, available } if available.is_empty() => {
                write!(f, "definition has no configuration variable `${name}`")
            }
            Self::UnknownVariable { name, available } => write!(
                f,
                "definition has no configuration variable `${name}`; available variables: {}",
                available.join(", ")
            ),
            Self::Missing { names } => write!(
                f,
                "missing required configuration variable{} {}",
                if names.len() == 1 { "" } else { "s" },
                names.join(", ")
            ),
            Self::ParserModuleNotFound { variable, module } => write!(
                f,
                "parser module `{module}` for configuration variable `${variable}` was not found"
            ),
            Self::Parse {
                variable,
                sort,
                error,
                syntax_attempt: None,
            } => write!(
                f,
                "could not parse configuration variable `${variable}` at sort {sort}: {error}"
            ),
            Self::Parse {
                variable,
                sort,
                error,
                syntax_attempt: Some(syntax_attempt),
            } => write!(
                f,
                "could not parse configuration variable `${variable}` at sort {sort}: syntax \
                 module attempt: {syntax_attempt}; main module attempt: {error}"
            ),
            Self::LexingHalt {
                variable,
                sort,
                error,
            } => write!(
                f,
                "configuration variable `${variable}` at sort {sort}: {error}"
            ),
            Self::StartUnsupported(refusal) => write!(
                f,
                "the start cannot be built from the initializers in strict mode: {refusal}"
            ),
            Self::Program(error) => error.fmt(f),
            Self::ParserAttribute(message) | Self::MacroExpansion(message) => f.write_str(message),
            Self::Parser(error) => error.fmt(f),
            Self::UndeterminedInstance { variable, error } => write!(
                f,
                "configuration variable `{variable}` has an undetermined instance: {error}"
            ),
            Self::SortInjection(error) => error.fmt(f),
            Self::UnlocatableTerm(error) => error.fmt(f),
            Self::Conversion(error) => error.fmt(f),
            Self::Definition(error) => error.fmt(f),
            Self::Unplaceable { variable, sort } => write!(
                f,
                "configuration variable `{variable}` has actual sort {sort}, which cannot be placed at K"
            ),
            Self::ValueSort(mismatch) => {
                let ValueSortMismatch {
                    variable,
                    declared,
                    actual,
                } = mismatch.as_ref();
                write!(
                    f,
                    "configuration variable `{variable}` is declared at sort {declared}, but its value has sort {actual}"
                )
            }
            Self::UnrecordedReading { variable, reading } => write!(
                f,
                "the value of `{variable}` is its macro expansion only under the reading \
                 {}={} a macro rule's parse took, and this output records no reading: it is \
                 refused rather than given under that reading unrecorded",
                reading.parameter, reading.reading
            ),
        }
    }
}

impl std::error::Error for ConfigurationError {}

/// A configuration value holding a located term, `#location{sort}(t, file, ...)` for a sort that
/// declares `[locations]`, while the main module's view does not declare `#location`, so the value
/// is not a term of the definition.
#[derive(Debug)]
pub struct UnlocatableTerm {
    /// The configuration variable the value is for, `$PGM` for the program.
    pub variable: String,
    /// The sort the first located term (outermost, leftmost) is located at.
    pub sort: KastSort,
    /// Where that term's text is, `file:line:column-line:column`.
    pub place: String,
    pub main_module: String,
}

impl fmt::Display for UnlocatableTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            variable,
            sort,
            place,
            main_module,
        } = self;
        let locations = WellKnownModule::Locations.as_str();
        write!(
            f,
            "{place}: the value of `{variable}` holds a term of sort {sort}, which declares 'locations', so it is the located term #location{{{sort}}}(...); #location is declared by module {locations}, which the main module {main_module} does not import, so the value is not a term of this definition. Add `imports {locations}` to {main_module} to run it."
        )
    }
}

impl From<ProgramError> for ConfigurationError {
    fn from(error: ProgramError) -> Self {
        Self::Parser(error)
    }
}

impl From<SortInjectionError> for ConfigurationError {
    fn from(error: SortInjectionError) -> Self {
        Self::SortInjection(error)
    }
}

impl From<TermConversionError> for ConfigurationError {
    fn from(error: TermConversionError) -> Self {
        Self::Conversion(error)
    }
}

/// Builds `initGeneratedTopCell` patterns for one compiled definition from concrete text.
///
/// A compiled definition, a program text at a start sort, and a text for each declared
/// configuration variable denote one initial configuration. The assembler owns the decisions that
/// fix it:
///
/// - The program is parsed with the syntax module. A variable is parsed with the module its
///   cell's `parser` attribute names; without one, a `String`-sorted `$IO` or `$STDIN` is parsed
///   with `STRING-SYNTAX`, and any other variable as [`variable_reading_modules`] says: with the
///   syntax module's grammar first wherever that module has the variable's sort (or the sort is
///   `K` or `KItem`), then with the main module's, and with the main module's alone otherwise.
///   `$IO` and `$STDIN` are the stream variables whose `String` values the runner supplies, so
///   their text is a `String` literal and the `String` literal grammar is its parser when the
///   cell declares none. Every caller reads a variable's text with this one rule (krun's `-c`,
///   k-rust-fuzz, krs-exec and kink), so one text denotes one term in all of them.
/// - A `K`-sorted variable prefers an item reading, then tries the visible K grammar only
///   when there is no item reading or entry sort. Every payload travels as a boxed K value.
/// - Every value is macro-expanded in the main module and instantiated at its position,
///   `configuration_position` of its declared or start sort.
///   Outer placement at K preserves that instance and every sequence tail.
/// - Applications convert to KORE with the main module; tokens keep the lexical hooks of the
///   module that parsed them.
///
/// Parsers, the macro-expansion views, and the sort injectors are built on first use and kept, so
/// one assembler should serve every configuration built for its definition; the macro-expansion
/// definition is the grammar's ([`ProgramGrammar::macro_definition`]), and the expander itself
/// is built per value. The program has its own
/// sort injector, apart from the one the configuration values share; parsers are kept per module,
/// whichever input they were built for. `finish`
/// returns the pattern and leaves the assembler empty for the next configuration.
pub struct ConfigurationAssembler<'g> {
    grammar: &'g ProgramGrammar,
    views: DefinitionViews<'g>,
    main_module: String,
    syntax_module: String,
    variables: &'g BTreeMap<String, KastSort>,
    takes_map: Option<bool>,
    parser_modules: Option<BTreeMap<String, String>>,
    /// The module reading first each variable that [`variable_reading_modules`] selects, computed
    /// on first use.
    variable_modules: Option<BTreeMap<String, String>>,
    expansion: Option<ProgramExpansion<'g>>,
    parsers: BTreeMap<String, ProgramParser>,
    injector: Option<SortInjector<'g, 'g>>,
    /// The injector the program is instantiated with, apart from [`Self::injector`], which the
    /// configuration values and the assembly share.
    program_injector: Option<SortInjector<'g, 'g>>,
    program: Option<ConfigurationBinding>,
    bound: BTreeSet<String>,
    bindings: Vec<ConfigurationBinding>,
    /// Pre-expansion [`ProductionIdentity`]s observed while parsing `$PGM` or text-bound
    /// configuration variables via [`ProgramParser`]. Cleared with the configuration in [`Self::clear`].
    parsed_productions: BTreeSet<ProductionIdentity>,
}

impl<'g> ConfigurationAssembler<'g> {
    /// `variables` maps each declared configuration variable, without its `$`, to its sort.
    pub fn new(
        grammar: &'g ProgramGrammar,
        main_module: impl Into<String>,
        syntax_module: impl Into<String>,
        variables: &'g BTreeMap<String, KastSort>,
    ) -> Self {
        Self {
            views: grammar.resolved().views(),
            grammar,
            main_module: main_module.into(),
            syntax_module: syntax_module.into(),
            variables,
            takes_map: None,
            parser_modules: None,
            variable_modules: None,
            expansion: None,
            parsers: BTreeMap::new(),
            injector: None,
            program_injector: None,
            program: None,
            bound: BTreeSet::new(),
            bindings: Vec::new(),
            parsed_productions: BTreeSet::new(),
        }
    }

    /// Bind `$PGM` to `text`, read from no file, parsed with the syntax module at `start_sort`:
    /// [`Self::program_file`] with the file name [`UNNAMED_PROGRAM`].
    pub fn program(&mut self, start_sort: &KastSort, text: &str) -> Result<(), ConfigurationError> {
        self.program_file(start_sort, text, UNNAMED_PROGRAM)
    }

    /// Bind `$PGM` to `text`, read from the file `file`, parsed with the syntax module at
    /// `start_sort`; `file` is the name its locations carry
    /// ([`ProgramParser::parse_file`]).
    ///
    /// A definition that declares no `$PGM` still checks a supplied program. If its initializer
    /// is nullary, `finish` discards the checked value because no map is read.
    pub fn program_file(
        &mut self,
        start_sort: &KastSort,
        text: &str,
        file: &str,
    ) -> Result<(), ConfigurationError> {
        if self.program.is_some() {
            return Err(ConfigurationError::Duplicate { name: "PGM".into() });
        }
        let (program, _, parsed_productions) = self.expanded_program(start_sort, text, file)?;
        self.ensure_program_injector()?;
        let injector = self.reset_program_injector();
        let value = self.to_kore(injector, &self.syntax_module, &program, "$PGM")?;
        self.parsed_productions.extend(parsed_productions);
        self.program = Some(ConfigurationBinding {
            name: "$PGM".to_owned(),
            value,
        });
        Ok(())
    }

    /// The KORE pattern that the program `text`, read from the file `file`, denotes at the sort
    /// `start_sort` denotes: parsed with the syntax module, macro-expanded and typed as
    /// [`Self::program_file`] reads it, and placed at that sort where [`Self::program_file`]
    /// places it at `K` for `$PGM`'s map entry. Nothing is bound, and `start_sort` need not be
    /// `$PGM`'s sort.
    ///
    /// Where `start_sort` is `$PGM`'s declared sort, [`Self::program_pattern`] of the result
    /// binds `$PGM` to the value [`Self::program_file`] of the text binds it to: that is how a
    /// program is parsed once and then run any number of times.
    ///
    /// # Errors
    ///
    /// As [`Self::program_file`], but for [`ConfigurationError::Duplicate`];
    /// [`ConfigurationError::UnrecordedReading`] where the expansion rests on a reading
    /// (`ExpandedProgram::readings`: the program's own parse's or an instantiated macro rule's):
    /// the pattern carries no list of readings, so it is not given under one silently
    /// ([`Self::program_kore_with_readings`] gives it with them).
    pub fn program_kore(
        &mut self,
        start_sort: &KastSort,
        text: &str,
        file: &str,
    ) -> Result<Pattern, ConfigurationError> {
        let (pattern, readings) = self.program_kore_with_readings(start_sort, text, file)?;
        if let Some(&reading) = readings.first() {
            return Err(ConfigurationError::UnrecordedReading {
                variable: "$PGM".to_owned(),
                reading,
            });
        }
        Ok(pattern)
    }

    /// [`Self::program_kore`]'s pattern with the readings it rests on, each once
    /// (`ExpandedProgram::readings`): the readings the program's parse took, then those of the
    /// macro rules its expansion instantiated. The pattern is the program's only under them, so
    /// a caller that takes it takes them too.
    ///
    /// # Errors
    ///
    /// As [`Self::program_kore`], but for [`ConfigurationError::UnrecordedReading`].
    pub fn program_kore_with_readings(
        &mut self,
        start_sort: &KastSort,
        text: &str,
        file: &str,
    ) -> Result<(Pattern, Vec<ParameterReading>), ConfigurationError> {
        let (program, denoted, _) = self.expanded_program(start_sort, text, file)?;
        self.ensure_program_injector()?;
        let injector = self.reset_program_injector();
        let pattern = ConfigurationValue::kore_at(
            injector,
            &self.views,
            &self.main_module,
            &self.syntax_module,
            &program,
            "$PGM",
            &denoted,
        )?;
        Ok((pattern, program.readings().to_vec()))
    }

    /// The program `text`, read from `file`, parsed with the syntax module at `start_sort` and
    /// macro-expanded at the configuration position of the sort `start_sort` denotes, with that
    /// sort.
    fn expanded_program(
        &mut self,
        start_sort: &KastSort,
        text: &str,
        file: &str,
    ) -> Result<(ExpandedProgram, KastSort, BTreeSet<ProductionIdentity>), ConfigurationError> {
        // The syntax module's parser is kept with the configuration values' parsers, so a
        // variable parsed with the same module shares it.
        if !self.parsers.contains_key(&self.syntax_module) {
            self.parsers.insert(
                self.syntax_module.clone(),
                ProgramParser::from_resolved(self.grammar.resolved(), &self.syntax_module)?,
            );
        }
        let parser = &self.parsers[&self.syntax_module];
        let denoted = parser.start_sort(start_sort).clone();
        let program = parser
            .parse_file(start_sort, text, file)
            .map_err(ConfigurationError::Program)?;
        let mut parsed_productions = BTreeSet::new();
        collect_parsed_productions(program.typed_term(), &mut parsed_productions);
        let position = configuration_position(&denoted);
        Ok((self.expand(program, &position)?, denoted, parsed_productions))
    }

    /// Create the program's injector unless it exists.
    fn ensure_program_injector(&mut self) -> Result<(), ConfigurationError> {
        if self.program_injector.is_none() {
            self.program_injector = Some(SortInjector::new(
                self.grammar.resolved(),
                &self.main_module,
            )?);
        }
        Ok(())
    }

    /// The program's injector ([`Self::ensure_program_injector`]), with its fresh sort parameters
    /// drawn from zero again.
    ///
    /// The program is instantiated independently of the configuration values; no sentence sort
    /// variable may survive in either kind of ground value. Its injector draws its fresh sort
    /// parameters from zero for each program, as a new injector does.
    fn reset_program_injector(&self) -> &SortInjector<'g, 'g> {
        let injector = self
            .program_injector
            .as_ref()
            .expect("ensure_program_injector created the injector");
        injector.reset_sort_parameters();
        injector
    }

    /// Bind `$PGM` to `term`, a term over this definition's labels built without the parser:
    /// [`Self::program`] after its parse, as [`Self::bind_term`] is [`Self::bind`] after its
    /// parse.
    ///
    /// The term is macro-expanded and typed as a parsed program is, and its tokens take the
    /// syntax module's lexical hooks, the module a program text is read with; its sort must be
    /// at most `$PGM`'s declared sort, which the parser guarantees for text by parsing at that
    /// sort. A failed bind leaves the configuration unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigurationError::UnknownVariable`] when the definition declares no `$PGM`,
    /// [`ConfigurationError::Duplicate`] when a program is already bound, and the expansion's
    /// or typing's error otherwise ([`ConfigurationError::ValueSort`] for a term of another
    /// sort).
    pub fn program_term(&mut self, term: Term) -> Result<(), ConfigurationError> {
        if self.program.is_some() {
            return Err(ConfigurationError::Duplicate { name: "PGM".into() });
        }
        let Some(sort) = self.variables.get("PGM").cloned() else {
            return Err(ConfigurationError::UnknownVariable {
                name: "PGM".into(),
                available: self
                    .variables
                    .keys()
                    .map(|candidate| format!("${candidate}"))
                    .collect(),
            });
        };
        let expanded = self.expand(
            ParsedProgram::from_term(term),
            &configuration_position(&sort),
        )?;
        let resolved = self.grammar.resolved();
        if self.program_injector.is_none() {
            self.program_injector = Some(SortInjector::new(resolved, &self.main_module)?);
        }
        let injector = self
            .program_injector
            .as_ref()
            .expect("the program injector was created above");
        injector.reset_sort_parameters();
        let value = ConfigurationValue::from_expanded_at(
            injector,
            &self.views,
            &self.main_module,
            &self.syntax_module,
            &expanded,
            "$PGM",
            &sort,
        )?;
        self.program = Some(ConfigurationBinding {
            name: "$PGM".to_owned(),
            value,
        });
        Ok(())
    }

    /// Bind the configuration variable `name` (with or without its `$`) to `text`.
    ///
    /// The name is checked before the text is parsed, so a repeated or undeclared name is
    /// reported as such whatever its text. A failed bind leaves the configuration unchanged.
    pub fn bind(&mut self, name: &str, text: &str) -> Result<(), ConfigurationError> {
        let (name, sort) = self.unbound_variable(name)?;
        let (name, sort) = (name.as_str(), &sort);
        let resolved = self.grammar.resolved();
        let parse_sort = configuration_position(sort);
        // The first module whose grammar parses the text reads it. Where none does, each one's
        // failure is reported: the text is no value under the rule, which reads it with either
        // grammar, so neither failure alone says why (a text written as a program's input fails
        // where the syntax module's grammar stops, one that needs a production only the main
        // module has where the main module's does).
        let mut read = None;
        let mut syntax_attempt = None;
        for parser_module in self.parser_modules_of(name, sort)? {
            if !self.parsers.contains_key(&parser_module) {
                self.parsers.insert(
                    parser_module.clone(),
                    ProgramParser::from_resolved(resolved, &parser_module)?,
                );
            }
            let parsed = if sort.is_builtin(BuiltinSort::K) {
                self.parsers[&parser_module].parse_configuration_k_value(text)
            } else {
                self.parsers[&parser_module].parse(&parse_sort, text)
            };
            // A halt of lexing leaves this module's reading of the text undecided: under one
            // reading of the open point it might parse the text, and its value would be the one
            // used. Reading the text with the next module would decide the point without saying
            // so, so the bind stops at the halt; only a failure to parse falls through.
            if let Err(error) = &parsed
                && matches!(*error.error, ParseError::LexingHalt(_))
            {
                let Err(error) = parsed else {
                    unreachable!("the parse failed")
                };
                return Err(ConfigurationError::LexingHalt {
                    variable: name.into(),
                    sort: sort.clone(),
                    error: Box::new(error),
                });
            }
            let done = parsed.is_ok();
            if let Some((_, Err(failed))) = read.replace((parser_module, parsed)) {
                syntax_attempt = Some(Box::new(failed));
            }
            if done {
                break;
            }
        }
        let (parser_module, parsed) = read.expect("a variable is read by at least one module");
        let parsed = parsed.map_err(|error| ConfigurationError::Parse {
            variable: name.into(),
            sort: sort.clone(),
            error: Box::new(error),
            syntax_attempt,
        })?;
        let mut parsed_productions = BTreeSet::new();
        collect_parsed_productions(parsed.typed_term(), &mut parsed_productions);
        let expanded = self.expand(parsed, &parse_sort)?;
        if self.injector.is_none() {
            self.injector = Some(SortInjector::new(resolved, &self.main_module)?);
        }
        let injector = self
            .injector
            .as_ref()
            .expect("the injector was created above");
        let value = self.to_kore(injector, &parser_module, &expanded, &format!("${name}"))?;
        self.parsed_productions.extend(parsed_productions);
        self.bound.insert(name.to_owned());
        self.bindings.push(ConfigurationBinding {
            name: format!("${name}"),
            value,
        });
        Ok(())
    }

    /// Bind the configuration variable `name` (with or without its `$`) to `term`, a term over
    /// this definition's labels built without the parser: [`Self::bind`] after its parse.
    ///
    /// The term is macro-expanded and typed as a parsed value is, so its labels and tokens need
    /// no injections; its sort must be at most the declared sort, which the parser guarantees
    /// for text by parsing at that sort. Its tokens take the lexical hooks of the module that
    /// would parse the variable's text. A failed bind leaves the configuration unchanged.
    pub fn bind_term(&mut self, name: &str, term: Term) -> Result<(), ConfigurationError> {
        let (name, sort) = self.unbound_variable(name)?;
        let token_module = self.parser_module(&name, &sort)?;
        let expanded = self.expand(
            ParsedProgram::from_term(term),
            &configuration_position(&sort),
        )?;
        let resolved = self.grammar.resolved();
        if self.injector.is_none() {
            self.injector = Some(SortInjector::new(resolved, &self.main_module)?);
        }
        let injector = self
            .injector
            .as_ref()
            .expect("the injector was created above");
        let variable = format!("${name}");
        let value = ConfigurationValue::from_expanded_at(
            injector,
            &self.views,
            &self.main_module,
            &token_module,
            &expanded,
            &variable,
            &sort,
        )?;
        self.bound.insert(name);
        self.bindings.push(ConfigurationBinding {
            name: variable,
            value,
        });
        Ok(())
    }

    /// Lower a caller-supplied KAST term for configuration variable `name` (with or without its
    /// `$`, including `$PGM`) to KORE at its declared sort, using the exact same macro-expansion
    /// position, token-hook module, ground typing (`inject_ground`), and placement as
    /// [`Self::program_term`] and [`Self::bind_term`]. Nothing is bound.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigurationError::EmptyName`], [`ConfigurationError::UnknownVariable`],
    /// [`ConfigurationError::ParserModuleNotFound`], [`ConfigurationError::ValueSort`], or any
    /// macro-expansion, typing, or conversion error.
    pub fn term_kore_for_variable(
        &mut self,
        name: &str,
        term: Term,
    ) -> Result<(Pattern, Vec<ParameterReading>), ConfigurationError> {
        let name = name.strip_prefix('$').unwrap_or(name);
        if name.is_empty() {
            return Err(ConfigurationError::EmptyName);
        }
        let Some(declared) = self.variables.get(name).cloned() else {
            return Err(ConfigurationError::UnknownVariable {
                name: name.into(),
                available: self
                    .variables
                    .keys()
                    .map(|candidate| format!("${candidate}"))
                    .collect(),
            });
        };
        let token_module = if name == "PGM" {
            self.syntax_module.clone()
        } else {
            self.parser_module(name, &declared)?
        };
        let expanded = self.expand(
            ParsedProgram::from_term(term),
            &configuration_position(&declared),
        )?;
        let resolved = self.grammar.resolved();
        let injector = if name == "PGM" {
            self.ensure_program_injector()?;
            self.reset_program_injector()
        } else {
            if self.injector.is_none() {
                self.injector = Some(SortInjector::new(resolved, &self.main_module)?);
            }
            let injector = self
                .injector
                .as_ref()
                .expect("the injector was created above");
            injector.reset_sort_parameters();
            injector
        };
        let variable = format!("${name}");
        let pattern = ConfigurationValue::kore_at(
            injector,
            &self.views,
            &self.main_module,
            &token_module,
            &expanded,
            &variable,
            &declared,
        )?;
        Ok((pattern, expanded.readings().to_vec()))
    }

    /// Lower a caller-supplied KAST term to KORE at `sort` (such as a stated leaf cell's content
    /// sort), using `main_module` for token hooks, [`configuration_position`] for macro
    /// expansion, and ground typing (`inject_ground` + placement without top-level collection
    /// auto-wrapping). Nothing is bound.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigurationError::ValueSort`] or any macro-expansion, typing, or conversion
    /// error.
    pub fn term_kore_at(
        &mut self,
        sort: &KastSort,
        term: Term,
    ) -> Result<(Pattern, Vec<ParameterReading>), ConfigurationError> {
        let expanded = self.expand(ParsedProgram::from_term(term), &configuration_position(sort))?;
        let resolved = self.grammar.resolved();
        if self.injector.is_none() {
            self.injector = Some(SortInjector::new(resolved, &self.main_module)?);
        }
        let injector = self
            .injector
            .as_ref()
            .expect("the injector was created above");
        injector.reset_sort_parameters();
        let variable = sort.to_string();
        let pattern = ConfigurationValue::kore_at(
            injector,
            &self.views,
            &self.main_module,
            &self.main_module,
            &expanded,
            &variable,
            sort,
        )?;
        Ok((pattern, expanded.readings().to_vec()))
    }

    /// Bind the configuration variable `name` (with or without its `$`) to `pattern`, a KORE
    /// value over this definition's symbols that is already a ground term of exactly the
    /// variable's declared sort: one a front end lowered with the definition (an input's declared
    /// default), where [`Self::bind_term`] would type and lower it again. It is placed in the
    /// configuration map as every bound value is, at `K` by the declared sort's placement, then
    /// boxed; nothing in it is expanded or typed again, so its sort is the caller's statement. A
    /// failed bind leaves the configuration unchanged.
    ///
    /// # Errors
    ///
    /// As [`Self::bind`] for the name: [`ConfigurationError::ProgramVariable`] for `$PGM` (bind
    /// it with [`Self::program_pattern`]), [`ConfigurationError::Duplicate`] and
    /// [`ConfigurationError::UnknownVariable`]; [`ConfigurationError::Unplaceable`] for a sort
    /// with no placement at `K`.
    pub fn bind_pattern(&mut self, name: &str, pattern: Pattern) -> Result<(), ConfigurationError> {
        let (name, sort) = self.unbound_variable(name)?;
        if self.injector.is_none() {
            self.injector = Some(SortInjector::new(
                self.grammar.resolved(),
                &self.main_module,
            )?);
        }
        let injector = self
            .injector
            .as_ref()
            .expect("the injector was created above");
        let variable = format!("${name}");
        let value = ConfigurationValue::from_pattern_at(injector, pattern, &sort, &variable)?;
        self.bound.insert(name);
        self.bindings.push(ConfigurationBinding {
            name: variable,
            value,
        });
        Ok(())
    }

    /// Bind `$PGM` to `pattern`, a KORE value of exactly `$PGM`'s declared sort, as
    /// [`Self::bind_pattern`] binds any other variable: [`Self::program_term`] without the
    /// expansion and typing the caller already did.
    ///
    /// # Errors
    ///
    /// [`ConfigurationError::UnknownVariable`] when the definition declares no `$PGM`,
    /// [`ConfigurationError::Duplicate`] when a program is already bound, and
    /// [`ConfigurationError::Unplaceable`] for a sort with no placement at `K`.
    pub fn program_pattern(&mut self, pattern: Pattern) -> Result<(), ConfigurationError> {
        if self.program.is_some() {
            return Err(ConfigurationError::Duplicate { name: "PGM".into() });
        }
        let Some(sort) = self.variables.get("PGM").cloned() else {
            return Err(ConfigurationError::UnknownVariable {
                name: "PGM".into(),
                available: self
                    .variables
                    .keys()
                    .map(|candidate| format!("${candidate}"))
                    .collect(),
            });
        };
        if self.program_injector.is_none() {
            self.program_injector = Some(SortInjector::new(
                self.grammar.resolved(),
                &self.main_module,
            )?);
        }
        let injector = self
            .program_injector
            .as_ref()
            .expect("the program injector was created above");
        let value = ConfigurationValue::from_pattern_at(injector, pattern, &sort, "$PGM")?;
        self.program = Some(ConfigurationBinding {
            name: "$PGM".to_owned(),
            value,
        });
        Ok(())
    }

    /// The module whose grammar reads the value of the variable `name` of sort `sort` first
    /// ([`Self::parser_modules_of`]), whose lexical hooks a term bound without the parser takes.
    fn parser_module(&mut self, name: &str, sort: &KastSort) -> Result<String, ConfigurationError> {
        let mut modules = self.parser_modules_of(name, sort)?;
        Ok(modules.remove(0))
    }

    /// The modules whose grammars read the value of the variable `name` of sort `sort`, in the
    /// order they are tried: its cell's `parser` module alone; `STRING-SYNTAX` alone for a stream
    /// variable; the syntax module, then the main module, for a variable
    /// [`variable_reading_modules`] selects; or the main module alone.
    fn parser_modules_of(
        &mut self,
        name: &str,
        sort: &KastSort,
    ) -> Result<Vec<String>, ConfigurationError> {
        let declared_parser = self.parser_modules()?.get(name).cloned();
        let modules = match declared_parser {
            Some(parser_module) => vec![parser_module],
            None if matches!(name, "IO" | "STDIN") && sort.is_builtin(BuiltinSort::String) => {
                vec!["STRING-SYNTAX".to_owned()]
            }
            None => {
                let first = self.variable_modules()?.get(name).cloned();
                first
                    .filter(|module| *module != self.main_module)
                    .into_iter()
                    .chain([self.main_module.clone()])
                    .collect()
            }
        };
        for parser_module in &modules {
            if self.grammar.resolved().module_id(parser_module).is_none() {
                return Err(ConfigurationError::ParserModuleNotFound {
                    variable: name.into(),
                    module: parser_module.clone(),
                });
            }
        }
        Ok(modules)
    }

    /// The declared sort of `name` (with or without its `$`), checked to be a declared variable
    /// other than `$PGM` that is not bound yet.
    fn unbound_variable(&self, name: &str) -> Result<(String, KastSort), ConfigurationError> {
        let name = name.strip_prefix('$').unwrap_or(name);
        if name.is_empty() {
            return Err(ConfigurationError::EmptyName);
        }
        if name == "PGM" {
            return Err(ConfigurationError::ProgramVariable);
        }
        if self.bound.contains(name) {
            return Err(ConfigurationError::Duplicate { name: name.into() });
        }
        let variables = self.variables;
        let sort = variables
            .get(name)
            .ok_or_else(|| ConfigurationError::UnknownVariable {
                name: name.into(),
                available: variables
                    .keys()
                    .filter(|candidate| candidate.as_str() != "PGM")
                    .map(|candidate| format!("${candidate}"))
                    .collect(),
            })?;
        Ok((name.to_owned(), sort.clone()))
    }

    /// Bind each declared `String`-sorted stream variable that is still unbound: `$IO` to `on`
    /// or `off` after `io`, and `$STDIN` to the input `read_input` returns, or to the empty
    /// string when `io` is on or the program itself was read from that input. `read_input` runs
    /// only when its result is used.
    ///
    /// The definition's parser attributes are validated first, so a malformed definition is
    /// reported before any input is consumed.
    pub fn bind_stream_defaults<E: From<ConfigurationError>>(
        &mut self,
        io: bool,
        program_uses_input: bool,
        read_input: impl FnOnce() -> Result<Vec<u8>, E>,
    ) -> Result<(), E> {
        self.parser_modules()?;
        if self.injector.is_none() {
            self.injector = Some(
                SortInjector::new(self.grammar.resolved(), &self.main_module)
                    .map_err(ConfigurationError::from)?,
            );
        }
        let defaults = stream_defaults(
            self.injector
                .as_ref()
                .expect("the injector was created above"),
            self.variables,
            &mut self.bound,
            io,
            program_uses_input,
            read_input,
        )?;
        self.bindings.extend(defaults);
        Ok(())
    }

    /// Return the `initGeneratedTopCell` application, `$PGM` first, then the variables in the
    /// order they were bound, as a [`KompiledStart`]; a run starts from its admission
    /// ([`KompiledStart::admit`]).
    ///
    /// The start's content rests, at its root, on the readings the parse of a value it holds
    /// took and those of the macro rules its expansion instantiated
    /// (`ExpandedProgram::readings`): that value is the value
    /// its text denotes only under them, so the start is the start only under them
    /// ([`KompiledStart::content_readings`]). A value a nullary initializer discards adds none.
    ///
    /// Every declared variable must be bound, `$PGM` by [`Self::program`] and the others by
    /// [`Self::bind`] or [`Self::bind_stream_defaults`]; otherwise nothing changes and the
    /// error names the unbound ones. On success the assembler is empty again.
    pub fn finish(&mut self) -> Result<KompiledStart, ConfigurationError> {
        self.finish_with_parsed_productions()
            .map(|(start, _)| start)
    }

    /// [`Self::finish`], together with every pre-expansion [`ProductionIdentity`] observed while
    /// parsing `$PGM` and text-bound configuration variables for this configuration (sorted and
    /// deduplicated). On error, nothing changes; on success, the assembler is empty again.
    pub fn finish_with_parsed_productions(
        &mut self,
    ) -> Result<(KompiledStart, Vec<ProductionIdentity>), ConfigurationError> {
        let parsed = self.parsed_productions.iter().copied().collect::<Vec<_>>();
        let (pattern, readings) = self.finish_application()?;
        Ok((
            KompiledStart {
                pattern,
                content_readings: readings
                    .into_iter()
                    .map(|reading| ContentReading {
                        path: Vec::new(),
                        symbols: Vec::new(),
                        parameter: reading.parameter,
                        reading: reading.reading,
                    })
                    .collect(),
            },
            parsed,
        ))
    }

    /// The readings the values held by the start being assembled rest on, each once.
    fn value_readings(&self) -> Vec<ParameterReading> {
        let mut readings = Vec::new();
        for binding in self.program.iter().chain(&self.bindings) {
            for reading in binding.value.readings() {
                if !readings.contains(reading) {
                    readings.push(*reading);
                }
            }
        }
        readings
    }

    fn finish_application(
        &mut self,
    ) -> Result<(Pattern, Vec<ParameterReading>), ConfigurationError> {
        let mut missing = Vec::new();
        if self.variables.contains_key("PGM") && self.program.is_none() {
            missing.push("$PGM".to_owned());
        }
        missing.extend(missing_variables(self.variables, &self.bound));
        if !missing.is_empty() {
            return Err(ConfigurationError::Missing { names: missing });
        }
        let resolved = self.grammar.resolved();
        let takes_map = if let Some(takes_map) = self.takes_map {
            takes_map
        } else {
            let module = resolved.module_id(&self.main_module).ok_or_else(|| {
                ConfigurationError::ParserModuleNotFound {
                    variable: "configuration initializer".into(),
                    module: self.main_module.clone(),
                }
            })?;
            let sentences = resolved.sentences(module);
            let initializer_takes_map = |sentence: &Sentence| {
                matches!(sentence, Sentence::Production { items, .. }
                    if items.iter().any(|item| matches!(item,
                        crate::definition::ProductionItem::NonTerminal { sort, .. }
                            if sort.is_builtin(BuiltinSort::Map))))
            };
            let top = sentences.iter().find(|sentence| {
                matches!(sentence, Sentence::Production { label: Some(label), .. }
                    if label.name == crate::kast::GeneratedCell::Top.initializer())
            });
            // The compiled top initializer is synthesized after the frontend grammar is saved.
            // In that grammar, it takes the map exactly when a visible cell initializer does.
            // Use the generated arity rather than a decoder search: regular variables and streams
            // also require Init, including before stream expansion inserts the decoder read.
            let takes_map = top.map_or_else(
                || {
                    sentences.iter().any(|sentence| {
                        sentence.attributes().has(AttributeKey::Initializer)
                            && initializer_takes_map(sentence)
                    })
                },
                |sentence| initializer_takes_map(sentence),
            );
            self.takes_map = Some(takes_map);
            takes_map
        };
        // A nullary initializer has no map argument; supplied values have already been checked.
        if !takes_map {
            let initial = kore_application("LblinitGeneratedTopCell", Vec::new(), Vec::new());
            self.clear();
            return Ok((initial, Vec::new()));
        }
        if self.injector.is_none() {
            self.injector = Some(SortInjector::new(resolved, &self.main_module)?);
        }
        let key = self
            .injector
            .as_ref()
            .expect("the injector was created above")
            .injection_witness(
                &KastSort::builtin(BuiltinSort::KConfigVar),
                &KastSort::builtin(BuiltinSort::KItem),
            )
            .ok_or_else(|| ConfigurationError::Unplaceable {
                variable: "configuration map key".into(),
                sort: KastSort::builtin(BuiltinSort::KConfigVar),
            })?;
        let initial = top_cell_initializer(self.program.as_ref(), &self.bindings, &key);
        let readings = self.value_readings();
        self.clear();
        Ok((initial, readings))
    }

    /// Discard the program and every binding without assembling them.
    pub fn clear(&mut self) {
        self.program = None;
        self.bound.clear();
        self.bindings.clear();
        self.parsed_productions.clear();
        // Reset temporary inference variables between configurations, including after a failed
        // binding. Successful ground values contain none of these variables.
        if let Some(injector) = &self.injector {
            injector.reset_sort_parameters();
        }
        if let Some(injector) = &self.program_injector {
            injector.reset_sort_parameters();
        }
    }

    /// [`variable_reading_modules`] of this assembler's grammar, syntax module and variables,
    /// computed on first use: like the `parser` attributes, it depends on the definition alone.
    fn variable_modules(&mut self) -> Result<&BTreeMap<String, String>, ConfigurationError> {
        if self.variable_modules.is_none() {
            self.variable_modules = Some(variable_reading_modules(
                self.grammar,
                &self.syntax_module,
                self.variables,
            )?);
        }
        Ok(self
            .variable_modules
            .as_ref()
            .expect("the variable modules were computed above"))
    }

    fn parser_modules(&mut self) -> Result<&BTreeMap<String, String>, ConfigurationError> {
        if self.parser_modules.is_none() {
            self.parser_modules = Some(
                parser_modules(self.grammar.resolved(), &self.main_module)
                    .map_err(ConfigurationError::ParserAttribute)?,
            );
        }
        Ok(self
            .parser_modules
            .as_ref()
            .expect("the parser modules were computed above"))
    }

    /// Expand the macros of a parsed value in the main module. The macro-expansion definition
    /// and its derived views depend on the grammar alone, so they are prepared once and shared
    /// by every value; each value gets its own expander and fresh-name allocator
    /// ([`ProgramExpansion::expand_program`]).
    fn expand(
        &mut self,
        program: ParsedProgram,
        position: &KastSort,
    ) -> Result<ExpandedProgram, ConfigurationError> {
        if self.expansion.is_none() {
            let grammar: &'g ProgramGrammar = self.grammar;
            self.expansion = Some(
                grammar
                    .macro_definition()
                    .map_err(ConfigurationError::MacroExpansion)?
                    .expansion(),
            );
        }
        self.expansion
            .as_ref()
            .expect("the expansion was prepared above")
            .expand_program(&self.main_module, program, position)
            .map_err(ConfigurationError::MacroExpansion)
    }

    /// Instantiate once, then place only the typed root at K for transport.
    fn to_kore(
        &self,
        injector: &SortInjector<'g, 'g>,
        token_module: &str,
        program: &ExpandedProgram,
        variable: &str,
    ) -> Result<ConfigurationValue, ConfigurationError> {
        ConfigurationValue::from_expanded(
            injector,
            &self.views,
            &self.main_module,
            token_module,
            program,
            variable,
        )
    }
}

use value::ConfigurationValue;

/// A position of a start, and of the states a run reaches from it, whose content rests on one
/// reading of a parameter of KCore's registry: the content there is what `reading` gives, and
/// another reading of `parameter` gives other content there.
///
/// The position is named as a cell projection names one: [`Self::path`] holds KORE argument
/// indices from the top application, and [`Self::symbols`] the symbol of the application each
/// step leaves, `symbols[i]` the application at `path[..i]`, so both have one entry per step.
/// The admitted start of a kompiled definition ([`AdmittedStart`]) holds the start counter's
/// content this way: it writes the content of `<generatedCounter>` itself, which takes
/// kk:t439-kompiled-start's reading `initializer-value` in so many words.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ContentReading {
    pub path: Vec<u32>,
    pub symbols: Vec<String>,
    /// The parameter's registry name, as a run's `readings` names it.
    pub parameter: &'static str,
    /// The reading, as a run's `readings` names it.
    pub reading: &'static str,
}

/// The start of a run of a kompiled definition as [`ConfigurationAssembler::finish`] assembles
/// it: the application of the top cell's initializer to the configuration map, the variables'
/// values keyed on their names, with the readings those values rest on
/// ([`Self::content_readings`], at the root: the readings their own parses took and those of
/// the macro rules their expansion instantiated, `ExpandedProgram::readings`; empty where none
/// rests on one). Its admission
/// keeps them ([`Self::admit`]).
///
/// That application names the start only through the initializers' equations, and evaluating
/// it compares the map's keys, domain values of the hookless sort `KConfigVar`, which reads
/// kk:t440-hookless-token-dv's point (kk:t439-kompiled-start [ruling.kore] (3), (7)). A run
/// starts from its admission instead ([`Self::admit`]). Consumers that read the map back (the
/// configuration variables' values) read [`Self::pattern`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct KompiledStart {
    pub pattern: Pattern,
    pub content_readings: Vec<ContentReading>,
}

/// The start a run of a kompiled definition begins at ([`KompiledStart::admit`]): the
/// constructor pattern the initializers' equations give, which holds no domain value of
/// `KConfigVar` (kk:t439-kompiled-start [ruling.kore] (4)), with the positions whose content
/// rests on a reading.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedStart {
    pub pattern: Pattern,
    pub content_readings: Vec<ContentReading>,
}

/// Why the constructor start cannot be built from a definition's initializers
/// ([`KompiledStart::admit`]). Each names the symbol at fault.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum StartRefusal {
    /// The definition carries no `topCellInitializer{}(F{}())` attribute naming one symbol.
    NoTopCellInitializer,
    /// The assembled start applies `applied`, while the definition's `topCellInitializer` names
    /// `named`.
    OtherTopCellInitializer { named: String, applied: String },
    /// The assembled start is no application of the top cell's initializer to at most one
    /// configuration map.
    NotAnInitializerApplication,
    /// An initializer reached with the map has `equations` equations, not exactly one.
    InitializerEquations { symbol: String, equations: usize },
    /// An initializer's one equation is not of form (a) of kk:t231-generated-symbol-definition
    /// (2): its argument is not a variable, its premise holds more than `\in(X0, VarInit)`, or its
    /// right side holds a variable the premise does not bind.
    InitializerCondition { symbol: String },
    /// An initializer is applied again inside its own unfolding.
    RecursiveInitializer { symbol: String },
    /// A symbol other than a cell initializer or a map lookup at a configuration variable takes
    /// the configuration map (`Init` passed whole, as to `size` or `in_keys`).
    MapPassedWhole { symbol: String },
    /// A lookup at a key that is no configuration variable,
    /// `inj{SortKConfigVar{}, SortKItem{}}(\dv{SortKConfigVar{}}("$X"))`.
    LookupKey { symbol: String },
    /// The map is used under a connective, outside every application.
    MapUnderConnective { symbol: String },
    /// An initializer reached with the map is applied at sort parameters.
    SortParameters { symbol: String },
    /// An initializer's one equation rests on a reading of its K text (`kRustAxiomReadings`)
    /// other than a frontend row's, or its list does not read: its right side is the
    /// initializer's value only under that reading, which the unfolding asks no scope for. (A
    /// frontend row's reading, which the configuration's parse took, the start takes as a whole,
    /// [`KompiledStart::admit`].)
    InitializerReading { symbol: String },
}

impl fmt::Display for StartRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoTopCellInitializer => f.write_str(
                "the definition names no top cell initializer (no `topCellInitializer` attribute \
                 naming one symbol)",
            ),
            Self::OtherTopCellInitializer { named, applied } => write!(
                f,
                "the start applies `{applied}`, but the definition's top cell initializer is \
                 `{named}`"
            ),
            Self::NotAnInitializerApplication => f.write_str(
                "the start is no application of the top cell initializer to a configuration map",
            ),
            Self::InitializerEquations { symbol, equations } => write!(
                f,
                "the initializer `{symbol}` has {equations} equations, not one"
            ),
            Self::InitializerCondition { symbol } => write!(
                f,
                "the equation of the initializer `{symbol}` does not state its value at every map \
                 (a pattern argument or a condition)"
            ),
            Self::RecursiveInitializer { symbol } => write!(
                f,
                "the initializer `{symbol}` is applied inside its own unfolding"
            ),
            Self::MapPassedWhole { symbol } => write!(
                f,
                "`{symbol}` takes the configuration map, which only a cell initializer or a \
                 lookup at a configuration variable may take"
            ),
            Self::LookupKey { symbol } => write!(
                f,
                "`{symbol}` looks the configuration map up at a key that is no configuration \
                 variable"
            ),
            Self::MapUnderConnective { symbol } => write!(
                f,
                "the equation of `{symbol}` uses the configuration map outside an application"
            ),
            Self::SortParameters { symbol } => write!(
                f,
                "the initializer `{symbol}` is applied at sort parameters"
            ),
            Self::InitializerReading { symbol } => write!(
                f,
                "the equation of the initializer `{symbol}` states its value only under a reading \
                 of its K text (kRustAxiomReadings), which building the start takes none of"
            ),
        }
    }
}

/// The KORE symbol of the configuration map's concatenation, which `top_cell_initializer`
/// writes.
const MAP_CONCAT: &str = "Lbl'Unds'Map'Unds'";
/// The KORE symbol of one binding of the configuration map, which `top_cell_initializer` writes.
pub(super) const MAP_ELEMENT: &str = "Lbl'UndsPipe'-'-GT-Unds'";
/// The hook of the map lookup an initializer applies to read a configuration variable.
const MAP_LOOKUP_HOOK: &str = "MAP.lookup";

impl KompiledStart {
    /// `admitted`, with this start's own content readings (those its values rest on,
    /// [`Self::content_readings`]) added after its own, each once: the admission is the start
    /// written otherwise, so it rests on them as the start does.
    fn keeping_readings(&self, mut admitted: AdmittedStart) -> AdmittedStart {
        for reading in &self.content_readings {
            if !admitted.content_readings.contains(reading) {
                admitted.content_readings.push(reading.clone());
            }
        }
        admitted
    }

    /// The start a run of `definition` in reading mode `mode` begins at.
    ///
    /// It is the constructor start: the application is replaced by its symbol's equation's right
    /// side, the symbol being the one the definition attribute `topCellInitializer` names, with
    /// exactly one equation, of form (a) of kk:t231-generated-symbol-definition (2): the argument
    /// a variable `X0` and the premise `\in(X0, VarInit)` and nothing else, or no argument and
    /// no premise (a premise conjunct `\top` or `\equals(P, P)` holds in every model and is no
    /// condition). Such an equation fixes its symbol at every argument, so the replacement
    /// denotes what the application denotes (kk:t231-generated-symbol-definition [ruling] (2)(a)).
    /// The equations are read as the definition writes them ([`BackendDefinition::axioms`]).
    /// Inside a right side reached so, `VarInit`, the configuration map, may occur only
    ///
    /// - as the one argument of another such application, which is unfolded in turn (the map
    ///   passed whole to a child cell's initializer), or
    /// - as the map of a lookup (the symbol hooked `MAP.lookup`) at the key
    ///   `inj{SortKConfigVar{}, SortKItem{}}(\dv{SortKConfigVar{}}("$X"))`, which is replaced
    ///   by the value the assembler bound to `$X`: each cell starts with its own variable's
    ///   value, keyed on the variable's name as the configuration declaration writes it
    ///   (kk:t265-config-variable-input [ruling]). That is a syntactic identification of a
    ///   request's variable, not a comparison of what two domain values denote, so it reads no
    ///   point of kk:t440-hookless-token-dv.
    ///
    /// A nullary application of a function symbol with no hook and exactly one equation of form
    /// (a) is unfolded too (the counter cell's initializer among them), so the start writes
    /// `<generatedCounter>`'s content itself and records that it took kk:t439-kompiled-start's
    /// reading `initializer-value` there ([`AdmittedStart::content_readings`]). Every other
    /// subterm, `project:S` and every function its equations leave applied, stays for the run's
    /// first simplification.
    ///
    /// Where the constructor start cannot be built so ([`StartRefusal`]), the start is the
    /// application only where the run reads its evaluation: in default mode it is the admitted
    /// start, and the run takes and records the registry default of each point the evaluation
    /// meets (kk:t440-hookless-token-dv's `distinct-elements`). In strict mode it is refused: the
    /// application names the start only under readings of a point the run takes none of
    /// (kk:t439-kompiled-start [ruling.kore] (4)). The admission asks the point in a scope of
    /// `mode` (`open_point::takes_reading_in`), so an enclosing scope records the reading.
    ///
    /// # Errors
    ///
    /// [`ConfigurationError::Missing`] in both modes where an initializer looks up a variable the
    /// start does not bind, naming each such variable (kk:t265-config-variable-input,
    /// kk:t439-kompiled-start [ruling.kore] (7)); [`ConfigurationError::StartUnsupported`] in
    /// strict mode, where the constructor start cannot be built.
    pub fn admit(
        &self,
        definition: &BackendDefinition,
        mode: ReadingMode,
    ) -> Result<AdmittedStart, ConfigurationError> {
        self.admit_with_sites(definition, mode)
            .map(|(admitted, _)| admitted)
    }

    /// [`Self::admit`], with the positions of the constructor start at which the unfolding wrote
    /// a configuration variable's value in place of its lookup (none where the start is the
    /// application).
    pub(super) fn admit_with_sites(
        &self,
        definition: &BackendDefinition,
        mode: ReadingMode,
    ) -> Result<(AdmittedStart, Vec<ValueSite>), ConfigurationError> {
        match self.constructor(definition) {
            Ok((admitted, sites)) => Ok((self.keeping_readings(admitted), sites)),
            Err(Unfolded::Missing(names)) => Err(ConfigurationError::Missing { names }),
            Err(Unfolded::Refused(refusal)) => {
                // The application is the start only where the run reads the evaluation of its
                // map's keys, which compares domain values of the hookless sort `KConfigVar`
                // under hookless-token-literal's `distinct-elements`, the one reading the
                // evaluation computes: default mode takes it and strict mode stops.
                let reads_keys = k_rust_backend::open_point::takes_reading_in(
                    mode,
                    k_rust_backend::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL,
                    k_rust_backend::open_point::DISTINCT_ELEMENTS,
                );
                if reads_keys {
                    Ok((
                        self.keeping_readings(AdmittedStart {
                            pattern: self.pattern.clone(),
                            content_readings: Vec::new(),
                        }),
                        Vec::new(),
                    ))
                } else {
                    Err(ConfigurationError::StartUnsupported(refusal))
                }
            }
        }
    }

    fn constructor(
        &self,
        definition: &BackendDefinition,
    ) -> Result<(AdmittedStart, Vec<ValueSite>), Unfolded> {
        let refused = |refusal| Err(Unfolded::Refused(refusal));
        let Pattern::Application { symbol, arguments } = &self.pattern else {
            return refused(StartRefusal::NotAnInitializerApplication);
        };
        let Some(named) = definition.top_cell_initializer() else {
            return refused(StartRefusal::NoTopCellInitializer);
        };
        if named != symbol.name {
            return refused(StartRefusal::OtherTopCellInitializer {
                named: named.to_owned(),
                applied: symbol.name.clone(),
            });
        }
        let bindings = match arguments.as_slice() {
            [] => None,
            [map] => match configuration_entries(map) {
                Some(entries) => Some(entries),
                None => return refused(StartRefusal::NotAnInitializerApplication),
            },
            _ => return refused(StartRefusal::NotAnInitializerApplication),
        };
        let mut unfolder = Unfolder {
            definition,
            bindings,
            missing: BTreeSet::new(),
            stack: Vec::new(),
            path: Vec::new(),
            sites: Vec::new(),
            readings: Vec::new(),
        };
        let pattern = unfolder
            .unfold(symbol, !arguments.is_empty())
            .map_err(Unfolded::Refused)?;
        if !unfolder.missing.is_empty() {
            return Err(Unfolded::Missing(unfolder.missing.into_iter().collect()));
        }
        // The frontend readings the unfolded equations list rest the whole start on them: at its
        // root, the empty path ([`Unfolder::unfold`]).
        let content_readings = start_counter_content(&pattern)
            .into_iter()
            .chain(unfolder.readings.iter().map(|reading| ContentReading {
                path: Vec::new(),
                symbols: Vec::new(),
                parameter: reading.parameter,
                reading: reading.reading,
            }))
            .collect();
        Ok((
            AdmittedStart {
                pattern,
                content_readings,
            },
            unfolder.sites,
        ))
    }
}

/// A position of a constructor start at which the unfolding wrote a configuration variable's
/// value in place of the lookup an initializer's equation applies there
/// ([`KompiledStart::admit`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ValueSite {
    /// The variable, with its `$`, as the lookup's key names it.
    pub(super) name: String,
    /// KORE argument indices from the start's top application to the value.
    pub(super) path: Vec<u32>,
    /// The length of the prefix of [`Self::path`] at which the right side of the equation that
    /// applies the lookup stands: the applications at `path[..i]`, `written <= i < path.len()`,
    /// are that right side's own, and none of them lies inside the value.
    pub(super) written: usize,
}

/// Why [`KompiledStart::constructor`] built no start.
enum Unfolded {
    /// Variables, each with its `$`, that an initializer looks up and the start does not bind.
    Missing(Vec<String>),
    Refused(StartRefusal),
}

/// The content reading of the counter cell's content in `start`, a constructor start, where its
/// top application holds `<generatedCounter>` as an argument.
fn start_counter_content(start: &Pattern) -> Option<ContentReading> {
    let Pattern::Application { symbol, arguments } = start else {
        return None;
    };
    let counter = crate::kompile::encode_kore_label(&crate::kast::Label::new(
        crate::kast::GeneratedCell::Counter.label(),
    ))
    .name;
    let index = arguments.iter().position(|argument| {
        matches!(argument, Pattern::Application { symbol, arguments }
            if symbol.name == counter && arguments.len() == 1)
    })?;
    let reading = k_rust_backend::open_point::START_COUNTER_INITIALIZER_VALUE;
    Some(ContentReading {
        path: vec![u32::try_from(index).ok()?, 0],
        symbols: vec![symbol.name.clone(), counter],
        parameter: reading.parameter,
        reading: reading.reading,
    })
}

/// One binding of the configuration map: the key as `top_cell_initializer` writes it, and the
/// boxed value.
struct ConfigurationEntry {
    key: Pattern,
    value: Pattern,
}

/// The bindings of `map`, a configuration map as `top_cell_initializer` writes it; `None` for
/// any other pattern.
fn configuration_entries(map: &Pattern) -> Option<Vec<ConfigurationEntry>> {
    let mut entries = Vec::new();
    let mut pending = vec![map];
    while let Some(pattern) = pending.pop() {
        let Pattern::Application { symbol, arguments } = pattern else {
            return None;
        };
        match (symbol.name.as_str(), arguments.as_slice()) {
            (MAP_CONCAT, [left, right]) => {
                pending.push(right);
                pending.push(left);
            }
            (MAP_ELEMENT, [key, value]) => entries.push(ConfigurationEntry {
                key: key.clone(),
                value: value.clone(),
            }),
            _ => return None,
        }
    }
    Some(entries)
}

/// The decoded string of the configuration variable `key` names, `$X` for
/// `inj{SortKConfigVar{}, SortKItem{}}(\dv{SortKConfigVar{}}("$X"))`, the key an initializer
/// looks a variable up at and the assembler binds it at; `None` for any other key.
fn configuration_key_name(key: &Pattern) -> Option<&KoreString> {
    let Pattern::Application { symbol, arguments } = key else {
        return None;
    };
    let ([Pattern::DomainValue { sort, value }], [from, to]) =
        (arguments.as_slice(), symbol.sort_parameters.as_slice())
    else {
        return None;
    };
    let config_var = kore_sort(BuiltinSort::KConfigVar.kore_name());
    (symbol.name == "inj"
        && *sort == config_var
        && *from == config_var
        && *to == kore_sort(BuiltinSort::KItem.kore_name()))
    .then_some(value)
}

/// The head symbol of the equation `axiom`, if it is one (`\implies(premise, \equals(f(..),
/// right))`), with its arguments, premise and right side.
pub(super) fn equation_parts(axiom: &Pattern) -> Option<(&Symbol, &[Pattern], &Pattern, &Pattern)> {
    let Pattern::Implies {
        left: premise,
        right: conclusion,
        ..
    } = axiom
    else {
        return None;
    };
    let Pattern::Equals { left, right, .. } = &**conclusion else {
        return None;
    };
    let Pattern::Application { symbol, arguments } = &**left else {
        return None;
    };
    Some((symbol, arguments, premise, right))
}

/// Whether `premise` is a conjunction of `\top`, of `\equals(P, P)` (a pattern equal to itself,
/// `\top` in every model) and of `\in(X, V)` of two variables, each pair of which it pushes onto
/// `bound`.
fn premise_binds<'p>(premise: &'p Pattern, bound: &mut Vec<(&'p str, &'p str)>) -> bool {
    match premise {
        Pattern::Top { .. } => true,
        Pattern::And { arguments, .. } => arguments
            .iter()
            .all(|argument| premise_binds(argument, bound)),
        Pattern::Equals { left, right, .. } => left == right,
        Pattern::In { left, right, .. } => match (&**left, &**right) {
            (Pattern::Variable(parameter), Pattern::Variable(variable)) => {
                bound.push((&parameter.name, &variable.name));
                true
            }
            _ => false,
        },
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Application { .. }
        | Pattern::Bottom { .. }
        | Pattern::Or { .. }
        | Pattern::Not { .. }
        | Pattern::Next { .. }
        | Pattern::Implies { .. }
        | Pattern::Iff { .. }
        | Pattern::Rewrites { .. }
        | Pattern::Exists { .. }
        | Pattern::Forall { .. }
        | Pattern::Mu { .. }
        | Pattern::Nu { .. }
        | Pattern::Ceil { .. }
        | Pattern::Floor { .. }
        | Pattern::DomainValue { .. }
        | Pattern::AssociativeApplication { .. } => false,
    }
}

/// The names the map argument binds in the equation `arguments`, `premise`, `right` when it is
/// of form (a) of kk:t231-generated-symbol-definition (2), taking the map exactly when
/// `takes_map` (empty for a nullary symbol), with its right side.
fn form_a<'p>(
    arguments: &'p [Pattern],
    premise: &'p Pattern,
    right: &'p Pattern,
    takes_map: bool,
) -> Option<(BTreeSet<&'p str>, &'p Pattern)> {
    let mut bound = Vec::new();
    if !premise_binds(premise, &mut bound) {
        return None;
    }
    let right = match right {
        Pattern::And { arguments, .. } => match arguments.as_slice() {
            [right, Pattern::Top { .. }] => right,
            _ => right,
        },
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Application { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::Or { .. }
        | Pattern::Not { .. }
        | Pattern::Next { .. }
        | Pattern::Implies { .. }
        | Pattern::Iff { .. }
        | Pattern::Rewrites { .. }
        | Pattern::Exists { .. }
        | Pattern::Forall { .. }
        | Pattern::Mu { .. }
        | Pattern::Nu { .. }
        | Pattern::Ceil { .. }
        | Pattern::Floor { .. }
        | Pattern::Equals { .. }
        | Pattern::In { .. }
        | Pattern::DomainValue { .. }
        | Pattern::AssociativeApplication { .. } => right,
    };
    let map = match (takes_map, arguments) {
        (false, []) if bound.is_empty() => BTreeSet::new(),
        (true, [Pattern::Variable(parameter)]) => {
            if bound.iter().any(|(from, _)| *from != parameter.name) {
                return None;
            }
            std::iter::once(parameter.name.as_str())
                .chain(bound.iter().map(|(_, to)| *to))
                .collect()
        }
        _ => return None,
    };
    right
        .free_variables()
        .iter()
        .all(|variable| map.contains(variable.name.as_str()))
        .then_some((map, right))
}

/// The readings an equation's axiom lists when the list reads and names only frontend rows'
/// readings (`k_rust_backend::open_point::FRONTEND_PARAMETERS`): readings the frontend's parse
/// took, which a start may rest on as a whole and a run takes at its start. `None` where the
/// list does not read or names another row's reading, whose point a run meets in its steps.
fn frontend_readings_only(readings: &Option<Vec<ParameterReading>>) -> Option<&[ParameterReading]> {
    let readings = readings.as_deref()?;
    readings
        .iter()
        .all(|reading| {
            k_rust_backend::open_point::FRONTEND_PARAMETERS
                .iter()
                .any(|row| row.name == reading.parameter)
        })
        .then_some(readings)
}

/// The unfolding of a start's initializers ([`KompiledStart::admit`]).
struct Unfolder<'d> {
    definition: &'d BackendDefinition,
    /// The configuration map's bindings; `None` where the top initializer takes no map.
    bindings: Option<Vec<ConfigurationEntry>>,
    /// The variables, each with its `$`, an initializer looks up that the map does not bind.
    missing: BTreeSet<String>,
    /// The symbols being unfolded, outermost first.
    stack: Vec<String>,
    /// The position in the start of the pattern being walked.
    path: Vec<u32>,
    /// Where each variable's value was written in place of its lookup.
    sites: Vec<ValueSite>,
    /// The readings of frontend rows the unfolded initializers' equations list, each once: the
    /// start the unfolding writes is their value only under them ([`Unfolder::unfold`]).
    readings: Vec<ParameterReading>,
}

/// An equation's parts, with the readings of its K text its axiom lists
/// (`PendingAxiom::listed_readings`; `None` where the list does not read).
type EquationParts<'d> = (
    &'d [Pattern],
    &'d Pattern,
    &'d Pattern,
    Option<Vec<ParameterReading>>,
);

impl<'d> Unfolder<'d> {
    /// The equations whose left side applies `symbol`, each as its parts, with the readings of
    /// its K text the axiom lists (`PendingAxiom::listed_readings`).
    fn equations(&self, symbol: &str) -> Vec<EquationParts<'d>> {
        let definition: &'d BackendDefinition = self.definition;
        definition
            .axioms()
            .iter()
            .filter_map(|axiom| {
                equation_parts(&axiom.pattern).map(|parts| (parts, axiom.listed_readings()))
            })
            .filter(|((head, ..), _)| head.name == symbol)
            .map(|((_, arguments, premise, right), readings)| (arguments, premise, right, readings))
            .collect()
    }

    /// Whether a nullary application of `symbol` is unfolded where it is met: a function symbol
    /// with no hook, no sort parameter and one equation, of form (a) with no argument, that is
    /// not being unfolded already.
    ///
    /// An equation resting on a reading of its K text (`kRustAxiomReadings`, as for a function
    /// whose rule holds a `#token` of a hookless sort beyond that sort's token productions) is
    /// not unfolded: its right side is the application's value only under that reading, which the
    /// unfolding asks no scope for and could not record. The application stays for the run's
    /// first simplification, whose application of the equation asks the reading where it
    /// applies: a default-mode run takes and records it, a strict run stops there. An equation
    /// listing only readings of frontend rows is unfolded, as [`Self::unfold`] says.
    fn unfolds_nullary(&self, symbol: &Symbol) -> bool {
        if !symbol.sort_parameters.is_empty() || self.stack.contains(&symbol.name) {
            return false;
        }
        let Some(declared) = self.definition.symbols().get(symbol.name.as_str()) else {
            return false;
        };
        if declared.attributes.hook.is_some() || !declared.argument_sorts.is_empty() {
            return false;
        }
        matches!(self.equations(&symbol.name).as_slice(),
            [(arguments, premise, right, readings)] if frontend_readings_only(readings).is_some()
                && form_a(arguments, premise, right, false).is_some())
    }

    /// The right side of the one equation of `symbol`, of form (a), with the map's uses
    /// replaced.
    ///
    /// An equation whose list names only readings of frontend rows (the readings the
    /// configuration's parse took lexing a token of it, which its initializers' equations list,
    /// [`frontend_readings_only`]) is unfolded: its right side is the initializer's value under
    /// those readings, and the start the unfolding writes takes them, as a whole
    /// ([`AdmittedStart::content_readings`], at the start's root), so a run records them at its
    /// start or, strict, stops there. An equation listing another reading, or a list that does
    /// not read, is refused ([`StartRefusal::InitializerReading`]), as [`Self::unfolds_nullary`]
    /// says.
    fn unfold(&mut self, symbol: &Symbol, takes_map: bool) -> Result<Pattern, StartRefusal> {
        let name = || symbol.name.clone();
        if !symbol.sort_parameters.is_empty() {
            return Err(StartRefusal::SortParameters { symbol: name() });
        }
        if self.stack.contains(&symbol.name) {
            return Err(StartRefusal::RecursiveInitializer { symbol: name() });
        }
        let equations = self.equations(&symbol.name);
        let [(arguments, premise, right, readings)] = equations.as_slice() else {
            return Err(StartRefusal::InitializerEquations {
                symbol: name(),
                equations: equations.len(),
            });
        };
        let Some(readings) = frontend_readings_only(readings) else {
            return Err(StartRefusal::InitializerReading { symbol: name() });
        };
        for reading in readings {
            if !self.readings.contains(reading) {
                self.readings.push(*reading);
            }
        }
        let (map, right) = form_a(arguments, premise, right, takes_map)
            .ok_or_else(|| StartRefusal::InitializerCondition { symbol: name() })?;
        self.stack.push(symbol.name.clone());
        // The right side replaces the application at the position being walked.
        let written = self.path.len();
        let unfolded = self.walk(right, &map, &symbol.name, written);
        self.stack.pop();
        unfolded
    }

    /// `pattern`, a subpattern of an equation's right side whose root stands at `written`
    /// ([`ValueSite::written`]), with the map's uses replaced.
    fn walk(
        &mut self,
        pattern: &Pattern,
        map: &BTreeSet<&str>,
        enclosing: &str,
        written: usize,
    ) -> Result<Pattern, StartRefusal> {
        let is_map = |pattern: &Pattern| matches!(pattern, Pattern::Variable(variable) if map.contains(variable.name.as_str()));
        match pattern {
            Pattern::Application { symbol, arguments } => {
                let hook = self
                    .definition
                    .symbols()
                    .get(symbol.name.as_str())
                    .and_then(|declared| declared.attributes.hook.as_deref());
                match arguments.as_slice() {
                    [looked_up, key] if is_map(looked_up) && hook == Some(MAP_LOOKUP_HOOK) => {
                        self.lookup(key, &symbol.name, written)
                    }
                    [argument] if is_map(argument) && hook.is_none() => self.unfold(symbol, true),
                    [] if self.unfolds_nullary(symbol) => self.unfold(symbol, false),
                    _ if arguments.iter().any(is_map) => Err(StartRefusal::MapPassedWhole {
                        symbol: symbol.name.clone(),
                    }),
                    _ => {
                        let mut walked = Vec::with_capacity(arguments.len());
                        for (index, argument) in arguments.iter().enumerate() {
                            self.path
                                .push(u32::try_from(index).expect("an argument index fits u32"));
                            let argument = self.walk(argument, map, &symbol.name, written);
                            self.path.pop();
                            walked.push(argument?);
                        }
                        Ok(Pattern::Application {
                            symbol: symbol.clone(),
                            arguments: walked,
                        })
                    }
                }
            }
            pattern @ (Pattern::String(_)
            | Pattern::Variable(_)
            | Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::And { .. }
            | Pattern::Or { .. }
            | Pattern::Not { .. }
            | Pattern::Next { .. }
            | Pattern::Implies { .. }
            | Pattern::Iff { .. }
            | Pattern::Rewrites { .. }
            | Pattern::Exists { .. }
            | Pattern::Forall { .. }
            | Pattern::Mu { .. }
            | Pattern::Nu { .. }
            | Pattern::Ceil { .. }
            | Pattern::Floor { .. }
            | Pattern::Equals { .. }
            | Pattern::In { .. }
            | Pattern::DomainValue { .. }
            | Pattern::AssociativeApplication { .. }) => {
                if pattern
                    .free_variables()
                    .iter()
                    .any(|variable| map.contains(variable.name.as_str()))
                {
                    Err(StartRefusal::MapUnderConnective {
                        symbol: enclosing.to_owned(),
                    })
                } else {
                    Ok(pattern.clone())
                }
            }
        }
    }

    /// The value the start binds to the configuration variable `key` names, looked up by
    /// `symbol` at the position being walked, which it records ([`ValueSite`]).
    fn lookup(
        &mut self,
        key: &Pattern,
        symbol: &str,
        written: usize,
    ) -> Result<Pattern, StartRefusal> {
        let Some(name) = configuration_key_name(key) else {
            return Err(StartRefusal::LookupKey {
                symbol: symbol.to_owned(),
            });
        };
        let bound = self.bindings.as_ref().and_then(|entries| {
            entries
                .iter()
                .find(|entry| configuration_key_name(&entry.key) == Some(name))
        });
        match bound {
            Some(entry) => {
                self.sites.push(ValueSite {
                    name: String::from_utf8_lossy(name.as_bytes()).into_owned(),
                    path: self.path.clone(),
                    written,
                });
                Ok(entry.value.clone())
            }
            None => {
                self.missing
                    .insert(String::from_utf8_lossy(name.as_bytes()).into_owned());
                Ok(key.clone())
            }
        }
    }
}

/// The sort and place (`file:line:column-line:column`) of the first located term of `term` in
/// pre-order, the outermost and leftmost; `None` when it holds no `#location` application of the
/// shape the program parsers build.
fn first_located_term(term: &Term) -> Option<(KastSort, String)> {
    let mut found = None;
    term.visit_preorder(&mut |term| {
        if found.is_some() {
            return;
        }
        let Term::Apply { label, arguments } = term else {
            return;
        };
        if label.name != LOCATION_LABEL {
            return;
        }
        let ([sort], [_, file, numbers @ ..]) = (label.parameters.as_slice(), arguments.as_slice())
        else {
            return;
        };
        let token = |term: &Term| {
            if let Term::Token { token, .. } = term.unannotated() {
                Some(token.clone())
            } else {
                None
            }
        };
        let Some(file) = token(file).and_then(|file| crate::kast::string::unquote(&file).ok())
        else {
            return;
        };
        let Some([start_line, start_column, end_line, end_column]) = numbers
            .iter()
            .map(token)
            .collect::<Option<Vec<_>>>()
            .and_then(|numbers| <[String; 4]>::try_from(numbers).ok())
        else {
            return;
        };
        found = Some((
            sort.clone(),
            format!("{file}:{start_line}:{start_column}-{end_line}:{end_column}"),
        ));
    });
    found
}

// Only these builders can create a transport payload. Each places a value of a known sort at `K`:
// a term the assembler typed, a string, or a lowered value at its variable's declared sort.
mod value {
    use super::*;

    #[derive(Debug)]
    pub(super) struct ConfigurationValue {
        pattern: Pattern,
        /// The readings the value rests on: those its parse took and those of the macro rules
        /// its expansion instantiated ([`ExpandedProgram::readings`]); none for a value built
        /// otherwise.
        readings: Vec<ParameterReading>,
    }

    impl ConfigurationValue {
        pub(super) fn from_expanded(
            injector: &SortInjector<'_, '_>,
            views: &DefinitionViews<'_>,
            main_module: &str,
            token_module: &str,
            program: &ExpandedProgram,
            variable: &str,
        ) -> Result<Self, ConfigurationError> {
            let (term, sort) = Self::typed(injector, main_module, program, variable)?;
            Self::placed(
                injector,
                views,
                main_module,
                token_module,
                term,
                sort,
                variable,
            )
            .map(|value| value.resting_on(program))
        }

        /// This value, resting on the readings `program`'s expansion rests on.
        fn resting_on(mut self, program: &ExpandedProgram) -> Self {
            self.readings = program.readings().to_vec();
            self
        }

        /// The readings the value rests on ([`Self::readings`]).
        pub(super) fn readings(&self) -> &[ParameterReading] {
            &self.readings
        }

        /// [`Self::from_expanded`] for a value whose sort the parser did not establish: the
        /// value's sort must be at most `declared`.
        pub(super) fn from_expanded_at(
            injector: &SortInjector<'_, '_>,
            views: &DefinitionViews<'_>,
            main_module: &str,
            token_module: &str,
            program: &ExpandedProgram,
            variable: &str,
            declared: &KastSort,
        ) -> Result<Self, ConfigurationError> {
            let (term, sort) = Self::typed(injector, main_module, program, variable)?;
            if injector.placement(&sort, declared).is_none() {
                return Err(ConfigurationError::ValueSort(Box::new(ValueSortMismatch {
                    variable: variable.into(),
                    declared: declared.clone(),
                    actual: sort,
                })));
            }
            Self::placed(
                injector,
                views,
                main_module,
                token_module,
                term,
                sort,
                variable,
            )
            .map(|value| value.resting_on(program))
        }

        /// The KORE pattern of sort `target` that `program` denotes: typed as [`Self::from_expanded`]
        /// types it, and placed at `target`, which must be at least the sort its typing gives
        /// it, in place of `K`. It is no transport payload: nothing is bound by it.
        pub(super) fn kore_at(
            injector: &SortInjector<'_, '_>,
            views: &DefinitionViews<'_>,
            main_module: &str,
            token_module: &str,
            program: &ExpandedProgram,
            variable: &str,
            target: &KastSort,
        ) -> Result<Pattern, ConfigurationError> {
            let (term, sort) = Self::typed(injector, main_module, program, variable)?;
            let placement = injector.placement(&sort, target).ok_or_else(|| {
                ConfigurationError::ValueSort(Box::new(ValueSortMismatch {
                    variable: variable.into(),
                    declared: target.clone(),
                    actual: sort,
                }))
            })?;
            Ok(
                TermConverter::with_views_and_token_module(views, main_module, token_module)?
                    .convert(&placement.apply(term))?,
            )
        }

        fn typed(
            injector: &SortInjector<'_, '_>,
            main_module: &str,
            program: &ExpandedProgram,
            variable: &str,
        ) -> Result<(Term, KastSort), ConfigurationError> {
            injector.inject_ground(program).map_err(|error| {
                if let SortInjectionError::UnknownLabel(label) = &error
                    && label == LOCATION_LABEL
                    && let Some((sort, place)) = first_located_term(program.term())
                {
                    ConfigurationError::UnlocatableTerm(Box::new(UnlocatableTerm {
                        variable: variable.into(),
                        sort,
                        place,
                        main_module: main_module.into(),
                    }))
                } else if matches!(&error, SortInjectionError::UndeterminedInstance(_)) {
                    ConfigurationError::UndeterminedInstance {
                        variable: variable.into(),
                        error: Box::new(error),
                    }
                } else {
                    ConfigurationError::SortInjection(error)
                }
            })
        }

        fn placed(
            injector: &SortInjector<'_, '_>,
            views: &DefinitionViews<'_>,
            main_module: &str,
            token_module: &str,
            term: Term,
            sort: KastSort,
            variable: &str,
        ) -> Result<Self, ConfigurationError> {
            let placement = injector
                .placement(&sort, &KastSort::builtin(BuiltinSort::K))
                .ok_or_else(|| ConfigurationError::Unplaceable {
                    variable: variable.into(),
                    sort,
                })?;
            let term = placement.apply(term);
            let pattern =
                TermConverter::with_views_and_token_module(views, main_module, token_module)?
                    .convert(&term)?;
            Ok(Self {
                pattern,
                readings: Vec::new(),
            })
        }

        /// A KORE value already of the variable's declared sort `declared`
        /// ([`ConfigurationAssembler::bind_pattern`]), placed at `K` as [`Self::placed`] places
        /// a typed term: from the value's own sort. A value at `K` is injected from its least
        /// sort, as every bound value is ([`Self::placed`] places a typed term from the sort
        /// its typing gives it), so where `pattern` is `inj{T, S}(inner)`, its declared sort `S`
        /// reached from a strict subsort `T`, `inner` is placed from `T` and the outer
        /// injection is not kept: the payload is `inj{T, KItem}(inner)`, the one the same value
        /// bound by hand gives, not `inj{S, KItem}(inj{T, S}(inner))`, which only an injection
        /// normalisation would make equal to it. Any other pattern is placed from `S`.
        pub(super) fn from_pattern_at(
            injector: &SortInjector<'_, '_>,
            pattern: Pattern,
            declared: &KastSort,
            variable: &str,
        ) -> Result<Self, ConfigurationError> {
            let k = KastSort::builtin(BuiltinSort::K);
            if let Some((own, inner)) = Self::injected_from(injector, &pattern, declared)
                && let Some(placement) = injector.placement(&own, &k)
            {
                return Ok(Self {
                    pattern: placement.apply_kore(inner.clone(), &[]),
                    readings: Vec::new(),
                });
            }
            let placement = injector.placement(declared, &k).ok_or_else(|| {
                ConfigurationError::Unplaceable {
                    variable: variable.into(),
                    sort: declared.clone(),
                }
            })?;
            Ok(Self {
                pattern: placement.apply_kore(pattern, &[]),
                readings: Vec::new(),
            })
        }

        /// The sort `T` and the argument of `pattern` where it is `inj{T, S}(inner)` with `S`
        /// the encoding of `declared` and `T` a sort whose encoding is `T` and that is at most
        /// `declared`; `None` for any other pattern.
        fn injected_from<'p>(
            injector: &SortInjector<'_, '_>,
            pattern: &'p Pattern,
            declared: &KastSort,
        ) -> Option<(KastSort, &'p Pattern)> {
            let Pattern::Application { symbol, arguments } = pattern else {
                return None;
            };
            let ([source, target], [inner]) =
                (symbol.sort_parameters.as_slice(), arguments.as_slice())
            else {
                return None;
            };
            if symbol.name != crate::names::WellKnownSymbol::Inj.as_str()
                || *target != crate::kompile::encode_kore_sort(declared)
            {
                return None;
            }
            let own = crate::kast::convert::convert_sort(source).ok()?;
            (crate::kompile::encode_kore_sort(&own) == *source
                && own != *declared
                && injector.placement(&own, declared).is_some())
            .then_some((own, inner))
        }

        pub(super) fn from_string(
            injector: &SortInjector<'_, '_>,
            text: impl Into<KoreString>,
            variable: &str,
        ) -> Result<Self, ConfigurationError> {
            let sort = KastSort::builtin(BuiltinSort::String);
            let placement = injector
                .placement(&sort, &KastSort::builtin(BuiltinSort::K))
                .ok_or_else(|| ConfigurationError::Unplaceable {
                    variable: variable.into(),
                    sort,
                })?;
            Ok(Self {
                pattern: placement.apply_kore(string_domain_value(text), &[]),
                readings: Vec::new(),
            })
        }

        pub(super) fn boxed(&self) -> Pattern {
            kore_application(
                &crate::kompile::encode_kore_label(&crate::kast::Label::new(
                    crate::definition::configuration_value::BOX_LABEL,
                ))
                .name,
                Vec::new(),
                vec![self.pattern.clone()],
            )
        }
    }
}

/// Reject symbolic, matching-logic, semantic-cast, or rule-level KAST constructs (`KVariable`,
/// `KRewrite`, `KAs`, `InjectedKLabel`, `#SemanticCastTo<Sort>`, and all [`InternalLabel`]
/// `KApply` labels including `#Bottom`, `#Top`, `#Or`, `#And`, `#Equals`, `#AG`, `#EmptyK`,
/// `#KSequence`, `#fun2`, `#let`, etc.) in a caller-supplied concrete configuration input term.
/// Checked iteratively for Wasm stack safety.
pub fn validate_concrete_kast_input(term: &Term) -> Result<(), String> {
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node.unannotated() {
            Term::Variable { name, .. } => {
                return Err(format!(
                    "configuration KAST input must be ground (found variable `{name}`)"
                ));
            }
            Term::Rewrite { .. } => {
                return Err(
                    "configuration KAST input must be a concrete term (found rewrite `KRewrite`)"
                        .to_owned(),
                );
            }
            Term::As { .. } => {
                return Err(
                    "configuration KAST input must be a concrete term (found alias pattern `KAs`)"
                        .to_owned(),
                );
            }
            Term::InjectedLabel(label) => {
                return Err(format!(
                    "configuration KAST input does not support injected label `{}`",
                    label.name
                ));
            }
            Term::Apply { label, arguments } => {
                if let Some(internal) = InternalLabel::of(&label.name) {
                    if matches!(internal, InternalLabel::KSequence | InternalLabel::EmptyK) {
                        return Err(format!(
                            "configuration KAST input must be a concrete term (use `KSequence` nodes rather than internal label `{}`)",
                            internal.as_str()
                        ));
                    }
                    return Err(format!(
                        "configuration KAST input must be a concrete term (found internal or matching-logic label `{}`)",
                        internal.as_str()
                    ));
                }
                if matches!(label.generated(), Some(GeneratedLabel::SemanticCast { .. })) {
                    return Err(format!(
                        "configuration KAST input must be a concrete term (found semantic cast label `{}`)",
                        label.name
                    ));
                }
                stack.extend(arguments.iter().rev());
            }
            Term::Sequence(items) => stack.extend(items.iter().rev()),
            Term::Token { .. } | Term::Annotated { .. } => {}
        }
    }
    Ok(())
}

/// Reject sort variables in a concrete KORE sort, checked iteratively for Wasm stack safety.
fn validate_concrete_kore_sort(sort: &Sort) -> Result<(), String> {
    let mut stack = vec![sort];
    while let Some(node) = stack.pop() {
        match node {
            Sort::Variable(name) => {
                return Err(format!(
                    "configuration input lowered to non-concrete sort variable `{name}`"
                ));
            }
            Sort::Application { arguments, .. } => stack.extend(arguments.iter().rev()),
        }
    }
    Ok(())
}

/// Reject variables, sort variables, matching-logic connectives, reachability-modality symbols
/// (`allPathGlobally`, `weakExistsFinally`, `weakAlwaysFinally`), and undeclared compiler-internal
/// symbols (`Lbl'Hash'SemanticCastTo*`, `Lbl'Hash'EmptyK`, `Lbl'Hash'KSequence`) in a lowered
/// concrete KORE configuration pattern, including after macro expansion. Checked iteratively for
/// Wasm stack safety.
pub fn validate_concrete_kore_pattern(pattern: &Pattern) -> Result<(), String> {
    let mut stack = vec![pattern];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::String(_) => {}
            Pattern::DomainValue { sort, .. } => {
                validate_concrete_kore_sort(sort)?;
            }
            Pattern::Application { symbol, arguments }
            | Pattern::AssociativeApplication {
                symbol, arguments, ..
            } => {
                if matches!(
                    symbol.name.as_str(),
                    "allPathGlobally" | "weakExistsFinally" | "weakAlwaysFinally"
                ) {
                    return Err(format!(
                        "configuration input lowered to non-concrete modality symbol `{}`",
                        symbol.name
                    ));
                }
                if matches!(
                    symbol.name.as_str(),
                    "Lbl'Hash'EmptyK" | "Lbl'Hash'KSequence"
                ) || symbol.name.starts_with("Lbl'Hash'SemanticCastTo")
                {
                    return Err(format!(
                        "configuration input lowered to compiler-internal symbol `{}`",
                        symbol.name
                    ));
                }
                for param in &symbol.sort_parameters {
                    validate_concrete_kore_sort(param)?;
                }
                stack.extend(arguments.iter().rev());
            }
            Pattern::Variable(variable) => {
                return Err(format!(
                    "configuration input lowered to non-ground pattern (found variable `{}`)",
                    variable.name
                ));
            }
            Pattern::Top { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\top`".to_owned());
            }
            Pattern::Bottom { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\bottom`".to_owned());
            }
            Pattern::And { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\and`".to_owned());
            }
            Pattern::Or { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\or`".to_owned());
            }
            Pattern::Not { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\not`".to_owned());
            }
            Pattern::Next { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\next`".to_owned());
            }
            Pattern::Implies { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\implies`".to_owned());
            }
            Pattern::Iff { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\iff`".to_owned());
            }
            Pattern::Rewrites { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\rewrites`".to_owned());
            }
            Pattern::Exists { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\exists`".to_owned());
            }
            Pattern::Forall { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\forall`".to_owned());
            }
            Pattern::Mu { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\mu`".to_owned());
            }
            Pattern::Nu { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\nu`".to_owned());
            }
            Pattern::Ceil { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\ceil`".to_owned());
            }
            Pattern::Floor { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\floor`".to_owned());
            }
            Pattern::Equals { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\equals`".to_owned());
            }
            Pattern::In { .. } => {
                return Err("configuration input lowered to matching-logic connective `\\in`".to_owned());
            }
        }
    }
    Ok(())
}

/// Collect every [`ProductionIdentity`] recorded on [`Term::Annotated`] nodes of `term`
/// iteratively (Wasm stack-safe).
fn collect_parsed_productions(term: &Term, out: &mut BTreeSet<ProductionIdentity>) {
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node {
            Term::Annotated { term, metadata } => {
                if let Some(identity) = metadata.production {
                    out.insert(identity);
                }
                stack.push(term);
            }
            Term::Apply { arguments, .. } => stack.extend(arguments.iter().rev()),
            Term::Sequence(items) => stack.extend(items.iter().rev()),
            Term::Rewrite { left, right } => {
                stack.push(right);
                stack.push(left);
            }
            Term::As { pattern, alias } => {
                stack.push(alias);
                stack.push(pattern);
            }
            Term::Token { .. } | Term::Variable { .. } | Term::InjectedLabel(_) => {}
        }
    }
}

/// A program read at a K-declared position prefers one item, using the same
/// instantiation preference as the assembler, so the generated parser's start
/// symbol is KItem and its result is a licensed item embedding.
pub fn program_start_position(declared: &KastSort) -> KastSort {
    configuration_position(declared)
}

/// The module whose grammar reads first each configuration variable of `variables` but `$PGM`
/// that no cell `parser` attribute assigns one and that is no stream variable (`$IO`, `$STDIN`
/// at `String`, read with `STRING-SYNTAX`): the syntax module `syntax_module`, a program's
/// grammar, wherever it has the variable's sort. [`ConfigurationAssembler`] reads every variable
/// with it.
///
/// A variable's text is input, as a program is, and the main module's grammar holds more than a
/// program can write: every token sort of the definition, so its scanner reads `word` as an `Id`
/// wherever it stands, also where a variable of a token sort `Word` means that `Word`. A `K` or
/// `KItem` variable takes any item, which the syntax module reads as it reads `$PGM`. Where the
/// syntax module's grammar does not parse the text, the main module's reads it: it also has the
/// productions only rules may use (a builtin collection's constructors, a production the
/// partition placed in the semantics module), with which a value can be written. A sort the
/// syntax module does not have (a builtin collection's, which K supplies only with a full
/// module) is read with the main module's grammar alone.
///
/// Every tool that reads a configuration variable's text for one definition reads it with this
/// rule, through [`ConfigurationAssembler`], so one text denotes one term in all of them: krun's
/// `-c` and k-rust-fuzz (through `KrunAssembler`), krs-exec and kink. A tool that needs to know
/// which variables a program's grammar reads (krs-exec's read-back of a print) calls it itself.
///
/// # Errors
///
/// Returns [`ConfigurationError::ParserAttribute`] for a malformed cell `parser` attribute.
pub fn variable_reading_modules(
    grammar: &ProgramGrammar,
    syntax_module: &str,
    variables: &BTreeMap<String, KastSort>,
) -> Result<BTreeMap<String, String>, ConfigurationError> {
    let resolved = grammar.resolved();
    let declared = parser_modules(resolved, &grammar.definition().main_module)
        .map_err(ConfigurationError::ParserAttribute)?;
    let program_sorts = resolved
        .module_id(syntax_module)
        .map(|module| {
            resolved
                .sentences(module)
                .into_iter()
                .filter_map(|sentence| {
                    let (Sentence::SyntaxSort { sort, .. } | Sentence::Production { sort, .. }) =
                        sentence
                    else {
                        return None;
                    };
                    Some(sort.name.clone())
                })
                .collect::<BTreeSet<_>>()
        })
        .unwrap_or_default();
    Ok(variables
        .iter()
        .filter(|(name, sort)| {
            name.as_str() != "PGM"
                && !declared.contains_key(name.as_str())
                && !(matches!(name.as_str(), "IO" | "STDIN")
                    && sort.is_builtin(BuiltinSort::String))
                && (sort.is_builtin(BuiltinSort::K)
                    || sort.is_builtin(BuiltinSort::KItem)
                    || program_sorts.contains(&sort.name))
        })
        .map(|(name, _)| (name.clone(), syntax_module.to_owned()))
        .collect())
}

/// KItem is the instantiation preference for an open result read at K; fixed K values retain K.
fn configuration_position(declared: &KastSort) -> KastSort {
    if declared.name == BuiltinSort::K.k_name() {
        KastSort::builtin(BuiltinSort::KItem)
    } else {
        declared.clone()
    }
}

pub fn parser_modules(
    definition: &ResolvedDefinition,
    module: &str,
) -> Result<BTreeMap<String, String>, String> {
    let module = definition
        .module_id(module)
        .ok_or_else(|| format!("definition has no module `{module}`"))?;
    let mut modules = BTreeMap::new();
    for sentence in definition.sentences(module) {
        let Sentence::Production { attributes, .. } = sentence else {
            continue;
        };
        if !attributes.has(AttributeKey::Cell) {
            continue;
        }
        let Some(parser) = attributes.string(AttributeKey::Parser) else {
            continue;
        };
        for entry in parser.split(';') {
            let fields = entry.split(',').map(str::trim).collect::<Vec<_>>();
            let [name, parser_module] = fields.as_slice() else {
                return Err(format!("Invalid value for parser attribute: {parser}"));
            };
            if name.is_empty() || parser_module.is_empty() {
                return Err(format!("Invalid value for parser attribute: {parser}"));
            }
            modules.insert(
                name.strip_prefix('$').unwrap_or(name).to_string(),
                (*parser_module).to_string(),
            );
        }
    }
    Ok(modules)
}

/// Bind each declared `String`-sorted stream variable that is still unbound, `$IO` before
/// `$STDIN`. Buffered stdin is read only for an unbound `$STDIN` when IO is off and the program
/// itself does not consume stdin; otherwise `$STDIN` is the empty string.
pub(crate) fn stream_defaults<E: From<ConfigurationError>>(
    injector: &SortInjector<'_, '_>,
    available: &BTreeMap<String, KastSort>,
    seen: &mut BTreeSet<String>,
    io: bool,
    program_uses_stdin: bool,
    read_buffered_stdin: impl FnOnce() -> Result<Vec<u8>, E>,
) -> Result<Vec<ConfigurationBinding>, E> {
    let mut bindings = Vec::new();
    let mut pending = seen.clone();
    let string_sort = KastSort::builtin(BuiltinSort::String);
    if available.get("IO") == Some(&string_sort) && !seen.contains("IO") {
        bindings.push(ConfigurationBinding {
            name: "$IO".into(),
            value: ConfigurationValue::from_string(injector, if io { "on" } else { "off" }, "$IO")?,
        });
        pending.insert("IO".into());
    }
    if available.get("STDIN") == Some(&string_sort) && !seen.contains("STDIN") {
        let input = if io || program_uses_stdin {
            Vec::new()
        } else {
            read_buffered_stdin()?
        };
        // Console input is bytes, and each is one character, the code point of its value, as
        // `IO.read` reads them.
        bindings.push(ConfigurationBinding {
            name: "$STDIN".into(),
            value: ConfigurationValue::from_string(
                injector,
                input
                    .iter()
                    .map(|byte| char::from(*byte))
                    .collect::<String>(),
                "$STDIN",
            )?,
        });
        pending.insert("STDIN".into());
    }
    *seen = pending;
    Ok(bindings)
}

/// The declared variables other than `$PGM` that `seen` does not bind, each with its `$`, in
/// name order.
pub(crate) fn missing_variables(
    available: &BTreeMap<String, KastSort>,
    seen: &BTreeSet<String>,
) -> Vec<String> {
    available
        .keys()
        .filter(|name| name.as_str() != "PGM" && !seen.contains(*name))
        .map(|name| format!("${name}"))
        .collect()
}

/// Build the `initGeneratedTopCell` application of a configuration map whose entries are the
/// program binding first, when there is one, then `bindings` in their order.
pub(crate) fn top_cell_initializer(
    program: Option<&ConfigurationBinding>,
    bindings: &[ConfigurationBinding],
    key_witness: &super::passes::Injectable,
) -> Pattern {
    let mut entries = program
        .into_iter()
        .chain(bindings)
        .map(|binding| configuration_map_entry(&binding.name, &binding.value, key_witness));
    let arguments = match entries.next() {
        Some(first) => vec![entries.fold(first, |left, right| {
            kore_application(MAP_CONCAT, Vec::new(), vec![left, right])
        })],
        None => Vec::new(),
    };
    kore_application("LblinitGeneratedTopCell", Vec::new(), arguments)
}

fn configuration_map_entry(
    name: &str,
    value: &ConfigurationValue,
    key_witness: &super::passes::Injectable,
) -> Pattern {
    let key = key_witness.clone().apply_kore(
        Pattern::DomainValue {
            sort: kore_sort(BuiltinSort::KConfigVar.kore_name()),
            value: name.into(),
        },
        &[],
    );
    kore_application(MAP_ELEMENT, Vec::new(), vec![key, value.boxed()])
}

pub fn kore_application(
    name: &str,
    sort_parameters: Vec<Sort>,
    arguments: Vec<Pattern>,
) -> Pattern {
    Pattern::Application {
        symbol: Symbol {
            name: name.into(),
            sort_parameters,
        },
        arguments,
    }
}

pub fn kore_sort(name: &str) -> Sort {
    Sort::Application {
        name: name.into(),
        arguments: Vec::new(),
    }
}

fn string_domain_value(value: impl Into<KoreString>) -> Pattern {
    Pattern::DomainValue {
        sort: kore_sort(BuiltinSort::String.kore_name()),
        value: value.into(),
    }
}

#[cfg(test)]
mod tests {
    use crate::kore::printer::Printer;

    use super::*;

    #[test]
    fn program_start_position_prefers_kitem_for_k_and_keeps_other_sorts() {
        assert_eq!(
            program_start_position(&KastSort::builtin(BuiltinSort::K)),
            KastSort::builtin(BuiltinSort::KItem)
        );
        assert_eq!(
            program_start_position(&KastSort::builtin(BuiltinSort::KItem)),
            KastSort::builtin(BuiltinSort::KItem)
        );
        assert_eq!(
            program_start_position(&KastSort::new("Pgm")),
            KastSort::new("Pgm")
        );
    }

    #[test]
    fn top_initializer_combines_program_and_configuration_bindings() {
        let frontend = crate::outer::lower(
            &crate::outer::parse(
                "test.k",
                r#"
module MAIN
  syntax String [hook(STRING.String)]
  syntax KConfigVar [hook(KVAR.KVar)]
  syntax KItem ::= KConfigVar
endmodule
"#,
            )
            .unwrap(),
            "MAIN",
        )
        .unwrap();
        let resolved = ResolvedDefinition::resolve(&frontend).unwrap();
        let injector = SortInjector::new(&resolved, "MAIN").unwrap();
        let key = injector
            .injection_witness(&KastSort::new("KConfigVar"), &KastSort::new("KItem"))
            .unwrap();
        let program = ConfigurationBinding {
            name: "$PGM".into(),
            value: ConfigurationValue::from_string(&injector, "program", "$PGM").unwrap(),
        };
        let bindings = [ConfigurationBinding {
            name: "$ENV".into(),
            value: ConfigurationValue::from_string(&injector, "env", "$ENV").unwrap(),
        }];
        let initial = top_cell_initializer(Some(&program), &bindings, &key);
        let rendered = Printer::compact().print_pattern(&initial);

        assert!(rendered.contains("Lbl'Unds'Map'Unds'"), "{rendered}");
        assert!(rendered.contains("$PGM"), "{rendered}");
        assert!(rendered.contains("$ENV"), "{rendered}");
        assert!(
            rendered.contains("inj{SortString{}, SortKItem{}}"),
            "{rendered}"
        );
    }

    #[test]
    fn top_initializer_without_any_binding_is_nullary() {
        let key = super::super::passes::Injectable::between(
            &KastSort::new("KConfigVar"),
            &KastSort::new("KItem"),
            &crate::definition::PartialOrder::new([(
                KastSort::new("KConfigVar"),
                KastSort::new("KItem"),
            )])
            .unwrap(),
        )
        .unwrap();
        let initial = top_cell_initializer(None, &[], &key);
        assert_eq!(
            Printer::compact().print_pattern(&initial),
            "LblinitGeneratedTopCell{}()"
        );
    }

    /// Reusing one [`ConfigurationAssembler`] (sharing cached [`DefinitionViews`],
    /// [`ProgramExpansion`] macro tables, and `takes_map`) across several programs produces the
    /// exact same KORE patterns and readings as building a fresh assembler per program.
    #[test]
    fn reused_assembler_with_macros_matches_fresh_assembler() {
        let frontend = crate::outer::lower(
            &crate::outer::parse(
                "test.k",
                r#"
module TEST-SYNTAX
  syntax Exp ::= "a" | "b" | "wrap" "(" Exp ")" | "pair" "(" Exp "," Exp ")" [macro]
endmodule

module TEST
  imports TEST-SYNTAX
  syntax KItem ::= Exp
  syntax KConfigVar [hook(KVAR.KVar)]
  syntax KItem ::= KConfigVar
  syntax Map [hook(MAP.Map)]
  syntax Exp ::= pair(Exp, Exp) [macro]
  rule pair(X:Exp, Y:Exp) => wrap(X) [macro]
  syntax GeneratedTopCell ::= initGeneratedTopCell(Map) [initializer, function]
endmodule
"#,
            )
            .unwrap(),
            "TEST",
        )
        .unwrap();
        let grammar = ProgramGrammar::new(&frontend).unwrap();
        let variables = BTreeMap::from([("PGM".to_owned(), KastSort::new("Exp"))]);
        let mut reused = ConfigurationAssembler::new(&grammar, "TEST", "TEST-SYNTAX", &variables);

        let programs = ["a", "b", "pair(a, b)", "pair(wrap(b), a)", "wrap(pair(a, a))"];
        for text in programs {
            reused.program(&KastSort::new("Exp"), text).unwrap();
            let (reused_start, reused_prods) = reused.finish_with_parsed_productions().unwrap();

            let mut fresh =
                ConfigurationAssembler::new(&grammar, "TEST", "TEST-SYNTAX", &variables);
            fresh.program(&KastSort::new("Exp"), text).unwrap();
            let (fresh_start, fresh_prods) = fresh.finish_with_parsed_productions().unwrap();

            assert_eq!(reused_start.pattern, fresh_start.pattern, "program `{text}`");
            assert_eq!(
                reused_start.content_readings, fresh_start.content_readings,
                "program `{text}`"
            );
            assert_eq!(reused_prods, fresh_prods, "program `{text}`");
        }

        // Preserve `Send` on `ProgramExpansion` and `ConfigurationAssembler`.
        fn assert_send<T: Send>() {}
        assert_send::<ProgramExpansion<'_>>();
        assert_send::<ConfigurationAssembler<'_>>();
    }
}
