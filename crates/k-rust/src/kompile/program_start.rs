//! The start of a run of a kompiled KORE text at a program given as KORE: a `definition.kore`
//! written by a kompile for the haskell or llvm backend, whose one configuration variable is
//! `$PGM`, and a `pgm.kore`, a pattern `P` of the sort `S` of `$PGM`'s cast
//! (kk:t439-kompiled-start).
//!
//! The text is read as written. Where a module holds an import after another of its sentences,
//! the text breaks kk:t415-import-order's condition (kore-syntax.md Validity, definition 6b),
//! which `validity()` reports on the same text, and no start is built: the refusal
//! `import-order` names the module. Nothing moves the imports first, which would decide that
//! entry's point without saying so.
//!
//! The start is built in two steps, each an identity of the text's own equations:
//!
//! 1. The application of the top cell's initializer to the map `Init(P)` binding `$PGM`'s key
//!    to `inj{S,KItem}(P)` (kk:t439-kompiled-start [ruling.kore] (2)) is admitted in strict mode
//!    ([`KompiledStart::admit`] with [`ReadingMode::Strict`]): the initializers' equations are
//!    unfolded into the constructor pattern they give, and where they cannot be, the admission
//!    is refused rather than the application kept, so no reading of
//!    kk:t440-hookless-token-dv's point is taken.
//! 2. One equation more is applied, and only where the start's own construction puts it. The
//!    unfolding writes `$PGM`'s value at one position of the right side of the initializer's
//!    equation that looks `$PGM` up (the `<k>` cell's, as the configuration declares
//!    `<k> $PGM:S </k>`). On the path from that right side's root down to the value, each
//!    application the right side itself writes of a symbol the definition states as a
//!    projection is replaced by what the equation's result variable matches in its argument.
//!    The kompiled texts carry no `projection` attribute (c131's haskell text declares each
//!    `project:S` with `function` alone), so the definition states a projection by its
//!    declaration and its one equation together: a function symbol (no plain `anywhere` one),
//!    with no hook, no sort parameter and one argument, whose one equation is `f(X0) = V` under
//!    `\in(X0, L)` with `V` a variable of `L` (form (b) of kk:t231-generated-symbol-definition
//!    (2), as `project:S`'s equation is). Where the argument there is an instance of `L`, that
//!    equation at the instance states the application's value. This turns
//!    `project:S(kseq(inj{S,KItem}(P), dotk))` into `P` (kk:t439-kompiled-start [ruling.kore]
//!    (3)), so `<k>` holds `kseq(inj{S,KItem}(P), dotk)`. Where the argument is no instance of
//!    `L`, the start is refused (`unreduced`, naming the symbol). No other position is reduced:
//!    an application of the same form inside `P`, or in a cell the initializers write without
//!    `$PGM`, stays as written.

use std::{collections::BTreeMap, fmt};

use crate::{
    json_tree::Node,
    k_rust_backend::{
        definition::{BackendDefinition, DefinitionError},
        open_point::ReadingMode,
    },
    kompile::{
        ConfigurationError, ContentReading, KompiledStart, StartRefusal,
        initial_configuration::{
            MAP_ELEMENT, ValueSite, equation_parts, kore_application, kore_sort,
        },
    },
    kore::{
        ast::{Definition, Pattern, Sentence, Sort, VariableKind},
        validity::{Condition, PatternTextError, pattern_from_text},
    },
    names::{BuiltinSort, WellKnownSymbol},
};

/// The configuration variable whose value is the program.
const PGM: &str = "$PGM";

/// The start of a run of a kompiled text at a program ([`program_start`]): a constructor
/// pattern, with the positions whose content rests on a reading of a registry parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgramStart {
    pub pattern: Pattern,
    pub content_readings: Vec<ContentReading>,
}

/// Why [`program_start`] built no start. [`Self::cause`] names each case.
#[derive(Debug)]
pub enum ProgramStartError {
    /// The program text is no KORE pattern.
    ProgramText(PatternTextError),
    /// The module `module` holds the import of `import` after another of its sentences, which
    /// breaks kk:t415-import-order's condition; the text is read as written.
    ImportOrder { module: String, import: String },
    /// The definition does not load at the module named.
    Definition(DefinitionError),
    /// The program is no pattern of the module's signature.
    Program(DefinitionError),
    /// The program is of sort `K`, which is no value a configuration map holds at a key.
    ProgramSort { sort: Sort },
    /// The constructor start cannot be built from the initializers ([`StartRefusal`]).
    Refused(StartRefusal),
    /// Configuration variables, each with its `$`, that an initializer looks up and the program
    /// alone does not bind (kk:t265-config-variable-input).
    Missing { names: Vec<String> },
    /// A projection the `$PGM` initializer's equation applies above `$PGM`'s value
    /// ([`program_start`], step 2) is applied there at an argument that is no instance of the
    /// form its one equation states it at.
    Unreduced { symbol: String },
    /// The whole text answers before the start is built, with this answer's text: "no model" by
    /// a sentence of its own decided false, or the refusal at a sentence not read or a no-junk
    /// hazard (`crate::backend::execution::TextAnswer::presuming_a_model`, [`program_start`]).
    Text(String),
}

impl ProgramStartError {
    /// The case, as one kebab-case word: `program-text`, `import-order`, `definition`,
    /// `program`, `program-sort`, `missing`, `unreduced`, `text`, or the refusal's
    /// ([`refusal_cause`]).
    pub fn cause(&self) -> &'static str {
        match self {
            Self::ProgramText(_) => "program-text",
            Self::ImportOrder { .. } => "import-order",
            Self::Definition(_) => "definition",
            Self::Program(_) => "program",
            Self::ProgramSort { .. } => "program-sort",
            Self::Refused(refusal) => refusal_cause(refusal),
            Self::Missing { .. } => "missing",
            Self::Unreduced { .. } => "unreduced",
            Self::Text(_) => "text",
        }
    }

    /// The error as a JSON object: `cause` ([`Self::cause`]), `message` (its display), and the
    /// case's fields: `symbol` for a refusal or a reduction naming one, `named` and `applied`
    /// for `other-top-cell-initializer`, `equations` for `initializer-equations`, `names` for
    /// `missing`, `sort` (KORE text) for `program-sort`, `entry`, `module` and `import` for
    /// `import-order`.
    pub fn node(&self) -> Node {
        let text = |value: &str| Node::String(value.to_owned());
        let mut members = vec![
            ("cause".to_owned(), text(self.cause())),
            ("message".to_owned(), Node::String(self.to_string())),
        ];
        let fields: Vec<(&str, Node)> = match self {
            Self::ProgramText(_) | Self::Definition(_) | Self::Program(_) | Self::Text(_) => {
                Vec::new()
            }
            Self::ImportOrder { module, import } => vec![
                ("entry", text(import_order_entry())),
                ("module", text(module)),
                ("import", text(import)),
            ],
            Self::ProgramSort { sort } => vec![("sort", Node::String(sort.to_string()))],
            Self::Missing { names } => vec![(
                "names",
                Node::Array(names.iter().map(|name| text(name)).collect()),
            )],
            Self::Unreduced { symbol } => vec![("symbol", text(symbol))],
            Self::Refused(refusal) => match refusal {
                StartRefusal::NoTopCellInitializer | StartRefusal::NotAnInitializerApplication => {
                    Vec::new()
                }
                StartRefusal::OtherTopCellInitializer { named, applied } => {
                    vec![("named", text(named)), ("applied", text(applied))]
                }
                StartRefusal::InitializerEquations { symbol, equations } => vec![
                    ("symbol", text(symbol)),
                    ("equations", Node::Number(equations.to_string())),
                ],
                StartRefusal::InitializerCondition { symbol }
                | StartRefusal::RecursiveInitializer { symbol }
                | StartRefusal::MapPassedWhole { symbol }
                | StartRefusal::LookupKey { symbol }
                | StartRefusal::MapUnderConnective { symbol }
                | StartRefusal::SortParameters { symbol }
                | StartRefusal::InitializerReading { symbol } => vec![("symbol", text(symbol))],
            },
        };
        members.extend(
            fields
                .into_iter()
                .map(|(name, value)| (name.to_owned(), value)),
        );
        Node::Object(members)
    }
}

/// The registry entry whose condition an import after another sentence breaks.
fn import_order_entry() -> &'static str {
    Condition::ImportAfterDeclaration.entry()
}

/// The kebab-case name of a refusal's variant: `no-top-cell-initializer`,
/// `other-top-cell-initializer`, `not-an-initializer-application`, `initializer-equations`,
/// `initializer-condition`, `recursive-initializer`, `map-passed-whole`, `lookup-key`,
/// `map-under-connective`, `sort-parameters` or `initializer-reading`.
pub fn refusal_cause(refusal: &StartRefusal) -> &'static str {
    match refusal {
        StartRefusal::NoTopCellInitializer => "no-top-cell-initializer",
        StartRefusal::OtherTopCellInitializer { .. } => "other-top-cell-initializer",
        StartRefusal::NotAnInitializerApplication => "not-an-initializer-application",
        StartRefusal::InitializerEquations { .. } => "initializer-equations",
        StartRefusal::InitializerCondition { .. } => "initializer-condition",
        StartRefusal::RecursiveInitializer { .. } => "recursive-initializer",
        StartRefusal::MapPassedWhole { .. } => "map-passed-whole",
        StartRefusal::LookupKey { .. } => "lookup-key",
        StartRefusal::MapUnderConnective { .. } => "map-under-connective",
        StartRefusal::SortParameters { .. } => "sort-parameters",
        StartRefusal::InitializerReading { .. } => "initializer-reading",
    }
}

impl fmt::Display for ProgramStartError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProgramText(error) => write!(f, "the program is no KORE pattern: {error}"),
            Self::ImportOrder { module, import } => write!(
                f,
                "module {module} imports {import} after another of its sentences, which breaks \
                 {}; the text is read as written",
                import_order_entry()
            ),
            Self::Definition(error) => write!(f, "the definition does not load: {error}"),
            Self::Program(error) => {
                write!(f, "the program is no pattern of the definition: {error}")
            }
            Self::ProgramSort { sort } => write!(
                f,
                "the program is of sort {sort}, which a configuration map holds at no key"
            ),
            Self::Refused(refusal) => write!(
                f,
                "the start cannot be built from the initializers: {refusal}"
            ),
            Self::Missing { names } => write!(
                f,
                "the initializers look up configuration variable{} {}, which the program does \
                 not bind",
                if names.len() == 1 { "" } else { "s" },
                names.join(", ")
            ),
            Self::Unreduced { symbol } => write!(
                f,
                "the $PGM initializer applies the projection `{symbol}` at an argument that is \
                 no instance of the form its one equation states it at"
            ),
            Self::Text(answer) => write!(
                f,
                "the text answers before the start is built, so the initializers' equations are \
                 not unfolded over it: {answer}"
            ),
        }
    }
}

impl std::error::Error for ProgramStartError {}

/// The start of a run of `definition`, loaded at `module`, at the program `program`, a KORE
/// pattern text: the module's documentation states how it is built.
///
/// # Errors
///
/// [`ProgramStartError`]: the program text does not read, a module of the definition holds an
/// import after another sentence, the definition does not load at `module`, the program does not
/// verify against it or is of sort `K`, the admission is refused or misses a variable, or a
/// projection above `$PGM`'s value stays applied.
pub fn program_start(
    definition: &Definition,
    module: &str,
    program: &str,
) -> Result<ProgramStart, ProgramStartError> {
    let program = pattern_from_text(program).map_err(ProgramStartError::ProgramText)?;
    if let Some(error) = import_after_sentence(definition) {
        return Err(error);
    }
    let loaded = BackendDefinition::internalize(definition, module)
        .map_err(ProgramStartError::Definition)?;
    // The start is the initializers' equations unfolded, a simplification over the theory: a
    // step an equation states stays a consequence where more sentences hold, but one taken
    // because no sentence is read that says otherwise is not, and the unfolding does not say
    // which it took. So the whole text answers first, in default mode, naming no reading, and a
    // sentence not read or a no-junk hazard refuses the start (k-rust-a8's ruling (B) of
    // 2026-12-05, lane FACADEWATCH, the minimal form; the theory's no model resting on a
    // reading, `crate::direct_answer::theory_no_model`, is not read here, the run that takes
    // the start reads it).
    crate::backend::execution::TextAnswer::of(crate::whole_text::read_sentences(
        definition, module, &loaded,
    ))
    .in_mode(
        ReadingMode::Default,
        &crate::k_rust_backend::open_point::NamedReadings::default(),
    )
    .presuming_a_model()
    .map_err(|answer| ProgramStartError::Text(answer.to_string()))?;
    program_start_of(&loaded, program)
}

/// The first import, in the text's order, that follows another sentence of its module.
fn import_after_sentence(definition: &Definition) -> Option<ProgramStartError> {
    definition.modules.iter().find_map(|module| {
        let first_other = module
            .sentences
            .iter()
            .position(|sentence| !matches!(sentence, Sentence::Import { .. }))?;
        module.sentences[first_other..].iter().find_map(|sentence| {
            let Sentence::Import { module: import, .. } = sentence else {
                return None;
            };
            Some(ProgramStartError::ImportOrder {
                module: module.name.clone(),
                import: import.clone(),
            })
        })
    })
}

/// [`program_start`] at a loaded definition and a read program.
fn program_start_of(
    definition: &BackendDefinition,
    program: Pattern,
) -> Result<ProgramStart, ProgramStartError> {
    let sort = definition
        .standalone_pattern_sort(&program, &[])
        .map_err(ProgramStartError::Program)?;
    let item = kore_sort(BuiltinSort::KItem.kore_name());
    if sort == kore_sort(BuiltinSort::K.kore_name()) {
        return Err(ProgramStartError::ProgramSort { sort });
    }
    let value = if sort == item {
        program
    } else {
        kore_application(
            WellKnownSymbol::Inj.as_str(),
            vec![sort, item.clone()],
            vec![program],
        )
    };
    let config_var = kore_sort(BuiltinSort::KConfigVar.kore_name());
    let key = kore_application(
        WellKnownSymbol::Inj.as_str(),
        vec![config_var.clone(), item],
        vec![Pattern::DomainValue {
            sort: config_var,
            value: PGM.into(),
        }],
    );
    // The application of the symbol the definition attribute names; where it names none, the
    // generated top cell's initializer, which the admission refuses for that cause.
    let initializer = definition.top_cell_initializer().map_or_else(
        || {
            crate::kompile::encode_kore_label(&crate::kast::Label::new(
                crate::kast::GeneratedCell::Top.initializer(),
            ))
            .name
        },
        str::to_owned,
    );
    let application = KompiledStart {
        pattern: kore_application(
            &initializer,
            Vec::new(),
            vec![kore_application(MAP_ELEMENT, Vec::new(), vec![key, value])],
        ),
        content_readings: Vec::new(),
    };
    let (admitted, sites) = application
        .admit_with_sites(definition, ReadingMode::Strict)
        .map_err(admission_error)?;
    let mut pattern = admitted.pattern;
    Projections::new(definition).reduce(&mut pattern, &sites)?;
    Ok(ProgramStart {
        pattern,
        content_readings: admitted.content_readings,
    })
}

/// The cause of a strict admission's failure, which is a refusal or missing variables
/// ([`KompiledStart::admit`]).
fn admission_error(error: ConfigurationError) -> ProgramStartError {
    if let ConfigurationError::StartUnsupported(refusal) = error {
        return ProgramStartError::Refused(refusal);
    }
    if let ConfigurationError::Missing { names } = error {
        return ProgramStartError::Missing { names };
    }
    unreachable!("an admission fails only with a refusal or missing variables: {error}")
}

/// The equation of a symbol that states it only at instances of its argument's form:
/// `f(X0) = V` under the premise `\in(X0, L)` (beside `\top` conjuncts), `V` a variable of `L`.
struct Projection<'d> {
    form: &'d Pattern,
    result: &'d str,
}

/// The reduction of the projections above `$PGM`'s value ([`program_start`], step 2).
struct Projections<'d> {
    definition: &'d BackendDefinition,
    /// Each symbol met, with its projection equation where the definition states one.
    known: BTreeMap<String, Option<Projection<'d>>>,
}

impl<'d> Projections<'d> {
    fn new(definition: &'d BackendDefinition) -> Self {
        Self {
            definition,
            known: BTreeMap::new(),
        }
    }

    /// `start` with each projection application on the path from the root of the right side
    /// that writes a `$PGM` value down to that value replaced by what its result variable
    /// matches in its argument, innermost first. A deeper position is reduced before every
    /// shallower one, and a reduction changes only what lies below its position, so each
    /// position is read where the admission wrote it.
    fn reduce(
        &mut self,
        start: &mut Pattern,
        sites: &[ValueSite],
    ) -> Result<(), ProgramStartError> {
        let mut positions: Vec<&[u32]> = sites
            .iter()
            .filter(|site| site.name == PGM)
            .flat_map(|site| (site.written..site.path.len()).map(|end| &site.path[..end]))
            .collect();
        positions.sort_by(|left, right| right.len().cmp(&left.len()).then(left.cmp(right)));
        positions.dedup();
        for position in positions {
            let at = subpattern(start, position).expect("the admission wrote this position");
            let Pattern::Application { symbol, arguments } = &*at else {
                continue;
            };
            let [argument] = arguments.as_slice() else {
                continue;
            };
            if !symbol.sort_parameters.is_empty() {
                continue;
            }
            let Some(projection) = self.projection(&symbol.name) else {
                continue;
            };
            let mut bound = BTreeMap::new();
            if !instance_of(projection.form, argument, &mut bound) {
                return Err(ProgramStartError::Unreduced {
                    symbol: symbol.name.clone(),
                });
            }
            let value = bound
                .get(projection.result)
                .map(|value| (*value).clone())
                .expect("the result variable occurs in the form");
            *at = value;
        }
        Ok(())
    }

    /// The projection equation of the symbol `name`, where the definition states it a
    /// projection ([`projection_equation`]).
    fn projection(&mut self, name: &str) -> Option<&Projection<'d>> {
        let definition = self.definition;
        self.known
            .entry(name.to_owned())
            .or_insert_with(|| projection_equation(definition, name))
            .as_ref()
    }
}

/// The subpattern of `pattern` at the argument indices `path`.
fn subpattern<'p>(pattern: &'p mut Pattern, path: &[u32]) -> Option<&'p mut Pattern> {
    path.iter().try_fold(pattern, |pattern, index| {
        let Pattern::Application { arguments, .. } = pattern else {
            return None;
        };
        arguments.get_mut(usize::try_from(*index).ok()?)
    })
}

/// The one equation of `name`, where the definition states it a projection: a function symbol
/// (computed and not plain, so no `anywhere` symbol without `function`), with no hook, no sort
/// parameter and one argument, whose one equation is of the form [`Projection`] names.
fn projection_equation<'d>(
    definition: &'d BackendDefinition,
    name: &str,
) -> Option<Projection<'d>> {
    let declared = definition.symbols().get(name)?;
    if declared.attributes.hook.is_some()
        || !declared.attributes.is_computed()
        || declared.attributes.is_plain()
        || !declared.sort_variables.is_empty()
        || declared.argument_sorts.len() != 1
    {
        return None;
    }
    let mut equations = definition
        .axioms()
        .iter()
        .filter_map(|axiom| equation_parts(&axiom.pattern))
        .filter(|(head, ..)| head.name == name);
    let (_, arguments, premise, right) = equations.next()?;
    if equations.next().is_some() {
        return None;
    }
    let [Pattern::Variable(argument)] = arguments else {
        return None;
    };
    let mut forms = Vec::new();
    if !premise_forms(premise, &argument.name, &mut forms) {
        return None;
    }
    let [form] = *forms.as_slice() else {
        return None;
    };
    let result = if let Pattern::And { arguments, .. } = right
        && let [value, Pattern::Top { .. }] = arguments.as_slice()
    {
        value
    } else {
        right
    };
    let Pattern::Variable(result) = result else {
        return None;
    };
    (result.kind == VariableKind::Element
        && form
            .free_variables()
            .iter()
            .any(|variable| variable.name == result.name))
    .then_some(Projection {
        form,
        result: &result.name,
    })
}

/// Whether `premise` is a conjunction of `\top` and of `\in(X, L)` with `X` the variable
/// `argument`, each `L` of which it pushes onto `forms`.
fn premise_forms<'p>(premise: &'p Pattern, argument: &str, forms: &mut Vec<&'p Pattern>) -> bool {
    if let Pattern::Top { .. } = premise {
        return true;
    }
    if let Pattern::And { arguments, .. } = premise {
        return arguments
            .iter()
            .all(|conjunct| premise_forms(conjunct, argument, forms));
    }
    if let Pattern::In { left, right, .. } = premise
        && let Pattern::Variable(variable) = &**left
        && variable.name == argument
    {
        forms.push(right);
        return true;
    }
    false
}

/// Whether `subject` is `form` with each of its element variables replaced by one pattern,
/// written alike, recording each in `bound`. A variable stands at a position whose sort the
/// enclosing application's declaration fixes (sort parameters are compared as written), so the
/// pattern it is bound to is of its sort. Set variables, binders and every other connective
/// are compared as written.
fn instance_of<'f, 's>(
    form: &'f Pattern,
    subject: &'s Pattern,
    bound: &mut BTreeMap<&'f str, &'s Pattern>,
) -> bool {
    let mut pending = vec![(form, subject)];
    while let Some((form, subject)) = pending.pop() {
        if let Pattern::Variable(variable) = form
            && variable.kind == VariableKind::Element
        {
            if let Some(earlier) = bound.get(variable.name.as_str()) {
                if *earlier != subject {
                    return false;
                }
            } else {
                bound.insert(&variable.name, subject);
            }
        } else if let (
            Pattern::Application {
                symbol: form_symbol,
                arguments: form_arguments,
            },
            Pattern::Application { symbol, arguments },
        ) = (form, subject)
        {
            if form_symbol != symbol || form_arguments.len() != arguments.len() {
                return false;
            }
            pending.extend(form_arguments.iter().zip(arguments));
        } else if form != subject {
            return false;
        }
    }
    true
}
