//! The start of a run of a kompiled KORE text at a program given as KORE: a `definition.kore`
//! written by a kompile for the haskell or llvm backend, whose one configuration variable is
//! `$PGM`, and a `pgm.kore`, a pattern `P` of the sort `S` of `$PGM`'s cast
//! (kk:t439-kompiled-start).
//!
//! The start is built in two steps, each an identity of the text's own equations:
//!
//! 1. The application of the top cell's initializer to the map `Init(P)` binding `$PGM`'s key
//!    to `inj{S,KItem}(P)` (kk:t439-kompiled-start [ruling.kore] (2)) is admitted in strict mode
//!    ([`KompiledStart::admit`] with [`ReadingMode::Strict`]): the initializers' equations are
//!    unfolded into the constructor pattern they give, and where they cannot be, the admission
//!    is refused rather than the application kept, so no reading of
//!    kk:t440-hookless-token-dv's point is taken.
//! 2. Every application the unfolding leaves of a symbol whose one equation states it only as a
//!    variable of the argument's form, `f(X0) = V` under `\in(X0, L)` with `V` a variable of `L`
//!    (form (b) of kk:t231-generated-symbol-definition (2), as `project:S`'s equation is), is
//!    replaced by what that variable matches in the argument, where the argument is an instance
//!    of `L`: the equation at that instance states the application's value. This turns
//!    `project:S(kseq(inj{S,KItem}(P), dotk))` into `P` (kk:t439-kompiled-start [ruling.kore]
//!    (3)), so `<k>` holds `kseq(inj{S,KItem}(P), dotk)`.

use std::{collections::BTreeMap, fmt};

use crate::{
    json_tree::Node,
    k_rust_backend::{
        definition::{BackendDefinition, DefinitionError},
        open_point::ReadingMode,
    },
    kompile::{
        ConfigurationError, ContentReading, KompiledStart, StartRefusal,
        initial_configuration::{MAP_ELEMENT, equation_parts, kore_application, kore_sort},
    },
    kore::{
        ast::{Definition, Pattern, Sentence, Sort, Symbol, VariableKind},
        validity::{PatternTextError, pattern_from_text},
    },
    names::{BuiltinSort, WellKnownSymbol},
};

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
    /// An application of `symbol`, whose one equation states it only at instances of its
    /// argument's form, stays in the start at an argument that is no instance of that form.
    Unreduced { symbol: String },
}

impl ProgramStartError {
    /// The case, as one kebab-case word: `program-text`, `definition`, `program`,
    /// `program-sort`, `missing`, `unreduced`, or the refusal's ([`refusal_cause`]).
    pub fn cause(&self) -> &'static str {
        match self {
            Self::ProgramText(_) => "program-text",
            Self::Definition(_) => "definition",
            Self::Program(_) => "program",
            Self::ProgramSort { .. } => "program-sort",
            Self::Refused(refusal) => refusal_cause(refusal),
            Self::Missing { .. } => "missing",
            Self::Unreduced { .. } => "unreduced",
        }
    }

    /// The error as a JSON object: `cause` ([`Self::cause`]), `message` (its display), and the
    /// case's fields: `symbol` for a refusal or a reduction naming one, `named` and `applied`
    /// for `other-top-cell-initializer`, `equations` for `initializer-equations`, `names` for
    /// `missing`, `sort` (KORE text) for `program-sort`.
    pub fn node(&self) -> Node {
        let text = |value: &str| Node::String(value.to_owned());
        let mut members = vec![
            ("cause".to_owned(), text(self.cause())),
            ("message".to_owned(), Node::String(self.to_string())),
        ];
        let fields: Vec<(&str, Node)> = match self {
            Self::ProgramText(_) | Self::Definition(_) | Self::Program(_) => Vec::new(),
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
                | StartRefusal::SortParameters { symbol } => vec![("symbol", text(symbol))],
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

/// The kebab-case name of a refusal's variant: `no-top-cell-initializer`,
/// `other-top-cell-initializer`, `not-an-initializer-application`, `initializer-equations`,
/// `initializer-condition`, `recursive-initializer`, `map-passed-whole`, `lookup-key`,
/// `map-under-connective` or `sort-parameters`.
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
    }
}

impl fmt::Display for ProgramStartError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ProgramText(error) => write!(f, "the program is no KORE pattern: {error}"),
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
                "the start applies `{symbol}` at an argument that is no instance of the form its \
                 one equation states it at"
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
/// [`ProgramStartError`]: the program text does not read, the definition does not load at
/// `module`, the program does not verify against it or is of sort `K`, the admission is refused
/// or misses a variable, or a projection stays applied.
pub fn program_start(
    definition: &Definition,
    module: &str,
    program: &str,
) -> Result<ProgramStart, ProgramStartError> {
    let program = pattern_from_text(program).map_err(ProgramStartError::ProgramText)?;
    let definition = BackendDefinition::internalize(&imports_first(definition), module)
        .map_err(ProgramStartError::Definition)?;
    program_start_of(&definition, program)
}

/// `definition` with each module's imports moved before its other sentences, each part in its
/// written order. A module's non-import sentences are a set (kore-syntax.md:321), and validity
/// puts every import before them (kk:t415-import-order), so a text written in a canonical
/// form, which orders a module's sentences as a multiset and leaves out where its imports stand
/// (`kore::canonical`), is read as the one valid text of the same sentences. Modules keep their
/// order, so every import still names an earlier module where the written text does.
fn imports_first(definition: &Definition) -> Definition {
    let mut definition = definition.clone();
    for module in &mut definition.modules {
        let (mut imports, others): (Vec<_>, Vec<_>) = std::mem::take(&mut module.sentences)
            .into_iter()
            .partition(|sentence| matches!(sentence, Sentence::Import { .. }));
        imports.extend(others);
        module.sentences = imports;
    }
    definition
}

/// [`program_start`] at a loaded definition and a read program.
///
/// # Errors
///
/// As [`program_start`], but for the text and the load.
pub fn program_start_of(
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
            value: "$PGM".into(),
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
    let admitted = application
        .admit(definition, ReadingMode::Strict)
        .map_err(admission_error)?;
    let pattern = Projections::new(definition).reduce(&admitted.pattern)?;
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

/// The reduction of a start's projections ([`program_start`], step 2).
struct Projections<'d> {
    definition: &'d BackendDefinition,
    /// Each symbol met, with its projection equation where it has one.
    known: BTreeMap<String, Option<Projection<'d>>>,
}

/// A step of [`Projections::reduce`]'s post-order walk.
enum Step<'p> {
    Enter(&'p Pattern),
    Leave(&'p Symbol, usize),
}

impl<'d> Projections<'d> {
    fn new(definition: &'d BackendDefinition) -> Self {
        Self {
            definition,
            known: BTreeMap::new(),
        }
    }

    /// `start` with every projection applied to an instance of its form replaced by what its
    /// result variable matches there, innermost first, walked without recursion: the program
    /// inside it is as deep as the caller's text.
    fn reduce(&mut self, start: &Pattern) -> Result<Pattern, ProgramStartError> {
        let mut steps = vec![Step::Enter(start)];
        let mut built: Vec<Pattern> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Enter(Pattern::Application { symbol, arguments }) => {
                    steps.push(Step::Leave(symbol, arguments.len()));
                    steps.extend(arguments.iter().rev().map(Step::Enter));
                }
                Step::Enter(pattern) => built.push(pattern.clone()),
                Step::Leave(symbol, arity) => {
                    let arguments = built.split_off(built.len() - arity);
                    let reduced = self.reduce_application(symbol, arguments)?;
                    built.push(reduced);
                }
            }
        }
        Ok(built.pop().expect("the walk builds the start"))
    }

    fn reduce_application(
        &mut self,
        symbol: &Symbol,
        arguments: Vec<Pattern>,
    ) -> Result<Pattern, ProgramStartError> {
        if arguments.len() == 1
            && let Some(projection) = self.projection(symbol)
        {
            let mut bound = BTreeMap::new();
            if !instance_of(projection.form, &arguments[0], &mut bound) {
                return Err(ProgramStartError::Unreduced {
                    symbol: symbol.name.clone(),
                });
            }
            let value = bound
                .get(projection.result)
                .map(|value| (*value).clone())
                .expect("the result variable occurs in the form");
            return Ok(value);
        }
        Ok(Pattern::Application {
            symbol: symbol.clone(),
            arguments,
        })
    }

    /// The projection equation of `symbol`: a function symbol with no hook and no sort
    /// parameter whose one equation is of that form.
    fn projection(&mut self, symbol: &Symbol) -> Option<&Projection<'d>> {
        if !symbol.sort_parameters.is_empty() {
            return None;
        }
        let definition = self.definition;
        self.known
            .entry(symbol.name.clone())
            .or_insert_with(|| projection_equation(definition, &symbol.name))
            .as_ref()
    }
}

fn projection_equation<'d>(
    definition: &'d BackendDefinition,
    name: &str,
) -> Option<Projection<'d>> {
    let declared = definition.symbols().get(name)?;
    if declared.attributes.hook.is_some() || declared.argument_sorts.len() != 1 {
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
