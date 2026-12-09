//! Whether a KORE text is inside the boundary where kore.k owes values (k-rust-a8's decision of
//! 2026-12-09), as far as this checker reads it (slices 1 and 2).
//!
//! The decided boundary: kore.k owes values on a text when every fact a ground step relies on is
//! either written as a sentence or stated by an attribute under its decided default, the
//! attributes agree with the written sentences, no two written sentences contradict unless a
//! registered repair resolves the conflict, and the start is ground. [`kompile_boundary`]
//! judges the text's part reached from one main module, by its imports, and gives one of three
//! verdicts ([`Verdict`]):
//!
//! - [`Verdict::Inside`]: every clause the checker checks holds, and every axiom of the scope is
//!   one it reads. This is not yet the boundary's inside: the facts the checker does not check
//!   (below) give no reason when no axiom states them;
//! - [`Verdict::Outside`]: a clause of the boundary fails, each failure a [`Reason`] whose
//!   [`Clause`] is an Outside clause;
//! - [`Verdict::Unjudged`]: no clause is seen to fail, but the scope holds an axiom of a form the
//!   checker does not read yet, or a fact whose reading is not settled here. That is a limit of
//!   the checker, never a verdict on the text: it is not outside.
//!
//! The start is no part of a KORE definition (a compiler's output carries none), so the ground
//! start clause is the caller's.
//!
//! What the checker reads, each sentence of the scope once:
//!
//! - repairs ([`Repair`]): a sentence [`errata::matching_in`] names (t35, t100, t446) is set
//!   aside: it states nothing and contradicts nothing. So is the named pattern of t493 at
//!   same-head anywhere equations (below);
//! - claims: an axiom carrying `simplification{}()` is a claim, no sentence of the theory
//!   (kk:t217-simp-ens), and is passed;
//! - facts: an axiom [`stated_fact`] reads states one value, apart or one way; F3 written at a
//!   sort-parametric symbol states one way at every instance ([`parametric_one_way`]); a no-junk
//!   axiom (an `\or` of generators, below) states its sort's generators;
//! - rules: an axiom holding `\rewrites` at its top, and an equation, an axiom whose spine (the
//!   operands of `\and`, the right side of `\implies`) holds an `\equals` whose left operand is
//!   an application of a function symbol, one marked `function{}()` or declared
//!   `hooked-symbol` (or of a symbol marked `constructor{}()`, below);
//! - anywhere equations, whose left side an anywhere symbol heads: each evaluates its head as a
//!   function's equation does, so the symbol is evaluated, not constructor-like. Where both
//!   sides of one are headed by the same anywhere symbol, `injective{}()` on it states nothing
//!   (k-rust-a8, 2026-12-09, "fixed attribute meanings", after Q21): that equation is listed as
//!   the repair [`Repair::SameHeadAnywhereInjective`]. The other anywhere equations keep the
//!   symbol's injectivity, with which they do not conflict;
//! - overload axioms, `symbol-overload{}(f(), g())` on the overload equation kompile writes for
//!   `f` and `g`: a written fact. Q21(a) found the written facts beside the 89 real overload
//!   equations that cross sorts through `inj` to have a model, and nothing contradicts one
//!   unless `f` and `g` are stated apart: then it is the contradiction
//!   [`OVERLOAD_VS_NO_CONFUSION`] (Outside). An overload axiom of another pattern is unread.
//!
//! Every other axiom of the scope is unread ([`Clause::UnreadAxiom`]), among them the equations
//! headed by a symbol marked neither function nor constructor (`unmarked-equation`: whether the
//! text evaluates the symbol or equates two of its constructor terms is not read here) and a
//! sentence at a named silence.
//!
//! The facts a ground step relies on, for each constructor-like symbol of the scope: a symbol
//! declared `symbol` with no `function{}()`, `sortInjection{}()`, `hook`, `macro`, `macro-rec`,
//! `alias` or `alias-rec` attribute, heading no anywhere equation, and not left unmarked at a
//! hooked sort. An anywhere symbol heading no anywhere equation (an overload's left side, say)
//! is constructor-like, with no constructor mark. Its application is matched against the
//! subject's, so a step relies on
//!
//! - its one value: a written F1 sentence (kk:t400-ctor-functional, one-value: the written
//!   sentence holds), or `functional{}()` (kk:t397-functional-attribute-alone, functional-axiom);
//! - its one way, where it takes arguments: a written F3 sentence (also at a sort-parametric
//!   symbol), `constructor{}()` (kk:t396-ctor-attribute-alone: no confusion with itself), or
//!   `injective{}()` (kk:t493-injective-attribute-alone);
//! - its being apart from each other constructor-like symbol of its result sort: a written F2
//!   sentence, or `constructor{}()` on both (t396: no confusion with the sort's other symbols
//!   that carry the attribute). A pair an overload axiom links is not required apart.
//!
//! A fact neither written nor stated is [`Clause::UnstatedFact`] (Outside), unless an unread
//! axiom of the scope applies the symbol: that axiom may state the fact in a form the checker
//! does not read, so the fact is [`Clause::FactInUnreadAxiom`] (Unjudged) instead.
//!
//! No junk. A no-junk axiom `\or{S}(…)` lists the generators of `S` (its constructors, the
//! injections of its subsorts, and any other symbol of `S` it applies) and states that every
//! element of `S` is built by one of them; `constructor{}()` states the same with the sort's
//! marked symbols as generators (t396). Whether a ground step relies on a sort's no junk is not
//! a property of the text alone. A ground step from a constructor term matches it against rule
//! and equation left sides: one value, one way and apartness decide that match, and no junk
//! adds nothing, since the subject is already a generator's application. No junk is relied on
//! where the subject holds an application no generator heads (a function's that no equation
//! evaluates, an anywhere symbol's that its equation leaves) and the step's outcome depends on
//! which generator's element it is: that is a property of the start and the run. So the checker
//! does not decide it statically: a sort with a constructor-like symbol whose no junk is neither
//! written nor stated by the mark on every such symbol is [`Clause::NoJunkUnstated`]
//! (Unjudged), never Outside. Likewise a written no-junk axiom that omits a symbol marked
//! `constructor{}()` of its sort ([`Clause::NoJunkOmitsConstructor`], Unjudged): the attribute
//! and the sentence disagree only if the omitted symbol's elements cannot be among the listed
//! generators', which turns on injections and inhabited sorts not read here. A `\top` disjunct
//! makes the axiom state nothing; the sort is then read as having no written no junk.
//!
//! A constructor carrying `unit{}(e())` and no other law is the symbol kk:t100-ctor-unit's
//! repair is about: K's text states its unit law, which makes its no-confusion false, so no step
//! relies on it (the repair withholds both t396's and t493's facts there), and only its one
//! value is required. A constructor-like symbol carrying `assoc`, `comm` or `idem` is equated by
//! a law kk:t406-ctor-algebraic-attribute adds, which the checker does not read
//! ([`Clause::LawOnConstructor`], Unjudged).
//!
//! A symbol marked `constructor{}()` that heads an operand of an equation of the theory (an
//! `\equals` on an axiom's spine, neither operand headed by a function or an evaluated anywhere
//! symbol), is equated with another pattern while its attribute states its no confusion: the
//! attribute disagrees with the written sentence ([`Clause::EquatedConstructor`], Outside). This
//! is the site [`super::form_rewrites::kompile_shape`] refuses (its `refuse_equated`).
//!
//! Not checked, and so not reported where no axiom states them: the injection facts (the
//! subsort relation, injectivity of `inj`, an `inj` image apart from a constructor's), and any
//! fact a step relies on of an evaluated symbol, a function or an anywhere symbol heading its
//! equations (t464's `total{}()` is not consulted). Inside is therefore an upper bound of the
//! boundary's inside.

use std::collections::{BTreeMap, BTreeSet};

use super::ast::VariableKind;
use super::ast::{Attributes, Definition, Module, Pattern, Sentence, Sort};
use super::errata::{Declarations, Erratum, matching_in};
use super::form_rewrites::{OVERLOAD_VS_NO_CONFUSION, equated_sites, overload_equation_declared};
use super::query::{applied_symbols, attribute, sentence_attributes};
use super::stated_facts::{
    StatedFacts, parametric_one_way, passed_silence, stated_fact, stated_facts_of,
};

/// The verdict on a text's scope ([`kompile_boundary`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Every clause the checker reads holds, and it reads every axiom of the scope. The facts it
    /// does not check (injections, evaluated symbols' facts) give no reason where nothing states
    /// them, so this is an upper bound of the boundary's inside.
    Inside,
    /// A clause of the decided boundary fails: each reason's clause is an Outside one
    /// ([`Clause::is_outside`]).
    Outside(Vec<Reason>),
    /// No clause is seen to fail, and the checker does not read all of the scope: each reason's
    /// clause is an Unjudged one. A limit of the checker, not a verdict on the text.
    Unjudged(Vec<Reason>),
}

impl Verdict {
    /// `inside`, `outside` or `unjudged`.
    #[must_use]
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Inside => "inside",
            Self::Outside(_) => "outside",
            Self::Unjudged(_) => "unjudged",
        }
    }
}

/// One fact a ground step relies on of a constructor-like symbol.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Fact {
    OneValue,
    OneWay,
    Apart,
}

impl Fact {
    /// `one-value`, `one-way` or `apart`.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::OneValue => "one-value",
            Self::OneWay => "one-way",
            Self::Apart => "apart",
        }
    }
}

/// The clause a [`Reason`] names.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Clause {
    /// Outside: a fact a ground step relies on is neither written as a sentence nor stated by
    /// an attribute under its decided default.
    UnstatedFact(Fact),
    /// Outside: a symbol marked `constructor{}()`, whose attribute states its no confusion, is
    /// equated with another pattern by an equation of the theory: the attribute disagrees with
    /// the written sentence.
    EquatedConstructor,
    /// Outside: an overload equation `f(…) = g(…)` beside a statement that `f` and `g` are
    /// apart, an unrepaired contradiction ([`OVERLOAD_VS_NO_CONFUSION`]). As
    /// [`super::form_rewrites::ShapeContradiction`], it over-approximates: whether `g`'s
    /// argument sorts are inhabited is not tested.
    OverloadVsNoConfusion,
    /// Unjudged: an axiom of a form the checker does not read, named by `form`: `overload`
    /// (not the overload equation kompile writes), `unmarked-equation`, `named-silence`, or the connective at the axiom's top (`or`,
    /// `forall`, …), followed, where the axiom's spine reaches an `\equals`, by the connective
    /// of its left operand (`implies>equals(ceil)`, a function's domain axiom).
    UnreadAxiom { form: String },
    /// Unjudged: a fact neither written in a form read nor stated by an attribute, of a symbol
    /// an unread axiom applies (the reason's `symbols` end with that axiom's position as
    /// `module#index`): the unread axiom may state it.
    FactInUnreadAxiom(Fact),
    /// Unjudged: an F1 sentence states the one value of a sort-parametric symbol at some of its
    /// instances only, and which instances a ground step reaches is not read here.
    OneValueAtSomeInstances,
    /// Unjudged: a constructor-like symbol carries `assoc`, `comm` or `idem`, whose law equates
    /// its applications; the law is not read here.
    LawOnConstructor,
    /// Unjudged: a sort with a constructor-like symbol has no no-junk statement: no no-junk
    /// axiom lists its generators, and not every constructor-like symbol of it carries
    /// `constructor{}()` (t396). Whether a ground step relies on the sort's no junk depends on
    /// the run (see the module documentation), so this is no verdict. The reason's symbols are
    /// the sort's, then the symbols without the mark.
    NoJunkUnstated,
    /// Unjudged: a written no-junk axiom of a sort omits a symbol of the sort that carries
    /// `constructor{}()`, which t396 makes one of the sort's generators. Whether the two
    /// contradict depends on the injections and the inhabited sorts, not read here.
    NoJunkOmitsConstructor,
    /// Unjudged: the main module is not in the definition.
    MainModuleAbsent,
    /// Unjudged: a module of the scope imports a module the definition does not hold.
    ImportAbsent,
}

impl Clause {
    /// Whether the clause is a failure of the boundary (else a limit of the checker).
    #[must_use]
    pub fn is_outside(&self) -> bool {
        matches!(
            self,
            Self::UnstatedFact(_) | Self::EquatedConstructor | Self::OverloadVsNoConfusion
        )
    }

    /// The clause's name in reports.
    #[must_use]
    pub fn name(&self) -> &'static str {
        match self {
            Self::UnstatedFact(_) => "unstated-fact",
            Self::EquatedConstructor => "equated-constructor",
            Self::OverloadVsNoConfusion => OVERLOAD_VS_NO_CONFUSION,
            Self::UnreadAxiom { .. } => "unread-axiom",
            Self::FactInUnreadAxiom(_) => "fact-in-unread-axiom",
            Self::OneValueAtSomeInstances => "one-value-at-some-instances",
            Self::LawOnConstructor => "law-on-constructor",
            Self::NoJunkUnstated => "no-junk-unstated",
            Self::NoJunkOmitsConstructor => "no-junk-omits-constructor",
            Self::MainModuleAbsent => "main-module-absent",
            Self::ImportAbsent => "import-absent",
        }
    }

    /// The fact the clause is about, if any.
    #[must_use]
    pub fn fact(&self) -> Option<Fact> {
        match self {
            Self::UnstatedFact(fact) | Self::FactInUnreadAxiom(fact) => Some(*fact),
            _ => None,
        }
    }

    /// The unread axiom's form, for [`Self::UnreadAxiom`].
    #[must_use]
    pub fn form(&self) -> Option<&str> {
        match self {
            Self::UnreadAxiom { form } => Some(form),
            _ => None,
        }
    }
}

/// One reason for a verdict: the sentence it is at and the clause.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Reason {
    /// The module of the sentence.
    pub module: String,
    /// The sentence's position among its module's sentences, from 0, every kind counted; `None`
    /// only for [`Clause::MainModuleAbsent`]. For a fact, the symbol's declaration.
    pub sentence: Option<usize>,
    pub clause: Clause,
    /// The symbols the reason is about: the symbol and, for [`Fact::Apart`], the others of its
    /// sort it is not seen apart from; the equated constructor; the overload's `f` and `g`.
    pub symbols: Vec<String>,
}

/// A sentence set aside as a repair: it states nothing the boundary reads, and contradicts
/// nothing.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Repair {
    /// A compiler erratum [`matching_in`] names (t35, t100, t446).
    Erratum(Erratum),
    /// The named pattern of t493 at same-head anywhere equations (k-rust-a8, 2026-12-09, after
    /// Q21): an anywhere equation whose two sides are headed by the same anywhere symbol. There,
    /// `injective{}()` on the symbol states nothing, so the injectivity it would state does not
    /// meet the equation. The repair is listed at the equation.
    SameHeadAnywhereInjective,
}

impl Repair {
    /// The erratum's catalogue id, or `t493-same-head-anywhere` for the named pattern.
    #[must_use]
    pub fn id(self) -> &'static str {
        match self {
            Self::Erratum(erratum) => erratum.id(),
            Self::SameHeadAnywhereInjective => "t493-same-head-anywhere",
        }
    }
}

/// What [`boundary_reading`] found in a text's scope.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BoundaryReading {
    /// The modules of the scope, in the order the definition writes them.
    pub scope: Vec<String>,
    /// The Outside reasons, in module and sentence order.
    pub outside: Vec<Reason>,
    /// The Unjudged reasons, in module and sentence order.
    pub unjudged: Vec<Reason>,
    /// Each sentence set aside as a repair: its module, position and repair.
    pub repairs: Vec<(String, usize, Repair)>,
}

impl BoundaryReading {
    /// The verdict: Outside where any Outside reason is found, else Unjudged where any
    /// Unjudged reason is, else Inside.
    #[must_use]
    pub fn verdict(&self) -> Verdict {
        if !self.outside.is_empty() {
            Verdict::Outside(self.outside.clone())
        } else if !self.unjudged.is_empty() {
            Verdict::Unjudged(self.unjudged.clone())
        } else {
            Verdict::Inside
        }
    }
}

/// The verdict on the part of `definition` reached from `main_module` by its imports
/// ([`boundary_reading`]'s verdict; see the module documentation).
#[must_use]
pub fn kompile_boundary(definition: &Definition, main_module: &str) -> Verdict {
    boundary_reading(definition, main_module).verdict()
}

const FUNCTION: &str = "function";
const CONSTRUCTOR: &str = "constructor";
const FUNCTIONAL: &str = "functional";
const INJECTIVE: &str = "injective";
const ANYWHERE: &str = "anywhere";
const SIMPLIFICATION: &str = "simplification";
const SYMBOL_OVERLOAD: &str = "symbol-overload";
const UNIT: &str = "unit";
/// Marks of a symbol that is no constructor: its applications are evaluated (a hook, an
/// injection, a macro or an alias).
const NOT_CONSTRUCTOR_MARKS: [&str; 7] = [
    "hook",
    "sortInjection",
    "macro",
    "macro-rec",
    "alias",
    "alias-rec",
    FUNCTION,
];
/// Laws of kk:t406-ctor-algebraic-attribute that equate a symbol's applications.
const LAW_MARKS: [&str; 3] = ["assoc", "comm", "idem"];

/// The modules of `definition` reached from `main_module` by imports, with a reason for each
/// import of a module the definition does not hold.
fn import_closure<'d>(
    definition: &'d Definition,
    main_module: &str,
    unjudged: &mut Vec<Reason>,
) -> Vec<&'d Module> {
    let by_name: BTreeMap<&str, &Module> = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let Some(main) = by_name.get(main_module) else {
        unjudged.push(Reason {
            module: main_module.to_owned(),
            sentence: None,
            clause: Clause::MainModuleAbsent,
            symbols: Vec::new(),
        });
        return Vec::new();
    };
    let mut reached = BTreeSet::from([main.name.as_str()]);
    let mut pending = vec![*main];
    while let Some(module) = pending.pop() {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Import { module: target, .. } = sentence else {
                continue;
            };
            match by_name.get(target.as_str()) {
                Some(imported) => {
                    if reached.insert(target.as_str()) {
                        pending.push(imported);
                    }
                }
                None => unjudged.push(Reason {
                    module: module.name.clone(),
                    sentence: Some(index),
                    clause: Clause::ImportAbsent,
                    symbols: vec![target.clone()],
                }),
            }
        }
    }
    definition
        .modules
        .iter()
        .filter(|module| reached.contains(module.name.as_str()))
        .collect()
}

/// The `\equals` on `pattern`'s spine, each as its two operands: the operands of `\and` and
/// the right side of `\implies`, as [`equated_sites`] walks it.
fn spine_equations(pattern: &Pattern) -> Vec<(&Pattern, &Pattern)> {
    let mut equations = Vec::new();
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { arguments, .. } => work.extend(arguments.iter().rev()),
            Pattern::Implies { right, .. } => work.push(right),
            Pattern::Equals { left, right, .. } => equations.push((&**left, &**right)),
            _ => {}
        }
    }
    equations
}

/// The left operands' heads of the `\equals` on `pattern`'s spine ([`spine_equations`]).
fn equation_heads(pattern: &Pattern) -> Vec<&str> {
    spine_equations(pattern)
        .into_iter()
        .filter_map(|(left, _)| head(left))
        .collect()
}

/// The symbol heading `pattern`: an application's, or that of the one operand of an `\and`
/// whose other operands are all `\top`.
fn head(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
        Pattern::And { arguments, .. } => {
            let mut rest = arguments
                .iter()
                .filter(|operand| !matches!(operand, Pattern::Top { .. }));
            match (rest.next(), rest.next()) {
                (Some(only), None) if arguments.len() > 1 => head(only),
                _ => None,
            }
        }
        _ => None,
    }
}

/// One generator a no-junk axiom lists.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Generator {
    /// The applications of a symbol of the sort, to every argument.
    Symbol(String),
    /// The injections of a subsort, by its name as KORE writes it.
    Injection(String),
}

/// What one no-junk axiom of a sort states.
enum NoJunk {
    /// Every element is one of these generators' applications.
    Listed(BTreeSet<Generator>),
    /// A `\top` disjunct: every element is an element, which states nothing.
    Vacuous,
}

/// The sort and the generators of `sentence` when it is a no-junk axiom as kompile writes one:
/// `axiom{} \or{S}(G1, ..., Gn)`, each `Gi` `\bottom{S}()`, `\top{S}()` (then nothing is
/// stated) or a generator: `\exists{S}(X1:S1, ... \exists{S}(Xm:Sm, g(X1, ..., Xm)))`, every
/// bound variable an element variable, pairwise different, each an argument once, `g` either a
/// symbol declared once without sort parameters at result sort `S`, or the sort injection
/// (declared `sortInjection{}()`) applied at `{Sub, S}`. It states that every element of `S` is
/// an application of one of the generators (introduction-to-matching-logic.tex:987-1027): the
/// `\exists` makes each disjunct the image of its generator.
fn no_junk_of<'s>(
    declarations: &Declarations<'_>,
    sentence: &'s Sentence,
) -> Option<(&'s Sort, NoJunk)> {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    let Pattern::Or { sort, arguments } = pattern.as_ref() else {
        return None;
    };
    if !parameters.is_empty() || !matches!(sort, Sort::Application { .. }) {
        return None;
    }
    let mut generators = BTreeSet::new();
    let mut vacuous = false;
    for disjunct in arguments {
        match disjunct {
            Pattern::Bottom { sort: at } if at == sort => {}
            Pattern::Top { sort: at } if at == sort => vacuous = true,
            _ => {
                generators.insert(generator(declarations, sort, disjunct)?);
            }
        }
    }
    Some((
        sort,
        if vacuous {
            NoJunk::Vacuous
        } else {
            NoJunk::Listed(generators)
        },
    ))
}

/// The generator `disjunct` of a no-junk axiom at `sort` is ([`no_junk_of`]).
fn generator(
    declarations: &Declarations<'_>,
    sort: &Sort,
    disjunct: &Pattern,
) -> Option<Generator> {
    let mut bound = BTreeSet::new();
    let mut node = disjunct;
    while let Pattern::Exists {
        sort: at,
        variable,
        body,
    } = node
    {
        if at != sort || variable.kind != VariableKind::Element || !bound.insert(&variable.name) {
            return None;
        }
        node = body;
    }
    let Pattern::Application { symbol, arguments } = node else {
        return None;
    };
    let mut used = BTreeSet::new();
    let exact = arguments.len() == bound.len()
        && arguments.iter().all(|argument| {
            matches!(argument, Pattern::Variable(variable)
                if variable.kind == VariableKind::Element
                    && bound.contains(&variable.name)
                    && used.insert(&variable.name))
        });
    if !exact {
        return None;
    }
    let (declared, result_sort, attributes) = declarations.sole(&symbol.name)?;
    match symbol.sort_parameters.as_slice() {
        [] if declared.sort_parameters.is_empty() && result_sort == sort => {
            Some(Generator::Symbol(symbol.name.clone()))
        }
        [sub, target] if target == sort && has(attributes, "sortInjection") => {
            Some(Generator::Injection(sub.to_string()))
        }
        _ => None,
    }
}

/// An unread axiom's form: the connective at its top and, where its spine (as
/// [`equation_heads`] walks it) reaches an `\equals`, the connective of that equation's left
/// operand, as `implies>equals(ceil)`.
fn unread_form(pattern: &Pattern) -> String {
    let top = connective(pattern);
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            Pattern::And { arguments, .. } => work.extend(arguments.iter().rev()),
            Pattern::Implies { right, .. } => work.push(right),
            Pattern::Equals { left, .. } => {
                return format!("{top}>equals({})", connective(left));
            }
            _ => {}
        }
    }
    top.to_owned()
}

/// The name of the connective at `pattern`'s top.
fn connective(pattern: &Pattern) -> &'static str {
    match pattern {
        Pattern::String(_) => "string",
        Pattern::Variable(_) => "variable",
        Pattern::Application { .. } | Pattern::AssociativeApplication { .. } => "application",
        Pattern::Top { .. } => "top",
        Pattern::Bottom { .. } => "bottom",
        Pattern::And { .. } => "and",
        Pattern::Or { .. } => "or",
        Pattern::Not { .. } => "not",
        Pattern::Next { .. } => "next",
        Pattern::Implies { .. } => "implies",
        Pattern::Iff { .. } => "iff",
        Pattern::Rewrites { .. } => "rewrites",
        Pattern::Exists { .. } => "exists",
        Pattern::Forall { .. } => "forall",
        Pattern::Mu { .. } => "mu",
        Pattern::Nu { .. } => "nu",
        Pattern::Ceil { .. } => "ceil",
        Pattern::Floor { .. } => "floor",
        Pattern::Equals { .. } => "equals",
        Pattern::In { .. } => "in",
        Pattern::DomainValue { .. } => "dv",
    }
}

fn has(attributes: &Attributes, key: &str) -> bool {
    attribute(attributes, key).is_some()
}

/// The symbol names an overload attribute `symbol-overload{}(f(), g())` writes, `f` first.
fn overload_pair(attributes: &Attributes) -> Option<(&str, &str)> {
    let Some(Pattern::Application { arguments, .. }) = attribute(attributes, SYMBOL_OVERLOAD)
    else {
        return None;
    };
    match arguments.as_slice() {
        [
            Pattern::Application { symbol: f, .. },
            Pattern::Application { symbol: g, .. },
        ] => Some((f.name.as_str(), g.name.as_str())),
        _ => None,
    }
}

/// A symbol declaration of the scope, as the requirements read it.
struct Declared<'d> {
    module: &'d str,
    sentence: usize,
    name: &'d str,
    arity: usize,
    result_sort: &'d Sort,
    attributes: &'d Attributes,
}

/// How an axiom of the scope is read.
enum Read {
    /// Set aside, or read: a repair, a claim, a fact, a rule or an equation.
    Judged,
    /// Not read, with its form.
    Unread(String),
}

/// What [`kompile_boundary`] reads in the part of `definition` reached from `main_module`, with
/// every reason found, Outside and Unjudged both (see the module documentation).
#[must_use]
pub fn boundary_reading(definition: &Definition, main_module: &str) -> BoundaryReading {
    let mut reading = BoundaryReading::default();
    let scope = import_closure(definition, main_module, &mut reading.unjudged);
    reading.scope = scope.iter().map(|module| module.name.clone()).collect();
    if scope.is_empty() {
        return reading;
    }
    let declarations = Declarations::indexed(definition);

    // The symbol declarations of the scope.
    let mut symbols: Vec<Declared<'_>> = Vec::new();
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            if let Sentence::SymbolDeclaration {
                hooked,
                symbol,
                argument_sorts,
                result_sort,
                attributes,
            } = sentence
            {
                // A `hooked-symbol` is evaluated by its hook: read as a function.
                if *hooked {
                    continue;
                }
                symbols.push(Declared {
                    module: module.name.as_str(),
                    sentence: index,
                    name: symbol.name.as_str(),
                    arity: argument_sorts.len(),
                    result_sort,
                    attributes,
                });
            }
        }
    }
    let marked_constructor: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| has(declared.attributes, CONSTRUCTOR) && !is_function(declared))
        .map(|declared| declared.name)
        .collect();
    let anywhere: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| has(declared.attributes, ANYWHERE) && !is_function(declared))
        .map(|declared| declared.name)
        .collect();
    let function: BTreeSet<&str> = declarations_in_scope(&scope)
        .filter(|(hooked, attributes, _)| *hooked || has(attributes, FUNCTION))
        .map(|(_, _, name)| name)
        .collect();

    // First pass over the axioms: claims, repairs, facts and overloads.
    let facts_reading = stated_facts_of(&declarations, scope.iter().copied());
    let facts: &StatedFacts = &facts_reading.facts;
    let mut set_aside: BTreeSet<(&str, usize)> = BTreeSet::new();
    let mut overloads: Vec<(&str, usize, &str, &str, bool)> = Vec::new();
    let mut parametric_one_ways: BTreeSet<String> = BTreeSet::new();
    let mut no_junk: BTreeMap<String, Vec<(&str, usize, NoJunk)>> = BTreeMap::new();
    let mut anywhere_evaluated: BTreeSet<&str> = BTreeSet::new();
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let attributes = sentence_attributes(sentence);
            let position = (module.name.as_str(), index);
            if has(attributes, SIMPLIFICATION) {
                set_aside.insert(position);
            } else if let Some(erratum) = matching_in(&declarations, sentence) {
                reading
                    .repairs
                    .push((module.name.clone(), index, Repair::Erratum(erratum)));
                set_aside.insert(position);
            } else if passed_silence(&declarations, sentence).is_some()
                || stated_fact(&declarations, sentence).is_some()
            {
                set_aside.insert(position);
            } else if let Some(symbol) = parametric_one_way(&declarations, sentence) {
                parametric_one_ways.insert(symbol);
                set_aside.insert(position);
            } else if let Some((sort, stated)) = no_junk_of(&declarations, sentence) {
                no_junk.entry(sort.to_string()).or_default().push((
                    module.name.as_str(),
                    index,
                    stated,
                ));
                set_aside.insert(position);
            } else if has(attributes, SYMBOL_OVERLOAD) {
                let pair = overload_pair(attributes);
                let is_equation = pair.is_some_and(|(f, g)| {
                    let declared = |name: &str| {
                        declarations
                            .sole(name)
                            .and_then(|(symbol, result_sort, _)| {
                                if !symbol.sort_parameters.is_empty() {
                                    return None;
                                }
                                argument_sorts_of(definition, name)
                                    .map(|sorts| (sorts, result_sort))
                            })
                    };
                    overload_equation_declared(declared, f, g).is_some_and(
                        |(parameters, equation)| {
                            matches!(sentence, Sentence::Axiom { parameters: written, .. }
                                if *written == parameters)
                                && **pattern == equation
                        },
                    )
                });
                if let Some((f, g)) = pair {
                    overloads.push((module.name.as_str(), index, f, g, is_equation));
                }
                // The overload equation kompile writes is a written fact (Q21(a): it has a model
                // beside the written facts); a contradiction with an apart statement is checked
                // below.
                if is_equation {
                    set_aside.insert(position);
                }
            } else if !matches!(pattern.as_ref(), Pattern::Rewrites { .. }) {
                // An anywhere equation evaluates its head, as a function's equation does.
                let equations: Vec<(&Pattern, &Pattern)> = spine_equations(pattern)
                    .into_iter()
                    .filter(|(left, _)| head(left).is_some_and(|h| anywhere.contains(h)))
                    .collect();
                if !equations.is_empty() {
                    set_aside.insert(position);
                    for (left, _) in &equations {
                        anywhere_evaluated.extend(head(left));
                    }
                    if equations
                        .iter()
                        .any(|(left, right)| head(left).is_some() && head(left) == head(right))
                    {
                        reading.repairs.push((
                            module.name.clone(),
                            index,
                            Repair::SameHeadAnywhereInjective,
                        ));
                    }
                }
            }
        }
    }
    let overload_linked: BTreeSet<(&str, &str)> = overloads
        .iter()
        .flat_map(|(_, _, f, g, _)| [(*f, *g), (*g, *f)])
        .collect();

    // Second pass: what each remaining axiom is.
    let mut unread_by_symbol: BTreeMap<&str, (&str, usize)> = BTreeMap::new();
    let mut unread_positions: BTreeSet<(&str, usize)> = BTreeSet::new();
    for module in &scope {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let position = (module.name.as_str(), index);
            let read = if passed_silence(&declarations, sentence).is_some() {
                Read::Unread("named-silence".to_owned())
            } else if set_aside.contains(&position)
                || matches!(pattern.as_ref(), Pattern::Rewrites { .. })
            {
                Read::Judged
            } else if has(sentence_attributes(sentence), SYMBOL_OVERLOAD) {
                Read::Unread("overload".to_owned())
            } else {
                let heads = equation_heads(pattern);
                if heads
                    .iter()
                    .any(|head| function.contains(head) || marked_constructor.contains(head))
                {
                    Read::Judged
                } else if !heads.is_empty() {
                    Read::Unread("unmarked-equation".to_owned())
                } else {
                    Read::Unread(unread_form(pattern))
                }
            };
            if let Read::Unread(form) = read {
                unread_positions.insert(position);
                for name in applied_symbols(pattern) {
                    unread_by_symbol.entry(name).or_insert(position);
                }
                reading.unjudged.push(Reason {
                    module: module.name.clone(),
                    sentence: Some(index),
                    clause: Clause::UnreadAxiom { form },
                    symbols: Vec::new(),
                });
            }
        }
    }

    // Overload equations beside a statement that their symbols are apart.
    for &(module, index, f, g, is_equation) in &overloads {
        let stated_apart = facts.apart(f, g)
            || (marked_constructor.contains(f)
                && marked_constructor.contains(g)
                && same_sort(&symbols, f, g));
        if is_equation && stated_apart {
            reading.outside.push(Reason {
                module: module.to_owned(),
                sentence: Some(index),
                clause: Clause::OverloadVsNoConfusion,
                symbols: vec![f.to_owned(), g.to_owned()],
            });
        }
    }

    // Equations of the theory equating a marked constructor.
    let unit_repaired = |declared: &Declared<'_>| {
        has(declared.attributes, UNIT) && !LAW_MARKS.iter().any(|law| has(declared.attributes, law))
    };
    let equated_marked: BTreeSet<&str> = symbols
        .iter()
        .filter(|declared| {
            marked_constructor.contains(declared.name)
                && !anywhere.contains(declared.name)
                && !unit_repaired(declared)
        })
        .map(|declared| declared.name)
        .collect();
    let function_heads = &function;
    for site in equated_sites(
        scope.iter().copied(),
        |name| equated_marked.contains(name),
        |name| function_heads.contains(name) || anywhere_evaluated.contains(name),
        |module, index| {
            set_aside.contains(&(module, index)) || unread_positions.contains(&(module, index))
        },
    ) {
        reading.outside.push(Reason {
            module: site.module.to_owned(),
            sentence: Some(site.sentence),
            clause: Clause::EquatedConstructor,
            symbols: vec![site.symbol.to_owned()],
        });
    }

    // The facts each constructor-like symbol needs.
    let hooked_sorts = hooked_sorts(definition);
    let constructor_like: Vec<&Declared<'_>> = symbols
        .iter()
        .filter(|declared| {
            !is_function(declared)
                && !anywhere_evaluated.contains(declared.name)
                && !NOT_CONSTRUCTOR_MARKS
                    .iter()
                    .any(|mark| has(declared.attributes, mark))
                && !(!has(declared.attributes, CONSTRUCTOR)
                    && !anywhere.contains(declared.name)
                    && sort_is_hooked(&hooked_sorts, declared.result_sort))
        })
        .collect();
    let mut missing = |declared: &Declared<'_>, fact: Fact, others: Vec<&str>| {
        let unread = std::iter::once(declared.name)
            .chain(others.iter().copied())
            .find_map(|name| unread_by_symbol.get(name));
        let mut names: Vec<String> = std::iter::once(declared.name)
            .chain(others.iter().copied())
            .map(str::to_owned)
            .collect();
        let reason = |clause| Reason {
            module: declared.module.to_owned(),
            sentence: Some(declared.sentence),
            clause,
            symbols: Vec::new(),
        };
        match unread {
            Some((module, index)) => {
                names.push(format!("{module}#{index}"));
                reading.unjudged.push(Reason {
                    symbols: names,
                    ..reason(Clause::FactInUnreadAxiom(fact))
                });
            }
            None => reading.outside.push(Reason {
                symbols: names,
                ..reason(Clause::UnstatedFact(fact))
            }),
        }
    };
    let mut laws: Vec<Reason> = Vec::new();
    let mut instances: Vec<Reason> = Vec::new();
    for (position, declared) in constructor_like.iter().enumerate() {
        let attributes = declared.attributes;
        if LAW_MARKS.iter().any(|law| has(attributes, law)) {
            laws.push(Reason {
                module: declared.module.to_owned(),
                sentence: Some(declared.sentence),
                clause: Clause::LawOnConstructor,
                symbols: vec![declared.name.to_owned()],
            });
            continue;
        }
        // One value.
        if !(facts.one_value(declared.name) || has(attributes, FUNCTIONAL)) {
            if facts.one_value_instances(declared.name).next().is_some() {
                instances.push(Reason {
                    module: declared.module.to_owned(),
                    sentence: Some(declared.sentence),
                    clause: Clause::OneValueAtSomeInstances,
                    symbols: vec![declared.name.to_owned()],
                });
            } else {
                missing(declared, Fact::OneValue, Vec::new());
            }
        }
        if unit_repaired(declared) {
            continue;
        }
        // One way.
        if declared.arity > 0
            && !(facts.one_way(declared.name)
                || parametric_one_ways.contains(declared.name)
                || has(attributes, CONSTRUCTOR)
                || has(attributes, INJECTIVE))
        {
            missing(declared, Fact::OneWay, Vec::new());
        }
        // Apart from the later constructor-like symbols of its sort.
        let unapart: Vec<&str> = constructor_like[position + 1..]
            .iter()
            .filter(|other| {
                other.result_sort == declared.result_sort
                    && !unit_repaired(other)
                    && !LAW_MARKS.iter().any(|law| has(other.attributes, law))
                    && !overload_linked.contains(&(declared.name, other.name))
                    && !facts.apart(declared.name, other.name)
                    && !(has(attributes, CONSTRUCTOR) && has(other.attributes, CONSTRUCTOR))
            })
            .map(|other| other.name)
            .collect();
        // One reason per partner, so that each pair is downgraded on its own unread axiom.
        for other in unapart {
            missing(declared, Fact::Apart, vec![other]);
        }
    }
    reading.unjudged.extend(laws);
    reading.unjudged.extend(instances);

    // No junk, for each sort of a constructor-like symbol.
    let mut sorts: Vec<&Sort> = Vec::new();
    for declared in &constructor_like {
        if matches!(declared.result_sort, Sort::Application { .. })
            && !sorts.contains(&declared.result_sort)
        {
            sorts.push(declared.result_sort);
        }
    }
    for sort in sorts {
        let of_sort: Vec<&&Declared<'_>> = constructor_like
            .iter()
            .filter(|declared| declared.result_sort == sort)
            .collect();
        let listed: Vec<(&str, usize, &BTreeSet<Generator>)> = no_junk
            .get(&sort.to_string())
            .into_iter()
            .flatten()
            .filter_map(|(module, index, stated)| match stated {
                NoJunk::Listed(generators) => Some((*module, *index, generators)),
                NoJunk::Vacuous => None,
            })
            .collect();
        if !listed.is_empty() {
            for (module, index, generators) in listed {
                let omitted: Vec<String> = of_sort
                    .iter()
                    .filter(|declared| {
                        has(declared.attributes, CONSTRUCTOR)
                            && !generators.contains(&Generator::Symbol(declared.name.to_owned()))
                    })
                    .map(|declared| declared.name.to_owned())
                    .collect();
                if !omitted.is_empty() {
                    reading.unjudged.push(Reason {
                        module: module.to_owned(),
                        sentence: Some(index),
                        clause: Clause::NoJunkOmitsConstructor,
                        symbols: omitted,
                    });
                }
            }
        } else if of_sort
            .iter()
            .any(|declared| !has(declared.attributes, CONSTRUCTOR))
        {
            let first = of_sort[0];
            reading.unjudged.push(Reason {
                module: first.module.to_owned(),
                sentence: Some(first.sentence),
                clause: Clause::NoJunkUnstated,
                symbols: std::iter::once(sort.to_string())
                    .chain(
                        of_sort
                            .iter()
                            .filter(|declared| !has(declared.attributes, CONSTRUCTOR))
                            .map(|declared| declared.name.to_owned()),
                    )
                    .collect(),
            });
        }
    }
    let order = |reasons: &mut Vec<Reason>| {
        let module_order: BTreeMap<&str, usize> = definition
            .modules
            .iter()
            .enumerate()
            .map(|(order, module)| (module.name.as_str(), order))
            .collect();
        reasons.sort_by(|a, b| {
            (
                module_order.get(a.module.as_str()),
                a.sentence,
                &a.clause,
                &a.symbols,
            )
                .cmp(&(
                    module_order.get(b.module.as_str()),
                    b.sentence,
                    &b.clause,
                    &b.symbols,
                ))
        });
    };
    order(&mut reading.outside);
    order(&mut reading.unjudged);
    reading
}

/// Whether a declaration is a function's: marked `function{}()`.
fn is_function(declared: &Declared<'_>) -> bool {
    has(declared.attributes, FUNCTION)
}

/// Each `(hooked, attributes, name)` of the symbol declarations of `scope`.
fn declarations_in_scope<'d>(
    scope: &[&'d Module],
) -> impl Iterator<Item = (bool, &'d Attributes, &'d str)> {
    scope
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked,
                symbol,
                attributes,
                ..
            } => Some((*hooked, attributes, symbol.name.as_str())),
            _ => None,
        })
}

/// The argument sorts of the symbol `name`'s one declaration in `definition`.
fn argument_sorts_of<'d>(definition: &'d Definition, name: &str) -> Option<&'d [Sort]> {
    let mut found = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                ..
            } if symbol.name == name => Some(argument_sorts.as_slice()),
            _ => None,
        });
    let first = found.next()?;
    found.next().is_none().then_some(first)
}

/// Whether `f` and `g` are declared at one result sort among `symbols`.
fn same_sort(symbols: &[Declared<'_>], f: &str, g: &str) -> bool {
    let sort = |name: &str| {
        symbols
            .iter()
            .find(|declared| declared.name == name)
            .map(|declared| declared.result_sort)
    };
    matches!((sort(f), sort(g)), (Some(a), Some(b)) if a == b)
}

/// The names of the sorts `definition` declares `hooked-sort` or with a `hook` attribute.
fn hooked_sorts(definition: &Definition) -> BTreeSet<&str> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                hooked,
                name,
                attributes,
                ..
            } if *hooked || has(attributes, "hook") => Some(name.as_str()),
            _ => None,
        })
        .collect()
}

fn sort_is_hooked(hooked: &BTreeSet<&str>, sort: &Sort) -> bool {
    matches!(sort, Sort::Application { name, .. } if hooked.contains(name.as_str()))
}
