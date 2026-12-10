//! Whether the root of a term is the root of every value the term denotes.
//!
//! A backend term denotes a value of the definition's model. A domain value, a sort injection,
//! an internal collection and an application of a free constructor are values whose root is
//! fixed by the term. An application of an equation head (an `anywhere` production that is not a
//! declared function) denotes the value of its normal form under the definition's equations, and
//! distinct normal forms are distinct values, so its root is the root of its value only when the
//! application is a normal form on every instance. A function application denotes whatever its
//! equations and hook make it, a variable ranges over values, and a macro or alias application
//! denotes a value preprocessing should have replaced. An uninterpreted application has no
//! individuating declaration or has identifying algebraic axioms; it stays open under every
//! reading and every normal-form oracle.
//!
//! An algorithm may refute two terms because their roots differ, replace an equation between two
//! terms by equations between their arguments, fail an occurs check, or prune a rule by a
//! subject's root only when each root involved is fixed. The symbol's role excludes algebraic
//! applications from fixed roots, so comparing two fixed applications of one symbol needs no
//! additional algebraic flag test. Only syntactic identity decides uninterpreted applications.
//!
//! The classifier has two entry points. `classify_pattern` reads a left-hand side under a
//! `PatternReading` and never consults evidence. `classify_value` reads a subject or operand as
//! the value it denotes, and fixes an equation-head root only with a [`NormalEvidence`] from the
//! oracle its caller names (`NormalForms`). Equation matching also reads an equation's
//! left-hand side through `classify_value`, with the oracle `RecordedPatterns`: a ground term
//! denotes one value, so where the definition holds evidence that the ground term an
//! equation-head application of the pattern denotes is a normal form, reading the pattern up to
//! equations is reading it as that value. Evidence that an equation-head application is a normal
//! form on every instance comes only from:
//!
//! - an equation scan that found no equation of the definition whose left-hand side may match an
//!   instance, in a definition whose equation selection reaches every term equation (the
//!   instance-normal token of `BackendDefinition::instance_normal`), including the token the
//!   load recorded after its check for the ground term an application written in an executable
//!   left-hand side denotes (`ValueClaims::pattern_token`);
//! - the simplifier's certificate, the `evaluated` mark;
//! - being a subterm of an application for which one of those holds;
//! - being the application an equation is tried on, whose root the equation rewrites as written.
//!
//! Syntactic shape (groundness, head kinds, `Term::concrete_after_normalization`, the declared
//! `injective` attribute) is never evidence.
//!
//! The instance-normal scan's syntactic unification test reads an equation's left-hand side
//! through `classify_value` too, with the oracle `ScannedPatterns`: it fixes an equation-head
//! application written there at its own root where the load-time check admits that head, which
//! is how a step of the normal-form model matches the pattern. That is evidence about the
//! pattern, never about a value, and it has its own source.
//!
//! The decisive outcomes carry witnesses built here: [`HeadClash`] (two terms whose roots
//! differ), `Apart` (two terms with disjoint denotations), `Distinct` (two ground terms that
//! denote distinct values) and [`RigidCycle`] (a
//! variable occurring in a term through free constructors only).

#[cfg(feature = "check-normal-forms")]
pub(crate) mod check;

use std::marker::PhantomData;
use std::sync::Arc;

use super::{HeadRole, InjectionComparison, SortNode, Term, TermKind, Variable};
use crate::{
    confluence::{GateSite, UntaintedIndex},
    definition::{BackendDefinition, SelectionComplete},
    instance_normal::{InstanceNormal, NormalArguments},
    matching::{SortRelation, sort_list_relation, sort_relation},
    rule::{Predicate, term_index},
    simplify::scan::{FunctionTheory, NoOfferedEquationMatched, SimplificationTheory},
};

/// How a left-hand side is read. A subject or operand has no reading: it is always read as the
/// value it denotes (`classify_value`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PatternReading {
    /// A rewrite rule's left-hand side, matched as written: an equation-head root is fixed.
    AsWritten,
    /// An equation's left-hand side or an implication pattern: an equation-head subterm denotes
    /// the value of its normal form, which the pattern does not fix. (Equation matching reads one
    /// that denotes a ground term whose token the load recorded as that value instead:
    /// [`RecordedPatterns`]; the instance-normal scan reads one whose head the check admits by
    /// its root instead: [`ScannedPatterns`].)
    UpToEquations,
}

/// The kind of a collection root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CollectionKind {
    Map,
    List,
    Set,
}

/// The kind of a term's root and, for an application, its symbol's role; no evidence. O(1).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Shape {
    Variable,
    And,
    DomainValue,
    Injection,
    Collection(CollectionKind),
    Application(HeadRole),
}

impl Term {
    /// The kind of this term's root and, for an application, its symbol's role: the
    /// [`Shape::of`] its node stored when it was allocated. O(1), one read of the node.
    #[inline]
    #[must_use]
    pub(crate) fn shape(&self) -> Shape {
        self.attributes().shape()
    }
}

impl Shape {
    /// The shape of a node of kind `kind`, which `Term::allocate` stores in the node.
    ///
    /// A function of the kind: its variant and, for an application, the role
    /// [`SymbolAttributes::head_role`](crate::term::SymbolAttributes::head_role) folds from the
    /// symbol's attributes. The node holds that symbol behind a shared `Arc`, which nothing
    /// mutates while shared (`Arc::make_mut` copies a shared symbol), so the stored shape is
    /// the one this function would compute from the node at any later time.
    #[inline]
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    pub(crate) fn of(kind: &TermKind) -> Self {
        match kind {
            TermKind::Variable(_) => Shape::Variable,
            TermKind::And(..) => Shape::And,
            TermKind::DomainValue { .. } => Shape::DomainValue,
            TermKind::Injection { .. } => Shape::Injection,
            TermKind::Map { .. } => Shape::Collection(CollectionKind::Map),
            TermKind::List { .. } => Shape::Collection(CollectionKind::List),
            TermKind::Set { .. } => Shape::Collection(CollectionKind::Set),
            TermKind::Application { symbol, .. } => {
                Shape::Application(symbol.attributes.head_role())
            }
        }
    }
}

/// Evidence that an equation-head application is a normal form on every instance, so that its
/// root is the root of every value it denotes.
///
/// It is built only inside the backend, from the sources the [module documentation](self)
/// lists; a caller outside the crate can name the type but not build a value:
///
/// ```compile_fail
/// use k_rust_backend::term::head::NormalEvidence;
/// fn evidence() -> Option<NormalEvidence> {
///     Some(NormalEvidence(todo!()))
/// }
/// ```
///
/// ```
/// use k_rust_backend::term::head::NormalEvidence;
/// fn evidence() -> Option<NormalEvidence> {
///     None
/// }
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NormalEvidence(Source);

/// Where a [`NormalEvidence`] comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Source {
    /// A rewrite rule's left-hand side read as written (`PatternReading::AsWritten`): the rule
    /// applies to a subject only through the root as the pattern writes it. Evidence about a
    /// pattern, never about a value.
    AsWritten,
    /// The application an equation is tried on, or its overload lift: the equation rewrites the
    /// root as it stands.
    Given,
    /// The simplifier's `evaluated` mark on an equation-head application.
    Certified,
    /// An instance-normal token: no equation reaches any instance, or a subterm of such a term.
    InstanceNormal,
    /// The root of the subject the instance-normal scan tries an equation on: the equation's
    /// left-hand side rewrites that root as it stands.
    ScannedSubject,
    /// An equation-head application written in a left-hand side the instance-normal scan tries,
    /// whose head the load-time check admits ([`ScannedPatterns`]): a step of the normal-form
    /// model matches it against a normal form only through that root. Evidence about a pattern,
    /// never about a value.
    ScannedPattern,
    /// A settled equation-head application of the load-time critical-pair join
    /// (`confluence::join`): a normal form on every instance of the pair the join decides, because
    /// no left-hand side of an executable equation unifies with it, or because it is the value of
    /// a variable of one of the pair's left-hand sides. It is read only by the matcher the join
    /// runs (`matching::match_with_settled_evidence`), never by a claim: neither the
    /// instance-normal token nor the simplifier's certificate is built from evidence.
    Settled,
}

impl NormalEvidence {
    /// The root of the application an equation is tried on, or of its overload lift, which the
    /// equation rewrites as written. One call site: the matcher's oracle, for a subject among its
    /// given heads, a set with exactly two insertion points (the equation root and the overload
    /// lift).
    #[must_use]
    pub(crate) fn given() -> Self {
        Self(Source::Given)
    }

    /// The simplifier's certificate: `Some` exactly for an equation-head application whose
    /// `evaluated` mark (`Term::with_evaluated_cache`) certifies its value
    /// (`TermAttributes::value_claimed`), whose root is then fixed without the equation scan
    /// of `BackendDefinition::instance_normal`.
    ///
    /// Only `simplify::simplify_root` sets the `evaluated` bit on an application that is not a
    /// free constructor. It does so on a ground term whose arguments carry the bit, and only when
    /// both equation scans end `NotApplicable`. Every equation that equation selection offers the
    /// head or a bare variable, in the function and simplification theories, failed to match the
    /// term: its `Evaluate` match failed, or its collection match had no solution. The bit is set
    /// only in a definition where that selection reaches every term equation that could match an
    /// application (`BackendDefinition::equation_selection_complete`). A simplification with an
    /// `\and` left-hand side, which is filed apart, disables the mark for the whole definition. A
    /// `requires` does not count: undecided it blocks the scan, refuted it makes the scan context
    /// dependent, and both withhold the bit. An equation whose left-hand side matched but that
    /// the evaluator set aside (`concrete`, `symbolic`, a binding outside the left-hand side, a
    /// predicate right-hand side) also withholds it.
    ///
    /// A failed `Evaluate` match holds on every instance, which is the test `instance_normal`
    /// applies. The mark certifies the value only where the term's index is untainted by the
    /// load-time critical-pair check (`confluence`) and the term's arguments' values are
    /// certified too. A ground term is its own only instance, and the matcher reads no path
    /// condition, so the certificate is independent of the path the term is met on. It is a property of the
    /// term's structure, and it survives any later substitution that keeps the term by pointer.
    ///
    /// The arguments carry the bit as well. So every equation-head subterm was certified the same
    /// way, and free-constructor, injection and domain-value subterms are values. A marked
    /// function argument (a stuck overloaded function) is allowed: equation matching defers on a
    /// function subject, so an equation can fail on the parent only through another position,
    /// and then it fails for every value of the function. A collection argument carries the bit
    /// when its elements do. The collection axioms only identify representations of one value,
    /// and matching compares collections as values. Each of these arguments is compared by the
    /// matcher's own arm for its kind when the parent is decomposed.
    #[must_use]
    pub(crate) fn certified(term: &Term) -> Option<Self> {
        (term.shape() == Shape::Application(HeadRole::EquationHead)
            && term.attributes().value_claimed())
        .then_some(Self(Source::Certified))
    }

    /// A settled root of the critical-pair join; the witness is minted only by the join's
    /// settledness test (`confluence::join`).
    #[must_use]
    pub(crate) fn settled(_witness: crate::confluence::SettledRoot) -> Self {
        Self(Source::Settled)
    }

    /// An instance-normal token: the term, or a term it is a subterm of, is a normal form on
    /// every instance. The token is zero-sized and names no term, so the caller passes only the
    /// token `BackendDefinition::instance_normal` returned for the classified application or for
    /// a term it is a subterm of, or the one the load recorded for it
    /// (`ValueClaims::pattern_token`).
    #[must_use]
    pub(crate) fn instance_normal(_token: InstanceNormal) -> Self {
        Self(Source::InstanceNormal)
    }

    /// The root of an equation-head application written in a left-hand side the instance-normal
    /// scan tries, whose index the load-time check leaves untainted; the witness is minted only
    /// by the gate (`confluence::ValueClaims::admit_at`). One call site: [`ScannedPatterns`].
    #[must_use]
    pub(crate) fn scanned_pattern(_witness: UntaintedIndex) -> Self {
        Self(Source::ScannedPattern)
    }

    /// Whether this evidence fixes the root of the equation-head `application`. At a head with
    /// rigid normal forms (`SymbolAttributes::has_rigid_normal_forms`) every source does. At a
    /// head without them (a plain `anywhere` symbol) a normal form's root is not the root of a
    /// value apart from the others, so only the sources that name the root an equation is tried
    /// on, which fire or pair its equations and claim nothing of a value, fix it: the
    /// application an equation is tried on (`Given`), the instance-normal scan's subject
    /// (`ScannedSubject`), and the critical-pair join's settled root (`Settled`). Every source
    /// read as a value or as a pattern's root against values (`Certified`, `InstanceNormal`,
    /// `AsWritten`, `ScannedPattern`) leaves it open, as a plain application is. Rigidity is
    /// asked last, in the reader's scope, and only for those sources: at a head whose rigidity
    /// rests on kk:t397's reading `functional-axiom`, an answer that holds without it rests on no
    /// reading.
    #[must_use]
    fn fixes(self, application: &Term) -> bool {
        let TermKind::Application { symbol, .. } = application.kind() else {
            unreachable!("an equation-head root is an application");
        };
        match self.0 {
            Source::Given | Source::ScannedSubject | Source::Settled => true,
            Source::AsWritten
            | Source::Certified
            | Source::InstanceNormal
            | Source::ScannedPattern => {
                let ok = symbol.attributes.has_rigid_normal_forms();
                if ok {
                    symbol.note_definedness_trusted();
                }
                ok
            }
        }
    }

    /// Whether this is evidence about the value the application denotes: every source but a
    /// left-hand side read as written or by its root in the instance-normal scan.
    #[must_use]
    pub(crate) fn of_a_value(self) -> bool {
        !matches!(self.0, Source::AsWritten | Source::ScannedPattern)
    }
}

/// The simplifier's certificate that an application is a normal form on every path, the only
/// argument that lets `Term::with_evaluated_cache` set the `evaluated` mark.
///
/// It is built from three statements, each minted where it is established:
///
/// - `SelectionComplete`: the definition's equation selection reaches every term equation that
///   could match an application (`BackendDefinition::equation_selection_complete`);
/// - `NoOfferedEquationMatched<FunctionTheory>` and
///   `NoOfferedEquationMatched<SimplificationTheory>`: every function equation and every
///   simplification equation that selection offers the application failed to match it
///   (`simplify::scan::scan_term_theory`, one scan per theory).
///
/// Together they say that every term equation of the definition failed to match the application.
/// A failed match reads no path condition, so the statement holds on every path. The certificate
/// is evidence about the application's value only where the load-time critical-pair check
/// leaves the application's index untainted (`confluence::ValueClaims::admit`): there the
/// definition's normal-form model is a model of it, so a normal form is an element distinct
/// from every other normal form. It carries that bit to `TermAttributes::value_claimed`. A
/// caller outside the crate can name the type but not build a value:
///
/// ```compile_fail
/// use k_rust_backend::term::head::NormalFormCertificate;
/// fn certify(certificate: NormalFormCertificate) -> NormalFormCertificate {
///     NormalFormCertificate(())
/// }
/// ```
///
/// ```
/// use k_rust_backend::term::head::NormalFormCertificate;
/// fn certify(certificate: NormalFormCertificate) -> NormalFormCertificate {
///     certificate
/// }
/// ```
#[derive(Debug)]
pub struct NormalFormCertificate {
    /// Whether the application's index is untainted, so that the certificate is evidence about
    /// its value (`term::TermAttributes::value_claimed`).
    values: bool,
}

impl NormalFormCertificate {
    #[must_use]
    pub(crate) fn new(
        _selection: SelectionComplete,
        _function_scan: NoOfferedEquationMatched<FunctionTheory>,
        _simplification_scan: NoOfferedEquationMatched<SimplificationTheory>,
        untainted: Option<UntaintedIndex>,
    ) -> Self {
        Self {
            values: untainted.is_some(),
        }
    }

    /// Whether the certificate is evidence about the application's value as well.
    pub(crate) fn certifies_values(&self) -> bool {
        self.values
    }
}

/// Where the evidence for an equation-head root read as a value comes from. Each consumer names
/// its oracle, so an intended difference between algorithms is visible at the call site.
pub(crate) trait NormalForms {
    /// Evidence that `application`, an equation-head application, is a normal form on every
    /// instance, or `None`. Asked by `classify_value` only for an equation-head root, once.
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence>;
}

/// No evidence: every equation-head root read as a value is open (builtin equality).
pub(crate) struct NoEvidence;

impl NormalForms for NoEvidence {
    fn evidence(&mut self, _application: &Term) -> Option<NormalEvidence> {
        None
    }
}

/// The simplifier's certificate only (structural distinctness).
pub(crate) struct CertifiedOnly;

impl NormalForms for CertifiedOnly {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        NormalEvidence::certified(application)
    }
}

/// The instance-normal scan of the definition only (unification).
pub(crate) struct Scanned<'d>(pub &'d BackendDefinition);

impl NormalForms for Scanned<'_> {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        self.0
            .instance_normal(application)
            .map(NormalEvidence::instance_normal)
    }
}

/// The certificate, then the instance-normal scan (the rule index's top key).
pub(crate) struct CertifiedOrScanned<'d>(pub &'d BackendDefinition);

impl NormalForms for CertifiedOrScanned<'_> {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        NormalEvidence::certified(application).or_else(|| {
            self.0
                .instance_normal(application)
                .map(NormalEvidence::instance_normal)
        })
    }
}

/// The left-hand side of an equation in equation matching: an equation-head application written
/// there that denotes one ground term (ground once each `\and` in it keeps its structured
/// conjunct) is that normal form when the load recorded the term's instance-normal token after
/// the check (`ValueClaims::pattern_token`, filled by `BackendDefinition::record_pattern_tokens`).
/// That is the scan's answer for an equal subject, so a ground normal form is read alike on both
/// sides of a match. Gives nothing while the check runs (the withheld verdict holds no token),
/// and nothing for an application the record does not hold as written: one with a variable no
/// conjunction names, or a copy of the equation renamed apart from a subject that shares its
/// variable names (`rule::rename_apart`), which is then read up to equations.
pub(crate) struct RecordedPatterns<'d>(pub &'d BackendDefinition);

impl NormalForms for RecordedPatterns<'_> {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        self.0
            .value_claims()
            .pattern_token(application)
            .map(NormalEvidence::instance_normal)
    }
}

/// The equation side of the instance-normal scan's syntactic unification test: an equation-head
/// application written in the scanned equation's left-hand side is fixed at its own root when
/// its symbol is not overloaded and the load-time check admits its index at the scan's gate site
/// (`GateSite::EquationHead`), and is read up to equations otherwise.
///
/// The scan asks whether an equation the definition's normal-form model `M_NF` offers at the
/// subject can match a normal-form instance of it. A step of `M_NF` matches the left-hand side
/// modulo injection composition, the overload axioms and the collection axioms, not modulo the
/// equations, so it matches an equation-head pattern `g(…)` against a normal form only through
/// the root `g`. The equation's membership axiom also holds of values that only reduce to an
/// instance of `g(…)`; whether `M_NF` satisfies the equation at those values is what the check's
/// pairs at that argument position answer, and a pair there that does not join taints both
/// equations and every symbol they mention. So where `g` is admitted, every equation that
/// mentions it joined at its `g` positions and the root reading decides the `M_NF` question.
/// The gate is asked at `g` itself, not only through the scanned head: the scan also reads
/// `symbolic` equations and simplification lemmas, which the check's closure does not cover, so
/// a lemma or `symbolic` equation rooted at another head `h` that nests a withdrawn `g` keeps
/// `g` open even though `h` keeps its claims. A lemma or `symbolic` equation rooted at `g`
/// itself is paired by no check, so it does not withdraw `g`; that the values it adds to `g(…)`
/// beyond its root are values `M_NF` gives `g(…)` rests only on the contract's assumption that
/// such an equation is a theorem of the executable ones.
/// An overloaded production is never fixed here: the overload axioms equate `g(inj(x))` with
/// `inj(l(x))`, which a match modulo those axioms reaches through another root. While the check
/// runs the gate admits nothing, so the check's own verdicts do not depend on this reading.
pub(crate) struct ScannedPatterns<'d>(pub &'d BackendDefinition);

impl NormalForms for ScannedPatterns<'_> {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        let TermKind::Application { symbol, .. } = application.kind() else {
            return None;
        };
        if self.0.overloads().is_overloaded(&symbol.name)
            && !crate::confluence::switches::active().root_read_overloaded_patterns
        {
            return None;
        }
        self.0
            .value_claims()
            .admit_at(self.0, &term_index(application), GateSite::EquationHead)
            .map(NormalEvidence::scanned_pattern)
    }
}

/// The subject side of the instance-normal scan's syntactic unification test: holds the
/// precondition that every immediate subterm of the scanned subject is instance-normal, and
/// answers for every equation-head application met on that side, which is the subject or one of
/// its subterms. The subject's own root is the root the scanned equation is tried on, which the
/// equation's left-hand side rewrites as it stands; a proper subterm of the subject lies inside
/// an instance-normal immediate subterm, hence is instance-normal. Built only from a
/// [`NormalArguments`], which only the scan mints; it holds no [`InstanceNormal`].
pub(crate) struct InheritedFromArguments<'t>(pub NormalArguments<'t>);

impl NormalForms for InheritedFromArguments<'_> {
    fn evidence(&mut self, application: &Term) -> Option<NormalEvidence> {
        // A proper subterm is never the same handle as the term that contains it.
        Some(NormalEvidence(if application.ptr_eq(self.0.subject()) {
            Source::ScannedSubject
        } else {
            Source::InstanceNormal
        }))
    }
}

/// A root that is the root of every value its term denotes. Built only by the two classifier
/// entry points.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Fixed<'t> {
    term: &'t Term,
    root: FixedRoot,
}

impl<'t> Fixed<'t> {
    /// The classified term.
    #[must_use]
    pub(crate) fn term(self) -> &'t Term {
        self.term
    }

    /// The kind of the fixed root.
    #[must_use]
    pub(crate) fn root(self) -> FixedRoot {
        self.root
    }
}

/// The kind of a fixed root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FixedRoot {
    DomainValue,
    Injection,
    Collection(CollectionKind),
    FreeConstructor,
    /// An equation-head application with evidence that it is a normal form on every instance,
    /// or a left-hand side read as written.
    EquationHead(NormalEvidence),
}

/// A root that does not fix the root of the values its term denotes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Open {
    Variable,
    And,
    /// A function application. Equal applications need not have equal arguments: a declared
    /// `injective{}()` is read as no injectivity: at a function without `anywhere{}()` the row
    /// `injective-attribute-meaning` (kk:t493) does not reach it and krust reads nothing from it,
    /// and beside `anywhere{}()` the row's decided unique-output states only that each
    /// application has exactly one value, so it never makes two applications comparable by their
    /// arguments.
    Function {
        refutable_arguments: bool,
    },
    /// An equation head read up to equations, or read as a value without evidence.
    EquationHead,
    /// No declaration or normal-form evidence individuates the application.
    Uninterpreted,
}

/// The classification of a root.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Head<'t> {
    Fixed(Fixed<'t>),
    Open(Open),
    /// A macro or alias application: preprocessing should have replaced it, so its value is not
    /// described by the definition. Each consumer decides it in an arm of its own.
    Residual,
}

/// Classify a left-hand side under `reading`. Never consults evidence: an equation-head root is
/// fixed as written ([`PatternReading::AsWritten`]) or open up to equations
/// ([`PatternReading::UpToEquations`]).
#[inline]
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn classify_pattern(reading: PatternReading, term: &Term) -> Head<'_> {
    classify(term, || match reading {
        PatternReading::AsWritten => Some(NormalEvidence(Source::AsWritten)),
        PatternReading::UpToEquations => None,
    })
}

/// Classify a subject or operand as the value it denotes, or an equation's left-hand side read
/// as the values it denotes with the oracle [`RecordedPatterns`], or read by the roots the
/// instance-normal scan fixes with the oracle [`ScannedPatterns`]. Asks `normal` for evidence only
/// for an equation-head root, and only once. Evidence of a left-hand side's reading
/// ([`PatternReading::AsWritten`]) says nothing about a value, so an oracle that hands it back
/// leaves the root open.
#[inline]
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn classify_value<'t, N: NormalForms + ?Sized>(
    term: &'t Term,
    normal: &mut N,
) -> Head<'t> {
    classify(term, || {
        let evidence = normal.evidence(term);
        debug_assert!(
            evidence.is_none_or(|evidence| evidence.0 != Source::AsWritten),
            "a value is not read as written"
        );
        evidence.filter(|evidence| evidence.0 != Source::AsWritten)
    })
}

/// The one table from a root's shape to its classification; `equation_head` supplies the
/// evidence for an equation-head root.
#[inline]
#[deny(clippy::wildcard_enum_match_arm)]
fn classify(term: &Term, equation_head: impl FnOnce() -> Option<NormalEvidence>) -> Head<'_> {
    let fixed = |root| Head::Fixed(Fixed { term, root });
    match term.shape() {
        Shape::Variable => Head::Open(Open::Variable),
        Shape::And => Head::Open(Open::And),
        Shape::DomainValue => fixed(FixedRoot::DomainValue),
        Shape::Injection => fixed(FixedRoot::Injection),
        Shape::Collection(kind) => fixed(FixedRoot::Collection(kind)),
        Shape::Application(role) => match role {
            HeadRole::FreeConstructor => fixed(FixedRoot::FreeConstructor),
            HeadRole::EquationHead => match equation_head() {
                Some(evidence) if evidence.fixes(term) => fixed(FixedRoot::EquationHead(evidence)),
                Some(_) | None => Head::Open(Open::EquationHead),
            },
            HeadRole::Function {
                refutable_arguments,
                ..
            } => Head::Open(Open::Function {
                refutable_arguments,
            }),
            HeadRole::Residual => Head::Residual,
            HeadRole::Uninterpreted | HeadRole::Plain => Head::Open(Open::Uninterpreted),
        },
    }
}

/// Two fixed roots compared by root alone: the single table of "distinct fixed roots denote
/// distinct values".
#[derive(Clone, Copy, Debug)]
pub(crate) enum RootComparison<'t> {
    /// Different symbols of two applications, or sort arguments that no instance of their sort
    /// variables makes one; an application against a domain value, an injection or a
    /// collection; a domain value against an injection or a collection; an injection against a
    /// collection; two collections of different kinds.
    Distinct(RootsDiffer<'t>),
    /// One symbol name whose sort arguments are one only on some instances of their sort
    /// variables (`matching::SortRelation::Open`): `f{S}` against `f{T}`. The roots are one
    /// root exactly where the instance makes them so, which neither side fixes.
    OpenSortArguments,
    /// One free symbol, equal sort arguments, equal arity: the two values are equal exactly
    /// when the arguments are.
    SameApplication(SameApplication<'t>),
    /// One symbol name and equal sort arguments, different arity: an ill-formed pair.
    ArityMismatch,
    /// Two domain values: compared by sort and value.
    DomainValues,
    /// Two injections: compared by their sorts and operands.
    Injections,
    /// Two collections of one kind: compared as collection values.
    Collections(CollectionKind),
}

/// Compare two fixed roots. Each side is matched on its own, so every pair of root kinds is
/// named.
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn compare_roots<'t>(left: Fixed<'t>, right: Fixed<'t>) -> RootComparison<'t> {
    let differ = RootComparison::Distinct(RootsDiffer::new(left.term, right.term));
    match left.root {
        FixedRoot::DomainValue => match right.root {
            FixedRoot::DomainValue => RootComparison::DomainValues,
            FixedRoot::Injection
            | FixedRoot::Collection(_)
            | FixedRoot::FreeConstructor
            | FixedRoot::EquationHead(_) => differ,
        },
        FixedRoot::Injection => match right.root {
            FixedRoot::Injection => RootComparison::Injections,
            FixedRoot::DomainValue
            | FixedRoot::Collection(_)
            | FixedRoot::FreeConstructor
            | FixedRoot::EquationHead(_) => differ,
        },
        FixedRoot::Collection(kind) => match right.root {
            FixedRoot::Collection(other) if other == kind => RootComparison::Collections(kind),
            FixedRoot::Collection(_)
            | FixedRoot::DomainValue
            | FixedRoot::Injection
            | FixedRoot::FreeConstructor
            | FixedRoot::EquationHead(_) => differ,
        },
        FixedRoot::FreeConstructor | FixedRoot::EquationHead(_) => match right.root {
            FixedRoot::FreeConstructor | FixedRoot::EquationHead(_) => compare_applications(
                left.term,
                right.term,
                matches!(left.root, FixedRoot::FreeConstructor),
            )
            .unwrap_or(differ),
            FixedRoot::DomainValue | FixedRoot::Injection | FixedRoot::Collection(_) => differ,
        },
    }
}

/// Two applications with fixed roots: `None` when their symbols differ, or their sort arguments
/// on every instance of their sort variables. `free` where the left root is a free
/// constructor's, which one symbol makes the right root's too.
fn compare_applications<'t>(
    left: &'t Term,
    right: &'t Term,
    free: bool,
) -> Option<RootComparison<'t>> {
    let (
        TermKind::Application {
            symbol: left_symbol,
            sort_arguments: left_sorts,
            arguments: left_arguments,
        },
        TermKind::Application {
            symbol: right_symbol,
            sort_arguments: right_sorts,
            arguments: right_arguments,
        },
    ) = (left.kind(), right.kind())
    else {
        unreachable!("a free-constructor or equation-head root is an application");
    };
    if left_symbol.name != right_symbol.name {
        return None;
    }
    match sort_list_relation(left_sorts, right_sorts) {
        SortRelation::Equal => {}
        SortRelation::Distinct => return None,
        SortRelation::Open => return Some(RootComparison::OpenSortArguments),
    }
    Some(if left_arguments.len() != right_arguments.len() {
        RootComparison::ArityMismatch
    } else {
        RootComparison::SameApplication(SameApplication {
            left: left_arguments,
            right: right_arguments,
            free_constructor: free.then_some(&**left_symbol),
        })
    })
}

/// Witness that the roots of two classified terms differ. It borrows the two compared terms in
/// every build; debug builds keep the borrowed handles, for [`RootsDiffer::release`] to record
/// which allocations were compared, and release builds, which check nothing, make it zero-sized.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RootsDiffer<'t> {
    #[cfg(debug_assertions)]
    left: &'t Term,
    #[cfg(debug_assertions)]
    right: &'t Term,
    borrow: PhantomData<&'t Term>,
}

impl<'t> RootsDiffer<'t> {
    /// The witness for two terms whose roots [`compare_roots`] found distinct.
    fn new(left: &'t Term, right: &'t Term) -> Self {
        #[cfg(not(debug_assertions))]
        let _ = (left, right);
        Self {
            #[cfg(debug_assertions)]
            left,
            #[cfg(debug_assertions)]
            right,
            borrow: PhantomData,
        }
    }

    /// The witness without its borrow of the two compared terms, so that their owner can move
    /// its handles of them into [`HeadClash::new`]: a borrowing witness would keep the owner
    /// from moving the handles it borrows, and cloning them instead would cost two reference
    /// count updates per refutation, the common outcome of a rule attempt. Debug builds keep
    /// which allocations were compared, and `HeadClash::new` checks that it is given those.
    #[must_use]
    pub(crate) fn release(self) -> ReleasedRoots {
        ReleasedRoots {
            #[cfg(debug_assertions)]
            compared: (allocation(self.left), allocation(self.right)),
        }
    }
}

/// A [`RootsDiffer`] whose borrow has ended ([`RootsDiffer::release`]): the roots of two terms,
/// which the holder owns, differ. Built only from a `RootsDiffer`; zero-sized in release
/// builds.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ReleasedRoots {
    /// The allocations of the two compared terms, left first.
    #[cfg(debug_assertions)]
    compared: (usize, usize),
}

/// The address of a term's allocation, which every handle of the term shares.
#[cfg(debug_assertions)]
fn allocation(term: &Term) -> usize {
    std::sync::Arc::as_ptr(&term.0).addr()
}

/// The argument slices of two applications of one symbol with equal sort arguments and arity
/// that are apart wherever a pair of their arguments is: of one free symbol, by a fixed root
/// ([`compare_roots`]), or of one symbol a written sentence states one way
/// ([`Self::of_stated_one_way`]).
#[derive(Clone, Copy, Debug)]
pub(crate) struct SameApplication<'t> {
    left: &'t [Term],
    right: &'t [Term],
    /// The symbol, where the two roots are a free constructor's: their arguments decide them by
    /// its injectivity, whose ground an apartness lifted through them records
    /// ([`Apart::through_argument`]). `None` for a certified equation head, a symbol stated one
    /// way and one whose one way rests on `injective{}()`.
    free_constructor: Option<&'t super::Symbol>,
}

impl<'t> SameApplication<'t> {
    /// The argument pairs, left argument first, in argument order.
    pub(crate) fn pairs(self) -> impl Iterator<Item = (&'t Term, &'t Term)> {
        self.left.iter().zip(self.right)
    }

    /// Two applications of one symbol, with equal sort arguments and arity, that a written
    /// sentence of the definition states one way: form F3 of `k_rust_kore::kore::stated_facts`,
    /// `\implies(\and(f(X̄), f(Ȳ)), f(\and(X1, Y1), ..., \and(Xn, Yn)))`, which the load records
    /// in the symbol's [`super::StatedSymbolFacts`]. By the meaning of implication and
    /// conjunction (introduction-to-matching-logic.tex:732-736) every element of both `f(x̄)`
    /// and `f(ȳ)` is one of `f` at the meets of the arguments, and an application denotes the
    /// union of its values at its arguments' elements (tex:704-715), so it is empty where one
    /// argument is: `f(s̄)` and `f(t̄)` share no element where some `si` and `ti` share none.
    /// The sentence says nothing of how many elements an application denotes, and this needs
    /// nothing of it. A symbol of no argument is one way with no sentence, and has no argument
    /// pair to decide. Read only as stated: a symbol no sentence states one way is no source of
    /// argument pairs here, whatever its name or attributes.
    #[must_use]
    pub(crate) fn of_stated_one_way(left: &'t Term, right: &'t Term) -> Option<Self> {
        let (
            TermKind::Application {
                symbol: left_symbol,
                sort_arguments: left_sorts,
                arguments: left_arguments,
            },
            TermKind::Application {
                symbol: right_symbol,
                sort_arguments: right_sorts,
                arguments: right_arguments,
            },
        ) = (left.kind(), right.kind())
        else {
            return None;
        };
        (left_symbol.name == right_symbol.name
            && left_symbol.attributes.stated_facts().one_way()
            && sort_list_relation(left_sorts, right_sorts) == SortRelation::Equal
            && left_arguments.len() == right_arguments.len())
        .then_some(Self {
            left: left_arguments,
            right: right_arguments,
            free_constructor: None,
        })
    }

    /// Two applications of one symbol, with equal sort arguments and arity, whose one way rests
    /// on `injective{}()` alone (`super::SymbolAttributes::one_way_rests_on_injective_attribute`):
    /// the no confusion of the symbol with itself that kk:t493's default
    /// `injectivity-unless-equated` states where no equation of the theory has the symbol's
    /// application as its left side, the pattern of form F3 ([`Self::of_stated_one_way`]), so
    /// they are apart wherever a pair of their arguments is. The test is of the shape and the
    /// symbol only and asks nothing: a caller that concludes from the pair asks the reading
    /// (`open_point::rests_on_injectivity_unless_equated`).
    #[must_use]
    pub(crate) fn of_injective_attribute(left: &'t Term, right: &'t Term) -> Option<Self> {
        let (
            TermKind::Application {
                symbol: left_symbol,
                sort_arguments: left_sorts,
                arguments: left_arguments,
            },
            TermKind::Application {
                symbol: right_symbol,
                sort_arguments: right_sorts,
                arguments: right_arguments,
            },
        ) = (left.kind(), right.kind())
        else {
            return None;
        };
        (left_symbol
            .attributes
            .one_way_rests_on_injective_attribute()
            && left_symbol.name == right_symbol.name
            && sort_list_relation(left_sorts, right_sorts) == SortRelation::Equal
            && left_arguments.len() == right_arguments.len())
        .then_some(Self {
            left: left_arguments,
            right: right_arguments,
            free_constructor: None,
        })
    }
}

/// The items of two ground lists, each written in full (no middle: `.List`, or `ListItem`s
/// joined by `_List_`), of one sort that passes kk:t405-hook-attribute [ruling.kore] (2)'s test
/// of a library List sort: hooked `LIST.List`, its element symbol declared at `SortKItem{}`.
///
/// At such a sort kk:t34-collection-values [ruling.kore] (2) holds its sentences (c): two
/// written lists of `n` and `m` items, `Tn(E1, ..., En)` and `Tm(F1, ..., Fm)`, have no element
/// in common where `n` and `m` differ, and where they are equal only where `E1 = F1`, ...,
/// `En = Fn` all hold: the same items in the same order. That is K's text: the List sort is an
/// ordered collection that may contain duplicate elements (domains.md:919), `.List` the list
/// with zero elements (935), `ListItem` the list of one element (943-946), and `_List_` their
/// concatenation, total and associative with unit `.List` (930), so a list is the finite
/// sequence of its items (kk:t34-collection-values [ruling] reason (3)). The items are compared
/// as the values they denote, by the caller's own comparison, never by their spelling.
///
/// Scope, not evidence: a list with a middle (a variable or an application of the concat symbol
/// whose length is not written) has no written length, and a list that is not ground
/// (`Term::concrete_after_normalization`: a variable, or a function application whose value is
/// not computed, below it) is left to the comparisons that read it through its parts. A List
/// sort whose element symbol takes another sort than `SortKItem{}` does not pass the test, and
/// whether the sentences hold there is kk:t207-hook-result-sort's point, which nothing here
/// reads.
#[derive(Clone, Copy, Debug)]
pub(crate) struct WrittenLists<'t> {
    left: &'t super::Items<Term>,
    right: &'t super::Items<Term>,
}

impl<'t> WrittenLists<'t> {
    /// The items of `left` and `right` where both are such lists of one sort.
    #[must_use]
    pub(crate) fn of(left: &'t Term, right: &'t Term) -> Option<Self> {
        let written = |term: &'t Term| match term.kind() {
            TermKind::List {
                definition,
                heads,
                rest: None,
            } if definition
                .element_sort
                .is_builtin(k_rust_kore::names::BuiltinSort::KItem)
                && term.concrete_after_normalization() =>
            {
                Some((definition, heads))
            }
            _ => None,
        };
        let ((left_definition, left), (right_definition, right)) =
            (written(left)?, written(right)?);
        (left_definition == right_definition).then_some(Self { left, right })
    }

    /// Whether the two lists have one length.
    #[must_use]
    pub(crate) fn same_length(self) -> bool {
        self.left.len() == self.right.len()
    }

    /// The item pairs at one position, left item first, in order; for two lists of one length,
    /// every position of both.
    pub(crate) fn pairs(self) -> impl Iterator<Item = (&'t Term, &'t Term)> {
        self.left.iter().zip(self.right.iter())
    }

    /// The item pair at `index`, if both lists have one there.
    #[must_use]
    pub(crate) fn get(self, index: usize) -> Option<(&'t Term, &'t Term)> {
        self.left.get(index).zip(self.right.get(index))
    }
}

/// Two terms whose roots differ, so that no value of one is a value of the other.
///
/// The fields are private and the constructors belong to the backend: a caller outside the
/// crate can read a clash but not build one.
///
/// ```compile_fail
/// use k_rust_backend::term::{Term, head::HeadClash};
/// fn clash(left: Term, right: Term) -> Option<HeadClash> {
///     Some(HeadClash { left, right })
/// }
/// ```
///
/// ```
/// use k_rust_backend::term::{Term, head::HeadClash};
/// fn clash(left: Term, right: Term) -> Option<HeadClash> {
///     let _ = (left, right);
///     None
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeadClash {
    left: Term,
    right: Term,
}

impl HeadClash {
    /// The first term of the clash.
    #[must_use]
    pub fn left(&self) -> &Term {
        &self.left
    }

    /// The second term of the clash.
    #[must_use]
    pub fn right(&self) -> &Term {
        &self.right
    }

    /// The two terms, first then second.
    #[must_use]
    pub fn into_terms(self) -> (Term, Term) {
        (self.left, self.right)
    }

    /// The clash `compare_roots` found between two fixed roots. Moves the owned handles the
    /// caller already holds for the two classified terms, which the released witness no longer
    /// borrows.
    #[must_use]
    pub(crate) fn new(witness: ReleasedRoots, left: Term, right: Term) -> Self {
        #[cfg(debug_assertions)]
        assert_eq!(
            witness.compared,
            (allocation(&left), allocation(&right)),
            "a head clash holds the terms its witness compared"
        );
        #[cfg(not(debug_assertions))]
        let _ = witness;
        Self { left, right }
    }

    /// A free constructor's application against an anywhere production's whose root is not
    /// fixed, in one bounded class of side roots, whose root forms are apart
    /// ([`anywhere_forms_apart`]); or against an implication subject's anywhere production whose
    /// root is fixed, which the root policy compares by no root, apart by root classes or root
    /// forms. The forms close over every step the class's anywhere
    /// equations take, and no other equation heads a member of a bounded class, so no instance
    /// of the production's term is another form: the refutation holds under kk:t818's
    /// `congruence-apart` (with what [`anywhere_forms_apart`] says it rests on beside), asked
    /// when the match concludes, and reads no rigidity of the production's normal forms.
    #[must_use]
    pub(crate) fn anywhere_forms(left: Term, right: Term) -> Self {
        Self { left, right }
    }

    /// A clash between an application of an overloaded production and another root, in either
    /// order, where the overloaded side is not fixed under its reading. It holds only because an
    /// overloaded production has no equations besides its overload equations, which the backend
    /// does not check (open question Q2 of the classifier's design).
    #[must_use]
    pub(crate) fn overload_family(left: Term, right: Term) -> Self {
        debug_assert!(
            matches!(left.shape(), Shape::Application(_))
                || matches!(right.shape(), Shape::Application(_)),
            "an overload clash has an application on one side"
        );
        Self { left, right }
    }

    /// A clash between two applications whose symbols a written sentence states apart
    /// ([`Apart::of_stated_symbols`], form F2): the text's theory, no reading of an attribute,
    /// so the clash holds in every reading.
    #[must_use]
    pub(crate) fn stated_symbols(_witness: Apart, left: Term, right: Term) -> Self {
        Self { left, right }
    }

    /// A clash between applications of two different least productions of one overload family,
    /// which kk:t407-overload-uncovered's reading `overload-equal` separates where the family is
    /// closed under meets; built only after the caller asked that reading
    /// (`open_point::separates_overload_family`).
    #[must_use]
    pub(crate) fn least_members(left: Term, right: Term) -> Self {
        Self { left, right }
    }

    /// A clash between applications of two productions of one overload family whose lifts,
    /// each through a written overload axiom, are applications of one production a written
    /// sentence states one way, at a pair of arguments that is apart (the matcher's
    /// `written_lifts_apart`). By a settled kk:t401-inj-ctor-distinct (1) or (2), a written
    /// no-confusion sentence, or two free constructors no sentence equates, the clash holds in
    /// every reading. Where the pair is apart only by kk:t396's `constructors-unless-equated`,
    /// the matcher holds the clash back on that reading (k-rust-a8's rulings Q-O2 and Q-O3 of
    /// 2026-12-04).
    #[must_use]
    pub(crate) fn written_lifts(left: Term, right: Term) -> Self {
        Self { left, right }
    }

    /// A clash between a residual macro or alias root and another root, in either order. A
    /// residual application's value is its unknown expansion, so the clash holds only because
    /// the executable boundary rejects such terms first (open question Q3 of the classifier's
    /// design).
    #[must_use]
    pub(crate) fn residual_root(left: Term, right: Term) -> Self {
        let residual = Shape::Application(HeadRole::Residual);
        debug_assert!(
            left.shape() == residual || right.shape() == residual,
            "a residual clash has a macro or alias root on one side"
        );
        Self { left, right }
    }
}

/// The pair-level route of two domain values of different texts whose separation rests on a
/// reading: every site that would separate two domain values by their texts (apartness, `==K`,
/// the matcher, the unifier, the rule index) asks [`Self::of_domain_values`] first and, for a
/// pair it names, decides only through [`Self::separates`], after every pair that decides in
/// every reading had its chance.
///
/// The variants are ordered by the preference of a search that met several: a pair that a
/// reading may separate comes before one that no reading separates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ReadingPair {
    /// Two hookless literals ([`Term::holds_hookless_literal`]): they share no element under
    /// sentence (a) of kk:t440-hookless-token-dv, read through `crate::hookless`.
    HooklessTexts,
    /// The two zero tokens of one Float format (`float_class::FloatPair::ZeroSigns`): two
    /// values under `written-sign`, the default of `float-zero-literal-sign`
    /// (kk:t290-float-literal-neg-zero), and possibly one zero under its `rest`.
    FloatZeroSigns,
    /// A Float pair with an above-range side (`float_class::FloatPair::AboveRange`): such a
    /// literal names no value under `rest`, the decided reading of `float-literal-above-range`
    /// (kk:t90-float-literal-forms, `out-of-range-literal`), and the pair is two values under
    /// krust's pick `overflow-to-infinity`, which alone separates it.
    FloatAboveRange,
    /// kk:t764-array-sort's pair (`term::array_pair`): two applications of `Array`'s constructor
    /// that are `makeArray(2, 0)` and `makeArray(2, 0) [ 0 <- 0 ]`, `arr(.List, 2, 0)` and
    /// `arr(ListItem(0), 2, 0)`. Not a pair of domain values, but routed as one: arr's
    /// no-confusion instance at the pair is held open, so the two are apart only under
    /// `representations`, and the registry's decided `rest` of array-value-identity leaves them
    /// one element or two in each interpretation, apart in none of the work's answers.
    ArrayRepresentations,
    /// A Float pair with an above-range side that `overflow-to-infinity` reads as one infinity
    /// (`float_class::FloatPair::AboveRangeOneInfinity`): no reading separates it.
    FloatAboveRangeOneInfinity,
}

/// The routes of [`ReadingPair`] an answer rests on together: it holds where the work takes
/// the reading of each ([`Self::read_all`]), and in every reading where there is none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct ReadingPairs(u8);

impl ReadingPairs {
    /// The answer resting on `pair` alone.
    #[must_use]
    pub(crate) fn of(pair: ReadingPair) -> Self {
        Self(1 << pair as u8)
    }

    /// The answer resting on these and on `other`'s.
    #[must_use]
    pub(crate) fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Whether the answer rests on no reading.
    #[must_use]
    pub(crate) fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether no pair that no reading separates is among them (an above-range pair that
    /// `overflow-to-infinity` reads as one infinity).
    #[must_use]
    pub(crate) fn without_above_range(self) -> bool {
        self.0 & Self::of(ReadingPair::FloatAboveRangeOneInfinity).0 == 0
    }

    /// Whether the work takes the reading of every route the answer rests on, asked in
    /// [`ReadingPair`]'s order and no further than the first it does not take.
    pub(crate) fn read_all(self) -> bool {
        [
            ReadingPair::HooklessTexts,
            ReadingPair::FloatZeroSigns,
            ReadingPair::FloatAboveRange,
            ReadingPair::ArrayRepresentations,
            ReadingPair::FloatAboveRangeOneInfinity,
        ]
        .into_iter()
        .filter(|pair| self.0 & Self::of(*pair).0 != 0)
        .all(|pair| pair.separates().is_some())
    }
}

std::thread_local! {
    /// How many times work on this thread took no reading of a [`ReadingPair`] where it asked
    /// ([`ReadingPair::separates`] gave `None`), and the last pair's point.
    static UNREAD_PAIR: std::cell::Cell<(u64, Option<crate::open_point::OpenPoint>)> =
        const { std::cell::Cell::new((0, None)) };
    /// Whether the work on this thread compares the two sides of an equality an equation's
    /// `ensures` states ([`EnsuresEquality`]).
    static ENSURES_EQUALITY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The comparison of the two sides of an equality an equation's `ensures` states, in a position
/// where its falsity refutes the `ensures` (through `\and` and `\or`,
/// `simplify::EnsuresPosition`), once each side was simplified: from the moment it is entered
/// until the guard drops, a clash or a decomposition of free constructors that no written
/// sentence states reads as [`ConstructorGround::AttributeOnly`], not
/// [`ConstructorGround::ReadingFree`] ([`ConstructorGround::of_clash`],
/// [`ConstructorGround::of_decomposition`]).
///
/// Such an equation `f(...) = R ensures s = t` states, where `f`'s application has a value,
/// that `s` and `t` denote one element, so the theory's own sentences speak of the two values
/// the sides reach: of the constructors that head them, and of those a decomposition of the two
/// meets below. kk:t396-ctor-attribute-alone's readings bear wherever a sentence stands against
/// a pair's no confusion (reason (4): "Where no sentence stands against it, it holds"; "the
/// test is pairwise"): under `stated-laws-only` the sentences hold in a model that makes the
/// two values one element, while the default `constructors-unless-equated` keeps the pair
/// apart where no equation's left side is headed by either constructor. So the step that
/// separates them, or that decomposes them into their arguments, rests on that reading, however
/// the sides are spelled: `\equals(d1(), d())` with `d1() = g1()` and `d() = g2()` speaks of
/// `g1` against `g2` as `\equals(g1(), d())` does (which `definition::ensures_side_heads` reads
/// at load, from the spelling). A default run records the reading, a strict run stops at
/// `constructor-attribute-meaning`, work outside a run withholds
/// ([`ConstructorGround::separates`]); the refutation's record keeps that reading as its own
/// ingredient (`simplify::found_root_bottom`, `path_facts::depends_since_beside`).
///
/// The scope is the comparison alone: the simplification of the sides, and every equation's
/// `requires` and nested `ensures` inside it, run outside it, so that no memo of their results
/// (the condition memo, the normal forms, a ground term's evaluated mark) holds a result that
/// depends on it. `kseq` and `dotk` keep [`ConstructorGround::ReadingFree`]: a kompiled text
/// writes no apartness for them and no sentence equates them, so their separation is
/// reading-free by kk:t396-ctor-attribute-alone reasons (4) and (11) (KCore and a8, ENSURESNC-3).
pub(crate) struct EnsuresEquality(bool);

impl EnsuresEquality {
    /// Enter the comparison where `within` holds, else leave the work outside it; the guard
    /// restores what held before.
    pub(crate) fn enter(within: bool) -> Self {
        Self(ENSURES_EQUALITY.replace(within))
    }

    /// Whether the work on this thread is inside the comparison.
    fn within() -> bool {
        ENSURES_EQUALITY.get()
    }
}

impl Drop for EnsuresEquality {
    fn drop(&mut self) {
        ENSURES_EQUALITY.set(self.0);
    }
}

/// A mark of the unread pair answers on this thread so far ([`unread_pair_since`]).
pub(crate) fn unread_pair_mark() -> u64 {
    UNREAD_PAIR.get().0
}

/// The point of the last pair whose reading work on this thread did not take since `mark`
/// ([`unread_pair_mark`]), `None` where it took every one it asked: what it left undecided may
/// then be decided by a reading of that point.
pub(crate) fn unread_pair_since(mark: u64) -> Option<crate::open_point::OpenPoint> {
    let (count, point) = UNREAD_PAIR.get();
    (count != mark).then_some(point).flatten()
}

/// The unread pair answers since `mark` ([`unread_pair_mark`]) and the last one's point, `None`
/// where there were none: what [`note_unread_pairs`] counts again.
pub(crate) fn unread_pairs_since(mark: u64) -> Option<(u64, Option<crate::open_point::OpenPoint>)> {
    let (count, point) = UNREAD_PAIR.get();
    let count = count.wrapping_sub(mark);
    (count != 0).then_some((count, point))
}

/// Count unread pair answers again ([`unread_pairs_since`]), as work answering equally would (a
/// memo serving work that left them, `simplify::scan`'s sibling memo).
pub(crate) fn note_unread_pairs((count, point): (u64, Option<crate::open_point::OpenPoint>)) {
    UNREAD_PAIR.set((UNREAD_PAIR.get().0.wrapping_add(count), point));
}

/// Evidence that the work took the reading separating a [`ReadingPair`]: minted only by
/// [`ReadingPair::separates`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct PairRead(());

impl ReadingPair {
    /// The route of two domain values whose texts differ, `None` where they are separated in
    /// every reading of one sort (or are not two domain values of different texts). Sorts are
    /// the caller's: two values of sorts that no instance makes one are apart whatever this
    /// says.
    #[must_use]
    pub(crate) fn of_domain_values(left: &Term, right: &Term) -> Option<Self> {
        let (
            TermKind::DomainValue {
                value: left_value, ..
            },
            TermKind::DomainValue {
                value: right_value, ..
            },
        ) = (left.kind(), right.kind())
        else {
            return None;
        };
        if left_value == right_value {
            return None;
        }
        if left.holds_hookless_literal() || right.holds_hookless_literal() {
            return Some(Self::HooklessTexts);
        }
        if !left.holds_reading_float() && !right.holds_reading_float() {
            return None;
        }
        let (Ok(left_text), Ok(right_text)) = (left_value.as_utf8(), right_value.as_utf8()) else {
            return None;
        };
        match super::float_class::FloatPair::of_canonical(left_text, right_text) {
            super::float_class::FloatPair::Apart => None,
            super::float_class::FloatPair::ZeroSigns => Some(Self::FloatZeroSigns),
            super::float_class::FloatPair::AboveRange => Some(Self::FloatAboveRange),
            super::float_class::FloatPair::AboveRangeOneInfinity => {
                Some(Self::FloatAboveRangeOneInfinity)
            }
        }
    }

    /// The open point the pair's separation reads.
    #[must_use]
    pub(crate) fn point(self) -> crate::open_point::OpenPoint {
        use crate::open_point::OpenPoint;
        match self {
            Self::HooklessTexts => OpenPoint::HOOKLESS_TOKEN_LITERAL,
            Self::FloatZeroSigns => OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
            Self::FloatAboveRange | Self::FloatAboveRangeOneInfinity => {
                OpenPoint::FLOAT_LITERAL_ABOVE_RANGE
            }
            Self::ArrayRepresentations => OpenPoint::ARRAY_VALUE_IDENTITY,
        }
    }

    /// The evidence that the work takes the reading separating the pair, `None` where it takes
    /// none, which leaves the pair undecided. The point is answered as `crate::open_point::answer`
    /// says: a default-mode run takes the registry's choice and records it, a strict run stops
    /// (the `open(<parameter>)` halt), and work no run answers with withholds.
    ///
    /// - Hookless literals: `distinct-elements` separates them (`crate::hookless::decides`).
    /// - Two zero tokens: `written-sign` names two zeros, so they are apart where it is taken.
    /// - An above-range side: `rest`, the row's choice, names no value for it. A default-mode run
    ///   takes krust's own pick `overflow-to-infinity` (`open_point::chosen_or_picked`), which
    ///   reads the literal as the infinity of its format and sign, and records it: the pair is
    ///   apart there where the two infinities or values differ ([`Self::FloatAboveRange`]), and
    ///   undecided where they are one infinity ([`Self::FloatAboveRangeOneInfinity`]), which the
    ///   term layer does not identify. A strict run stops there, and work in no scope withholds.
    ///   Two literals of one stored text are one term and ask no reading.
    /// - kk:t764-array-sort's pair: `representations` separates it, where a run names that
    ///   reading; the registry's decided `rest` separates nothing, and is taken and recorded in
    ///   default mode, a strict run stopping there (`open_point::separates_array_pair`).
    ///
    /// While the definedness walk computes a collection's key pairs for its cache, the ask is
    /// recorded with its answer and the counters it moved (`definedness::pair_cache`), so that a
    /// later walk of the same node asks it again in the same order rather than redoing the pairs.
    pub(crate) fn separates(self) -> Option<PairRead> {
        let ask = crate::definedness::pair_cache::ask_starts();
        let read = self.read();
        if read.is_none() {
            UNREAD_PAIR.set((UNREAD_PAIR.get().0.wrapping_add(1), Some(self.point())));
        }
        if let Some(ask) = ask {
            crate::definedness::pair_cache::ask_ends(ask, self, read.is_some());
        }
        read
    }

    /// [`Self::separates`] before it notes an unread answer.
    fn read(self) -> Option<PairRead> {
        use crate::open_point::{
            self, Answer, OVERFLOW_TO_INFINITY, ParameterReading, WRITTEN_SIGN,
        };
        match self {
            Self::HooklessTexts => crate::hookless::decides().map(|_| PairRead(())),
            Self::FloatZeroSigns => {
                let point = self.point();
                (open_point::answer(point, &[ParameterReading::of(point, WRITTEN_SIGN)])
                    == Answer::Read)
                    .then_some(PairRead(()))
            }
            Self::FloatAboveRange | Self::FloatAboveRangeOneInfinity => {
                let point = self.point();
                let reading = open_point::chosen_or_picked(point, false, OVERFLOW_TO_INFINITY);
                let read = open_point::answer_readings(point, &[reading]) == Answer::Read;
                (self == Self::FloatAboveRange && read && reading == Some(OVERFLOW_TO_INFINITY))
                    .then_some(PairRead(()))
            }
            Self::ArrayRepresentations => {
                open_point::separates_array_pair().then_some(PairRead(()))
            }
        }
    }
}

/// How a separation that rests on the no confusion of free constructors (distinctness of two
/// constructors, or one constructor's injectivity) is stated, ordered from the text's own
/// sentences to the attribute's reading alone, so that a route rests on its weakest step
/// ([`Apart::constructor_ground`]).
///
/// kk:t396-ctor-attribute-alone asks what `constructor{}()` states where no written sentence
/// does (ruling a8, 2026-11-30): a sentence of the theory states what it states, and the reading
/// bears only where none decides the pair.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ConstructorGround {
    /// A written sentence of the theory states it, recorded at load in the symbols'
    /// [`super::StatedSymbolFacts`] (`k_rust_kore::kore::stated_facts`, which reads no erratum
    /// and no named silence): form F2 for two different constructors
    /// ([`super::StatedSymbolFacts::apart_from`]), form F3 for one constructor's decomposition
    /// ([`super::StatedSymbolFacts::one_way`]). kompile writes both, tagged `constructor{}()`, for
    /// every constructor it declares. No reading is taken.
    WrittenAxiom,
    /// No sentence states it, but every reading of kk:t396 gives it. Where no sentence of the
    /// theory equates a `c`-term with a `d`-term, `c` and `d` two symbols of one sort that carry
    /// `constructor{}()`, the attribute states under every reading that no element is both, and
    /// where none equates two `c`-terms, that `c` is injective
    /// (krs/semantics/kore/texts/t396-ctor-attribute-alone/entry.toml, reason (4), "Where no
    /// sentence stands against it, it holds"; the readings part only where such a sentence
    /// stands, and on no junk). A free constructor ([`HeadRole::FreeConstructor`]) heads the
    /// left side of no equation of the theory that is no claim
    /// (`SymbolAttributes::constructor_equated`); where, beyond that, it carries no `unit{}()`
    /// (`SymbolAttributes::unit_law`) and no such sentence equates it with a variable of its
    /// sort (`SymbolAttributes::equated_with_variable`), this is the ground of a clash of two such
    /// constructors, or one's decomposition, with no written sentence:
    /// `kseq` and `dotk` in a kompiled text, and every free constructor of a hand-written text
    /// without the sentences, two applications of one parametric name at distinct sort
    /// arguments included (two symbols that carry the attribute, reason (4)'s pairwise test;
    /// the corrected ruling a8 of 2026-12-01 is that the readings agree wherever no sentence
    /// equates). No reading is taken.
    ReadingFree,
    /// Only `constructor{}()`'s reading `constructors-unless-equated` gives it, where the
    /// readings of kk:t396 part and the default states the separation: the clash or the
    /// decomposition of a free constructor a written sentence equates with a variable of its
    /// sort (`SymbolAttributes::equated_with_variable`; it heads no left side, so the default
    /// keeps its no confusion). A constructor against a domain value or a collection is not
    /// one: no reading of kk:t396 speaks of that pair ([`Self::Unstated`]). A constructor
    /// against an injection is none of these: kk:t401-inj-ctor-distinct is settled (ruling a8),
    /// so where its convention parts them that leaf reads nothing ([`ApartLeaf::Injection`]),
    /// and elsewhere the pair is [`Self::Unstated`] ([`Apart::of_roots`]).
    AttributeOnly,
    /// Not kk:t396's: a free constructor's application against a normal-form application of a
    /// production kk:t818-kore-anywhere-apart speaks of ([`anywhere_production_clash`]). Its row
    /// `kore-anywhere-apart` gives the separation under its decided default
    /// `congruence-apart` (the congruence the anywhere equations generate relates the
    /// production's normal form to no constructor's term), and `written-only` does not
    /// ([`crate::open_point::rests_on_congruence_apart`]: recorded in default mode, a stop in
    /// strict mode, withheld outside a run). A route that also rests on
    /// [`Self::AttributeOnly`] would need both readings, which one ground cannot ask, so
    /// [`Self::weakest`] reads it as [`Self::Unstated`]: undecided, which holds in
    /// every reading.
    ///
    /// The scope this reads is [`super::SymbolAttributes::anywhere_production`]'s: a symbol
    /// that writes neither `function{}()` (whatever `value-production{}()` masks of it) nor
    /// `constructor{}()`, heading equations carrying the axiom attribute `anywhere{}()`, none
    /// with a requires clause. kk:t818 (7)
    /// also bounds the symbols of those equations' sides (no function symbol, no
    /// assoc/comm/idem/unit or overload); that check is not made here yet.
    AnywhereCongruence,
    /// Not kk:t396's: a clash of two symbols that carry `constructor{}()`, of one sort, where a
    /// root is a member of an overload family that kk:t407-overload-uncovered rules
    /// (constructor productions only), named among the arguments of a `symbol-overload{}()`
    /// attribute, and no written sentence states the two apart. No reading of kk:t396 states a
    /// member's no confusion (krs/semantics/kore/texts/t396-ctor-attribute-alone/entry.toml,
    /// the reason "No reading states the no confusion of a member of an overload family",
    /// k-rust-a8 2026-12-04): a member's distinctness from the family's other members and from
    /// the sort's other constructors is kk:t407's point. Its reading `overload-equal`, the pick
    /// where every family crossed is closed under meets (`not_meet_closed` false), separates
    /// the pair: a default run records it and a strict run stops there.
    /// `overload-equal-covered-only`, the pick elsewhere, states nothing of the pair, so it is
    /// undecided ([`crate::open_point::separates_overload_family`], asked by
    /// [`Self::separates`]). A route that also rests on another row's reading
    /// ([`Self::AttributeOnly`], [`Self::AnywhereCongruence`]) would need both, which one
    /// ground cannot ask, so [`Self::weakest`] reads it as [`Self::Unstated`]. A member of a
    /// family no reading of kk:t407 rules (one with a production declared `function{}()`) is
    /// [`Self::Unstated`], and so is a member against a symbol that does not carry
    /// `constructor{}()`, as before.
    OverloadMember {
        /// Whether some family a member root of the pair belongs to is not closed under meets
        /// ([`crate::definition::FamilyClosure::NotMeetClosed`]), so the weaker of two such
        /// grounds is the greater, as [`Self`]'s order puts every weaker step.
        not_meet_closed: bool,
        /// Whether some family a member root of the pair belongs to is not clean
        /// (`SymbolAttributes::overload_family_clean`): then no reading separates the pair
        /// ([`crate::open_point::separates_overload_family`]). Two such grounds meet field by
        /// field ([`Self::weakest`]).
        unclean: bool,
        /// The readings of kk:t400 the clean families' verdicts rest on
        /// (`SymbolAttributes::overload_family_clean_rests`), asked beside the row.
        clean_rests: super::WrittenSelectedCount,
    },
    /// The readings of kk:t396 part, and the default `constructors-unless-equated` states
    /// nothing: the clash or the decomposition of a constructor that heads the left side of a
    /// sentence that is no claim, the unit law a convention adds at `unit{}()` included
    /// (`SymbolAttributes::unit_law`, `SymbolAttributes::constructor_equated`). kk:t396 (11):
    /// the default differs from `no-confusion` "only at a symbol that heads the left side of a
    /// no-claim equation, as a symbol with unit{}() does under kk:t100-ctor-unit's unit law,
    /// where the new default states no no confusion", and where `c` heads such an equation the
    /// default "states neither" of `c` (ruling a8, 2026-12-01). `no-confusion` states the
    /// separation anyway, so the default's withholding rests on the reading it took: a default
    /// run records it and leaves the pair undecided, a strict run stops
    /// ([`Self::separates`]). A route through it separates nothing under the default.
    DefaultStatesNothing,
    /// No sentence states the separation and no reading of kk:t396 reaches it, so it is made in
    /// no scope and nothing is asked: a free constructor against a domain value or a collection
    /// (t396 (13): "Nothing makes a constructor apart from a domain value"; a collection symbol
    /// carries no `constructor{}()`), against an application of a symbol that does not carry
    /// `constructor{}()` and is no production kk:t818-kore-anywhere-apart speaks of within its
    /// scope (t396 (6): "under no reading does the attribute state anything … of a symbol that
    /// does not carry it"), or two free constructors whose terms are of different sorts (t396
    /// (6): nothing "across sorts"; injections are kk:t399's and kk:t401's); also an
    /// application against an injection that kk:t401-inj-ctor-distinct's convention does not
    /// part ([`Apart::of_roots`]: outside its scope, or in a text with several
    /// `sortInjection{}()` symbols, kk:t841-several-sort-injections (4)). The weakest ground:
    /// a route through it separates nothing, and the pair stays undecided unless another step
    /// decides it.
    Unstated,
}

impl ConstructorGround {
    /// Whether a route whose weakest ground is `ground` separates under every reading of
    /// kk:t396, so that a reader takes it asking nothing: no constructor ground, a written
    /// sentence ([`Self::WrittenAxiom`]) or every reading's no confusion
    /// ([`Self::ReadingFree`]).
    pub(crate) fn every_reading(ground: Option<Self>) -> bool {
        matches!(ground, None | Some(Self::WrittenAxiom | Self::ReadingFree))
    }

    /// Whether a route whose weakest ground is `ground` separates in the work's scope, asking
    /// kk:t396-ctor-attribute-alone where its readings part: at [`Self::AttributeOnly`] the
    /// default `constructors-unless-equated` gives the separation
    /// ([`crate::open_point::rests_on_constructors_unless_equated`]: recorded in default mode,
    /// a stop in strict mode, withheld outside a run); at [`Self::DefaultStatesNothing`] the
    /// default states nothing of it, so the answer is no in every scope, after the same ask
    /// ([`crate::open_point::constructors_unless_equated_states_nothing`]). A reader that
    /// answers no keeps the weaker statement, which holds in every reading.
    pub(crate) fn separates(ground: Option<Self>) -> bool {
        match ground {
            None | Some(Self::WrittenAxiom | Self::ReadingFree) => true,
            Some(Self::AttributeOnly) => crate::open_point::rests_on_constructors_unless_equated(),
            Some(Self::AnywhereCongruence) => crate::open_point::rests_on_congruence_apart(),
            Some(Self::OverloadMember {
                not_meet_closed,
                unclean,
                clean_rests,
            }) => crate::open_point::separates_overload_family(crate::open_point::OverloadSteps {
                meet_closed: !not_meet_closed,
                written_decomposition: false,
                clean: !unclean,
                clean_rests,
            }),
            Some(Self::DefaultStatesNothing) => {
                crate::open_point::constructors_unless_equated_states_nothing();
                false
            }
            Some(Self::Unstated) => false,
        }
    }

    /// The ground of a decision that rests on both `left` and `right`: the weaker, except that
    /// two different rows' readings ([`Self::AttributeOnly`], [`Self::AnywhereCongruence`],
    /// [`Self::OverloadMember`], each beside another of them) are more than one ground can ask,
    /// so they are [`Self::Unstated`]: undecided, which holds in every reading. Two member
    /// clashes rest on one row, closed under meets only where both are (the greater payload).
    pub(crate) fn weakest(left: Option<Self>, right: Option<Self>) -> Option<Self> {
        let row = |ground: Option<Self>| match ground {
            Some(Self::AttributeOnly) => Some(0),
            Some(Self::AnywhereCongruence) => Some(1),
            Some(Self::OverloadMember { .. }) => Some(2),
            _ => None,
        };
        if row(left)
            .zip(row(right))
            .is_some_and(|(left, right)| left != right)
        {
            Some(Self::Unstated)
        } else if let (
            Some(Self::OverloadMember {
                not_meet_closed: left_open,
                unclean: left_unclean,
                clean_rests: left_rests,
            }),
            Some(Self::OverloadMember {
                not_meet_closed: right_open,
                unclean: right_unclean,
                clean_rests: right_rests,
            }),
        ) = (left, right)
        {
            // Each field is a weaker step where it holds, so the route's ground holds it where
            // either does (the derived order would keep only one of two different fields).
            Some(Self::OverloadMember {
                not_meet_closed: left_open || right_open,
                unclean: left_unclean || right_unclean,
                clean_rests: left_rests.or(right_rests),
            })
        } else {
            left.max(right)
        }
    }

    /// Whether `symbol`'s no confusion is one the default `constructors-unless-equated` does
    /// not state ([`Self::DefaultStatesNothing`]): a constructor that carries `unit{}()`, or
    /// heads the left side of an equation of the theory.
    fn default_states_nothing(symbol: &super::Symbol) -> bool {
        symbol.attributes.unit_law() || symbol.attributes.constructor_equated()
    }

    /// The ground of the distinctness of the roots `left` and `right`, of different names or
    /// sort arguments, one of them a free constructor. A written sentence states what it
    /// states. Otherwise, where one of them does not carry `constructor{}()`, no reading of
    /// kk:t396 speaks of the pair (t396 (6), "under no reading does the attribute state
    /// anything … of a symbol that does not carry it"): a production kk:t818's row speaks of
    /// rests on that row ([`Self::AnywhereCongruence`]), any other symbol on nothing
    /// ([`Self::Unstated`]).
    pub(crate) fn of_clash(left: &super::Symbol, right: &super::Symbol) -> Self {
        let carries = |symbol: &super::Symbol| {
            symbol.attributes.declares_constructor() || k_sequence_constructor(symbol)
        };
        if left.name != right.name && left.attributes.stated_facts().apart_from(&right.name) {
            Self::WrittenAxiom
        } else if !carries(left) || !carries(right) {
            let free =
                |symbol: &super::Symbol| symbol.attributes.head_role() == HeadRole::FreeConstructor;
            // kk:t818's row speaks of the pair only where the constructor is named by no
            // overload attribute too ([`reads_anywhere_row`], the clash readers' one test).
            let reads = |head: &super::Symbol, constructor: &super::Symbol| {
                free(constructor) && reads_anywhere_row(&head.attributes, &constructor.attributes)
            };
            if reads(right, left) || reads(left, right) {
                Self::AnywhereCongruence
            } else {
                Self::Unstated
            }
        } else if let Some(member) = Self::of_member_clash(left, right) {
            member
        } else if Self::default_states_nothing(left) || Self::default_states_nothing(right) {
            Self::DefaultStatesNothing
        } else if (k_sequence_constructor(left) && k_sequence_constructor(right))
            // Inside an `ensures`' equality two other free constructors are a pair a sentence
            // speaks of ([`EnsuresEquality`]).
            || (free_constructor(left) && free_constructor(right) && !EnsuresEquality::within())
        {
            Self::ReadingFree
        } else {
            Self::AttributeOnly
        }
    }

    /// The ground of a clash of two symbols that carry `constructor{}()`, no written sentence
    /// stating them apart, where `left` or `right` is a member of an overload family
    /// (`SymbolAttributes::overload_family`, read from the arguments of the text's
    /// `symbol-overload{}()` attributes): kk:t407-overload-uncovered's
    /// ([`Self::OverloadMember`]) where every member root's family is one that row rules, and
    /// [`Self::Unstated`] where one is not (a family with a production declared `function{}()`:
    /// no reading of kk:t396 states a member's no confusion, and kk:t407 rules constructor
    /// productions only). `None` where neither is a member.
    fn of_member_clash(left: &super::Symbol, right: &super::Symbol) -> Option<Self> {
        let mut steps: Option<crate::open_point::OverloadSteps> = None;
        for symbol in [left, right] {
            if symbol.attributes.overload_family.is_none() {
                continue;
            }
            let Some(member) = crate::open_point::OverloadSteps::of_member(symbol) else {
                return Some(Self::Unstated);
            };
            steps = Some(steps.map_or(member, |earlier| earlier & member));
        }
        steps.map(|steps| Self::OverloadMember {
            not_meet_closed: !steps.meet_closed,
            unclean: !steps.clean,
            clean_rests: steps.clean_rests,
        })
    }

    /// The ground of the separation of two fixed roots [`compare_roots`] found distinct, as
    /// [`Apart::of_roots`] grounds it: `None` where neither is a free constructor's application
    /// or where kk:t401-inj-ctor-distinct's convention parts an application from an injection,
    /// [`Self::Unstated`] at an application against an injection outside it. A reader that keeps only whether the roots separate reads it
    /// ([`Self::separates`], or [`Self::every_reading`] for a pre-filter that leaves the pair to
    /// a reader that asks), so that a pair no reading of kk:t396 speaks of
    /// ([`Self::Unstated`]) is never separated by its distinct roots alone.
    pub(crate) fn of_distinct_roots(
        witness: RootsDiffer<'_>,
        left: Fixed<'_>,
        right: Fixed<'_>,
    ) -> Option<Self> {
        Apart::of_roots(witness, left, right).constructor_ground()
    }

    /// The ground of two terms whose roots differ, for a reader that knows only the two terms
    /// (a matching failure, `FailReason::DifferentSymbols`): `None` where neither root is a free
    /// constructor's application, or one is an injection and the other no application;
    /// otherwise as [`Apart::of_roots`] grounds the same pair: an application against an
    /// injection is `None` where kk:t401-inj-ctor-distinct's convention parts them
    /// ([`Apart::of_convention_injection`], settled, reading nothing) and [`Self::Unstated`]
    /// elsewhere.
    pub(crate) fn of_differing_roots(left: &Term, right: &Term) -> Option<Self> {
        let injection = |term: &Term| matches!(term.kind(), TermKind::Injection { .. });
        fn symbol(term: &Term) -> Option<&super::Symbol> {
            match term.kind() {
                TermKind::Application { symbol, .. } => Some(symbol),
                _ => None,
            }
        }
        if (injection(left) && symbol(right).is_some())
            || (symbol(left).is_some() && injection(right))
        {
            return Apart::of_convention_injection(left, right)
                .map_or(Some(Self::Unstated), |_| None);
        }
        if injection(left) || injection(right) {
            return None;
        }
        Self::of_differing_root_symbols(symbol(left), symbol(right))
            .map(|_| Self::of_constructor_clash(left, right))
    }

    /// The ground of the separation of two roots that differ, one of them a free constructor's
    /// application and neither an injection: the clash of two applications ([`Self::of_clash`])
    /// where their terms are of one sort. Two terms of sorts that are not one on every instance
    /// of their sort variables rest on nothing of kk:t396 (t396 (6): under no reading does the
    /// attribute state anything across sorts), nor does a constructor against a domain value or
    /// a collection (t396 (13), "Nothing makes a constructor apart from a domain value"; a
    /// collection symbol carries no `constructor{}()`): both are [`Self::Unstated`].
    fn of_constructor_clash(left: &Term, right: &Term) -> Self {
        match (left.kind(), right.kind()) {
            (
                TermKind::Application {
                    symbol: left_symbol,
                    ..
                },
                TermKind::Application {
                    symbol: right_symbol,
                    ..
                },
            ) if sort_relation(&left.sort(), &right.sort()) == SortRelation::Equal => {
                Self::of_clash(left_symbol, right_symbol)
            }
            _ => Self::Unstated,
        }
    }

    /// [`Self::of_differing_roots`] for a reader that keeps of two roots that differ, neither an
    /// injection, only the symbol of each that is an application (`None` for a domain value or
    /// a collection): a pre-filter (`rule::RuleIndex`, `matching::LeftSideKey`) that separates
    /// what the matcher would, and drops a candidate only where this is not
    /// [`Self::AttributeOnly`], so that the matcher, which records the reading, decides that one.
    pub(crate) fn of_differing_root_symbols(
        left: Option<&super::Symbol>,
        right: Option<&super::Symbol>,
    ) -> Option<Self> {
        let free = |symbol: Option<&super::Symbol>| {
            symbol.is_some_and(|symbol| symbol.attributes.head_role() == HeadRole::FreeConstructor)
        };
        (free(left) || free(right)).then(|| match (left, right) {
            (Some(left), Some(right)) => Self::of_clash(left, right),
            _ => Self::Unstated,
        })
    }

    /// The weakest ground of the injectivity of every free constructor applied in `term` at
    /// one argument or more ([`Self::of_decomposition`]): a bound on every decomposition a
    /// reader that knows no route (a matching failure) may have gone through. A constant has
    /// no arguments to decompose (kompile writes it no form F3), so it bounds nothing.
    pub(crate) fn of_decompositions_within(term: &Term) -> Option<Self> {
        let mut weakest = None;
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            if let TermKind::Application {
                symbol, arguments, ..
            } = term.kind()
                && !arguments.is_empty()
                && symbol.attributes.head_role() == HeadRole::FreeConstructor
            {
                weakest = weakest.max(Some(Self::of_decomposition(symbol)));
            }
            pending.extend(super::immediate_children(term.kind()));
        }
        weakest
    }

    /// A bound on the ground of any clash or decomposition of the free constructors applied in
    /// `term`, for a reader that knows no route (a collection's contents that failed to match):
    /// [`Self::DefaultStatesNothing`] where one of them is a constructor the default states
    /// nothing of, otherwise [`Self::AttributeOnly`]; `None` where it holds no free
    /// constructor's application. Over-asking, never a decision without the reading.
    pub(crate) fn of_constructors_within(term: &Term) -> Option<Self> {
        let mut weakest = None;
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            if let TermKind::Application { symbol, .. } = term.kind()
                && symbol.attributes.head_role() == HeadRole::FreeConstructor
            {
                weakest = weakest.max(Some(if Self::default_states_nothing(symbol) {
                    Self::DefaultStatesNothing
                } else {
                    Self::AttributeOnly
                }));
            }
            pending.extend(super::immediate_children(term.kind()));
        }
        weakest
    }

    /// Whether decomposing an application of the free constructor `symbol` at one argument or
    /// more rests on a reading of kk:t396 ([`Self::every_reading`] does not hold of its
    /// ground): a shortcut that separates two keys by their shared skeleton
    /// (`term::has_key_header`, `term::rigid_apart_skeleton_hash`) cannot ask that row, so it
    /// does not take such a key, and the pair goes to a decision that asks it
    /// (`definedness::elements_are_apart_read`).
    pub(crate) fn decomposes_short_of_every_reading(
        symbol: &super::Symbol,
        arguments: &[Term],
    ) -> bool {
        !arguments.is_empty()
            && symbol.attributes.head_role() == HeadRole::FreeConstructor
            && !Self::every_reading(Some(Self::of_decomposition(symbol)))
    }

    /// Whether a step that decomposes an application of `symbol` at `arguments`, reading the
    /// symbol's injectivity, is taken in the work's scope ([`Self::separates`] at its ground):
    /// true at once where the decomposition rests on no reading of kk:t396.
    pub(crate) fn decomposition_read(symbol: &super::Symbol, arguments: &[Term]) -> bool {
        !Self::decomposes_short_of_every_reading(symbol, arguments)
            || Self::separates(Some(Self::of_decomposition(symbol)))
    }

    /// The ground of the injectivity of the free constructor `symbol`.
    ///
    /// A member of an overload family (`SymbolAttributes::overload_family`) without a written
    /// sentence of its injectivity is [`Self::Unstated`]: no reading of kk:t396 states a
    /// member's no confusion, with itself included
    /// (krs/semantics/kore/texts/t396-ctor-attribute-alone/entry.toml, the reason "No reading
    /// states the no confusion of a member of an overload family", k-rust-a8 2026-12-04), and
    /// kk:t407-overload-uncovered states nothing of one production against itself. Where the
    /// member carries `injective{}()` in the scope of kk:t493-injective-attribute-alone and heads
    /// no equation, that row's default `injectivity-unless-equated` states its injectivity; no
    /// ground names that route yet, so it is withheld there too, which holds in every reading.
    pub(crate) fn of_decomposition(symbol: &super::Symbol) -> Self {
        if symbol.attributes.stated_facts().one_way() {
            Self::WrittenAxiom
        } else if symbol.attributes.overload_family.is_some() {
            Self::Unstated
        } else if Self::default_states_nothing(symbol) {
            Self::DefaultStatesNothing
        } else if k_sequence_constructor(symbol)
            || (free_constructor(symbol) && !EnsuresEquality::within())
        {
            Self::ReadingFree
        } else {
            // Inside an `ensures`' equality the decomposition is of two terms a sentence equates
            // ([`EnsuresEquality`]).
            Self::AttributeOnly
        }
    }
}

/// What governs the value of a non-constructor application at which no equation applies, held
/// against a free constructor's application of another symbol (ruling a8 on rigid heads). That
/// pair is never kk:t396's: `constructor{}()` speaks of constructors only, and the absence of an
/// applicable equation states nothing of the application's value, so no reader may refute the
/// pair by its roots on that absence. Each case names the entry that governs the value there, and
/// in each the theory leaves the pair's apartness unstated, so a match withholds it
/// ([`crate::matching::MissingFact::Apartness`]) and records no reading.
///
/// The cases that refute (an entry ruling that the application has no value: kk:t10-fn-innermost
/// at an argument that denotes nothing, kk:t405-hook-attribute (B), kk:t07) are not yet decided
/// here. An overload family's are decided by its rows before this type is asked: kk:t197 at
/// covered arguments (the overload equation evaluates the term), and at uncovered ones
/// kk:t407's `overload-uncovered-arguments` or kk:t330's `constructor-overloading-function`
/// (the matcher's `separated_by_overload_row`). This type withholds where it is asked, which is
/// never a refutation without warrant.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum UnvaluedHead {
    /// kk:t14-total-no-equation (settled): a total function where no equation applies has one
    /// value the text does not name.
    TotalNoEquation,
    /// kk:t296-total-silent-hook: a total hooked function the hook leaves silent there has one
    /// unnamed value.
    TotalSilentHook,
    /// kk:t13-fn-no-equation, registry row `function-application-without-equation` (decided,
    /// default `rest`: either no value or one value): a function not declared total where no
    /// equation applies. Not kk:t10's no value, so never a refutation.
    FunctionWithoutEquation,
    /// An `anywhere{}()` symbol (kk:t490: the declaration's attribute adds nothing) where no
    /// equation applies, outside kk:t818-kore-anywhere-apart's scope
    /// ([`super::SymbolAttributes::anywhere_production`]: it heads no equation carrying the
    /// axiom attribute `anywhere{}()`, or one with a requires clause, or one whose sides apply a
    /// function or a symbol with an algebraic or overload attribute, or it carries
    /// `constructor{}()`, or it writes `function{}()` without `value-production{}()`) where the
    /// class of roots its anywhere equations relate it to is without
    /// bound or holds the constructor ([`super::SymbolAttributes::anywhere_roots_apart_from`],
    /// k-rust-a8's ruling of 2026-12-02), or within that scope against a constructor named by
    /// an overload
    /// attribute, which the scope leaves out ([`reads_anywhere_row`]): no sentence states its
    /// value apart from the constructor's. Ticket
    /// KK-KRUST-L3-UNSTATED-APARTNESS (approved by a8).
    UnstatedAnywhereApartness,
}

impl UnvaluedHead {
    /// The entry, registry row or ticket that governs the case, as a report names it.
    #[must_use]
    pub fn entry(self) -> &'static str {
        match self {
            Self::TotalNoEquation => "kk:t14-total-no-equation",
            Self::TotalSilentHook => "kk:t296-total-silent-hook",
            Self::FunctionWithoutEquation => {
                "kk:t13-fn-no-equation (registry row function-application-without-equation)"
            }
            Self::UnstatedAnywhereApartness => "KK-KRUST-L3-UNSTATED-APARTNESS",
        }
    }

    /// The case of two roots that differ where one is a free constructor's application and the
    /// other an application of a function or an `anywhere{}()` symbol (neither a macro, an alias
    /// nor an uninterpreted symbol): the latter's symbol, the case, and the constructor. `None`
    /// for every other pair. Which side is which does not matter.
    pub(crate) fn of_differing_roots(
        left: &Term,
        right: &Term,
    ) -> Option<(super::Name, Self, super::Name)> {
        fn symbol(term: &Term) -> Option<&super::Symbol> {
            match term.kind() {
                TermKind::Application { symbol, .. } => Some(symbol),
                _ => None,
            }
        }
        let (left, right) = (symbol(left)?, symbol(right)?);
        let free =
            |symbol: &super::Symbol| symbol.attributes.head_role() == HeadRole::FreeConstructor;
        let (constructor, head) = match (free(left), free(right)) {
            (true, false) => (left, right),
            (false, true) => (right, left),
            _ => return None,
        };
        let case = Self::against(&head.attributes, &constructor.attributes)?;
        if matches!(case, Self::TotalNoEquation | Self::TotalSilentHook) {
            head.note_definedness_trusted();
        }
        Some((head.name.clone(), case, constructor.name.clone()))
    }
}

/// Whether kk:t818-kore-anywhere-apart's row speaks of the non-constructor `head` against the
/// free constructor `constructor`: `head` is a production its (7) states the readings speak of
/// ([`super::SymbolAttributes::anywhere_production`]), or one whose class of anywhere side roots
/// is bounded and disjoint from the constructor's (k-rust-a8's ruling of 2026-12-02,
/// [`super::SymbolAttributes::anywhere_roots_apart_from`]), and `constructor` is named by no
/// overload attribute. Its (7) leaves the symbols named by an overload attribute out of the scope, which
/// covers every symbol the readings speak of, so an overloaded constructor on the other side of
/// the clash is outside it too (k-rust-a8's ruling of 2026-12-01); and no reading of
/// kk:t396-ctor-attribute-alone reaches the production, which carries no `constructor{}()`
/// (kk:t818-kore-anywhere-apart (4)). There the pair's apartness is unstated
/// ([`UnvaluedHead::UnstatedAnywhereApartness`]).
pub(crate) fn reads_anywhere_row(
    head: &super::SymbolAttributes,
    constructor: &super::SymbolAttributes,
) -> bool {
    (head.anywhere_production() || head.anywhere_roots_apart_from(constructor))
        && constructor.overload_family.is_none()
}

/// Whether two roots that differ are a free constructor's application and an application of a
/// production kk:t818-kore-anywhere-apart's row `kore-anywhere-apart` speaks of
/// ([`super::SymbolAttributes::anywhere_production`]), at which no equation applies, the
/// constructor named by no overload attribute ([`reads_anywhere_row`]). Which side
/// is which does not matter. Under the row's default `congruence-apart` the two share no
/// element: the congruence the anywhere equations generate relates the production's normal
/// form to no other normal form, and so to no constructor's term (kk:t816-anywhere-production-
/// apart settles it for the K text, which is a constructor modulo its anywhere rules); under
/// `written-only` nothing states it. So a refutation resting on the pair rests on that row, and
/// on nothing of kk:t396 at its leaf (no reading of kk:t396 reaches a symbol without
/// `constructor{}()`, kk:t818 (4)); the matcher reads the row there.
pub(crate) fn anywhere_production_clash(left: &Term, right: &Term) -> bool {
    fn symbol(term: &Term) -> Option<&super::Symbol> {
        match term.kind() {
            TermKind::Application { symbol, .. } => Some(symbol),
            _ => None,
        }
    }
    let (Some(left), Some(right)) = (symbol(left), symbol(right)) else {
        return false;
    };
    let free = |symbol: &super::Symbol| symbol.attributes.head_role() == HeadRole::FreeConstructor;
    let reads = |head: &super::Symbol, constructor: &super::Symbol| {
        free(constructor) && reads_anywhere_row(&head.attributes, &constructor.attributes)
    };
    reads(right, left) || reads(left, right)
}

/// What is known of the root heads the terms at one argument position can reach through the
/// definition's anywhere equations: a key of the partition kk:t818-kore-anywhere-apart (7)'s
/// root-head closure `R` draws (its classes are those of `definition::anywhere_root_classes`),
/// for [`AnywhereSteps`] (k-rust-a8's ruling of 2026-12-03, congruence-apart-one-level). Two keys
/// that are not [`Self::may_meet`] are the `R` of two terms no chain of the congruence the
/// anywhere equations generate relates, whatever functions compute below the roots: a term's
/// root head changes only by an equation applied at its root (t818 (7)).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ArgumentRoots {
    /// Nothing is known: a variable, a domain value, a function's, a hooked or an overloaded
    /// symbol's application, a symbol in a class some side leaves without bound, a collection,
    /// a conjunction. Its terms may be any term of the sort.
    Any,
    /// An application of a symbol in the class `class` of the anywhere equations' side roots,
    /// which every side bounds ([`super::AnywhereRoots::Class`]): its `R` is the class. With it,
    /// the sources of the injections apart from every term of the class under
    /// `congruence-apart` (`SymbolAttributes::class_apart_from_injections`), the same for every
    /// member of one class.
    Class(u32, Arc<super::ClassApartness>),
    /// An application of a free constructor named by no overload attribute and at the root of
    /// no anywhere side ([`super::AnywhereRoots::Unrelated`]), with the roots of its arguments:
    /// no equation of the theory heads it and no anywhere equation relates its root to another,
    /// so its `R` is its own root alone, and two of its terms relate only where each pair of
    /// their arguments relates (k-rust-a8's ruling Q29 of 2026-12-04, (1), on
    /// kk:t818-kore-anywhere-apart (7)). The arguments are compared only where the steps are
    /// known ([`AnywhereSteps`]), which is where no anywhere side is unbounded (the ruling's
    /// correction (b)).
    Own(super::Name, Vec<ArgumentRoots>),
    /// An application of a production of the overload family `family`, closed under meets
    /// (`definition::FamilyClosure::MeetClosed`), at the root of no anywhere side, with the
    /// roots of its arguments. Under kk:t407-overload-uncovered's `overload-equal` the overload
    /// equations relate it only to applications of the family's productions of the same arity,
    /// argument for argument, each argument under an injection (k-rust-a8's ruling Q29 of
    /// 2026-12-04, on (b)): bounded steps, which keep a cons a cons and a nil a nil. So two such
    /// terms are apart, under that reading, where their families differ or some pair of their
    /// arguments is apart by this same comparison ([`Self::overloaded_apart`]), each compared
    /// modulo injections; nothing else is drawn from them. Every such apartness is a separation
    /// and rests on `overload-equal`, however many of the overload equations the comparison
    /// crosses the text writes: a written overload sentence is an equation, and equations state
    /// no apartness (a one-element model satisfies every one), so only a reading, or a written
    /// sentence stating the two terms apart, separates (k-rust-a8's ruling Q57 of 2026-12-04).
    /// Only a clean family's (`SymbolAttributes::overload_family_clean`): where another sentence
    /// relates a member's terms to other terms the steps are not the overload equations alone,
    /// and its applications are [`Self::Any`], as an unbounded side's are.
    Overloaded(super::OverloadFamilyKey, Vec<ArgumentRoots>),
    /// An injection from the sort `source` of a term whose roots are the inner key's.
    Injection(super::Sort, Box<ArgumentRoots>),
}

/// How deep [`ArgumentRoots::of_term`] reads the arguments of the applications it keys; below,
/// a term's roots are [`ArgumentRoots::Any`], which meets every roots.
pub(crate) const MOST_ARGUMENT_DEPTH: usize = 8;

impl ArgumentRoots {
    /// The key of an application of `symbol` whose arguments' roots `arguments` gives, `None`
    /// where they are not read (below [`MOST_ARGUMENT_DEPTH`]).
    pub(crate) fn of_symbol(
        symbol: &super::Symbol,
        arguments: impl FnOnce() -> Option<Vec<Self>>,
    ) -> Self {
        let attributes = &symbol.attributes;
        match attributes.anywhere_roots {
            super::AnywhereRoots::Class { class, .. } => {
                Self::Class(class, Arc::clone(&attributes.class_apart_from_injections))
            }
            super::AnywhereRoots::Unrelated
                if attributes.head_role() == HeadRole::FreeConstructor
                    && attributes.overload_family.is_none()
                    && !attributes.cell_collection_instance =>
            {
                arguments().map_or(Self::Any, |arguments| {
                    Self::Own(symbol.name.clone(), arguments)
                })
            }
            super::AnywhereRoots::Unrelated
                if attributes.overload_family
                    == Some(crate::definition::FamilyClosure::MeetClosed)
                    && attributes.overload_family_clean
                    // A verdict resting on a reading (OVLTOP-4d) is not keyed: the key's
                    // apartness (`ValueReadings::overload_equal`) carries no family to ask it
                    // of, so such a family's applications are `Any` (a precision gap).
                    && attributes.overload_family_clean_rests == super::WrittenSelectedCount::default()
                    && !attributes.cell_collection_instance =>
            {
                match (attributes.overload_family_id, arguments()) {
                    (Some(family), Some(arguments)) => Self::Overloaded(family, arguments),
                    _ => Self::Any,
                }
            }
            super::AnywhereRoots::Unrelated | super::AnywhereRoots::Unbounded => Self::Any,
        }
    }

    /// The key of `term` ([`Self`]'s variants say which terms have which).
    pub(crate) fn of_term(term: &Term) -> Self {
        Self::of_term_within(term, MOST_ARGUMENT_DEPTH)
    }

    fn of_term_within(term: &Term, depth: usize) -> Self {
        let application = |symbol: &super::Symbol, arguments: &[Term]| {
            Self::of_symbol(symbol, || {
                depth.checked_sub(1).map(|depth| {
                    arguments
                        .iter()
                        .map(|argument| Self::of_term_within(argument, depth))
                        .collect()
                })
            })
        };
        match term.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => application(symbol, arguments),
            TermKind::Injection { source, term, .. } => match term.kind() {
                TermKind::Application {
                    symbol, arguments, ..
                } => Self::Injection(*source, Box::new(application(symbol, arguments))),
                _ => Self::Injection(*source, Box::new(Self::Any)),
            },
            _ => Self::Any,
        }
    }

    /// The family and arguments of an overloaded application, under any injections.
    fn overloaded(&self) -> Option<(super::OverloadFamilyKey, &[Self])> {
        match self {
            Self::Overloaded(family, arguments) => Some((*family, arguments)),
            Self::Injection(_, inner) => inner.overloaded(),
            _ => None,
        }
    }

    /// Whether two overloaded applications (under any injections) are apart through the
    /// overload steps ([`Self::Overloaded`]): different families, or one family, the same arity,
    /// and some pair of arguments both overloaded applications apart by this test. Any other
    /// pair of arguments may meet: arguments of two productions sit at different sorts, and
    /// nothing but the overload steps is read across them. Apart only under `overload-equal`,
    /// whether or not the text writes the overload equations crossed: they are equations, which
    /// separate nothing (k-rust-a8's ruling Q57 of 2026-12-04).
    fn overloaded_apart(
        left: (super::OverloadFamilyKey, &[Self]),
        right: (super::OverloadFamilyKey, &[Self]),
    ) -> bool {
        if left.0 != right.0 {
            return true;
        }
        left.1.len() == right.1.len()
            && left.1.iter().zip(right.1).any(|(left, right)| {
                match (left.overloaded(), right.overloaded()) {
                    (Some(left), Some(right)) => Self::overloaded_apart(left, right),
                    _ => false,
                }
            })
    }

    /// Whether a term of these roots and one of `other`'s may be one element. Two classes, two
    /// own roots, or a class and an own root are disjoint `R`s unless they are the same key.
    /// An injection's root is no anywhere side's root (where one is, nothing is decided:
    /// [`AnywhereSteps`]), so its `R` holds injections alone; against a class it is apart only
    /// where kk:t401-inj-ctor-distinct's argument also holds of every member of the class at the
    /// injection's source, `anywhere{}()` set aside (kk:t818-kore-anywhere-apart (7), k-rust-a8's
    /// ruling of 2026-12-03, Q3: the decision rests on `congruence-apart` and on t401 together;
    /// `definition::anywhere_class_sources`). Elsewhere, a member overloaded or carrying
    /// `idem{}()` or `unit{}()`, a source not strictly below the class's sort, it may meet; so
    /// may a cell collection's instance sort's injection, which is a collection (registry row
    /// `cell-below-its-collection`). Against an own root, a free constructor's, whose apartness from injections is
    /// kk:t401-inj-ctor-distinct's per symbol and source, it may meet. Two injections from one
    /// sort compare their terms (an injection is injective); from two sorts with no common
    /// subsort in `sorts`, neither a cell collection the other's instance meets, they share no
    /// value, as the matcher's injection comparison reads the order; any other pair of sources
    /// may meet.
    ///
    /// `readings` says whether a class whose members' values rest on readings
    /// ([`super::ClassApartness`]: kk:t491-anywhere-production-value's `is-value`,
    /// kk:t397-functional-attribute-alone's `functional-axiom`) may be apart from an injection:
    /// with `None` it may not; with `Some`, it may, and each such class taken apart adds its
    /// readings to the cell, which the caller records where its decision needs them
    /// ([`anywhere_forms_apart`]).
    pub(crate) fn may_meet(
        &self,
        other: &Self,
        sorts: &crate::matching::SortGraph,
        readings: Option<&std::cell::Cell<super::ValueReadings>>,
    ) -> bool {
        // Apart under `overload-equal` alone, a reading, written overload equations or not
        // (k-rust-a8's ruling Q57 of 2026-12-04): asked only where readings may be taken, and
        // flagged for the caller, which asks the row where its decision rests on it. Elsewhere
        // the pair is compared as any other (two injections' sources among them).
        if let (Some(left), Some(right)) = (self.overloaded(), other.overloaded())
            && Self::overloaded_apart(left, right)
            && let Some(taken) = readings
        {
            let mut flagged = taken.get();
            flagged.overload_equal = true;
            taken.set(flagged);
            return false;
        }
        match (self, other) {
            (Self::Any, _) | (_, Self::Any) => true,
            (Self::Own(left, left_arguments), Self::Own(right, right_arguments)) => {
                left == right
                    && (left_arguments.len() != right_arguments.len()
                        || left_arguments
                            .iter()
                            .zip(right_arguments)
                            .all(|(left, right)| left.may_meet(right, sorts, readings)))
            }
            (Self::Overloaded(..), _) | (_, Self::Overloaded(..)) => true,
            (Self::Injection(left, inner), Self::Injection(right, other_inner)) => {
                if left == right {
                    inner.may_meet(other_inner, sorts, readings)
                } else {
                    // Several `sortInjection{}()` symbols: nothing parts the two images
                    // (kk:t841-several-sort-injections [ruling] (4)).
                    sorts.several_sort_injections()
                        || sorts.meets_cell_collection(left, right)
                        || sorts.known_overlap(left, right) != Some(false)
                }
            }
            (Self::Injection(source, _), Self::Class(_, apart))
            | (Self::Class(_, apart), Self::Injection(source, _)) => {
                if !apart.sources.contains(source) || sorts.is_cell_collection_instance(source) {
                    return true;
                }
                if apart.readings.is_empty() {
                    return false;
                }
                let Some(taken) = readings else {
                    return true;
                };
                taken.set(taken.get().union(apart.readings));
                false
            }
            (Self::Injection(..), Self::Own(..)) | (Self::Own(..), Self::Injection(..)) => true,
            (left, right) => left == right,
        }
    }
}

/// One argument of a side of an anywhere equation, for [`AnywhereSteps`]: the roots of the
/// pattern its membership binds or it writes there, or a variable the side binds as a whole.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SideArgument {
    Roots(ArgumentRoots),
    Variable(super::Name),
}

impl SideArgument {
    /// Whether the side's argument may match a term of `roots`: a variable always does, a pattern
    /// where its roots may meet them ([`ArgumentRoots::may_meet`]).
    fn admits(
        &self,
        roots: &ArgumentRoots,
        sorts: &crate::matching::SortGraph,
        readings: Option<&std::cell::Cell<super::ValueReadings>>,
    ) -> bool {
        match self {
            Self::Variable(_) => true,
            Self::Roots(own) => own.may_meet(roots, sorts, readings),
        }
    }
}

/// One side of an anywhere equation, for [`AnywhereSteps`]: its root symbol, which bounds its
/// class (`definition::anywhere_side_root`), and its arguments.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AnywhereSide {
    pub(crate) root: super::Name,
    pub(crate) arguments: Vec<SideArgument>,
}

/// A root form of a term (k-rust-a8's ruling of 2026-12-03, congruence-apart-one-level, (1)):
/// its root head and the roots of each of its arguments.
type RootForm = (super::Name, Vec<ArgumentRoots>);

/// The most root forms [`AnywhereSteps::forms`] closes a term under before it gives up, so a
/// definition whose forms multiply decides nothing rather than search long.
const MOST_ROOT_FORMS: usize = 1024;

/// The sides of the definition's anywhere equations, read one level below their roots
/// (k-rust-a8's ruling of 2026-12-03 on kk:t818-kore-anywhere-apart (7), cited
/// congruence-apart-one-level): the steps by which a term's root form may change under the
/// congruence those equations generate. `None` where some anywhere equation has a side whose
/// root leaves its class without bound (a variable, a function, an overloaded symbol, a root
/// carrying `unit{}()` or `idem{}()`, ...; `definition::anywhere_side_root`), applies a symbol the
/// definition does not declare, or has no sides that can be read: such a side may step from
/// any form to any, so no two forms are known apart and nothing is decided. Nor where a side's
/// root carries `assoc{}()` or `comm{}()`: its laws keep the root but relate its terms at other
/// arguments, which a comparison argument by argument does not see.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct AnywhereSteps(Option<Arc<[[AnywhereSide; 2]]>>);

impl AnywhereSteps {
    pub(crate) fn new(equations: Option<Vec<[AnywhereSide; 2]>>) -> Self {
        Self(equations.map(Arc::from))
    }

    /// The closure of the form `(root, arguments)` under the steps (the ruling's (2) and (3)):
    /// a form steps at its root through a side of an anywhere equation, in either direction,
    /// whose root is the form's head and which is compatible with it, each of the side's
    /// arguments admitting the form's roots there ([`SideArgument::admits`]); the form it steps
    /// to is the other side's root with that side's arguments' roots, a variable the first side
    /// binds as a whole argument taking the roots of the form's argument there, any other
    /// variable any roots. `None` where nothing is known ([`Self`]) or the forms exceed
    /// [`MOST_ROOT_FORMS`]. `readings` is [`ArgumentRoots::may_meet`]'s.
    fn forms(
        &self,
        root: &super::Name,
        arguments: Vec<ArgumentRoots>,
        sorts: &crate::matching::SortGraph,
        readings: Option<&std::cell::Cell<super::ValueReadings>>,
    ) -> Option<Vec<RootForm>> {
        let equations = self.0.as_deref()?;
        let mut forms: Vec<RootForm> = vec![(root.clone(), arguments)];
        let mut next = 0;
        while let Some((head, roots)) = forms.get(next).cloned() {
            next += 1;
            for [left, right] in equations {
                for (from, to) in [(left, right), (right, left)] {
                    if from.root == head && from.arguments.len() != roots.len() {
                        return None;
                    }
                    if from.root != head
                        || !from
                            .arguments
                            .iter()
                            .zip(&roots)
                            .all(|(side, roots)| side.admits(roots, sorts, readings))
                    {
                        continue;
                    }
                    let bound = |name: &super::Name| {
                        from.arguments
                            .iter()
                            .zip(&roots)
                            .find_map(|(side, roots)| {
                                matches!(side, SideArgument::Variable(other) if other == name)
                                    .then(|| roots.clone())
                            })
                            .unwrap_or(ArgumentRoots::Any)
                    };
                    let reached = to
                        .arguments
                        .iter()
                        .map(|argument| match argument {
                            SideArgument::Roots(roots) => roots.clone(),
                            SideArgument::Variable(name) => bound(name),
                        })
                        .collect();
                    let form = (to.root.clone(), reached);
                    if !forms.contains(&form) {
                        if forms.len() >= MOST_ROOT_FORMS {
                            return None;
                        }
                        forms.push(form);
                    }
                }
            }
        }
        Some(forms)
    }
}

/// Whether two roots that differ are a free constructor's application, the constructor named by
/// no overload attribute, and an application of an `anywhere{}()` production (neither
/// `function{}()` nor `constructor{}()`, an equation head heading an anywhere equation's left
/// side) in the one class of anywhere side roots the constructor is in, every side bounding it,
/// whose root forms are apart (k-rust-a8's ruling of 2026-12-03 on kk:t818-kore-anywhere-apart
/// (7), congruence-apart-one-level, (4)): both terms closed under `steps`
/// ([`AnywhereSteps::forms`]), each pair of their forms has different heads or an argument
/// position whose roots do not meet ([`ArgumentRoots::may_meet`]). Then no chain of the
/// congruence the anywhere equations generate leads from one term to the other: each term along
/// a chain has a form in the closure (a step below the root keeps every argument's `R`, one at
/// the root is a step of the closure), and the other term's own form is in no form of the
/// first's closure. So under the row's default `congruence-apart` the two share no element, as
/// where their root classes are disjoint ([`anywhere_production_clash`]). Which side is which does
/// not matter.
///
/// SIMPLE's `_[_](a, i)`, `a` an `Id`, against `lookup(L)`: `_[_]`'s class is `{_[_], lookup}`,
/// so the root classes meet; but the subject's one form is `(_[_], {Id}, R(i))`, which neither
/// `array(L, _)[N]` (`array` is no `Id`) nor `V[N1, N2, Vs]` admits, and `lookup(L)`'s forms are
/// `(lookup, ..)` and, through `lookup(L +Int N) = array(L, _)[N]`, `(_[_], {array}, ..)`, apart
/// from the subject's at the first argument.
///
/// `None` where the forms are not known apart; `Some(readings)` where they are, `readings` being
/// what the apartness rests on beside `congruence-apart`. They are compared first with no class
/// whose members' values rest on readings apart from an injection ([`super::ClassApartness`]:
/// kk:t491-anywhere-production-value's `is-value`, kk:t397-functional-attribute-alone's
/// `functional-axiom`); only where that leaves them meeting are they compared again with such
/// classes apart, and then the decision rests on the readings of every class that comparison
/// took apart (their union), which the caller records beside `congruence-apart` (k-rust-a8's
/// rulings of 2026-12-03, Q3 and Q2). A narrower [`ArgumentRoots::may_meet`] only removes
/// forms, so the first comparison deciding means the second would too, and the readings are
/// asked only where the decision needs them.
pub(crate) fn anywhere_forms_apart(
    left: &Term,
    right: &Term,
    steps: &AnywhereSteps,
    sorts: &crate::matching::SortGraph,
) -> Option<super::ValueReadings> {
    let (left, right) = anywhere_pair_in_one_class(left, right)?;
    let apart = |readings: Option<&std::cell::Cell<super::ValueReadings>>| {
        let forms = |(symbol, arguments): (&super::Symbol, &[Term])| {
            steps.forms(
                &symbol.name,
                arguments.iter().map(ArgumentRoots::of_term).collect(),
                sorts,
                readings,
            )
        };
        let (Some(left), Some(right)) = (forms(left), forms(right)) else {
            return false;
        };
        left.iter().all(|(left_head, left_roots)| {
            right.iter().all(|(right_head, right_roots)| {
                left_head != right_head
                    || left_roots
                        .iter()
                        .zip(right_roots)
                        .any(|(left, right)| !left.may_meet(right, sorts, readings))
            })
        })
    };
    let taken = std::cell::Cell::new(super::ValueReadings::default());
    if apart(None) {
        Some(super::ValueReadings::default())
    } else if apart(Some(&taken)) {
        Some(taken.get())
    } else {
        None
    }
}

/// The argument roots of the root forms of `subject` ([`AnywhereSteps::forms`]) that an instance
/// of `pattern` may have, where the two are the pair [`anywhere_forms_apart`] reads (a free
/// constructor's application and an anywhere production's, in one bounded class): each form of
/// the subject's closure whose head is the pattern's and whose arguments' roots meet the
/// pattern's own ([`ArgumentRoots::may_meet`]). An instance of `pattern` the congruence relates
/// to `subject` has its own form in the subject's closure (a chain from the subject keeps a form
/// of each term it reaches there), so an argument the pattern writes as a variable is, at every
/// such instance, a term of the roots one of these forms gives there. A rule whose `requires`
/// excludes every such instance does not apply (k-rust-a8's ruling Q1, 2026-12-02, restated
/// 2026-12-03). `None` where the pair is not one in a bounded class or the closure is unknown.
///
/// No class whose members' values rest on readings (kk:t491-anywhere-production-value's
/// `is-value`, kk:t397-functional-attribute-alone's `functional-axiom`) is taken apart from an
/// injection here ([`ArgumentRoots::may_meet`]'s `readings`): the forms are a superset of those
/// the readings would leave, so a `requires` that excludes them all excludes those too, and the
/// exclusion rests on neither reading. With `readings`, the forms are those the readings leave
/// (a value reading's class apart from an injection, `overload-equal`'s overloaded
/// applications apart, [`ArgumentRoots::may_meet`]), and the cell gains those the narrowing
/// used, which the caller asks where its exclusion rests on them.
pub(crate) fn anywhere_related_forms(
    pattern: &Term,
    subject: &Term,
    steps: &AnywhereSteps,
    sorts: &crate::matching::SortGraph,
    readings: Option<&std::cell::Cell<super::ValueReadings>>,
) -> Option<Vec<Vec<ArgumentRoots>>> {
    let ((pattern, written), (subject, arguments)) = anywhere_pair_in_one_class(pattern, subject)?;
    let own: Vec<ArgumentRoots> = written.iter().map(ArgumentRoots::of_term).collect();
    let forms = steps.forms(
        &subject.name,
        arguments.iter().map(ArgumentRoots::of_term).collect(),
        sorts,
        readings,
    )?;
    Some(
        forms
            .into_iter()
            .filter(|(head, roots)| {
                *head == pattern.name
                    && roots.len() == own.len()
                    && roots
                        .iter()
                        .zip(&own)
                        .all(|(roots, own)| roots.may_meet(own, sorts, readings))
            })
            .map(|(_, roots)| roots)
            .collect(),
    )
}

/// One application of a pair, as its symbol and arguments.
type PairApplication<'a> = (&'a super::Symbol, &'a [Term]);

/// The two applications, in the order given, where one is a free constructor's, the constructor
/// named by no overload attribute, and the other an `anywhere{}()` production's (neither
/// `function{}()` nor `constructor{}()`, heading an anywhere equation's left side), both in one
/// class of anywhere side roots every side bounds: the pairs [`anywhere_forms_apart`] decides
/// by root forms.
fn anywhere_pair_in_one_class<'a>(
    left: &'a Term,
    right: &'a Term,
) -> Option<(PairApplication<'a>, PairApplication<'a>)> {
    fn application(term: &Term) -> Option<PairApplication<'_>> {
        match term.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => Some((symbol, arguments)),
            _ => None,
        }
    }
    let (left, right) = (application(left)?, application(right)?);
    let class = |symbol: &super::Symbol| match symbol.attributes.anywhere_roots {
        super::AnywhereRoots::Class { class, .. } => Some(class),
        _ => None,
    };
    let free = |symbol: &super::Symbol| {
        symbol.attributes.head_role() == HeadRole::FreeConstructor
            && symbol.attributes.overload_family.is_none()
    };
    let production = |symbol: &super::Symbol| {
        let attributes = &symbol.attributes;
        matches!(
            attributes.anywhere_roots,
            super::AnywhereRoots::Class { head: true, .. }
        ) && !attributes.declared_function
            && !attributes.declared_constructor
            && attributes.head_role() == HeadRole::EquationHead
    };
    let pair = (free(left.0) && production(right.0)) || (free(right.0) && production(left.0));
    (pair && class(left.0).is_some() && class(left.0) == class(right.0)).then_some((left, right))
}

/// Whether two roots that differ are an application of a free constructor named by an overload
/// attribute and one of an `anywhere{}()` symbol named by none, at which no equation applies,
/// whose apartness no sentence states ([`UnvaluedHead::UnstatedAnywhereApartness`]), within
/// kk:t818-kore-anywhere-apart's scope or outside it ([`reads_anywhere_row`]). The overload
/// family's rows are not asked of the pair: the readings of kk:t407-overload-uncovered separate
/// a family's production at uncovered arguments from the other productions of its family and
/// from the constructors of its sort that kk:t228-ctor-distinct's scope holds, and that scope
/// leaves out a symbol with anywhere rules, a constructor only modulo their axioms (its (4));
/// so where the `anywhere{}()` symbol is no member of the family no reading of the family's row
/// decides the pair, and a refutation there would rest on no sentence. A member of an overload
/// family (kompile's greater production, `anywhere{}()` without `constructor{}()`) is left to
/// the families' rows, which speak of their productions: one of the constructor's own family
/// is lifted with it before the roots are compared, and one of another family is that row's
/// question, not this one's. Which side is which does not matter.
pub(crate) fn overloaded_constructor_against_anywhere_symbol(left: &Term, right: &Term) -> bool {
    fn symbol(term: &Term) -> Option<&super::Symbol> {
        match term.kind() {
            TermKind::Application { symbol, .. } => Some(symbol),
            _ => None,
        }
    }
    let (Some(left), Some(right)) = (symbol(left), symbol(right)) else {
        return false;
    };
    let against = |head: &super::Symbol, constructor: &super::Symbol| {
        constructor.attributes.head_role() == HeadRole::FreeConstructor
            && constructor.attributes.overload_family.is_some()
            && head.attributes.overload_family.is_none()
            && UnvaluedHead::against(&head.attributes, &constructor.attributes)
                == Some(UnvaluedHead::UnstatedAnywhereApartness)
    };
    against(right, left) || against(left, right)
}

impl UnvaluedHead {
    /// The case of the non-constructor `head` against the free constructor `constructor`, for a
    /// reader that keeps only the symbols (a pre-filter): `None` where `head` is neither a
    /// function nor an `anywhere{}()` symbol, and where kk:t818-kore-anywhere-apart's row decides
    /// the pair ([`reads_anywhere_row`]).
    pub(crate) fn against(
        head: &super::SymbolAttributes,
        constructor: &super::SymbolAttributes,
    ) -> Option<Self> {
        match head.head_role() {
            HeadRole::Function { .. } | HeadRole::EquationHead => {}
            HeadRole::Plain if head.anywhere => {}
            _ => return None,
        }
        if reads_anywhere_row(head, constructor) {
            // kk:t818-kore-anywhere-apart's row decides the pair ([`anywhere_production_clash`]).
            return None;
        }
        Some(if head.anywhere && !head.declared_function {
            Self::UnstatedAnywhereApartness
        } else if head.is_total_function() {
            if head.hook.is_some() {
                Self::TotalSilentHook
            } else {
                Self::TotalNoEquation
            }
        } else {
            Self::FunctionWithoutEquation
        })
    }
}

/// Whether `symbol` is a free constructor ([`HeadRole::FreeConstructor`]) of whose terms no
/// sentence of the theory that is no claim speaks: it heads no such equation's left side
/// (`SymbolAttributes::constructor_equated`), carries no `unit{}()` whose unit law a convention
/// adds (`SymbolAttributes::unit_law`), and none equates it with a variable of its sort
/// (`SymbolAttributes::equated_with_variable`). So kk:t396's readings all state its
/// injectivity and its distinctness from every other such constructor
/// ([`ConstructorGround::ReadingFree`]).
fn free_constructor(symbol: &super::Symbol) -> bool {
    symbol.attributes.head_role() == HeadRole::FreeConstructor
        && !symbol.attributes.equated_with_variable()
        && !symbol.attributes.unit_law()
}

/// Whether every clash of an application of `symbol` with an application of another such symbol
/// of its sort, and every decomposition of two of its applications, separates in every reading
/// of kk:t396-ctor-attribute-alone and asks no other row: a free constructor ([`free_constructor`])
/// that carries `constructor{}()`, of which the default states its no confusion (no
/// [`ConstructorGround::DefaultStatesNothing`]), and that is no production of an overload
/// family (whose distinctness and injectivity at uncovered arguments rest on
/// kk:t407-overload-uncovered). Two such symbols clash on [`ConstructorGround::WrittenAxiom`] or
/// [`ConstructorGround::ReadingFree`] ([`ConstructorGround::of_clash`]: both carry the
/// attribute, neither is one the default states nothing of, both are free constructors), and
/// one decomposes on one of the two ([`ConstructorGround::of_decomposition`]), reason (4) of
/// krs/semantics/kore/texts/t396-ctor-attribute-alone/entry.toml.
pub(crate) fn separates_by_text_in_every_reading(symbol: &super::Symbol) -> bool {
    free_constructor(symbol)
        && (symbol.attributes.declares_constructor() || k_sequence_constructor(symbol))
        && !ConstructorGround::default_states_nothing(symbol)
        && symbol.attributes.overload_family.is_none()
}

/// `kseq` or `dotk`, the K sequence constructors ([`ConstructorGround::ReadingFree`]).
fn k_sequence_constructor(symbol: &super::Symbol) -> bool {
    use k_rust_kore::names::WellKnownSymbol;
    symbol.is(WellKnownSymbol::KSeq) || symbol.is(WellKnownSymbol::DotK)
}

/// What separated the pair at the end of an apartness search: the leaf of an [`Apart`]'s route.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ApartLeaf {
    /// Two fixed roots that differ, one of them a free constructor's application, by that
    /// constructor's no confusion.
    Constructors(ConstructorGround),
    /// Two other fixed roots that differ: a domain value, an injection or a collection against
    /// another kind, two collections of different kinds, two certified equation heads.
    Roots,
    /// Two domain values of different values or sorts ([`Apart::of_domain_values`]).
    DomainValues,
    /// Two domain values apart under the reading their pair's point asked
    /// ([`ReadingPair::separates`]: kk:t440-hookless-token-dv's sentence (a), `written-sign`,
    /// `overflow-to-infinity`).
    Reading,
    /// Two injections the sort graph separates ([`Apart::of_injection_sorts`]).
    InjectionSorts,
    /// Two written lists of different lengths ([`Apart::of_list_lengths`]).
    ListLengths,
    /// Two symbols a written sentence states apart ([`Apart::of_stated_symbols`]).
    StatedSymbols,
    /// An application and an injection, under kk:t401-inj-ctor-distinct's convention
    /// ([`Apart::of_convention_injection`]), whether their roots are fixed or not. The row is
    /// settled (ruling a8), so the leaf reads nothing.
    Injection,
}

/// Witness that no value of one term is a value of the other, on every valuation: their denotations are disjoint.
/// Minted only here, from the facts that separate two roots, and carrying its route: what
/// separated the innermost pair ([`ApartLeaf`]) and the weakest ground of the free-constructor
/// decompositions it was lifted through ([`Self::constructor_ground`]). A reader may ignore the
/// route; one that records what its answer rests on reads it (`deferred`'s D3 at a set
/// literal).
/// It says nothing about definedness: two apart terms are \equals exactly where both are \bottom ([`Apart::equality`]).
#[derive(Debug)]
#[must_use]
pub(crate) struct Apart {
    leaf: ApartLeaf,
    lifted: Option<ConstructorGround>,
}

impl Apart {
    fn at(leaf: ApartLeaf) -> Self {
        Self { leaf, lifted: None }
    }

    /// The weakest ground of the no confusion of free constructors the route rests on, at its
    /// leaf or at a decomposition it was lifted through; `None` where no step rests on it.
    pub(crate) fn constructor_ground(&self) -> Option<ConstructorGround> {
        let leaf = match self.leaf {
            ApartLeaf::Constructors(ground) => Some(ground),
            ApartLeaf::Roots
            | ApartLeaf::DomainValues
            | ApartLeaf::Reading
            | ApartLeaf::InjectionSorts
            | ApartLeaf::ListLengths
            | ApartLeaf::StatedSymbols
            | ApartLeaf::Injection => None,
        };
        ConstructorGround::weakest(leaf, self.lifted)
    }

    /// Two fixed roots that differ have disjoint denotations. Where one is a free constructor's
    /// application, by that constructor's no confusion, whose ground the route records
    /// ([`ConstructorGround`]).
    ///
    /// An application (a free constructor's or a certified equation head's) against an
    /// injection is not apart by the kinds of the two roots: what parts them is
    /// kk:t401-inj-ctor-distinct's convention, which holds only of a symbol in its scope at the
    /// injection's source ([`Self::of_convention_injection`], reading nothing, settled). Outside
    /// it (a symbol with `anywhere{}()`, `function{}()` or another excluded key, one an overload
    /// attribute names, one with sort variables, a source not strictly below the result sort,
    /// or any symbol of a text that declares several `sortInjection{}()` symbols,
    /// kk:t841-several-sort-injections (4)) no sentence and no reading states the two apart, so
    /// the pair is [`ConstructorGround::Unstated`]: separated in no scope, which every reader
    /// of the ground leaves undecided.
    pub(crate) fn of_roots(_witness: RootsDiffer<'_>, left: Fixed<'_>, right: Fixed<'_>) -> Self {
        let injection = |fixed: Fixed<'_>| matches!(fixed.root, FixedRoot::Injection);
        let application = |fixed: Fixed<'_>| {
            matches!(
                fixed.root,
                FixedRoot::FreeConstructor | FixedRoot::EquationHead(_)
            )
        };
        if (injection(left) && application(right)) || (application(left) && injection(right)) {
            return Self::of_convention_injection(left.term, right.term).unwrap_or(Self::at(
                ApartLeaf::Constructors(ConstructorGround::Unstated),
            ));
        }
        let free = |fixed: Fixed<'_>| matches!(fixed.root, FixedRoot::FreeConstructor);
        if !free(left) && !free(right) {
            return Self::at(ApartLeaf::Roots);
        }
        Self::at(ApartLeaf::Constructors(
            ConstructorGround::of_constructor_clash(left.term, right.term),
        ))
    }

    /// Two domain values (`RootComparison::DomainValues`) with different values, or with sorts
    /// that no instance of their sort variables makes one. A pair of hookless literals
    /// ([`Term::holds_hookless_literal`]) of one sort and different texts is not apart by this
    /// alone: that two such values share no element is sentence (a) of
    /// kk:t440-hookless-token-dv, a reading ([`Self::hookless_pair`], [`Self::of_hookless_literals`]).
    #[must_use]
    pub(crate) fn of_domain_values(left: Fixed<'_>, right: Fixed<'_>) -> Option<Self> {
        match (left.term.kind(), right.term.kind()) {
            (
                TermKind::DomainValue {
                    sort: left_sort,
                    value: left_value,
                },
                TermKind::DomainValue {
                    sort: right_sort,
                    value: right_value,
                },
            ) => (sort_relation(left_sort, right_sort) == SortRelation::Distinct
                || (left_value != right_value
                    && ReadingPair::of_domain_values(left.term, right.term).is_none()))
            .then_some(Self::at(ApartLeaf::DomainValues)),
            _ => None,
        }
    }

    /// The route of two domain values (`RootComparison::DomainValues`) that
    /// [`Self::of_domain_values`] leaves undecided, where their separation rests on a reading
    /// ([`ReadingPair`]).
    #[must_use]
    pub(crate) fn reading_pair(left: Fixed<'_>, right: Fixed<'_>) -> Option<ReadingPair> {
        ReadingPair::of_domain_values(left.term, right.term)
    }

    /// Two domain values of different texts whose separation rests on a reading the work took
    /// ([`ReadingPair::separates`]).
    pub(crate) fn of_reading_pair(_read: PairRead) -> Self {
        Self::at(ApartLeaf::Reading)
    }

    /// Two injections the sort graph separates (`InjectionComparison::Distinct`).
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    pub(crate) fn of_injection_sorts(comparison: &InjectionComparison) -> Option<Self> {
        match comparison {
            InjectionComparison::Distinct => Some(Self::at(ApartLeaf::InjectionSorts)),
            InjectionComparison::Compare(..) | InjectionComparison::Undecided => None,
        }
    }

    /// Two applications of one free symbol, or of one symbol a written sentence states one way
    /// ([`SameApplication::of_stated_one_way`]), are apart when a pair of their arguments is. The
    /// route keeps the argument pair's, and at a free constructor adds the ground of its
    /// injectivity ([`ConstructorGround::of_decomposition`]); a symbol stated one way, or one way
    /// by `injective{}()`, adds no constructor ground.
    pub(crate) fn through_argument(same: SameApplication<'_>, argument: Apart) -> Self {
        let lifted = same
            .free_constructor
            .map(ConstructorGround::of_decomposition);
        Self {
            leaf: argument.leaf,
            lifted: argument.lifted.max(lifted),
        }
    }

    /// Two written lists of different lengths ([`WrittenLists`]): by kk:t34-collection-values
    /// [ruling.kore] (2)(c), `P` is `\bottom` where `n` and `m` differ, so the two share no
    /// element.
    #[must_use]
    pub(crate) fn of_list_lengths(lists: WrittenLists<'_>) -> Option<Self> {
        (!lists.same_length()).then_some(Self::at(ApartLeaf::ListLengths))
    }

    /// Two written lists of one length ([`WrittenLists`]) whose items at one position are apart:
    /// by kk:t34-collection-values [ruling.kore] (2)(c), an element of both is one only where
    /// every pair of items at one position is equal, and an apart pair has no element in common.
    /// The route is the item pair's.
    #[must_use]
    pub(crate) fn through_list_item(lists: WrittenLists<'_>, item: Apart) -> Option<Self> {
        lists.same_length().then_some(item)
    }

    /// Two applications of different symbols that a written sentence of the definition states
    /// apart: form F2 of `k_rust_kore::kore::stated_facts`, `\not(\and(f(X̄), g(Ȳ)))` with the
    /// variables pairwise different, which the load records in both symbols'
    /// [`super::StatedSymbolFacts`]. By the meaning of negation and conjunction
    /// (introduction-to-matching-logic.tex:732-736) the sentence states that no element is in
    /// both images at any elements of the arguments, and an application at argument patterns
    /// denotes the union of its values at their elements, so `f(s̄)` and `g(t̄)` share no
    /// element whatever `s̄` and `t̄` are. Read only as stated: a pair no sentence names is no
    /// witness, whatever the symbols' names, arities or attributes.
    #[must_use]
    pub(crate) fn of_stated_symbols(left: &Term, right: &Term) -> Option<Self> {
        match (left.kind(), right.kind()) {
            (
                TermKind::Application { symbol: left, .. },
                TermKind::Application { symbol: right, .. },
            ) if left.name != right.name
                && left.attributes.stated_facts().apart_from(&right.name) =>
            {
                Some(Self::at(ApartLeaf::StatedSymbols))
            }
            _ => None,
        }
    }

    /// An application of a symbol `c : S1 ... Sn -> S` and an injection `inj{S', S}(t)`, in
    /// either order, where kk:t401-inj-ctor-distinct's convention holds of `c` at `S'`
    /// ([`super::SymbolAttributes::apart_from_injection`]): the theory holds
    /// `\not(\and(c(X̄), inj{S', S}(Y)))` ([ruling.kore] (6)), whose element variables range
    /// over every element, so by the meaning of negation and conjunction
    /// (introduction-to-matching-logic.tex:732-736) no element is in both images at any
    /// elements of the arguments, and an application at argument patterns denotes the union of
    /// its values at their elements (tex:704-715): `c(s̄)` and `inj{S', S}(t)` share no element
    /// whatever `s̄` and `t` are. The injection's target must be `c`'s result sort, which the
    /// convention fixes; a symbol with sort variables is in no scope.
    #[must_use]
    pub(crate) fn of_convention_injection(left: &Term, right: &Term) -> Option<Self> {
        let selected =
            |application: &Term, injection: &Term| match (application.kind(), injection.kind()) {
                (
                    TermKind::Application {
                        symbol,
                        sort_arguments,
                        ..
                    },
                    TermKind::Injection { source, target, .. },
                ) => {
                    sort_arguments.is_empty()
                        && symbol.sort_variables.is_empty()
                        && *target == symbol.result_sort
                        && symbol.attributes.apart_from_injection(source)
                }
                _ => false,
            };
        (selected(left, right) || selected(right, left)).then_some(Self::at(ApartLeaf::Injection))
    }

    /// R-eq: disjoint denotations are equal exactly when both are empty.
    /// A provably defined side rules out equality; otherwise both sides must be undefined.
    pub(crate) fn equality(
        self,
        left: Term,
        right: Term,
        defined: impl Fn(&Term) -> bool,
    ) -> Predicate {
        if defined(&left) || defined(&right) {
            Predicate::False
        } else {
            Predicate::And(
                vec![
                    Predicate::Not(Arc::new(Predicate::Ceil(left))),
                    Predicate::Not(Arc::new(Predicate::Ceil(right))),
                ]
                .into(),
            )
        }
    }
}

/// Witness that two concrete terms are not `\equals`, the answer of `Term::structurally_distinct_with`.
/// Zero-sized; minted only from an [`Apart`] after the caller's gates: both terms concrete, and
/// one of them defined (`ceil_free`, or under kk:t397's reading `functional-axiom` where the
/// reader's scope takes it), without which two apart terms are equal where both are `\bottom`
/// ([`Apart::equality`]).
#[derive(Debug)]
pub(crate) struct Distinct(());

impl Distinct {
    /// R-ground: concrete terms contain no variables or function applications.
    /// The apartness witness uses a certificate for any equation head that decides, so the
    /// concrete pair shares no value; with one side defined (the caller's gate) they differ.
    #[must_use]
    pub(crate) fn of_concrete(_apart: Apart) -> Self {
        Self(())
    }
}

/// `variable` occurs in `term` below at least one free-constructor application, and through
/// such applications only, so `variable = term` has no finite solution. A path through an
/// injection makes no cycle: that shape is withheld pending KRS's catalogue entry on it
/// (`rigid_occurrence`). Built only by `rigid_occurrence`; a caller outside the crate can read
/// a cycle but not build one.
///
/// ```compile_fail
/// use k_rust_backend::term::{Term, Variable, head::RigidCycle};
/// fn cycle(variable: Variable, term: Term) -> Option<RigidCycle> {
///     Some(RigidCycle { variable, term })
/// }
/// ```
///
/// ```
/// use k_rust_backend::term::{Term, Variable, head::RigidCycle};
/// fn cycle(variable: Variable, term: Term) -> Option<RigidCycle> {
///     let _ = (variable, term);
///     None
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RigidCycle {
    variable: Variable,
    term: Term,
}

impl RigidCycle {
    /// The variable that occurs in its own binding.
    #[must_use]
    pub fn variable(&self) -> &Variable {
        &self.variable
    }

    /// The term the variable would be bound to.
    #[must_use]
    pub fn term(&self) -> &Term {
        &self.term
    }

    /// Whether an occurrence of the variable that makes the cycle lies below a `kseq`
    /// application. That `X = kseq(I, X)` has no solution rests on sentence (c) of
    /// kk:t104-kseq-attributes, every element of `SortK{}` a finite sequence, which no attribute
    /// of the written KORE carries: injectivity and distinctness from `dotk` hold of infinite
    /// sequences too. A cycle through `kseq` beside another free constructor rests on that
    /// beside kk:t710-ctor-terms-finite's `generated`, and a cycle through no `kseq` on
    /// `generated` alone ([`Self::refutes`]): no cycle is refuted by syntax alone.
    #[must_use]
    pub(crate) fn through_k_sequence(&self) -> bool {
        occurs_rigidly_below_k_sequence(&self.variable, &self.term, false)
    }

    /// Whether an occurrence of the variable that makes the cycle lies below `kseq` applications
    /// only: every free constructor on its path from the root is `kseq`.
    fn through_k_sequences_only(&self) -> bool {
        occurs_below_k_sequences_only(&self.variable, &self.term)
    }

    /// Whether a step may refute `variable = term` by this cycle, which rests on the cycle's
    /// constructors building finite terms only, a reading no attribute of the written KORE
    /// carries (no confusion holds of an element `e = s(e)` too, kk:t710-ctor-terms-finite
    /// (3)). Where some occurrence lies below `kseq` applications only, the refutation rests on
    /// sentence (c) of kk:t104-kseq-attributes, every element of `SortK{}` a finite sequence
    /// (`k-sequence-freeness`'s `free-sequences`). Otherwise it rests on
    /// kk:t710-ctor-terms-finite's `generated` (`constructor-terms-finite`), every element of a
    /// constructor family a finite term of its constructors, and, where the cycle also passes a
    /// `kseq`, on `free-sequences` beside it. Each is asked here: a default-mode run takes it
    /// and records it, a strict run stops there, and work no run answers with withholds, leaving
    /// the pair to its caller, which keeps it as an equation (one-step admits a solution).
    ///
    /// `generated` restricts a no junk to finite terms; it states nothing where no no junk is
    /// stated (kk:t710-ctor-terms-finite (5)), and it gives acyclicity only with the no confusion
    /// of the cycle's constructors (its (1)). So a cycle through constructors other than `kseq`
    /// rests on two more facts, asked with `generated` as one ([`Self::refutes_through_family`]):
    ///
    /// - the no junk of each of their sorts: a written no-junk sentence of the sort
    ///   ([`crate::definition::BackendDefinition::finite_constructor_heads`]) states it in every
    ///   reading; where none is written (or no definition is at hand), the attribute
    ///   `constructor{}()` states it under kk:t396-ctor-attribute-alone's default
    ///   `constructors-unless-equated` alone;
    /// - the no confusion of each constructor that is a member of an overload family, which no
    ///   reading of kk:t396 states (its reason on members): its injectivity and its apartness from
    ///   the sort's other generators at uncovered arguments are
    ///   kk:t407-overload-uncovered#overload-equal's (revised 2026-12-04: in a family closed
    ///   under meets each member is injective at every argument), asked as every separation of a
    ///   member is ([`crate::open_point::separates_overload_family`]). A member of a family no
    ///   reading of kk:t407 rules has no stated no confusion, so the cycle refutes nothing;
    /// - the no confusion of each other constructor of the cycle. Every reading of kk:t396 states
    ///   it where no sentence equates the constructor's terms (`ConstructorGround::ReadingFree`).
    ///   Of a constructor a written sentence equates with a variable of its sort, only the
    ///   default `constructors-unless-equated` states it (`ConstructorGround::AttributeOnly`), so
    ///   that reading is asked even where the sort writes its no junk. Of a constructor that
    ///   carries `unit{}()` the default states none (kk:t396 (11),
    ///   `ConstructorGround::DefaultStatesNothing`), and its unit law (kk:t100-ctor-unit (2))
    ///   makes `Y = c(Y, e())` hold at every `Y`: the cycle refutes nothing and asks nothing.
    ///   A constructor that heads a written equation's left side is no free constructor, so it
    ///   is on no cycle ([`rigid_occurrence`]).
    #[must_use]
    pub(crate) fn refutes(
        &self,
        definition: Option<&crate::definition::BackendDefinition>,
    ) -> bool {
        use crate::open_point::{Answer, K_SEQUENCE_FREE_SEQUENCES, OpenPoint, answer};
        if self.through_k_sequences_only() {
            return answer(OpenPoint::K_SEQUENCE_FREENESS, &[K_SEQUENCE_FREE_SEQUENCES])
                == Answer::Read;
        }
        self.refutes_through_family(definition)
    }

    /// [`Self::refutes`] for a cycle that passes a constructor other than `kseq`: asks
    /// kk:t407-overload-uncovered's row where a member of an overload family is on the cycle,
    /// kk:t396-ctor-attribute-alone's `constructors-unless-equated` where some sort of the
    /// cycle's constructors writes no no junk or one of them is equated with a variable of its
    /// sort, and kk:t710-ctor-terms-finite's `generated`
    /// (beside `free-sequences` where the cycle passes a `kseq`). The refutation needs them all,
    /// so they are asked as one: a default-mode run records each, a strict run stops once at the
    /// joint set of the points it does not take
    /// ([`crate::open_point::PendingReads::stop_jointly`]); where the scope takes not every one
    /// otherwise (a withholding scope, a family whose pick states nothing), they are asked again
    /// in the scope one by one, the member's row first. A cycle through a constructor that
    /// carries `unit{}()` refutes nothing and asks nothing. Past the strict stop, a cycle beside
    /// a generator of its sorts not decided apart from its constructors (a constructor heading a
    /// no-claim equation, or an injection t401 does not separate) is withheld, recording nothing
    /// ([`withheld_beside_unseparated_generators`]).
    fn refutes_through_family(
        &self,
        definition: Option<&crate::definition::BackendDefinition>,
    ) -> bool {
        use crate::open_point::{
            Answer, CONSTRUCTOR_TERMS_GENERATED, CONSTRUCTORS_UNLESS_EQUATED,
            K_SEQUENCE_FREE_SEQUENCES, OpenPoint, OverloadSteps, answer, provisionally,
            separates_overload_family,
        };
        let mut constructors = Vec::new();
        rigid_path_constructors(&self.variable, &self.term, &mut constructors);
        // A constructor whose no confusion the default states nothing of (a `unit{}()`
        // constructor, kk:t396 (11)) gives no acyclicity with `generated` (kk:t710 (1)): its
        // unit law `c(K, e()) = K` (kk:t100-ctor-unit (2)) makes `Y = c(Y, e())` hold at every
        // `Y`. The pair stays undecided, which holds in every reading, so nothing is asked.
        if constructors
            .iter()
            .any(|symbol| ConstructorGround::default_states_nothing(symbol))
        {
            return false;
        }
        let mut members: Option<OverloadSteps> = None;
        for symbol in &constructors {
            if symbol.attributes.overload_family.is_none() {
                continue;
            }
            let Some(steps) = OverloadSteps::of_member(symbol) else {
                return false;
            };
            members = Some(members.map_or(steps, |earlier| earlier & steps));
        }
        // The default `constructors-unless-equated` states the no junk of a sort that writes
        // none, and the no confusion of a constructor a written sentence equates with a variable
        // of its sort (`ConstructorGround::AttributeOnly`): one reading, asked once for both.
        let rests_on_default = constructors.iter().any(|symbol| {
            symbol.attributes.equated_with_variable()
                || definition.is_none_or(|definition| {
                    definition
                        .finite_constructor_heads(&symbol.result_sort)
                        .is_none()
                })
        });
        let finite: &[crate::open_point::ParameterReading] = if self.through_k_sequence() {
            &[CONSTRUCTOR_TERMS_GENERATED, K_SEQUENCE_FREE_SEQUENCES]
        } else {
            &[CONSTRUCTOR_TERMS_GENERATED]
        };
        let separated = || members.is_none_or(separates_overload_family);
        let by_default = || {
            !rests_on_default
                || answer(
                    OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                    &[CONSTRUCTORS_UNLESS_EQUATED],
                ) == Answer::Read
        };
        let generated = || answer(OpenPoint::CONSTRUCTOR_TERMS_FINITE, finite) == Answer::Read;
        // Every point is asked, whatever an earlier one gives, so a strict run stops at them
        // together.
        let (taken, asks) = provisionally(|| {
            let separated = separated();
            let by_default = by_default();
            let generated = generated();
            separated && by_default && generated
        });
        if asks.stop_jointly() {
            return false;
        }
        // Past the strict stop, which stays joint: a default run withholds here, recording
        // nothing ([`withheld_beside_unseparated_generators`]).
        if definition.is_some_and(|definition| {
            withheld_beside_unseparated_generators(&constructors, definition)
        }) {
            return false;
        }
        if asks.record() {
            return taken;
        }
        separated() && by_default() && generated()
    }
}

/// Whether a cycle through the free constructors `constructors` (none of them `kseq`, none
/// carrying `unit{}()`) is withheld because some generator of one of their result sorts is not
/// decided apart from them (CYCLEWITH; KCore Q-Y1, 2026-12-04). `generated`
/// (kk:t710-ctor-terms-finite) makes every element a finite term of the sort's generators, and
/// gives acyclicity only with the no confusion between each generator and the cycle's
/// constructors (its (1)). Three kinds of generator lack it under the default:
///
/// - a symbol of the sort that carries `constructor{}()` and heads an equation that is no claim:
///   `unit{}()` (kk:t100-ctor-unit [ruling.kore] (2)), a written equation's left side, or the
///   law a convention keyed on `assoc{}()`, `comm{}()` or `idem{}()` adds
///   (kk:t406-ctor-algebraic-attribute [ruling.kore] (5); `SymbolAttributes::constructor_equated`
///   covers both). The default `constructors-unless-equated` of kk:t396-ctor-attribute-alone
///   states no no confusion of it (its (11)), so a model may identify one of its terms with a
///   term of the cycle: over `a`, `e`, `k`, `g` with `g` carrying `unit{}(e())`, the terms
///   modulo both unit laws plus `g(a, a) = k(g(a, a))` keep everything the default states, and
///   `Y = g(a, a)` solves `Y = k(Y)`. "Decided apart" is never read here: at a unit head a
///   written no confusion with `k` is t100 (4)(a)'s erratum form, dropped, or contradicts the
///   unit law (no model); at another equation head a written apartness may restore the
///   refutation only where it is consistent with the equation (an `idem{}()` law makes
///   `g(k(a), k(a)) = k(a)` both), which no step shows yet, so the cycle withholds;
/// - an injection from a sort strictly below the result sort, where kk:t401-inj-ctor-distinct's
///   convention does not hold the cycle's constructor apart from it
///   (`SymbolAttributes::apart_from_injection`; its [ruling.kore] (4) scope test). A member of
///   an overload family is left to kk:t407-overload-uncovered's row, which the cycle asks
///   ([`crate::open_point::separates_overload_family`]): its apartness from an injection is
///   that row's point, not t401's;
/// - a domain value of a sort that has them, by a sort hook or by `hasDomainValues{}()` with
///   none (kk:t396 (13), (14); a8's ruling from KCore, AUDIT396): no reading states a
///   constructor apart from a domain value.
///
/// A constructor a written sentence equates with a variable of its sort
/// (`SymbolAttributes::equated_with_variable`) heads no equation's left side: the default keeps
/// its no confusion, so it withholds nothing.
fn withheld_beside_unseparated_generators(
    constructors: &[Arc<super::Symbol>],
    definition: &BackendDefinition,
) -> bool {
    let heads_no_claim_equation = |symbol: &super::Symbol| {
        symbol.attributes.declares_constructor()
            && (ConstructorGround::default_states_nothing(symbol)
                || !symbol.attributes.algebraic_axioms().is_empty())
    };
    let sorts = constructors
        .iter()
        .map(|symbol| &symbol.result_sort)
        .collect::<std::collections::BTreeSet<_>>();
    if definition
        .symbols()
        .values()
        .any(|symbol| sorts.contains(&symbol.result_sort) && heads_no_claim_equation(symbol))
    {
        return true;
    }
    // A sort with domain values (a sort hook, or `hasDomainValues{}()` without one) has them
    // among its generators (kk:t396-ctor-attribute-alone (13), (14); a8's ruling from KCore,
    // AUDIT396), and no reading states a constructor apart from a domain value (its (13)): at
    // such a sort `g(v) = v` keeps everything the default states, and `Y = v` solves `Y = g(Y)`.
    // A sort that is no application of a declared sort is not known to have none.
    if sorts.iter().any(|sort| match sort.node() {
        SortNode::Application { name, .. } => definition
            .sorts()
            .get(name)
            .is_none_or(|info| info.hook.is_some() || info.has_domain_values),
        SortNode::Variable(_) => true,
    }) {
        return true;
    }
    constructors.iter().any(|symbol| {
        if symbol.attributes.overload_family.is_some() {
            return false;
        }
        definition
            .sort_graph()
            .closures()
            .find(|(sort, _)| sort.sort() == &symbol.result_sort)
            .is_some_and(|(_, below)| {
                below.iter().any(|lower| {
                    lower.sort() != &symbol.result_sort
                        && !symbol.attributes.apart_from_injection(lower.sort())
                })
            })
    })
}

/// Whether `variable` occurs in `term` through `kseq` applications only, the free constructor
/// `kseq` at every node of the path above it (`term` itself an application).
#[deny(clippy::wildcard_enum_match_arm)]
fn occurs_below_k_sequences_only(variable: &Variable, term: &Term) -> bool {
    if !term.attributes().variables.contains(variable) {
        return false;
    }
    match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            matches!(symbol.attributes.head_role(), HeadRole::FreeConstructor)
                && symbol.is(k_rust_kore::names::WellKnownSymbol::KSeq)
                && arguments.iter().any(|argument| {
                    matches!(argument.kind(), TermKind::Variable(found) if found == variable)
                        || occurs_below_k_sequences_only(variable, argument)
                })
        }
        TermKind::Variable(_)
        | TermKind::Injection { .. }
        | TermKind::And(..)
        | TermKind::DomainValue { .. }
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => false,
    }
}

/// Whether `variable` occurs in `term` through free-constructor applications only, below at
/// least one `kseq` application (`below` if one is above `term` already). A path through an
/// injection is no path of a cycle (`rigid_occurrence`).
#[deny(clippy::wildcard_enum_match_arm)]
fn occurs_rigidly_below_k_sequence(variable: &Variable, term: &Term, below: bool) -> bool {
    if !term.attributes().variables.contains(variable) {
        return false;
    }
    match term.kind() {
        TermKind::Variable(found) => below && found == variable,
        TermKind::Application {
            symbol, arguments, ..
        } => match symbol.attributes.head_role() {
            HeadRole::FreeConstructor => {
                let below = below || symbol.is(k_rust_kore::names::WellKnownSymbol::KSeq);
                arguments
                    .iter()
                    .any(|argument| occurs_rigidly_below_k_sequence(variable, argument, below))
            }
            HeadRole::EquationHead
            | HeadRole::Function { .. }
            | HeadRole::Uninterpreted
            | HeadRole::Plain
            | HeadRole::Residual => false,
        },
        TermKind::Injection { .. }
        | TermKind::And(..)
        | TermKind::DomainValue { .. }
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => false,
    }
}

/// A [`RigidCycle`] when `variable` occurs in `term` below a free-constructor application,
/// through such applications only. A free constructor builds a value from the values of its
/// arguments, strictly larger than each of them, so no finite value equals a value built around
/// itself. An occurrence under any other root (a function, an equation head, a collection, a
/// conjunction) may disappear when that root is evaluated, and `term` being `variable` itself is
/// no cycle.
///
/// That every value is finite is no attribute of the written KORE, so the cycle found here is
/// no refutation by itself, through any free constructor: a step refutes the equation by it only
/// where it reads the finiteness the cycle rests on ([`RigidCycle::refutes`]),
/// kk:t104-kseq-attributes (c) through `kseq` alone, kk:t710-ctor-terms-finite's `generated`
/// through any other free constructor (beside (c) where the path also passes a `kseq`).
///
/// An occurrence under an injection, such as `X = c(inj(X))` or `X = inj(c(X))`, is no cycle
/// either. An injection is no `constructor{}()` symbol, and no sentence of the catalogue says
/// that a value built through one is never one of its own parts:
/// `kk:t401-inj-ctor-distinct` separates an injection's root from a constructor's, which says
/// nothing of acyclicity, and `kk:t396-ctor-attribute-alone` speaks of constructors only. The
/// shape is withheld pending KRS's entry on it, in every reading mode alike, since no registry
/// parameter covers it to read: the caller keeps the pair, as it keeps a cycle through a
/// function, and never binds `variable` to a term containing it.
#[must_use]
#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn rigid_occurrence(variable: &Variable, term: &Term) -> Option<RigidCycle> {
    let below = match term.shape() {
        Shape::Application(HeadRole::FreeConstructor) => occurs_rigidly(variable, term),
        Shape::Injection
        | Shape::Application(
            HeadRole::EquationHead
            | HeadRole::Function { .. }
            | HeadRole::Uninterpreted
            | HeadRole::Plain
            | HeadRole::Residual,
        )
        | Shape::Variable
        | Shape::And
        | Shape::DomainValue
        | Shape::Collection(_) => false,
    };
    below.then(|| RigidCycle {
        variable: variable.clone(),
        term: term.clone(),
    })
}

/// Push to `found` the free constructors other than `kseq` on the paths through which `variable`
/// occurs in `term` through free-constructor applications only ([`occurs_rigidly`]), and give
/// whether such a path exists: the constructors whose sorts' no junk and whose no confusion a
/// refutation by the cycle rests on ([`RigidCycle::refutes`]).
#[deny(clippy::wildcard_enum_match_arm)]
fn rigid_path_constructors(
    variable: &Variable,
    term: &Term,
    found: &mut Vec<Arc<super::Symbol>>,
) -> bool {
    if !term.attributes().variables.contains(variable) {
        return false;
    }
    match term.kind() {
        TermKind::Variable(occurrence) => occurrence == variable,
        TermKind::Application {
            symbol, arguments, ..
        } => match symbol.attributes.head_role() {
            HeadRole::FreeConstructor => {
                let mut on_path = false;
                for argument in arguments.iter() {
                    on_path |= rigid_path_constructors(variable, argument, found);
                }
                if on_path
                    && !symbol.is(k_rust_kore::names::WellKnownSymbol::KSeq)
                    && !found.iter().any(|known| known.name == symbol.name)
                {
                    found.push(symbol.clone());
                }
                on_path
            }
            HeadRole::EquationHead
            | HeadRole::Function { .. }
            | HeadRole::Uninterpreted
            | HeadRole::Plain
            | HeadRole::Residual => false,
        },
        TermKind::Injection { .. }
        | TermKind::And(..)
        | TermKind::DomainValue { .. }
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => false,
    }
}

/// Whether `variable` is `term` or occurs in it through free-constructor applications only; a
/// path through an injection is withheld (`rigid_occurrence`).
#[deny(clippy::wildcard_enum_match_arm)]
fn occurs_rigidly(variable: &Variable, term: &Term) -> bool {
    if !term.attributes().variables.contains(variable) {
        return false;
    }
    match term.kind() {
        TermKind::Variable(found) => found == variable,
        TermKind::Application {
            symbol, arguments, ..
        } => match symbol.attributes.head_role() {
            HeadRole::FreeConstructor => arguments
                .iter()
                .any(|argument| occurs_rigidly(variable, argument)),
            HeadRole::EquationHead
            | HeadRole::Function { .. }
            | HeadRole::Uninterpreted
            | HeadRole::Plain
            | HeadRole::Residual => false,
        },
        TermKind::Injection { .. }
        | TermKind::And(..)
        | TermKind::DomainValue { .. }
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => false,
    }
}

/// Whether `term` is a ground term that is a normal form by the mark: concrete after
/// normalization (ground, every root one a normal form can have) and marked `evaluated`, which
/// construction sets on free-constructor applications over marked arguments and the simplifier
/// sets only with its certificate. The one definition of the test.
#[must_use]
pub(crate) fn certified_ground_normal_form(term: &Term) -> bool {
    term.concrete_after_normalization() && term.attributes().value_claimed()
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::*;
    use crate::term::{AlgebraicAxioms, FunctionType, Sort, Symbol, SymbolType};

    /// The 18415fba definition: `wrap` is an equation head with the equation `wrap(s(z)) =
    /// wrap(z)` (emitted with an `\in` binder, as kompile emits anywhere rules); it also carries
    /// `injective`, which no reading of it may rely on. `wrap` states its one value by the
    /// sentence kompile writes for a `functional` production, so its rigid normal forms, which
    /// these classifier tests read outside every run, rest on no reading (with `functional{}()`
    /// alone they would rest on kk:t397's `functional-axiom`, which no run here takes).
    fn definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                sort SortW{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol wrap{}(SortNat{}) : SortW{} [anywhere{}(), functional{}(), injective{}()]
                axiom{R} \exists{R}(V:SortW{}, \equals{SortW{}, R}(V:SortW{}, wrap{}(X:SortNat{}))) []
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(\in{SortNat{}, R}(X0:SortNat{}, s{}(z{}())), \top{R}())
                    ),
                    \equals{SortW{}, R}(
                        wrap{}(X0:SortNat{}),
                        \and{SortW{}}(wrap{}(z{}()), \top{SortW{}}())
                    )
                ) [label{}("collapse"), anywhere{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    fn internal(definition: &BackendDefinition, source: &str) -> Term {
        definition
            .internalize_term(&parse_pattern(source).expect("term should parse"), &[])
            .expect("term should internalize")
    }

    fn sort() -> Sort {
        Sort::simple("SortS")
    }

    fn variable(name: &str) -> Variable {
        Variable::new(name, sort())
    }

    fn var(name: &str) -> Term {
        Term::variable(variable(name))
    }

    fn symbol(name: &str, arity: usize, build: impl FnOnce(&mut Symbol)) -> Arc<Symbol> {
        let mut symbol = Symbol::constructor(name, vec![sort(); arity], sort());
        build(&mut symbol);
        Arc::new(symbol)
    }

    fn apply(symbol: &Arc<Symbol>, arguments: Vec<Term>) -> Term {
        Term::application(symbol.clone(), Vec::new(), arguments)
    }

    fn function(name: &str, arity: usize) -> Arc<Symbol> {
        symbol(name, arity, |symbol| {
            symbol
                .attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
        })
    }

    fn fixed(head: Head<'_>) -> Fixed<'_> {
        match head {
            Head::Fixed(fixed) => fixed,
            Head::Open(_) | Head::Residual => panic!("expected a fixed root, got {head:?}"),
        }
    }

    fn value(term: &Term) -> Fixed<'_> {
        fixed(classify_value(term, &mut NoEvidence))
    }

    /// Acceptance (18415fba): the subject `wrap(s(X))` has no evidence (the equation `wrap(s(z))
    /// = wrap(z)` rewrites its instance at `X = z`), so its root is open, while the same term as
    /// a rewrite rule's left-hand side is fixed as written.
    #[test]
    fn an_unscanned_equation_head_is_open_as_a_value_and_fixed_as_written() {
        let definition = definition();
        let redex = internal(&definition, "wrap{}(s{}(X:SortNat{}))");
        assert!(matches!(
            classify_value(&redex, &mut Scanned(&definition)),
            Head::Open(Open::EquationHead)
        ));
        let as_written = fixed(classify_pattern(PatternReading::AsWritten, &redex));
        assert!(as_written.term().ptr_eq(&redex));
        assert_eq!(
            as_written.root(),
            FixedRoot::EquationHead(NormalEvidence(Source::AsWritten))
        );
        assert!(matches!(
            classify_pattern(PatternReading::UpToEquations, &redex),
            Head::Open(Open::EquationHead)
        ));
        // No equation reaches an instance of `wrap(s(s(X)))`, so the scan fixes its root.
        let normal = internal(&definition, "wrap{}(s{}(s{}(X:SortNat{})))");
        assert_eq!(
            fixed(classify_value(&normal, &mut Scanned(&definition))).root(),
            FixedRoot::EquationHead(NormalEvidence(Source::InstanceNormal))
        );
    }

    /// Each oracle answers from its own source only.
    #[test]
    fn each_oracle_fixes_an_equation_head_from_its_own_source() {
        let definition = definition();
        let plain = internal(&definition, "wrap{}(z{}())");
        let marked = plain.with_evaluated_mark_for_test();
        let redex = internal(&definition, "wrap{}(s{}(z{}()))").with_evaluated_mark_for_test();
        let root = |term: &Term, normal: &mut dyn NormalForms| match classify_value(term, normal) {
            Head::Fixed(fixed) => Some(fixed.root()),
            Head::Open(open) => {
                assert_eq!(open, Open::EquationHead);
                None
            }
            Head::Residual => panic!("wrap is no macro"),
        };
        let certified = Some(FixedRoot::EquationHead(NormalEvidence(Source::Certified)));
        let scanned = Some(FixedRoot::EquationHead(NormalEvidence(
            Source::InstanceNormal,
        )));
        assert_eq!(root(&marked, &mut NoEvidence), None);
        assert_eq!(root(&plain, &mut CertifiedOnly), None);
        assert_eq!(root(&marked, &mut CertifiedOnly), certified);
        assert_eq!(root(&plain, &mut Scanned(&definition)), scanned);
        assert_eq!(root(&redex, &mut Scanned(&definition)), None);
        assert_eq!(
            root(&marked, &mut CertifiedOrScanned(&definition)),
            certified
        );
        assert_eq!(root(&plain, &mut CertifiedOrScanned(&definition)), scanned);
        // The scan's subject side answers for its equation heads: the subject's root is the one
        // the equation is tried on, and any other application on that side is a subterm of an
        // instance-normal argument.
        let arguments = NormalArguments::of_subterms_for_test(&definition, &redex)
            .expect("the argument s(z) is instance-normal");
        assert_eq!(
            root(&redex, &mut InheritedFromArguments(arguments)),
            Some(FixedRoot::EquationHead(NormalEvidence(
                Source::ScannedSubject
            )))
        );
        assert_eq!(
            root(&plain, &mut InheritedFromArguments(arguments)),
            scanned
        );
        assert_eq!(NormalEvidence::certified(&plain), None);
        assert_eq!(
            NormalEvidence::certified(&internal(&definition, "s{}(z{}())")),
            None,
            "the mark on a free constructor is structure, not a certificate"
        );
        assert_eq!(NormalEvidence::given(), NormalEvidence(Source::Given));
        // The scan's equation side fixes an admitted head's root as the pattern writes it, also
        // on an application an equation reaches, and that evidence is not about a value.
        let pattern = Some(FixedRoot::EquationHead(NormalEvidence(
            Source::ScannedPattern,
        )));
        assert_eq!(root(&redex, &mut ScannedPatterns(&definition)), pattern);
        assert_eq!(root(&plain, &mut ScannedPatterns(&definition)), pattern);
        assert!(!NormalEvidence(Source::ScannedPattern).of_a_value());
    }

    /// An oracle cannot turn a pattern's reading into evidence about a value.
    #[test]
    #[cfg_attr(
        debug_assertions,
        should_panic(expected = "a value is not read as written")
    )]
    fn evidence_of_a_reading_does_not_fix_a_value() {
        struct Smuggled(NormalEvidence);
        impl NormalForms for Smuggled {
            fn evidence(&mut self, _application: &Term) -> Option<NormalEvidence> {
                Some(self.0)
            }
        }
        let definition = definition();
        let redex = internal(&definition, "wrap{}(s{}(X:SortNat{}))");
        let FixedRoot::EquationHead(as_written) =
            fixed(classify_pattern(PatternReading::AsWritten, &redex)).root()
        else {
            panic!("an equation head read as written is fixed");
        };
        assert!(matches!(
            classify_value(&redex, &mut Smuggled(as_written)),
            Head::Open(Open::EquationHead)
        ));
    }

    /// Every shape against both entry points.
    #[test]
    fn the_shape_decides_every_root_but_an_equation_head() {
        let constructor = symbol("c", 1, |_| {});
        let injective = symbol("inj", 1, |symbol| {
            symbol
                .attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            symbol.attributes = symbol.attributes.clone().with_injective(true);
        });
        let residual = symbol("m", 1, |symbol| symbol.attributes.macro_or_alias = true);
        let terms = [
            var("X"),
            Term::and(var("X"), var("Y")),
            Term::raw_domain_value(sort(), "1"),
            Term::injection(Sort::simple("SortSub"), sort(), var("X")),
            apply(&constructor, vec![var("X")]),
            apply(&function("f", 1), vec![var("X")]),
            apply(&injective, vec![var("X")]),
            apply(&residual, vec![var("X")]),
        ];
        let expected = [
            "Open(Variable)",
            "Open(And)",
            "Fixed(DomainValue)",
            "Fixed(Injection)",
            "Fixed(FreeConstructor)",
            "Open(Uninterpreted)",
            // `functional` and `injective` without `function`: the attribute adds nothing to the
            // one value `functional` states (kk:t493 unique-output), so the root is as open as
            // `functional` alone.
            "Open(Uninterpreted)",
            "Residual",
        ];
        let describe = |head: Head<'_>| match head {
            Head::Fixed(fixed) => format!("Fixed({:?})", fixed.root()),
            Head::Open(open) => format!("Open({open:?})"),
            Head::Residual => "Residual".to_owned(),
        };
        for (term, expected) in terms.iter().zip(expected) {
            for reading in [PatternReading::AsWritten, PatternReading::UpToEquations] {
                assert_eq!(describe(classify_pattern(reading, term)), expected);
            }
            assert_eq!(describe(classify_value(term, &mut NoEvidence)), expected);
        }
        assert_eq!(
            Term::injection(Sort::simple("SortSub"), sort(), var("X")).shape(),
            Shape::Injection
        );
    }

    /// Acceptance (f25d900c): a cycle through a function is no rigid cycle; one through free
    /// constructors only is. A path through an injection is withheld pending KRS's entry on it.
    #[test]
    fn a_rigid_cycle_runs_through_free_constructors_only() {
        let int = Sort::simple("SortInt");
        let x = Variable::new("X", int);
        let minus = Arc::new(Symbol {
            attributes: {
                let mut attributes = crate::term::SymbolAttributes::constructor();
                attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
                attributes.hook = Some("INT.sub".into());
                attributes
            },
            ..Symbol::constructor("Lbl'Unds'-Int'Unds'", vec![int; 2], int)
        });
        let inc_pos = Arc::new(Symbol {
            attributes: {
                let mut attributes = crate::term::SymbolAttributes::constructor();
                attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
                attributes
            },
            ..Symbol::constructor("LblincPos", vec![int], int)
        });
        let successor = Arc::new(Symbol::constructor("Lbls", vec![int], int));
        let wrap = Arc::new(Symbol {
            attributes: crate::term::SymbolAttributes::constructor().with_anywhere(true),
            ..Symbol::constructor("Lblwrap", vec![int], int)
        });
        let one = Term::raw_domain_value(int, "1");
        let through_function = apply(
            &inc_pos,
            vec![apply(&minus, vec![Term::variable(x.clone()), one])],
        );
        assert_eq!(rigid_occurrence(&x, &through_function), None);

        let through_constructor = apply(&successor, vec![Term::variable(x.clone())]);
        let cycle = rigid_occurrence(&x, &through_constructor).expect("X = s(X) is a cycle");
        assert_eq!(cycle.variable(), &x);
        assert_eq!(cycle.term(), &through_constructor);

        // `X = inj(s(X))` and `X = s'(inj(X))`: no cycle through an injection.
        let injected = Term::injection(int, sort(), through_constructor.clone());
        assert_eq!(rigid_occurrence(&x, &injected), None);
        let wrapper = Arc::new(Symbol::constructor("Lblwrapper", vec![sort()], int));
        let through_injection = apply(
            &wrapper,
            vec![Term::injection(int, sort(), Term::variable(x.clone()))],
        );
        assert_eq!(rigid_occurrence(&x, &through_injection), None);
        // A free-constructor-only path beside one through an injection still makes the cycle.
        let pair = Arc::new(Symbol::constructor("Lblpair", vec![int, sort()], int));
        let beside = apply(
            &pair,
            vec![
                Term::variable(x.clone()),
                Term::injection(int, sort(), Term::variable(x.clone())),
            ],
        );
        assert!(rigid_occurrence(&x, &beside).is_some());
        assert_eq!(rigid_occurrence(&x, &Term::variable(x.clone())), None);
        assert_eq!(
            rigid_occurrence(&x, &apply(&wrap, vec![Term::variable(x.clone())])),
            None,
            "an equation head may rewrite its argument away"
        );
        assert_eq!(
            rigid_occurrence(
                &x,
                &apply(
                    &successor,
                    vec![apply(&wrap, vec![Term::variable(x.clone())])]
                )
            ),
            None
        );
        let y = Variable::new("Y", int);
        assert_eq!(rigid_occurrence(&y, &through_constructor), None);
    }

    /// An algebraic application stays open; a free application pairs its arguments.
    #[test]
    fn an_algebraic_application_has_no_fixed_root() {
        let assoc = symbol("f", 2, |symbol| {
            symbol
                .attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            symbol.attributes = symbol
                .attributes
                .clone()
                .with_algebraic_axioms(AlgebraicAxioms::assoc());
        });
        let idem = symbol("g", 2, |symbol| {
            symbol
                .attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            symbol.attributes = symbol
                .attributes
                .clone()
                .with_algebraic_axioms(AlgebraicAxioms::idem());
        });
        let free = symbol("h", 2, |_| {});
        let a = apply(&symbol("a", 0, |_| {}), Vec::new());
        let b = apply(&symbol("b", 0, |_| {}), Vec::new());
        let c = apply(&symbol("c", 0, |_| {}), Vec::new());
        for algebraic in [&assoc, &idem] {
            let left = apply(algebraic, vec![a.clone(), var("X")]);
            let right = apply(
                algebraic,
                vec![apply(algebraic, vec![a.clone(), b.clone()]), c.clone()],
            );
            assert!(matches!(
                classify_value(&left, &mut NoEvidence),
                Head::Open(Open::Uninterpreted)
            ));
            assert!(matches!(
                classify_value(&right, &mut NoEvidence),
                Head::Open(Open::Uninterpreted)
            ));
        }
        let left = apply(&free, vec![a.clone(), var("X")]);
        let right = apply(&free, vec![b.clone(), c.clone()]);
        let RootComparison::SameApplication(same) = compare_roots(value(&left), value(&right))
        else {
            panic!("a free constructor pairs its arguments");
        };
        let pairs = same.pairs().collect::<Vec<_>>();
        assert_eq!(pairs, [(&a, &b), (&var("X"), &c)]);
    }

    /// The grounds of a constructor step: two free constructors no sentence states apart
    /// (`kseq` against `dotk`, `kseq` against `d`), and either's decomposition, rest on no
    /// reading, since no sentence equates their terms and every reading of kk:t396 then
    /// separates them alike (t396 reason (4), corrected ruling a8 2026-12-01); a constructor
    /// that heads an equation (`e`, `constructor_equated`) or carries `unit{}()` (`u`,
    /// `unit_law`), in a clash or a decomposition, rests on a pair the default
    /// `constructors-unless-equated` states nothing of (t396 (11), ruling a8 2026-12-01), while
    /// one a sentence equates with a variable (`v`) heads no left side, so the default keeps
    /// its no confusion: it rests on the attribute alone, as a constructor against a domain
    /// value does; a constructor against an injection reads nothing, kk:t401 and kk:t399
    /// being settled; two roots neither of which is a free constructor's ground nothing.
    #[test]
    fn constructor_grounds_part_kseq_injections_and_domain_values() {
        let kseq = symbol("kseq", 2, |_| {});
        let dotk = symbol("dotk", 0, |_| {});
        let other = symbol("d", 1, |_| {});
        let equated = symbol("e", 1, |symbol| {
            symbol.attributes.constructor_equated = true
        });
        let unit = symbol("u", 2, |symbol| symbol.attributes.unit_law = true);
        let variable_equated = symbol("v", 1, |symbol| {
            symbol.attributes.equated_with_variable = true
        });
        for (left, right) in [
            (&other, &equated),
            (&unit, &other),
            (&unit, &variable_equated),
        ] {
            assert_eq!(
                ConstructorGround::of_clash(left, right),
                ConstructorGround::DefaultStatesNothing
            );
        }
        for symbol in [&equated, &unit] {
            assert_eq!(
                ConstructorGround::of_decomposition(symbol),
                ConstructorGround::DefaultStatesNothing
            );
        }
        assert_eq!(
            ConstructorGround::of_clash(&other, &variable_equated),
            ConstructorGround::AttributeOnly
        );
        assert_eq!(
            ConstructorGround::of_decomposition(&variable_equated),
            ConstructorGround::AttributeOnly
        );
        assert_eq!(
            ConstructorGround::of_clash(&other, &other),
            ConstructorGround::ReadingFree
        );
        let one = Term::raw_domain_value(sort(), "1");
        let injection = Term::injection(Sort::simple("SortSub"), sort(), var("X"));
        let sequence = apply(&kseq, vec![var("X"), var("Y")]);
        let empty = apply(&dotk, Vec::new());
        let another = apply(&other, vec![one.clone()]);
        assert_eq!(
            ConstructorGround::of_clash(&kseq, &dotk),
            ConstructorGround::ReadingFree
        );
        assert_eq!(
            ConstructorGround::of_decomposition(&kseq),
            ConstructorGround::ReadingFree
        );
        assert_eq!(
            ConstructorGround::of_clash(&kseq, &other),
            ConstructorGround::ReadingFree
        );
        assert_eq!(
            ConstructorGround::of_differing_roots(&sequence, &empty),
            Some(ConstructorGround::ReadingFree)
        );
        // No reading of kk:t396 reaches a constructor against a domain value (t396 (13)), a
        // symbol without `constructor{}()` that is no production kk:t818 speaks of (`q`, an
        // `anywhere{}()` symbol no anywhere equation heads; t396 (6)), or a constructor of
        // another sort (t396 (6)); a production kk:t818 speaks of (`p`) rests on that row.
        let production = |name: &str, equated: bool| {
            symbol(name, 1, |symbol| {
                symbol.attributes.declared_constructor = false;
                symbol.attributes.anywhere = true;
                symbol.attributes.anywhere_equated = equated;
            })
        };
        let in_scope = apply(&production("p", true), vec![one.clone()]);
        let out_of_scope = apply(&production("q", false), vec![one.clone()]);
        let elsewhere = Term::application(
            Arc::new(Symbol::constructor(
                "e",
                vec![sort()],
                Sort::simple("SortOther"),
            )),
            Vec::new(),
            vec![one.clone()],
        );
        for (other, ground) in [
            (&one, ConstructorGround::Unstated),
            (&out_of_scope, ConstructorGround::Unstated),
            (&elsewhere, ConstructorGround::Unstated),
            (&in_scope, ConstructorGround::AnywhereCongruence),
        ] {
            for (left, right) in [(&another, other), (other, &another)] {
                assert_eq!(
                    ConstructorGround::of_differing_roots(left, right),
                    Some(ground),
                    "{left:?} against {right:?}"
                );
            }
        }
        assert!(!ConstructorGround::every_reading(Some(
            ConstructorGround::Unstated
        )));
        assert_eq!(
            ConstructorGround::weakest(
                Some(ConstructorGround::AttributeOnly),
                Some(ConstructorGround::AnywhereCongruence)
            ),
            Some(ConstructorGround::Unstated)
        );
        // A free constructor against an injection: parted by kk:t401-inj-ctor-distinct's
        // convention where it holds of the symbol at the injection's source (`parted`), reading
        // nothing; outside it (`other`, whose convention sources are empty, as in a text with
        // several `sortInjection{}()` symbols) the pair is separated in no scope.
        let parted = apply(
            &symbol("c", 1, |symbol| {
                symbol.attributes.apart_from_injections =
                    Arc::new(std::collections::BTreeSet::from([Sort::simple("SortSub")]));
            }),
            vec![one.clone()],
        );
        for (constructor, ground) in [
            (&parted, None),
            (&another, Some(ConstructorGround::Unstated)),
        ] {
            for (left, right) in [(constructor, &injection), (&injection, constructor)] {
                assert_eq!(
                    ConstructorGround::of_differing_roots(left, right),
                    ground,
                    "{left:?} against {right:?}"
                );
                let RootComparison::Distinct(witness) = compare_roots(value(left), value(right))
                else {
                    panic!("a free constructor and an injection differ");
                };
                assert_eq!(
                    Apart::of_roots(witness, value(left), value(right)).constructor_ground(),
                    ground,
                    "{left:?} against {right:?}"
                );
            }
        }
        assert_eq!(
            ConstructorGround::of_differing_roots(&one, &injection),
            None
        );
        // `kseq(X, Y)`'s decomposition reads nothing, and so does `d(1)`'s; a constant has no
        // decomposition.
        assert_eq!(
            ConstructorGround::of_decompositions_within(&sequence),
            Some(ConstructorGround::ReadingFree)
        );
        assert_eq!(ConstructorGround::of_decompositions_within(&empty), None);
        assert_eq!(
            ConstructorGround::of_decompositions_within(&apply(&kseq, vec![another, empty])),
            Some(ConstructorGround::ReadingFree)
        );
    }

    /// kk:t396-ctor-attribute-alone (13): at a sort that carries a sort hook the domain values
    /// are generators too, each an element of the sort by kk:t405-hook-attribute (D), so
    /// "nothing makes a constructor apart from a domain value": `a`, a constant constructor at a
    /// sort hooked `BOOL.Bool`, may be the element `true` or the element `false`. The function
    /// that grounds two differing roots gives that pair no ground of kk:t396
    /// ([`ConstructorGround::Unstated`]), which separates in no mode and asks nothing, so the
    /// pair stays undecided. A term carries no sort hook, so the symbol and the values are built
    /// here directly, at the sort (13) speaks of.
    ///
    /// The arm is unreachable from verified KORE texts today: verification refuses a constructor
    /// whose result sort is hooked or has domain values (`verify.rs`, "Constructor result sort
    /// must not be hooked or have domain values."), so no corpus text covers it, and this pin is
    /// no evidence of corpus coverage.
    ///
    /// The contrast: `inj{Int, Exp}(5)` against `x`, a constructor of `Exp` in
    /// kk:t401-inj-ctor-distinct's scope at `Int`, is apart under every reading (the
    /// convention, settled), so no ground of kk:t396 bears on it
    /// (`None`), and it separates in every mode, asking nothing.
    #[test]
    fn a_constructor_at_a_hooked_sort_is_apart_from_its_domain_values_under_no_reading() {
        use crate::open_point::{ReadingMode, ReadingScope};
        let boolean = Sort::simple("SortBool");
        let constant = Term::application(
            Arc::new(Symbol::constructor("a", Vec::new(), boolean)),
            Vec::new(),
            Vec::new(),
        );
        let expression = Sort::simple("SortExp");
        // `x` is in kk:t401-inj-ctor-distinct's scope at `SortInt`, as a text with one
        // `sortInjection{}()` symbol and `SortInt < SortExp` records it.
        let mut x = Symbol::constructor("x", Vec::new(), expression);
        x.attributes.apart_from_injections =
            Arc::new(std::collections::BTreeSet::from([Sort::simple("SortInt")]));
        let other = Term::application(Arc::new(x), Vec::new(), Vec::new());
        let injection = Term::injection(
            Sort::simple("SortInt"),
            expression,
            Term::raw_domain_value(Sort::simple("SortInt"), "5"),
        );
        let ground = |left: &Term, right: &Term| {
            let RootComparison::Distinct(witness) = compare_roots(value(left), value(right)) else {
                panic!("{left:?} and {right:?} have distinct roots");
            };
            let ground = ConstructorGround::of_distinct_roots(witness, value(left), value(right));
            assert_eq!(
                ConstructorGround::of_differing_roots(left, right),
                ground,
                "{left:?} against {right:?}"
            );
            ground
        };
        let mut pairs = Vec::new();
        for element in ["true", "false"] {
            let element = Term::raw_domain_value(boolean, element);
            pairs.push((constant.clone(), element.clone(), false));
            pairs.push((element, constant.clone(), false));
        }
        pairs.push((injection.clone(), other.clone(), true));
        pairs.push((other, injection, true));
        for (left, right, apart) in pairs {
            let expected = (!apart).then_some(ConstructorGround::Unstated);
            assert_eq!(
                ground(&left, &right),
                expected,
                "{left:?} against {right:?}"
            );
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                assert_eq!(
                    ConstructorGround::separates(expected),
                    apart,
                    "{left:?} against {right:?}, {mode:?}"
                );
                assert_eq!(scope.opened(), None, "{mode:?}");
                assert_eq!(scope.readings(), Vec::new(), "{mode:?}");
            }
        }
    }

    /// The remaining rows of `compare_roots`, and the witnesses built from them.
    #[test]
    fn distinct_roots_mint_clashes_and_apartness() {
        let definition = definition();
        let constructor = symbol("c", 1, |_| {});
        let other = symbol("d", 1, |_| {});
        let one = Term::raw_domain_value(sort(), "1");
        let two = Term::raw_domain_value(sort(), "2");
        let injection = Term::injection(Sort::simple("SortSub"), sort(), var("X"));
        let application = apply(&constructor, vec![one.clone()]);
        let nullary = apply(&constructor, Vec::new());
        let another = apply(&other, vec![one.clone()]);
        let normal_head = internal(&definition, "wrap{}(z{}())");

        let RootComparison::Distinct(witness) = compare_roots(value(&application), value(&another))
        else {
            panic!("two free constructors with different names differ");
        };
        let clash = HeadClash::new(witness.release(), application.clone(), another.clone());
        assert_eq!(clash.left(), &application);
        assert_eq!(clash.right(), &another);
        let apart = Apart::of_roots(witness, value(&application), value(&another));
        // `c` and `d` are free constructors no sentence states apart, and none equates their
        // terms: every reading of kk:t396 separates them (reason (4)), so no reading is asked.
        assert_eq!(
            apart.constructor_ground(),
            Some(ConstructorGround::ReadingFree)
        );
        assert_eq!(
            clash.clone().into_terms(),
            (application.clone(), another.clone())
        );
        for (left, right) in [
            (&application, &one),
            (&one, &application),
            (&application, &injection),
            (&injection, &one),
        ] {
            assert!(matches!(
                compare_roots(value(left), value(right)),
                RootComparison::Distinct(_)
            ));
        }
        assert!(matches!(
            compare_roots(value(&application), value(&nullary)),
            RootComparison::ArityMismatch
        ));
        assert!(matches!(
            compare_roots(value(&injection), value(&injection)),
            RootComparison::Injections
        ));
        let RootComparison::Distinct(_) = compare_roots(
            value(&internal(&definition, "s{}(z{}())")),
            fixed(classify_value(&normal_head, &mut Scanned(&definition))),
        ) else {
            panic!("a free constructor and an instance-normal equation head differ");
        };

        assert!(matches!(
            compare_roots(value(&one), value(&two)),
            RootComparison::DomainValues
        ));
        assert!(Apart::of_domain_values(value(&one), value(&two)).is_some());
        assert!(Apart::of_domain_values(value(&one), value(&one)).is_none());
        assert!(Apart::of_domain_values(value(&one), value(&application)).is_none());
        assert!(Apart::of_injection_sorts(&InjectionComparison::Distinct).is_some());
        assert!(Apart::of_injection_sorts(&InjectionComparison::Undecided).is_none());
        assert!(
            Apart::of_injection_sorts(&InjectionComparison::Compare(one.clone(), two.clone()))
                .is_none()
        );
        let left = apply(&constructor, vec![one.clone()]);
        let right = apply(&constructor, vec![two.clone()]);
        let RootComparison::SameApplication(same) = compare_roots(value(&left), value(&right))
        else {
            panic!("one free constructor pairs its arguments");
        };
        let argument = Apart::of_domain_values(value(&one), value(&two))
            .expect("different domain values are apart");
        let _: Apart = Apart::through_argument(same, argument);

        let residual = apply(
            &symbol("m", 1, |symbol| symbol.attributes.macro_or_alias = true),
            vec![one.clone()],
        );
        let residual_clash = HeadClash::residual_root(application.clone(), residual.clone());
        assert_eq!(residual_clash.right(), &residual);
        let overload_clash = HeadClash::overload_family(one.clone(), another.clone());
        assert_eq!(overload_clash.into_terms(), (one, another));
    }

    /// The ground reading consumes the disjoint-denotation witness of two concrete values.
    #[test]
    fn concrete_apartness_mints_distinctness() {
        let one = Term::raw_domain_value(sort(), "1");
        let two = Term::raw_domain_value(sort(), "2");
        assert!(one.concrete_after_normalization() && two.concrete_after_normalization());
        let apart = Apart::of_domain_values(value(&one), value(&two))
            .expect("different domain values are apart");
        let _: Distinct = Distinct::of_concrete(apart);
    }

    /// Two collections of one kind are compared as collections; of different kinds they differ.
    #[test]
    fn collection_roots_compare_by_kind() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortNat{}, SortNat{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortNat{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let map = internal(&definition, "mapItem{}(z{}(), z{}())");
        let list = internal(&definition, "listItem{}(z{}())");
        assert_eq!(map.shape(), Shape::Collection(CollectionKind::Map));
        assert_eq!(list.shape(), Shape::Collection(CollectionKind::List));
        assert!(matches!(
            compare_roots(value(&map), value(&map)),
            RootComparison::Collections(CollectionKind::Map)
        ));
        assert!(matches!(
            compare_roots(value(&map), value(&list)),
            RootComparison::Distinct(_)
        ));
        assert!(matches!(
            compare_roots(value(&list), value(&Term::raw_domain_value(sort(), "1"))),
            RootComparison::Distinct(_)
        ));
    }

    /// The mark is evidence only with groundness; construction marks free constructors.
    #[test]
    fn a_certified_ground_normal_form_is_ground_and_marked() {
        let definition = definition();
        let plain = internal(&definition, "wrap{}(z{}())");
        assert!(!certified_ground_normal_form(&plain));
        assert!(certified_ground_normal_form(
            &plain.with_evaluated_mark_for_test()
        ));
        assert!(certified_ground_normal_form(&internal(
            &definition,
            "s{}(z{}())"
        )));
        assert!(!certified_ground_normal_form(&internal(
            &definition,
            "s{}(X:SortNat{})"
        )));
    }

    /// Acceptance (4045b87b): the ground `wrap(s(z))` without the certificate is open under the
    /// certificate-only oracle, so no fixed root and no argument pair yields a `Distinct`, and
    /// structural distinctness leaves `wrap(s(z)) = wrap(z)` undecided, which the equation
    /// `wrap(s(z)) = wrap(z)` makes true. The pre-fix shape returned `true` from `bool` for two
    /// ground applications on their names and arguments; the answer is now an
    /// `Option<Distinct>`, and the only mints need a fixed root.
    #[test]
    fn an_uncertified_ground_equation_head_is_not_structurally_distinct() {
        let definition = definition();
        let redex = internal(&definition, "wrap{}(s{}(z{}()))");
        let normal = internal(&definition, "wrap{}(z{}())");
        let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
        assert!(redex.concrete_after_normalization() && !redex.attributes().evaluated);
        assert!(matches!(
            classify_value(&redex, &mut CertifiedOnly),
            Head::Open(Open::EquationHead)
        ));
        assert!(
            redex
                .structurally_distinct_with(&normal, &undecided)
                .is_none()
        );
        assert!(
            normal
                .structurally_distinct_with(&redex, &undecided)
                .is_none()
        );
        assert!(
            redex
                .structurally_distinct_with(&normal.with_evaluated_mark_for_test(), &undecided)
                .is_none(),
            "one side without the certificate decides nothing"
        );
        // Controls: two certified normal forms of `wrap`, and two free-constructor applications,
        // are distinct through a witness. The text writes no no-confusion sentence for `s` and
        // `z`, so the witness rests on kk:t396-ctor-attribute-alone's reading, which a
        // default-mode run takes.
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let deeper = internal(&definition, "wrap{}(s{}(s{}(z{}())))");
        assert!(
            deeper
                .with_evaluated_mark_for_test()
                .structurally_distinct_with(&normal.with_evaluated_mark_for_test(), &undecided)
                .is_some()
        );
        let one = internal(&definition, "s{}(z{}())");
        let zero = internal(&definition, "z{}()");
        assert!(one.structurally_distinct_with(&zero, &undecided).is_some());
        assert!(!redex.structurally_distinct_after_normalization(&normal));
        assert!(one.structurally_distinct_after_normalization(&zero));
    }

    /// How a structural distinctness test compares two injections with different sorts.
    type InjectionOracle<'o> = dyn Fn(&Term, &Term) -> InjectionComparison + 'o;

    /// `Term::structurally_distinct_with` before it returned a witness, transcribed as a
    /// predicate over the declared role and the `evaluated` mark: the oracle of
    /// `structural_distinctness_decides_the_pairs_it_decided_as_a_predicate`.
    fn predicate_structurally_distinct(
        left: &Term,
        right: &Term,
        injections: &dyn Fn(&Term, &Term) -> InjectionComparison,
    ) -> bool {
        let certified_normal_application = |term: &Term| match term.kind() {
            TermKind::Application { symbol, .. } => {
                symbol.attributes.head_role() == HeadRole::FreeConstructor
                    || term.attributes().value_claimed()
            }
            _ => false,
        };
        if left == right
            || !left.concrete_after_normalization()
            || !right.concrete_after_normalization()
        {
            return false;
        }
        match (left.kind(), right.kind()) {
            (
                TermKind::DomainValue {
                    sort: left_sort,
                    value: left_value,
                },
                TermKind::DomainValue {
                    sort: right_sort,
                    value: right_value,
                },
            ) => left_sort != right_sort || left_value != right_value,
            (
                TermKind::Application {
                    symbol: left_symbol,
                    sort_arguments: left_sorts,
                    arguments: left_arguments,
                },
                TermKind::Application {
                    symbol: right_symbol,
                    sort_arguments: right_sorts,
                    arguments: right_arguments,
                },
            ) => {
                if !certified_normal_application(left) || !certified_normal_application(right) {
                    return false;
                }
                if left_symbol.name != right_symbol.name || left_sorts != right_sorts {
                    return true;
                }
                left_arguments
                    .iter()
                    .zip(right_arguments)
                    .any(|(left, right)| predicate_structurally_distinct(left, right, injections))
            }
            (
                TermKind::Injection {
                    source: left_source,
                    target: left_target,
                    term: left_operand,
                },
                TermKind::Injection {
                    source: right_source,
                    target: right_target,
                    term: right_operand,
                },
            ) => {
                if left_source == right_source && left_target == right_target {
                    return predicate_structurally_distinct(
                        left_operand,
                        right_operand,
                        injections,
                    );
                }
                match injections(left, right) {
                    InjectionComparison::Distinct => true,
                    InjectionComparison::Compare(left, right) => {
                        predicate_structurally_distinct(&left, &right, injections)
                    }
                    InjectionComparison::Undecided => false,
                }
            }
            (TermKind::Application { .. }, TermKind::Injection { .. }) => {
                certified_normal_application(left) && convention_parts(left, right)
            }
            (TermKind::Injection { .. }, TermKind::Application { .. }) => {
                certified_normal_application(right) && convention_parts(right, left)
            }
            _ => false,
        }
    }

    /// Whether kk:t401-inj-ctor-distinct's convention, as the text records it on the symbol,
    /// parts `application` from `injection`: the symbol has no sort variables, the injection's
    /// target is its result sort, and its source is one the convention holds at. Outside it an
    /// application and an injection are not apart by their roots (ruling a8, APARTSTEP-2: an
    /// `anywhere` head or an overloaded member against an injection is unstated).
    fn convention_parts(application: &Term, injection: &Term) -> bool {
        match (application.kind(), injection.kind()) {
            (
                TermKind::Application {
                    symbol,
                    sort_arguments,
                    ..
                },
                TermKind::Injection { source, target, .. },
            ) => {
                sort_arguments.is_empty()
                    && symbol.sort_variables.is_empty()
                    && *target == symbol.result_sort
                    && symbol.attributes.apart_from_injection(source)
            }
            _ => false,
        }
    }

    /// Structural distinctness answers with a witness exactly where the predicate it replaced
    /// answered `true`, on every ordered pair of a set of ground terms covering each root kind
    /// (domain values, free constructors, certified and uncertified equation heads, injections
    /// with equal and different sorts, a collection, a function application, a macro), those
    /// terms under one free constructor, and three injection oracles. The terms leave out the
    /// three pairs the witness deliberately does not decide (asserted in
    /// `structural_distinctness_leaves_algebraic_ill_formed_and_residual_pairs_undecided`).
    ///
    /// Moved (cause: APARTSTEP, ruling a8): the predicate's application-against-injection arm
    /// now holds only where kk:t401-inj-ctor-distinct's convention parts the pair; before it
    /// held of every free constructor and certified equation head.
    #[test]
    fn structural_distinctness_decides_the_pairs_it_decided_as_a_predicate() {
        // The constructors carry no written no-confusion sentence: their clashes rest on
        // kk:t396-ctor-attribute-alone's reading, which a default-mode run takes (the predicate
        // compared reads the attribute as that reading does).
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()), concat{}(listConcat{}())]
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortNat{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let lists =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let list = internal(&lists, "listItem{}(z{}())");
        assert_eq!(list.shape(), Shape::Collection(CollectionKind::List));

        // `c` and `n` are in kk:t401-inj-ctor-distinct's scope at both injection sources, as a
        // text with one `sortInjection{}()` symbol records it; `d` is in it at none (as every
        // symbol of a text with several such symbols), and `wrap`, an `anywhere` head, is
        // outside it.
        let convention = |symbol: &mut Symbol| {
            symbol.attributes.apart_from_injections = Arc::new(std::collections::BTreeSet::from([
                Sort::simple("SortSub"),
                Sort::simple("SortOther"),
            ]));
        };
        let c = symbol("c", 1, convention);
        let d = symbol("d", 1, |_| {});
        let n = symbol("n", 0, convention);
        let wrap = symbol("wrap", 1, |symbol| {
            symbol.attributes = symbol.attributes.clone().with_anywhere(true);
        });
        let residual = symbol("m", 1, |symbol| symbol.attributes.macro_or_alias = true);
        let one = Term::raw_domain_value(sort(), "1");
        let two = Term::raw_domain_value(sort(), "2");
        let other_sort = Term::raw_domain_value(Sort::simple("SortT"), "1");
        let nullary = apply(&n, Vec::new());
        let sub = Sort::simple("SortSub");
        let base = vec![
            one.clone(),
            two.clone(),
            other_sort.clone(),
            nullary.clone(),
            apply(&c, vec![one.clone()]),
            apply(&c, vec![two.clone()]),
            apply(&d, vec![one.clone()]),
            apply(&wrap, vec![one.clone()]),
            apply(&wrap, vec![one.clone()]).with_evaluated_mark_for_test(),
            apply(&wrap, vec![two.clone()]).with_evaluated_mark_for_test(),
            Term::injection(sub, sort(), one.clone()),
            Term::injection(sub, sort(), two.clone()),
            Term::injection(Sort::simple("SortOther"), sort(), two.clone()),
            Term::injection(sub, sort(), apply(&wrap, vec![one.clone()])),
            list,
            apply(&function("f", 1), vec![one.clone()]),
            apply(&residual, vec![one.clone()]),
        ];
        let terms = base
            .iter()
            .cloned()
            .chain(base.iter().map(|term| apply(&c, vec![term.clone()])))
            .collect::<Vec<_>>();
        let operand = |term: &Term| match term.kind() {
            TermKind::Injection { term, .. } => term.clone(),
            _ => unreachable!("the oracle is called on two injections"),
        };
        let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
        let distinct = |_: &Term, _: &Term| InjectionComparison::Distinct;
        let compare =
            |left: &Term, right: &Term| InjectionComparison::Compare(operand(left), operand(right));
        let oracles: [&InjectionOracle<'_>; 3] = [&undecided, &distinct, &compare];
        let mut decided = 0;
        for injections in oracles {
            for left in &terms {
                for right in &terms {
                    let expected = predicate_structurally_distinct(left, right, injections);
                    assert_eq!(
                        left.structurally_distinct_with(right, injections).is_some(),
                        expected,
                        "{left:?} against {right:?}"
                    );
                    decided += usize::from(expected);
                }
            }
        }
        assert!(decided > 0 && decided < 3 * terms.len() * terms.len());
    }

    /// Algebraic applications have no fixed root or concrete normalized shape. Applications
    /// with different arities are ill-formed, and a macro denotes an unknown expansion.
    /// No structural distinction is justified for these pairs.
    #[test]
    fn structural_distinctness_leaves_algebraic_ill_formed_and_residual_pairs_undecided() {
        let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
        let a = apply(&symbol("a", 0, |_| {}), Vec::new());
        let b = apply(&symbol("b", 0, |_| {}), Vec::new());
        let c = apply(&symbol("c", 0, |_| {}), Vec::new());
        let assoc = symbol("f", 2, |symbol| {
            symbol
                .attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            symbol.attributes = symbol
                .attributes
                .clone()
                .with_algebraic_axioms(AlgebraicAxioms::assoc());
        });
        let idem = symbol("g", 2, |symbol| {
            symbol
                .attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            symbol.attributes = symbol
                .attributes
                .clone()
                .with_algebraic_axioms(AlgebraicAxioms::idem());
        });
        for algebraic in [&assoc, &idem] {
            let left = apply(
                algebraic,
                vec![apply(algebraic, vec![a.clone(), b.clone()]), c.clone()],
            );
            let right = apply(
                algebraic,
                vec![a.clone(), apply(algebraic, vec![b.clone(), c.clone()])],
            );
            assert!(!left.concrete_after_normalization());
            assert!(!right.concrete_after_normalization());
            assert!(!predicate_structurally_distinct(&left, &right, &undecided));
            assert!(
                left.structurally_distinct_with(&right, &undecided)
                    .is_none()
            );
        }
        let k = symbol("k", 1, |_| {});
        let unary = apply(&k, vec![a.clone()]);
        let binary = apply(&k, vec![b.clone(), c.clone()]);
        assert!(predicate_structurally_distinct(&unary, &binary, &undecided));
        assert!(
            unary
                .structurally_distinct_with(&binary, &undecided)
                .is_none()
        );
        let residual = apply(
            &symbol("m", 1, |symbol| symbol.attributes.macro_or_alias = true),
            vec![a.clone()],
        )
        .with_evaluated_mark_for_test();
        assert!(predicate_structurally_distinct(&residual, &b, &undecided));
        assert!(
            residual
                .structurally_distinct_with(&b, &undecided)
                .is_none()
        );
    }
}
