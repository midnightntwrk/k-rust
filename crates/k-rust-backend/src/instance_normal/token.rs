//! Instance-normal tokens. Their fields and constructors are private to this module, and
//! [`InstanceNormal::decide`] is the only way `instance_normal.rs` obtains a token: it reads the
//! shape of the term it answers for itself, and the parent supplies only the answers for the
//! term's immediate subterms and the test that excludes a candidate equation. Each constructor
//! checks the shape of the term it vouches for and returns `None` on a mismatch; the
//! equation-head and collection constructors also need a [`NoEquationReaches`] for that term,
//! and [`NoEquationReaches::scan`], its only mint, enumerates the candidate equations itself.
//! So `instance_normal.rs` can neither vouch for an equation-head or collection root without
//! the scan of every equation that could reach it, nor call a constructor on a term other than
//! the one `decide` answers for.
//!
//! The equation-head and collection constructors also take an [`UntaintedIndex`] for the term's
//! index, which only the definition's load-time verdict mints (`confluence::ValueClaims::admit`):
//! no token is minted for an index the critical-pair check withdrew, nor while the check runs.
//!
//! [`Irreducible`] is the same scan of an equation-head application without the token: evidence
//! that no equation applies, minted from the same ingredients, also at a head whose normal forms
//! are not rigid, where no token is minted.

use crate::{
    confluence::{GateSite, UntaintedIndex},
    definition::{BackendDefinition, SelectionComplete},
    rule::{RewriteRule, TermIndex, term_index},
    term::{HeadRole, Term, TermKind, head::Shape},
};

/// Every instance of some term is a normal form of the definition's equations. Zero-sized, so
/// `Option<InstanceNormal>` has the size of a `bool`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct InstanceNormal(());

/// Every immediate subterm of `subject`, an equation-head application or a collection under
/// scan, is instance-normal: the precondition of the scan's syntactic unification test, which
/// reads the subject's equation-head subterms as the values they denote. A claim about the
/// subterms, not about `subject`, so it is not an [`InstanceNormal`] and nothing converts it
/// into one. Minted only by [`InstanceNormal::decide`] and [`Irreducible::decide`], from the
/// [`NormalSubterms`] of the subject they scan, and handed to the exclusion test.
#[derive(Clone, Copy, Debug)]
pub(crate) struct NormalArguments<'t> {
    subject: &'t Term,
}

/// Every immediate subterm of `term` is instance-normal: the precondition of every constructor
/// but [`InstanceNormal::of_value`]. A claim about the subterms, not about `term`, so it is not
/// an [`InstanceNormal`] and cannot be returned as one.
struct NormalSubterms<'t> {
    term: &'t Term,
}

/// No equation the definition could apply to an instance of `subject` reaches it. Minted only by
/// [`NoEquationReaches::scan`].
struct NoEquationReaches<'t> {
    subject: &'t Term,
}

/// No equation reduces any instance of some equation-head application, rigid or not: every
/// equation equation selection could offer it fails to unify with it or to match it, its
/// arguments are instance-normal, and its index is one the load-time critical-pair check leaves
/// untainted. The same scan as an [`InstanceNormal`] token of an equation-head application, but
/// a weaker claim: it says only that no equation applies, not that the application's root is
/// the root of the value it denotes, so at a head without rigid normal forms (a plain `anywhere`
/// symbol, `kk:t490`) it states no distinctness. It is not an [`InstanceNormal`], nothing
/// converts it into one, and the scan's memo never holds it. Minted only by
/// [`Irreducible::decide`]; read only by the definedness discharge of a `value-production`
/// application (`BackendDefinition::irreducible_application_is_defined`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Irreducible(());

impl Irreducible {
    /// Whether no equation reduces any instance of `term`, an equation-head application: its
    /// index is admitted at the scan's equation-head site, `subterm` finds each immediate subterm
    /// instance-normal (the precondition of the syntactic unification test, which reads the
    /// subject's equation-head subterms as the values they denote), and
    /// [`NoEquationReaches::scan`] finds every candidate `excluded`, in a definition whose
    /// equation selection is complete. The scan fixes the subject's own root as the root an
    /// equation is tried on (`term::head::InheritedFromArguments`), which holds at a plain head
    /// too. `None` for every other shape.
    #[must_use]
    pub(super) fn decide<'t>(
        definition: &BackendDefinition,
        term: &'t Term,
        subterm: impl FnMut(&Term) -> Option<InstanceNormal>,
        mut excluded: impl FnMut(&RewriteRule, NormalArguments<'t>) -> bool,
    ) -> Option<Self> {
        let Shape::Application(HeadRole::EquationHead) = term.shape() else {
            return None;
        };
        let _untainted = definition.value_claims().admit_at(
            definition,
            &term_index(term),
            GateSite::EquationHead,
        )?;
        let subterms = NormalSubterms::of(term, subterm)?;
        let arguments = NormalArguments::of(&subterms);
        let reach = NoEquationReaches::scan(
            definition.equation_selection_complete()?,
            definition,
            term,
            |rule| excluded(rule, arguments),
        )?;
        (subterms.holds_for(term) && reach.subject == term).then_some(Self(()))
    }
}

/// ```toml algorithm-site
/// id = "backend.normality.scan"
/// role = "part"
/// sites = ["InstanceNormal", "impl InstanceNormal", "Irreducible::decide", "NormalSubterms::of", "NoEquationReaches::scan"]
/// ```
impl InstanceNormal {
    /// Whether every instance of `term` is a normal form (the parent module states the rules).
    /// `subterm` answers for each immediate subterm of `term`. `excluded` tests one candidate
    /// equation against the subject its [`NormalArguments`] names, and holds when the equation's
    /// left-hand side cannot match an instance of that subject. An equation-head application or
    /// a collection is instance-normal only when [`NoEquationReaches::scan`] finds every
    /// candidate excluded, in a definition whose equation selection is complete.
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    pub(super) fn decide<'t>(
        definition: &BackendDefinition,
        term: &'t Term,
        subterm: impl FnMut(&Term) -> Option<InstanceNormal>,
        mut excluded: impl FnMut(&RewriteRule, NormalArguments<'t>) -> bool,
    ) -> Option<Self> {
        let mut no_equation_reaches = |subterms: &NormalSubterms<'t>| {
            let arguments = NormalArguments::of(subterms);
            NoEquationReaches::scan(
                definition.equation_selection_complete()?,
                definition,
                subterms.term,
                |rule| excluded(rule, arguments),
            )
        };
        match term.shape() {
            Shape::DomainValue | Shape::Variable => Self::of_value(term),
            Shape::Injection => Self::of_injection(term, NormalSubterms::of(term, subterm)),
            Shape::Application(role) => match role {
                HeadRole::FreeConstructor => {
                    Self::of_free_constructor(term, NormalSubterms::of(term, subterm))
                }
                // An equation head without rigid normal forms (a plain `anywhere` symbol) is read
                // as a plain application is: no token, since a token is evidence that the root is
                // a value's root (`kk:t490`).
                HeadRole::EquationHead
                    if matches!(term.kind(), TermKind::Application { symbol, .. }
                        if !symbol.attributes.has_rigid_normal_forms()) =>
                {
                    None
                }
                HeadRole::EquationHead => {
                    if let TermKind::Application { symbol, .. } = term.kind() {
                        symbol.note_definedness_trusted();
                    }
                    let untainted = definition.value_claims().admit_at(
                        definition,
                        &term_index(term),
                        GateSite::EquationHead,
                    )?;
                    let arguments = NormalSubterms::of(term, subterm)?;
                    let reach = no_equation_reaches(&arguments)?;
                    Self::of_equation_head(term, &arguments, reach, untainted)
                }
                // A function application is rewritten by evaluation; an uninterpreted
                // application or a macro/alias has no structural normal-form guarantee.
                HeadRole::Function { .. }
                | HeadRole::Uninterpreted
                | HeadRole::Plain
                | HeadRole::Residual => None,
            },
            Shape::Collection(_) => {
                let untainted = definition.value_claims().admit_at(
                    definition,
                    &term_index(term),
                    GateSite::Collection,
                )?;
                let elements = NormalSubterms::of(term, subterm)?;
                let reach = no_equation_reaches(&elements)?;
                Self::of_collection(term, &elements, reach, untainted)
            }
            Shape::And => None,
        }
    }

    /// A domain value, or a variable, which ranges over values.
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn of_value(term: &Term) -> Option<Self> {
        match term.shape() {
            Shape::DomainValue | Shape::Variable => Some(Self(())),
            Shape::And | Shape::Injection | Shape::Collection(_) | Shape::Application(_) => None,
        }
    }

    /// A sort injection whose operand is instance-normal: no equation is headed by an injection.
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn of_injection(term: &Term, inner: Option<NormalSubterms<'_>>) -> Option<Self> {
        match term.shape() {
            Shape::Injection => inner
                .filter(|inner| inner.holds_for(term))
                .map(|_| Self(())),
            Shape::Variable
            | Shape::And
            | Shape::DomainValue
            | Shape::Collection(_)
            | Shape::Application(_) => None,
        }
    }

    /// A free-constructor application over instance-normal arguments: no equation is headed by
    /// a free constructor.
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn of_free_constructor(term: &Term, arguments: Option<NormalSubterms<'_>>) -> Option<Self> {
        match term.shape() {
            Shape::Application(role) => match role {
                HeadRole::FreeConstructor => arguments
                    .filter(|arguments| arguments.holds_for(term))
                    .map(|_| Self(())),
                HeadRole::EquationHead
                | HeadRole::Function { .. }
                | HeadRole::Uninterpreted
                | HeadRole::Plain
                | HeadRole::Residual => None,
            },
            Shape::Variable
            | Shape::And
            | Shape::DomainValue
            | Shape::Injection
            | Shape::Collection(_) => None,
        }
    }

    /// An equation-head application over instance-normal arguments that no equation reaches.
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn of_equation_head(
        term: &Term,
        arguments: &NormalSubterms<'_>,
        reach: NoEquationReaches<'_>,
        _untainted: UntaintedIndex,
    ) -> Option<Self> {
        match term.shape() {
            Shape::Application(role) => match role {
                HeadRole::EquationHead => {
                    (arguments.holds_for(term) && reach.subject == term).then_some(Self(()))
                }
                HeadRole::FreeConstructor
                | HeadRole::Function { .. }
                | HeadRole::Uninterpreted
                | HeadRole::Plain
                | HeadRole::Residual => None,
            },
            Shape::Variable
            | Shape::And
            | Shape::DomainValue
            | Shape::Injection
            | Shape::Collection(_) => None,
        }
    }

    /// A map, list or set over instance-normal elements (keys, values and rest) that no
    /// equation reaches. The collection axioms only identify representations of one collection
    /// value, which matching compares as such.
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn of_collection(
        term: &Term,
        elements: &NormalSubterms<'_>,
        reach: NoEquationReaches<'_>,
        _untainted: UntaintedIndex,
    ) -> Option<Self> {
        match term.shape() {
            Shape::Collection(_) => {
                (elements.holds_for(term) && reach.subject == term).then_some(Self(()))
            }
            Shape::Variable
            | Shape::And
            | Shape::DomainValue
            | Shape::Injection
            | Shape::Application(_) => None,
        }
    }

    /// A subterm of an instance-normal term is instance-normal: a normal form's subterms are
    /// normal forms, on every instance.
    #[must_use]
    pub(crate) fn argument(self) -> Self {
        self
    }
}

impl<'t> NormalArguments<'t> {
    fn of(subterms: &NormalSubterms<'t>) -> Self {
        Self {
            subject: subterms.term,
        }
    }

    /// The scanned subject, whose immediate subterms are instance-normal.
    #[must_use]
    pub(crate) fn subject(self) -> &'t Term {
        self.subject
    }

    /// The precondition for `subject`, minted only when `definition` finds every immediate
    /// subterm of `subject` instance-normal, as [`InstanceNormal::decide`] mints it. For the
    /// unit tests of the syntactic unification test and of its oracle, which need it outside a
    /// scan.
    #[cfg(test)]
    pub(crate) fn of_subterms_for_test(
        definition: &BackendDefinition,
        subject: &'t Term,
    ) -> Option<Self> {
        NormalSubterms::of(subject, |subterm| definition.instance_normal(subterm))
            .map(|subterms| Self::of(&subterms))
    }
}

impl<'t> NormalSubterms<'t> {
    /// Asks `subterm` about each immediate subterm of `term`, in order (the arguments; the
    /// operand; each key then its value, then the rest; the heads, then the middle and the
    /// tails; the elements, then the rest; both conjuncts), stopping at the first that is not
    /// instance-normal.
    #[must_use]
    fn of(
        term: &'t Term,
        mut subterm: impl FnMut(&Term) -> Option<InstanceNormal>,
    ) -> Option<Self> {
        let mut normal = |term: &Term| subterm(term).is_some();
        let all = match term.kind() {
            TermKind::Application { arguments, .. } => arguments.iter().all(&mut normal),
            TermKind::Injection { term, .. } => normal(term),
            TermKind::Map { entries, rest, .. } => {
                entries
                    .iter()
                    .all(|(key, value)| normal(key) && normal(value))
                    && rest.as_ref().is_none_or(&mut normal)
            }
            TermKind::List { heads, rest, .. } => {
                heads.iter().all(&mut normal)
                    && rest.as_ref().is_none_or(|(middle, tails)| {
                        normal(middle) && tails.iter().all(&mut normal)
                    })
            }
            TermKind::Set { elements, rest, .. } => {
                elements.iter().all(&mut normal) && rest.as_ref().is_none_or(&mut normal)
            }
            TermKind::And(left, right) => normal(left) && normal(right),
            TermKind::DomainValue { .. } | TermKind::Variable(_) => true,
        };
        all.then_some(Self { term })
    }

    fn holds_for(&self, term: &Term) -> bool {
        self.term == term
    }
}

impl<'t> NoEquationReaches<'t> {
    /// The only mint. Enumerates the candidates itself: the equations equation selection offers
    /// `subject`, which are the function- and simplification-theory equations indexed by
    /// `term_index(subject)` and by `TermIndex::Variable`, and returns `Some` only when
    /// `excluded` holds for every one of them (their left-hand side cannot match an instance of
    /// `subject`). `selection` makes those candidates every term equation of the definition that
    /// could match an application. Under `check-normal-forms`, a `Some` answer is first checked
    /// against every term equation of the definition (`term::head::check`), which panics when one
    /// surely matches `subject` at its root.
    #[must_use]
    fn scan(
        _selection: SelectionComplete,
        definition: &BackendDefinition,
        subject: &'t Term,
        mut excluded: impl FnMut(&RewriteRule) -> bool,
    ) -> Option<Self> {
        let indices = [term_index(subject), TermIndex::Variable];
        let none_reaches = [
            definition.function_theory(),
            definition.simplification_theory(),
        ]
        .into_iter()
        .all(|theory| {
            indices.iter().all(|index| {
                theory.get(index).is_none_or(|groups| {
                    groups.values().flatten().all(|rule| {
                        let ok = excluded(rule);
                        if !ok {
                            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                        }
                        ok
                    })
                })
            })
        });
        #[cfg(feature = "check-normal-forms")]
        if none_reaches {
            crate::term::head::check::assert_no_equation_matches(
                definition,
                subject,
                crate::term::head::check::Claim::InstanceNormal,
            );
        }
        none_reaches.then_some(Self { subject })
    }
}
