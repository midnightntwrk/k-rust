//! ```toml algorithm
//! id = "backend.observation.selectors"
//! name = "source-checked selector catalog and local image test"
//! sites = ["Selectors::of", "Selectors::checked", "selector_domain"]
//! variable = "A = classified source axioms; R = simplification rows; C = ceil rows; I = inverse candidates of one selector (rows at its inverse's index conditioned on its own definedness); E = embedding nodes; M = image-match work"
//! counters = []
//! no_counter = "The definition-local catalog has no dedicated counter; the ordinary matcher retains its measurements."
//! span = "none"
//! invariant = "Each retained selector has the exact source image-domain, forward and conditional inverse equations; source names or markers supply none of these facts."
//!
//! [[cost]]
//! mode = "one immutable definition, then one local instance"
//! bound = "O(A + R + C * E) catalog work plus structural comparisons: the inverse candidates are indexed once by index and conditioned head, each row is a candidate of one head only, and each head with one ceil row is examined once, so the I of all selectors sum to at most R; catalog discovery declines above 16384 source axioms. A cached rank lookup costs O(log C), then one ordinary image match costs M. This bounds catalog work, not solver work."
//! ```
//!
//! Source-checked local observation contracts.
//!
//! A selector name or its forward equation supplies no inverse law. A selector view is
//! available only when this immutable definition contains the complete exact image-domain,
//! forward and guarded reconstruction equations, at compatible pure ranks. The existing
//! definedness and equation machinery continues to evaluate those ordinary source axioms.

pub(crate) mod frames;
pub(crate) mod lists;
#[cfg(any(feature = "z3", test))]
mod map_equality;
pub(crate) mod maps;
pub(crate) mod products;
pub(crate) mod reading;

use std::{collections::BTreeMap, sync::Arc};

use crate::{
    definition::BackendDefinition,
    rule::{Predicate, RewriteRule, RuleRhs, TermIndex},
    substitution::{Substitution, substitute},
    term::{Name, Sort, Symbol, Term, TermKind, Variable},
};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Selectors {
    by_name: BTreeMap<Name, Selector>,
    by_rank: BTreeMap<(Sort, Sort), Option<Name>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Selector {
    head: Arc<Symbol>,
    value: Variable,
    embedding: Term,
    axiom_ids: [String; 3],
}

impl Selector {
    /// Place a stored item in the actual checked embedding context before projecting it.
    /// The resulting term retains the selector's domain; this does not assert its type.
    fn observe_stored(&self, item: &Term) -> Option<Term> {
        fn context(template: &Term, value: &Variable, item: &Term, depth: usize) -> Option<Term> {
            if depth >= 128 {
                return None;
            }
            if template.sort() == item.sort() {
                return Some(item.clone());
            }
            let mut found = false;
            let result = template
                .try_map_children::<()>(|child| {
                    if child.attributes().variables.contains(value) {
                        if found {
                            return Err(());
                        }
                        found = true;
                        context(child, value, item, depth + 1).ok_or(())
                    } else {
                        Ok(child.clone())
                    }
                })
                .ok()?;
            found.then_some(result)
        }
        self.project(context(&self.embedding, &self.value, item, 0)?)
    }

    /// Cancel only the licensed spine of this checked source inverse. In particular,
    /// E(p(kseq(raw,dotk)))=kseq(raw,dotk) gives the stored-item equality only when
    /// the actual singleton has the free-constructor role (which includes injectivity).
    #[cfg(any(feature = "z3", test))]
    pub(crate) fn reconstruct_subterm(
        &self,
        definition: &BackendDefinition,
        projected: &Term,
        demanded: &Term,
    ) -> Option<Term> {
        let TermKind::Application { arguments, .. } = projected.kind() else {
            return None;
        };
        let [input] = arguments.as_slice() else {
            return None;
        };
        if self.project(input.clone()).as_ref() != Some(projected) {
            return None;
        }
        let mut left = self.embed(projected.clone());
        let mut right = input.clone();
        for _ in 0..128 {
            if &left == demanded {
                return Some(right);
            }
            let next = match (left.kind(), right.kind()) {
                (
                    TermKind::Injection {
                        source: a,
                        target: b,
                        term: x,
                    },
                    TermKind::Injection {
                        source: c,
                        target: d,
                        term: y,
                    },
                ) if a == c
                    && b == d
                    && definition.sort_graph().check_subsort(a, b) == Ok(true) =>
                {
                    (x.clone(), y.clone())
                }
                (
                    TermKind::Application {
                        symbol: a,
                        sort_arguments: sa,
                        arguments: x,
                    },
                    TermKind::Application {
                        symbol: b,
                        sort_arguments: sb,
                        arguments: y,
                    },
                ) if a == b
                    && sa == sb
                    && a.attributes.head_role() == crate::term::HeadRole::FreeConstructor =>
                {
                    let ([x, end_x], [y, end_y]) = (x.as_slice(), y.as_slice()) else {
                        return None;
                    };
                    if end_x != end_y {
                        return None;
                    }
                    (x.clone(), y.clone())
                }
                _ => return None,
            };
            (left, right) = next;
        }
        None
    }

    /// Read only the checked forward equation on an actual embedding instance.
    pub(crate) fn value_in(&self, definition: &BackendDefinition, input: &Term) -> Option<Term> {
        let mut value = self.value.clone();
        while input.attributes().variables.contains(&value) {
            value.name = format!("{}'", value.name).into();
        }
        let pattern = self.embed(Term::variable(value.clone()));
        match crate::matching::match_terms_in_definition(
            crate::matching::MatchMode::Implies,
            definition,
            &pattern,
            input,
        ) {
            crate::matching::MatchResult::Success(bindings) => bindings.get(&value).cloned(),
            _ => None,
        }
    }

    /// The source embedding, not an assumed direct coercion to K.
    pub(crate) fn embed(&self, value: Term) -> Term {
        let substitution = Substitution::from([(self.value.clone(), value)]);
        substitute(&self.embedding, &substitution)
    }

    pub(crate) fn project(&self, input: Term) -> Option<Term> {
        (input.sort() == self.head.argument_sorts[0])
            .then(|| Term::application(self.head.clone(), vec![], vec![input]))
    }
}

/// Decide an exact image-domain instance without querying a solver or evaluating a body.
/// Undefined child obligations remain the caller's strict-argument obligations.
///
/// As a domain condition (definedness walk and SMT `domain_plan`), `Some(true)` is `\top` and `Some(false)` is `\bottom`,
/// each exactly the definedness of `project:S(input)` beyond the input's.
/// The catalog admits the head only with the unconditional row `\ceil(project:S(X)) = \exists V. X = E[V]`.
/// `Success` exhibits `input = E[v]`.
/// `Failed` says that no instance of `input` is an instance of `E[V]`, so the existential is false at every valuation.
/// `None` keeps that row's stated condition (kink27 R2-DOMAIN-ROUTES).
pub(crate) fn selector_domain(definition: &BackendDefinition, term: &Term) -> Option<bool> {
    let TermKind::Application { arguments, .. } = term.kind() else {
        return None;
    };
    let [input] = arguments.as_slice() else {
        return None;
    };
    let selector = definition.selector(&input.sort(), &term.sort())?;
    if selector.project(input.clone()).as_ref() != Some(term) {
        return None;
    }
    let mut witness = selector.value.clone();
    while input.attributes().variables.contains(&witness) {
        witness.name = format!("{}'", witness.name).into();
    }
    let image = selector.embed(Term::variable(witness));
    match crate::matching::match_terms_in_definition(
        crate::matching::MatchMode::Implies,
        definition,
        &image,
        input,
    ) {
        crate::matching::MatchResult::Success(_) => Some(true),
        crate::matching::MatchResult::Failed(_) => Some(false),
        crate::matching::MatchResult::Indeterminate { .. }
        | crate::matching::MatchResult::Undecided(_) => None,
    }
}

/// The K-sequence spine of a selector's input where its domain row is applied: `term` is
/// `project:S(input)` at a checked selector head ([`BackendDefinition::selector`]), `rule` is
/// that head's one image-domain row `\ceil(project:S(X)) = \exists V. X = E[V]`, and `input`
/// follows `E`'s `kseq(_, dotk)` layers, at least one, down to a residual `a` that stands where
/// `E` has its injections around `V`. `None` otherwise.
pub(crate) struct SelectorSpine<'t> {
    /// The input's subterm at `E`'s injection spine around `V`.
    pub(crate) residual: &'t Term,
    /// The `kseq` and `dotk` symbols of the layers passed.
    pub(crate) constructors: Vec<Arc<Symbol>>,
}

/// [`SelectorSpine`] of `term` where `rule` is its selector's domain row.
pub(crate) fn selector_spine<'t>(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &'t Term,
) -> Option<SelectorSpine<'t>> {
    use k_rust_kore::names::WellKnownSymbol;
    let TermKind::Application { arguments, .. } = term.kind() else {
        return None;
    };
    let [input] = arguments.as_slice() else {
        return None;
    };
    let selector = definition.selector(&input.sort(), &term.sort())?;
    if selector.project(input.clone()).as_ref() != Some(term)
        || !matches!(rule.rhs, RuleRhs::Predicates(_))
        || !matches!(rule.lhs.kind(),
            TermKind::Application { symbol, .. } if symbol.name == selector.head.name)
    {
        return None;
    }
    // A layer: `kseq(e, dotk())` in the embedding against `kseq(i, dotk())` in the input, of
    // the same symbols at no sort argument; the pair `(e, i)` and the two symbols.
    fn layer<'a, 'b>(
        embedding: &'a Term,
        input: &'b Term,
    ) -> Option<(&'a Term, &'b Term, [Arc<Symbol>; 2])> {
        fn sequence(term: &Term) -> Option<(&Term, Arc<Symbol>, Arc<Symbol>)> {
            match term.kind() {
                TermKind::Application {
                    symbol,
                    sort_arguments,
                    arguments,
                } if symbol.is(WellKnownSymbol::KSeq) && sort_arguments.is_empty() => {
                    let [item, end] = arguments.as_slice() else {
                        return None;
                    };
                    match end.kind() {
                        TermKind::Application {
                            symbol: end_symbol,
                            sort_arguments: end_sorts,
                            arguments: empty,
                        } if end_symbol.is(WellKnownSymbol::DotK)
                            && end_sorts.is_empty()
                            && empty.is_empty() =>
                        {
                            Some((item, symbol.clone(), end_symbol.clone()))
                        }
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        let (inner, sequence_symbol, end_symbol) = sequence(embedding)?;
        let (item, input_sequence, input_end) = sequence(input)?;
        (input_sequence == sequence_symbol && input_end == end_symbol).then_some((
            inner,
            item,
            [sequence_symbol, end_symbol],
        ))
    }
    let (mut embedding, mut residual) = (&selector.embedding, input);
    let mut constructors = Vec::new();
    while let Some((inner, item, symbols)) = layer(embedding, residual) {
        constructors.extend(symbols);
        (embedding, residual) = (inner, item);
    }
    (!constructors.is_empty()).then_some(SelectorSpine {
        residual,
        constructors,
    })
}

impl BackendDefinition {
    /// One unambiguous checked source selector capable of observing this stored rank.
    pub(crate) fn observe_stored(&self, item: &Term, output: &Sort) -> Option<Term> {
        if item.sort() == *output {
            return Some(item.clone());
        }
        let selectors = self.selectors()?;
        let mut selected = None;
        for selector in selectors.by_name.values() {
            if selector.head.result_sort != *output
                || selectors
                    .by_rank
                    .get(&(selector.head.argument_sorts[0], *output))
                    .and_then(Option::as_ref)
                    != Some(&selector.head.name)
            {
                continue;
            }
            if let Some(observed) = selector.observe_stored(item) {
                if selected.as_ref().is_some_and(|prior| prior != &observed) {
                    return None;
                }
                crate::coverage::note_tie_matched_many(&selector.axiom_ids);
                selected = Some(observed);
            }
        }
        selected
    }

    pub(crate) fn selectors(&self) -> Option<&Selectors> {
        if let Some(selectors) = self.selector_contracts.get() {
            return Some(selectors);
        }
        self.console_effect_symbols()?;
        Some(self.selector_contracts.get_or_init(|| Selectors::of(self)))
    }

    /// Only complete, definition-local source contracts may justify typed observations.
    pub(crate) fn selector(&self, input: &Sort, value: &Sort) -> Option<&Selector> {
        // Early load analyses run before effects are indexed. Do not memoize that temporary
        // absence as a permanent contract decision.
        let selectors = self.selectors()?;
        let name = selectors.by_rank.get(&(*input, *value))?.as_ref()?;
        let selector = selectors.by_name.get(name)?;
        crate::coverage::note_tie_matched_many(&selector.axiom_ids);
        Some(selector)
    }
}

impl Selectors {
    fn of(definition: &BackendDefinition) -> Self {
        let Some(effects) = definition.console_effect_symbols() else {
            return Self::default();
        };
        if definition.equation_selection_complete().is_none()
            || definition.classified_axioms().len() > 16_384
        {
            return Self::default();
        }
        let candidates = inverse_candidates(definition);
        let mut selectors = BTreeMap::new();
        for groups in definition.ceil_theory().values() {
            for rule in groups.values().flatten() {
                if let Some(selector) = Self::checked(definition, rule, &effects, &candidates) {
                    selectors.insert(selector.head.name.clone(), selector);
                }
            }
        }
        let mut by_rank = BTreeMap::new();
        for selector in selectors.values() {
            let rank = (selector.head.argument_sorts[0], selector.head.result_sort);
            by_rank
                .entry(rank)
                .and_modify(|name| *name = None)
                .or_insert_with(|| Some(selector.head.name.clone()));
        }
        Self {
            by_name: selectors,
            by_rank,
        }
    }

    fn checked(
        definition: &BackendDefinition,
        domain_rule: &RewriteRule,
        effects: &std::collections::BTreeSet<String>,
        candidates: &InverseCandidates<'_>,
    ) -> Option<Selector> {
        if !plain(domain_rule) || !domain_rule.requires.is_empty() {
            return None;
        }
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = domain_rule.lhs.kind()
        else {
            return None;
        };
        let [input] = arguments.as_slice() else {
            return None;
        };
        let TermKind::Variable(input_variable) = input.kind() else {
            return None;
        };
        if !sort_arguments.is_empty()
            || !symbol.sort_variables.is_empty()
            || !symbol.attributes.is_partial_function()
            || symbol.attributes.binder
            || symbol.attributes.macro_or_alias
            || symbol.attributes.smt.is_some()
            || symbol.attributes.hook.is_some()
            || effects.contains(symbol.name.as_ref())
            || symbol.argument_sorts.as_slice() != [input.sort()]
            || symbol.result_sort.has_variable()
        {
            return None;
        }
        // An additional ceil row about the projection can alter the supported contract: decline
        // this specialized reading rather than selecting a convenient source subset. Checked
        // first, so each projection is examined from its one domain row only, and its inverse
        // candidates are read once per catalog. The count over-counts: a further withheld ceil
        // claim (`definedness::ceil_claim_gate`), which no site applies, is counted as a row too,
        // so beside one the projection is declined, the weaker answer, never a wrong contract.
        let index = TermIndex::Symbol(symbol.name.clone());
        if definition
            .ceil_theory()
            .get(&index)?
            .values()
            .flatten()
            .count()
            != 1
        {
            return None;
        }
        let RuleRhs::Predicates(predicates) = &domain_rule.rhs else {
            return None;
        };
        let [Predicate::Exists(value, image)] = predicates.as_slice() else {
            return None;
        };
        // A domain row carrying `simplification` at the (unhooked, above) projection is a ceil
        // claim: no sentence of the theory, and withheld at every site unless proved
        // (`definedness::ceil_claim_gate`, a8 Q-M3). Set aside before its image and embedding
        // are read, so no contract, and no definedness decided from one (`selector_domain`),
        // rests on a withheld claim. Asked only once the row has the `\exists` shape: the
        // validator proves only `\top` claims and declines this one at its shape, before any walk.
        // A walk here, inside the selector catalog's one-time initialization, could reach
        // `selector_domain` and so this catalog again.
        if crate::definedness::ceil_claim_gate(definition, domain_rule).withheld() {
            return None;
        }
        let Predicate::Equals(image_input, embedding) = image.as_ref() else {
            return None;
        };
        if input != image_input
            || value == input_variable
            || value.sort != symbol.result_sort
            || !embedding_shape(definition, embedding, value)
            || embedding.sort() != input.sort()
        {
            return None;
        }
        let mut candidate = Selector {
            head: symbol.clone(),
            value: value.clone(),
            embedding: embedding.clone(),
            axiom_ids: [String::new(), String::new(), String::new()],
        };
        let projected = candidate.project(input.clone())?;
        let inverse_left = candidate.embed(projected.clone());
        // The inverse is conditioned on this selector's own definedness, `\ceil(p(I))`: only a
        // row at the inverse's index whose one condition is the definedness of an application
        // of `p` can be it, and those are exactly the candidates indexed under `p`. The rows
        // that merely share the inverse's index (other selectors' inverses wherever the
        // embedding has a common head, kompile's `kseq(inj(p(I)), dotk)` for every
        // `project:S`) are not read. Each candidate costs one exact comparison, each row is a
        // candidate of one head only, and each head is examined once (its one ceil row, above),
        // so the catalog's inverse work is linear in the simplification rows; their number
        // needs no bound of its own.
        //
        // Every such row must be an instance of the inverse `inj(p(I)) = I` under
        // `\ceil(p(I))`: its right side `t` fixes the one substitution `I := t` (the inverse's
        // only variable is `I`), under which its left side and its condition must be exactly
        // the inverse's. A row that is not (a different image of `p`, `inj(p(X)) = other()`
        // under `\ceil(p(X))`) means the inverse no longer fully determines `p`'s image, so the
        // contract cannot be relied on and `p` is declined. A row the comparison cannot read
        // (not `plain`, or not a term right side) counts as not an instance: the safe direction,
        // since a declined selector only leaves its obligations owed.
        let inverses =
            candidates.get(&(crate::rule::term_index(&inverse_left), symbol.name.clone()))?;
        let instance = |rule: &Arc<RewriteRule>| -> Option<bool> {
            let RuleRhs::Term(result) = &rule.rhs else {
                return None;
            };
            if result.sort() != input.sort() || !plain(rule) {
                return None;
            }
            let at = Substitution::from([(input_variable.clone(), result.clone())]);
            let [Predicate::Ceil(call)] = rule.requires.conjuncts() else {
                return None;
            };
            (rule.lhs == substitute(&inverse_left, &at) && *call == substitute(&projected, &at))
                .then(|| matches!(result.kind(), TermKind::Variable(_)))
        };
        // `Some(true)`: the exact inverse (`t` a variable); `Some(false)`: a ground or partial
        // instance of it; `None`: not an instance.
        let judged: Vec<_> = inverses.iter().map(|rule| (rule, instance(rule))).collect();
        if judged.iter().any(|(_, verdict)| verdict.is_none()) {
            return None;
        }
        let inverse = judged
            .into_iter()
            .find_map(|(rule, verdict)| (verdict == Some(true)).then_some(*rule))?;
        // Source variable names may differ between axioms. Compare by a checked renaming,
        // rather than requiring that the compiler happened to use identical spellings.
        let forwards = definition.function_theory().get(&index)?;
        let mut offered = forwards.values().flatten();
        let forward = offered.next()?;
        if offered.next().is_some() || !plain(forward) || !forward.requires.is_empty() {
            return None;
        }
        let RuleRhs::Term(result) = &forward.rhs else {
            return None;
        };
        let TermKind::Variable(result_variable) = result.kind() else {
            return None;
        };
        let expected_embedding = substitute(
            embedding,
            &Substitution::from([(value.clone(), result.clone())]),
        );
        let expected_left = candidate.project(expected_embedding)?;
        if result_variable.sort != value.sort || forward.lhs != expected_left {
            return None;
        }
        // Additional direct simplification rows can alter the supported contract too (the ceil
        // rows are checked above). An author's rule about the projection (left side headed by
        // it, or a `#Ceil` of a term headed by it) is such a row; the compiler withholds its
        // contracts on the same criterion (k-rust `module_to_kore::selectors::speaks_about_projection`).
        if definition
            .simplification_theory()
            .get(&index)
            .is_some_and(|groups| {
                groups
                    .values()
                    .flatten()
                    .any(|rule| !Arc::ptr_eq(rule, inverse))
            })
            || [
                definition.function_theory(),
                definition.ceil_theory(),
                definition.simplification_theory(),
            ]
            .into_iter()
            .any(|theory| {
                theory.contains_key(&TermIndex::Variable) || theory.contains_key(&TermIndex::And)
            })
        {
            return None;
        }
        candidate.axiom_ids = [
            domain_rule.attributes.unique_id.clone(),
            inverse.attributes.unique_id.clone(),
            forward.attributes.unique_id.clone(),
        ];
        Some(candidate)
    }
}

/// The rows a selector's inverse can be, read once per catalog: each simplification row whose
/// one condition is the definedness of an application, under its own index and the head of
/// that application (in source order). `Selectors::checked` for `p` then reads only the rows
/// conditioned on `p`'s definedness at its inverse's index, not every row sharing that index.
type InverseCandidates<'a> = BTreeMap<(TermIndex, Name), Vec<&'a Arc<RewriteRule>>>;

fn inverse_candidates(definition: &BackendDefinition) -> InverseCandidates<'_> {
    let mut candidates = InverseCandidates::new();
    for (index, groups) in definition.simplification_theory() {
        for rule in groups.values().flatten() {
            let mut conditions = rule.requires.iter();
            let (Some(Predicate::Ceil(call)), None) = (conditions.next(), conditions.next()) else {
                continue;
            };
            if let TermKind::Application { symbol, .. } = call.kind() {
                candidates
                    .entry((index.clone(), symbol.name.clone()))
                    .or_default()
                    .push(rule);
            }
        }
    }
    candidates
}

/// A source row a catalog may read: executable, unconstrained, without `ensures` or existentials,
/// and holding no literal whose element the definition leaves open (`crate::literal`), as the
/// catalog would decide an image or a field on k-rust's element of it.
fn plain(rule: &RewriteRule) -> bool {
    rule.computed_attributes.open_literals.is_empty()
        // Nor one resting on a reading of its K text (`RuleAttributes::frontend_readings`).
        && !rule.attributes.rests_on_readings()
        && rule.attributes.executable
        && rule.attributes.concreteness == crate::rule::Concreteness::Unconstrained
        && rule.ensures.is_empty()
        && rule.existentials.is_empty()
}

/// A typed variable witness over a raw stored observation. The caller must retain the
/// resulting term's original domain before treating it as a matching witness.
pub(crate) fn variable_observation(
    definition: &BackendDefinition,
    pattern: &Term,
    stored: &Term,
) -> Option<Term> {
    match pattern.kind() {
        TermKind::Variable(variable)
            if variable.kind == crate::term::VariableKind::Element
                && pattern.sort() == stored.sort() =>
        {
            Some(stored.clone())
        }
        TermKind::Injection {
            source,
            target,
            term,
        } if *target == stored.sort()
            && matches!(term.kind(),TermKind::Variable(v) if v.kind == crate::term::VariableKind::Element) =>
        {
            let value = definition.observe_stored(stored, source)?;
            Some(Term::injection(*source, *target, value))
        }
        _ => None,
    }
}

/// Fill the selected value-pattern fragment from source observations. A known value needs
/// only an equality guard; an unbound variable needs a checked typed observation. Products
/// use complete source reconstruction, and arbitrary function inverses remain unsupported.
pub(crate) fn pattern_observation(
    definition: &BackendDefinition,
    pattern: &Term,
    observed: &Term,
    pattern_variables: &crate::term::Variables,
    remaining: &mut usize,
) -> crate::stop::Stoppable<Option<Term>> {
    let mut pending = vec![pattern];
    while let Some(term) = pending.pop() {
        crate::stop::check()?;
        if *remaining == 0 {
            return Ok(None);
        }
        *remaining -= 1;
        if term
            .attributes()
            .variables
            .iter()
            .all(|v| !pattern_variables.contains(v))
        {
            continue;
        }
        match term.kind() {
            TermKind::Variable(v) if v.kind == crate::term::VariableKind::Element => {}
            TermKind::Injection { term, .. } => pending.push(term),
            TermKind::Application {
                symbol, arguments, ..
            } if symbol.attributes.head_role() == crate::term::HeadRole::FreeConstructor => {
                pending.extend(arguments)
            }
            _ => return Ok(None),
        }
    }
    fn node(
        definition: &BackendDefinition,
        pattern: &Term,
        observed: &Term,
        pattern_variables: &crate::term::Variables,
        remaining: &mut usize,
        depth: usize,
    ) -> crate::stop::Stoppable<Option<Term>> {
        crate::stop::check()?;
        if *remaining == 0 || depth >= 128 || pattern.sort() != observed.sort() {
            return Ok(None);
        }
        *remaining -= 1;
        if pattern
            .attributes()
            .variables
            .iter()
            .all(|v| !pattern_variables.contains(v))
        {
            return Ok(Some(pattern.clone()));
        }
        if matches!(pattern.kind(),TermKind::Variable(v) if v.kind == crate::term::VariableKind::Element)
        {
            return Ok(Some(observed.clone()));
        }
        if let TermKind::Injection {
            source,
            target,
            term,
        } = pattern.kind()
        {
            let Some(typed) = definition.observe_stored(observed, source) else {
                return Ok(None);
            };
            let Some(value) = node(
                definition,
                term,
                &typed,
                pattern_variables,
                remaining,
                depth + 1,
            )?
            else {
                return Ok(None);
            };
            return Ok(Some(Term::injection(*source, *target, value)));
        }
        // The compiler's exact embedding may itself contain a free singleton wrapper.
        // Read its actual schema rather than inferring an inverse from its spelling.
        if let Some(selectors) = definition.selectors() {
            for selector in selectors.by_name.values() {
                crate::stop::check()?;
                if *remaining == 0 {
                    return Ok(None);
                }
                *remaining -= 1;
                if selector.head.argument_sorts[0] != observed.sort()
                    || selectors
                        .by_rank
                        .get(&(observed.sort(), selector.head.result_sort))
                        .and_then(Option::as_ref)
                        != Some(&selector.head.name)
                {
                    continue;
                }
                let Some(inner) = selector.value_in(definition, pattern) else {
                    continue;
                };
                if inner == *pattern {
                    continue;
                }
                let Some(projected) = selector.project(observed.clone()) else {
                    continue;
                };
                let Some(value) = node(
                    definition,
                    &inner,
                    &projected,
                    pattern_variables,
                    remaining,
                    depth + 1,
                )?
                else {
                    continue;
                };
                return Ok(Some(selector.embed(value)));
            }
        }
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = pattern.kind()
        else {
            return Ok(None);
        };
        if symbol.attributes.head_role() != crate::term::HeadRole::FreeConstructor {
            return Ok(None);
        }
        let Some(canonical) = definition.products().and_then(|p| p.canonical(observed)) else {
            // Keep a genuine constructor case as an ordinary residual pattern. Its
            // field/case obligations must still be solved by the existing matcher; the
            // map's deterministic rest does not assert that this constructor matched.
            return Ok(Some(observed.clone()));
        };
        let TermKind::Application {
            symbol: head,
            sort_arguments: sorts,
            arguments: fields,
        } = canonical.kind()
        else {
            return Ok(None);
        };
        if symbol != head || sort_arguments != sorts || arguments.len() != fields.len() {
            return Ok(None);
        }
        let mut values = Vec::with_capacity(fields.len());
        for (pattern, field) in arguments.iter().zip(fields) {
            let Some(value) = node(
                definition,
                pattern,
                field,
                pattern_variables,
                remaining,
                depth + 1,
            )?
            else {
                return Ok(None);
            };
            values.push(value);
        }
        Ok(Some(Term::application(
            symbol.clone(),
            *sort_arguments,
            values,
        )))
    }
    node(
        definition,
        pattern,
        observed,
        pattern_variables,
        remaining,
        0,
    )
}

/// Exactly an injection/K-singleton spine with one occurrence of the observed value.
/// Every rank and subsort edge comes from the loaded source declaration.
fn embedding_shape(definition: &BackendDefinition, term: &Term, value: &Variable) -> bool {
    match term.kind() {
        TermKind::Variable(found) => found == value,
        TermKind::Injection {
            source,
            target,
            term: inner,
        } => {
            inner.sort() == *source
                && definition.sort_graph().check_subsort(source, target) == Ok(true)
                && embedding_shape(definition, inner, value)
        }
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            use k_rust_kore::names::WellKnownSymbol;
            let [inner, end] = arguments.as_slice() else {
                return false;
            };
            let TermKind::Application {
                symbol: end_symbol,
                sort_arguments: end_sorts,
                arguments: empty,
            } = end.kind()
            else {
                return false;
            };
            symbol.name.as_ref() == WellKnownSymbol::KSeq.as_str()
                && end_symbol.name.as_ref() == WellKnownSymbol::DotK.as_str()
                && sort_arguments.is_empty()
                && end_sorts.is_empty()
                && empty.is_empty()
                && symbol.argument_sorts.as_slice() == [inner.sort(), end.sort()]
                && symbol.result_sort == term.sort()
                && end.sort() == term.sort()
                && symbol.attributes.head_role() == crate::term::HeadRole::FreeConstructor
                && end_symbol.attributes.head_role() == crate::term::HeadRole::FreeConstructor
                && embedding_shape(definition, inner, value)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{definedness::ceil_term, term::Sort};

    const SOURCE: &str = r#"[] module MAIN
      sort SortS{} []
      sort SortC{} []
      symbol inj{From,To}(From) : To [sortInjection{}()]
      symbol other{}() : SortC{} [constructor{}()]
      symbol partial{}() : SortS{} [function{}()]
      symbol p{}(SortC{}) : SortS{} [function{}()]
      axiom{R} \exists{SortC{}}(X:SortC{},\equals{SortC{},SortC{}}(X:SortC{},inj{SortS{},SortC{}}(Y:SortS{}))) [subsort{SortS{},SortC{}}()]
      axiom{R} \implies{R}(
        \and{R}(\top{R}(),\and{R}(\in{SortC{},R}(X:SortC{},inj{SortS{},SortC{}}(Y:SortS{})),\top{R}())),
        \equals{SortS{},R}(p{}(X:SortC{}),\and{SortS{}}(Y:SortS{},\top{SortS{}}()))) [label{}("forward")]
      axiom{R} \implies{R}(\top{R}(),\equals{R,R}(
        \ceil{SortS{},R}(p{}(X:SortC{})),
        \exists{R}(Y:SortS{},\equals{SortC{},R}(X:SortC{},inj{SortS{},SortC{}}(Y:SortS{}))))) [label{}("domain")]
      axiom{R} \implies{R}(\ceil{SortS{},R}(p{}(X:SortC{})),
        \equals{SortC{},R}(inj{SortS{},SortC{}}(p{}(X:SortC{})),\and{SortC{}}(X:SortC{},\top{SortC{}}()))) [simplification{}(),label{}("inverse")]
    endmodule []"#;

    fn load(source: &str) -> BackendDefinition {
        let syntax = k_rust_kore::kore::parser::parse_definition(source).unwrap();
        BackendDefinition::internalize(&syntax, "MAIN").unwrap()
    }

    fn term(definition: &BackendDefinition, text: &str) -> Term {
        definition
            .internalize_term(
                &k_rust_kore::kore::parser::parse_pattern(text).unwrap(),
                &[],
            )
            .unwrap()
    }

    #[test]
    #[ignore = "set SELECTOR_AUDIT_KORE and SELECTOR_AUDIT_MODULE to actual compiler output"]
    fn actual_compiler_selector_contracts_are_recognized() {
        let path = std::env::var("SELECTOR_AUDIT_KORE").unwrap();
        let module = std::env::var("SELECTOR_AUDIT_MODULE").unwrap();
        let source = std::fs::read_to_string(path).unwrap();
        let syntax = k_rust_kore::kore::parser::parse_definition(&source).unwrap();
        let definition = BackendDefinition::internalize(&syntax, &module).unwrap();
        for output in ["SortInt", "SortBool", "SortKItem", "SortK"] {
            assert!(
                definition
                    .selector(&Sort::simple("SortK"), &Sort::simple(output))
                    .is_some(),
                "missing {output}"
            );
        }
        let admitted = definition
            .selectors()
            .map_or(0, |found| found.by_name.len());
        eprintln!("selectors admitted: {admitted}");
        if let Ok(expected) = std::env::var("SELECTOR_AUDIT_COUNT") {
            assert_eq!(admitted, expected.parse::<usize>().unwrap());
        }
    }

    /// A further row at the inverse's index, conditioned on `p`'s definedness, that is not an
    /// instance of the inverse (`inj(p(X)) = other()` under `\ceil(p(X))`) states another image
    /// of `p`: the inverse no longer fully determines it, so `p` is declined and its domain
    /// obligation stays owed (undecided). The contrast differs only in the row being a ground
    /// instance of the inverse (`inj(p(other())) = other()` under `\ceil(p(other()))`): admitted.
    #[test]
    fn a_row_conditioned_on_the_selector_that_is_not_an_inverse_instance_declines_it() {
        let with_row = |lhs_input: &str| {
            let row = format!(
                r"axiom{{R}} \implies{{R}}(\ceil{{SortS{{}},R}}(p{{}}({lhs_input})),
                  \equals{{SortC{{}},R}}(inj{{SortS{{}},SortC{{}}}}(p{{}}({lhs_input})),
                    \and{{SortC{{}}}}(other{{}}(),\top{{SortC{{}}}}())))
                  [simplification{{}}()]
                "
            );
            let source = SOURCE.replace("    endmodule []", &format!("{row}endmodule []"));
            assert_ne!(source, SOURCE);
            load(&source)
        };
        let conditioned_on_p = |definition: &BackendDefinition| {
            inverse_candidates(definition)
                .get(&(TermIndex::Injection, Name::from("p")))
                .map_or(0, Vec::len)
        };
        let obligation = "p{}(inj{SortS{},SortC{}}(Y:SortS{}))";
        let declined = with_row("X:SortC{}");
        assert_eq!(conditioned_on_p(&declined), 2);
        assert!(
            declined
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_none()
        );
        assert_eq!(
            selector_domain(&declined, &term(&declined, obligation)),
            None
        );
        let admitted = with_row("other{}()");
        assert_eq!(conditioned_on_p(&admitted), 2);
        assert!(
            admitted
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_some()
        );
        assert_eq!(
            selector_domain(&admitted, &term(&admitted, obligation)),
            Some(true)
        );
    }

    /// Other selectors' inverses share the inverse's index wherever the embeddings have a
    /// common head (kompile's `kseq(inj(p(I)), dotk)` for every `project:S`; here `inj`). They
    /// are not this selector's contract, so 130 of them do not decline `p`'s, which is complete;
    /// `p`'s inverse is sought only among rows conditioned on `p`'s own definedness.
    #[test]
    fn other_selectors_inverses_at_the_same_index_do_not_decline_a_complete_contract() {
        let others: String = (0..130)
            .map(|i| {
                format!(
                    r"symbol q{i}{{}}(SortC{{}}) : SortS{{}} [function{{}}()]
                    axiom{{R}} \implies{{R}}(\ceil{{SortS{{}},R}}(q{i}{{}}(X:SortC{{}})),
                      \equals{{SortC{{}},R}}(inj{{SortS{{}},SortC{{}}}}(q{i}{{}}(X:SortC{{}})),
                        \and{{SortC{{}}}}(X:SortC{{}},\top{{SortC{{}}}}())))
                      [simplification{{}}()]
                    "
                )
            })
            .collect();
        let source = SOURCE.replace("    endmodule []", &format!("{others}endmodule []"));
        assert_ne!(source, SOURCE);
        let definition = load(&source);
        assert!(
            definition
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_some()
        );
    }

    /// Many rows conditioned on `p`'s own definedness at its inverse's index: their number
    /// bounds no decision. Here 130 ground instances of the complete contract's inverse,
    /// `inj(p(inj(s_i()))) = inj(s_i())` under `\ceil(p(inj(s_i())))`, stand beside it (true
    /// consequences of it, and distinct rows), so `p`'s contract is admitted. The contrast
    /// differs only in the general inverse's absence: the instances remain, none is the exact
    /// inverse, and that alone declines.
    #[test]
    fn many_rows_conditioned_on_the_selector_itself_are_judged_by_the_exact_inverse() {
        let instances: String = (0..130)
            .map(|i| {
                let stored = format!("inj{{SortS{{}},SortC{{}}}}(s{i}{{}}())");
                format!(
                    r"symbol s{i}{{}}() : SortS{{}} [constructor{{}}()]
                    axiom{{R}} \implies{{R}}(\ceil{{SortS{{}},R}}(p{{}}({stored})),
                      \equals{{SortC{{}},R}}(inj{{SortS{{}},SortC{{}}}}(p{{}}({stored})),
                        \and{{SortC{{}}}}({stored},\top{{SortC{{}}}}())))
                      [simplification{{}}()]
                    "
                )
            })
            .collect();
        let conditioned_on_p = |definition: &BackendDefinition| {
            inverse_candidates(definition)
                .get(&(TermIndex::Injection, Name::from("p")))
                .map_or(0, Vec::len)
        };
        let admitted = SOURCE.replace("    endmodule []", &format!("{instances}endmodule []"));
        assert_ne!(admitted, SOURCE);
        let definition = load(&admitted);
        assert!(conditioned_on_p(&definition) > 128);
        assert!(
            definition
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_some()
        );
        let (prefix, _) = SOURCE.rsplit_once("      axiom{R}").unwrap();
        let declined = format!("{prefix}{instances}endmodule []");
        let definition = load(&declined);
        assert!(conditioned_on_p(&definition) > 128);
        assert!(
            definition
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_none()
        );
    }

    /// A domain row carrying `simplification` at the unhooked projection is a ceil claim, not a
    /// sentence of the theory: withheld in every mode (`definedness::ceil_claim_gate`, a8
    /// Q-M3), so no selector contract rests on it and the domain obligation stays owed
    /// (`selector_domain` answers nothing, so `definedness::apply_ceil_equation` decides no
    /// `\ceil` from it). The contrast differs only in the attribute: the same row as an axiom,
    /// as k-rust's compiler emits it (only the inverse carries `simplification`), supplies the
    /// contract.
    #[test]
    fn a_withheld_domain_claim_supplies_no_selector_contract() {
        let claimed = SOURCE.replace(
            r#"[label{}("domain")]"#,
            r#"[simplification{}(),label{}("domain")]"#,
        );
        assert_ne!(claimed, SOURCE);
        let obligation = "p{}(inj{SortS{},SortC{}}(Y:SortS{}))";
        for (source, axiom) in [(claimed.as_str(), false), (SOURCE, true)] {
            let definition = load(source);
            let domain_row = definition
                .ceil_theory()
                .get(&TermIndex::Symbol(Name::from("p")))
                .and_then(|groups| groups.values().flatten().next().cloned())
                .unwrap();
            assert_eq!(
                crate::definedness::ceil_claim_gate(&definition, &domain_row).withheld(),
                !axiom
            );
            assert_eq!(
                definition
                    .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                    .is_some(),
                axiom
            );
            assert_eq!(
                selector_domain(&definition, &term(&definition, obligation)),
                axiom.then_some(true)
            );
        }
    }

    #[test]
    fn complete_source_contract_supplies_exact_domain_and_actual_embedding() {
        let definition = load(SOURCE);
        let selector = definition
            .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
            .expect("complete contract");
        let input = term(&definition, "X:SortC{}");
        let projection = selector.project(input.clone()).unwrap();
        assert_eq!(
            selector.embed(projection),
            term(&definition, "inj{SortS{},SortC{}}(p{}(X:SortC{}))")
        );
        assert_eq!(
            selector_domain(
                &definition,
                &term(&definition, "p{}(inj{SortS{},SortC{}}(Y:SortS{}))")
            ),
            Some(true)
        );
        assert_eq!(
            selector_domain(&definition, &term(&definition, "p{}(other{}())")),
            Some(false)
        );
        assert_eq!(
            selector_domain(&definition, &term(&definition, "p{}(X:SortC{})")),
            None
        );
        // The exact image at a strict embedding does not erase the embedded operand domain.
        let partial = term(&definition, "partial{}()");
        let strict = term(&definition, "p{}(inj{SortS{},SortC{}}(partial{}()))");
        assert!(
            ceil_term(&definition, &strict)
                .unwrap()
                .contains(&Predicate::Ceil(partial))
        );
    }

    #[test]
    fn singleton_embeddings_and_independent_axiom_binders_are_checked() {
        let wrapped = r#"[] module MAIN
          sort SortS{} [] sort SortItem{} [] sort SortC{} []
          symbol inj{From,To}(From) : To [sortInjection{}()]
          symbol kseq{}(SortItem{},SortC{}) : SortC{} [constructor{}()]
          symbol dotk{}() : SortC{} [constructor{}()]
          symbol p{}(SortC{}) : SortS{} [function{}()]
          axiom{R} \exists{SortItem{}}(X:SortItem{},\equals{SortItem{},SortItem{}}(X:SortItem{},inj{SortS{},SortItem{}}(Y:SortS{}))) [subsort{SortS{},SortItem{}}()]
          axiom{R} \implies{R}(\and{R}(\top{R}(),\and{R}(\in{SortC{},R}(X:SortC{},kseq{}(inj{SortS{},SortItem{}}(Y:SortS{}),dotk{}())),\top{R}())),
            \equals{SortS{},R}(p{}(X:SortC{}),\and{SortS{}}(Y:SortS{},\top{SortS{}}()))) []
          axiom{R} \implies{R}(\top{R}(),\equals{R,R}(\ceil{SortS{},R}(p{}(X:SortC{})),
            \exists{R}(Y:SortS{},\equals{SortC{},R}(X:SortC{},kseq{}(inj{SortS{},SortItem{}}(Y:SortS{}),dotk{}()))))) []
          axiom{R} \implies{R}(\ceil{SortS{},R}(p{}(Z:SortC{})),
            \equals{SortC{},R}(kseq{}(inj{SortS{},SortItem{}}(p{}(Z:SortC{})),dotk{}()),\and{SortC{}}(Z:SortC{},\top{SortC{}}()))) [simplification{}()]
        endmodule []"#;
        let definition = load(wrapped);
        assert!(
            definition
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_some(),
            "{wrapped}"
        );
        let stored = term(&definition, "Raw:SortItem{}");
        assert_eq!(
            definition.observe_stored(&stored, &Sort::simple("SortS")),
            Some(term(&definition, "p{}(kseq{}(Raw:SortItem{},dotk{}()))"))
        );
        let (prefix, _) = wrapped
            .rsplit_once(r#"axiom{R} \implies{R}(\ceil"#)
            .unwrap();
        let changed = load(&format!("{prefix} endmodule []"));
        assert!(
            changed
                .observe_stored(&term(&changed, "Raw:SortItem{}"), &Sort::simple("SortS"))
                .is_none()
        );
        let (prefix, inverse) = SOURCE.rsplit_once("      axiom{R}").unwrap();
        let renamed = format!(
            "{prefix}      axiom{{R}}{}",
            inverse.replace("X:SortC{}", "Z:SortC{}")
        );
        let definition = load(&renamed);
        assert!(
            definition
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_some()
        );
    }

    #[test]
    fn missing_or_changed_source_cannot_reuse_a_baseline_contract() {
        let baseline = load(SOURCE);
        assert!(
            baseline
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_some()
        );
        let syntax = k_rust_kore::kore::parser::parse_definition(SOURCE).unwrap();
        for label in ["forward", "domain", "inverse"] {
            let mut changed = syntax.clone();
            changed.modules[0].sentences.retain(|sentence| !matches!(sentence,
                k_rust_kore::kore::ast::Sentence::Axiom { attributes, .. }
                    if attributes.string(k_rust_kore::names::KoreAttribute::Label).unwrap() == Some(label)));
            let definition = BackendDefinition::internalize(&changed, "MAIN").unwrap();
            assert!(
                definition
                    .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                    .is_none(),
                "missing {label}"
            );
        }
        let changed = SOURCE.replace(
            "\\and{SortC{}}(X:SortC{},\\top{SortC{}}())",
            "\\and{SortC{}}(other{}(),\\top{SortC{}}())",
        );
        let definition = load(&changed);
        assert!(
            definition
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_none()
        );
        for changed in [
            SOURCE.replace("\\and{SortS{}}(Y:SortS{},", "\\and{SortS{}}(partial{}(),"),
            SOURCE.replace(
                "p{}(SortC{}) : SortS{} [function{}()]",
                "p{}(SortC{}) : SortS{} [function{}(),impure{}()]",
            ),
            SOURCE.replace(
                "\\equals{SortC{},R}(X:SortC{},inj",
                "\\equals{SortC{},R}(other{}(),inj",
            ),
        ] {
            let definition = load(&changed);
            assert!(
                definition
                    .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                    .is_none()
            );
        }
        // An authored row about the projection beside the complete contract (a definedness
        // lemma `#Ceil({X}:>S) => #Ceil(X)`, or a simplification headed by it) makes the
        // contract a source subset: the catalog declines it, as the compiler withholds its
        // contracts beside such a rule.
        for row in [
            r#"axiom{R} \implies{R}(\top{R}(),\equals{R,R}(\ceil{SortS{},R}(p{}(X:SortC{})),\ceil{SortC{},R}(X:SortC{}))) [simplification{}()]"#,
            r#"axiom{R} \implies{R}(\top{R}(),\equals{SortS{},R}(p{}(other{}()),\and{SortS{}}(partial{}(),\top{SortS{}}()))) [simplification{}()]"#,
        ] {
            let (prefix, _) = SOURCE.rsplit_once("endmodule").unwrap();
            let definition = load(&format!("{prefix}  {row}\n    endmodule []"));
            assert!(
                definition
                    .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                    .is_none(),
                "{row}"
            );
        }
        // The original immutable definition retains its own checked contract.
        assert!(
            baseline
                .selector(&Sort::simple("SortC"), &Sort::simple("SortS"))
                .is_some()
        );
    }
}
