//! Exact contracts of compiler sort projections, using their actual injected embedding.
//!
//! The forward equation alone does not exclude additional inputs from a projection's domain.
//! These ordinary ML axioms state that domain and its conditional inverse explicitly, so all
//! consumers of the emitted definition see the same meaning. Field projections are separate.

use super::*;

/// The suffixes of a contract's `UNIQUE_ID` after its forward equation's: the exact domain, then
/// the conditional inverse.
const CONTRACT_SUFFIXES: [&str; 2] = ["selector-domain", "selector-inverse"];

/// The `UNIQUE_ID` of the forward equation a selector contract `id` was emitted beside, when
/// `id` is a contract's. A contract is generated from the sort projection, as its forward
/// equation is, so its provenance names the pass that generated that equation.
pub(crate) fn contract_forward_id(id: &str) -> Option<&str> {
    let (forward, suffix) = id.rsplit_once('.')?;
    CONTRACT_SUFFIXES.contains(&suffix).then_some(forward)
}

/// A rule states a fact about the value or the domain of the projection `label` when its
/// left side is headed by `label` (the forward equation itself, an authored equation,
/// simplification, anywhere or macro rule), or is `#Ceil` of a term headed by `label` (a
/// definedness lemma, such as `#Ceil({X}:>S) => #Ceil(X) [simplification]`). An alias
/// `P #as V` is read through to `P`.
///
/// A generated exact domain `\ceil(project:S(I)) = \exists V. I = e(V)` beside such a rule
/// could contradict it (that lemma makes `project:S` defined on every defined `X`), so the
/// contracts are emitted only where the forward equation is the one rule this index
/// admits. It is the criterion the native backend's selector catalog applies to the loaded
/// axioms (`k-rust-backend` `observation::Selectors::checked`): a selector is used only when
/// the projection's function, ceil and simplification rows indexed at its symbol are exactly
/// the forward equation, the domain and (for `K`) the inverse. A `#Ceil` row is indexed at
/// the head under `#Ceil`, an equation or simplification at its left side's head, so this
/// index names the same author rules. It also counts rewrite-shaped rules the backend
/// files elsewhere, which only withholds contracts more often.
pub(super) struct ProjectionHeads<'a>(BTreeMap<&'a str, Option<usize>>);

impl<'a> ProjectionHeads<'a> {
    pub(super) fn new(rules: impl Iterator<Item = &'a Sentence>) -> Self {
        let mut heads = BTreeMap::new();
        for (index, rule) in rules.enumerate() {
            let Sentence::Rule { body, .. } = rule else {
                continue;
            };
            let Term::Rewrite { left, .. } = body.unannotated() else {
                continue;
            };
            // Only a direct #Ceil selects its arguments. Peel aliases on each selected
            // term, including the whole left side in the ordinary case.
            let terms = match left.unannotated() {
                Term::Apply { label, arguments } if label.is(InternalLabel::Ceil) => {
                    arguments.as_slice()
                }
                _ => std::slice::from_ref(left.as_ref()),
            };
            for term in terms {
                if let Term::Apply { label, .. } =
                    crate::definition::peel_aliases(term).unannotated()
                {
                    // Keep the sole rule's index until a distinct rule mentions this name.
                    // Repeated arguments of one #Ceil count once. None means two or more.
                    let sole = heads.entry(label.name.as_str()).or_insert(Some(index));
                    if *sole != Some(index) {
                        *sole = None;
                    }
                }
            }
        }
        Self(heads)
    }

    fn unique(&self, label: &str) -> bool {
        matches!(self.0.get(label), Some(Some(_)))
    }
}

/// Companion axioms of a canonical generated sort projection's identity equation.
/// The marker selects this compiler feature; the checked identity supplies its embedding.
pub(super) fn contracts(
    sentence: &Sentence,
    context: &RuleEmissionContext<'_, '_>,
    heads: &ProjectionHeads<'_>,
) -> Result<Vec<(KoreSentence, KAttributes)>, ModuleToKoreError> {
    if !sentence.attributes().has(AttributeKey::Projection)
        || !sentence.attributes().input_addresses().is_empty()
        || [
            AttributeKey::Concrete,
            AttributeKey::Symbolic,
            AttributeKey::Owise,
            AttributeKey::Priority,
            AttributeKey::Simplification,
            AttributeKey::Anywhere,
        ]
        .into_iter()
        .any(|key| sentence.attributes().has(key))
    {
        return Ok(Vec::new());
    }
    let (injected, variables) = context.injector.inject_sentence_bound(sentence)?;
    let Sentence::Rule {
        body,
        requires,
        ensures,
        attributes,
    } = &injected
    else {
        return Ok(Vec::new());
    };
    let truth = |term: &Term| {
        matches!(term.unannotated(),
        Term::Token { token, sort } if token == "true" && sort.is_builtin(BuiltinSort::Bool))
    };
    if !truth(requires) || !truth(ensures) || variables.names().next().is_some() {
        return Ok(Vec::new());
    }
    let Term::Rewrite { left, right } = body.unannotated() else {
        return Ok(Vec::new());
    };
    let Term::Variable {
        sort: Some(sort), ..
    } = right.unannotated()
    else {
        return Ok(Vec::new());
    };
    let Term::Apply { label, arguments } = left.unannotated() else {
        return Ok(Vec::new());
    };
    if Label::projection(sort).as_ref() != Some(label) || arguments.len() != 1 {
        return Ok(Vec::new());
    }
    // An authored override, an additional equation or a definedness lemma is not the
    // compiler's canonical selector implementation. Do not strengthen that source with a
    // generated exact domain.
    if !heads.unique(&label.name) {
        return Ok(Vec::new());
    }
    let converter = context.converter.with_sort_variables(&variables);
    let converted_left = converter.convert(left)?;
    let Pattern::Application { symbol, arguments } = &converted_left else {
        return Ok(Vec::new());
    };
    let converted_right = converter.convert(right)?;
    let Pattern::Variable(value) = &converted_right else {
        return Ok(Vec::new());
    };
    let Some(embedding) = arguments.first() else {
        return Ok(Vec::new());
    };
    // An embedding is one occurrence of the source value, wrapped only by the compiler's
    // injections and K-sequence singleton. Never strengthen an arbitrary projection rule.
    fn is_embedding(pattern: &Pattern, value: &Variable) -> bool {
        if pattern == &Pattern::Variable(value.clone()) {
            return true;
        }
        let Pattern::Application { symbol, arguments } = pattern else {
            return false;
        };
        match arguments.as_slice() {
            [inner] if symbol.is(WellKnownSymbol::Inj) => is_embedding(inner, value),
            [
                inner,
                Pattern::Application {
                    symbol: end,
                    arguments: empty,
                },
            ] if symbol.is(WellKnownSymbol::KSeq)
                && end.is(WellKnownSymbol::DotK)
                && empty.is_empty() =>
            {
                is_embedding(inner, value)
            }
            _ => false,
        }
    }
    if !is_embedding(embedding, value) {
        return Ok(Vec::new());
    }
    let predicate_sort = KoreSort::Variable("R".into());
    let input_sort = converter.convert_sort(&Sort::builtin(BuiltinSort::K))?;
    let input = Variable {
        kind: VariableKind::Element,
        name: "SelectorInput".into(),
        sort: input_sort.clone(),
    };
    let application = Pattern::Application {
        symbol: symbol.clone(),
        arguments: vec![Pattern::Variable(input.clone())],
    };
    let domain = Pattern::Ceil {
        operand_sort: Box::new(value.sort.clone()),
        result_sort: predicate_sort.clone(),
        argument: Box::new(application.clone()),
    };
    // A generated binder: K3 holds, since `is_embedding` found `value` in the embedding.
    let image = super::binders::generated_exists(
        predicate_sort.clone(),
        value.clone(),
        Pattern::Equals {
            operand_sort: Box::new(input_sort.clone()),
            result_sort: predicate_sort.clone(),
            left: Box::new(Pattern::Variable(input.clone())),
            right: Box::new(embedding.clone()),
        },
    );
    let reconstructed = embedding
        .substitute_free(value, &application)
        .expect("an embedding has no binders");
    let domain_axiom = Pattern::Implies {
        sort: predicate_sort.clone(),
        left: Box::new(Pattern::Top {
            sort: predicate_sort.clone(),
        }),
        right: Box::new(Pattern::Equals {
            operand_sort: Box::new(predicate_sort.clone()),
            result_sort: predicate_sort.clone(),
            left: Box::new(domain.clone()),
            right: Box::new(image),
        }),
    };
    let inverse_axiom = Pattern::Implies {
        sort: predicate_sort.clone(),
        left: Box::new(domain),
        right: Box::new(Pattern::Equals {
            operand_sort: Box::new(input_sort.clone()),
            result_sort: predicate_sort,
            left: Box::new(reconstructed),
            right: Box::new(Pattern::And {
                sort: input_sort.clone(),
                arguments: vec![Pattern::Variable(input), Pattern::Top { sort: input_sort }],
            }),
        }),
    };
    Ok([
        (CONTRACT_SUFFIXES[0], domain_axiom),
        (CONTRACT_SUFFIXES[1], inverse_axiom),
    ]
    .into_iter()
    .map(|(suffix, pattern)| {
        let mut source = attributes.clone();
        if let Some(id) = attributes.string(AttributeKey::UniqueId) {
            source.set(
                AttributeKey::UniqueId,
                Value::String(format!("{id}.{suffix}")),
            );
        }
        // The inverse is a local conditional equality, not a competing function row.
        if suffix == "selector-inverse" {
            source.mark(AttributeKey::Simplification);
        }
        let attributes =
            emit_attributes(source.semantic_entries(), context.valued, &BTreeMap::new());
        (
            KoreSentence::Axiom {
                parameters: vec!["R".into()],
                pattern: Box::new(pattern),
                attributes,
            },
            source,
        )
    })
    .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count_each_projection_name_once_per_rule_including_overrides() {
        let alias = |term| Term::As {
            pattern: Box::new(term),
            alias: Box::new(Term::variable("A")),
        };
        let head = |name| Term::apply(name, vec![Term::variable("X")]);
        let rule = |left| Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(left),
                right: Box::new(head("rhs")),
            },
            requires: bool_token(true),
            ensures: bool_token(true),
            attributes: KAttributes::default(),
        };
        let ceil = |args| Term::apply(InternalLabel::Ceil.as_str(), args);
        let mut extra = rule(ceil(vec![alias(head("p")), head("p"), head("q")]));
        extra.attributes_mut().mark(AttributeKey::Simplification);
        let rules = [
            extra,
            rule(alias(alias(head("q")))),
            rule(alias(ceil(vec![head("hidden")]))),
            rule(head("q")),
        ];
        let first = ProjectionHeads::new(rules[..1].iter());
        assert!(first.unique("p") && first.unique("q"));
        let heads = ProjectionHeads::new(rules.iter());
        assert!(heads.unique("p"));
        assert!(!heads.unique("q"));
        assert!(heads.unique(InternalLabel::Ceil.as_str()));
        assert!(!heads.unique("hidden"));
        assert!(!heads.unique("rhs"));
    }
}
