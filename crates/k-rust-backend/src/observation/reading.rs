//! Bounded source observation DAGs. Leaves and tests contain only source terms/predicates;
//! these plans never hold caller facts, solver names, or an invented strict K conditional.

use std::collections::{BTreeMap, BTreeSet};
#[cfg(any(feature = "z3", test))]
use std::sync::Arc;

use crate::{
    definition::BackendDefinition,
    stop::{self, Stoppable},
    term::{Term, TermKind},
};
#[cfg(any(feature = "z3", test))]
use crate::{rule::Predicate, term::HeadRole};

#[cfg(any(feature = "z3", test))]
use super::maps::{self, View, Views};

#[cfg(any(feature = "z3", test))]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Reading {
    Leaf(Term),
    Missing,
    If {
        test: Predicate,
        yes: Arc<Self>,
        no: Arc<Self>,
    },
}

#[cfg(any(feature = "z3", test))]
fn choice(test: Predicate, yes: Arc<Reading>, no: Arc<Reading>) -> Arc<Reading> {
    match test {
        Predicate::True => yes,
        Predicate::False => no,
        _ if Arc::ptr_eq(&yes, &no)
            || matches!((yes.as_ref(), no.as_ref()), (Reading::Leaf(a), Reading::Leaf(b)) if a == b) =>
        {
            yes
        }
        _ => Arc::new(Reading::If { test, yes, no }),
    }
}

/// Equality of stored keys, using only licensed injection cancellation and existing
/// solver-free apartness. Unknown aliases remain ordinary equality obligations.
#[cfg(any(feature = "z3", test))]
pub(crate) fn key_equal(definition: &BackendDefinition, a: &Term, b: &Term) -> Predicate {
    if a == b {
        return Predicate::True;
    }
    if crate::builtin::values_differ(Some(definition.sort_graph()), a, b) {
        return Predicate::False;
    }
    if let (
        TermKind::Injection {
            source: sa,
            target: ta,
            term: a,
        },
        TermKind::Injection {
            source: sb,
            target: tb,
            term: b,
        },
    ) = (a.kind(), b.kind())
        && sa == sb
        && ta == tb
        && definition.sort_graph().check_subsort(sa, ta) == Ok(true)
    {
        return key_equal(definition, a, b);
    }
    Predicate::Equals(a.clone(), b.clone())
}

pub(crate) struct Builder<'a> {
    #[cfg(any(feature = "z3", test))]
    definition: &'a BackendDefinition,
    /// Without a solver the builder only decides purity (`pure`), which reads no definition.
    #[cfg(not(any(feature = "z3", test)))]
    definition: std::marker::PhantomData<&'a BackendDefinition>,
    #[cfg(any(feature = "z3", test))]
    maps: BTreeMap<crate::term::Sort, Views<'a>>,
    #[cfg(any(feature = "z3", test))]
    memo: BTreeMap<Term, Option<Arc<Reading>>>,
    #[cfg(any(feature = "z3", test))]
    observations: BTreeMap<(usize, Term), Arc<Reading>>,
    pure: BTreeMap<Term, Option<crate::term::ConstructorCountAsks>>,
    effects: Option<BTreeSet<String>>,
    remaining: usize,
}

impl<'a> Builder<'a> {
    pub fn new(definition: &'a BackendDefinition) -> Self {
        Self {
            #[cfg(any(feature = "z3", test))]
            definition,
            #[cfg(not(any(feature = "z3", test)))]
            definition: std::marker::PhantomData,
            #[cfg(any(feature = "z3", test))]
            maps: BTreeMap::new(),
            #[cfg(any(feature = "z3", test))]
            memo: BTreeMap::new(),
            #[cfg(any(feature = "z3", test))]
            observations: BTreeMap::new(),
            pure: BTreeMap::new(),
            effects: definition.console_effect_symbols(),
            remaining: 16_384,
        }
    }

    #[cfg(any(feature = "z3", test))]
    pub fn of(&mut self, term: &Term) -> Stoppable<Option<Arc<Reading>>> {
        // The walk reads each node's purity as structure alone ([`Self::purity`]); the
        // constructor readings the root owes, its subterms' among them, are asked once the
        // reading is built, where the caller takes it (ruling a8, which sites ask t400 (3)).
        let Some(reading) = self.node(term, 0)? else {
            return Ok(None);
        };
        Ok(self
            .purity(term)?
            .is_some_and(crate::term::ConstructorCountAsks::read)
            .then_some(reading))
    }

    #[cfg(any(feature = "z3", test))]
    pub(crate) fn map_equality(
        &mut self,
        left: &Term,
        right: &Term,
    ) -> Stoppable<Option<Predicate>> {
        if left == right || left.sort() != right.sort() || self.remaining == 0 {
            return Ok(None);
        }
        let Some(operations) = self.definition.map_operations(&left.sort()) else {
            return Ok(None);
        };
        let (Some(left_owed), Some(right_owed)) = (self.purity(left)?, self.purity(right)?) else {
            return Ok(None);
        };
        let views = self
            .maps
            .entry(left.sort())
            .or_insert_with(|| Views::new(self.definition, operations));
        let (Some(a), Some(b)) = (views.of_pure(left)?, views.of_pure(right)?) else {
            return Ok(None);
        };
        // Both sides' constructor readings are asked once the consequence is found, where the
        // caller takes it (ruling a8, which sites ask t400 (3)): a decline before relies on none.
        let consequence = super::map_equality::consequence(
            self.definition,
            operations,
            left,
            right,
            [a, b],
            &mut self.remaining,
        )?;
        Ok(consequence.filter(|_| left_owed.join(right_owed).read()))
    }

    #[cfg(any(feature = "z3", test))]
    fn node(&mut self, term: &Term, depth: usize) -> Stoppable<Option<Arc<Reading>>> {
        stop::check()?;
        if let Some(result) = self.memo.get(term) {
            return Ok(result.clone());
        }
        if self.remaining == 0 || depth >= 128 {
            return Ok(None);
        }
        self.remaining -= 1;
        if self.purity(term)?.is_none() {
            return Ok(None);
        }
        let mut result = stored_reconstruction(self.definition, term)
            .or_else(|| self.definition.products()?.field_value(term))
            .or_else(|| {
                let TermKind::Application { symbol, .. } = term.kind() else {
                    return None;
                };
                (symbol.attributes.head_role() == HeadRole::FreeConstructor)
                    .then(|| self.definition.products()?.reconstruction(term))
                    .flatten()
            })
            .map(|value| Arc::new(Reading::Leaf(value)));
        if result.is_none()
            && self.definition.domain_kind(&term.sort()) == Some(crate::term::DomainKind::Bool)
            && let TermKind::Application {
                symbol, arguments, ..
            } = term.kind()
            && matches!(
                symbol.attributes.head_role(),
                HeadRole::Function { declared: true, .. }
            )
        {
            match (symbol.attributes.hook.as_deref(), arguments.as_slice()) {
                (Some("BOOL.and" | "BOOL.andThen"), [left, right])
                    if symbol.attributes.smt.is_none()
                        && left.sort() == term.sort()
                        && right.sort() == term.sort() =>
                {
                    result = Some(choice(
                        Predicate::Term(left.clone()),
                        Arc::new(Reading::Leaf(right.clone())),
                        Arc::new(Reading::Leaf(Term::bool(false))),
                    ));
                }
                (Some("BOOL.or" | "BOOL.orElse"), [left, right])
                    if symbol.attributes.smt.is_none()
                        && left.sort() == term.sort()
                        && right.sort() == term.sort() =>
                {
                    result = Some(choice(
                        Predicate::Term(left.clone()),
                        Arc::new(Reading::Leaf(Term::bool(true))),
                        Arc::new(Reading::Leaf(right.clone())),
                    ));
                }
                (Some("KEQUAL.eq" | "KEQUAL.ne"), [_, _]) => {
                    // Reuse the definition-aware builtin's existing constructor,
                    // injection and normal-form evidence; do not invent inverse laws.
                    if let Ok(crate::builtin::BuiltinResult::Value(value)) =
                        crate::builtin::evaluate_in_definition(term, self.definition)?
                        && value.sort() == term.sort()
                    {
                        result = Some(Arc::new(Reading::Leaf(value)));
                    }
                }
                _ => {}
            }
        }
        if result.is_none() {
            let sort = match term.kind() {
                TermKind::Application { arguments, .. } => arguments.first().map(Term::sort),
                TermKind::List { .. } => Some(term.sort()),
                _ => None,
            };
            result = sort
                .and_then(|sort| self.definition.list_operations(&sort))
                .and_then(|ops| ops.reading(self.definition, term));
        }
        if let TermKind::Application {
            symbol, arguments, ..
        } = term.kind()
        {
            let observation = match (symbol.attributes.hook.as_deref(), arguments.as_slice()) {
                (Some("MAP.lookup"), [map, key]) => Some((map, key, false)),
                (Some("MAP.in_keys"), [key, map]) => Some((map, key, true)),
                _ => None,
            };
            if let Some((map, key, presence)) = observation
                && let Some(ops) = self.definition.map_operations(&map.sort())
                && ops.admits(
                    term,
                    if presence {
                        "MAP.in_keys"
                    } else {
                        "MAP.lookup"
                    },
                )
                && (!presence
                    || self.definition.domain_kind(&term.sort())
                        == Some(crate::term::DomainKind::Bool))
                && (presence || term.sort() == ops.collection.value_sort)
                && let Some(key) = maps::read_at(self.definition, key, &ops.collection.key_sort)
            {
                let views = self
                    .maps
                    .entry(map.sort())
                    .or_insert_with(|| Views::new(self.definition, ops));
                if let Some(view) = views.of_pure(map)? {
                    let reading = self.observe(&view, &key, presence, term, depth + 1)?;
                    // A base observation is already the ordinary source function.
                    result = reading
                        .filter(|r| !matches!(r.as_ref(), Reading::Leaf(leaf) if leaf == term));
                    if result.is_none() {
                        result = ops
                            .canonical_observation(self.definition, term)
                            .map(|value| Arc::new(Reading::Leaf(value)));
                    }
                }
            }
        }
        // Lift only checked selectors and free wrappers. Other pure functions compose
        // through their existing congruence, without distributing an entire expression.
        if result.is_none() && self.wrapper(term) {
            let mut selected = None;
            for child in crate::deferred::children(term) {
                if let Some(plan) = self.node(child, depth + 1)? {
                    if selected.as_ref().is_some_and(|(old, _)| old != child) {
                        selected = None;
                        break;
                    }
                    selected = Some((child.clone(), plan));
                }
            }
            if let Some((child, plan)) = selected {
                result = self.lift(term, &child, &plan, depth + 1)?;
            }
        }
        self.memo.insert(term.clone(), result.clone());
        Ok(result)
    }

    /// Whether `root` is a functional pattern without binders, macros or console effects,
    /// asking no constructor reading: `None` where it is not whatever those readings say, else
    /// what reading it as pure owes. The memo holds that structure alone, so a hit asks nothing
    /// either; the site asks where it takes the answer (ruling a8, which sites ask t400 (3)).
    pub(crate) fn purity(
        &mut self,
        root: &Term,
    ) -> Stoppable<Option<crate::term::ConstructorCountAsks>> {
        let Some(effects) = &self.effects else {
            return Ok(None);
        };
        let mut pending = vec![(root.clone(), false)];
        while let Some((term, visited)) = pending.pop() {
            stop::check()?;
            if self.pure.contains_key(&term) {
                continue;
            }
            if self.remaining == 0 {
                return Ok(None);
            }
            self.remaining -= 1;
            let allowed = match term.kind() {
                TermKind::Application { symbol, .. } => {
                    !symbol.attributes.binder
                        && !symbol.attributes.macro_or_alias
                        && !effects.contains(symbol.name.as_ref())
                }
                _ => true,
            };
            let local = crate::rewrite::functional_pattern_node_owing(&term).filter(|_| allowed);
            let Some(local) = local else {
                self.pure.insert(term, None);
                continue;
            };
            let children = crate::deferred::children(&term);
            if children.len() > self.remaining {
                return Ok(None);
            }
            if visited || children.is_empty() {
                let passes_on = !equality_of_apart_operands(&term);
                let pure = children.iter().try_fold(local, |owed, child| {
                    self.pure
                        .get(*child)
                        .copied()
                        .flatten()
                        .map(|of| if passes_on { owed.join(of) } else { owed })
                });
                self.pure.insert(term, pure);
            } else {
                pending.push((term.clone(), true));
                pending.extend(children.into_iter().map(|child| (child.clone(), false)));
            }
        }
        Ok(self.pure.get(root).copied().flatten())
    }
}

/// Whether `term` is a `KEQUAL.eq` or `KEQUAL.ne` application whose operands are apart in every
/// reading, so that it owes [`Builder::purity`] none of its operands' constructor counts
/// (ruling a8, which sites ask t400 (b), its special case (a)). Apart operands share no element
/// whatever each denotes: every pair of their elements differs, so the application denotes
/// exactly one Boolean (`false` for `eq`, `true` for `ne`) under `one-value` and under
/// `at-least-one` alike, and its operands' counts change nothing the reading of it rebuilds.
/// The operands must still each be pure: the walk requires every child's purity before it
/// reads this.
///
/// The apartness is taken only where it rests on no reading: the search reads no hookless
/// literal pair (`definedness::terms_apart_reading_free`), and a route through the no confusion
/// of free constructors rests on written sentences or on none
/// ([`ConstructorGround::every_reading`]). Two constructors apart by `constructor{}()` alone
/// are apart only under kk:t396-ctor-attribute-alone's `constructors-unless-equated`, and a
/// member of a ruled overload family is apart from another root only under
/// kk:t407-overload-uncovered's `overload-equal` ([`ConstructorGround::OverloadMember`]); such
/// a verdict depends on a reading, so the counts stay owed.
/// No sort graph is passed: two injections from different sources are then undecided, which
/// keeps the counts owed and holds in every reading.
fn equality_of_apart_operands(term: &Term) -> bool {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return false;
    };
    let (Some("KEQUAL.eq" | "KEQUAL.ne"), [left, right]) =
        (symbol.attributes.hook.as_deref(), arguments.as_slice())
    else {
        return false;
    };
    crate::definedness::terms_apart_reading_free(None, left, right).is_some_and(|apart| {
        crate::term::head::ConstructorGround::every_reading(apart.constructor_ground())
    })
}

impl Builder<'_> {
    #[cfg(any(feature = "z3", test))]
    fn wrapper(&self, term: &Term) -> bool {
        match term.kind() {
            TermKind::Injection { source, target, .. } => {
                self.definition.sort_graph().check_subsort(source, target) == Ok(true)
            }
            TermKind::Application {
                symbol, arguments, ..
            } => {
                symbol.attributes.head_role() == HeadRole::FreeConstructor
                    || matches!(arguments.as_slice(), [input]
                        if self.definition.selector(&input.sort(), &term.sort())
                            .and_then(|s| s.project(input.clone())).as_ref() == Some(term))
            }
            _ => false,
        }
    }

    #[cfg(any(feature = "z3", test))]
    fn lift(
        &mut self,
        context: &Term,
        child: &Term,
        reading: &Arc<Reading>,
        depth: usize,
    ) -> Stoppable<Option<Arc<Reading>>> {
        stop::check()?;
        if self.remaining == 0 || depth >= 128 {
            return Ok(None);
        }
        self.remaining -= 1;
        Ok(Some(match reading.as_ref() {
            Reading::Missing => Arc::new(Reading::Missing),
            Reading::Leaf(value) => {
                let rebuilt = context
                    .try_map_children::<std::convert::Infallible>(|c| {
                        Ok(if c == child { value.clone() } else { c.clone() })
                    })
                    .unwrap();
                let value = match rebuilt.kind() {
                    TermKind::Application { arguments, .. } => match arguments.as_slice() {
                        [input] => self
                            .definition
                            .selector(&input.sort(), &rebuilt.sort())
                            .filter(|s| s.project(input.clone()).as_ref() == Some(&rebuilt))
                            .and_then(|s| s.value_in(self.definition, input))
                            .unwrap_or(rebuilt),
                        _ => rebuilt,
                    },
                    _ => rebuilt,
                };
                Arc::new(Reading::Leaf(value))
            }
            Reading::If { test, yes, no } => {
                let Some(yes) = self.lift(context, child, yes, depth + 1)? else {
                    return Ok(None);
                };
                let Some(no) = self.lift(context, child, no, depth + 1)? else {
                    return Ok(None);
                };
                choice(test.clone(), yes, no)
            }
        }))
    }

    #[cfg(any(feature = "z3", test))]
    fn observe(
        &mut self,
        view: &Arc<View>,
        key: &Term,
        presence: bool,
        source: &Term,
        depth: usize,
    ) -> Stoppable<Option<Arc<Reading>>> {
        stop::check()?;
        let request = (Arc::as_ptr(view) as usize, source.clone());
        if let Some(reading) = self.observations.get(&request) {
            return Ok(Some(reading.clone()));
        }
        if self.remaining == 0 || depth >= 128 {
            return Ok(None);
        }
        self.remaining -= 1;
        let reading = match view.as_ref() {
            View::Base(base) => {
                if matches!(base.kind(), TermKind::Map { entries, rest: None, .. } if entries.is_empty())
                {
                    Arc::new(if presence {
                        Reading::Leaf(Term::bool(false))
                    } else {
                        Reading::Missing
                    })
                } else {
                    let ops = self
                        .definition
                        .map_operations(&base.sort())
                        .expect("view operations");
                    let source = ops.on_base(source, base.clone());
                    let Some(source) = source else {
                        return Ok(None);
                    };
                    Arc::new(Reading::Leaf(source))
                }
            }
            View::Put {
                base,
                key: written,
                value,
            } => {
                let test = key_equal(self.definition, key, written);
                let yes = Arc::new(Reading::Leaf(if presence {
                    Term::bool(true)
                } else {
                    value.clone()
                }));
                if test == Predicate::True {
                    yes
                } else {
                    let Some(no) = self.observe(base, key, presence, source, depth + 1)? else {
                        return Ok(None);
                    };
                    choice(test, yes, no)
                }
            }
            View::Remove { base, key: removed } => {
                let test = key_equal(self.definition, key, removed);
                let yes = Arc::new(if presence {
                    Reading::Leaf(Term::bool(false))
                } else {
                    Reading::Missing
                });
                if test == Predicate::True {
                    yes
                } else {
                    let Some(no) = self.observe(base, key, presence, source, depth + 1)? else {
                        return Ok(None);
                    };
                    choice(test, yes, no)
                }
            }
            View::If { test, yes, no } => {
                let Some(yes) = self.observe(yes, key, presence, source, depth + 1)? else {
                    return Ok(None);
                };
                let Some(no) = self.observe(no, key, presence, source, depth + 1)? else {
                    return Ok(None);
                };
                choice(Predicate::Term(test.clone()), yes, no)
            }
        };
        self.observations.insert(request, reading.clone());
        Ok(Some(reading))
    }
}

/// Recover the raw stored item only through a checked selector inverse.
#[cfg(any(feature = "z3", test))]
pub(super) fn stored_reconstruction(definition: &BackendDefinition, term: &Term) -> Option<Term> {
    let TermKind::Injection {
        term: projected, ..
    } = term.kind()
    else {
        return None;
    };
    let TermKind::Application { arguments, .. } = projected.kind() else {
        return None;
    };
    let [input] = arguments.as_slice() else {
        return None;
    };
    definition
        .selector(&input.sort(), &projected.sort())?
        .reconstruct_subterm(definition, projected, term)
}
