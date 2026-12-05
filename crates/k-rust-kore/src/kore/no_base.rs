//! A sort whose generators build no finite term: where its no junk is stated and its elements are
//! finite terms of its generators, the theory has no model.
//!
//! kk:t710-ctor-terms-finite's reading `generated` (the registry's default of
//! `constructor-terms-finite`) states that every element of each sort of a constructor family is
//! the value of a finite term of the family's constructors, whose leaves are elements of the
//! argument sorts outside the family ((1) there). It bears where something states the no junk of
//! a sort's constructors ((5)): kk:t396-ctor-attribute-alone's `constructors-for-sort` and its
//! default `constructors-unless-equated` state it at every sort with a symbol that carries
//! `constructor{}()` (the readings' statements), the two others state none. At a sort with a sort
//! hook the domain values are generators too (t396 (13)), and at each such sort the members of an
//! overload family of that result are, whether or not they carry the attribute, where they carry
//! neither `function{}()` nor `hook{}(..)` (t396 [ruling.kore] (4), the member test: the
//! arguments of a `symbol-overload{}(..)` attribute; (14), narrowed: [`generator_member`]).
//!
//! The derivation, from those statements and matching logic's semantics alone. Call a sort
//! grounded where it has a finite term: a sort with no generator (its elements are leaves), a sort
//! [`no_base_sort`] cannot read as a plain family sort (below), or a sort with a generator all of
//! whose arguments are at grounded sorts; the least such set. Every finite term at a sort outside
//! it is headed by one of that sort's generators (a leaf is of a sort with none), each of which
//! takes an argument at a sort outside it, a smaller finite term there: by induction on the term,
//! there is none. So under both statements every such sort's carrier is empty, and no carrier is
//! (introduction-to-matching-logic.tex:704-707, a model's carriers are non-empty): the theory has
//! no model. Under t710's `one-step`, or a t396 reading that states no no junk, a single element
//! `e` with each generator's value `e` is the pattern no junk states, and nothing here is derived.
//!
//! A sort-parametric symbol that carries `constructor{}()` is a generator at each of its instances
//! whose result sort is the sort (kk:t396-ctor-attribute-alone (14), the generators of the no
//! junk, read at the symbol's instances; KCore's ruling of 2026-12-05 on PARPROBE, edge (b)):
//! `h{Q}(Q, S) : S` is one of S's generators at every instance, and `h{Q}(Q) : Q` one of every
//! sort's, at its instance `h{S}(S) : S` there, which takes S. An argument at a sort variable left
//! free by the instance read ranges over every sort: it is grounded where some sort of the theory
//! is, and not where none is.
//!
//! It is a sufficient condition, and conservative where the text holds what the derivation does
//! not read: a sort is taken as grounded (never found) where it is not declared exactly once by a
//! sort sentence without parameters, is hooked or carries `hook{}(..)` or `hasDomainValues{}()`,
//! lies above a sort (a `subsort{..}()` axiom, or an application of a `sortInjection{}()` symbol
//! into it: the cycle through an injection is outside t710's point, its (7)), or is the result of
//! a hooked symbol that carries `constructor{}()`. An argument sort that is neither a plain sort
//! name nor a sort variable counts as grounded. A `subsort{..}()` attribute of another shape finds
//! nothing in the theory. A generator whose result is a sort variable is one at every sort, the
//! instances of a sort with parameters among them, which the derivation does not enumerate: beside
//! an unhooked sort with parameters, or where that generator is hooked or its result is no sort
//! parameter of its own, [`no_base_sort`] does not decide ([`InstancesUnread`]) rather than read
//! the theory without it, since a sort it leaves out may be one with no finite term.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::ast::{Attributes, Definition, Pattern, Sentence, Sort};
use super::query::attribute;
use super::unit_law::closure;
use super::walk::children;

/// The catalogue entry whose reading's statement meets the non-empty carrier.
pub const NO_BASE_ENTRY: &str = "kk:t710-ctor-terms-finite";

/// A sort of the theory whose generators build no finite term, with the generators found.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NoBaseSort<'a> {
    /// The sort's name.
    pub sort: &'a str,
    /// The sort's generators, the symbols that carry `constructor{}()` at it and the overload
    /// family members of result it, sorted.
    pub generators: Vec<&'a str>,
    /// Every sort with no finite term, the sort among them, sorted.
    pub sorts: Vec<&'a str>,
}

impl fmt::Display for NoBaseSort<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "the sort {} has no hook, no domain values and no sort below it, and each of its \
             generators ({}) takes an argument at a sort of {{{}}}, whose generators all do too: \
             no finite term of them is at {}, whose elements kk:t710-ctor-terms-finite's \
             generated makes finite terms of its generators beside the no junk \
             kk:t396-ctor-attribute-alone's reading states, and its carrier is not empty \
             (introduction-to-matching-logic.tex:704-707)",
            self.sort,
            self.generators.join(", "),
            self.sorts.join(", "),
            self.sort
        )
    }
}

/// A generator whose result is a sort variable, at whose instances [`no_base_sort`] does not
/// decide whether a sort has a finite term (the module's header).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InstancesUnread<'a> {
    /// The theory declares `sort`, unhooked and with sort parameters: `symbol` is a generator at
    /// each of its instances, which the derivation does not enumerate.
    ParametricSort {
        /// The generator whose result is a sort variable.
        symbol: &'a str,
        /// The sort with parameters.
        sort: &'a str,
    },
    /// `symbol` is hooked: what its hook gives at each instance is not read.
    Hooked {
        /// The generator whose result is a sort variable.
        symbol: &'a str,
    },
    /// `symbol`'s result is a sort variable that is none of its sort parameters.
    ResultNotParameter {
        /// The generator whose result is a sort variable.
        symbol: &'a str,
    },
}

impl fmt::Display for InstancesUnread<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (symbol, why) = match self {
            Self::ParametricSort { symbol, sort } => (
                symbol,
                format!(
                    "beside the sort {sort}, unhooked and with sort parameters, at each of whose \
                     instances it is a generator, which krust's no-base reader does not enumerate"
                ),
            ),
            Self::Hooked { symbol } => (
                symbol,
                "and is hooked, which krust's no-base reader does not read at its instances"
                    .to_owned(),
            ),
            Self::ResultNotParameter { symbol } => (
                symbol,
                "at a sort variable that is none of its sort parameters".to_owned(),
            ),
        };
        write!(
            formatter,
            "the symbol {symbol} carries constructor{{}}() or is an overload member at a result \
             that is a sort variable, a generator at every sort (kk:t396-ctor-attribute-alone \
             (14), read at its instances), {why}: whether some sort's generators build no finite \
             term, which leaves the theory no model under kk:t710-ctor-terms-finite's generated, \
             is not decided"
        )
    }
}

/// Whether the symbol `name` declared with `attributes`, carrying no `constructor{}()`, is a
/// generator of t396's no junk as an overload member (`members`, [`overload_members`]): a member
/// that carries neither `function{}()` nor `hook{}(..)` (kk:t396-ctor-attribute-alone (14),
/// KCore's narrowing of 2026-12-05: kompile's written no junk lists an `anywhere{}()` member,
/// never a `function{}()` one). A function member's applications are no elements beside the
/// generators': each value is one the generators build, which the no junk says, and a hooked
/// member's values are its hook's results, likewise. Counted, such a member widens the no junk by
/// a disjunct it does not state, which can make a theory without a model read as having one. The
/// attributes are the declaration's, the same at every instance of a sort-parametric member.
/// The one generator-member test of every reader of t396's no junk: [`no_base_sort`] here, and
/// the default no junk of the whole-text reader. A member test that is not about generators (an
/// overload family's separation, say) reads [`overload_members`] alone.
#[must_use]
pub fn generator_member(members: &BTreeSet<&str>, name: &str, attributes: &Attributes) -> bool {
    members.contains(name)
        && attribute(attributes, "function").is_none()
        && attribute(attributes, "hook").is_none()
}

/// An argument sort of a generator, as the derivation reads it.
#[derive(Clone, Copy, Debug)]
enum Argument<'a> {
    /// A plain sort name.
    Plain(&'a str),
    /// A sort variable the instance read leaves free: grounded where some sort is.
    Free,
    /// Any other sort, counted as grounded.
    Other,
}

/// The members of an overload family among `sentences`: the symbols among the arguments of an
/// axiom's `symbol-overload{}(..)` attribute, the member test of kk:t396-ctor-attribute-alone
/// [ruling.kore] (4), which reads those arguments alone (the greater and the lesser symbol of each
/// pair). Where a reading states no junk it counts among the sort's generators those members that
/// carry neither `function{}()` nor `hook{}(..)`, whether or not they carry `constructor{}()`
/// ([`generator_member`], the generator test every reader of t396's no junk takes).
pub fn overload_members<'a>(
    sentences: impl IntoIterator<Item = &'a Sentence>,
) -> BTreeSet<&'a str> {
    sentences
        .into_iter()
        .filter_map(|sentence| match sentence {
            Sentence::Axiom { attributes, .. } => attribute(attributes, "symbol-overload"),
            _ => None,
        })
        .flat_map(|overload| match overload {
            Pattern::Application { arguments, .. } => arguments.as_slice(),
            _ => &[],
        })
        .filter_map(|argument| match argument {
            Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
            _ => None,
        })
        .collect()
}

/// The first sort, by name, of the theory of `module` in `definition` whose generators build no
/// finite term (the module's header); `Ok(None)` where there is none or the theory holds what the
/// derivation does not read and takes as grounded.
///
/// # Errors
///
/// [`InstancesUnread`] where a generator whose result is a sort variable has instances the
/// derivation does not read.
pub fn no_base_sort<'a>(
    definition: &'a Definition,
    module: &str,
) -> Result<Option<NoBaseSort<'a>>, InstancesUnread<'a>> {
    let modules = closure(definition, module);
    let sentences = || modules.iter().copied().flat_map(|module| &module.sentences);
    let members = overload_members(sentences());
    let plain = |sort: &'a Sort| match sort {
        Sort::Application { name, arguments } if arguments.is_empty() => Some(name.as_str()),
        _ => None,
    };
    // A generator's arguments, read at the instance that sends the sort variable `at.0` to the
    // plain sort `at.1` where one is given.
    let read = |arguments: &'a [Sort], at: Option<(&str, &'a str)>| -> Vec<Argument<'a>> {
        arguments
            .iter()
            .map(|argument| match argument {
                Sort::Variable(variable) => match at {
                    Some((bound, sort)) if bound == variable => Argument::Plain(sort),
                    _ => Argument::Free,
                },
                _ => plain(argument).map_or(Argument::Other, Argument::Plain),
            })
            .collect()
    };
    // Sorts declared exactly once without parameters, unhooked, carrying no hook or domain values.
    let mut declared: BTreeMap<&str, bool> = BTreeMap::new();
    // The first sort declared unhooked with sort parameters, carrying no hook or domain values.
    let mut parametric: Option<&str> = None;
    // Sorts taken as grounded whatever their generators.
    let mut grounded: BTreeSet<&str> = BTreeSet::new();
    let mut injections: BTreeSet<&str> = BTreeSet::new();
    let mut generators: BTreeMap<&str, Vec<(&str, Vec<Argument<'a>>)>> = BTreeMap::new();
    // The generator members ([`generator_member`]) that carry no `constructor{}()`, by result
    // sort: generators only at a sort where a symbol carries the attribute, the sorts where a
    // reading states the no junk.
    let mut member_generators: BTreeMap<&str, Vec<(&str, Vec<Argument<'a>>)>> = BTreeMap::new();
    // The generators whose result is a sort variable: name, arguments, the variable, and whether
    // the symbol carries `constructor{}()`.
    let mut at_every: Vec<(&str, &'a [Sort], &str, bool)> = Vec::new();
    for sentence in sentences() {
        match sentence {
            Sentence::SortDeclaration {
                hooked,
                name,
                parameters,
                attributes,
            } => {
                let unhooked = !*hooked
                    && attribute(attributes, "hook").is_none()
                    && attribute(attributes, "hasDomainValues").is_none();
                if unhooked && !parameters.is_empty() && parametric.is_none() {
                    parametric = Some(name.as_str());
                }
                declared
                    .entry(name.as_str())
                    .and_modify(|once| *once = false)
                    .or_insert(unhooked && parameters.is_empty());
            }
            Sentence::SymbolDeclaration {
                hooked,
                symbol,
                argument_sorts,
                result_sort,
                attributes,
            } => {
                if attribute(attributes, "sortInjection").is_some() {
                    injections.insert(symbol.name.as_str());
                }
                let carries = attribute(attributes, "constructor").is_some();
                if !carries && !generator_member(&members, symbol.name.as_str(), attributes) {
                    continue;
                }
                let name = symbol.name.as_str();
                let Some(result) = plain(result_sort) else {
                    // A constructor or member at a sort variable is a generator at every sort,
                    // at its instance there.
                    if let Sort::Variable(variable) = result_sort {
                        if *hooked {
                            return Err(InstancesUnread::Hooked { symbol: name });
                        }
                        if !symbol.sort_parameters.iter().any(
                            |parameter| matches!(parameter, Sort::Variable(own) if own == variable),
                        ) {
                            return Err(InstancesUnread::ResultNotParameter { symbol: name });
                        }
                        at_every.push((
                            name,
                            argument_sorts.as_slice(),
                            variable.as_str(),
                            carries,
                        ));
                    }
                    continue;
                };
                if *hooked {
                    grounded.insert(result);
                } else {
                    // A sort variable of a sort-parametric generator is free at each instance.
                    let generator = (name, read(argument_sorts, None));
                    if carries {
                        generators.entry(result).or_default().push(generator);
                    } else {
                        member_generators.entry(result).or_default().push(generator);
                    }
                }
            }
            Sentence::Axiom { attributes, .. } => {
                if let Some(subsort) = attribute(attributes, "subsort") {
                    let Pattern::Application { symbol, .. } = subsort else {
                        return Ok(None);
                    };
                    let [_, above] = symbol.sort_parameters.as_slice() else {
                        return Ok(None);
                    };
                    let Some(above) = plain(above) else {
                        return Ok(None);
                    };
                    grounded.insert(above);
                }
            }
            Sentence::Import { .. }
            | Sentence::AliasDeclaration { .. }
            | Sentence::Claim { .. } => {}
        }
    }
    if let Some(&(symbol, ..)) = at_every.first()
        && let Some(sort) = parametric
    {
        return Err(InstancesUnread::ParametricSort { symbol, sort });
    }
    // Each generator at a sort variable is one of every plain sort's, at its instance there.
    for (&sort, _) in declared.iter().filter(|(_, plain)| **plain) {
        for &(name, arguments, variable, carries) in &at_every {
            let generator = (name, read(arguments, Some((variable, sort))));
            if carries {
                generators.entry(sort).or_default().push(generator);
            } else {
                member_generators.entry(sort).or_default().push(generator);
            }
        }
    }
    for (sort, members) in member_generators {
        if let Some(found) = generators.get_mut(sort) {
            found.extend(members);
        }
    }
    // A sort an injection's application lands in lies above another.
    for sentence in sentences() {
        let (Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. }) = sentence else {
            continue;
        };
        let mut work: Vec<&'a Pattern> = vec![pattern];
        while let Some(node) = work.pop() {
            if let Pattern::Application { symbol, .. } = node
                && injections.contains(symbol.name.as_str())
                && let [_, above] = symbol.sort_parameters.as_slice()
                && let Sort::Application { name, .. } = above
            {
                grounded.insert(name.as_str());
            }
            work.extend(children(node));
        }
    }
    // The family's sorts: those with a generator that the derivation reads as plain.
    let family: BTreeSet<&str> = generators
        .keys()
        .copied()
        .filter(|sort| declared.get(sort) == Some(&true) && !grounded.contains(sort))
        .collect();
    // The least set of grounded family sorts: a sort outside the family is a leaf, an argument
    // sort that is neither a plain name nor a sort variable counts as grounded, and a free sort
    // variable is grounded where some declared sort is.
    let mut based: BTreeSet<&str> = BTreeSet::new();
    loop {
        let before = based.len();
        for sort in &family {
            if based.contains(sort) {
                continue;
            }
            let some_grounded = declared
                .keys()
                .any(|other| !family.contains(other) || based.contains(other));
            let builds = generators[sort].iter().any(|(_, arguments)| {
                arguments.iter().all(|argument| match argument {
                    Argument::Plain(name) => !family.contains(name) || based.contains(name),
                    Argument::Free => some_grounded,
                    Argument::Other => true,
                })
            });
            if builds {
                based.insert(sort);
            }
        }
        if based.len() == before {
            break;
        }
    }
    let sorts: Vec<&str> = family.difference(&based).copied().collect();
    let Some(&sort) = sorts.first() else {
        return Ok(None);
    };
    let mut names: Vec<&str> = generators[&sort].iter().map(|(name, _)| *name).collect();
    names.sort_unstable();
    names.dedup();
    Ok(Some(NoBaseSort {
        sort,
        generators: names,
        sorts,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kore::parser::parse_definition;

    /// The sorts with no finite term of module `M` of a text of `body`'s sentences.
    fn found(body: &str) -> Option<Vec<String>> {
        let definition = parse_definition(&format!("[] module M {body} endmodule []")).unwrap();
        no_base_sort(&definition, "M")
            .unwrap()
            .map(|found| found.sorts.iter().map(|sort| (*sort).to_owned()).collect())
    }

    /// The symbol and the reason of the refusal of module `M` of a text of `body`'s sentences.
    fn unread(body: &str) -> String {
        let definition = parse_definition(&format!("[] module M {body} endmodule []")).unwrap();
        format!("{:?}", no_base_sort(&definition, "M").unwrap_err())
    }

    const GO: &str = "sort SortP{} [] symbol Lblgo{}() : SortP{} [constructor{}()]";

    /// A constructor at a sort variable is a generator of every sort at its instance there,
    /// KRS's PARNOBASE controls (c5420..c5423, measured on kore-exec in both modes 2026-12-05,
    /// each end.toml's end): `h{Q}(P) : Q` is a base of every sort (c5420), and so is
    /// `h{Q, R}(R) : Q`, its R free and grounded by P (c5422); `h{Q}(Q) : Q` adds no base, so X,
    /// the result of no other symbol, has none, nor S whose one `s` takes X (c5421), nor the
    /// mutual T and U (c5423).
    #[test]
    fn a_constructor_at_a_sort_variable_is_a_generator_of_every_sort() {
        let step = "sort SortS{} [] symbol Lbls{}(SortS{}) : SortS{} [constructor{}()]";
        for base in [
            "symbol Lblh{Q}(SortP{}) : Q [constructor{}()]",
            "symbol Lblh{Q, R}(R) : Q [constructor{}()]",
        ] {
            assert_eq!(found(&format!("{step} {base} {GO}")), None, "{base}");
        }
        let ctor = "symbol Lblh{Q}(Q) : Q [constructor{}()]";
        let plain = "sort SortS{} [] sort SortX{} [] \
            symbol Lbls{}(SortX{}) : SortS{} [constructor{}()]";
        assert_eq!(
            found(&format!("{plain} {ctor} {GO}")),
            Some(vec!["SortS".to_owned(), "SortX".to_owned()])
        );
        let family = "sort SortT{} [] sort SortU{} [] \
            symbol Lbls{}(SortU{}) : SortT{} [constructor{}()] \
            symbol Lblr{}(SortT{}) : SortU{} [constructor{}()]";
        assert_eq!(
            found(&format!("{family} {ctor} {GO}")),
            Some(vec!["SortT".to_owned(), "SortU".to_owned()])
        );
    }

    /// A sort-parametric constructor is a generator at each of its instances (KCore's ruling of
    /// 2026-12-05 on PARPROBE, edge (b)), PARPROBE's c5410..c5414 beside s(S) : S: an instance
    /// taking no S argument is a base (`h{Q}()`, `h{Q}(Q)` at S, a family's `h{Q}(Q) : T`), and
    /// one taking S at every instance (`h{Q}(Q, S) : S`) or at its only instance at S
    /// (`h{Q}(Q) : Q`) adds none.
    #[test]
    fn a_sort_parametric_constructor_is_a_generator_at_each_instance() {
        let step = "sort SortS{} [] symbol Lbls{}(SortS{}) : SortS{} [constructor{}()]";
        for base in [
            "symbol Lblh{Q}() : SortS{} [constructor{}()]",
            "symbol Lblh{Q}(Q) : SortS{} [constructor{}()]",
        ] {
            assert_eq!(found(&format!("{step} {base} {GO}")), None, "{base}");
        }
        let family = "sort SortT{} [] sort SortU{} [] \
            symbol Lbls{}(SortU{}) : SortT{} [constructor{}()] \
            symbol Lblr{}(SortT{}) : SortU{} [constructor{}()] \
            symbol Lblh{Q}(Q) : SortT{} [constructor{}()]";
        assert_eq!(found(&format!("{family} {GO}")), None);
        for none in [
            "symbol Lblh{Q}(Q, SortS{}) : SortS{} [constructor{}()]",
            "symbol Lblh{Q}(Q) : Q [constructor{}()]",
        ] {
            assert_eq!(
                found(&format!("{step} {none} {GO}")),
                Some(vec!["SortS".to_owned()]),
                "{none}"
            );
        }
        // At a sort variable the instance at P takes P, whose go is a base.
        assert_eq!(
            found(&format!("symbol Lblh{{Q}}(Q) : Q [constructor{{}}()] {GO}")),
            None
        );
        // A sort with no other generator is one of h's at a sort variable result.
        assert_eq!(
            found(&format!(
                "sort SortK{{}} [] symbol Lblh{{Q}}(Q) : Q [constructor{{}}()] {GO}"
            )),
            Some(vec!["SortK".to_owned()])
        );
        // A free argument is grounded only where some sort is: S alone, it is not.
        assert_eq!(
            found(&format!(
                "{step} symbol Lblh{{Q}}(Q) : SortS{{}} [constructor{{}}()]"
            )),
            Some(vec!["SortS".to_owned()])
        );
    }

    /// Where a generator at a sort variable has instances the derivation does not read, it does
    /// not decide: beside an unhooked sort with parameters, hooked, or at a variable that is none
    /// of its sort parameters.
    #[test]
    fn a_generator_at_a_sort_variable_with_unread_instances_is_not_decided() {
        let ctor = "symbol Lblh{Q}(Q) : Q [constructor{}()]";
        assert!(
            unread(&format!("{ctor} {GO} sort SortL{{E}} []")).starts_with("ParametricSort"),
            "parametric"
        );
        assert_eq!(
            found(&format!(
                "{ctor} {GO} hooked-sort SortL{{E}} [hook{{}}(\"LIST.List\")]"
            )),
            None
        );
        assert!(
            unread(&format!(
                "hooked-symbol Lblh{{Q}}(Q) : Q [constructor{{}}(), hook{{}}(\"X.h\")] {GO}"
            ))
            .starts_with("Hooked"),
            "hooked"
        );
    }

    const STEP: &str = "sort SortT{} [] \
        symbol Lbls{}(SortT{}) : SortT{} [constructor{}()]";

    /// `s(T) : T` alone has no finite term; a nullary constructor, a `subsort{..}()` axiom or an
    /// injection's application into T, a sort hook or domain values ground it.
    #[test]
    fn a_sort_is_found_only_where_nothing_grounds_it() {
        assert_eq!(found(STEP), Some(vec!["SortT".to_owned()]));
        for grounding in [
            "symbol Lblz{}() : SortT{} [constructor{}()]",
            "sort SortU{} [] axiom{R} \\top{R}() [subsort{SortU{}, SortT{}}()]",
            "sort SortU{} [] symbol inj{From, To}(From) : To [sortInjection{}()] \
             symbol Lblu{}() : SortU{} [] \
             axiom{} \\equals{SortT{}, SortT{}}(inj{SortU{}, SortT{}}(Lblu{}()), \
             Lbls{}(inj{SortU{}, SortT{}}(Lblu{}()))) []",
        ] {
            assert_eq!(found(&format!("{STEP} {grounding}")), None, "{grounding}");
        }
        for sort in [
            "hooked-sort SortT{} [hook{}(\"BOOL.Bool\")]",
            "sort SortT{} [hasDomainValues{}()]",
        ] {
            let text = format!("{sort} symbol Lbls{{}}(SortT{{}}) : SortT{{}} [constructor{{}}()]");
            assert_eq!(found(&text), None, "{sort}");
        }
    }

    /// Two sorts each of whose generators takes the other have no finite term together; a sort
    /// with no generator is a leaf.
    #[test]
    fn mutually_recursive_sorts_are_found_together_and_a_sort_without_generators_grounds() {
        let pair = "sort SortA{} [] sort SortB{} [] \
            symbol Lblfa{}(SortB{}) : SortA{} [constructor{}()] \
            symbol Lblgb{}(SortA{}) : SortB{} [constructor{}()]";
        assert_eq!(
            found(pair),
            Some(vec!["SortA".to_owned(), "SortB".to_owned()])
        );
        let leaf = "sort SortA{} [] sort SortL{} [] symbol Lbll{}() : SortL{} [] \
            symbol Lblfa{}(SortA{}) : SortA{} [constructor{}()] \
            symbol Lblfl{}(SortL{}) : SortA{} [constructor{}()]";
        assert_eq!(found(leaf), None);
    }

    /// An overload family's member of result T is among T's generators, whether or not it
    /// carries `constructor{}()` (kk:t396-ctor-attribute-alone [ruling.kore] (4)): a ground member
    /// grounds T, alone (PROBEC3's c5323) and through a mutual family (c5324), where its axiom is
    /// a bare `\top` or an overload equation. A symbol a `symbol-overload{}(..)` axiom applies
    /// without naming it among the attribute's arguments is no member, and members count only at
    /// a sort where a symbol carries the attribute.
    #[test]
    fn an_overload_member_is_a_generator_with_or_without_the_attribute() {
        let members = "symbol Lblg{}() : SortT{} [] symbol Lblm{}() : SortT{} []";
        for overload in [
            "axiom{R} \\top{R}() [symbol-overload{}(Lblg{}(), Lblm{}())]",
            "axiom{R} \\equals{SortT{}, R}(Lblg{}(), Lblm{}()) \
             [symbol-overload{}(Lblg{}(), Lblm{}())]",
        ] {
            assert_eq!(found(&format!("{STEP} {members} {overload}")), None);
            let pair = "sort SortU{} [] \
                symbol Lblr{}(SortT{}) : SortU{} [constructor{}()] \
                sort SortT{} [] symbol Lbls{}(SortU{}) : SortT{} [constructor{}()]";
            assert_eq!(found(&format!("{pair} {members} {overload}")), None);
        }
        let unnamed_only = "symbol Lblh{}() : SortT{} [] \
            axiom{R} \\equals{SortT{}, R}(Lblh{}(), Lblh{}()) [symbol-overload{}()]";
        assert_eq!(
            found(&format!("{STEP} {unnamed_only}")),
            Some(vec!["SortT".to_owned()])
        );
        // At a sort where no symbol carries `constructor{}()` no reading states the no junk, so
        // members alone make it no family sort: it stays a leaf, and grounds the sorts above it.
        let members_only = "sort SortV{} [] \
            symbol Lblq{}(SortV{}) : SortV{} [] symbol Lbln{}(SortV{}) : SortV{} [] \
            axiom{R} \\equals{SortV{}, R}(Lblq{}(X:SortV{}), Lbln{}(X:SortV{})) \
            [symbol-overload{}(Lblq{}(), Lbln{}())]";
        assert_eq!(found(members_only), None);
        let above = "symbol Lblv{}(SortV{}) : SortT{} [constructor{}()]";
        assert_eq!(found(&format!("{STEP} {members_only} {above}")), None);
    }

    /// MEMGEN-2 (t396 (14), KCore's narrowing of 2026-12-05): a member that carries
    /// `function{}()` or `hook{}(..)` is no generator ([`generator_member`]), so it grounds no sort:
    /// `s(T) : T` beside such ground members still builds no finite term (c5480's shape). The
    /// contrast: the same members carrying `anywhere{}()` or `functional{}()` alone are generators
    /// and ground T, as does a member carrying `constructor{}()` beside `function{}()`.
    #[test]
    fn a_function_or_hooked_member_is_no_generator() {
        let overload = "axiom{R} \\top{R}() [symbol-overload{}(Lblg{}(), Lblm{}())]";
        let with = |attributes: &str| {
            format!(
                "{STEP} symbol Lblg{{}}() : SortT{{}} [{attributes}] \
                 symbol Lblm{{}}() : SortT{{}} [{attributes}] {overload}"
            )
        };
        for not_generator in [
            "function{}()",
            "function{}(), total{}()",
            "hook{}(\"INT.foo\")",
            "anywhere{}(), function{}()",
        ] {
            assert_eq!(
                found(&with(not_generator)),
                Some(vec!["SortT".to_owned()]),
                "{not_generator}"
            );
        }
        for generator in [
            "anywhere{}()",
            "functional{}()",
            "constructor{}(), function{}()",
        ] {
            assert_eq!(found(&with(generator)), None, "{generator}");
        }
    }
}
