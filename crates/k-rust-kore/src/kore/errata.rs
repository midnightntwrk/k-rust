//! Compiler errata: written KORE sentences that the K text does not state, each recognised by
//! the exact form its ruling gives, and by nothing else.
//!
//! An erratum is matched by the sentence's form in the definition it belongs to, never by which
//! compiler wrote the text: a reader of a KORE text cannot know that. The frontend leaves a
//! matching sentence out of what it emits, a comparison of two texts accepts a sentence only
//! one side holds when it matches, naming the entry, and the backend leaves a matching sentence
//! of a text it loads out of the theory, recording it. All call [`matching`], so there is one
//! form and one implementation.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::OnceLock;

use super::alias_expansion::{Aliases, Expansion, Stop};
use super::ast::{Attributes, Definition, Pattern, Sentence, Sort, Symbol, Variable, VariableKind};
use super::query::{
    CellCollectionHook, attribute, attribute_string, cell_collection_instance_sort,
    cell_collection_parts, cell_collection_sort, library_set_sort,
};
use super::unit_law::{UnitShape, unit_shape};

/// An erratum a sentence can match.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Erratum {
    /// kk:t35-set-concat-overlap, [ruling.kore] (4): the unconditional idempotency axiom of a
    /// nilpotent set concatenation. `\equals{S, R}(f(K:S, K:S), K:S)` states `K K = K` at every
    /// set, and `SET.concat` has no value on two sets with an element in common (domains.md
    /// 705-709), so at a set with an element the left side has no value and the right one has:
    /// the text with the sentence has no model.
    T35,
    /// kk:t100-ctor-unit, [ruling.kore] (4): a written no-confusion axiom at a symbol `c` whose
    /// declaration carries `unit{}(e())`. K's text states the unit law of `c` with `e`
    /// ([ruling]), and the law makes each such axiom false in every model of the K text
    /// ([ruling.kore] (3)): `c(e(), e())` is `e()`, so `c` shares an element with `e`, and
    /// `c(x, e())` and `c(e(), x)` are both `x`, so `c` is not one way. Not at a declaration of
    /// a (2) (i) shape, where the attribute states no law (k-rust-a8, 2026-12-11).
    T100,
    /// kk:t446-cell-collection-nojunk-erratum, [ruling.kore] (1): the one-step no-junk sentence
    /// `\or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())` at the sort `Y` of a `Set`, `Map`
    /// or `List` cell collection, `C` its instance sort, scoped by kk:t405-hook-attribute
    /// [ruling.kore] (5)'s test of a cell collection's sort. It states that every element of `Y`
    /// is the injection of one instance. K's text states what the elements of `Y` are, the
    /// finite collections of instances built from the unit, the element and the concatenation,
    /// the empty one among them (t446 [ruling] and reason (1)-(2)), and names no injection of a
    /// cell among their generators: the sentence is one the text does not state (reason (4)).
    T446,
}

impl Erratum {
    /// The id of the entry that rules the erratum.
    #[must_use]
    pub fn id(self) -> &'static str {
        match self {
            Self::T35 => "kk:t35-set-concat-overlap",
            Self::T100 => "kk:t100-ctor-unit",
            Self::T446 => "kk:t446-cell-collection-nojunk-erratum",
        }
    }
}

/// The erratum `sentence` of `definition` is, if it is one: the one whose form it has, among
/// [`Erratum::T100`]'s (below), [`Erratum::T35`]'s (`idempotent_set_concatenation`) and
/// [`Erratum::T446`]'s (`cell_collection_injection_no_junk`). Each form is checked on the
/// sentence's own shape before any declaration of `definition` is read. The axiom's own
/// attributes are part of no match.
///
/// [`Erratum::T100`]'s form, [ruling.kore] (4): an axiom with no sort parameters whose pattern is
/// one of
///
/// - (a) `\not{S}(\and{S}(c(X1:S1, ..., Xn:Sn), d(Y1:T1, ..., Ym:Tm)))`, or the same with the
///   two conjuncts exchanged, `d` any symbol;
/// - (b) `\implies{S}(\and{S}(c(X1:S1, ..., Xn:Sn), c(Y1:S1, ..., Yn:Sn)),
///   c(\and{S1}(X1:S1, Y1:S1), ..., \and{Sn}(Xn:Sn, Yn:Sn)))`,
///
/// unconditional (nothing around the `\not` or the `\implies`), its variables pairwise different
/// element variables, matched up to their renaming. `c` is a symbol whose one declaration, a
/// symbol or hooked-symbol sentence without sort parameters, carries `unit{}(e())` with `e` a
/// symbol applied to no argument, and is of no shape (2) (i) places, where the attribute states
/// no law and the errata's ground is gone (`carries_unit`). Every symbol of the form is applied with no sort arguments, as
/// the ruling writes it. In (a) the conjunct headed by `c` may be either one; when both carry a
/// unit, the sentence matches all the same. In (b) the inner conjunctions pair the arguments in
/// the order the outer one pairs the applications: exchanging the outer conjuncts and every inner
/// pair together is a renaming of the form, and exchanging one alone is not the form. The axiom's
/// own attributes, `constructor{}()` among them, are not part of the match.
///
/// The sentence is compared with each form as its aliases expand it ([`matching_with_stop`]):
/// kk:t100-ctor-unit [ruling.kore] (4), as the owner's ruling of 2026-12-01 states it
/// (00dc47dfde), reads an alias application in the sentence as what it denotes, so a sentence
/// that expands to a form is of it, whether or not it spells it with an alias, and one that spells
/// a form through an alias expanding to another is not.
#[must_use]
pub fn matching(definition: &Definition, sentence: &Sentence) -> Option<Erratum> {
    matching_in(&Declarations::scanning(definition), sentence)
}

/// [`matching`], reading the declarations of `declarations`' definition through its index: the
/// same forms, for a reader that asks of many sentences of one definition.
#[must_use]
pub fn matching_in(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<Erratum> {
    matching_with_stop(declarations, sentence).0
}

/// The forms matched on `sentence` as written, before any alias is expanded.
fn matching_written(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<Erratum> {
    if unit_no_confusion(declarations, sentence) {
        Some(Erratum::T100)
    } else if idempotent_set_concatenation(declarations, sentence) {
        Some(Erratum::T35)
    } else if cell_collection_injection_no_junk(declarations, sentence) {
        Some(Erratum::T446)
    } else {
        None
    }
}

/// [`matching_in`] with the stop of the sentence's alias expansion, where it has one: the erratum
/// whose form the sentence expanded by the aliases of `declarations`' definition
/// ([`Aliases::expand`]) has, if any, and the stop where the expansion does not end.
///
/// kk:t100-ctor-unit [ruling.kore] (4), as the owner's ruling of 2026-12-01 states it
/// (00dc47dfde): an alias application in the sentence is read as what it denotes, so the sentence
/// compared with the form is the one its aliases expand to, and one that expands to the form is
/// of it, whether or not it spells it with an alias. An alias is an abbreviation, so the same
/// reading holds of every form here (k-rust-a8, BOUNDALIAS), as kore.k's judge reads them. Where
/// the expansion stops, the sentence is matched as written, as kore.k keeps a stopped axiom as
/// written and finds the errata among the axioms so kept; the stop is returned beside it, for the
/// caller to report.
#[must_use]
pub fn matching_with_stop(
    declarations: &Declarations<'_>,
    sentence: &Sentence,
) -> (Option<Erratum>, Option<Stop>) {
    let Sentence::Axiom {
        parameters,
        pattern,
        attributes,
    } = sentence
    else {
        return (matching_written(declarations, sentence), None);
    };
    if declarations.aliases.is_empty() {
        return (matching_written(declarations, sentence), None);
    }
    match declarations.aliases.expand(pattern) {
        Expansion::Unchanged => (matching_written(declarations, sentence), None),
        Expansion::Expanded(expanded) => {
            let expanded = Sentence::Axiom {
                parameters: parameters.clone(),
                pattern: Box::new(expanded),
                attributes: attributes.clone(),
            };
            (matching_written(declarations, &expanded), None)
        }
        Expansion::Stops(stop) => (matching_written(declarations, sentence), Some(stop)),
    }
}

/// `sentence` as its aliases expand it, where it is an axiom that applies an alias and the
/// expansion ends; `None` where the sentence is read as written (see [`matching_with_stop`]).
pub(crate) fn expanded_axiom(
    declarations: &Declarations<'_>,
    sentence: &Sentence,
) -> Option<Sentence> {
    let Sentence::Axiom {
        parameters,
        pattern,
        attributes,
    } = sentence
    else {
        return None;
    };
    if declarations.aliases.is_empty() {
        return None;
    }
    match declarations.aliases.expand(pattern) {
        Expansion::Expanded(expanded) => Some(Sentence::Axiom {
            parameters: parameters.clone(),
            pattern: Box::new(expanded),
            attributes: attributes.clone(),
        }),
        Expansion::Unchanged | Expansion::Stops(_) => None,
    }
}

/// Whether `sentence` has [`Erratum::T35`]'s form in `definition`.
///
/// The form: an axiom `axiom{R} \equals{S, R}(f(K:S, K:S), K:S)`, its pattern the `\equals`
/// itself (unconditional: no `\implies`, `\and` or requires around it), matched up to the names
/// of `R` and `K`, where `R` is the axiom's one sort parameter, `K` is an element variable of
/// sort `S` written in all three places, and `f` is a symbol applied with no sort arguments,
/// declared once without sort parameters and with `hook{}("SET.concat")`.
///
/// `S` must be a sort at which K's text states that nilpotence: the library's Set sort, by
/// kk:t405-hook-attribute [ruling.kore] (2)'s test ([`library_set_sort`]). At a sort without the
/// `SET.Set` hook, the hook's meaning is the open point kk:t207-hook-result-sort (7), and at a
/// `SET.Set` sort whose element is declared at another sort, (2) does not apply; in both cases
/// t35 states no erratum, so the sentence is not one.
///
/// The form leaves out an `f` whose result sort is a cell collection's sort
/// ([`cell_collection_sort`]): whether a cell Set collection's concatenation is nilpotent there,
/// or de-duplicates, is open (kk:t207-hook-result-sort (5)), and under de-duplication the
/// sentence holds. The form names `SET.concat` alone: `MAP.concat` is nilpotent too, but K's text
/// gives `_Map_` no `idem` (t35 (4)).
fn idempotent_set_concatenation(declarations: &Declarations<'_>, sentence: &Sentence) -> bool {
    let definition = declarations.definition;
    set_concatenation_idempotency(declarations, sentence).is_some_and(|result_name| {
        library_set_sort(definition, result_name) && !cell_collection_sort(definition, result_name)
    })
}

/// A held-open sentence: a written sentence whose truth rests on an open point, so that a text that
/// writes it is read with it held out of its theory, under the id of the entry that holds it open,
/// each reading adding back what it states (NORTH-STAR, Held-open sentences). It is no erratum: K's
/// text is not settled as not stating it. It is matched by its exact form, as an erratum is.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum HeldOpen {
    /// kk:t207-hook-result-sort [ruling.kore] (3), its first form: [`Erratum::T35`]'s form at a
    /// `SET.Set` cell collection's sort, `axiom{R} \equals{S, R}(f(K:S, K:S), K:S)`, `f` declared
    /// with `hook{}("SET.concat")` at `(S, S) : S`, `S` declared with `hook{}("SET.Set")` and
    /// passing kk:t405-hook-attribute [ruling.kore] (5)'s reader's test of a cell collection's
    /// sort. Whether K's text states it is t207 (5)'s open point: under dedup it holds, under
    /// hook-carries it is false, under rest unstated.
    T207CellSetIdempotence,
    /// kk:t207-hook-result-sort [ruling.kore] (3), its second form: the same sentence at a
    /// signature of t207's [ruling] (7), `S` passing neither kk:t405-hook-attribute
    /// [ruling.kore] (2)'s test for `SET.concat` ([`Erratum::T35`]'s form) nor the first form's
    /// test. K's text does not state `SET.concat` at such an `S`. Under hook-carries and dedup the
    /// library operation's graph gives `f(K, K)` no value at a `K` holding an element, where the
    /// sentence states one, and under rest the sentence is unstated: "under every reading it is
    /// out of the theory" (t207 (3)), and no reading adds it back. The three forms are apart, and
    /// together they reach every sentence of the shape at a symbol hooked `SET.concat`. Until
    /// LATENTERR (DEEPREVIEW K184) no form named it, and it stayed in the theory.
    T207OtherSignatureIdempotence,
}

impl HeldOpen {
    /// The id of the entry that holds the sentence open.
    #[must_use]
    pub fn id(self) -> &'static str {
        match self {
            Self::T207CellSetIdempotence | Self::T207OtherSignatureIdempotence => {
                "kk:t207-hook-result-sort"
            }
        }
    }
}

/// The held-open sentence `sentence` of `declarations`' definition is, if it is one, read as its
/// aliases expand it as the errata are (t207 (3): "as kk:t100-ctor-unit [ruling.kore] (4) reads
/// its own form"). A sentence of either form matches no erratum ([`Erratum::T35`]'s form leaves
/// both sorts out), so a reader that holds out the errata and these holds out each sentence once.
/// kore.k reads them at its rules `t207-held-open-cell-set-idem` and
/// `t207-held-open-other-sig-idem`.
#[must_use]
pub fn held_open(declarations: &Declarations<'_>, sentence: &Sentence) -> Option<HeldOpen> {
    let definition = declarations.definition;
    let name = set_concatenation_idempotency(declarations, sentence)?;
    if cell_collection_parts(definition, name)
        .is_some_and(|parts| parts.hook == CellCollectionHook::Set && parts.passes())
    {
        return Some(HeldOpen::T207CellSetIdempotence);
    }
    // The complement of the first form's test and [`Erratum::T35`]'s.
    let t35 = library_set_sort(definition, name) && !cell_collection_sort(definition, name);
    (!t35).then_some(HeldOpen::T207OtherSignatureIdempotence)
}

/// The name of the result sort `S` of `f` when `sentence` is [`Erratum::T35`]'s form in everything
/// but the two tests of `S` (a library Set sort, no cell collection's sort): the axiom
/// `axiom{R} \equals{S, R}(f(K:S, K:S), K:S)`, unconditional, matched up to the names of `R` and
/// `K`, with `f` applied with no sort arguments and declared once without sort parameters, with
/// `hook{}("SET.concat")`, at a result sort applied to no arguments.
///
/// It is the idempotency sentence keyed on the hook alone: the shape that one implementation
/// reads, for a reader that asks of it at a sort where [`Erratum::T35`]'s ruling does not yet name
/// it (a cell Set collection's, kk:t207-hook-result-sort (5)). It is no erratum by itself.
#[must_use]
pub fn set_concatenation_idempotency<'d>(
    declarations: &Declarations<'d>,
    sentence: &Sentence,
) -> Option<&'d str> {
    let expanded = expanded_axiom(declarations, sentence);
    let sentence = expanded.as_ref().unwrap_or(sentence);
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    let [result_parameter] = parameters.as_slice() else {
        return None;
    };
    let Pattern::Equals {
        operand_sort,
        result_sort: Sort::Variable(result_variable),
        left,
        right,
    } = pattern.as_ref()
    else {
        return None;
    };
    if result_variable != result_parameter {
        return None;
    }
    let (Pattern::Application { symbol, arguments }, Pattern::Variable(variable)) =
        (left.as_ref(), right.as_ref())
    else {
        return None;
    };
    let [Pattern::Variable(first), Pattern::Variable(second)] = arguments.as_slice() else {
        return None;
    };
    if variable.kind != VariableKind::Element
        || first != variable
        || second != variable
        || variable.sort != **operand_sort
        || !symbol.sort_parameters.is_empty()
    {
        return None;
    }
    let (declared, result_sort, attributes) = declarations.sole(&symbol.name)?;
    if !declared.sort_parameters.is_empty()
        || attribute_string(attributes, "hook") != Some("SET.concat")
    {
        return None;
    }
    let Sort::Application {
        name: result_name,
        arguments: result_arguments,
    } = result_sort
    else {
        return None;
    };
    result_arguments.is_empty().then_some(result_name.as_str())
}

/// Whether `sentence` has [`Erratum::T446`]'s form in `definition`
/// (kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1)).
///
/// The form: an axiom `axiom{} \or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())`, with no
/// sort parameter and nothing around the `\or`. The `\or` has exactly these two operands, in this
/// order: one `\exists` over an element variable `V` of sort `C`, whose body is `inj{C, Y}`
/// applied to `V` and nothing else, and `\bottom{Y}()`. It is matched up to renaming `V`. The
/// conditions, each read from the written text:
///
/// - `inj` is the symbol declared with `sortInjection{}()`: the applied symbol's one declaration
///   carries that attribute, whatever its name;
/// - `Y` is a sort applied to no arguments, declared with `hook{}("SET.Set")`, `hook{}("MAP.Map")`
///   or `hook{}("LIST.List")`, that passes kk:t405-hook-attribute [ruling.kore] (5)'s reader's
///   test of a cell collection's sort, which tells a `List` collection's sort too (t813);
/// - `C` is that test's instance sort ([`cell_collection_instance_sort`]): the argument sort of
///   `Y`'s element for `SET.Set` and `LIST.List`, its second for `MAP.Map`.
///
/// Not this form (t446 [ruling.kore] (4)): an optional cell's no-junk, whose sort carries no
/// collection hook and whose `\or` has the absent cell as a further operand; a sentence at `Y`
/// with any further disjunct; and a sentence of the same meaning in another form. Each of those
/// stays in the theory with what it states. (Until BOUNDALIAS a `List` cell collection's
/// sentence was read as not this form, after t446 (1)'s reading before f6a79f93bb.)
fn cell_collection_injection_no_junk(declarations: &Declarations<'_>, sentence: &Sentence) -> bool {
    let definition = declarations.definition;
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return false;
    };
    if !parameters.is_empty() {
        return false;
    }
    let Pattern::Or {
        sort: collection,
        arguments: disjuncts,
    } = pattern.as_ref()
    else {
        return false;
    };
    let [
        Pattern::Exists {
            sort: exists_sort,
            variable,
            body,
        },
        Pattern::Bottom { sort: bottom_sort },
    ] = disjuncts.as_slice()
    else {
        return false;
    };
    let Pattern::Application {
        symbol: injection,
        arguments: injected,
    } = body.as_ref()
    else {
        return false;
    };
    let [Pattern::Variable(argument)] = injected.as_slice() else {
        return false;
    };
    let [instance, target] = injection.sort_parameters.as_slice() else {
        return false;
    };
    if exists_sort != collection
        || bottom_sort != collection
        || target != collection
        || variable.kind != VariableKind::Element
        || argument != variable.as_ref()
        || variable.sort != *instance
    {
        return false;
    }
    let Sort::Application {
        name: collection_name,
        arguments: collection_arguments,
    } = collection
    else {
        return false;
    };
    if !collection_arguments.is_empty() {
        return false;
    }
    let Some((_, _, attributes)) = declarations.sole(&injection.name) else {
        return false;
    };
    attribute(attributes, "sortInjection").is_some()
        && cell_collection_instance_sort(definition, collection_name) == Some(instance)
}

/// A symbol's declaration, symbol or hooked-symbol: its symbol, result sort and attributes.
pub type Declaration<'a> = (&'a Symbol, &'a Sort, &'a Attributes);

/// The symbol declarations of one definition, as the forms of this module and of
/// [`super::stated_facts`] read them: each symbol's one declaration. A text that declares a
/// symbol twice is not valid KORE (kore-syntax.md, "Validity", 3), and no declaration is read
/// from it.
pub struct Declarations<'a> {
    definition: &'a Definition,
    /// Each declared name with its one declaration and its argument sorts, or `None` when it is
    /// declared more than once; absent when the definition is scanned at each question instead.
    index: Option<HashMap<&'a str, Option<(Declaration<'a>, &'a [Sort])>>>,
    /// The aliases the definition declares, through which each sentence is matched. An alias's
    /// name is unique in a valid definition (kore-syntax.md, definition condition 3), so those of
    /// the whole definition are those of any module's scope.
    aliases: Aliases<'a>,
    /// The written subsort relation of the definition, closed under transitivity, computed at
    /// its first question ([`Declarations::below`]).
    subsorts: OnceLock<BTreeMap<&'a Sort, BTreeSet<&'a Sort>>>,
    /// The modules whose subsort axioms the relation is read from: a reader of one module's
    /// theory reads the axioms of its scope (kore.k reads them over $MODULE's), set by
    /// [`Declarations::with_subsort_scope`]; `None` reads every module's.
    subsort_scope: Option<BTreeSet<String>>,
}

impl<'a> Declarations<'a> {
    /// The declarations of `definition`, indexed once: for a reader that asks of many
    /// sentences.
    #[must_use]
    pub fn indexed(definition: &'a Definition) -> Self {
        let mut index = HashMap::new();
        for (declaration, arguments) in declarations_with_arguments(definition) {
            index
                .entry(declaration.0.name.as_str())
                .and_modify(|declared| *declared = None)
                .or_insert(Some((declaration, arguments)));
        }
        Self {
            definition,
            index: Some(index),
            aliases: Aliases::declared_in(&definition.modules),
            subsorts: OnceLock::new(),
            subsort_scope: None,
        }
    }

    /// The same declarations, with the subsort relation read from the subsort axioms of the
    /// modules `scope` names alone: those of the module whose theory is read and of every module
    /// it imports, transitively. A sentence's errata and t100 (2)'s shapes are then read as that
    /// module's theory reads them.
    #[must_use]
    pub fn with_subsort_scope<S: Into<String>>(
        mut self,
        scope: impl IntoIterator<Item = S>,
    ) -> Self {
        self.subsort_scope = Some(scope.into_iter().map(Into::into).collect());
        self.subsorts = OnceLock::new();
        self
    }

    /// The declarations of `definition`, scanned at each question: for one sentence.
    #[must_use]
    pub fn scanning(definition: &'a Definition) -> Self {
        Self {
            definition,
            index: None,
            aliases: Aliases::declared_in(&definition.modules),
            subsorts: OnceLock::new(),
            subsort_scope: None,
        }
    }

    /// The definition the declarations are of.
    #[must_use]
    pub fn definition(&self) -> &'a Definition {
        self.definition
    }

    /// The one declaration of the symbol `name`, if it is declared exactly once.
    #[must_use]
    pub fn sole(&self, name: &str) -> Option<Declaration<'a>> {
        self.sole_with_arguments(name)
            .map(|(declaration, _)| declaration)
    }

    /// [`Declarations::sole`], with the declaration's argument sorts.
    #[must_use]
    pub fn sole_with_arguments(&self, name: &str) -> Option<(Declaration<'a>, &'a [Sort])> {
        if let Some(index) = &self.index {
            return index.get(name).copied().flatten();
        }
        let mut found = declarations_with_arguments(self.definition)
            .filter(|((symbol, ..), _)| symbol.name == name);
        let first = found.next()?;
        found.next().is_none().then_some(first)
    }

    /// Whether `sub` is below `sup` in the definition's written subsort relation: the pairs
    /// `(A, B)` for which an axiom of the definition carries `subsort{A, B}()`, closed under
    /// transitivity (kk:t399-inj-coherence-convention [ruling] (3), [ruling.kore] (4)). The
    /// relation is the whole definition's, as the declarations are (each symbol's one
    /// declaration in any module): a reader of one module's theory reads that module's scope,
    /// and a text that writes a subsort axiom in a module its main module does not import is no
    /// text a reader here tells apart.
    #[must_use]
    pub fn below(&self, sub: &Sort, sup: &Sort) -> bool {
        self.subsorts
            .get_or_init(|| subsort_closure(self.definition, self.subsort_scope.as_ref()))
            .get(sup)
            .is_some_and(|below| below.contains(sub))
    }
}

/// The written subsort relation of `definition`, closed under transitivity: for each sort, the
/// sorts below it.
fn subsort_closure<'d>(
    definition: &'d Definition,
    scope: Option<&BTreeSet<String>>,
) -> BTreeMap<&'d Sort, BTreeSet<&'d Sort>> {
    let mut written: BTreeMap<&Sort, BTreeSet<&Sort>> = BTreeMap::new();
    for sentence in definition
        .modules
        .iter()
        .filter(|module| scope.is_none_or(|scope| scope.contains(&module.name)))
        .flat_map(|module| &module.sentences)
    {
        let Sentence::Axiom { attributes, .. } = sentence else {
            continue;
        };
        for pair in &attributes.0 {
            if let Pattern::Application { symbol, .. } = pair
                && symbol.name == "subsort"
                && let [sub, sup] = symbol.sort_parameters.as_slice()
            {
                written.entry(sup).or_default().insert(sub);
            }
        }
    }
    written
        .keys()
        .map(|&sup| {
            let mut seen: BTreeSet<&Sort> = BTreeSet::new();
            let mut work: Vec<&Sort> = written[sup].iter().copied().collect();
            while let Some(sub) = work.pop() {
                if seen.insert(sub)
                    && let Some(next) = written.get(sub)
                {
                    work.extend(next.iter().copied());
                }
            }
            (sup, seen)
        })
        .collect()
}

fn declarations_with_arguments(
    definition: &Definition,
) -> impl Iterator<Item = (Declaration<'_>, &[Sort])> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                result_sort,
                attributes,
                ..
            } => Some(((symbol, result_sort, attributes), argument_sorts.as_slice())),
            _ => None,
        })
}

/// Whether `sentence` is [`Erratum::T100`]'s form (see [`matching`]).
fn unit_no_confusion(declarations: &Declarations<'_>, sentence: &Sentence) -> bool {
    unit_no_confusion_pattern(declarations, sentence)
        .is_some_and(|parameters| parameters.is_empty())
}

/// Whether `sentence` is [`Erratum::T100`]'s form in everything but the axiom's sort
/// parameters, of which it has at least one. The erratum's form writes `axiom{}`, so such a
/// sentence is not the erratum; kk:t833-erratum-parametric-variant rules what it states, its
/// pattern ((2), (3); [`super::stated_facts::variant_fact`]), and the backend's load passes it at
/// [`Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS`](super::silence::Silence).
#[must_use]
pub fn unit_no_confusion_under_sort_parameters(
    declarations: &Declarations<'_>,
    sentence: &Sentence,
) -> bool {
    let expanded = expanded_axiom(declarations, sentence);
    let sentence = expanded.as_ref().unwrap_or(sentence);
    unit_no_confusion_pattern(declarations, sentence)
        .is_some_and(|parameters| !parameters.is_empty())
}

/// The sort parameters of `sentence` when it is an axiom whose pattern is [`Erratum::T100`]'s
/// (see [`matching`]): the form, with the axiom's sort parameters left to the caller.
fn unit_no_confusion_pattern<'s>(
    declarations: &Declarations<'_>,
    sentence: &'s Sentence,
) -> Option<&'s [String]> {
    let Sentence::Axiom {
        parameters,
        pattern,
        ..
    } = sentence
    else {
        return None;
    };
    unit_no_confusion_form(declarations, pattern).then_some(parameters.as_slice())
}

/// Whether `pattern` is the pattern of [`Erratum::T100`]'s form.
fn unit_no_confusion_form(declarations: &Declarations<'_>, pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Not { sort, argument } => {
            let Some((left, right)) = binary_and(argument, sort) else {
                return false;
            };
            let (Some((c, xs)), Some((d, ys))) =
                (applied_to_variables(left), applied_to_variables(right))
            else {
                return false;
            };
            pairwise_different(xs.iter().chain(&ys).copied())
                && (carries_unit(declarations, c) || carries_unit(declarations, d))
        }
        Pattern::Implies { sort, left, right } => {
            let Some((first, second)) = binary_and(left, sort) else {
                return false;
            };
            let (Some((c, xs)), Some((c_again, ys))) =
                (applied_to_variables(first), applied_to_variables(second))
            else {
                return false;
            };
            let Pattern::Application {
                symbol: c_result,
                arguments,
            } = right.as_ref()
            else {
                return false;
            };
            c == c_again
                && c == c_result
                && xs.len() == ys.len()
                && arguments.len() == xs.len()
                && arguments
                    .iter()
                    .zip(xs.iter().zip(&ys))
                    .all(|(argument, (x, y))| {
                        binary_and(argument, &x.sort).is_some_and(|(inner_x, inner_y)| {
                            matches!(inner_x, Pattern::Variable(v) if v == *x)
                                && matches!(inner_y, Pattern::Variable(v) if v == *y)
                        })
                    })
                && pairwise_different(xs.iter().chain(&ys).copied())
                && carries_unit(declarations, c)
        }
        _ => false,
    }
}

/// The two operands of `pattern` when it is `\and{sort}(left, right)` with exactly two operands.
fn binary_and<'a>(pattern: &'a Pattern, sort: &Sort) -> Option<(&'a Pattern, &'a Pattern)> {
    match pattern {
        Pattern::And {
            sort: and_sort,
            arguments,
        } if and_sort == sort => match arguments.as_slice() {
            [left, right] => Some((left, right)),
            _ => None,
        },
        _ => None,
    }
}

/// The symbol and the element variables of `pattern` when it is a symbol applied with no sort
/// arguments to element variables only.
fn applied_to_variables(pattern: &Pattern) -> Option<(&Symbol, Vec<&Variable>)> {
    let Pattern::Application { symbol, arguments } = pattern else {
        return None;
    };
    if !symbol.sort_parameters.is_empty() {
        return None;
    }
    let variables = arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => Some(variable),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((symbol, variables))
}

/// Whether no two of `variables` are one variable. Two occurrences are one variable exactly where
/// they have one name and one sort (kk:t750-element-variable [ruling] (1); kk:t418-variable-binding
/// (3): `X:A` and `X:B`, no binder around them, are two variables). The form is matched up to the
/// renaming of its variables (t100 [ruling.kore] (4)), and a renaming may send `X:A` and `X:B` to
/// two different names, so a name written at two sorts is two of the form's pairwise different
/// variables. Until LATENTERR (DEEPREVIEW K183) the test was by name alone, and such a sentence
/// stayed in the theory where (4) leaves it out.
fn pairwise_different<'a>(variables: impl Iterator<Item = &'a Variable>) -> bool {
    let mut seen: Vec<&Variable> = Vec::new();
    variables.into_iter().all(|variable| {
        let new = !seen
            .iter()
            .any(|other| other.name == variable.name && other.sort == variable.sort);
        seen.push(variable);
        new
    })
}

/// Whether `symbol`'s one declaration, without sort parameters, carries `unit{}(e())` with `e`
/// a symbol applied to no argument, at a declaration of no shape kk:t100-ctor-unit
/// [ruling.kore] (2) (i) places ([`UnitShape::Void`]).
///
/// (4)'s condition is the attribute's form, "for any e". The errata's stated ground is the
/// unit law, though ((4): "It states the unit law ([ruling]), with which each is false in every
/// model of the K text"): at a (2) (i) shape no form of the law is a well-sorted sentence, the
/// attribute states nothing, and the no-confusion axioms kompile writes contradict nothing, so
/// they stand as the facts they state (k-rust-a8's ruling of 2026-12-11, BOUNDALIAS2: t100 (4)'s
/// errata apply only at (2)'s form and (2) (ii) shapes). The shape is told by (i)'s heading, no
/// form of the law a well-sorted sentence, as kore.k's `t100-unit-shape-no-form` tells it
/// ([`unit_shape`]). An `e` declared
/// nowhere is a (2) (i) shape too (k-rust-a8's ruling of 2026-12-11 on BOUNDALIAS2, narrowing
/// K005 of BOUNDALIAS): no sentence applies an undeclared symbol, so no form of the law can be
/// written, and such a unit marks nothing at (4).
fn carries_unit(declarations: &Declarations<'_>, symbol: &Symbol) -> bool {
    let Some((declared, _, attributes)) = declarations.sole(&symbol.name) else {
        return false;
    };
    declared.sort_parameters.is_empty()
        && unit_shape(declarations, &symbol.name) != Some(UnitShape::Void)
        && attributes.0.iter().any(|attribute| match attribute {
        Pattern::Application {
            symbol: key,
            arguments,
        } if key.name == "unit" => matches!(
            arguments.as_slice(),
            [Pattern::Application { arguments: unit_arguments, .. }] if unit_arguments.is_empty()
        ),
        _ => false,
    })
}
