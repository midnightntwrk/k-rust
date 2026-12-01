//! The sentences of a text's own that could leave the text no model and that krust does not
//! decide: a whole-text question (k-rust-a8's rule of 2026-12-02, lane NMREFUSE).
//!
//! A theory with no model has no final configuration in any model (kk:t340-hook-eq-values
//! [ruling] (6)), so finals computed from a text one of whose sentences may deny it every model
//! are supported by nothing unless that sentence is decided. A sentence is decided where krust
//! shows it true of every model it runs in, or reads the absence of a model from it (the answer
//! is then `nomodel`). Where neither holds, a run's finals are unsound and the answer is a
//! refusal naming the sentence ([`UndecidedForm::ticket`]), whatever the run applies: the
//! sentence bears on every model, not only on the steps that reach its symbols.
//!
//! [`undecided_sentences`] finds the sentences of three forms krust does not decide; each form
//! is split by what krust reads, so that the forms refused ([`UndecidedForm::refuses`]) are a
//! choice among measured ones, not a rewrite of the detector.
//!
//! - **A hook's own sentence** (kk:t340-hook-eq-values, kk:t237-hook-eq-owed (4),
//!   kk:t193-hook-eq-user (3)). The evaluator computes an application of an evaluated hook by its
//!   builtin before any equation (`builtin::evaluated`), so an executable equation at a hooked
//!   symbol is an axiom about the builtin's values, which the run never consults. krust decides it
//!   true only where the critical-pair check pairs it with the hook's written meaning and every
//!   pair joins or is refuted (`confluence/hooks.rs`: truth and coverage of the meaning), so the
//!   equation agrees with the builtin wherever the builtin gives a value. A pair not shown to join
//!   ([`UndecidedForm::HookNotJoined`]) or a hook with no written meaning
//!   ([`UndecidedForm::HookUnmodelled`]) leaves it undecided: false of the hook at some argument,
//!   it states two values of one application, and the text has no model. A simplification or
//!   ceil equation at a hooked symbol is paired by no check ([`UndecidedForm::HookNeverPaired`]).
//! - **A collection law of the text's own** (kk:t34-collection-values [ruling.kore] (2)(b)). An
//!   equation carrying `assoc{}()`, `comm{}()`, `idem{}()` or `unit{}()` is not read by the load
//!   (`rule::algebraic_axiom_roots`): at a LIST, SET or MAP concatenation the laws the hook gives
//!   hold whatever it states, so it is decided exactly where it is one of (2)(b)'s sentences, each
//!   true of the hook: the left and right unit sentences, associativity, and commutativity of SET
//!   and MAP, each with its variables at the places the law names. Any other such sentence at a
//!   concatenation ([`UndecidedForm::CollectionLaw`]) is a sentence about the hook's values krust
//!   does not read; one at another hooked symbol is [`UndecidedForm::HookAlgebraic`]. A sentence
//!   an erratum's ruling leaves out of the theory (`kore::errata`) is decided by that ruling, and
//!   so is kk:t35-set-concat-overlap's idempotency sentence at any SET concatenation the laws
//!   recognise, a cell collection's among them: the law is keyed on the hook, not on who wrote
//!   it (k-rust-a8's ruling (2) of 2026-12-02).
//! - **A no-junk sentence that counts** (kk:t192-sort-no-constructor (3)). `\or{D}(g1, .., gn,
//!   \bottom{D}())` carrying `constructor{}()` states that every element of `D` is a generator's.
//!   A symbol `c` at `D` that is neither a generator nor a function (nor hooked) then denotes a
//!   generator's element; written apart from every generator, it denotes none, and the text has
//!   no model. krust computes no such count. The narrow form names a symbol written apart from
//!   each generator ([`UndecidedForm::NoJunkApart`]); the broad one any such symbol
//!   ([`UndecidedForm::NoJunkUnlisted`]).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use k_rust_backend::confluence::{CheckScope, UnjoinedReason};
use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::rule::ClassifiedAxiom;
use k_rust_backend::term::TermKind;
use k_rust_kore::kore::ast::{Attributes, Definition, Module, Pattern, Sentence, Sort};
use k_rust_kore::kore::canonical::CollectionLaws;
use k_rust_kore::kore::errata;
use k_rust_kore::kore::printer::Printer;

/// What a sentence krust does not decide is, by what krust reads of it (module documentation).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum UndecidedForm {
    /// An executable equation at an evaluated hook, one of whose pairs with the hook's written
    /// meaning is not shown to join.
    HookNotJoined,
    /// [`Self::HookNotJoined`] at an equation ranked below another equation of its symbol (a
    /// greater priority number): its sentence holds only where no equation of a smaller number
    /// applies (kk:t12-eq-priority-owise [ruling.kore]), which the hook pairs do not read, so the
    /// unjoined pair may show only the written form false, as at c1994.
    HookNotJoinedRanked,
    /// An executable equation at an evaluated hook with no written meaning in the text.
    HookUnmodelled,
    /// A simplification or ceil equation at a hooked symbol: paired by no check.
    HookNeverPaired,
    /// An algebraic sentence at a LIST, SET or MAP concatenation that is none of
    /// kk:t34-collection-values [ruling.kore] (2)(b)'s sentences.
    CollectionLaw,
    /// `concat(A, A) = A` at a commutative concatenation (a MAP's) that is not the idempotency
    /// sentence of a SET concatenation, which the hook decides (k-rust-a8's ruling (2) of
    /// 2026-12-02, [`algebraic_sentences`]): false of a nilpotent hook where `A` is not empty
    /// (kk:t35-set-concat-overlap (4): K's text gives `_Map_` no `idem`).
    CollectionIdempotence,
    /// An algebraic sentence at a hooked symbol that is no collection concatenation.
    HookAlgebraic,
    /// A no-junk sentence at a sort with a symbol, no generator and no function, written apart
    /// from every generator.
    NoJunkApart,
    /// A no-junk sentence at a sort with a symbol that is no generator and no function.
    NoJunkUnlisted,
}

impl UndecidedForm {
    /// Whether a run refuses where it finds a sentence of this form: the forms of the seven
    /// controls a8's rule names (hook own sentences the check does not show true, collection
    /// sentences of no law's form, a no-junk sentence beside a symbol written apart from its
    /// generators). The others are found and measured, not refused (a8 decides their
    /// application from the table).
    #[must_use]
    pub const fn refuses(self) -> bool {
        match self {
            Self::HookNotJoined
            | Self::HookUnmodelled
            | Self::CollectionLaw
            | Self::NoJunkApart => true,
            Self::HookNotJoinedRanked
            | Self::HookNeverPaired
            | Self::CollectionIdempotence
            | Self::HookAlgebraic
            | Self::NoJunkUnlisted => false,
        }
    }

    /// The ticket a refusal for a sentence of this form names (`direct_answer::tickets`).
    #[must_use]
    pub const fn ticket(self) -> &'static str {
        match self {
            Self::HookNotJoined
            | Self::HookNotJoinedRanked
            | Self::HookUnmodelled
            | Self::HookNeverPaired => crate::direct_answer::tickets::HOOK_SENTENCE,
            Self::CollectionLaw | Self::CollectionIdempotence | Self::HookAlgebraic => {
                crate::direct_answer::tickets::COLLECTION_SENTENCE
            }
            Self::NoJunkApart | Self::NoJunkUnlisted => crate::direct_answer::tickets::NOJUNK_COUNT,
        }
    }

    /// The form's name in a cause or a table.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::HookNotJoined => "hook-not-joined",
            Self::HookNotJoinedRanked => "hook-not-joined-ranked",
            Self::HookUnmodelled => "hook-unmodelled",
            Self::HookNeverPaired => "hook-never-paired",
            Self::CollectionLaw => "collection-law",
            Self::CollectionIdempotence => "collection-idempotence",
            Self::HookAlgebraic => "hook-algebraic",
            Self::NoJunkApart => "nojunk-apart",
            Self::NoJunkUnlisted => "nojunk-unlisted",
        }
    }
}

/// A sentence of the text's own krust does not decide: its form and what it is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndecidedSentence {
    pub form: UndecidedForm,
    pub sentence: String,
}

impl fmt::Display for UndecidedSentence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{} ({})", self.sentence, self.form.name())
    }
}

/// Every sentence of the theory of `module` in `definition`, as `loaded` reads it, that could
/// leave the text no model and that krust does not decide (module documentation), in form
/// order.
#[must_use]
pub fn undecided_sentences(
    definition: &Definition,
    module: &str,
    loaded: &BackendDefinition,
) -> Vec<UndecidedSentence> {
    let modules = closure(definition, module);
    let declarations = declarations(&modules);
    let mut found = hook_sentences(loaded, &declarations);
    found.extend(algebraic_sentences(definition, &modules, &declarations));
    found.extend(no_junk_sentences(&modules, &declarations));
    found.sort_by(|left, right| (left.form, &left.sentence).cmp(&(right.form, &right.sentence)));
    found.dedup();
    found
}

/// The modules of the theory of `module`: it and every module it imports, transitively.
fn closure<'a>(definition: &'a Definition, module: &str) -> Vec<&'a Module> {
    let by_name: BTreeMap<&str, &Module> = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let mut reached = BTreeSet::new();
    let mut pending = vec![module];
    let mut found = Vec::new();
    while let Some(name) = pending.pop() {
        let Some(&module) = by_name.get(name) else {
            continue;
        };
        if !reached.insert(name) {
            continue;
        }
        found.push(module);
        pending.extend(
            module
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::Import { module, .. } => Some(module.as_str()),
                    _ => None,
                }),
        );
    }
    found
}

/// A symbol's written declaration, as the forms read it.
struct Declared<'a> {
    hooked: bool,
    parametric: bool,
    result_sort: &'a Sort,
    attributes: &'a Attributes,
}

fn declarations<'a>(modules: &[&'a Module]) -> BTreeMap<&'a str, Declared<'a>> {
    modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked,
                symbol,
                result_sort,
                attributes,
                ..
            } => Some((
                symbol.name.as_str(),
                Declared {
                    hooked: *hooked
                        || attributes.0.iter().any(|attribute| {
                            matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "hook")
                        }),
                    parametric: !symbol.sort_parameters.is_empty(),
                    result_sort,
                    attributes,
                },
            )),
            _ => None,
        })
        .collect()
}

fn has_attribute(attributes: &Attributes, key: &str) -> bool {
    attributes.0.iter().any(
        |attribute| matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == key),
    )
}

/// The hook form: executable equations at evaluated hooks that the critical-pair check, over
/// every candidate pair, does not show to agree with the hook's written meaning, and the
/// simplification and ceil equations at hooked symbols, which no check pairs.
fn hook_sentences(
    loaded: &BackendDefinition,
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> Vec<UndecidedSentence> {
    let mut found = Vec::new();
    // The least priority number among the function equations of each symbol.
    let mut least_number = BTreeMap::<&str, u64>::new();
    for axiom in loaded.classified_axioms() {
        if let ClassifiedAxiom::Function {
            lhs, attributes, ..
        } = axiom
            && let Some(symbol) = root_symbol(lhs)
        {
            let least = least_number.entry(symbol).or_insert(attributes.priority);
            *least = (*least).min(attributes.priority);
        }
    }
    let claims = loaded.value_claims_in_scope(CheckScope::All);
    for pair in claims.unjoined() {
        let symbol = match pair.first.lhs.kind() {
            TermKind::Application { symbol, .. } => symbol.name.to_string(),
            _ => "?".to_owned(),
        };
        let ranked = least_number
            .get(symbol.as_str())
            .is_some_and(|least| *least < pair.first.attributes.priority);
        let form = if pair.hook.is_some() && ranked {
            UndecidedForm::HookNotJoinedRanked
        } else if pair.hook.is_some() {
            UndecidedForm::HookNotJoined
        } else if matches!(pair.reason, UnjoinedReason::UnmodelledHook(_)) {
            UndecidedForm::HookUnmodelled
        } else {
            continue;
        };
        let hook = match &pair.reason {
            UnjoinedReason::UnmodelledHook(hook) => hook.to_string(),
            _ => pair
                .hook
                .as_ref()
                .map(ToString::to_string)
                .unwrap_or_default(),
        };
        found.push(UndecidedSentence {
            form,
            sentence: format!(
                "the equation {} at {symbol}, hooked {hook}",
                pair.first.attributes.unique_id
            ),
        });
    }
    for axiom in loaded.classified_axioms() {
        let (lhs, attributes, kind) = match axiom {
            ClassifiedAxiom::Simplification {
                lhs, attributes, ..
            } => (lhs, attributes, "simplification"),
            ClassifiedAxiom::Ceil {
                lhs, attributes, ..
            } => (lhs, attributes, "ceil"),
            ClassifiedAxiom::Rewrite { .. } | ClassifiedAxiom::Function { .. } => continue,
        };
        let Some(symbol) = root_symbol(lhs) else {
            continue;
        };
        if declarations
            .get(symbol)
            .is_some_and(|declared| declared.hooked)
        {
            found.push(UndecidedSentence {
                form: UndecidedForm::HookNeverPaired,
                sentence: format!(
                    "the {kind} equation {} at the hooked symbol {symbol}",
                    attributes.unique_id
                ),
            });
        }
    }
    found
}

/// The symbol a pattern applies at its root, under the `\and` with `\top` and the `\equals`
/// a written left side may carry.
fn root_symbol(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
        Pattern::And { arguments, .. } => arguments.iter().find_map(root_symbol),
        _ => None,
    }
}

/// The collection form: the equations carrying an algebraic attribute, which the load does not
/// read, rooted at a hooked symbol, that are none of kk:t34-collection-values [ruling.kore]
/// (2)(b)'s sentences and that no erratum's ruling leaves out.
fn algebraic_sentences(
    definition: &Definition,
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> Vec<UndecidedSentence> {
    let laws = CollectionLaws::of(definition);
    let errata_declarations = errata::Declarations::indexed(definition);
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if !["assoc", "comm", "idem", "unit"]
                .iter()
                .any(|key| has_attribute(attributes, key))
            {
                continue;
            }
            let Pattern::Equals { left, right, .. } = pattern.as_ref() else {
                continue;
            };
            let roots: Vec<&str> = [left.as_ref(), right.as_ref()]
                .into_iter()
                .filter_map(|side| match side {
                    Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
                    _ => None,
                })
                .collect();
            let hooked = roots.iter().copied().find(|root| {
                declarations
                    .get(root)
                    .is_some_and(|declared| declared.hooked)
            });
            let Some(root) = hooked else {
                continue;
            };
            if errata::matching_in(&errata_declarations, sentence).is_some() {
                continue;
            }
            let form = match laws.concatenation_commutes(root) {
                Some(commutes) => {
                    if is_collection_law(&laws, root, commutes, left, right)
                        || is_collection_law(&laws, root, commutes, right, left)
                    {
                        continue;
                    }
                    // Idempotency at a SET concatenation, keyed on its hook (k-rust-a8's ruling
                    // (2) of 2026-12-02): the sentence of kk:t35-set-concat-overlap's form is
                    // SET's own law whoever wrote it, decided by t35's ruling at a cell Set
                    // collection as at the library's. Under kk:t207-hook-result-sort (5)'s
                    // reading dedup it holds; under nilpotence it is t35's erratum.
                    if errata::set_concatenation_idempotency(&errata_declarations, sentence)
                        .is_some()
                    {
                        continue;
                    }
                    if commutes && is_idempotence(root, left, right) {
                        UndecidedForm::CollectionIdempotence
                    } else {
                        UndecidedForm::CollectionLaw
                    }
                }
                None => UndecidedForm::HookAlgebraic,
            };
            found.push(UndecidedSentence {
                form,
                sentence: format!(
                    "the axiom {} of the module {}",
                    Printer::compact().print_pattern(pattern),
                    module.name
                ),
            });
        }
    }
    found
}

/// Whether `left = right` is `concat(A, A) = A`, in either orientation, `A` one element variable.
fn is_idempotence(concat: &str, left: &Pattern, right: &Pattern) -> bool {
    let one = |application: &Pattern, variable: &Pattern| {
        let Pattern::Variable(variable) = variable else {
            return false;
        };
        matches!(application, Pattern::Application { symbol, arguments }
            if symbol.name == concat
                && matches!(arguments.as_slice(), [Pattern::Variable(a), Pattern::Variable(b)]
                    if a == variable && b == variable))
    };
    one(left, right) || one(right, left)
}

/// Whether `left = right` is one of kk:t34-collection-values [ruling.kore] (2)(b)'s sentences at
/// the concatenation `concat`: `concat(u, A) = A`, `concat(A, u) = A` with `u` a unit of its
/// sort, `concat(concat(A, B), C) = concat(A, concat(B, C))`, and, where it commutes,
/// `concat(A, B) = concat(B, A)`, with `A`, `B` and `C` distinct element variables, each at
/// the place the law names.
fn is_collection_law(
    laws: &CollectionLaws,
    concat: &str,
    commutes: bool,
    left: &Pattern,
    right: &Pattern,
) -> bool {
    let operands = |pattern: &'_ Pattern| -> Option<(Pattern, Pattern)> {
        match pattern {
            Pattern::Application { symbol, arguments }
                if symbol.name == concat && symbol.sort_parameters.is_empty() =>
            {
                match arguments.as_slice() {
                    [first, second] => Some((first.clone(), second.clone())),
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let variable = |pattern: &Pattern| match pattern {
        Pattern::Variable(variable)
            if variable.kind == k_rust_kore::kore::ast::VariableKind::Element =>
        {
            Some(variable.name.clone())
        }
        _ => None,
    };
    let is_unit = |pattern: &Pattern| {
        matches!(pattern, Pattern::Application { symbol, arguments }
            if arguments.is_empty() && symbol.sort_parameters.is_empty()
                && laws.is_unit_of(concat, &symbol.name))
    };
    let Some((first, second)) = operands(left) else {
        return false;
    };
    // The unit sentences: the other side is the operand that is no unit, a variable.
    if let Some(name) = variable(right) {
        return (is_unit(&first) && variable(&second).as_ref() == Some(&name))
            || (is_unit(&second) && variable(&first).as_ref() == Some(&name));
    }
    let Some((right_first, right_second)) = operands(right) else {
        return false;
    };
    // Commutativity: concat(A, B) = concat(B, A).
    if commutes
        && let (Some(a), Some(b), Some(b2), Some(a2)) = (
            variable(&first),
            variable(&second),
            variable(&right_first),
            variable(&right_second),
        )
        && a != b
        && a == a2
        && b == b2
    {
        return true;
    }
    // Associativity: concat(concat(A, B), C) = concat(A, concat(B, C)).
    let (Some((a, b)), Some(c)) = (operands(&first), variable(&second)) else {
        return false;
    };
    let Some((b2, c2)) = operands(&right_second) else {
        return false;
    };
    let (Some(a), Some(b), Some(a2), Some(b2), Some(c2)) = (
        variable(&a),
        variable(&b),
        variable(&right_first),
        variable(&b2),
        variable(&c2),
    ) else {
        return false;
    };
    a != b && b != c && a != c && a == a2 && b == b2 && c == c2
}

/// The no-junk form: a sentence `\or{D}(g1, .., gn, \bottom{D}())` carrying `constructor{}()`,
/// each `gi` an application under existential binders, beside a symbol declared at `D` without
/// sort parameters that is no generator, not hooked and no function or anywhere symbol.
fn no_junk_sentences(
    modules: &[&Module],
    declarations: &BTreeMap<&str, Declared<'_>>,
) -> Vec<UndecidedSentence> {
    let axioms: Vec<&Pattern> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom { pattern, .. } => Some(pattern.as_ref()),
            _ => None,
        })
        .collect();
    let mut found = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if !has_attribute(attributes, "constructor") {
                continue;
            }
            let Some((sort, generators)) = no_junk(pattern) else {
                continue;
            };
            for (&name, declared) in declarations {
                if declared.result_sort != sort
                    || declared.parametric
                    || declared.hooked
                    || generators.contains(name)
                    || has_attribute(declared.attributes, "function")
                    || has_attribute(declared.attributes, "anywhere")
                {
                    continue;
                }
                let apart = generators.iter().all(|generator| {
                    axioms
                        .iter()
                        .any(|axiom| written_apart(axiom, name, generator))
                });
                found.push(UndecidedSentence {
                    form: if apart {
                        UndecidedForm::NoJunkApart
                    } else {
                        UndecidedForm::NoJunkUnlisted
                    },
                    sentence: format!(
                        "the no-junk axiom {} of the module {}, beside {name}",
                        Printer::compact().print_pattern(pattern),
                        module.name
                    ),
                });
            }
        }
    }
    found
}

/// The sort and the generators' symbols of a no-junk sentence: an `\or` (nested `\or`s at one
/// sort flattened) of at least two operands, at least one `\bottom` and the others applications
/// under existential binders, all at one sort.
fn no_junk(pattern: &Pattern) -> Option<(&Sort, BTreeSet<&str>)> {
    fn operands<'a>(pattern: &'a Pattern, sort: &Sort, output: &mut Vec<&'a Pattern>) {
        match pattern {
            Pattern::Or {
                sort: own,
                arguments,
            } if own == sort => {
                for argument in arguments {
                    operands(argument, sort, output);
                }
            }
            other => output.push(other),
        }
    }
    let Pattern::Or { sort, .. } = pattern else {
        return None;
    };
    let mut flat = Vec::new();
    operands(pattern, sort, &mut flat);
    if flat.len() < 2 {
        return None;
    }
    let mut bottom = false;
    let mut generators = BTreeSet::new();
    for operand in flat {
        let mut body = operand;
        while let Pattern::Exists { body: inner, .. } = body {
            body = inner;
        }
        match body {
            Pattern::Bottom { sort: own } if own == sort => bottom = true,
            Pattern::Application { symbol, .. } => {
                generators.insert(symbol.name.as_str());
            }
            _ => return None,
        }
    }
    (bottom && !generators.is_empty()).then_some((sort, generators))
}

/// Whether `axiom` is `\not(\and(x, y))` with `x` and `y` applications of `one` and `other`, in
/// either order: the two have no element in common.
fn written_apart(axiom: &Pattern, one: &str, other: &str) -> bool {
    let Pattern::Not { argument, .. } = axiom else {
        return false;
    };
    let Pattern::And { arguments, .. } = argument.as_ref() else {
        return false;
    };
    let heads: Vec<&str> = arguments
        .iter()
        .filter_map(|argument| match argument {
            Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
            _ => None,
        })
        .collect();
    heads.len() == 2
        && ((heads[0] == one && heads[1] == other) || (heads[0] == other && heads[1] == one))
}
