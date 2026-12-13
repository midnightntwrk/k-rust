//! Grammar mutation sites and forms (PJ-34): the sentences that say which text parses to which
//! term, as mutation sites, and the edits generated at them.
//!
//! A grammar is what a K definition's syntax sentences say about text: its productions (a token
//! definition among them, a production with `token` whose one item is a regex terminal), its
//! lexical declarations (`syntax lexical Name = r"..."`, the named regex fragments a token regex
//! refers to as `{Name}`), and its priority and associativity declarations (`>` between the
//! groups of a `syntax` block, `syntax priority`, `[left]`, `syntax left`), which the parser reads
//! as separate sentences (k-rust `compute_priorities`, `compute_associativities`), never from a
//! production's attributes. A follow restriction (a token that a given text may not follow or
//! precede) has no place in k-rust's definitions (`docs/compatibility.md`, "Token precede and
//! follow restrictions"; `ProductionItem::RegexTerminal` holds only its regex), so no form edits
//! one; `tests/all/grammar.rs` pins that passage, and fails when k-rust gains one.
//!
//! Every form is an ordinary [`Edit`] of one authored grammar sentence, the site, so a grammar
//! mutant is applied, pinned, encoded and has its claims withdrawn as any mutant is. A site's
//! [`TermRef`] names the sentence and a path that is not a term path: it names the variant of the
//! form at that sentence (the item a terminal form edits, the regex node and the choice a regex
//! form makes, the group boundary a priority form moves, the associativity a form sets). It
//! identifies the origin within one baseline and form; [`crate::Baseline::term`] does not
//! resolve it.
//!
//! [`generate_grammar`] enumerates every variant of a form at every authored grammar sentence its
//! selector admits, so a generation it gives within its cap is complete. Each candidate is
//! admitted by [`crate::Mutant::program_parser`]: a generated grammar mutant gives a program parser
//! for the syntax module, or its origin is rejected with k-rust's reason
//! ([`crate::PatchFailureKind::NoProgramParser`]). Whether a mutant accepts more programs or fewer
//! is a fact of each program that tells it apart, never of the form: a form's name says how it
//! edits, not what it does to the language.
//!
//! A form's [`GrammarEffect`] says what it does to the texts of its site alone (adds some, removes
//! some, or changes the filter on parse trees), which decides the default set
//! ([`GrammarForm::DEFAULT`], [`generate_default_grammar`]): the widening forms, since valid
//! cases are forced by rule and syntax coverage and malformed cases by nothing, and token-level
//! narrowing, which removes lexical edges no coverage forces a case to hold.

use crate::{
    Baseline, CandidateFailure, CandidateGeneration, Edit, InsertPosition, Patch, PatchOrigin,
    Selection, SentenceRef, TermRef,
};
use k_rust::definition::{
    Associativity, AttributeKey, Attributes, ProductionItem, Regex, RegexBody, Sentence,
    parse_regex, production_identity,
};
use k_rust::kast::{Label, ProductionIdentity, Sort, Term};
use k_rust::names::BuiltinSort;
use std::collections::{BTreeMap, BTreeSet};

/// How a grammar form edits its site.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum GrammarForm {
    /// A production's terminal (a literal) is removed: the symbol keeps its label, sort,
    /// nonterminals and attributes, and its text loses that literal. Not generated where the
    /// production has a `format`, which names items by position, or where the production would
    /// be left with no item or with one nonterminal alone.
    DropTerminal,
    /// A production's terminal is replaced by another literal: each terminal text of another
    /// authored grammar production of the same sort, in text order.
    ChangeTerminal,
    /// An alternative is added: a copy of the production with one terminal removed, inserted
    /// after it as a macro of the production (a fresh label with `macro`, and one rule rewriting
    /// the copy's application to the production's with the same arguments), so that the text
    /// without that literal also parses, to the production's own construct once macros are
    /// expanded. Not generated at a production with a sort parameter (its macro rule would need
    /// the parametric instance of each application), or where the copy would be left with one
    /// nonterminal alone.
    AlternativeWithoutTerminal,
    /// The production is deleted. Not generated where a term of the definition applies it (a
    /// rule built with it): the mutant would keep an application of a production it does not
    /// declare, which compilation refuses, so it is no grammar mutant.
    DeleteProduction,
    /// A token or lexical regex is loosened at one node: a node made optional, `R+` to `R*`,
    /// a lower bound to 0, an upper bound dropped, a character or class to any character. No
    /// variant makes a regex that did not match the empty text match it.
    LoosenRegex,
    /// A token or lexical regex is narrowed at one node: `R*` to `R+`, `R?` to `R`, a union to
    /// one side, an unbounded repeat to its lower bound, a class member dropped.
    NarrowRegex,
    /// A token regex's line anchor (`^` or `$`) is dropped: the token no longer has to start or
    /// end a line.
    DropAnchor,
    /// Two adjacent groups of a priority declaration become one (one `>` is dropped).
    MergePriorityGroups,
    /// Two adjacent groups of a priority declaration are swapped.
    SwapPriorityGroups,
    /// An associativity declaration declares each other associativity (`left`, `right`,
    /// `non-assoc`).
    ChangeAssociativity,
    /// A priority or associativity declaration is deleted.
    DeleteRelation,
}

impl GrammarForm {
    /// Every form, in declaration order.
    ///
    /// No form inserts a production's copy at another sort (PJ-35): its text would parse to a
    /// fresh constructor no rule reads, which every later layer rejects (the specification at
    /// the language level, README.md D2), and no macro can give it an existing meaning, since a
    /// term of the other sort that is the production's application exists only where the
    /// production's sort is below it, and there the text already parses through the subsort.
    pub const ALL: [Self; 11] = [
        Self::DropTerminal,
        Self::ChangeTerminal,
        Self::AlternativeWithoutTerminal,
        Self::DeleteProduction,
        Self::LoosenRegex,
        Self::NarrowRegex,
        Self::DropAnchor,
        Self::MergePriorityGroups,
        Self::SwapPriorityGroups,
        Self::ChangeAssociativity,
        Self::DeleteRelation,
    ];

    /// The default set (PJ-34): the forms whose [`GrammarEffect`] is a widening or a token-level
    /// narrowing, in [`Self::ALL`] order. Valid cases are forced by rule and syntax coverage and
    /// malformed cases by nothing, so the forms that add texts are the default; a token-level
    /// narrowing removes texts no covering case need hold (a token's edge), so it is kept. A
    /// production-level narrowing and a moved literal are off, since closed syntax coverage
    /// kills production-level narrowing (the ticket's judgement), and so is a disambiguation
    /// edit, whose witnesses include valid cases ([`GrammarEffect`]). An off form is generated
    /// by name with [`generate_grammar`].
    pub const DEFAULT: [Self; 4] = [
        Self::AlternativeWithoutTerminal,
        Self::LoosenRegex,
        Self::NarrowRegex,
        Self::DropAnchor,
    ];

    /// Whether `sentence` is of the kind the form's variants are generated at, whatever variants
    /// it has there: a labelled production that is no cell or bracket production for the
    /// production forms, a token definition or a lexical declaration for the regex forms, a
    /// priority declaration for the group forms, an associativity declaration for
    /// [`Self::ChangeAssociativity`], either for [`Self::DeleteRelation`]. Which such sentences
    /// are sites is [`grammar_variants`]'s: the authored ones ([`Baseline::authored_sentences`]).
    #[must_use]
    pub fn site_kind(self, sentence: &Sentence) -> bool {
        match self {
            Self::DropTerminal
            | Self::ChangeTerminal
            | Self::AlternativeWithoutTerminal
            | Self::DeleteProduction => production_site(sentence),
            Self::LoosenRegex | Self::NarrowRegex | Self::DropAnchor => {
                regex_token(sentence) || matches!(sentence, Sentence::SyntaxLexical { .. })
            }
            Self::MergePriorityGroups | Self::SwapPriorityGroups => {
                matches!(sentence, Sentence::SyntaxPriority { .. })
            }
            Self::ChangeAssociativity => matches!(sentence, Sentence::SyntaxAssociativity { .. }),
            Self::DeleteRelation => matches!(
                sentence,
                Sentence::SyntaxPriority { .. } | Sentence::SyntaxAssociativity { .. }
            ),
        }
    }

    /// What the form does to the texts its site accepts ([`GrammarEffect`]).
    #[must_use]
    pub const fn effect(self) -> GrammarEffect {
        match self {
            Self::AlternativeWithoutTerminal | Self::LoosenRegex | Self::DropAnchor => {
                GrammarEffect::Widening
            }
            Self::NarrowRegex => GrammarEffect::TokenNarrowing,
            Self::DeleteProduction => GrammarEffect::ProductionNarrowing,
            Self::DropTerminal | Self::ChangeTerminal => GrammarEffect::LiteralMove,
            Self::MergePriorityGroups
            | Self::SwapPriorityGroups
            | Self::ChangeAssociativity
            | Self::DeleteRelation => GrammarEffect::Disambiguation,
        }
    }

    /// The form's name, the operator name of its candidates.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::DropTerminal => "drop-terminal",
            Self::ChangeTerminal => "change-terminal",
            Self::AlternativeWithoutTerminal => "alternative-without-terminal",
            Self::DeleteProduction => "delete-production",
            Self::LoosenRegex => "loosen-regex",
            Self::NarrowRegex => "narrow-regex",
            Self::DropAnchor => "drop-anchor",
            Self::MergePriorityGroups => "merge-priority-groups",
            Self::SwapPriorityGroups => "swap-priority-groups",
            Self::ChangeAssociativity => "change-associativity",
            Self::DeleteRelation => "delete-relation",
        }
    }
}

/// What a form does to the texts its site, the one sentence it edits, accepts. It is a fact of the
/// site alone, never of a program or a kill: a program's parse can go the other way (an added
/// alternative can make a text ambiguous, which rejects it), and a kill's direction is read from
/// its witness (kink-flow `reparse`). It decides the default set ([`GrammarForm::DEFAULT`]).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum GrammarEffect {
    /// The site accepts every text it accepted, with its parse tree, and more: an alternative
    /// added (a copy of a production without a literal, inserted beside it as its macro) or a
    /// token loosened (each variant's regex matches a superset of the original's, an
    /// anchor dropped among them). A text only the mutant accepts is told apart by a case the
    /// specification rejects, which no coverage forces. Default.
    Widening,
    /// A token's regex matches a subset of the original's. A case that covers the token holds
    /// some token text, not necessarily one the narrowing removes (`R*` to `R+` removes only the
    /// texts with no `R`), so coverage forces no case that tells it apart: a lexical edge.
    /// Default.
    TokenNarrowing,
    /// A production is gone, and with it its text. A case whose program text writes the
    /// production no longer parses, and closed syntax coverage forces such cases (the ticket's
    /// judgement: a production that only rules build is reached without one). Off.
    ProductionNarrowing,
    /// A production's literal is changed or dropped: the same constructor gets another text.
    /// Its old text is gone, a production-level narrowing that a case writing the production
    /// tells apart before its new text is judged (as for [`Self::ProductionNarrowing`]); its new
    /// text parses. A dropped literal's new text is the one
    /// [`GrammarForm::AlternativeWithoutTerminal`] adds without removing the old. Off.
    LiteralMove,
    /// A priority or associativity declaration is edited: no site's text changes, the filter on
    /// parse trees does. A text the specification filters out can then parse, and a text it
    /// reads one way can become ambiguous, a rejection, in one edit, so valid cases parsed apart
    /// or made ambiguous tell it apart as well as malformed ones. Off.
    Disambiguation,
}

/// One conjunctive clause restricting the grammar sentences a form is generated at. A clause
/// that does not apply to a sentence's kind excludes it (a `Sort` clause excludes every
/// priority, associativity and lexical declaration).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GrammarSelector {
    /// The sentence is declared in this module.
    Module(String),
    /// The production's result sort is this sort.
    Sort(Sort),
    /// The production has this label, or the priority or associativity declaration names it.
    Label(String),
}

/// Every variant of `form` at every authored grammar sentence `selector` admits, as
/// (origin site, patch) pairs in site order.
///
/// # Panics
///
/// Never: every form builds at least one edit per variant.
#[must_use]
pub fn grammar_variants(
    baseline: &Baseline,
    form: GrammarForm,
    selector: &[GrammarSelector],
) -> Vec<(TermRef, Patch)> {
    let labels = production_labels(baseline);
    let applied = if form == GrammarForm::DeleteProduction {
        applied_productions(baseline)
    } else {
        BTreeSet::new()
    };
    let mut variants = Vec::new();
    for (at, sentence) in baseline.authored_sentences() {
        if !selector.iter().all(|clause| admits(clause, &at, sentence)) {
            continue;
        }
        if form == GrammarForm::DeleteProduction
            && production_identity(sentence).is_some_and(|identity| applied.contains(&identity))
        {
            continue;
        }
        for (path, edits) in edits_at(baseline, &labels, form, &at, sentence) {
            let patch = Patch::new(edits).expect("a form builds at least one edit");
            variants.push((TermRef::new(at.clone(), path), patch));
        }
    }
    variants.sort_by(|left, right| left.0.cmp(&right.0));
    variants
}

/// Generates `form` over `baseline` (see the module documentation): at most `cap` origins, in
/// site order, each folded and applied, and admitted only when its mutant gives a program parser
/// for `syntax_module`. The generation is complete when no origin was cut by the cap.
///
/// # Errors
///
/// Those of [`Selection::fold_admitting`]: every edit targets its origin's sentence, so none.
///
/// # Panics
///
/// Never: each origin's patch is the one enumerated for it.
pub fn generate_grammar<'b>(
    baseline: &'b Baseline,
    form: GrammarForm,
    selector: &[GrammarSelector],
    syntax_module: &str,
    cap: usize,
) -> Result<CandidateGeneration<'b>, CandidateFailure> {
    let mut variants = grammar_variants(baseline, form, selector);
    let complete = variants.len() <= cap;
    variants.truncate(cap);
    let patches = variants
        .iter()
        .map(|(at, patch)| (at.clone(), patch.clone()))
        .collect::<BTreeMap<_, _>>();
    let origins = variants
        .into_iter()
        .map(|(at, _)| PatchOrigin {
            site_tuple: vec![at],
            discovery_tuples: Vec::new(),
        })
        .collect();
    Selection::enumerated(baseline, origins, complete).fold_admitting(
        form.name(),
        |origin| patches[&origin.site_tuple[0]].clone(),
        |mutant| mutant.program_parser(syntax_module),
    )
}

/// The default operator set over `baseline` (PJ-34): one [`generate_grammar`] generation per form
/// of [`GrammarForm::DEFAULT`], in that order, each under `selector` and at most `cap` origins,
/// each candidate admitted when its mutant gives a program parser for `syntax_module`.
///
/// # Errors
///
/// Those of [`generate_grammar`].
pub fn generate_default_grammar<'b>(
    baseline: &'b Baseline,
    selector: &[GrammarSelector],
    syntax_module: &str,
    cap: usize,
) -> Result<Vec<(GrammarForm, CandidateGeneration<'b>)>, CandidateFailure> {
    GrammarForm::DEFAULT
        .into_iter()
        .map(|form| {
            generate_grammar(baseline, form, selector, syntax_module, cap)
                .map(|generation| (form, generation))
        })
        .collect()
}

/// The generation of one supplied grammar patch (a mutation a user wrote, which kink-flow
/// resolved into `patch`): one origin, admitted as [`generate_grammar`] admits a generated one,
/// when its mutant gives a program parser for `syntax_module`. The origin's sites are the
/// sentences the patch replaces or deletes, each sentence an insertion is anchored before or
/// after (the macro copy and its rule of [`GrammarForm::AlternativeWithoutTerminal`], which
/// kink-flow judges as a supplied patch), and, for an
/// insertion at a module's start or end, the first sentence of that module; their paths are
/// empty, since no form's variant names them. Complete: the generation is the one patch it was
/// given.
///
/// # Errors
///
/// Those of [`Selection::fold_admitting`]: every edit targets a site of the origin, so none.
pub fn supplied_grammar<'b>(
    baseline: &'b Baseline,
    operator: &str,
    patch: &Patch,
    syntax_module: &str,
) -> Result<CandidateGeneration<'b>, CandidateFailure> {
    let mut sites = patch.written_sentences();
    for edit in patch.edits() {
        let Edit::InsertSentence { position, .. } = edit else {
            continue;
        };
        match position {
            // An anchored insertion is authorized by its anchor alone (kink-patch's fold).
            InsertPosition::Before(at) | InsertPosition::After(at) => {
                if !sites.contains(at) {
                    sites.push(at.clone());
                }
            }
            InsertPosition::ModuleStart(module) | InsertPosition::ModuleEnd(module) => {
                if !sites.iter().any(|at| at.module == *module) {
                    sites.push(SentenceRef {
                        module: module.clone(),
                        index: 0,
                    });
                }
            }
        }
    }
    let origin = PatchOrigin {
        site_tuple: sites
            .into_iter()
            .map(|at| TermRef::new(at, Vec::new()))
            .collect(),
        discovery_tuples: Vec::new(),
    };
    Selection::enumerated(baseline, vec![origin], true).fold_admitting(
        operator,
        |_| patch.clone(),
        |mutant| mutant.program_parser(syntax_module),
    )
}

fn admits(clause: &GrammarSelector, at: &SentenceRef, sentence: &Sentence) -> bool {
    match (clause, sentence) {
        (GrammarSelector::Module(module), _) => at.module == *module,
        (GrammarSelector::Sort(wanted), Sentence::Production { sort, .. }) => sort == wanted,
        (GrammarSelector::Label(wanted), Sentence::Production { label, .. }) => {
            label.as_ref().is_some_and(|label| label.name == *wanted)
        }
        (GrammarSelector::Label(wanted), Sentence::SyntaxPriority { priorities, .. }) => {
            priorities.iter().flatten().any(|tag| tag == wanted)
        }
        (GrammarSelector::Label(wanted), Sentence::SyntaxAssociativity { tags, .. }) => {
            tags.contains(wanted)
        }
        _ => false,
    }
}

/// Attributes that leave a production out of the production forms: configuration expansion's
/// cell productions, user lists, brackets and tokens (a token is a regex form's site).
const NOT_A_PRODUCTION_SITE: [AttributeKey; 10] = [
    AttributeKey::Cell,
    AttributeKey::CellName,
    AttributeKey::CellFragment,
    AttributeKey::CellOptAbsent,
    AttributeKey::CellSort,
    AttributeKey::CellCollection,
    AttributeKey::Initializer,
    AttributeKey::UserList,
    AttributeKey::Bracket,
    AttributeKey::Token,
];

/// The attributes an inserted copy keeps: those that only choose among parses. Every other
/// attribute says something of the symbol (its claims, hook, overload family, unit, function or
/// strictness) or names it (`symbol`, `klabel`) or its items by position (`format`): the copy is
/// a macro of the production, whose application carries all of them once expanded.
const COPIED_ATTRIBUTES: [AttributeKey; 2] = [AttributeKey::Prefer, AttributeKey::Avoid];

/// A production that the production forms edit: labelled, not a cell, list, bracket or token.
pub(crate) fn production_site(sentence: &Sentence) -> bool {
    matches!(sentence, Sentence::Production { label: Some(_), attributes, .. }
        if !attributes.has_any(&NOT_A_PRODUCTION_SITE))
}

/// Every production identity a term of `baseline` names in its metadata: the productions a rule,
/// claim or context is built with.
fn applied_productions(baseline: &Baseline) -> BTreeSet<ProductionIdentity> {
    // Invariant: every recursive call consumes one child of the finite term tree.
    fn named(term: &Term, applied: &mut BTreeSet<ProductionIdentity>) {
        if let Some(identity) = term.metadata().and_then(|metadata| metadata.production) {
            applied.insert(identity);
        }
        match term.unannotated() {
            Term::Rewrite { left, right } => {
                named(left, applied);
                named(right, applied);
            }
            Term::As { pattern, alias } => {
                named(pattern, applied);
                named(alias, applied);
            }
            Term::Sequence(items)
            | Term::Apply {
                arguments: items, ..
            } => {
                for item in items {
                    named(item, applied);
                }
            }
            _ => {}
        }
    }
    let mut applied = BTreeSet::new();
    for module in &baseline.definition().modules {
        for sentence in &module.local_sentences {
            for (_, term) in sentence.terms() {
                named(term, &mut applied);
            }
        }
    }
    applied
}

fn production_labels(baseline: &Baseline) -> BTreeSet<String> {
    baseline
        .definition()
        .modules
        .iter()
        .flat_map(|module| &module.local_sentences)
        .filter_map(|sentence| match sentence.as_ref() {
            Sentence::Production {
                label: Some(label), ..
            } => Some(label.name.clone()),
            _ => None,
        })
        .collect()
}

/// A label no production of the baseline has: `base`, then `base-2`, `base-3`, and so on (the
/// baseline has finitely many labels, so one is free).
fn fresh_label(labels: &BTreeSet<String>, base: &str) -> String {
    let mut candidate = base.to_owned();
    let mut n = 1;
    while labels.contains(&candidate) {
        n += 1;
        candidate = format!("{base}-{n}");
    }
    candidate
}

fn edits_at(
    baseline: &Baseline,
    labels: &BTreeSet<String>,
    form: GrammarForm,
    at: &SentenceRef,
    sentence: &Sentence,
) -> Vec<(Vec<u32>, Vec<Edit>)> {
    let replace = |replacement: Sentence| {
        vec![Edit::ReplaceSentence {
            at: at.clone(),
            replacement,
        }]
    };
    match (form, sentence) {
        (
            GrammarForm::DropTerminal
            | GrammarForm::ChangeTerminal
            | GrammarForm::AlternativeWithoutTerminal
            | GrammarForm::DeleteProduction,
            _,
        ) if !production_site(sentence) => Vec::new(),
        (GrammarForm::DropTerminal, Sentence::Production { attributes, .. })
            if attributes.has(AttributeKey::Format) =>
        {
            Vec::new()
        }
        (GrammarForm::DropTerminal, Sentence::Production { items, .. }) => terminals_dropped(items)
            .into_iter()
            .map(|(index, items)| (vec![index], replace(with_items(sentence, items))))
            .collect(),
        (GrammarForm::ChangeTerminal, Sentence::Production { sort, items, .. }) => {
            let texts = sort_terminals(baseline, at, sort);
            let mut variants = Vec::new();
            for (index, item) in items.iter().enumerate() {
                let ProductionItem::Terminal(text) = item else {
                    continue;
                };
                let others = texts.iter().filter(|other| *other != text);
                for (choice, other) in others.enumerate() {
                    let mut changed = items.clone();
                    changed[index] = ProductionItem::Terminal(other.clone());
                    variants.push((
                        vec![index_u32(index), index_u32(choice)],
                        replace(with_items(sentence, changed)),
                    ));
                }
            }
            variants
        }
        (
            GrammarForm::AlternativeWithoutTerminal,
            Sentence::Production {
                label: Some(label),
                parameters,
                sort,
                items,
                ..
            },
        ) if parameters.is_empty() && label.parameters.is_empty() && sort.parameters.is_empty() => {
            terminals_dropped(items)
                .into_iter()
                .map(|(index, kept)| {
                    let name = fresh_label(labels, &format!("{}-kink-without-{index}", label.name));
                    let copy = macro_copy(sentence, name, kept);
                    let rule = macro_rule(&copy, sentence);
                    (vec![index], insert_after(at, vec![copy, rule]))
                })
                .collect()
        }
        (GrammarForm::DeleteProduction, _) => {
            vec![(Vec::new(), vec![Edit::DeleteSentence { at: at.clone() }])]
        }
        (GrammarForm::LoosenRegex | GrammarForm::NarrowRegex | GrammarForm::DropAnchor, _) => {
            let Some(regex) = token_regex(sentence) else {
                return Vec::new();
            };
            regex_variants(form, &regex)
                .into_iter()
                .map(|(path, edited)| (path, replace(with_regex(sentence, &edited))))
                .collect()
        }
        (
            GrammarForm::MergePriorityGroups
            | GrammarForm::SwapPriorityGroups
            | GrammarForm::ChangeAssociativity
            | GrammarForm::DeleteRelation,
            _,
        ) => relation_edits(form, at, sentence),
        _ => Vec::new(),
    }
}

/// The variants of a priority or associativity form at `sentence`.
fn relation_edits(
    form: GrammarForm,
    at: &SentenceRef,
    sentence: &Sentence,
) -> Vec<(Vec<u32>, Vec<Edit>)> {
    let replace = |replacement: Sentence| {
        vec![Edit::ReplaceSentence {
            at: at.clone(),
            replacement,
        }]
    };
    match (form, sentence) {
        (GrammarForm::MergePriorityGroups, Sentence::SyntaxPriority { priorities, .. }) => (0
            ..priorities.len().saturating_sub(1))
            .map(|index| {
                let mut merged = priorities.clone();
                let next = merged.remove(index + 1);
                merged[index].extend(next);
                (
                    vec![index_u32(index)],
                    replace(with_priorities(sentence, merged)),
                )
            })
            .collect(),
        (GrammarForm::SwapPriorityGroups, Sentence::SyntaxPriority { priorities, .. }) => (0
            ..priorities.len().saturating_sub(1))
            .map(|index| {
                let mut swapped = priorities.clone();
                swapped.swap(index, index + 1);
                (
                    vec![index_u32(index)],
                    replace(with_priorities(sentence, swapped)),
                )
            })
            .collect(),
        (
            GrammarForm::ChangeAssociativity,
            Sentence::SyntaxAssociativity {
                associativity,
                tags,
                attributes,
            },
        ) => [
            Associativity::Left,
            Associativity::Right,
            Associativity::NonAssoc,
        ]
        .into_iter()
        .enumerate()
        .filter(|(_, other)| other != associativity)
        .map(|(index, other)| {
            (
                vec![index_u32(index)],
                replace(Sentence::SyntaxAssociativity {
                    associativity: other,
                    tags: tags.clone(),
                    attributes: attributes.clone(),
                }),
            )
        })
        .collect(),
        (
            GrammarForm::DeleteRelation,
            Sentence::SyntaxPriority { .. } | Sentence::SyntaxAssociativity { .. },
        ) => vec![(Vec::new(), vec![Edit::DeleteSentence { at: at.clone() }])],
        _ => Vec::new(),
    }
}

fn index_u32(index: usize) -> u32 {
    u32::try_from(index).expect("an item index fits u32")
}

/// `sentences` inserted after `at`, in order.
fn insert_after(at: &SentenceRef, sentences: Vec<Sentence>) -> Vec<Edit> {
    sentences
        .into_iter()
        .enumerate()
        .map(|(ordinal, sentence)| Edit::InsertSentence {
            position: InsertPosition::After(at.clone()),
            ordinal: index_u32(ordinal),
            sentence,
        })
        .collect()
}

/// Each terminal's index with the items left when it is removed, where some item is left and
/// they are not one nonterminal alone (a subsort's shape).
fn terminals_dropped(items: &[ProductionItem]) -> Vec<(u32, Vec<ProductionItem>)> {
    items
        .iter()
        .enumerate()
        .filter(|(_, item)| matches!(item, ProductionItem::Terminal(_)))
        .filter_map(|(index, _)| {
            let mut left = items.to_vec();
            left.remove(index);
            let lone_nonterminal = matches!(left.as_slice(), [ProductionItem::NonTerminal { .. }]);
            (!left.is_empty() && !lone_nonterminal).then(|| (index_u32(index), left))
        })
        .collect()
}

/// The distinct terminal texts of the authored production sites of `sort` other than `at`.
fn sort_terminals(baseline: &Baseline, at: &SentenceRef, sort: &Sort) -> BTreeSet<String> {
    baseline
        .authored_sentences()
        .filter(|(other, sentence)| other != at && production_site(sentence))
        .filter_map(|(_, sentence)| match sentence {
            Sentence::Production {
                sort: other, items, ..
            } if other == sort => Some(items),
            _ => None,
        })
        .flatten()
        .filter_map(|item| match item {
            ProductionItem::Terminal(text) => Some(text.clone()),
            _ => None,
        })
        .collect()
}

fn with_items(sentence: &Sentence, items: Vec<ProductionItem>) -> Sentence {
    let mut sentence = sentence.clone();
    if let Sentence::Production { items: slot, .. } = &mut sentence {
        *slot = items;
    }
    sentence
}

fn with_priorities(sentence: &Sentence, priorities: Vec<Vec<String>>) -> Sentence {
    let mut sentence = sentence.clone();
    if let Sentence::SyntaxPriority {
        priorities: slot, ..
    } = &mut sentence
    {
        *slot = priorities;
    }
    sentence
}

/// A macro production under the fresh label `name` with `production`'s sort and `items` in place
/// of its items, keeping only [`COPIED_ATTRIBUTES`] and gaining `macro`.
fn macro_copy(production: &Sentence, name: String, items: Vec<ProductionItem>) -> Sentence {
    let Sentence::Production {
        label: Some(label),
        parameters,
        sort,
        attributes,
        ..
    } = production
    else {
        unreachable!("a production site is a labelled production");
    };
    let mut copied = Attributes::default();
    for key in COPIED_ATTRIBUTES {
        if let Some(value) = attributes.value(key) {
            copied.set(key, value.clone());
        }
    }
    copied.mark(AttributeKey::Macro);
    Sentence::Production {
        label: Some(Label::with_parameters(name, label.parameters.clone())),
        parameters: parameters.clone(),
        sort: sort.clone(),
        items,
        attributes: copied,
    }
}

/// The macro rule of `copy`, a production with the nonterminals of `original` in their order:
/// `copy(X0, .., Xn) => original(X0, .., Xn)`, each variable read at its nonterminal's sort, as
/// k-rust's rule parser reads `X0:S0` (`#SemanticCastToS0(X0)`), with `requires` and `ensures`
/// `true` and no attribute. The copy is macro-like, so compilation and program assembly rewrite
/// every application of it to the original's application with the same arguments.
fn macro_rule(copy: &Sentence, original: &Sentence) -> Sentence {
    let (
        Sentence::Production {
            label: Some(copy), ..
        },
        Sentence::Production {
            label: Some(original),
            items,
            ..
        },
    ) = (copy, original)
    else {
        unreachable!("a production site and its copy are labelled productions");
    };
    let arguments = items
        .iter()
        .filter_map(|item| match item {
            ProductionItem::NonTerminal { sort, .. } => Some(sort),
            _ => None,
        })
        .enumerate()
        .map(|(index, sort)| {
            Term::apply(
                format!("#SemanticCastTo{sort}"),
                vec![Term::variable(format!("X{index}"))],
            )
        })
        .collect::<Vec<_>>();
    let truth = || Term::Token {
        token: "true".to_owned(),
        sort: Sort::builtin(BuiltinSort::Bool),
    };
    Sentence::Rule {
        body: Term::Rewrite {
            left: Box::new(Term::Apply {
                label: copy.clone(),
                arguments: arguments.clone(),
            }),
            right: Box::new(Term::Apply {
                label: original.clone(),
                arguments,
            }),
        },
        requires: truth(),
        ensures: truth(),
        attributes: Attributes::default(),
    }
}

/// A token definition: a production with `token` whose one item is a regex terminal.
pub(crate) fn regex_token(sentence: &Sentence) -> bool {
    matches!(sentence, Sentence::Production { items, attributes, .. }
        if attributes.has(AttributeKey::Token)
            && matches!(items.as_slice(), [ProductionItem::RegexTerminal { .. }]))
}

/// The regex of a token definition (a production with `token` whose one item is a regex
/// terminal) or of a lexical declaration.
fn token_regex(sentence: &Sentence) -> Option<Regex> {
    let text = match sentence {
        Sentence::Production {
            items, attributes, ..
        } if attributes.has(AttributeKey::Token) => match items.as_slice() {
            [ProductionItem::RegexTerminal { regex }] => regex,
            _ => return None,
        },
        Sentence::SyntaxLexical { regex, .. } => regex,
        _ => return None,
    };
    parse_regex(text).ok()
}

fn with_regex(sentence: &Sentence, regex: &Regex) -> Sentence {
    let text = regex.to_canonical_string();
    let mut sentence = sentence.clone();
    match &mut sentence {
        Sentence::Production { items, .. } => {
            items[0] = ProductionItem::RegexTerminal { regex: text };
        }
        Sentence::SyntaxLexical { regex, .. } => *regex = text,
        _ => unreachable!("a token regex belongs to a token production or a lexical"),
    }
    sentence
}

/// The variants of a regex form: (path, edited regex). A loosening or narrowing path is the
/// node's preorder index and the choice at it; a dropped anchor's is `[0]` for `^` or `\A`, `[1]`
/// for `$`.
fn regex_variants(form: GrammarForm, regex: &Regex) -> Vec<(Vec<u32>, Regex)> {
    if form == GrammarForm::DropAnchor {
        let mut variants = Vec::new();
        if regex.start_line {
            variants.push((
                vec![0],
                Regex {
                    start_line: false,
                    ..regex.clone()
                },
            ));
        } else if regex.start_of_input {
            variants.push((
                vec![0],
                Regex {
                    start_of_input: false,
                    ..regex.clone()
                },
            ));
        }
        if regex.end_line {
            variants.push((
                vec![1],
                Regex {
                    end_line: false,
                    ..regex.clone()
                },
            ));
        }
        return variants;
    }
    let mut nodes = Vec::new();
    regex
        .body
        .visit_preorder(&mut |node| nodes.push(node.clone()));
    // The nodes directly under `?` or `*`: making one optional changes no language.
    let mut optional = BTreeSet::new();
    let mut next = 0;
    regex.body.visit_preorder(&mut |node| {
        next += 1;
        if matches!(node, RegexBody::ZeroOrOne(_) | RegexBody::ZeroOrMore(_)) {
            optional.insert(next);
        }
    });
    let nullable_before = nullable(&regex.body);
    let mut variants = Vec::new();
    for (index, node) in nodes.iter().enumerate() {
        let choices = if form == GrammarForm::LoosenRegex {
            loosenings(node, optional.contains(&index))
        } else {
            narrowings(node)
        };
        for (choice, replacement) in choices.into_iter().enumerate() {
            let body = replaced(&regex.body, index, &replacement);
            if form == GrammarForm::LoosenRegex && !nullable_before && nullable(&body) {
                continue;
            }
            variants.push((
                vec![index_u32(index), index_u32(choice)],
                Regex {
                    body,
                    ..regex.clone()
                },
            ));
        }
    }
    variants
}

fn boxed(body: &RegexBody) -> Box<RegexBody> {
    Box::new(body.clone())
}

/// The bodies that match every text `node` matches, and more. A node already optional, or
/// directly under `?` or `*` (`under_optional`), is not made optional again.
fn loosenings(node: &RegexBody, under_optional: bool) -> Vec<RegexBody> {
    let mut choices = Vec::new();
    if !under_optional && !matches!(node, RegexBody::ZeroOrOne(_) | RegexBody::ZeroOrMore(_)) {
        choices.push(RegexBody::ZeroOrOne(boxed(node)));
    }
    match node {
        RegexBody::OneOrMore(body) => choices.push(RegexBody::ZeroOrMore(body.clone())),
        RegexBody::Exactly { body, count } if *count > 0 => choices.push(RegexBody::Range {
            body: body.clone(),
            at_least: 0,
            at_most: *count,
        }),
        RegexBody::AtLeast { body, count } if *count > 0 => {
            choices.push(RegexBody::ZeroOrMore(body.clone()));
        }
        RegexBody::Range {
            body,
            at_least,
            at_most,
        } => {
            if *at_least > 0 {
                choices.push(RegexBody::Range {
                    body: body.clone(),
                    at_least: 0,
                    at_most: *at_most,
                });
            }
            choices.push(RegexBody::AtLeast {
                body: body.clone(),
                count: *at_least,
            });
        }
        RegexBody::Char(_)
        | RegexBody::UnicodeProperty { .. }
        | RegexBody::CharClass { .. } => choices.push(RegexBody::AnyChar),
        _ => {}
    }
    choices
}

/// The bodies that match only texts `node` matches, and fewer.
fn narrowings(node: &RegexBody) -> Vec<RegexBody> {
    match node {
        RegexBody::ZeroOrMore(body) => vec![RegexBody::OneOrMore(body.clone())],
        RegexBody::ZeroOrOne(body) => vec![(**body).clone()],
        RegexBody::Union { left, right } => vec![(**left).clone(), (**right).clone()],
        RegexBody::AtLeast { body, count } => vec![RegexBody::Exactly {
            body: body.clone(),
            count: *count,
        }],
        RegexBody::Range { body, at_least, .. } => vec![RegexBody::Exactly {
            body: body.clone(),
            count: *at_least,
        }],
        RegexBody::CharClass {
            negated: false,
            members,
        } if members.len() > 1 => (0..members.len())
            .map(|dropped| RegexBody::CharClass {
                negated: false,
                members: members
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| *index != dropped)
                    .map(|(_, member)| member.clone())
                    .collect(),
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// `body` with its node at preorder index `target` replaced by `replacement`.
fn replaced(body: &RegexBody, target: usize, replacement: &RegexBody) -> RegexBody {
    fn walk(
        body: &RegexBody,
        next: &mut usize,
        target: usize,
        replacement: &RegexBody,
    ) -> RegexBody {
        let index = *next;
        *next += 1;
        if index == target {
            return replacement.clone();
        }
        let mut child = |inner: &RegexBody| Box::new(walk(inner, next, target, replacement));
        match body {
            RegexBody::Union { left, right } => {
                let left = child(left);
                let right = child(right);
                RegexBody::Union { left, right }
            }
            RegexBody::Concat(members) => RegexBody::Concat(
                members
                    .iter()
                    .map(|member| walk(member, next, target, replacement))
                    .collect(),
            ),
            RegexBody::ZeroOrMore(inner) => RegexBody::ZeroOrMore(child(inner)),
            RegexBody::ZeroOrOne(inner) => RegexBody::ZeroOrOne(child(inner)),
            RegexBody::OneOrMore(inner) => RegexBody::OneOrMore(child(inner)),
            RegexBody::Exactly { body, count } => RegexBody::Exactly {
                body: child(body),
                count: *count,
            },
            RegexBody::AtLeast { body, count } => RegexBody::AtLeast {
                body: child(body),
                count: *count,
            },
            RegexBody::Range {
                body,
                at_least,
                at_most,
            } => RegexBody::Range {
                body: child(body),
                at_least: *at_least,
                at_most: *at_most,
            },
            leaf @ (RegexBody::Char(_)
            | RegexBody::AnyChar
            | RegexBody::UnicodeProperty { .. }
            | RegexBody::Named(_)
            | RegexBody::CharClass { .. }) => leaf.clone(),
        }
    }
    walk(body, &mut 0, target, replacement)
}

/// Whether `body` matches the empty text. A `{Name}` reference counts as not matching it, so a
/// loosening through one is judged by the rest of the regex.
fn nullable(body: &RegexBody) -> bool {
    match body {
        RegexBody::Char(_)
        | RegexBody::AnyChar
        | RegexBody::UnicodeProperty { .. }
        | RegexBody::Named(_)
        | RegexBody::CharClass { .. } => false,
        RegexBody::Union { left, right } => nullable(left) || nullable(right),
        RegexBody::Concat(members) => members.iter().all(nullable),
        RegexBody::ZeroOrMore(_) | RegexBody::ZeroOrOne(_) => true,
        RegexBody::OneOrMore(inner) => nullable(inner),
        RegexBody::Exactly { body, count } | RegexBody::AtLeast { body, count } => {
            *count == 0 || nullable(body)
        }
        RegexBody::Range { body, at_least, .. } => *at_least == 0 || nullable(body),
    }
}

#[cfg(test)]
mod tests {
    use k_rust::definition::parse_regex;

    use super::{GrammarForm, regex_variants};

    #[test]
    fn drop_anchor_strips_start_of_input_at_path_zero() {
        let anchored = parse_regex(r"\A#![^\n]*$").unwrap();
        let variants = regex_variants(GrammarForm::DropAnchor, &anchored);
        assert_eq!(variants.len(), 2);
        assert_eq!(variants[0].0, vec![0]);
        assert_eq!(variants[0].1.to_canonical_string(), r"#![^\n]*$");
        assert_eq!(variants[1].0, vec![1]);
        assert_eq!(variants[1].1.to_canonical_string(), r"\A#![^\n]*");
    }
}
