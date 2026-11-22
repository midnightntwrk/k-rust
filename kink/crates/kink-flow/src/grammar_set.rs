//! Generated grammar sets (PJ-34, U34h; PJ-35, U35d): a `[[mutation]]` with `grammar` names
//! grammar forms instead of writing edits, `grammar = "default"` the default grammar operator set
//! (kink-patch `GrammarForm::DEFAULT`: widening and token-level narrowing) and
//! `grammar = { forms = [...] }` the forms it lists (any of `GrammarForm::ALL`), and expands, once
//! the specification is admitted, into one mutation per generated grammar patch ([`expand`]).
//!
//! Each row is the patch kink-patch generates at one site (`generate_grammar`, admitted when its
//! mutant gives a program parser for the syntax module), resolved as a grammar mutation with that
//! patch ([`ResolvedMutation`], one `rules` entry of kind `grammar`), so `run`'s search judges it
//! as it judges a written grammar mutation (`crate::reparse`), and `check --mutations` shows it.
//! No text edit writes it: its `before` is the site sentence's text in its file's K view, and its
//! `after` describes what the patch writes there, the edited or inserted sentence rendered as K
//! ([`render`]; k-rust prints no production), so it is a description, not a declaration's text.
//!
//! The sites are the authored grammar sentences of the modules the syntax module imports
//! (transitively, every import, and itself): a program's text is parsed with the grammar the
//! syntax module sees, so a sentence outside them changes no case's parse, and its survivor would
//! be a target no case can meet. The expansion is a function of the admitted baseline, the
//! syntax module and the entry: forms in `GrammarForm::ALL` order (whatever order the list writes
//! them in), sites in kink-patch's site order, variants in kink-patch's order, the same rows with
//! the same ids on every run.
//!
//! A row's id is `<set>/<form>/<module>/<site>/<variant>`, a function of the form and of the
//! site's own content, never of a sentence index:
//!
//! - site: a labelled production's label; a lexical declaration's `lexical-<Name>`; an unlabelled
//!   token production's `<Sort>-token-<the first 8 hex digits of the SHA-256 of its regex>`; a
//!   priority declaration's `priority-<the same of its groups>`; an associativity declaration's
//!   `<left|right|non-assoc>-<the same of its tags>`; two sites with one key in one module (two
//!   tokens of one sort with one regex) take `#2`, `#3` in module order;
//! - variant: `drop-anchor`'s `start` or `end`; `change-terminal`'s item index and the literal it
//!   writes (`<item>.<literal>`, percent-encoded outside `[A-Za-z0-9_-]`); `change-associativity`'s
//!   associativity; `whole` for a deletion; else kink-patch's variant path joined by `.` (a
//!   terminal's item index, a regex node's preorder index and the choice made there, a group
//!   boundary), each a function of the site's own sentence.
//!
//! So an edit of the definition elsewhere (a rule, a production, a module, a sentence before the
//! site) keeps every row's id; an edit of the site itself may give its id to another mutant, whose
//! recorded killer the lock keeps only while it still kills. A row's outcome records are keyed by
//! its patch's mutation identity, as every mutation's are, and its lock row by its id.
//! [`GRAMMAR_SET_VERSION`] names the expansion: the forms, the site selection and the id scheme.
//!
//! A flow whose definition is KRS (`FlowManifest::definition`) gets no row: its front end judges
//! written production edits only, a generated row has no text edit for it to judge, and it would
//! run unjudged. The set is one refused row
//! (`grammar-set-not-judged`), as is a set one of whose ids another mutation has
//! (`grammar-set-id-collision`).

use crate::{
    manifest::FlowManifest,
    mutation::{
        EditedKind, EditedRule, GrammarSet, InvalidMutation, InvalidReason, Mutation, MutationList,
        ResolvedMutation, View, sentence_span,
    },
};
use k_rust::definition::{Associativity, AttributeKey, ProductionItem, Sentence};
use k_rust::kast::Term;
use kink_corpus::LoadedSource;
use kink_patch::{
    Baseline, CandidateDisposition, Edit, GrammarEffect, GrammarForm, GrammarSelector, Patch,
    SentenceRef, TermRef, generate_grammar, sha256,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// The expansion of a generated grammar set: the forms it takes (kink-patch
/// `GrammarForm::DEFAULT`, or the forms the list names), what each generates, the sites it selects
/// (the syntax module's import closure) and the rows' id scheme (module documentation). It keys no
/// record: a row's outcome records are keyed by its patch's identity and its lock row by its id,
/// so a change of the expansion changes which rows exist. v2 (PJ-35, U35d): a list names the forms
/// (`grammar = { forms = [...] }`, any of `GrammarForm::ALL`); `merge-alternative` is no form, so
/// the default set has no row of it; `alternative-without-terminal` inserts its copy as a macro of
/// the production with its rule, so a row of that id is another mutant; priority and
/// associativity sites and `change-terminal` and `change-associativity` variants are keyed by
/// their content.
pub const GRAMMAR_SET_VERSION: &str = "kink-flow/grammar-set/v2";

/// One row a set expands into: a mutation of the list as `run` and `check` read it.
#[derive(Clone, Debug)]
pub struct GeneratedRow {
    /// The row's mutation: its id, its note, no edit and no expectation.
    pub mutation: Mutation,
    /// Its resolution: the generated patch, or why the set gives no row ([`InvalidReason`]).
    pub resolution: Result<ResolvedMutation, InvalidMutation>,
    /// The row's `generated` member: `{set, grammar, version, form, effect, site, variant}` (the
    /// last four absent on a set's refused row).
    pub generated: Value,
}

/// What one set expands into.
#[derive(Clone, Debug)]
pub struct Expansion {
    /// The set's id.
    pub id: String,
    /// Its rows, in expansion order; one refused row with the set's id where it gives none.
    pub rows: Vec<GeneratedRow>,
    /// The set's entry in `check`'s `grammar_sets`: `{id, grammar, version, modules, forms:
    /// [{form, effect, rows, rejected: [{site, variant, reason}], no_rows}], refusal}`, `no_rows`
    /// null where the form gives a row, else why it gives none ([`no_rows`]).
    pub summary: Value,
}

/// Every set of `list` expanded over the admitted `loaded` (module documentation), in list
/// order; empty for a list with no set.
#[must_use]
pub fn expand_all(
    manifest: &FlowManifest,
    loaded: &LoadedSource,
    list: &MutationList,
) -> Vec<Expansion> {
    let mut taken = list
        .mutations
        .iter()
        .map(|mutation| mutation.id.clone())
        .chain(list.grammar_sets.iter().map(|set| set.id.clone()))
        .collect::<BTreeSet<_>>();
    list.grammar_sets
        .iter()
        .map(|set| {
            let mut expansion = expand(manifest, loaded, set);
            // An id another mutation of the list has, or that another row of the set has
            // (none arise from distinct sites and variants).
            let mut own = BTreeSet::new();
            let collisions = expansion
                .rows
                .iter()
                .filter(|row| row.resolution.is_ok())
                .map(|row| row.mutation.id.clone())
                .filter(|id| taken.contains(id) || !own.insert(id.clone()))
                .collect::<Vec<_>>();
            if collisions.is_empty() {
                taken.extend(expansion.rows.iter().map(|row| row.mutation.id.clone()));
            } else {
                let refusal = InvalidMutation {
                    edit: None,
                    reason: InvalidReason::GrammarSetIdCollision,
                    detail: format!(
                        "the set's rows {collisions:?} have the id of another mutation of the list \
                         or of another row of the set"
                    ),
                };
                expansion.summary["refusal"] = refusal_value(&refusal);
                // The set gives no generated row, so its summary lists none.
                expansion.summary["forms"] = json!([]);
                expansion.rows = vec![refused_row(set, refusal)];
            }
            expansion
        })
        .collect()
}

/// The expansion of `set` over the admitted `loaded` (module documentation).
#[must_use]
pub fn expand(manifest: &FlowManifest, loaded: &LoadedSource, set: &GrammarSet) -> Expansion {
    let mut summary = json!({
        "id": set.id,
        "grammar": set.set.value(),
        "version": GRAMMAR_SET_VERSION,
        "modules": [],
        "forms": [],
        "refusal": null,
    });
    let refused = |mut summary: Value, refusal: InvalidMutation| {
        summary["refusal"] = refusal_value(&refusal);
        Expansion {
            id: set.id.clone(),
            rows: vec![refused_row(set, refusal)],
            summary,
        }
    };
    if let Some(definition) = &manifest.definition {
        let refusal = InvalidMutation {
            edit: None,
            reason: InvalidReason::GrammarSetNotJudged,
            detail: format!(
                "the flow's definition is {definition}, whose productions its front end emits \
                 from Rust items and judges by the text edits of a mutation: a generated grammar \
                 mutant of it has none, and would run unjudged"
            ),
        };
        return refused(summary, refusal);
    }
    let baseline = &loaded.baseline;
    let syntax_module = loaded.syntax_module();
    let modules = import_closure(baseline, syntax_module);
    summary["modules"] = json!(modules);
    let sites = site_keys(baseline);
    let mut views = BTreeMap::<String, Result<View, (InvalidReason, String)>>::new();
    let mut rows = Vec::new();
    let mut forms = Vec::new();
    for form in set.set.forms() {
        let (generated, rejected) =
            match form_candidates(baseline, form, &modules, syntax_module, &sites) {
                Ok(candidates) => candidates,
                Err(refusal) => return refused(summary, refusal),
            };
        let no_rows = generated
            .is_empty()
            .then(|| no_rows(baseline, form, &modules, rejected.len()));
        let mut ids = Vec::new();
        for (at, patch) in generated {
            let row = generated_row(manifest, loaded, set, form, &sites, &mut views, &at, patch);
            ids.push(row.mutation.id.clone());
            rows.push(row);
        }
        forms.push(json!({
            "form": form.name(),
            "effect": effect_name(form.effect()),
            "rows": ids,
            "rejected": rejected,
            "no_rows": no_rows,
        }));
    }
    summary["forms"] = json!(forms);
    Expansion {
        id: set.id.clone(),
        rows,
        summary,
    }
}

/// Why `form` gives no row over `modules`, which kink-patch rejected `rejected` variants of:
/// `{reason, detail}`, the first of
///
/// - `every-variant-rejected`: it generated variants and kink-patch rejected each (the summary's
///   `rejected` lists them);
/// - `no-variant`: the modules have authored sentences of the form's kind
///   (`GrammarForm::site_kind`) and the form writes no variant at any of them (its conditions);
/// - `no-authored-site`: the modules have sentences of the form's kind, none authored: each is a
///   sentence of K's own builtin modules (its source is under the K distribution's include
///   directory, as `INT-SYNTAX`'s token is) or one the compile generates, and a site is a
///   sentence the definition's author wrote (kink-patch `Baseline::authored_sentences`);
/// - `no-site`: the modules have no sentence of the form's kind.
fn no_rows(baseline: &Baseline, form: GrammarForm, modules: &[String], rejected: usize) -> Value {
    let no_rows = |reason: &str, detail: String| json!({"reason": reason, "detail": detail});
    if rejected > 0 {
        return no_rows(
            "every-variant-rejected",
            format!(
                "the form's {rejected} variant(s) at the modules' sites give no mutant: kink-patch \
                 rejected each (the set's `rejected` gives its reason)"
            ),
        );
    }
    let authored = baseline
        .authored_sentences()
        .map(|(at, _)| at)
        .collect::<BTreeSet<_>>();
    let mut sites = 0_usize;
    let mut other = BTreeMap::<&str, usize>::new();
    for module in baseline
        .definition()
        .modules
        .iter()
        .filter(|module| modules.contains(&module.name))
    {
        for (index, sentence) in module.local_sentences.iter().enumerate() {
            if !form.site_kind(sentence) {
                continue;
            }
            let at = u32::try_from(index)
                .ok()
                .map(|index| SentenceRef::new(module.name.clone(), index));
            if at.is_some_and(|at| authored.contains(&at)) {
                sites += 1;
            } else {
                *other.entry(module.name.as_str()).or_default() += 1;
            }
        }
    }
    let kind = site_kind_name(form);
    if sites > 0 {
        return no_rows(
            "no-variant",
            format!(
                "the modules have {sites} authored {kind}(s), and the form writes no variant at \
                 any: {}",
                no_variant_condition(form)
            ),
        );
    }
    if !other.is_empty() {
        return no_rows(
            "no-authored-site",
            format!(
                "the modules' only {kind}s ({}) are sentences of K's own builtin modules (their \
                 source is under the K distribution's include directory) or sentences the \
                 compile generates, and a site is a sentence the definition's author wrote: a \
                 builtin module's grammar is K's, shared by every definition that imports it; \
                 declare the definition's own {kind} to have it mutated",
                other
                    .iter()
                    .map(|(module, count)| format!("{count} in {module}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        );
    }
    no_rows(
        "no-site",
        format!("the modules (the syntax module and its imports) have no {kind}"),
    )
}

/// The kind of sentence `form` is generated at (`GrammarForm::site_kind`), as a detail names it.
const fn site_kind_name(form: GrammarForm) -> &'static str {
    match form {
        GrammarForm::DropTerminal
        | GrammarForm::ChangeTerminal
        | GrammarForm::AlternativeWithoutTerminal
        | GrammarForm::DeleteProduction => "labelled production",
        GrammarForm::LoosenRegex | GrammarForm::NarrowRegex | GrammarForm::DropAnchor => {
            "token or lexical declaration"
        }
        GrammarForm::MergePriorityGroups | GrammarForm::SwapPriorityGroups => {
            "priority declaration"
        }
        GrammarForm::ChangeAssociativity => "associativity declaration",
        GrammarForm::DeleteRelation => "priority or associativity declaration",
    }
}

/// Where `form` writes no variant at a sentence of its kind (kink-patch's conditions).
const fn no_variant_condition(form: GrammarForm) -> &'static str {
    match form {
        GrammarForm::DropTerminal => {
            "a production with `format`, or one a dropped terminal would leave with no item or one \
             nonterminal alone, has none"
        }
        GrammarForm::ChangeTerminal => {
            "a terminal has a variant only where another authored production of its sort has \
             another terminal"
        }
        GrammarForm::AlternativeWithoutTerminal => {
            "a production with a sort parameter, or one a dropped terminal would leave with no \
             item or one nonterminal alone, has none"
        }
        GrammarForm::DeleteProduction => {
            "a production a rule, claim or context of the definition is built with has none: the \
             mutant would keep an application of a production it does not declare"
        }
        GrammarForm::LoosenRegex => {
            "a regex that does not parse, or no node of which loosens without the regex then \
             matching the empty text, has none"
        }
        GrammarForm::NarrowRegex => {
            "a regex that does not parse, or with no repeat, option, union or class to narrow, \
             has none"
        }
        GrammarForm::DropAnchor => "a regex with no line anchor (`^` or `$`) has none",
        GrammarForm::MergePriorityGroups | GrammarForm::SwapPriorityGroups => {
            "a priority declaration of one group has none"
        }
        GrammarForm::ChangeAssociativity | GrammarForm::DeleteRelation => {
            "kink-patch writes none there"
        }
    }
}

/// The candidates of `form` at the sites of `modules`, each module generated apart and merged
/// back into kink-patch's site order: each distinct admitted patch at its first origin, and each
/// origin kink-patch rejected (`{site, variant, reason}`), which is no mutant.
#[allow(clippy::type_complexity)]
fn form_candidates(
    baseline: &Baseline,
    form: GrammarForm,
    modules: &[String],
    syntax_module: &str,
    sites: &BTreeMap<SentenceRef, String>,
) -> Result<(Vec<(TermRef, Patch)>, Vec<Value>), InvalidMutation> {
    let mut generated = Vec::new();
    let mut rejected = Vec::new();
    for module in modules {
        let generation = generate_grammar(
            baseline,
            form,
            &[GrammarSelector::Module(module.clone())],
            syntax_module,
            usize::MAX,
        )
        .map_err(|failure| InvalidMutation {
            edit: None,
            reason: InvalidReason::PatchRejected,
            detail: format!("generating {} in {module}: {failure}", form.name()),
        })?;
        for (origin, disposition) in generation
            .selected_origins()
            .iter()
            .zip(generation.dispositions())
        {
            let at = &origin.site_tuple[0];
            match disposition {
                CandidateDisposition::Mutant(index) => {
                    let candidate = &generation.candidates()[*index];
                    // A patch several origins give is one row, at its first origin.
                    if candidate.origins[0] == *origin {
                        generated.push((at.clone(), candidate.patch.clone()));
                    }
                }
                CandidateDisposition::Rejected(failure) => rejected.push((
                    at.clone(),
                    json!({
                        "site": sites.get(&at.sentence),
                        "variant": path_text(at),
                        "reason": failure.to_string(),
                    }),
                )),
            }
        }
    }
    generated.sort_by(|left, right| left.0.cmp(&right.0));
    rejected.sort_by(|left, right| left.0.cmp(&right.0));
    Ok((
        generated,
        rejected.into_iter().map(|(_, value)| value).collect(),
    ))
}

/// The list `run` and `check` judge: `list`'s written mutations, then every row of `expansions`
/// in order, with no set left.
#[must_use]
pub fn expanded_list(list: &MutationList, expansions: &[Expansion]) -> MutationList {
    MutationList {
        mutations: list
            .mutations
            .iter()
            .cloned()
            .chain(
                expansions
                    .iter()
                    .flat_map(|expansion| expansion.rows.iter().map(|row| row.mutation.clone())),
            )
            .collect(),
        grammar_sets: Vec::new(),
    }
}

/// `only` with the ids of every row a named set expands into added after the set's id, so that
/// `--only SET` selects the set's rows and the lock compares them. The set's id is kept: a set
/// that expands into no row then still leaves `--only` naming something, so the run selects
/// nothing rather than every mutation.
#[must_use]
pub fn selected_ids(only: &[String], expansions: &[Expansion]) -> Vec<String> {
    let mut ids = Vec::new();
    for id in only {
        ids.push(id.clone());
        if let Some(expansion) = expansions.iter().find(|expansion| expansion.id == *id) {
            ids.extend(
                expansion
                    .rows
                    .iter()
                    .map(|row| row.mutation.id.clone())
                    .filter(|row| row != id),
            );
        }
    }
    ids
}

fn refusal_value(refusal: &InvalidMutation) -> Value {
    json!({
        "reason": refusal.reason.as_str(),
        "detail": refusal.detail,
        "next": refusal.reason.next_step(),
    })
}

fn refused_row(set: &GrammarSet, refusal: InvalidMutation) -> GeneratedRow {
    GeneratedRow {
        mutation: Mutation {
            id: set.id.clone(),
            misunderstanding: set.misunderstanding.clone().unwrap_or_default(),
            expect: None,
            edits: Vec::new(),
        },
        resolution: Err(refusal),
        generated: json!({
            "set": set.id,
            "grammar": set.set.value(),
            "version": GRAMMAR_SET_VERSION,
        }),
    }
}

#[allow(clippy::too_many_arguments)]
fn generated_row(
    manifest: &FlowManifest,
    loaded: &LoadedSource,
    set: &GrammarSet,
    form: GrammarForm,
    sites: &BTreeMap<SentenceRef, String>,
    views: &mut BTreeMap<String, Result<View, (InvalidReason, String)>>,
    at: &TermRef,
    patch: Patch,
) -> GeneratedRow {
    let site = sites
        .get(&at.sentence)
        .cloned()
        .unwrap_or_else(|| format!("sentence-{}", at.sentence.index));
    let variant = variant_text(form, at, &patch);
    let id = format!(
        "{}/{}/{}/{site}/{variant}",
        set.id,
        form.name(),
        at.sentence.module
    );
    let sentence = loaded
        .baseline
        .sentence(&at.sentence)
        .expect("a generated site is a sentence of the baseline");
    let description = describe(form, sentence, &at.path.0, &patch);
    let mutation = Mutation {
        id: id.clone(),
        misunderstanding: match &set.misunderstanding {
            Some(note) => format!("{note}: {description}"),
            None => description,
        },
        expect: None,
        edits: Vec::new(),
    };
    let generated = json!({
        "set": set.id,
        "grammar": set.set.value(),
        "version": GRAMMAR_SET_VERSION,
        "form": form.name(),
        "effect": effect_name(form.effect()),
        "site": site,
        "variant": variant,
    });
    let resolution =
        site_rule(manifest, loaded, views, &at.sentence, sentence, &patch).and_then(|rule| {
            let digest = patch.digest().map_err(|e| InvalidMutation {
                edit: None,
                reason: InvalidReason::PatchRejected,
                detail: format!("the generated patch does not encode: {e}"),
            })?;
            Ok(ResolvedMutation::generated(id, patch, digest, rule))
        });
    GeneratedRow {
        mutation,
        resolution,
        generated,
    }
}

/// The `rules` entry of a generated row: the site's address, file, lines and text, and a
/// description of what the patch writes there as its `after`.
fn site_rule(
    manifest: &FlowManifest,
    loaded: &LoadedSource,
    views: &mut BTreeMap<String, Result<View, (InvalidReason, String)>>,
    at: &SentenceRef,
    sentence: &Sentence,
    patch: &Patch,
) -> Result<EditedRule, InvalidMutation> {
    let refused = |reason, detail: String| InvalidMutation {
        edit: None,
        reason,
        detail,
    };
    let attributes = sentence.attributes();
    let (Some(file), Some(location)) = (
        attributes
            .source()
            .filter(|source| loaded.files.iter().any(|f| f.name == *source)),
        attributes.location(),
    ) else {
        return Err(refused(
            InvalidReason::NoUsableSpan,
            format!(
                "the generated site {}#{} has no source file or location",
                at.module, at.index
            ),
        ));
    };
    let view = views.entry(file.to_owned()).or_insert_with(|| {
        View::read(
            &manifest.directory,
            loaded,
            &manifest.spec.md_selector,
            file,
        )
    });
    let view = view
        .as_ref()
        .map_err(|(reason, detail)| refused(*reason, detail.clone()))?;
    let span = sentence_span(sentence, &view.text).ok_or_else(|| {
        refused(
            InvalidReason::NoUsableSpan,
            format!(
                "the generated site at {file}:{} has no span",
                location.start_line
            ),
        )
    })?;
    let before = view.text[span].to_owned();
    // A replacement or a deletion of the site, or the site followed by what is inserted after it.
    let mut after = Vec::new();
    if patch
        .edits()
        .iter()
        .any(|edit| matches!(edit, Edit::InsertSentence { .. }))
    {
        after.push(before.clone());
    }
    for edit in patch.edits() {
        after.push(match edit {
            Edit::ReplaceSentence { replacement, .. } => render(replacement),
            Edit::InsertSentence { sentence, .. } => render(sentence),
            Edit::DeleteSentence { .. } => "(deleted)".to_owned(),
            other => format!("{other:?}"),
        });
    }
    let after = after.join("\n");
    Ok(EditedRule {
        at: at.clone(),
        kind: EditedKind::Grammar,
        edits: Vec::new(),
        file: file.to_owned(),
        label: production_label(sentence).map(str::to_owned),
        start_line: location.start_line,
        end_line: location.end_line,
        before,
        after: Some(after),
    })
}

/// The modules whose grammar sentences the program parser of `syntax_module` reads: it and every
/// module it imports, transitively, publicly or not (an over-approximation), in the definition's
/// module order.
fn import_closure(baseline: &Baseline, syntax_module: &str) -> Vec<String> {
    let modules = &baseline.definition().modules;
    let mut closure = BTreeSet::from([syntax_module.to_owned()]);
    let mut pending = vec![syntax_module.to_owned()];
    while let Some(name) = pending.pop() {
        if let Some(module) = modules.iter().find(|module| module.name == name) {
            for import in &module.imports {
                if closure.insert(import.name.clone()) {
                    pending.push(import.name.clone());
                }
            }
        }
    }
    modules
        .iter()
        .filter(|module| closure.contains(&module.name))
        .map(|module| module.name.clone())
        .collect()
}

/// The site key of every authored sentence of `baseline` that has one (module documentation),
/// a repeated key in a module taking `#2`, `#3` in module order, made one-to-one within each
/// module ([`unique_keys`]).
fn site_keys(baseline: &Baseline) -> BTreeMap<SentenceRef, String> {
    let mut keys = Vec::new();
    let mut seen = BTreeMap::<(String, String), usize>::new();
    for (at, sentence) in baseline.authored_sentences() {
        let Some(key) = site_key(sentence) else {
            continue;
        };
        let count = seen.entry((at.module.clone(), key.clone())).or_default();
        *count += 1;
        let key = if *count == 1 {
            key
        } else {
            format!("{key}#{count}")
        };
        keys.push((at, key));
    }
    unique_keys(keys)
}

/// `keys`, each site with the key the scheme gives it, in module order, made one-to-one within
/// each module without moving a key only one site has. The scheme's `#N` makes the keys of one
/// written key distinct, but a written key may itself end in `#N` (a label is free text), so a
/// site's written key can be another site's `#N` key: the first site in module order that has
/// a key keeps it, and each later one takes the smallest `#N` (N at least 2) appended to it that
/// no site of the module has. A key one site has is taken by none of these, so it stays; only a
/// key two sites had moves, and the set's rows of such a key were refused
/// (`grammar-set-id-collision`), so no lock holds one.
fn unique_keys(keys: Vec<(SentenceRef, String)>) -> BTreeMap<SentenceRef, String> {
    let mut taken = keys
        .iter()
        .map(|(at, key)| (at.module.clone(), key.clone()))
        .collect::<BTreeSet<_>>();
    let mut held = BTreeSet::new();
    let mut unique = BTreeMap::new();
    for (at, key) in keys {
        let key = if held.insert((at.module.clone(), key.clone())) {
            key
        } else {
            (2_usize..)
                .map(|n| format!("{key}#{n}"))
                .find(|candidate| taken.insert((at.module.clone(), candidate.clone())))
                .expect("a module has finitely many keys")
        };
        unique.insert(at, key);
    }
    unique
}

fn site_key(sentence: &Sentence) -> Option<String> {
    match sentence {
        Sentence::Production {
            label: Some(label), ..
        } => Some(label.name.clone()),
        Sentence::Production { sort, items, .. } => match items.as_slice() {
            [ProductionItem::RegexTerminal { regex }] => {
                Some(format!("{sort}-token-{}", hex8(regex)))
            }
            _ => None,
        },
        Sentence::SyntaxLexical { name, .. } => Some(format!("lexical-{name}")),
        Sentence::SyntaxPriority { priorities, .. } => {
            Some(format!("priority-{}", hex8(&priority_text(priorities))))
        }
        Sentence::SyntaxAssociativity {
            associativity,
            tags,
            ..
        } => Some(format!(
            "{}-{}",
            associativity_name(*associativity),
            hex8(&tags.join(" "))
        )),
        _ => None,
    }
}

/// The first 8 hex digits of the SHA-256 of `text`.
fn hex8(text: &str) -> String {
    sha256(text.as_bytes()).to_string()[..8].to_owned()
}

/// A priority declaration's groups as K writes them: `a b > c`.
fn priority_text(priorities: &[Vec<String>]) -> String {
    priorities
        .iter()
        .map(|group| group.join(" "))
        .collect::<Vec<_>>()
        .join(" > ")
}

const fn associativity_name(associativity: Associativity) -> &'static str {
    match associativity {
        Associativity::Left => "left",
        Associativity::Right => "right",
        Associativity::NonAssoc => "non-assoc",
        Associativity::Unspecified => "unspecified",
    }
}

/// `text` with every byte outside `[A-Za-z0-9_-]` written `%XX`, so that a literal is one id
/// component.
fn percent_encoded(text: &str) -> String {
    text.bytes()
        .map(|byte| {
            if byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-' {
                char::from(byte).to_string()
            } else {
                format!("%{byte:02X}")
            }
        })
        .collect()
}

fn path_text(at: &TermRef) -> String {
    if at.path.0.is_empty() {
        "whole".to_owned()
    } else {
        at.path
            .0
            .iter()
            .map(u32::to_string)
            .collect::<Vec<_>>()
            .join(".")
    }
}

/// A row's variant (module documentation): what tells it apart from the other variants of its
/// form at its site, from the site's own content.
fn variant_text(form: GrammarForm, at: &TermRef, patch: &Patch) -> String {
    match form {
        // kink-patch's choice counts the other literals of the sort, which an unrelated
        // production moves: the literal written names the variant instead.
        GrammarForm::ChangeTerminal => match (at.path.0.first(), replaced(patch)) {
            (Some(&item), Some(Sentence::Production { items, .. })) => {
                match usize::try_from(item).ok().and_then(|item| items.get(item)) {
                    Some(ProductionItem::Terminal(text)) => {
                        format!("{item}.{}", percent_encoded(text))
                    }
                    _ => path_text(at),
                }
            }
            _ => path_text(at),
        },
        GrammarForm::ChangeAssociativity => match replaced(patch) {
            Some(Sentence::SyntaxAssociativity { associativity, .. }) => {
                associativity_name(*associativity).to_owned()
            }
            _ => path_text(at),
        },
        GrammarForm::DropAnchor => match at.path.0.as_slice() {
            [0] => "start".to_owned(),
            [1] => "end".to_owned(),
            _ => path_text(at),
        },
        _ => path_text(at),
    }
}

fn inserted(patch: &Patch) -> Option<&Sentence> {
    patch.edits().iter().find_map(|edit| match edit {
        Edit::InsertSentence { sentence, .. } => Some(sentence),
        _ => None,
    })
}

fn replaced(patch: &Patch) -> Option<&Sentence> {
    patch.edits().iter().find_map(|edit| match edit {
        Edit::ReplaceSentence { replacement, .. } => Some(replacement),
        _ => None,
    })
}

const fn effect_name(effect: GrammarEffect) -> &'static str {
    match effect {
        GrammarEffect::Widening => "widening",
        GrammarEffect::TokenNarrowing => "token-narrowing",
        GrammarEffect::ProductionNarrowing => "production-narrowing",
        GrammarEffect::LiteralMove => "literal-move",
        GrammarEffect::Disambiguation => "disambiguation",
    }
}

fn production_label(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::Production {
            label: Some(label), ..
        } => Some(label.name.as_str()),
        _ => None,
    }
}

/// The site's regex: a token production's or a lexical declaration's.
fn regex_of(sentence: &Sentence) -> Option<&str> {
    match sentence {
        Sentence::Production { items, .. } => match items.as_slice() {
            [ProductionItem::RegexTerminal { regex }] => Some(regex),
            _ => None,
        },
        Sentence::SyntaxLexical { regex, .. } => Some(regex),
        _ => None,
    }
}

/// The misunderstanding a row writes: what its form does at its site.
fn describe(form: GrammarForm, site: &Sentence, variant: &[u32], patch: &Patch) -> String {
    let name = production_label(site).map_or_else(
        || match site {
            Sentence::SyntaxLexical { name, .. } => format!("the lexical {name}"),
            Sentence::Production { sort, .. } => format!("the token of {sort}"),
            Sentence::SyntaxPriority { priorities, .. } => {
                format!("the priority `{}`", priority_text(priorities))
            }
            Sentence::SyntaxAssociativity {
                associativity,
                tags,
                ..
            } => format!(
                "the associativity `{} {}`",
                associativity_name(*associativity),
                tags.join(" ")
            ),
            _ => "the declaration".to_owned(),
        },
        |label| format!("production `{label}`"),
    );
    // The literal at the variant's first index (a terminal form's item index, kink-patch).
    let literal = || match (site, variant.first()) {
        (Sentence::Production { items, .. }, Some(&index)) => match usize::try_from(index)
            .ok()
            .and_then(|index| items.get(index))
        {
            Some(ProductionItem::Terminal(text)) => format!("{text:?}"),
            _ => "a literal".to_owned(),
        },
        _ => "a literal".to_owned(),
    };
    match form {
        GrammarForm::AlternativeWithoutTerminal => format!(
            "the text of {name} without its literal {} also parses, as a macro of the \
             production (`{}`): to the production's own construct",
            literal(),
            inserted(patch).and_then(production_label).unwrap_or("?")
        ),
        GrammarForm::DropTerminal => format!(
            "{name} is written without its literal {}, which no longer parses",
            literal()
        ),
        GrammarForm::ChangeTerminal => {
            let written = match (replaced(patch), variant.first()) {
                (Some(Sentence::Production { items, .. }), Some(&index)) => {
                    match usize::try_from(index)
                        .ok()
                        .and_then(|index| items.get(index))
                    {
                        Some(ProductionItem::Terminal(text)) => format!("{text:?}"),
                        _ => "another literal".to_owned(),
                    }
                }
                _ => "another literal".to_owned(),
            };
            format!(
                "{name} is written with {written} in place of its literal {}",
                literal()
            )
        }
        GrammarForm::DeleteProduction => format!("{name} is deleted, and its text with it"),
        GrammarForm::LoosenRegex | GrammarForm::NarrowRegex | GrammarForm::DropAnchor => {
            let how = match form {
                GrammarForm::LoosenRegex => "loosened at one node",
                GrammarForm::NarrowRegex => "narrowed at one node",
                _ => "stripped of a line anchor",
            };
            format!(
                "the regex of {name} is {how}: r\"{}\" becomes r\"{}\"",
                regex_of(site).unwrap_or_default(),
                replaced(patch).and_then(regex_of).unwrap_or_default()
            )
        }
        GrammarForm::MergePriorityGroups
        | GrammarForm::SwapPriorityGroups
        | GrammarForm::ChangeAssociativity => format!(
            "{name} becomes {}",
            replaced(patch).map_or_else(|| "?".to_owned(), render)
        ),
        GrammarForm::DeleteRelation => format!("{name} is deleted"),
    }
}

/// `sentence` rendered as K, to describe what a generated patch writes: a production's sort,
/// items and the attributes that tell it apart (`symbol`, `token`, `prefer`, `avoid`), a lexical
/// declaration's name and regex. It is a description: k-rust prints no production, and the text
/// is never read back.
#[must_use]
pub fn render(sentence: &Sentence) -> String {
    match sentence {
        Sentence::Production {
            label,
            sort,
            items,
            attributes,
            ..
        } => {
            let items = items
                .iter()
                .map(|item| match item {
                    ProductionItem::Terminal(text) => format!("{text:?}"),
                    ProductionItem::NonTerminal { sort, name: None } => sort.to_string(),
                    ProductionItem::NonTerminal {
                        sort,
                        name: Some(name),
                    } => format!("{name}: {sort}"),
                    ProductionItem::RegexTerminal { regex } => format!("r\"{regex}\""),
                })
                .collect::<Vec<_>>()
                .join(" ");
            let mut tags = Vec::new();
            if let Some(label) = label {
                tags.push(format!("symbol({})", label.name));
            }
            for (key, tag) in [
                (AttributeKey::Token, "token"),
                (AttributeKey::Macro, "macro"),
                (AttributeKey::Prefer, "prefer"),
                (AttributeKey::Avoid, "avoid"),
            ] {
                if attributes.has(key) {
                    tags.push(tag.to_owned());
                }
            }
            if tags.is_empty() {
                format!("syntax {sort} ::= {items}")
            } else {
                format!("syntax {sort} ::= {items} [{}]", tags.join(", "))
            }
        }
        Sentence::SyntaxLexical { name, regex, .. } => {
            format!("syntax lexical {name} = r\"{regex}\"")
        }
        Sentence::SyntaxPriority { priorities, .. } => {
            format!("syntax priority {}", priority_text(priorities))
        }
        Sentence::SyntaxAssociativity {
            associativity,
            tags,
            ..
        } => format!(
            "syntax {} {}",
            associativity_name(*associativity),
            tags.join(" ")
        ),
        Sentence::Rule {
            body,
            requires,
            ensures,
            ..
        } => {
            let truth = |term: &Term| matches!(term.unannotated(), Term::Token { token, .. } if token == "true");
            let mut parts = vec![format!("rule {}", term_text(body))];
            if !truth(requires) {
                parts.push(format!("requires {}", term_text(requires)));
            }
            if !truth(ensures) {
                parts.push(format!("ensures {}", term_text(ensures)));
            }
            parts.join(" ")
        }
        other => format!("{other:?}"),
    }
}

/// `term` written in KAST prefix form, to describe a generated rule: an application as
/// `` `label`(arguments) ``, a variable cast to a sort as `X:Sort`, a token as `token`.
fn term_text(term: &Term) -> String {
    match term.unannotated() {
        Term::Rewrite { left, right } => format!("{} => {}", term_text(left), term_text(right)),
        Term::Apply { label, arguments } => {
            match (label.semantic_cast_sort(), arguments.as_slice()) {
                (Some(sort), [Term::Variable { name, .. }]) => format!("{name}:{sort}"),
                _ => format!(
                    "`{}`({})",
                    label.name,
                    arguments
                        .iter()
                        .map(term_text)
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            }
        }
        Term::Variable {
            name,
            sort: Some(sort),
        } => format!("{name}:{sort}"),
        Term::Variable { name, sort: None } => name.clone(),
        Term::Token { token, .. } => token.clone(),
        other => format!("{other:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// D3: a site whose written key is another site's `#N` key (`x`, `x`, then a label `x#2`)
    /// would share its id; the later one moves to the next free `#N`, and every key one site had
    /// stays, in its module and in another (`M2`'s `x#2` and `x` are its own).
    #[test]
    fn site_keys_are_one_to_one_and_keep_every_unshared_key() {
        let at = |module: &str, index| SentenceRef::new(module, index);
        let keys = vec![
            (at("M", 0), "x".to_owned()),
            (at("M", 1), "x#2".to_owned()),
            (at("M", 2), "x#2".to_owned()),
            (at("M", 3), "x#2#2".to_owned()),
            (at("M", 4), "y".to_owned()),
            (at("M2", 0), "x#2".to_owned()),
            (at("M2", 1), "x".to_owned()),
        ];
        let unique = unique_keys(keys);
        let key = |module, index| unique[&at(module, index)].as_str();
        assert_eq!(
            [
                key("M", 0),
                key("M", 1),
                key("M", 2),
                key("M", 3),
                key("M", 4)
            ],
            ["x", "x#2", "x#2#3", "x#2#2", "y"]
        );
        assert_eq!([key("M2", 0), key("M2", 1)], ["x#2", "x"]);
        let distinct = unique
            .iter()
            .map(|(at, key)| (at.module.as_str(), key.as_str()))
            .collect::<BTreeSet<_>>();
        assert_eq!(distinct.len(), unique.len());
    }

    fn expansion(id: &str, rows: &[&str]) -> Expansion {
        Expansion {
            id: id.to_owned(),
            rows: rows
                .iter()
                .map(|row| GeneratedRow {
                    mutation: Mutation {
                        id: (*row).to_owned(),
                        misunderstanding: String::new(),
                        expect: None,
                        edits: Vec::new(),
                    },
                    resolution: Err(InvalidMutation {
                        edit: None,
                        reason: InvalidReason::PatchRejected,
                        detail: String::new(),
                    }),
                    generated: Value::Null,
                })
                .collect(),
            summary: Value::Null,
        }
    }

    /// `--only SET` names the set's rows, and a set that expands into none still names
    /// something, so the run selects nothing rather than every mutation.
    #[test]
    fn only_a_set_selects_its_rows_and_an_empty_set_selects_nothing() {
        let sets = [expansion("g", &["g/a", "g/b"]), expansion("empty", &[])];
        let only = |ids: &[&str]| {
            selected_ids(
                &ids.iter().map(|id| (*id).to_owned()).collect::<Vec<_>>(),
                &sets,
            )
        };
        assert_eq!(only(&["g"]), ["g", "g/a", "g/b"]);
        assert_eq!(only(&["empty"]), ["empty"]);
        assert_eq!(only(&["x", "g/a"]), ["x", "g/a"]);
        assert_eq!(only(&[]), Vec::<String>::new());
    }
}
