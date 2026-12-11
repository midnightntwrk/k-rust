//! The KRS names of every rule a kink-flow document names.
//!
//! kink-flow names a sentence of the baseline by its K module and position, and often its label
//! ([`kink_flow::visit_rules`]). The emission's rule table ([`EmittedRule`]) names the same
//! sentences by K module and label, labels being unique in the emitted K, so `(module, label)`
//! names one sentence of both, and the front end adds to its object
//! `krs = {item, source_item, package, file, line, column, kind, claim_helper}` from the table.
//! `item` names the KRS item that wrote the sentence as `krs run` names it in its coverage and its
//! stop and as a stop reads it ([`krs_exec::item_spelling`]): `crate::` and its Rust path for an
//! item of the root package (`crate::plus_zero`), its library's crate name and its path for a
//! dependency's (`lang::step`), so a name copied from a document selects, as `krs run
//! --stop-before` or a corpus's `[stop]`, the item the document names. The path is the item's in
//! the source `krs expand` prints, so a function's equation is the item the expansion names after
//! the function and its branch (`crate::clamp_2` for `Clamp, branch 2`). The name is the item's,
//! shared by every sentence the item lowers to; the object the `krs` object is added to keeps the
//! sentence's label beside it, which names the sentence where the item's name does not name the
//! item alone. `source_item` is the item as the `// KRS` line above the sentence names it (with
//! a function's branch, or `local function`), and the rest its Rust position. A sentence the
//! emission wrote no `// KRS` line for (KRS generated it, no Rust item is its author) has `null`
//! there, and `null` as its `item` where its origin names no authored item.
//!
//! A document also names compiled rules by their label alone, where no baseline position is
//! known: a specification diagnostic's `rule_label` and `observing_rule_label`, the `rule` of
//! each of a run's `short_circuit_readings` (`{id, label, source, location}`, the rewrite rule
//! whose work read the operand), and the steps of a query witness (`rules`, each the rewrite
//! rule's label, else a `file:line` or a compiled id). The rule a compiled rule was compiled from
//! carries the authored sentence's label (K's compile keeps it), so where that label is one of
//! the table's the front end names it too: `krs_rule` and `krs_observing_rule` beside the two
//! labels, `krs` inside a reading's `rule`, and `krs_rules` beside a witness's steps (`null` for
//! a step it does not name). A query witness's state lists its cells by their K labels (kink-flow's
//! `evidence`, "A query witness"), and each entry whose cell the configuration declares gains
//! `krs_cell`, the cell's Rust path ([`super::cells`]), as does each part of a query
//! explanation that leaves a cell out (an entry of a row's or an obligation's `explain.parts`
//! whose `cell` is that cell's K label); its values are printed by krs-unparse over
//! the emitted K, the printer `krs run` prints configurations with (without reversing aliases), so
//! they already spell constructors as KRS does. A compiled rule with no label, or with one that
//! is not in the table, was written by no rule KRS emitted (K generates it from a production or
//! a configuration), so no Rust item is its author, and it is left as kink-flow names it; the
//! embedded k-rust-fuzz reports of a `fuzz` document are kink-flow's evidence and are left so.
//!
//! A mutation a command refuses before running it (a run row of status `invalid-mutation`, a check
//! row's refusal with no `rule`) names its offending edit by index (`edit`), and a refusal of a
//! stale anchor, such as `find-not-found` after the specification changed the text the edit
//! replaces, names the rule only inside its `detail`, by its label. Where the edit's anchor alone
//! (its `rule` and `line`, without the text it finds) still names one rule of the baseline, the
//! front end names that rule as resolution's first step addresses it: `anchor`
//! (`{module, index, label}`) on the run row and `rule` on the check row's refusal, each with its
//! `krs` object as above, so that a stale patch is reported with the KRS item and the Rust position
//! its anchor names, whatever the rule's label spells. An edit anchored by the text it finds alone
//! names no rule once that text is gone, and is left as kink-flow reports it.
//!
//! A corpus's `[stop]` names rules by KRS item or label, which the front end maps to K labels
//! before kink-flow reads them, so every document's `stop` names the labels; the front end adds
//! `krs = {items, when}` to it: each name as the corpus wrote it with the labels it selects, and,
//! under `[stop] when`, the condition as the corpus wrote it (`{function, cells, observer}`),
//! beside `stop.when`, the identity the front end resolved it to.
//! Likewise its projections' `compare` names cells by Rust path or K name, mapped to K names, and
//! every document's `result` gains the cells by path (`result.krs`, [`super::cells`]).
//!
//! A `coverage` document's guarded rules are named by KRS construct ([`super::guards`]): each
//! node of a rule item's `guard.operands` gains a `krs` object, the guard gains `krs`, its
//! authored operands, the tests KRS inserted and the pattern's `k::bits!` templates apart, and the
//! item's `krs` of a sentence with templates gains `matched_by` and `status`, which read its match
//! as the KRS pattern's. A guard the front end cannot name is listed under the document's
//! `krs.unmatched_guards` (`{sentence, label, reason}`) rather than named by a guess. kink-flow
//! derives the document's families, targets and summary from the rule items after this
//! annotation (`kink_flow::coverage::derive`), so every item id and target names the rule by its
//! KRS item (`rule:crate::plus_succ`), a requirement by the Rust text of its operand, and each
//! target carries the item's Rust position.
//!
//! A `coverage` document's syntax family is named at the KRS level ([`super::syntax`]): each
//! production item gains `krs`, the Rust path and position of the variant or struct that
//! declares it, and each value of a `k::bits!` template's field over the template's arm domain
//! is added as an item of kind `field-value`, reached where a comparable program's run bound the
//! template's binder to a value with that field value, with the encodings that reach it.
//!
//! A `coverage` document's heating items (kink-flow's rules items of kind `heating`, one per
//! argument position of a strict production) are named by the production's declaration
//! ([`super::syntax::KrsSyntax::name_heating`]): `krs = {item, field, file, line, column}`, the
//! Rust path of the variant or struct, the field the position is, and the declaration's
//! position, so the item's id is `rule:crate::Exp::Add:heat:lhs`. A context's heating item names
//! its sentence as a rule does, by the table.
//!
//! Every annotated document carries `krs.version` ([`ANNOTATION_VERSION`]), the version of how
//! its `krs` objects read, so that a reader can refuse an annotation it does not know: version 2
//! names an item as above, while the annotation before it, which carried no version, named it as
//! the `// KRS` line does (`plus_zero`, `Clamp, branch 3`), now `source_item`; version 3 adds
//! `stop.krs.when`, the condition as the corpus wrote it, which a reader of version 2 would not
//! know to read beside `stop.when`; version 4 names a `results` document's guard nodes and reads a
//! template-guarded sentence's match as its KRS pattern's, as above; version 5 annotates the
//! `coverage` document, which replaced the `results` document, whose ids, targets and counts are
//! read from the names and the grouping above; version 6 names the `coverage` document's syntax
//! family at the KRS level ([`super::syntax`]): each production by the Rust path of its
//! declaration, and the field values of every `k::bits!` template as items of their own, which
//! a reader of version 5 would count as nothing it knows; version 7 adds `observe.krs`, each
//! `[observe]` rule name as the corpus wrote it with the labels it selects and each cell by Rust
//! path with its K cell, beside `observe`, whose rules and cells are K names, which a reader of
//! version 6 would take for the corpus's own names; version 8 names the heating items of the
//! rules family by the strict production's declaration and the field of the position
//! (`krs.field`), which a reader of version 7 would read as the item's sentence alone; version 9
//! adds to the `coverage` document's syntax paths family, at a depth above 1, the joint field
//! values of every `k::bits!` template with several fields ([`super::syntax`], items of kind
//! `field-values` with `krs.parts`), which a reader of version 8 would count as nothing it
//! knows; version 10 spells each sentence of a finding's name (`data.findings[].name` and
//! `sentences[].part`, `data.assume_joined`, an argued item's standing, a refusal of a
//! `[spec] assume_joined` name) by the KRS item that wrote it (`root:crate::plus_succ,
//! crate::plus_zero#D`, kink-flow `FlowManifest::with_sentence_names`), where a reader of version
//! 9 would read a K label there. Added to 10 without a new version, since every field a reader
//! of 10 reads keeps what it denotes and only `query` documents gain the new fields, while the
//! version is also the `krs_annotation` of every `coverage` lock section: the bindings of a
//! `query` document's patterns that a KRS patterns package wrote are named by the binders of
//! their clauses (below), and each explanation part that leaves a cell out names the cell by
//! its Rust path (`krs_cell`, above).
//!
//! A `query` document's pattern compiled from a KRS patterns package (`source` `{krs, item, file,
//! line}`, [`super::patterns`]) writes each binder of its clause as a K variable of its steps
//! (`before` as `Before`). Its entry of `patterns` gains `krs_variables`, `[{k, krs, sort}]`, the
//! clause's binders by K variable, KRS name and K sort, and every binding of the pattern's
//! witnesses (a row's witness, its chain steps' and its explanation parts', an obligation's
//! explanation parts') whose `variable` is one of them gains `krs_variable`, the binder's KRS
//! name. A variable no binder names (one the emission renamed apart per part, which no author
//! named) is left as kink-flow names it.
//!
//! The table and the K are the same emission, so a labelled baseline rule with no table entry
//! means the front end cannot name it: such rules are listed under the document's
//! `krs.unnamed_rules` rather than named by a guess. That holds only of a document of this
//! command's emission, which is why `report`, which prints a document an earlier `run` wrote
//! (and named), neither builds the package nor annotates the document again.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::OnceLock;

use kink_flow::{EditAction, EditSpec, FlowManifest, MutationList, RuleRef};
use serde_json::{Map, Value, json};

/// The labels of the loaded definition's rules by `(module, index)`.
type LoadedLabels = BTreeMap<(String, u32), String>;

/// The rule each edit of each listed mutation names by its anchor alone, by mutation id and then
/// by edit index: the sentence's module and index and its label, `None` for an edit whose anchor
/// names no one rule.
type Anchors = BTreeMap<String, Vec<Option<Anchor>>>;

/// A rule an anchor names: its module, its index in the module and its label.
type Anchor = (String, u32, Option<String>);

use crate::{EmittedDefinition, EmittedRule};

/// The module-qualified form of a label `label` of a sentence of module `module`, as K stores a
/// `rule [x]:` label (`MODULE.x`); a label already qualified is unchanged.
pub(crate) fn qualified(label: &str, module: &str) -> String {
    if label.contains('.') {
        label.to_owned()
    } else {
        format!("{module}.{label}")
    }
}

/// The version of the annotation a document's `krs` objects follow, which every annotated document
/// carries as `krs.version` (module documentation). It changes when a reader of the previous
/// version would read an annotated document falsely, a field that keeps its name and changes
/// what it denotes included.
pub(crate) const ANNOTATION_VERSION: u64 = 10;

/// Every binding inside `value` (each `bindings` array's `{variable, value}` objects) whose
/// variable `names` holds gains `krs_variable`, the name `names` gives it.
fn name_witness_bindings(value: &mut Value, names: &BTreeMap<String, String>) {
    match value {
        Value::Object(object) => {
            for (key, value) in object.iter_mut() {
                if key == "bindings"
                    && let Value::Array(bindings) = value
                {
                    for binding in bindings {
                        if let Some(name) = binding["variable"].as_str().and_then(|k| names.get(k))
                        {
                            binding["krs_variable"] = json!(name);
                        }
                    }
                } else {
                    name_witness_bindings(value, names);
                }
            }
        }
        Value::Array(items) => {
            for item in items {
                name_witness_bindings(item, names);
            }
        }
        _ => {}
    }
}

/// The `krs` object of one table entry.
fn krs_value(rule: &EmittedRule) -> Value {
    json!({
        "item": rule.item,
        "source_item": rule.source_item,
        "package": rule.package,
        "file": rule.file,
        "line": rule.line,
        "column": rule.column,
        "kind": kind_name(rule.kind),
        "claim_helper": rule.claim_helper,
    })
}

/// The name a `krs` object gives a sentence kind.
const fn kind_name(kind: krs_ir::SentenceKind) -> &'static str {
    match kind {
        krs_ir::SentenceKind::Transition => "rule",
        krs_ir::SentenceKind::Equation => "equation",
        krs_ir::SentenceKind::Simplification => "simplification",
        krs_ir::SentenceKind::Alias => "alias",
        krs_ir::SentenceKind::Claim => "claim",
        krs_ir::SentenceKind::Desugar => "desugar",
        krs_ir::SentenceKind::Context => "context",
    }
}

/// The annotation of the documents of one command.
pub(crate) struct Annotator {
    /// Each table entry's `krs` object, by module-qualified label.
    by_qualified: BTreeMap<String, Value>,
    /// Each table entry's `krs` object, by label as the emission writes it.
    by_label: BTreeMap<String, Value>,
    /// Reads the labels of the loaded definition's rules, for [`Self::loaded_labels`].
    load_labels: Box<dyn Fn() -> LoadedLabels + Send + Sync>,
    /// The labels of the loaded definition's rules by `(module, index)`, read on first need: a
    /// document object that names a sentence without its label, when no other object of the
    /// document gives it.
    loaded_labels: OnceLock<LoadedLabels>,
    /// Reads the anchors of the command's mutation list, for [`Self::anchors`].
    load_anchors: Box<dyn Fn() -> Anchors + Send + Sync>,
    /// The anchors of the command's mutation list, read on first need: a row of a mutation the
    /// command refused, which names its offending edit.
    anchors: OnceLock<Anchors>,
    /// The `krs` object of the documents' `stop`: each `[stop]` name as the corpus wrote it, with
    /// the labels it selects (`items`), and the condition as written (`when`), when it has one;
    /// `None` without a stop.
    stop_items: Option<Value>,
    /// The `krs` object of the documents' `observe`: each `[observe]` rule name as the corpus
    /// wrote it, with the labels it selects (`items`), and each cell by Rust path with its K cell
    /// (`cells`); `None` without `[observe]`.
    observe_items: Option<Value>,
    /// The cells by Rust path that every document's `result` gains ([`super::cells`]).
    result_names: Option<super::cells::ResultNames>,
    /// The names of a `coverage` document's guard nodes ([`super::guards`]).
    guards: Option<super::guards::GuardNames>,
    /// The syntax family at the KRS level ([`super::syntax`]).
    syntax: Option<std::sync::Arc<super::syntax::KrsSyntax>>,
    /// The corpus's KRS patterns packages, whose clauses' binders name a query's bindings
    /// ([`super::patterns`]).
    patterns: Option<std::sync::Arc<super::patterns::KrsPackages>>,
    /// Per-label KRS metadata (`item`, `package`, `file`, `line`) for reachable `assumed_totals`
    /// and `underspecified` entries in `coverage` documents.
    assumptions: BTreeMap<String, Value>,
}

impl Annotator {
    /// The annotator of `emitted`'s documents on the corpus `manifest` binds, which loads the
    /// emitted definition when a document names a sentence by position alone, and, when a
    /// document refuses a mutation of the list at `mutations` (the command's), the edits'
    /// anchors.
    pub(crate) fn new(
        emitted: &EmittedDefinition,
        manifest: FlowManifest,
        mutations: Option<PathBuf>,
    ) -> Self {
        let anchored = manifest.clone();
        Self::from_rules(
            &emitted.rules,
            move || {
                let source = kink_flow::admit::corpus_source(&manifest);
                kink_corpus::load_source(&source)
                    .map(|loaded| {
                        kink_flow::rule_texts(&manifest, &loaded)
                            .into_iter()
                            .filter_map(|text| Some(((text.at.module, text.at.index), text.label?)))
                            .collect()
                    })
                    .unwrap_or_default()
            },
            move || {
                let Some(list) = mutations
                    .as_deref()
                    .and_then(|path| MutationList::read(path).ok())
                else {
                    return Anchors::new();
                };
                let source = kink_flow::admit::corpus_source(&anchored);
                let Ok(loaded) = kink_corpus::load_source(&source) else {
                    return Anchors::new();
                };
                list.mutations
                    .iter()
                    .map(|mutation| {
                        let anchors = mutation
                            .edits
                            .iter()
                            .map(|edit| anchored_rule(&anchored, &loaded, edit))
                            .collect();
                        (mutation.id.clone(), anchors)
                    })
                    .collect()
            },
        )
    }

    /// The annotator of the table `rules`, reading the loaded definition's labels with
    /// `load_labels` and the mutation list's anchors with `load_anchors`, each on first need.
    fn from_rules(
        rules: &[EmittedRule],
        load_labels: impl Fn() -> LoadedLabels + Send + Sync + 'static,
        load_anchors: impl Fn() -> Anchors + Send + Sync + 'static,
    ) -> Self {
        let mut by_qualified = BTreeMap::new();
        let mut by_label = BTreeMap::new();
        for rule in rules {
            let value = krs_value(rule);
            by_qualified.insert(qualified(&rule.label, &rule.module), value.clone());
            by_label.insert(rule.label.clone(), value);
        }
        Self {
            by_qualified,
            by_label,
            load_labels: Box::new(load_labels),
            loaded_labels: OnceLock::new(),
            load_anchors: Box::new(load_anchors),
            anchors: OnceLock::new(),
            stop_items: None,
            observe_items: None,
            result_names: None,
            guards: None,
            syntax: None,
            patterns: None,
            assumptions: BTreeMap::new(),
        }
    }

    /// This annotator naming the corpus's stop: `items`, the `krs` object of its `stop` (each
    /// `[stop]` name as written with the labels it selects, and the condition as written), is
    /// added to every document's `stop` as `krs`.
    pub(crate) fn naming_stop(mut self, items: Option<Value>) -> Self {
        self.stop_items = items;
        self
    }

    /// This annotator naming the corpus's observation channels: `items`, the `krs` object of its
    /// `observe` (each rule name as written with the labels it selects, each cell by Rust path
    /// with its K cell), is added to every document's `observe` as `krs`.
    pub(crate) fn naming_observe(mut self, items: Option<Value>) -> Self {
        self.observe_items = items;
        self
    }

    /// This annotator naming the compared cells by Rust path: `result.krs` in every document
    /// ([`super::cells`]).
    pub(crate) fn naming_result(mut self, names: super::cells::ResultNames) -> Self {
        self.result_names = Some(names);
        self
    }

    /// This annotator naming the guard nodes of a `coverage` document's rule items by KRS construct
    /// ([`super::guards`]).
    pub(crate) fn naming_guards(mut self, guards: super::guards::GuardNames) -> Self {
        self.guards = Some(guards);
        self
    }

    /// This annotator naming a `coverage` document's syntax family at the KRS level
    /// ([`super::syntax`]).
    pub(crate) fn naming_syntax(
        mut self,
        syntax: std::sync::Arc<super::syntax::KrsSyntax>,
    ) -> Self {
        self.syntax = Some(syntax);
        self
    }

    /// This annotator naming a `query` document's bindings of the patterns of the corpus's KRS
    /// patterns packages by the binders their clauses write ([`Self::name_bindings`]).
    pub(crate) fn naming_patterns(
        mut self,
        patterns: std::sync::Arc<super::patterns::KrsPackages>,
    ) -> Self {
        self.patterns = Some(patterns);
        self
    }

    /// This annotator enriching `coverage` documents' `assumptions` entries (`assumed_totals` and
    /// `underspecified`) with Rust item path, package, file, and line.
    pub(crate) fn naming_assumptions(mut self, assumptions: BTreeMap<String, Value>) -> Self {
        self.assumptions = assumptions;
        self
    }

    /// Name the bindings of each pattern a `query` document compiled from a KRS patterns package
    /// (an entry of `patterns` whose `source` is `{krs, item, file, line}`) by the binders its
    /// clause writes (module documentation): the entry gains `krs_variables` (`[{k, krs, sort}]`,
    /// each binder by its K variable, its KRS name and its K sort), and every binding of a
    /// witness of the pattern (a row's, and a step's and an explanation's within it, and an
    /// obligation's explanations') whose variable is one of them gains `krs_variable`, its KRS
    /// name. A variable the clause names no binder of (a part's own, which no author named) is
    /// left as kink-flow names it.
    fn name_bindings(&self, document: &mut Value) {
        let Some(packages) = &self.patterns else {
            return;
        };
        let mut binders = BTreeMap::<String, BTreeMap<String, String>>::new();
        for entry in document["patterns"].as_array_mut().into_iter().flatten() {
            let (Some(id), Some(package), Some(item)) = (
                entry["id"].as_str().map(str::to_owned),
                entry["source"]["krs"].as_str(),
                entry["source"]["item"].as_str(),
            ) else {
                continue;
            };
            let Some(variables) = packages.binders(package, item) else {
                continue;
            };
            entry["krs_variables"] = variables
                .iter()
                .map(
                    |variable| json!({"k": variable.k, "krs": variable.krs, "sort": variable.sort}),
                )
                .collect();
            binders.insert(
                id,
                variables
                    .iter()
                    .map(|variable| (variable.k.clone(), variable.krs.clone()))
                    .collect(),
            );
        }
        if binders.is_empty() {
            return;
        }
        for (list, key) in [("rows", "pattern"), ("obligations", "id")] {
            for object in document[list].as_array_mut().into_iter().flatten() {
                if let Some(names) = object[key].as_str().and_then(|id| binders.get(id)) {
                    name_witness_bindings(object, names);
                }
            }
        }
    }

    /// The table's `krs` object of a sentence of `module` stored with `label` (bare or
    /// qualified).
    fn sentence(&self, module: &str, label: &str) -> Option<&Value> {
        self.by_qualified.get(&qualified(label, module))
    }

    /// The table's `krs` object of a compiled rule labelled `label`, whose module is unknown.
    fn labelled(&self, label: &str) -> Option<&Value> {
        self.by_label
            .get(label)
            .or_else(|| self.by_qualified.get(label))
    }

    /// The label of the loaded definition's rule at `(module, index)`.
    fn loaded_label(&self, module: &str, index: u32) -> Option<String> {
        self.loaded_labels
            .get_or_init(|| (self.load_labels)())
            .get(&(module.to_owned(), index))
            .cloned()
    }

    /// The rule edit `edit` of the mutation `id` names by its anchor alone, as a document object
    /// names a sentence.
    fn anchor(&self, id: &str, edit: u64) -> Option<Value> {
        let anchors = self.anchors.get_or_init(|| (self.load_anchors)());
        let edit = usize::try_from(edit).ok()?;
        let (module, index, label) = anchors.get(id)?.get(edit)?.as_ref()?;
        Some(json!({"module": module, "index": index, "label": label}))
    }

    /// Name the rule of each refused mutation's offending edit by its anchor (module
    /// documentation): a run row's `anchor`, a check row's refusal's `rule` where it has none.
    fn anchor_refused_edits(&self, document: &mut Value) {
        let Some(Value::Array(rows)) = document.get_mut("mutations") else {
            return;
        };
        for row in rows {
            let Some(row) = row.as_object_mut() else {
                continue;
            };
            let Some(id) = row.get("id").and_then(Value::as_str).map(str::to_owned) else {
                continue;
            };
            let edit_of = |object: &Map<String, Value>| object.get("edit").and_then(Value::as_u64);
            if row.get("status").and_then(Value::as_str)
                == Some(kink_flow::search::INVALID_MUTATION)
                && !row.contains_key("anchor")
                && let Some(anchor) = edit_of(row).and_then(|edit| self.anchor(&id, edit))
            {
                row.insert("anchor".into(), anchor);
            }
            if let Some(Value::Array(refusals)) = row.get_mut("refusals") {
                for refusal in refusals {
                    let Some(refusal) = refusal.as_object_mut() else {
                        continue;
                    };
                    if refusal.get("rule") == Some(&Value::Null)
                        && let Some(anchor) =
                            edit_of(refusal).and_then(|edit| self.anchor(&id, edit))
                    {
                        refusal.insert("rule".into(), anchor);
                    }
                }
            }
        }
    }

    /// Add the KRS names to every rule `document` names (module documentation). Applying it
    /// twice gives what applying it once does.
    pub(crate) fn annotate(&self, document: &mut Value) {
        self.anchor_refused_edits(document);
        if let (Some(items), Some(stop)) = (
            &self.stop_items,
            document.get_mut("stop").and_then(Value::as_object_mut),
        ) {
            stop.insert("krs".into(), items.clone());
        }
        if let (Some(items), Some(observe)) = (
            &self.observe_items,
            document.get_mut("observe").and_then(Value::as_object_mut),
        ) {
            observe.insert("krs".into(), items.clone());
        }
        if let Some(names) = &self.result_names {
            names.annotate(document);
        }
        if !self.assumptions.is_empty()
            && let Some(assumptions) = document
                .get_mut("assumptions")
                .and_then(Value::as_object_mut)
        {
            for key in ["assumed_totals", "underspecified"] {
                if let Some(Value::Array(entries)) = assumptions.get_mut(key) {
                    for entry in entries {
                        if let Some(meta) = entry["label"]
                            .as_str()
                            .and_then(|label| self.assumptions.get(label))
                            && let Some(obj) = entry.as_object_mut()
                        {
                            for (field, value) in meta.as_object().into_iter().flatten() {
                                obj.insert(field.clone(), value.clone());
                            }
                        }
                    }
                }
            }
        }
        self.name_bindings(document);
        let mut unnamed = Vec::new();
        let mut unmatched_guards = Vec::new();
        let programs = document["programs"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|program| program["id"].as_str().map(str::to_owned))
            .collect::<Vec<_>>();
        kink_flow::visit_rules(document, &mut |rule: &RuleRef, object| {
            let label = rule
                .label
                .clone()
                .or_else(|| self.loaded_label(&rule.at.module, rule.at.index));
            // A sentence with no label is no rule KRS emitted (every one it emits has one).
            let Some(label) = label else {
                return;
            };
            match self.sentence(&rule.at.module, &label) {
                Some(krs) => {
                    object.insert("krs".into(), krs.clone());
                    if let Some(guards) = &self.guards
                        && let Err(reason) = guards.name(object, &rule.at.module, &label, &programs)
                    {
                        unmatched_guards.push(json!({
                            "sentence": format!("{}#{}", rule.at.module, rule.at.index),
                            "label": label,
                            "reason": reason,
                        }));
                    }
                }
                None => unnamed.push(json!({
                    "sentence": format!("{}#{}", rule.at.module, rule.at.index),
                    "label": label,
                })),
            }
        });
        self.annotate_labels(document);
        // After the rules: a field value's target reads its sentence's `krs.matched_by`.
        if let Some(syntax) = &self.syntax {
            syntax.name_heating(document);
            syntax.annotate(document);
        }
        unnamed.sort_by_key(ToString::to_string);
        unnamed.dedup();
        unmatched_guards.sort_by_key(ToString::to_string);
        unmatched_guards.dedup();
        if let Some(top) = document.as_object_mut() {
            let mut krs = Map::new();
            krs.insert("version".into(), json!(ANNOTATION_VERSION));
            if !unnamed.is_empty() {
                krs.insert("unnamed_rules".into(), json!(unnamed));
            }
            if !unmatched_guards.is_empty() {
                krs.insert("unmatched_guards".into(), json!(unmatched_guards));
            }
            top.insert("krs".into(), Value::Object(krs));
        }
    }

    /// The objects that name a compiled rule by label alone (module documentation).
    fn annotate_labels(&self, value: &mut Value) {
        match value {
            Value::Object(object) => {
                for value in object.values_mut() {
                    self.annotate_labels(value);
                }
                self.label_keys(object);
            }
            Value::Array(values) => {
                for value in values {
                    self.annotate_labels(value);
                }
            }
            _ => {}
        }
    }

    fn label_keys(&self, object: &mut Map<String, Value>) {
        for (key, added) in [
            ("rule_label", "krs_rule"),
            ("observing_rule_label", "krs_observing_rule"),
        ] {
            let found = object
                .get(key)
                .and_then(Value::as_str)
                .and_then(|label| self.labelled(label))
                .cloned();
            if let Some(found) = found {
                object.insert(added.into(), found);
            }
        }
        // A run's short-circuit readings: each names the rule whose work read the operand.
        if let Some(Value::Array(readings)) = object.get_mut("short_circuit_readings") {
            for reading in readings {
                let Some(Value::Object(rule)) = reading.get_mut("rule") else {
                    continue;
                };
                let found = rule
                    .get("label")
                    .and_then(Value::as_str)
                    .and_then(|label| self.labelled(label))
                    .cloned();
                if let Some(found) = found {
                    rule.insert("krs".into(), found);
                }
            }
        }
        // A query witness: its depth, its state's rendering and the labels of its steps.
        if object.contains_key("depth")
            && object.contains_key("rendering")
            && let Some(Value::Array(steps)) = object.get("rules")
        {
            let named = steps
                .iter()
                .map(|step| {
                    step.as_str()
                        .and_then(|label| self.labelled(label))
                        .cloned()
                        .unwrap_or(Value::Null)
                })
                .collect::<Vec<_>>();
            object.insert("krs_rules".into(), Value::Array(named));
        }
        // A query witness's cells (kink-flow's `evidence`, "A query witness"), each listed by its
        // K labels: the cell by its Rust path, where the configuration declares it.
        if object.contains_key("depth")
            && object.contains_key("rendering")
            && let Some(Value::Array(cells)) = object
                .get_mut("state")
                .and_then(|state| state.get_mut("cells"))
        {
            for cell in cells.iter_mut().filter_map(Value::as_object_mut) {
                let path = cell
                    .get("path")
                    .and_then(Value::as_array)
                    .and_then(|path| path.last())
                    .and_then(Value::as_str)
                    .and_then(|label| self.cell_path(label));
                if let Some(path) = path {
                    cell.insert("krs_cell".into(), json!(path));
                }
            }
        }
        // A query explanation (a row's or an obligation's `explain`): each part that leaves a
        // cell out names it by its K label (`cell`), and gains the cell's Rust path as a witness's
        // cell does.
        if let Some(Value::Array(parts)) = object
            .get_mut("explain")
            .and_then(|explain| explain.get_mut("parts"))
        {
            for part in parts.iter_mut().filter_map(Value::as_object_mut) {
                let path = part
                    .get("cell")
                    .and_then(Value::as_str)
                    .and_then(|label| self.cell_path(label));
                if let Some(path) = path {
                    part.insert("krs_cell".into(), json!(path));
                }
            }
        }
    }

    /// The Rust path of the cell a document names by its K label `label` (`<k>`), where the
    /// configuration declares it ([`super::cells`]).
    fn cell_path(&self, label: &str) -> Option<String> {
        let name = label.strip_prefix('<')?.strip_suffix('>')?;
        self.result_names.as_ref()?.path_of(name).map(str::to_owned)
    }
}

/// The rule `edit` names by its anchor alone, its `rule` and `line` without the text it finds:
/// `None` for an edit anchored by that text alone, or whose anchor names no one rule.
fn anchored_rule(
    manifest: &FlowManifest,
    loaded: &kink_corpus::LoadedSource,
    edit: &EditSpec,
) -> Option<Anchor> {
    if edit.rule.is_none() && edit.line.is_none() {
        return None;
    }
    let anchor = EditSpec {
        action: EditAction::Delete,
        ..edit.clone()
    };
    let (at, label) = kink_flow::addressed_rule(manifest, loaded, &anchor)?;
    Some((at.module, at.index, label))
}

#[cfg(test)]
mod tests {
    use super::{ANNOTATION_VERSION, Annotator};
    use crate::EmittedRule;
    use serde_json::{Value, json};
    use std::collections::BTreeMap;

    fn rule(label: &str, item: &str, line: u32) -> EmittedRule {
        EmittedRule {
            module: "NAT".into(),
            label: label.into(),
            kind: krs_ir::SentenceKind::Equation,
            item: Some(format!("crate::{item}")),
            source_item: Some(item.into()),
            package: Some("story-plus".into()),
            file: Some("src/lib.rs".into()),
            line: Some(line),
            column: Some(1),
            claim_helper: false,
        }
    }

    /// The annotator of the story's two equations; the loaded definition's labels name the
    /// sentence `NAT#7` `nat--plus_succ`.
    /// The mutation list's anchors name, for `plus/c`, edit 0 by its rule `NAT#7` and edit 1 by
    /// nothing (an edit anchored by the text it finds alone).
    fn annotator() -> Annotator {
        Annotator::from_rules(
            &[
                rule("nat--plus_zero", "plus_zero", 32),
                rule("nat--plus_succ", "plus_succ", 38),
            ],
            || BTreeMap::from([(("NAT".to_owned(), 7), "nat--plus_succ".to_owned())]),
            || {
                BTreeMap::from([(
                    "plus/c".to_owned(),
                    vec![
                        Some(("NAT".to_owned(), 7, Some("nat--plus_succ".to_owned()))),
                        None,
                    ],
                )])
            },
        )
    }

    fn item(value: &Value) -> &Value {
        &value["krs"]["item"]
    }

    #[test]
    fn compiled_rules_named_by_label_alone_gain_their_items() {
        let mut document = json!({
            "diagnostics": [{
                "rule_label": "nat--plus_zero",
                "observing_rule_label": "NAT.nat--plus_succ",
            }, {
                "rule_label": "generated-by-k",
            }],
            "short_circuit_readings": [
                {"rule": {"id": "r1", "label": "nat--plus_zero", "source": null, "location": null}},
                {"rule": {"id": "r2", "label": "elsewhere", "source": null, "location": null}},
                {"rule": null},
            ],
            "witness": {"depth": 2, "rendering": "..", "rules": ["nat--plus_succ", "src/x.k:3"]},
        });
        annotator().annotate(&mut document);
        let diagnostic = &document["diagnostics"][0];
        assert_eq!(diagnostic["krs_rule"]["item"], "crate::plus_zero");
        assert_eq!(diagnostic["krs_rule"]["source_item"], "plus_zero");
        assert_eq!(diagnostic["krs_observing_rule"]["item"], "crate::plus_succ");
        assert_eq!(diagnostic["krs_observing_rule"]["line"], 38);
        assert!(document["diagnostics"][1].get("krs_rule").is_none());
        let readings = &document["short_circuit_readings"];
        assert_eq!(item(&readings[0]["rule"]), "crate::plus_zero");
        assert!(readings[1]["rule"].get("krs").is_none());
        assert_eq!(readings[2]["rule"], Value::Null);
        let steps = &document["witness"]["krs_rules"];
        assert_eq!(steps[0]["item"], "crate::plus_succ");
        assert_eq!(steps[1], Value::Null);
        assert_eq!(document["krs"], json!({"version": ANNOTATION_VERSION}));
    }

    #[test]
    fn a_labelled_rule_the_table_lacks_is_listed_unnamed() {
        let mut document = json!({
            "rules": [
                {"module": "NAT", "index": 3, "label": "nat--plus_zero"},
                {"module": "NAT", "index": 7},
                {"module": "NAT", "index": 9, "label": "nat--gone"},
                {"module": "NAT", "index": 11},
            ],
        });
        let annotator = annotator();
        annotator.annotate(&mut document);
        let rules = &document["rules"];
        assert_eq!(item(&rules[0]), "crate::plus_zero");
        // No object of the document labels NAT#7; the loaded definition does.
        assert_eq!(item(&rules[1]), "crate::plus_succ");
        assert!(rules[2].get("krs").is_none());
        // A sentence with no label anywhere is no rule KRS emitted, and is not listed.
        assert!(rules[3].get("krs").is_none());
        assert_eq!(
            document["krs"],
            json!({
                "version": ANNOTATION_VERSION,
                "unnamed_rules": [{"sentence": "NAT#9", "label": "nat--gone"}],
            })
        );
        let once = document.clone();
        annotator.annotate(&mut document);
        assert_eq!(document, once);
    }

    /// A refused mutation's offending edit is named by the rule its anchor names, with its item:
    /// on a run row as `anchor`, on a check row's refusal as its `rule`.
    #[test]
    fn a_refused_edit_is_named_by_its_anchor() {
        let stale = |edit: u64| {
            json!({
                "id": "plus/c",
                "status": "invalid-mutation",
                "reason": "find-not-found",
                "edit": edit,
                "refusals": [
                    {"reason": "find-not-found", "edit": edit, "rule": null},
                    {"reason": "generated-only", "edit": edit, "rule": {"module": "NAT", "index": 3, "label": "nat--plus_zero"}},
                ],
            })
        };
        let mut document = json!({
            "mutations": [stale(0), stale(1), {"id": "plus/a", "status": "killed", "edit": 0}],
        });
        let annotator = annotator();
        annotator.annotate(&mut document);
        let rows = &document["mutations"];
        assert_eq!(item(&rows[0]["anchor"]), "crate::plus_succ");
        assert_eq!(rows[0]["anchor"]["label"], "nat--plus_succ");
        assert_eq!(item(&rows[0]["refusals"][0]["rule"]), "crate::plus_succ");
        // A refusal that names its rule keeps it.
        assert_eq!(item(&rows[0]["refusals"][1]["rule"]), "crate::plus_zero");
        // An edit whose anchor names no rule, and a mutation that ran, gain nothing.
        assert!(rows[1].get("anchor").is_none());
        assert_eq!(rows[1]["refusals"][0]["rule"], Value::Null);
        assert!(rows[2].get("anchor").is_none());
        let once = document.clone();
        annotator.annotate(&mut document);
        assert_eq!(document, once);
    }

    #[test]
    fn assumptions_entries_are_enriched_idempotently() {
        let mut names = BTreeMap::new();
        names.insert(
            "at9".to_owned(),
            json!({
                "item": "crate::At9",
                "package": "demo",
                "file": "src/lib.rs",
                "line": 42,
            }),
        );
        names.insert(
            "decode".to_owned(),
            json!({
                "item": "crate::Decode",
                "package": "demo",
                "file": "src/lib.rs",
                "line": 88,
            }),
        );
        let annotator = annotator().naming_assumptions(names);
        let mut document = json!({
            "assumptions": {
                "counts": {"assumed_totals": 1, "underspecified": 1},
                "assumed_totals": [{"label": "at9", "reason": "memory holds key 9"}],
                "underspecified": [{"label": "decode", "reason": "valid opcodes only"}],
            }
        });
        annotator.annotate(&mut document);
        assert_eq!(document["assumptions"]["assumed_totals"][0]["item"], "crate::At9");
        assert_eq!(document["assumptions"]["assumed_totals"][0]["package"], "demo");
        assert_eq!(document["assumptions"]["assumed_totals"][0]["file"], "src/lib.rs");
        assert_eq!(document["assumptions"]["assumed_totals"][0]["line"], 42);
        assert_eq!(document["assumptions"]["underspecified"][0]["item"], "crate::Decode");
        assert_eq!(document["assumptions"]["underspecified"][0]["line"], 88);
        let once = document.clone();
        annotator.annotate(&mut document);
        assert_eq!(document, once);
    }
}
