//! The rule windows family (depth above 1; module documentation of [`crate::coverage`], "Rule
//! windows"): its universe, read from the definition's may-follow graph before any program runs,
//! its items before [`super::derive`] names them, and their derived part.

use super::{
    FIRED, HEATING, RULE, WAIVED, at_of, ids, listed, measure, position, rule_status, without,
};
use crate::results::{BaselineRunner, ProgramRow};
use k_rust::definition::Sentence;
use kink_native::coverage::MayFollow;
use kink_patch::SentenceRef;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// The status of a window some comparable program's run took.
pub const COVERED: &str = "covered";
/// The status of a window no comparable program's run took.
pub const OPEN: &str = "open";
/// The kind of a rule windows item.
pub const WINDOW: &str = "window";

/// The universe of the rule windows family of depth `depth`: the may-follow graph of the
/// specification's authored rewrite rules (kink-native `coverage::may_follow`), restricted to the
/// authored `rule` sentences in the scope every family shares ([`super::scope::Scope`]), the
/// rules a window of the family may start at (its roots: the rules the family's own `scope`
/// selects, every node without one), and the number of its windows of each length `2..=depth`.
/// All are functions of the definition, the front end's marks and the manifest, computed before
/// any program runs; the windows are counted, never enumerated.
pub(super) struct Universe {
    graph: MayFollow,
    nodes: BTreeSet<SentenceRef>,
    roots: BTreeSet<SentenceRef>,
    /// The number of windows of each length from 2, saturating.
    by_length: Vec<u64>,
}

impl Universe {
    /// The universe of `spec` at `depth` under `scope`, its roots the nodes `root` selects, or
    /// why the definition could not be read.
    pub(super) fn of(
        spec: &crate::admit::AdmittedSpec,
        scope: &super::scope::Scope<'_>,
        depth: usize,
        root: impl Fn(&SentenceRef, &Sentence) -> bool,
    ) -> Result<Self, String> {
        let definition = spec.definition.as_ref().map_err(Clone::clone)?;
        let authors = kink_native::coverage::RuleAuthors::of(&spec.compiled);
        let graph = kink_native::coverage::may_follow(definition, &authors);
        let mut roots = BTreeSet::new();
        let nodes = graph
            .sentences()
            .filter(|at| {
                spec.loaded.baseline.sentence(at).is_some_and(|sentence| {
                    let node = matches!(sentence, Sentence::Rule { .. })
                        && scope.excludes(at, sentence).is_none();
                    if node && root(at, sentence) {
                        roots.insert((*at).clone());
                    }
                    node
                })
            })
            .cloned()
            .collect::<BTreeSet<_>>();
        let order = nodes.iter().collect::<Vec<_>>();
        let by_length = walks_by_length(
            &order,
            |at| {
                graph
                    .successors(at)
                    .iter()
                    .filter(|next| nodes.contains(*next))
                    .collect()
            },
            |at| roots.contains(at),
            depth,
        );
        Ok(Self {
            graph,
            nodes,
            roots,
            by_length,
        })
    }

    /// The number of roots: the rules the family's scope selects.
    pub(super) fn roots(&self) -> usize {
        self.roots.len()
    }

    /// The edges between nodes.
    fn edges(&self) -> usize {
        self.nodes
            .iter()
            .map(|at| {
                self.graph
                    .successors(at)
                    .iter()
                    .filter(|next| self.nodes.contains(*next))
                    .count()
            })
            .sum()
    }

    /// The number of windows of each length `2..=depth` that contain some window of `patterns`
    /// (each a rule, or a window, as consecutive rules), saturating: every window of the universe
    /// less those that avoid every pattern, counted by walking the graph with, at each node, the
    /// longest end of the walk that begins a pattern (the patterns' automaton), so in time linear
    /// in the depth, the edges and the patterns' length, whatever the number of windows.
    fn containing_by_length(&self, depth: usize, patterns: &[Vec<SentenceRef>]) -> Vec<u64> {
        if patterns.is_empty() {
            return vec![0; depth.saturating_sub(1)];
        }
        // The automaton's states: every proper beginning of a pattern, the empty one first.
        let mut states = vec![Vec::<SentenceRef>::new()];
        for pattern in patterns {
            for end in 1..pattern.len() {
                if !states.iter().any(|state| state[..] == pattern[..end]) {
                    states.push(pattern[..end].to_vec());
                }
            }
        }
        let in_patterns = patterns.iter().flatten().collect::<BTreeSet<_>>();
        // The state after `node`, or `None` where the walk now ends with a pattern.
        let step = |state: usize, node: &SentenceRef| -> Option<usize> {
            if !in_patterns.contains(node) {
                return Some(0);
            }
            let mut walk = states[state].clone();
            walk.push(node.clone());
            if patterns.iter().any(|pattern| walk.ends_with(pattern)) {
                return None;
            }
            (0..=walk.len())
                .find_map(|cut| states.iter().position(|state| state[..] == walk[cut..]))
        };
        let mut level = BTreeMap::<(&SentenceRef, usize), u64>::new();
        for root in &self.roots {
            if let Some(state) = step(0, root) {
                let count = level.entry((root, state)).or_default();
                *count = count.saturating_add(1);
            }
        }
        let mut by_length = Vec::new();
        for index in 0..depth.saturating_sub(1) {
            let mut next = BTreeMap::<(&SentenceRef, usize), u64>::new();
            for ((node, state), walks) in &level {
                for successor in self
                    .graph
                    .successors(node)
                    .iter()
                    .filter(|next| self.nodes.contains(*next))
                {
                    if let Some(state) = step(*state, successor) {
                        let count = next.entry((successor, state)).or_default();
                        *count = count.saturating_add(*walks);
                    }
                }
            }
            let avoiding = next
                .values()
                .fold(0_u64, |sum, walks| sum.saturating_add(*walks));
            let total = self.by_length.get(index).copied().unwrap_or(0);
            by_length.push(total.saturating_sub(avoiding));
            level = next;
        }
        by_length
    }

    /// Whether `window` is a window of the universe of depth `depth`: of length `2..=depth`, at a
    /// root, each rule a node that may follow the one before.
    fn holds(&self, window: &[SentenceRef], depth: usize) -> bool {
        (2..=depth).contains(&window.len())
            && self.roots.contains(&window[0])
            && window.iter().all(|at| self.nodes.contains(at))
            && window
                .windows(2)
                .all(|pair| self.graph.successors(&pair[0]).contains(&pair[1]))
    }

    /// The window of the universe of depth `depth` an item id names (`window:<rule>,<rule>,...`,
    /// each rule by its name in `names`), or `None`. The id is read by walking the graph from
    /// each root whose name starts it, so a name holding a comma is read as the walk allows.
    pub(super) fn resolve(
        &self,
        id: &str,
        names: &BTreeMap<SentenceRef, String>,
        depth: usize,
    ) -> Option<Vec<SentenceRef>> {
        fn walk(
            universe: &Universe,
            names: &BTreeMap<SentenceRef, String>,
            rest: &str,
            window: &mut Vec<SentenceRef>,
            depth: usize,
        ) -> bool {
            let candidates = match window.last() {
                None => universe.roots.iter().collect::<Vec<_>>(),
                Some(last) => universe
                    .graph
                    .successors(last)
                    .iter()
                    .filter(|next| universe.nodes.contains(*next))
                    .collect(),
            };
            for at in candidates {
                let Some(after) = names
                    .get(at)
                    .and_then(|name| rest.strip_prefix(name.as_str()))
                else {
                    continue;
                };
                window.push(at.clone());
                if after.is_empty() && window.len() >= 2 {
                    return true;
                }
                if window.len() < depth
                    && let Some(after) = after.strip_prefix(',')
                    && walk(universe, names, after, window, depth)
                {
                    return true;
                }
                window.pop();
            }
            false
        }
        let rest = id.strip_prefix("window:")?;
        let mut window = Vec::new();
        walk(self, names, rest, &mut window, depth).then_some(window)
    }
}

/// The number of walks of each length `2..=depth` of the graph whose nodes are `nodes` and whose
/// edges `successors` gives (each successor once per edge), that start at a node `root` selects,
/// saturating: the size of a deep family's universe, counted by the walks of each length from
/// every node, so in time linear in the depth and the edges, whatever the number of walks.
pub(super) fn walks_by_length<'n, N: Ord>(
    nodes: &[&'n N],
    successors: impl Fn(&N) -> Vec<&'n N>,
    root: impl Fn(&N) -> bool,
    depth: usize,
) -> Vec<u64> {
    walks_from(nodes, successors, depth)
        .iter()
        .skip(1)
        .map(|from| {
            from.iter()
                .filter(|(node, _)| root(node))
                .fold(0_u64, |sum, (_, walks)| sum.saturating_add(*walks))
        })
        .collect()
}

/// Per node, the number of walks of `k` nodes that start at it, for `k` = 1 to `depth` (index
/// `k - 1`), saturating, the edges being those `successors` gives (each once per edge).
pub(super) fn walks_from<'n, N: Ord>(
    nodes: &[&'n N],
    successors: impl Fn(&N) -> Vec<&'n N>,
    depth: usize,
) -> Vec<BTreeMap<&'n N, u64>> {
    let mut from = vec![
        nodes
            .iter()
            .map(|node| (*node, 1_u64))
            .collect::<BTreeMap<_, _>>(),
    ];
    for _ in 2..=depth {
        let last = from.last().expect("walks of one node");
        let next = nodes
            .iter()
            .map(|node| {
                let walks = successors(node)
                    .into_iter()
                    .filter_map(|next| last.get(next))
                    .fold(0_u64, |sum, walks| sum.saturating_add(*walks));
                (*node, walks)
            })
            .collect();
        from.push(next);
    }
    from
}

/// A deep family's `waived_by_length` member (`{"2": n, ...}`), from its counts by length from 2.
pub(super) fn length_counts(by_length: &[u64]) -> Value {
    Value::Object(
        by_length
            .iter()
            .enumerate()
            .map(|(index, count)| ((index + 2).to_string(), json!(count)))
            .collect(),
    )
}

/// A deep family's `obligations_by_length` and `saturated` members: the universe's number of
/// items of each length from 2 (`{"2": n, ...}`), and whether a count reached the largest number
/// the walk count holds, in which case the counts are lower bounds.
pub(super) fn universe_counts(by_length: &[u64]) -> (Value, bool) {
    let counts = by_length
        .iter()
        .enumerate()
        .map(|(index, count)| ((index + 2).to_string(), json!(count)))
        .collect::<Map<_, _>>();
    let total = by_length
        .iter()
        .fold(0_u64, |sum, count| sum.saturating_add(*count));
    (Value::Object(counts), total == u64::MAX)
}

/// The parts a waiver names that can waive a deep family's items, each by the waiver's item id:
/// for the rule windows, its rules and its windows; for the syntax paths, its productions (in
/// `rules`'s place, by symbol) and its paths. Resolved from the waivers' items alone; whether a
/// part is open is the family's to read.
#[derive(Default)]
pub(super) struct Parts {
    pub(super) rules: Vec<(String, SentenceRef)>,
    pub(super) windows: Vec<(String, Vec<SentenceRef>)>,
    pub(super) productions: Vec<(String, String)>,
    pub(super) paths: Vec<(String, super::paths::Path)>,
}

/// The value of a sentence a window item names: `{module, index}`.
fn sentence(at: &SentenceRef) -> Value {
    json!({"module": at.module, "index": at.index})
}

/// The rule windows family before [`derive`] (module documentation of [`crate::coverage`], "Rule
/// windows"), from `universe`, the comparable programs' records (`rows`, in manifest order), the
/// rules family's items as the front end annotated them (`rules`), which give the node order
/// (sentence order) and which single rules are covered (fired), the windows the manifest's
/// waivers and their cites name (`named`, each a window of the universe) and the most items the
/// family lists (`max`, the family's `max_obligations`).
///
/// The universe is counted, not listed (`obligations_by_length`). The items are the windows of
/// the universe that are covered, those on the frontier (not covered, while the window of its
/// first `length - 1` rules is, a single rule being covered when it fired), and those `named`
/// lists, each once, by length then in the rules' order: every one is bounded by the records or
/// the manifest, not by the universe. Each item has its `rules` (`{module, index}` each), its
/// `length`, the comparable programs whose record holds it (`covered_by`) and the others
/// (`uncounted`), whether it is on the frontier (`frontier`), and, on the frontier, `pattern`:
/// the configuration a step of its last rule but one can leave that its last rule can match
/// (kink-native `MayFollow::unified`), printed as K, or null where the printer cannot print it.
/// `outside_universe` lists the windows of the roots a comparable program's record holds that
/// the graph does not: the graph is an over-approximation, so the list is empty unless it failed,
/// and its windows are not counted. A window whose first rule is no root is out of the family's
/// scope, and neither listed nor counted.
#[allow(clippy::too_many_arguments)]
pub(super) fn family(
    universe: &Universe,
    depth: usize,
    rows: &[ProgramRow],
    programs: &[crate::manifest::Program],
    rules: &[Value],
    runner: &BaselineRunner<'_>,
    named: &BTreeSet<Vec<SentenceRef>>,
    parts: &Parts,
    max: u64,
) -> Value {
    let order = rules
        .iter()
        .filter(|rule| rule["kind"] != HEATING)
        .filter_map(at_of)
        .filter(|at| universe.nodes.contains(at))
        .collect::<Vec<_>>();
    let position_of = order
        .iter()
        .enumerate()
        .map(|(index, at)| (at.clone(), index))
        .collect::<BTreeMap<_, _>>();
    let fired = rules
        .iter()
        .filter(|rule| rule["kind"] != HEATING && rule_status(rule) == Some(FIRED))
        .filter_map(at_of)
        .collect::<BTreeSet<_>>();
    // Per window the records hold, the comparable programs and then the others.
    let mut taken = BTreeMap::<Vec<SentenceRef>, [Vec<&str>; 2]>::new();
    for (program, row) in programs.iter().zip(rows) {
        let Some(record) = &row.record else {
            continue;
        };
        let slot = usize::from(!row.covers());
        for window in record["coverage"]["windows"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let window = window
                .as_array()
                .into_iter()
                .flatten()
                .map(at_of)
                .collect::<Option<Vec<_>>>();
            let Some(window) = window.filter(|window| (2..=depth).contains(&window.len())) else {
                continue;
            };
            let lists = taken.entry(window).or_default();
            if !lists[slot].contains(&program.id.as_str()) {
                lists[slot].push(&program.id);
            }
        }
    }
    let covered = |window: &[SentenceRef]| {
        if window.len() == 1 {
            fired.contains(&window[0])
        } else {
            taken.get(window).is_some_and(|lists| !lists[0].is_empty())
        }
    };
    // The listed windows by their key, the length then the rules' positions: the order in which
    // the universe's windows would be walked, a window's extensions after it.
    let key = |window: &[SentenceRef]| {
        window
            .iter()
            .map(|at| position_of.get(at).copied())
            .collect::<Option<Vec<_>>>()
            .map(|positions| (window.len(), positions))
    };
    let mut listed = BTreeMap::<(usize, Vec<usize>), Vec<SentenceRef>>::new();
    let mut list = |window: Vec<SentenceRef>| {
        if let Some(key) = key(&window) {
            listed.entry(key).or_insert(window);
        }
    };
    let held = taken
        .iter()
        .filter(|(window, lists)| !lists[0].is_empty() && universe.holds(window, depth))
        .map(|(window, _)| window.clone())
        .collect::<Vec<_>>();
    // The frontier: each covered prefix shorter than the depth (a fired root, or a covered
    // window) extended by each rule that may follow it, where the extension is not covered.
    let prefixes = order
        .iter()
        .filter(|at| universe.roots.contains(*at) && fired.contains(*at))
        .map(|at| vec![at.clone()])
        .chain(held.iter().filter(|window| window.len() < depth).cloned())
        .collect::<Vec<_>>();
    for prefix in &prefixes {
        let last = prefix.last().expect("a window has a rule");
        for successor in order
            .iter()
            .filter(|at| universe.graph.successors(last).contains(*at))
        {
            let mut window = prefix.clone();
            window.push(successor.clone());
            if !covered(&window) {
                list(window);
            }
        }
    }
    for window in held {
        list(window);
    }
    for window in named {
        list(window.clone());
    }
    let mut patterns = BTreeMap::<(SentenceRef, SentenceRef), Value>::new();
    let items = listed
        .into_values()
        .map(|window| {
            let [covered_by, uncounted] = taken.get(&window).cloned().unwrap_or_default();
            let (prefix, last) = window.split_at(window.len() - 1);
            let frontier = covered_by.is_empty() && covered(prefix);
            let pattern = if frontier {
                let before = prefix.last().expect("a window has two rules");
                patterns
                    .entry((before.clone(), last[0].clone()))
                    .or_insert_with(|| {
                        universe
                            .graph
                            .unified(before, &last[0])
                            .map(|pattern| runner.end_reader().print(&pattern, usize::MAX))
                            .filter(|printed| printed["rendering"] == "k")
                            .map_or(Value::Null, |printed| printed["text"].clone())
                    })
                    .clone()
            } else {
                Value::Null
            };
            json!({
                "kind": WINDOW,
                "length": window.len(),
                "rules": window.iter().map(sentence).collect::<Vec<_>>(),
                "covered_by": covered_by,
                "uncounted": uncounted,
                "frontier": frontier,
                "pattern": pattern,
            })
        })
        .collect::<Vec<_>>();
    let outside = taken
        .iter()
        .filter(|(window, lists)| {
            !lists[0].is_empty()
                && universe.roots.contains(&window[0])
                && window.iter().all(|at| universe.nodes.contains(at))
                && !universe.holds(window, depth)
        })
        .map(|(window, lists)| {
            json!({
                "rules": window.iter().map(sentence).collect::<Vec<_>>(),
                "covered_by": lists[0],
            })
        })
        .collect::<Vec<_>>();
    // The windows a waived part waives, over the whole universe: those containing a rule a
    // waiver names that did not fire, or a window a waiver names that no program covers, less the
    // covered ones, which no waiver waives.
    let mut part_ids = Vec::new();
    let mut patterns = Vec::new();
    for (id, at) in &parts.rules {
        if universe.nodes.contains(at) && !fired.contains(at) {
            part_ids.push(id.clone());
            patterns.push(vec![at.clone()]);
        }
    }
    for (id, window) in &parts.windows {
        if universe.holds(window, depth) && !covered(window) {
            part_ids.push(id.clone());
            patterns.push(window.clone());
        }
    }
    let mut waived_by_length = universe.containing_by_length(depth, &patterns);
    for window in taken
        .iter()
        .filter(|(window, lists)| !lists[0].is_empty() && universe.holds(window, depth))
        .map(|(window, _)| window)
    {
        let contains = patterns.iter().any(|pattern| {
            window
                .windows(pattern.len())
                .any(|part| part == pattern.as_slice())
        });
        if contains && let Some(count) = waived_by_length.get_mut(window.len() - 2) {
            *count = count.saturating_sub(1);
        }
    }
    let (by_length, saturated) = universe_counts(&universe.by_length);
    json!({
        "tier": 1,
        "depth": depth,
        "waived_parts": part_ids,
        "waived_by_length": length_counts(&waived_by_length),
        "nodes": universe.nodes.len(),
        "roots": universe.roots.len(),
        "edges": universe.edges(),
        "obligations_by_length": by_length,
        "saturated": saturated,
        "listing": {"max": max, "unlisted_frontier": 0},
        "items": items,
        "outside_universe": outside,
    })
}

/// The rule windows family of a document whose definition could not be read: no universe, and
/// why.
pub(super) fn unread(depth: usize, reason: &str) -> Value {
    json!({"tier": 1, "depth": depth, "items": [], "outside_universe": [], "reason": reason})
}

/// What [`derive`] gives the document's derivation: `(covered, obligations)` (`None` without a
/// universe) and the family's targets, in item order.
pub(super) struct Derived {
    pub(super) counts: Option<(usize, usize)>,
    pub(super) targets: Vec<Value>,
    /// The open frontier windows the listing leaves out ([`super::truncate`]): each an open
    /// target of the family that the document does not list.
    pub(super) unlisted: usize,
}

/// Fill the derived part of the rule windows family `family` ([`family`]): each item's `id`
/// (`window:<rule>,<rule>,...`, each rule by the name its id gives it), `rule_ids`, `status`,
/// `obligation`, `covered` and `touched_only_by`, the counts and the measure, and a target per
/// open window on the frontier. `rules` are the rules family's items as [`super::derive`] named
/// them, `waived` the obligation waivers (`[[waiver]] check = "obligation"`), reason by item id.
///
/// A window no waiver names, whose sub-window (a contiguous part of it, a single rule included) an
/// entry waives while no program covers it, is `waived` too, with `waived_by` naming that item:
/// a path that takes the window takes each of its parts as consecutive steps, so the reason that
/// no path takes the part is one that no path takes the window.
pub(super) fn derive(
    family: &mut Value,
    rules: &[Value],
    waived: &BTreeMap<String, Value>,
    named: &BTreeSet<String>,
    truncate: bool,
) -> Derived {
    let none = Derived {
        counts: None,
        targets: Vec::new(),
        unlisted: 0,
    };
    if !family.is_object() {
        return none;
    }
    let by_sentence = rules
        .iter()
        .filter(|rule| rule["kind"] == RULE)
        .filter_map(|rule| Some((at_of(rule)?, rule)))
        .collect::<BTreeMap<_, _>>();
    // A rule waived while open: the windows that contain it are waived by it.
    let waived_rules = by_sentence
        .iter()
        .filter_map(|(at, rule)| {
            let id = rule["id"].as_str()?;
            (rule["covered"] == false && waived.contains_key(id)).then(|| (at.clone(), id))
        })
        .collect::<BTreeMap<_, _>>();
    let listing = family["listing"].clone();
    let family_lengths = family["obligations_by_length"].clone();
    let Some(items) = family.get_mut("items").and_then(Value::as_array_mut) else {
        return none;
    };
    let mut targets = Vec::new();
    let mut by_length = BTreeMap::<u64, [usize; 2]>::new();
    let mut covered_count = 0;
    let mut frontier_count = 0;
    // The windows waived while open, by their sentences.
    let mut waived_windows = BTreeMap::<Vec<SentenceRef>, String>::new();
    for item in items.iter_mut() {
        let window = item["rules"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(at_of)
            .collect::<Vec<_>>();
        let names = window
            .iter()
            .map(|at| {
                by_sentence
                    .get(at)
                    .and_then(|rule| rule["id"].as_str())
                    .map_or_else(
                        || format!("{}#{}", at.module, at.index),
                        |id| id.strip_prefix("rule:").unwrap_or(id).to_owned(),
                    )
            })
            .collect::<Vec<_>>();
        let id = format!("window:{}", names.join(","));
        let covered_by = ids(&item["covered_by"]);
        let covered = !covered_by.is_empty();
        let length = item["length"].as_u64().unwrap_or(0);
        let counts = by_length.entry(length).or_default();
        counts[0] += 1;
        counts[1] += usize::from(covered);
        covered_count += usize::from(covered);
        if let Some(object) = item.as_object_mut() {
            for derived in [
                "waiver",
                "waiver_lapsed",
                "waiver_check",
                "unwaived_status",
                "waived_by",
            ] {
                object.remove(derived);
            }
        }
        item["id"] = json!(id);
        item["rule_ids"] = json!(
            names
                .iter()
                .map(|name| format!("rule:{name}"))
                .collect::<Vec<_>>()
        );
        item["obligation"] = json!(true);
        item["covered"] = json!(covered);
        item["status"] = json!(if covered { COVERED } else { OPEN });
        item["touched_only_by"] = json!(if covered {
            Vec::new()
        } else {
            without(ids(&item["uncounted"]), &[])
        });
        if covered {
            continue;
        }
        if waived.contains_key(&id) {
            waived_windows.insert(window.clone(), id.clone());
        }
        // A part waived while open waives this window: the rules first, then the shorter
        // windows, which precede this one in item order.
        let by_part = window
            .iter()
            .find_map(|at| waived_rules.get(at).map(|id| (*id).to_owned()))
            .or_else(|| {
                (2..window.len()).find_map(|length| {
                    window
                        .windows(length)
                        .find_map(|part| waived_windows.get(part).cloned())
                })
            });
        if !waived.contains_key(&id)
            && let Some(by) = by_part
        {
            waived_windows.insert(window.clone(), by.clone());
            item["unwaived_status"] = json!(OPEN);
            item["status"] = json!(WAIVED);
            item["waived_by"] = json!(by);
            item["waiver"] = waived.get(&by).cloned().unwrap_or_default();
            continue;
        }
        if item["frontier"] != true {
            continue;
        }
        frontier_count += 1;
        let (prefix, last) = window.split_at(window.len() - 1);
        let last_rule = by_sentence.get(&last[0]).copied().unwrap_or(&Value::Null);
        let (file, line) = position(last_rule);
        let (prefix_names, last_name) = names.split_at(names.len() - 1);
        let (text, programs) = if prefix.len() == 1 {
            let first = by_sentence.get(&prefix[0]).copied().unwrap_or(&Value::Null);
            (
                format!(
                    "a case whose run takes a step of {} right after a step of {}",
                    last_name[0], prefix_names[0]
                ),
                ids(&first["fired_by"]),
            )
        } else {
            // The programs that took the prefix: the item of the window of the first rules.
            (
                format!(
                    "a case whose run takes a step of {} right after the steps {}",
                    last_name[0],
                    listed(prefix_names)
                ),
                Vec::new(),
            )
        };
        targets.push((
            window[..window.len() - 1].to_vec(),
            json!({
                "family": "rule_windows",
                "item": id,
                "text": text,
                "file": file,
                "line": line,
                "programs": programs,
                "pattern": item["pattern"],
                "fuzz": null,
            }),
        ));
    }
    // A longer window's target names the programs that took its prefix.
    let prefix_programs = items
        .iter()
        .filter(|item| item["covered"] == true)
        .map(|item| {
            (
                item["rules"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(at_of)
                    .collect::<Vec<_>>(),
                item["covered_by"].clone(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let targets = targets
        .into_iter()
        .map(|(prefix, mut target)| {
            if prefix.len() > 1
                && let Some(programs) = prefix_programs.get(&prefix)
            {
                target["programs"] = programs.clone();
            }
            target
        })
        .collect::<Vec<_>>();
    let (targets, unlisted, prior) = if truncate {
        let truncated = super::truncate(items, targets, named, &listing);
        (truncated.targets, truncated.unlisted, truncated.prior)
    } else {
        let prior = listing["unlisted_frontier"]
            .as_u64()
            .map_or(0, |n| usize::try_from(n).unwrap_or(usize::MAX));
        (targets, prior, prior)
    };
    // The frontier items this derivation counted, those it left out included, and those an
    // earlier one left out.
    let frontier_count = frontier_count + prior;
    let waived_count = items.iter().filter(|item| item["status"] == WAIVED).count();
    let universe = super::universe_lengths(&family_lengths);
    let obligations = universe
        .values()
        .fold(0_usize, |sum, n| sum.saturating_add(*n));
    let mut lengths = Map::new();
    for (length, obligations) in &universe {
        let covered = by_length.get(length).map_or(0, |counts| counts[1]);
        lengths.insert(
            length.to_string(),
            json!({"obligations": obligations, "covered": covered}),
        );
    }
    let listed = items.len();
    family["listing"]["unlisted_frontier"] = json!(unlisted);
    family["listing"]["listed"] = json!(listed);
    super::listing_warning(family, "rule windows", "window");
    family["obligations"] = json!(obligations);
    family["covered"] = json!(covered_count);
    family["measure"] = measure(covered_count, obligations);
    family["counts"] = json!({
        "covered": covered_count,
        "open": obligations.saturating_sub(covered_count + waived_count),
        "waived": waived_count,
        "frontier": frontier_count,
        "unlisted_frontier": unlisted,
        "by_length": lengths,
    });
    Derived {
        counts: if family["reason"].is_string() {
            None
        } else {
            Some((covered_count, obligations))
        },
        targets,
        unlisted,
    }
}
