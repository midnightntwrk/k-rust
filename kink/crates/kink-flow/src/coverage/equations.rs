//! The equation windows family (depth 2; module documentation of [`crate::coverage`], "Equation
//! windows"): its universe, read from the definition's may-call graph of equations before any
//! program runs, its items before [`super::derive`] names them, and their derived part.
//!
//! An item is a chain of two equations `A, B`: an application of `B` while a run evaluated the
//! `requires` or the right-hand side of an instance of `A`, which k-rust reports as the run's
//! equation edge `(A, B)` (`coverage.equationEdges`). The chain stops at two equations
//! ([`crate::manifest::EQUATION_WINDOWS_MAX_DEPTH`]): k-rust reports each pair once per run,
//! without the applications it joins, so two pairs `(A, B)` and `(B, C)` of one run do not show
//! that one application of `B` under `A` had `C` under it.

use super::{FIRED, HEATING, RULE, WAIVED, at_of, ids, measure, position, rule_status, without};
use crate::results::ProgramRow;
use k_rust::definition::Sentence;
use kink_native::coverage::RuleAuthors;
use kink_patch::SentenceRef;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// The status of an equation window some comparable program's run showed.
pub const COVERED: &str = "covered";
/// The status of an equation window no comparable program's run showed.
pub const OPEN: &str = "open";
/// The kind of an equation windows item.
pub const EQUATION_WINDOW: &str = "equation-window";
/// The prefix of an equation windows item's id.
pub const PREFIX: &str = "equation-window:";

/// The universe of the equation windows family: the may-call graph of the authored function
/// equations in the scope every family shares ([`super::scope::Scope`]), and the equations a
/// window may start at (its roots: those the family's own `scope` selects, every node without
/// one). Equation `A` may call equation `B` when a symbol `A` applies once its left-hand side
/// matched (in its right-hand side, `requires` or `ensures`; kink-native
/// `EquationReach::calls`) is the symbol `B` is indexed at (`EquationReach::head`). A function of
/// the definition, the front end's marks and the manifest, computed before any program runs.
pub(super) struct Universe {
    nodes: BTreeSet<SentenceRef>,
    roots: BTreeSet<SentenceRef>,
    /// Per node, the nodes it may call.
    successors: BTreeMap<SentenceRef, BTreeSet<SentenceRef>>,
}

impl Universe {
    /// The universe of `spec` under `scope`, its roots the nodes `root` selects, or why the
    /// definition could not be read.
    pub(super) fn of(
        spec: &crate::admit::AdmittedSpec,
        scope: &super::scope::Scope<'_>,
        root: impl Fn(&SentenceRef, &Sentence) -> bool,
    ) -> Result<Self, String> {
        spec.definition.as_ref().map_err(Clone::clone)?;
        let reach = scope
            .reach()
            .ok_or_else(|| "the definition's equations could not be read".to_owned())?;
        let authors = RuleAuthors::of(&spec.compiled);
        let mut nodes = BTreeSet::new();
        let mut roots = BTreeSet::new();
        // Per node, the symbols it applies; per symbol, the nodes indexed at it.
        let mut calls = BTreeMap::<SentenceRef, BTreeSet<&str>>::new();
        let mut indexed = BTreeMap::<&str, BTreeSet<SentenceRef>>::new();
        for (at, sentence) in spec.loaded.baseline.authored_sentences() {
            if !matches!(sentence, Sentence::Rule { .. }) || scope.excludes(&at, sentence).is_some()
            {
                continue;
            }
            let ids = authors
                .ids_of(&at)
                .filter(|id| reach.head(id).is_some())
                .collect::<Vec<_>>();
            if ids.is_empty() {
                continue;
            }
            for id in &ids {
                if let Some(Some(head)) = reach.head(id) {
                    indexed.entry(head).or_default().insert(at.clone());
                }
                calls
                    .entry(at.clone())
                    .or_default()
                    .extend(reach.calls(id).into_iter().flatten().map(String::as_str));
            }
            if root(&at, sentence) {
                roots.insert(at.clone());
            }
            nodes.insert(at);
        }
        let successors = calls
            .into_iter()
            .map(|(at, symbols)| {
                let called = symbols
                    .into_iter()
                    .filter_map(|symbol| indexed.get(symbol))
                    .flatten()
                    .cloned()
                    .collect();
                (at, called)
            })
            .collect();
        Ok(Self {
            nodes,
            roots,
            successors,
        })
    }

    /// The number of roots: the equations the family's scope selects.
    pub(super) fn roots(&self) -> usize {
        self.roots.len()
    }

    /// The nodes `at` may call.
    fn successors(&self, at: &SentenceRef) -> impl Iterator<Item = &SentenceRef> {
        self.successors.get(at).into_iter().flatten()
    }

    /// Whether `window` is a window of the universe: two nodes, the first a root that may call
    /// the second.
    fn holds(&self, window: &[SentenceRef]) -> bool {
        window.len() == 2
            && self.roots.contains(&window[0])
            && self
                .successors
                .get(&window[0])
                .is_some_and(|called| called.contains(&window[1]))
    }

    /// Every window of the universe: the edges from the roots.
    fn windows(&self) -> impl Iterator<Item = [&SentenceRef; 2]> {
        self.roots
            .iter()
            .flat_map(move |at| self.successors(at).map(move |next| [at, next]))
    }

    /// The edges between nodes.
    fn edges(&self) -> usize {
        self.successors.values().map(BTreeSet::len).sum()
    }

    /// The window of the universe an item id names (`equation-window:<equation>,<equation>`,
    /// each equation by its name in `names`), or `None`. The id is read by trying each root whose
    /// name starts it, so a name holding a comma is read as the graph allows.
    pub(super) fn resolve(
        &self,
        id: &str,
        names: &BTreeMap<SentenceRef, String>,
    ) -> Option<Vec<SentenceRef>> {
        let rest = id.strip_prefix(PREFIX)?;
        self.roots.iter().find_map(|first| {
            let after = rest
                .strip_prefix(names.get(first)?.as_str())?
                .strip_prefix(',')?;
            self.successors(first)
                .find(|next| names.get(*next).is_some_and(|name| name == after))
                .map(|next| vec![first.clone(), next.clone()])
        })
    }
}

/// The value of a sentence an item names: `{module, index}`.
fn sentence(at: &SentenceRef) -> Value {
    json!({"module": at.module, "index": at.index})
}

/// The equation windows family before [`derive`] (module documentation of [`crate::coverage`],
/// "Equation windows"), from `universe`, the comparable programs' records (`rows`, in manifest
/// order), the rules family's items as the front end annotated them (`rules`), which give the
/// node order (sentence order) and which equations fired, the windows the manifest's waivers and
/// their cites name (`named`, each a window of the universe), the parts a waiver names (`parts`:
/// its equations, in `rules`, and its windows) and the most items the family lists (`max`).
///
/// The universe is counted, not listed (`obligations_by_length`). The items are the windows of
/// the universe that are covered, those on the frontier (not covered, while their first equation
/// fired) and those `named` lists, each once, in the equations' order. Each item has its `rules`
/// (the two equations, `{module, index}` each), its `length`, the comparable programs whose record
/// holds it (`covered_by`), the others (`uncounted`) and whether it is on the frontier
/// (`frontier`). `outside_universe` lists the edges between nodes, from a root, that a comparable
/// record holds and the graph does not (an application under the instance's scope of a symbol its
/// sentence does not write: one in a value its left-hand side bound, or one a lemma's right-hand
/// side wrote); they are not counted.
pub(super) fn family(
    universe: &Universe,
    rows: &[ProgramRow],
    programs: &[crate::manifest::Program],
    rules: &[Value],
    named: &BTreeSet<Vec<SentenceRef>>,
    parts: &super::windows::Parts,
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
    // Per edge the records hold, the comparable programs and then the others.
    let mut taken = BTreeMap::<Vec<SentenceRef>, [Vec<&str>; 2]>::new();
    for (program, row) in programs.iter().zip(rows) {
        let Some(record) = &row.record else {
            continue;
        };
        let slot = usize::from(!row.covers());
        for edge in record["coverage"]["equation_edges"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let edge = edge
                .as_array()
                .into_iter()
                .flatten()
                .map(at_of)
                .collect::<Option<Vec<_>>>();
            let Some(edge) = edge.filter(|edge| edge.len() == 2) else {
                continue;
            };
            let lists = taken.entry(edge).or_default();
            if !lists[slot].contains(&program.id.as_str()) {
                lists[slot].push(&program.id);
            }
        }
    }
    let covered =
        |window: &[SentenceRef]| taken.get(window).is_some_and(|lists| !lists[0].is_empty());
    let key = |window: &[SentenceRef]| {
        window
            .iter()
            .map(|at| position_of.get(at).copied())
            .collect::<Option<Vec<_>>>()
    };
    let mut listed = BTreeMap::<Vec<usize>, Vec<SentenceRef>>::new();
    let mut list = |window: Vec<SentenceRef>| {
        if let Some(key) = key(&window) {
            listed.entry(key).or_insert(window);
        }
    };
    for (window, _) in taken
        .iter()
        .filter(|(window, lists)| !lists[0].is_empty() && universe.holds(window))
    {
        list(window.clone());
    }
    // The frontier: each fired root extended by each node it may call, where not covered.
    for first in order
        .iter()
        .filter(|at| universe.roots.contains(*at) && fired.contains(*at))
    {
        for next in universe.successors(first) {
            let window = vec![first.clone(), next.clone()];
            if !covered(&window) {
                list(window);
            }
        }
    }
    for window in named {
        list(window.clone());
    }
    let items = listed
        .into_values()
        .map(|window| {
            let [covered_by, uncounted] = taken.get(&window).cloned().unwrap_or_default();
            let frontier = covered_by.is_empty() && fired.contains(&window[0]);
            json!({
                "kind": EQUATION_WINDOW,
                "length": window.len(),
                "rules": window.iter().map(sentence).collect::<Vec<_>>(),
                "covered_by": covered_by,
                "uncounted": uncounted,
                "frontier": frontier,
            })
        })
        .collect::<Vec<_>>();
    let outside = taken
        .iter()
        .filter(|(window, lists)| {
            !lists[0].is_empty()
                && universe.roots.contains(&window[0])
                && window.iter().all(|at| universe.nodes.contains(at))
                && !universe.holds(window)
        })
        .map(|(window, lists)| {
            json!({
                "rules": window.iter().map(sentence).collect::<Vec<_>>(),
                "covered_by": lists[0],
            })
        })
        .collect::<Vec<_>>();
    // The windows a waived part waives, over the whole universe: those with an equation a waiver
    // names that did not fire, or that a waiver names while no program covers it, less the
    // covered ones, which no waiver waives. The universe's windows are its edges, so they are
    // walked, each once.
    let mut part_ids = Vec::new();
    let mut waived_equations = BTreeSet::new();
    let mut waived_windows = BTreeSet::new();
    for (id, at) in &parts.rules {
        if universe.nodes.contains(at) && !fired.contains(at) {
            part_ids.push(id.clone());
            waived_equations.insert(at);
        }
    }
    for (id, window) in &parts.windows {
        if universe.holds(window) && !covered(window) {
            part_ids.push(id.clone());
            waived_windows.insert(window.as_slice());
        }
    }
    let waived = universe
        .windows()
        .filter(|[first, next]| {
            let window = [(*first).clone(), (*next).clone()];
            !covered(&window)
                && (waived_equations.contains(first)
                    || waived_equations.contains(next)
                    || waived_windows.contains(&window[..]))
        })
        .count();
    let obligations = universe.windows().count();
    json!({
        "tier": 1,
        "depth": 2,
        "waived_parts": part_ids,
        "waived_by_length": {"2": waived},
        "nodes": universe.nodes.len(),
        "roots": universe.roots.len(),
        "edges": universe.edges(),
        "obligations_by_length": {"2": obligations},
        "saturated": false,
        "listing": {"max": max, "unlisted_frontier": 0},
        "items": items,
        "outside_universe": outside,
    })
}

/// The equation windows family of a document whose definition could not be read: no universe,
/// and why.
pub(super) fn unread(reason: &str) -> Value {
    json!({"tier": 1, "depth": 2, "items": [], "outside_universe": [], "reason": reason})
}

/// Fill the derived part of the equation windows family `family` ([`family`]): each item's `id`
/// (`equation-window:<equation>,<equation>`, each equation by the name its rules item's id gives
/// it), `rule_ids`, `status`, `obligation`, `covered` and `touched_only_by`, the counts and the
/// measure, and a target per open window on the frontier. `rules` are the rules family's items
/// as [`super::derive`] named them, `waived` the obligation waivers, reason by item id.
///
/// A window no waiver names, one of whose equations an entry waives while it did not fire, is
/// `waived` too, with `waived_by` naming that item: a run that shows the window applies both its
/// equations, so the reason that no run applies the equation is one that no run shows the window.
pub(super) fn derive(
    family: &mut Value,
    rules: &[Value],
    waived: &BTreeMap<String, Value>,
    named: &BTreeSet<String>,
    truncate: bool,
) -> super::windows::Derived {
    let none = super::windows::Derived {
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
    let mut covered_count = 0;
    let mut frontier_count = 0;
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
        let id = format!("{PREFIX}{}", names.join(","));
        let covered = !ids(&item["covered_by"]).is_empty();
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
        let by_part = window
            .iter()
            .find_map(|at| waived_rules.get(at).map(|id| (*id).to_owned()));
        if !waived.contains_key(&id)
            && let Some(by) = by_part
        {
            item["unwaived_status"] = json!(OPEN);
            item["status"] = json!(WAIVED);
            item["waiver"] = waived.get(&by).cloned().unwrap_or_default();
            item["waived_by"] = json!(by);
            continue;
        }
        if item["frontier"] != true || window.len() != 2 {
            continue;
        }
        frontier_count += 1;
        // The application of the callee's symbol is written in the caller's sentence: the target
        // is placed there, its templates the programs that fired the caller.
        let first = by_sentence.get(&window[0]).copied().unwrap_or(&Value::Null);
        let (file, line) = position(first);
        targets.push(json!({
            "family": "equation_windows",
            "item": id,
            "text": format!(
                "a case whose run applies {} while it evaluates the condition or the right-hand \
                 side of an application of {}",
                names[1], names[0]
            ),
            "file": file,
            "line": line,
            "programs": ids(&first["fired_by"]),
            "pattern": null,
            "fuzz": null,
        }));
    }
    let (targets, unlisted, prior) = if truncate {
        let truncated = super::truncate(items, targets, named, &listing);
        (truncated.targets, truncated.unlisted, truncated.prior)
    } else {
        let prior = listing["unlisted_frontier"]
            .as_u64()
            .map_or(0, |n| usize::try_from(n).unwrap_or(usize::MAX));
        (targets, prior, prior)
    };
    let frontier_count = frontier_count + prior;
    let waived_count = items.iter().filter(|item| item["status"] == WAIVED).count();
    let universe = super::universe_lengths(&family_lengths);
    let obligations = universe
        .values()
        .fold(0_usize, |sum, n| sum.saturating_add(*n));
    let mut lengths = Map::new();
    for (length, obligations) in &universe {
        lengths.insert(
            length.to_string(),
            json!({"obligations": obligations, "covered": covered_count}),
        );
    }
    let listed = items.len();
    family["listing"]["unlisted_frontier"] = json!(unlisted);
    family["listing"]["listed"] = json!(listed);
    super::listing_warning(family, "equation windows", "equation window");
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
    super::windows::Derived {
        counts: if family["reason"].is_string() {
            None
        } else {
            Some((covered_count, obligations))
        },
        targets,
        unlisted,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(index: u32) -> SentenceRef {
        SentenceRef::new("M".to_owned(), index)
    }

    /// Four equations `a`..`d` (indices 0..3): `a` may call `b` and `c`, `b` itself and `d`, `d`
    /// may call `a`, `c` nothing; `d` is no root (outside the family's scope).
    fn universe() -> Universe {
        let nodes = (0..4).map(at).collect::<BTreeSet<_>>();
        let roots = (0..3).map(at).collect();
        let successors = [
            (0, vec![1, 2]),
            (1, vec![1, 3]),
            (2, vec![]),
            (3, vec![0]),
        ]
        .into_iter()
        .map(|(from, to)| (at(from), to.into_iter().map(at).collect()))
        .collect();
        Universe {
            nodes,
            roots,
            successors,
        }
    }

    fn rules(fired: &[u32]) -> Vec<Value> {
        (0..4)
            .map(|index| {
                let name = ["a", "b", "c", "d"][index as usize];
                let status = if fired.contains(&index) {
                    FIRED
                } else {
                    "unmatched"
                };
                json!({
                    "kind": RULE, "id": format!("rule:{name}"), "module": "M", "index": index,
                    "status": status, "covered": fired.contains(&index),
                    "fired_by": if fired.contains(&index) { json!(["p"]) } else { json!([]) },
                    "file": "m.k", "start_line": 10 + index,
                })
            })
            .collect()
    }

    fn rows(edges: &[(u32, u32)]) -> (Vec<ProgramRow>, crate::manifest::FlowManifest) {
        let manifest = crate::manifest::FlowManifest::decode(
            "[spec]\nentry = \"m.k\"\nmain_module = \"M\"\n[[program]]\nid = \"p\"\ntext = \"a\"\n",
            std::path::Path::new("FLOW.toml"),
        )
        .unwrap();
        let record = json!({
            "class": "comparable",
            "coverage": {"equation_edges": edges.iter().map(|(parent, child)| json!([
                {"module": "M", "index": parent}, {"module": "M", "index": child},
            ])).collect::<Vec<_>>()},
        });
        let row = ProgramRow {
            row: json!({"id": "p", "class": "comparable"}),
            record: Some(record),
            live: None,
            failed: false,
            digest: None,
            inputs: None,
            test: None,
            clock_stopped: false,
        };
        (vec![row], manifest)
    }

    fn names() -> BTreeMap<SentenceRef, String> {
        (0..4)
            .map(|index| (at(index), ["a", "b", "c", "d"][index as usize].to_owned()))
            .collect()
    }

    /// The universe is the edges from the roots, counted by hand: `a` two, `b` two, `c` none
    /// (the edge `d -> a` starts outside the scope).
    #[test]
    fn the_universe_is_the_may_call_edges_from_the_roots() {
        let universe = universe();
        assert_eq!(universe.windows().count(), 4);
        assert_eq!(universe.edges(), 5);
        assert_eq!(universe.roots(), 3);
        assert_eq!(
            universe.resolve("equation-window:b,d", &names()),
            Some(vec![at(1), at(3)])
        );
        assert_eq!(universe.resolve("equation-window:d,a", &names()), None);
        assert_eq!(universe.resolve("equation-window:a,d", &names()), None);
        assert_eq!(universe.resolve("window:a,b", &names()), None);
    }

    /// An observed edge is a covered window, an uncovered may-call edge from a fired equation a
    /// frontier target, an observed edge the graph lacks is listed outside the universe, and a
    /// bound on the listing cuts the frontier it lists, never the counts.
    #[test]
    fn observed_edges_cover_and_uncovered_edges_are_the_frontier() {
        let universe = universe();
        let rules = rules(&[0, 1, 3]);
        let (rows, manifest) = rows(&[(0, 1), (0, 3), (3, 0)]);
        let parts = super::super::windows::Parts::default();
        let built = |max| {
            family(
                &universe,
                &rows,
                &manifest.programs,
                &rules,
                &BTreeSet::new(),
                &parts,
                max,
            )
        };
        let mut whole = built(100);
        assert_eq!(whole["obligations_by_length"], json!({"2": 4}));
        assert_eq!(
            whole["outside_universe"],
            json!([{"rules": [{"module": "M", "index": 0}, {"module": "M", "index": 3}],
                    "covered_by": ["p"]}])
        );
        let derived = derive(&mut whole, &rules, &BTreeMap::new(), &BTreeSet::new(), true);
        assert_eq!(derived.counts, Some((1, 4)));
        let ids = whole["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| (item["id"].as_str().unwrap(), item["status"].as_str().unwrap()))
            .collect::<Vec<_>>();
        assert_eq!(
            ids,
            [
                ("equation-window:a,b", COVERED),
                ("equation-window:a,c", OPEN),
                ("equation-window:b,b", OPEN),
                ("equation-window:b,d", OPEN),
            ]
        );
        let targets = derived
            .targets
            .iter()
            .map(|target| target["item"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            targets,
            [
                "equation-window:a,c",
                "equation-window:b,b",
                "equation-window:b,d"
            ]
        );
        assert_eq!(derived.targets[0]["family"], "equation_windows");
        assert_eq!(derived.targets[0]["line"], 10);
        assert_eq!(derived.targets[0]["programs"], json!(["p"]));
        assert_eq!(whole["counts"]["frontier"], 3);
        // The bound cuts the listing alone.
        let mut cut = built(2);
        let derived = derive(&mut cut, &rules, &BTreeMap::new(), &BTreeSet::new(), true);
        assert_eq!(derived.counts, Some((1, 4)));
        assert_eq!(derived.unlisted, 2);
        assert_eq!(cut["items"].as_array().unwrap().len(), 2);
        assert_eq!(cut["counts"]["frontier"], 3);
        assert_eq!(cut["obligations"], 4);
        assert!(cut["warning"].is_string());
    }

    /// An equation waived while it did not fire waives every window with it, counted over the
    /// whole universe, and named in each listed one as `waived_by`.
    #[test]
    fn a_waived_equation_waives_its_windows() {
        let universe = universe();
        let rules = rules(&[0, 1]);
        let (rows, manifest) = rows(&[(0, 1)]);
        let parts = super::super::windows::Parts {
            rules: vec![("rule:c".to_owned(), at(2)), ("rule:d".to_owned(), at(3))],
            ..Default::default()
        };
        let mut built = family(
            &universe,
            &rows,
            &manifest.programs,
            &rules,
            &BTreeSet::new(),
            &parts,
            100,
        );
        // `a -> c` and `b -> d`; `d -> a` starts at no root.
        assert_eq!(built["waived_by_length"], json!({"2": 2}));
        let waived = ["rule:c", "rule:d"]
            .into_iter()
            .map(|id| (id.to_owned(), json!({"reason": "never"})))
            .collect();
        derive(&mut built, &rules, &waived, &BTreeSet::new(), true);
        let item = built["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["id"] == "equation-window:a,c")
            .unwrap();
        assert_eq!(item["status"], WAIVED);
        assert_eq!(item["waived_by"], "rule:c");
    }
}
