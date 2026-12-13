//! The syntax paths family (depth above 1; module documentation of [`crate::coverage`], "Syntax
//! paths"): its universe, read from the definition's grammar graph before any program runs, its
//! items before [`super::derive`] names them, and their derived part.

use super::{FIELD_VALUE, HEATING, PRODUCTION, REACHED, UNREACHED, WAIVED, at_of, ids, measure};
use super::{DELEGATED_DEPENDENCY, FIRED, MATCHED, UNMATCHED, position, without};
use crate::results::ProgramRow;
use kink_native::coverage::GrammarGraph;
use kink_patch::SentenceRef;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// The kind of a syntax paths item kink-flow builds: a path of the grammar graph.
pub const PATH: &str = "path";
/// The kind of a syntax paths item a front end adds: the joint values of a template's fields.
pub const FIELD_VALUES: &str = "field-values";

/// A path: its symbols by KORE name and the 0-based argument positions between them.
pub(super) type Path = (Vec<String>, Vec<usize>);

/// The universe of the syntax paths family of depth `depth`: the grammar graph of the syntax
/// family's productions (kink-native `coverage::grammar_graph`), the productions a path of the
/// family may start at (its roots: those the family's own `scope` selects, every production
/// without one), and the number of its paths of each length `2..=depth`. All are functions of
/// the definition, the front end's selection and the manifest, computed before any program runs;
/// the paths are counted, never enumerated.
pub(super) struct Universe {
    graph: GrammarGraph,
    /// The productions' symbols, in the syntax family's order.
    order: Vec<String>,
    /// The symbols of the roots.
    roots: BTreeSet<String>,
    /// The number of paths of each length from 2, saturating.
    by_length: Vec<u64>,
}

impl Universe {
    /// The universe of `spec` under `manifest`'s syntax selection at `depth`, its roots the
    /// productions `root` selects, or why the definition could not be read.
    pub(super) fn of(
        spec: &crate::admit::AdmittedSpec,
        manifest: &crate::manifest::FlowManifest,
        depth: usize,
        root: impl Fn(&super::UniverseProduction) -> bool,
    ) -> Result<Self, String> {
        let definition = spec.definition.as_ref().map_err(Clone::clone)?;
        let facts = spec.syntax.as_ref().map_err(Clone::clone)?;
        let productions = super::productions(spec, manifest, facts);
        let roots = productions
            .iter()
            .filter(|production| root(production))
            .map(|production| production.symbol.clone())
            .collect::<BTreeSet<_>>();
        let order = productions
            .into_iter()
            .map(|production| production.symbol)
            .collect::<Vec<_>>();
        let graph =
            kink_native::coverage::grammar_graph(definition, &order.iter().cloned().collect());
        let nodes = order.iter().collect::<Vec<_>>();
        // A path continues at each argument position on its own, so a symbol that may stand at
        // two positions is two successors.
        let by_length = super::windows::walks_by_length(
            &nodes,
            |symbol: &String| {
                graph
                    .arguments(symbol)
                    .iter()
                    .flat_map(|successors| order.iter().filter(|next| successors.contains(*next)))
                    .collect()
            },
            |symbol| roots.contains(symbol),
            depth,
        );
        Ok(Self {
            graph,
            order,
            roots,
            by_length,
        })
    }

    /// The number of roots: the productions the family's scope selects.
    pub(super) fn roots(&self) -> usize {
        self.roots.len()
    }

    /// Whether `path` is a path of the universe of depth `depth`: of length `2..=depth`, at a
    /// root, each production one that may stand at the argument position before it of the one
    /// before.
    fn holds(&self, path: &Path, depth: usize) -> bool {
        let (symbols, positions) = path;
        (2..=depth).contains(&symbols.len())
            && positions.len() + 1 == symbols.len()
            && self.roots.contains(&symbols[0])
            && symbols.iter().all(|symbol| self.order.contains(symbol))
            && positions.iter().enumerate().all(|(index, position)| {
                self.graph
                    .arguments(&symbols[index])
                    .get(*position)
                    .is_some_and(|successors| successors.contains(&symbols[index + 1]))
            })
    }

    /// The path of the universe of depth `depth` an item id names
    /// (`path:<production>/<position>/<production>...`, each production by its name in `names`,
    /// by symbol), or `None`. The id is read by walking the graph from each root whose name
    /// starts it, so a name holding a `/` is read as the walk allows.
    pub(super) fn resolve(
        &self,
        id: &str,
        names: &BTreeMap<String, String>,
        depth: usize,
    ) -> Option<Path> {
        fn walk(
            universe: &Universe,
            names: &BTreeMap<String, String>,
            rest: &str,
            path: &mut Path,
            depth: usize,
        ) -> bool {
            // The candidates: the roots first, then the productions at the position the id
            // names next.
            let (candidates, rest, position) = match path.0.last() {
                None => (universe.roots.iter().collect::<Vec<_>>(), rest, None),
                Some(last) => {
                    let Some(after) = rest.strip_prefix('/') else {
                        return false;
                    };
                    let digits =
                        after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
                    let (Ok(position), Some(after)) = (
                        after[..digits].parse::<usize>(),
                        after[digits..].strip_prefix('/'),
                    ) else {
                        return false;
                    };
                    let Some(successors) = universe.graph.arguments(last).get(position) else {
                        return false;
                    };
                    (
                        universe
                            .order
                            .iter()
                            .filter(|symbol| successors.contains(*symbol))
                            .collect(),
                        after,
                        Some(position),
                    )
                }
            };
            for symbol in candidates {
                let Some(after) = names
                    .get(symbol)
                    .and_then(|name| rest.strip_prefix(name.as_str()))
                else {
                    continue;
                };
                path.0.push(symbol.clone());
                path.1.extend(position);
                if after.is_empty() && path.0.len() >= 2 {
                    return true;
                }
                if path.0.len() < depth && walk(universe, names, after, path, depth) {
                    return true;
                }
                path.0.pop();
                if position.is_some() {
                    path.1.pop();
                }
            }
            false
        }
        let rest = id.strip_prefix("path:")?;
        let mut path = (Vec::new(), Vec::new());
        walk(self, names, rest, &mut path, depth).then_some(path)
    }
}

/// The syntax paths family before [`derive`] (module documentation of [`crate::coverage`],
/// "Syntax paths"), from `universe`, the comparable programs' records (`rows`, in manifest
/// order), the rules family's items (`rules`, whose sentences of the rules universe count, as
/// for the syntax family), the syntax family's items (`syntax`, which say which productions
/// are reached, a path of length 1), the paths the manifest's waivers and their cites name
/// (`named`, each a path of the universe) and the most items the family lists (`max`, the
/// family's `max_obligations`).
///
/// The universe is counted, not listed (`obligations_by_length`). The items are the paths of the
/// universe that are reached, those on the frontier (not reached, while the path of its first
/// `length - 1` symbols is, a single production being reached when the syntax family says so),
/// and those `named` lists, each once, by length then in the productions' order, each path's
/// extensions in argument then production order: every one is bounded by the records or the
/// manifest, not by the universe. Each item has its `symbols`, its 0-based argument `positions`,
/// its `length`, the comparable programs whose record holds it (`covered_by`) and the others
/// (`uncounted`), and whether it is on the frontier (`frontier`). `outside_universe` lists the
/// paths of the roots a comparable program's record holds that the graph does not: the graph is
/// an over-approximation, so the list is empty unless it failed, and its paths are not counted.
/// A path whose first production is no root is out of the family's scope, and neither listed
/// nor counted.
#[allow(clippy::too_many_arguments)]
pub(super) fn family(
    universe: &Universe,
    depth: usize,
    rows: &[ProgramRow],
    programs: &[crate::manifest::Program],
    rules: &[Value],
    syntax: &[Value],
    named: &BTreeSet<Path>,
    parts: &super::windows::Parts,
    max: u64,
) -> Value {
    let counted = rules
        .iter()
        .filter(|rule| rule["kind"] != HEATING)
        .filter(|rule| {
            matches!(
                rule["status"].as_str(),
                Some(FIRED | MATCHED | UNMATCHED | DELEGATED_DEPENDENCY)
            )
        })
        .filter_map(at_of)
        .collect::<BTreeSet<SentenceRef>>();
    let position_of = universe
        .order
        .iter()
        .enumerate()
        .map(|(index, symbol)| (symbol.as_str(), index))
        .collect::<BTreeMap<_, _>>();
    // Per path the records hold, the comparable programs and then the others.
    let mut taken = BTreeMap::<Path, [Vec<&str>; 2]>::new();
    for (program, row) in programs.iter().zip(rows) {
        let Some(record) = &row.record else {
            continue;
        };
        let slot = usize::from(!row.covers());
        for sentence in record["coverage"]["bindings"]["paths"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|sentence| at_of(sentence).is_some_and(|at| counted.contains(&at)))
        {
            for path in sentence["paths"].as_array().into_iter().flatten() {
                let symbols = path["symbols"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|symbol| symbol.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>();
                let positions = path["positions"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|position| position.as_u64().and_then(|p| usize::try_from(p).ok()))
                    .collect::<Option<Vec<_>>>();
                let (Some(symbols), Some(positions)) = (symbols, positions) else {
                    continue;
                };
                if !(2..=depth).contains(&symbols.len()) || positions.len() + 1 != symbols.len() {
                    continue;
                }
                let lists = taken.entry((symbols, positions)).or_default();
                if !lists[slot].contains(&program.id.as_str()) {
                    lists[slot].push(&program.id);
                }
            }
        }
    }
    let reached = syntax
        .iter()
        .filter(|item| item["kind"] == PRODUCTION && item["status"] == REACHED)
        .filter_map(|item| item["symbol"].as_str())
        .collect::<BTreeSet<_>>();
    let covered = |path: &Path| {
        if path.0.len() == 1 {
            reached.contains(path.0[0].as_str())
        } else {
            taken.get(path).is_some_and(|lists| !lists[0].is_empty())
        }
    };
    // The listed paths by their key, the length then each symbol's position in the order and
    // each argument position between them: the order in which the universe's paths would be
    // walked, a path's extensions after it.
    let key = |path: &Path| {
        let mut key = Vec::new();
        for (index, symbol) in path.0.iter().enumerate() {
            key.push(*position_of.get(symbol.as_str())?);
            if let Some(position) = path.1.get(index) {
                key.push(*position);
            }
        }
        Some((path.0.len(), key))
    };
    let mut listed = BTreeMap::<(usize, Vec<usize>), Path>::new();
    let mut list = |path: Path| {
        if let Some(key) = key(&path) {
            listed.entry(key).or_insert(path);
        }
    };
    let held = taken
        .iter()
        .filter(|(path, lists)| !lists[0].is_empty() && universe.holds(path, depth))
        .map(|(path, _)| path.clone())
        .collect::<Vec<_>>();
    // The frontier: each reached prefix shorter than the depth (a reached root, or a reached
    // path) extended at each argument position by each production that may stand there, where
    // the extension is not reached.
    let prefixes = universe
        .order
        .iter()
        .filter(|symbol| universe.roots.contains(*symbol) && reached.contains(symbol.as_str()))
        .map(|symbol| (vec![symbol.clone()], Vec::new()))
        .chain(held.iter().filter(|path| path.0.len() < depth).cloned())
        .collect::<Vec<Path>>();
    for prefix in &prefixes {
        let last = prefix.0.last().expect("a path has a symbol");
        for (position, successors) in universe.graph.arguments(last).iter().enumerate() {
            for successor in universe
                .order
                .iter()
                .filter(|symbol| successors.contains(*symbol))
            {
                let mut path = prefix.clone();
                path.0.push(successor.clone());
                path.1.push(position);
                if !covered(&path) {
                    list(path);
                }
            }
        }
    }
    for path in held {
        list(path);
    }
    for path in named {
        list(path.clone());
    }
    let items = listed
        .into_values()
        .map(|path| {
            let [covered_by, uncounted] = taken.get(&path).cloned().unwrap_or_default();
            let prefix = (
                path.0[..path.0.len() - 1].to_vec(),
                path.1[..path.1.len() - 1].to_vec(),
            );
            let reached_here = !covered_by.is_empty();
            let frontier = !reached_here && covered(&prefix);
            json!({
                "kind": PATH,
                "length": path.0.len(),
                "symbols": path.0,
                "positions": path.1,
                "status": if reached_here { REACHED } else { UNREACHED },
                "covered_by": covered_by,
                "uncounted": uncounted,
                "frontier": frontier,
            })
        })
        .collect::<Vec<_>>();
    let outside = taken
        .iter()
        .filter(|(path, lists)| {
            !lists[0].is_empty()
                && universe.roots.contains(&path.0[0])
                && path.0.iter().all(|symbol| universe.order.contains(symbol))
                && !universe.holds(path, depth)
        })
        .map(|((symbols, positions), lists)| {
            json!({"symbols": symbols, "positions": positions, "covered_by": lists[0]})
        })
        .collect::<Vec<_>>();
    // The paths a waived part waives, over the whole universe: an instance records a path only
    // with each of its prefixes, so a path is waived by a part when it starts at a production a
    // waiver names that no step reached, or has as a prefix a path a waiver names that no program
    // covers. Each such part waives its extensions, counted from the walks from its last symbol;
    // a part with a waived part of its own is counted with that one, and the covered paths are
    // taken out, since no waiver waives them.
    let mut part_ids = Vec::new();
    let mut patterns = Vec::<Path>::new();
    for (id, symbol) in &parts.productions {
        if universe.roots.contains(symbol) && !reached.contains(symbol.as_str()) {
            part_ids.push(id.clone());
            patterns.push((vec![symbol.clone()], Vec::new()));
        }
    }
    for (id, path) in &parts.paths {
        if universe.holds(path, depth) && !covered(path) {
            part_ids.push(id.clone());
            patterns.push(path.clone());
        }
    }
    let prefixed = |path: &Path, pattern: &Path, proper: bool| {
        pattern.0.len() <= path.0.len()
            && (!proper || pattern.0.len() < path.0.len())
            && path.0[..pattern.0.len()] == pattern.0[..]
            && path.1[..pattern.1.len()] == pattern.1[..]
    };
    let nodes = universe.order.iter().collect::<Vec<_>>();
    let from = super::windows::walks_from(
        &nodes,
        |symbol: &String| {
            universe
                .graph
                .arguments(symbol)
                .iter()
                .flat_map(|successors| {
                    universe
                        .order
                        .iter()
                        .filter(|next| successors.contains(*next))
                })
                .collect()
        },
        depth,
    );
    let mut waived_by_length = vec![0_u64; depth.saturating_sub(1)];
    for pattern in &patterns {
        if patterns.iter().any(|other| prefixed(pattern, other, true)) {
            continue;
        }
        let last = pattern.0.last().expect("a part has a symbol");
        for length in pattern.0.len().max(2)..=depth {
            let extensions = from
                .get(length - pattern.0.len())
                .and_then(|walks| walks.get(last))
                .copied()
                .unwrap_or(0);
            let count = &mut waived_by_length[length - 2];
            *count = count.saturating_add(extensions);
        }
    }
    for path in taken
        .iter()
        .filter(|(path, lists)| !lists[0].is_empty() && universe.holds(path, depth))
        .map(|(path, _)| path)
    {
        if patterns
            .iter()
            .any(|pattern| prefixed(path, pattern, false))
            && let Some(count) = waived_by_length.get_mut(path.0.len() - 2)
        {
            *count = count.saturating_sub(1);
        }
    }
    let (by_length, saturated) = super::windows::universe_counts(&universe.by_length);
    json!({
        "tier": 1,
        "depth": depth,
        "waived_parts": part_ids,
        "waived_by_length": super::windows::length_counts(&waived_by_length),
        "productions": universe.order.len(),
        "roots": universe.roots.len(),
        "edges": universe.graph.edges(),
        "obligations_by_length": by_length,
        "saturated": saturated,
        "listing": {"max": max, "unlisted_frontier": 0},
        "items": items,
        "outside_universe": outside,
    })
}

/// The syntax paths family of a document whose definition could not be read: no universe, and
/// why.
pub(super) fn unread(depth: usize, reason: &str) -> Value {
    json!({"tier": 1, "depth": depth, "items": [], "outside_universe": [], "reason": reason})
}

/// What [`derive`] gives the document's derivation: `(covered, obligations)` (`None` without a
/// universe) and the family's targets, in item order.
pub(super) struct Derived {
    pub(super) counts: Option<(usize, usize)>,
    pub(super) targets: Vec<Value>,
    /// The open frontier paths the listing leaves out ([`super::truncate`]): each an open
    /// target of the family that the document does not list.
    pub(super) unlisted: usize,
}

/// Fill the derived part of the syntax paths family `family` ([`family`]): each item's `id`,
/// `obligation`, `covered` and `touched_only_by`, the counts and the measure, and a target per
/// open path on the frontier. `syntax` are the syntax family's items as [`super::derive`] named
/// them, whose names a path's id spells (`path:<production>/<position>/<production>...`), and
/// `waived` the obligation waivers (`[[waiver]] check = "obligation"`), reason by item id. An item a front end added (kind [`FIELD_VALUES`])
/// is named by its front end (`path:<krs.item>`), states its own frontier, its target's text
/// (`krs.target`) and the field values it joins (`krs.parts`, their `krs.item`s): a field value
/// waived while unreached waives every joint value that holds it, since an instance that binds
/// the joint value binds each of its field values.
///
/// A path no waiver names whose first production a waiver waives while it is unreached, or one of
/// whose prefixes (a path of its first symbols, two or more) a waiver waives while no program
/// covers it, is `waived` too, with `waived_by` naming that item: a fired instance touches the
/// first position of each path it records (a position of its own text, or the root of a value it
/// reads), so the reason that no instance touches the production, or no instance records the
/// prefix, is one that no instance records the path. No other part waives it: a path's later
/// symbols lie below a touched position without being touched themselves.
pub(super) fn derive(
    family: &mut Value,
    syntax: &[Value],
    waived: &BTreeMap<String, Value>,
    open: &std::collections::BTreeSet<String>,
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
    // Each production's name, its syntax item's id without `syntax:`, and whether it is waived
    // while unreached.
    let productions = syntax
        .iter()
        .filter(|item| item["kind"] == PRODUCTION)
        .filter_map(|item| {
            let id = item["id"].as_str()?;
            Some((item["symbol"].as_str()?, (id, item)))
        })
        .collect::<BTreeMap<_, _>>();
    // Each field value a front end added, by its name (`krs.item`).
    let field_values = syntax
        .iter()
        .filter(|item| item["kind"] == FIELD_VALUE)
        .filter_map(|item| Some((item["krs"]["item"].as_str()?, item)))
        .collect::<BTreeMap<_, _>>();
    let name = |symbol: &str| {
        productions.get(symbol).map_or_else(
            || symbol.to_owned(),
            |(id, _)| id.strip_prefix("syntax:").unwrap_or(id).to_owned(),
        )
    };
    let listing = family["listing"].clone();
    let family_lengths = family["obligations_by_length"].clone();
    let Some(items) = family.get_mut("items").and_then(Value::as_array_mut) else {
        return none;
    };
    let mut targets = Vec::new();
    let mut by_length = BTreeMap::<u64, [usize; 2]>::new();
    let mut covered_count = 0;
    let mut frontier_count = 0;
    // The paths waived while open, by their symbols and positions.
    let mut waived_paths = BTreeMap::<Path, String>::new();
    let mut prefix_programs = BTreeMap::<Path, Value>::new();
    for item in items.iter_mut() {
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
        let covered_by = ids(&item["covered_by"]);
        let covered = !covered_by.is_empty() || item["status"] == REACHED;
        let length = item["length"].as_u64().unwrap_or(0);
        let counts = by_length.entry(length).or_default();
        counts[0] += 1;
        counts[1] += usize::from(covered);
        covered_count += usize::from(covered);
        item["obligation"] = json!(true);
        item["covered"] = json!(covered);
        item["status"] = json!(if covered { REACHED } else { UNREACHED });
        item["touched_only_by"] = json!(if covered {
            Vec::new()
        } else {
            without(ids(&item["uncounted"]), &[])
        });
        if item["kind"] == FIELD_VALUES {
            let id = format!("path:{}", item["krs"]["item"].as_str().unwrap_or_default());
            item["id"] = json!(id);
            if covered || waived.contains_key(&id) {
                continue;
            }
            // A field value of the joint values waived while unreached waives them.
            let by_part = item["krs"]["parts"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .find_map(|part| {
                    let value = field_values.get(part)?;
                    let id = value["id"].as_str()?;
                    (value["covered"] == false && waived.contains_key(id)).then(|| id.to_owned())
                });
            if let Some(by) = by_part {
                item["unwaived_status"] = json!(UNREACHED);
                item["status"] = json!(WAIVED);
                item["waiver"] = waived.get(&by).cloned().unwrap_or_default();
                item["waived_by"] = json!(by);
                continue;
            }
            if item["frontier"] != true {
                continue;
            }
            frontier_count += 1;
            let (file, line) = position(item);
            let touched = ids(&item["touched_only_by"]);
            targets.push(json!({
                "family": "syntax_paths",
                "item": id,
                "text": format!(
                    "{}{}",
                    item["krs"]["target"].as_str().unwrap_or_default(),
                    super::touched_note(&touched, open)
                ),
                "file": file,
                "line": line,
                "programs": item["programs"].clone(),
                "pattern": null,
                "fuzz": null,
            }));
            continue;
        }
        let symbols = item["symbols"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let positions = item["positions"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_u64)
            .filter_map(|position| usize::try_from(position).ok())
            .collect::<Vec<_>>();
        let names = symbols
            .iter()
            .map(|symbol| name(symbol))
            .collect::<Vec<_>>();
        let mut spelled = names[0].clone();
        for (position, name) in positions.iter().zip(&names[1..]) {
            spelled.push_str(&format!("/{position}/{name}"));
        }
        let id = format!("path:{spelled}");
        item["id"] = json!(id);
        let path = (symbols.clone(), positions.clone());
        if covered {
            prefix_programs.insert(path, item["covered_by"].clone());
            continue;
        }
        if waived.contains_key(&id) {
            waived_paths.insert(path.clone(), id.clone());
        }
        // The first production waived while unreached, then a prefix waived while open, which
        // precedes this path in item order.
        let first = productions.get(symbols[0].as_str()).and_then(|(id, item)| {
            (item["covered"] == false && waived.contains_key(*id)).then(|| (*id).to_owned())
        });
        let by_part = first.or_else(|| {
            (2..symbols.len()).rev().find_map(|length| {
                waived_paths
                    .get(&(symbols[..length].to_vec(), positions[..length - 1].to_vec()))
                    .cloned()
            })
        });
        if !waived.contains_key(&id)
            && let Some(by) = by_part
        {
            waived_paths.insert(path, by.clone());
            item["unwaived_status"] = json!(UNREACHED);
            item["status"] = json!(WAIVED);
            item["waiver"] = waived.get(&by).cloned().unwrap_or_default();
            item["waived_by"] = json!(by);
            continue;
        }
        if item["frontier"] != true {
            continue;
        }
        frontier_count += 1;
        let mut text = format!("a case in which a fired step touches {}", names[0]);
        for (index, (position, name)) in positions.iter().zip(&names[1..]).enumerate() {
            text.push_str(&if index == 0 {
                format!(" holding {name} at argument {position}")
            } else {
                format!(", which holds {name} at argument {position}")
            });
        }
        let prefix = (
            symbols[..symbols.len() - 1].to_vec(),
            positions[..positions.len() - 1].to_vec(),
        );
        let programs = if prefix.0.len() == 1 {
            productions
                .get(symbols[0].as_str())
                .map_or(Value::Array(Vec::new()), |(_, item)| {
                    item["reached_by"].clone()
                })
        } else {
            prefix_programs
                .get(&prefix)
                .cloned()
                .unwrap_or(Value::Array(Vec::new()))
        };
        let reached = ids(&programs);
        // The cases that reached the prefix, the templates of a case that extends it.
        let prefix_text = if prefix.0.len() == 1 {
            names[0].clone()
        } else {
            format!("its first {} productions", prefix.0.len())
        };
        text.push_str(&if reached.is_empty() {
            format!("; no comparable case reaches {prefix_text}")
        } else {
            format!(
                "; the comparable cases that reach {prefix_text}: {}",
                reached.join(", ")
            )
        });
        let first_production = productions
            .get(symbols[0].as_str())
            .map_or(&Value::Null, |(_, item)| *item);
        let (file, line) = position(first_production);
        targets.push(json!({
            "family": "syntax_paths",
            "item": id,
            "text": text,
            "file": file,
            "line": line,
            "programs": programs,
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
    // The frontier items this derivation counted, those it left out included, and those an
    // earlier one left out.
    let frontier_count = frontier_count + prior;
    let waived_count = items.iter().filter(|item| item["status"] == WAIVED).count();
    // The universe: the graph's paths, counted, and the front end's joint field values, listed.
    let mut universe = super::universe_lengths(&family_lengths);
    for item in items.iter().filter(|item| item["kind"] == FIELD_VALUES) {
        let length = item["length"].as_u64().unwrap_or(0);
        let count = universe.entry(length).or_default();
        *count = count.saturating_add(1);
    }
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
    let kind = |kind: &str| {
        let of_kind = items
            .iter()
            .filter(|item| item["kind"] == kind)
            .collect::<Vec<_>>();
        json!({
            "obligations": of_kind.len(),
            "covered": of_kind.iter().filter(|item| item["covered"] == true).count(),
        })
    };
    let (mut paths, field_values) = (kind(PATH), kind(FIELD_VALUES));
    let field_value_count = field_values["obligations"].as_u64().unwrap_or(0);
    paths["obligations"] = json!((obligations as u64).saturating_sub(field_value_count));
    let listed = items.len();
    family["listing"]["unlisted_frontier"] = json!(unlisted);
    family["listing"]["listed"] = json!(listed);
    super::listing_warning(family, "syntax paths", "path");
    family["obligations"] = json!(obligations);
    family["covered"] = json!(covered_count);
    family["measure"] = measure(covered_count, obligations);
    family["counts"] = json!({
        "reached": covered_count,
        "unreached": obligations.saturating_sub(covered_count + waived_count),
        "waived": waived_count,
        "frontier": frontier_count,
        "unlisted_frontier": unlisted,
        "by_length": lengths,
        "paths": paths,
        "field_values": field_values,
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
