//! ENDCHECK lane A, step 0: the hooks the native controls declare. For each control, the hook
//! names of its hooked sorts and hooked symbols in the module its end.toml names and the modules
//! that module imports (the text the sweep loads), read with k-rust-kore. Printed: the controls
//! each hook blocks, and a greedy order of hooks by the controls they unblock together.
//!
//! Run: `cargo test -p k-rust-backend --no-default-features --features z3 --test counterex --
//! --ignored --nocapture --exact census::census`.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_kore::kore::{
    ast::{Attributes, Definition, Pattern, Sentence},
    parser::parse_definition,
};

use super::sweep::root;

/// The string argument of the attribute `hook{}("NAME")`, if any.
pub(super) fn hook_name(attributes: &Attributes) -> Option<String> {
    attributes.0.iter().find_map(|a| match a {
        Pattern::Application { symbol, arguments } if symbol.name == "hook" => {
            match arguments.as_slice() {
                [Pattern::String(s)] => Some(String::from_utf8_lossy(s.as_bytes()).into_owned()),
                _ => Some("<hook of another form>".into()),
            }
        }
        _ => None,
    })
}

/// The hooks of `module` and the modules it imports: (sort hooks, symbol hooks). A sort or
/// symbol declared `hooked-` without a hook attribute is recorded as `<no hook attribute>`.
fn hooks(
    definition: &Definition,
    module: &str,
    seen: &mut BTreeSet<String>,
    out: &mut (BTreeSet<String>, BTreeSet<String>),
) {
    if !seen.insert(module.to_string()) {
        return;
    }
    let Some(m) = definition.modules.iter().find(|m| m.name == module) else {
        return;
    };
    for s in &m.sentences {
        match s {
            Sentence::Import { module, .. } => hooks(definition, module, seen, out),
            Sentence::SortDeclaration {
                hooked, attributes, ..
            } => match hook_name(attributes) {
                Some(h) => {
                    out.0.insert(h);
                }
                None if *hooked => {
                    out.0.insert("<no hook attribute>".into());
                }
                None => {}
            },
            Sentence::SymbolDeclaration {
                hooked, attributes, ..
            } => match hook_name(attributes) {
                Some(h) => {
                    out.1.insert(h);
                }
                None if *hooked => {
                    out.1.insert("<no hook attribute>".into());
                }
                None => {}
            },
            _ => {}
        }
    }
}

/// The module an end.toml names (`module = "..."`), else the definition's last module.
fn module_of(dir: &std::path::Path, definition: &Definition) -> Option<String> {
    let end = std::fs::read_to_string(dir.join("end.toml")).ok()?;
    let table: toml::Table = end.parse().ok()?;
    table
        .get("module")
        .and_then(|m| m.as_str())
        .map(str::to_string)
        .or_else(|| definition.modules.last().map(|m| m.name.clone()))
}

/// Every control's hooks: dir -> (sort hooks, symbol hooks).
pub(super) fn control_hooks() -> BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)> {
    let base = root().join("krs/semantics/kore/native/controls");
    let mut out = BTreeMap::new();
    let mut dirs: Vec<_> = std::fs::read_dir(&base)
        .expect("controls")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    for dir in dirs {
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        let Ok(source) = std::fs::read_to_string(dir.join(format!("{name}.kore"))) else {
            continue;
        };
        let Ok(definition) = parse_definition(&source) else {
            continue;
        };
        let Some(module) = module_of(&dir, &definition) else {
            continue;
        };
        let mut h = (BTreeSet::new(), BTreeSet::new());
        hooks(&definition, &module, &mut BTreeSet::new(), &mut h);
        out.insert(name, h);
    }
    out
}

/// The curated hook set (lane A, step 2): the sorts of Bool, Int and String, and the hooks whose
/// meaning an entry's hook rows state (t714, t33, t31, t730, t713; INT.add, sub, mul, the INT
/// comparisons and BOOL.and, or, not as t405 (A) and cases/c05-hooks read domains.md).
const CURATED: &[&str] = &[
    "BOOL.Bool",
    "INT.Int",
    "STRING.String",
    "BOOL.and",
    "BOOL.or",
    "BOOL.not",
    "BOOL.xor",
    "BOOL.implies",
    "BOOL.eq",
    "BOOL.ne",
    "BOOL.andThen",
    "BOOL.orElse",
    "INT.add",
    "INT.sub",
    "INT.mul",
    "INT.lt",
    "INT.le",
    "INT.gt",
    "INT.ge",
    "INT.eq",
    "INT.ne",
    "INT.tdiv",
    "INT.tmod",
    "INT.ediv",
    "INT.emod",
    "STRING.concat",
    "STRING.eq",
    "STRING.length",
];
const CURATED_CHR: &[&str] = &[
    "BOOL.Bool",
    "INT.Int",
    "STRING.String",
    "BOOL.and",
    "BOOL.or",
    "BOOL.not",
    "BOOL.xor",
    "BOOL.implies",
    "BOOL.eq",
    "BOOL.ne",
    "BOOL.andThen",
    "BOOL.orElse",
    "INT.add",
    "INT.sub",
    "INT.mul",
    "INT.lt",
    "INT.le",
    "INT.gt",
    "INT.ge",
    "INT.eq",
    "INT.ne",
    "INT.tdiv",
    "INT.tmod",
    "INT.ediv",
    "INT.emod",
    "STRING.concat",
    "STRING.eq",
    "STRING.length",
    "STRING.chr",
];

#[test]
#[ignore = "research harness: ENDCHECK hook census"]
fn census() {
    let all = control_hooks();
    let hooked: BTreeMap<&String, BTreeSet<String>> = all
        .iter()
        .filter(|(_, (s, f))| !s.is_empty() || !f.is_empty())
        .map(|(d, (s, f))| (d, s.iter().chain(f).cloned().collect()))
        .collect();
    println!(
        "controls parsed: {}; with a hooked sort or symbol: {}",
        all.len(),
        hooked.len()
    );
    let mut by_sort: BTreeMap<&String, usize> = BTreeMap::new();
    let mut by_symbol: BTreeMap<&String, usize> = BTreeMap::new();
    for (s, f) in all.values() {
        for h in s {
            *by_sort.entry(h).or_default() += 1;
        }
        for h in f {
            *by_symbol.entry(h).or_default() += 1;
        }
    }
    let top = |m: &BTreeMap<&String, usize>, n: usize| {
        let mut v: Vec<_> = m.iter().map(|(k, v)| (*v, (*k).clone())).collect();
        v.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        v.into_iter().take(n).collect::<Vec<_>>()
    };
    println!("sort hooks (controls declaring): {:?}", top(&by_sort, 40));
    println!(
        "symbol hooks (controls declaring): {:?}",
        top(&by_symbol, 80)
    );
    // Controls a hook alone blocks: the hook is the only one the control needs.
    let mut alone: BTreeMap<&String, usize> = BTreeMap::new();
    for need in hooked.values() {
        if need.len() == 1 {
            *alone.entry(need.iter().next().unwrap()).or_default() += 1;
        }
    }
    println!("hooks that alone block a control: {:?}", top(&alone, 30));
    // Greedy: the hook set that unblocks the most controls, one hook at a time.
    let mut chosen: BTreeSet<String> = BTreeSet::new();
    let candidates: BTreeSet<String> = hooked.values().flatten().cloned().collect();
    for _ in 0..30 {
        let unblocked = |c: &BTreeSet<String>| hooked.values().filter(|n| n.is_subset(c)).count();
        let base = unblocked(&chosen);
        // The next hook maximizing the unblocked count; ties by how many controls need it.
        let best = candidates
            .iter()
            .filter(|h| !chosen.contains(*h))
            .map(|h| {
                let mut c = chosen.clone();
                c.insert(h.clone());
                let need = hooked.values().filter(|n| n.contains(h)).count();
                (unblocked(&c), need, h.clone())
            })
            .max_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(b.2.cmp(&a.2)));
        let Some((n, _, h)) = best else { break };
        println!("greedy +{h}: unblocks {n} (+{})", n - base);
        chosen.insert(h);
    }
    // The ceiling of controls the curated table can unblock: those whose every hook is in it.
    for (label, set) in [("curated", CURATED), ("curated + STRING.chr", CURATED_CHR)] {
        let set: BTreeSet<String> = set.iter().map(|s| s.to_string()).collect();
        let n = hooked.values().filter(|n| n.is_subset(&set)).count();
        println!("{label}: {n} controls have every hook in the set");
    }
    // The controls the Bool carrier and BOOL hooks alone unblock (engine.rs, BOOL_OPS).
    let bool_set: BTreeSet<String> = CURATED
        .iter()
        .filter(|s| s.starts_with("BOOL."))
        .map(|s| s.to_string())
        .collect();
    let bool_only: Vec<&String> = hooked
        .iter()
        .filter(|(_, n)| n.is_subset(&bool_set))
        .map(|(d, _)| *d)
        .collect();
    println!("BOOL-only controls ({}): {bool_only:?}", bool_only.len());
    // A text outside the controls directory (a control not on this branch), by path.
    if let Ok(path) = std::env::var("CENSUS_TEXT") {
        let source = std::fs::read_to_string(&path).expect("CENSUS_TEXT");
        let definition = parse_definition(&source).expect("CENSUS_TEXT parses");
        let module = definition.modules.last().expect("a module").name.clone();
        let mut h = (BTreeSet::new(), BTreeSet::new());
        hooks(&definition, &module, &mut BTreeSet::new(), &mut h);
        println!("CENSUS_TEXT {path}: {h:?}");
    }
    for dir in [
        "c4111-chrrec-t802-chr-surrogate-written-one-value",
        "c4247-h2none5-t447-replaceat-negative-start-written-one-value",
        "c5342-kdc1345-t836c-t397-decided-replaceat-unnamed-unread",
    ] {
        println!("validation case {dir}: {:?}", all.get(dir));
    }
}
