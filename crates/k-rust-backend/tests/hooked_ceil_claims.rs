//! A diagnostic, run by hand: the ceil equations of a loaded definition at an application of a
//! hooked symbol that carry `simplification` (claims, kk:t217, never sentences of the theory),
//! each with the backend's own row of `builtin::HOST_HOOK_DOMAINS` for its hook, whether that row
//! states the same condition, and the execution sites whose filters admit the equation, none
//! where the gate every site asks withholds it (`BackendDefinition::ceil_claim_withheld`). It
//! decides nothing.
//!
//! The sites, by the shape each admits (code reading, crates/k-rust-backend/src):
//! - `simplify::apply_ceil_theory`: every ceil equation, before any row is read;
//! - `definedness::ceil_theory_instance` (the walk's `ceil_term`, `ceil_equations_stating_defined`):
//!   no `requires`, no unbound result variable, a predicate right side; before any row is read;
//! - `deferred::ceil_equation` (D2): the same shape, after the hook's own evaluation;
//! - `definedness::conditional_ceil_lemmas` (the solver's domain lemmas): a `requires`, a
//!   predicate right side, no unbound result variable.

use std::collections::BTreeMap;
use std::fs;

use k_rust_backend::builtin::{TableDomain, host_hook_domain, host_hook_row};
use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::externalize;
use k_rust_backend::rule::{RewriteRule, RuleRhs};
use k_rust_backend::term::TermKind;
use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::printer::Printer;

/// The execution sites whose filters admit `rule`, a ceil equation: none where the gate every
/// site asks withholds it (`BackendDefinition::ceil_claim_withheld`).
fn admitting_sites(definition: &BackendDefinition, rule: &RewriteRule) -> Vec<&'static str> {
    if definition.ceil_claim_withheld(rule) {
        return Vec::new();
    }
    let predicates = matches!(rule.rhs, RuleRhs::Predicates(_));
    let bound = rule.computed_attributes.unbound_result_variables.is_empty();
    let mut sites = vec!["simplify::apply_ceil_theory"];
    if rule.requires.is_empty() && bound && predicates {
        sites.push("definedness::ceil_theory_instance");
        sites.push("deferred::ceil_equation");
    }
    if !rule.requires.is_empty() && bound && predicates {
        sites.push("definedness::conditional_ceil_lemmas");
    }
    sites
}

#[test]
#[ignore = "a diagnostic over one definition, run by hand"]
fn hooked_ceil_claims_and_host_rows() {
    // EXECCLAIM_DEFINITION=PATH[:MODULE] (the last module when none is named),
    // EXECCLAIM_OUT=file: one block per hooked ceil equation, and a summary.
    let definition = std::env::var("EXECCLAIM_DEFINITION").expect("EXECCLAIM_DEFINITION");
    let (path, module) = match definition.rsplit_once(':') {
        Some((path, module)) if !module.contains('/') => (path.to_owned(), Some(module.to_owned())),
        _ => (definition.clone(), None),
    };
    let out = std::env::var("EXECCLAIM_OUT").expect("EXECCLAIM_OUT");
    let parsed = parse_definition(&fs::read_to_string(&path).unwrap()).unwrap();
    let module = module.unwrap_or_else(|| parsed.modules.last().unwrap().name.clone());
    let loaded = BackendDefinition::internalize(&parsed, &module).unwrap();
    let print =
        |pattern: &k_rust_kore::kore::ast::Pattern| Printer::compact().print_pattern(pattern);
    let mut lines = vec![format!("definition {path} module {module}")];
    // (claim, row) -> count, row one of: none, includes, exactly-same, exactly-other.
    let mut counts = BTreeMap::<(bool, &str), usize>::new();
    let mut candidates = Vec::new();
    // The ceil equations the gate withholds at every site.
    let mut withheld = Vec::new();
    for rule in loaded
        .ceil_theory()
        .values()
        .flat_map(BTreeMap::values)
        .flatten()
    {
        if loaded.ceil_claim_withheld(rule) {
            withheld.push(rule.attributes.unique_id.clone());
        }
        let TermKind::Application { symbol, .. } = rule.lhs.kind() else {
            // A ceil equation whose left side is no application (a collection or a variable at a
            // shared index): no row of the table is keyed by it; listed, not judged.
            *counts
                .entry((rule.attributes.simplification, "not-an-application"))
                .or_default() += 1;
            lines.push(format!(
                "{} {} not an application: lhs {}, sites [{}]",
                if rule.attributes.simplification {
                    "claim"
                } else {
                    "plain"
                },
                rule.attributes.unique_id,
                print(&externalize::term(&rule.lhs)),
                admitting_sites(&loaded, rule).join(", ")
            ));
            continue;
        };
        let Some(hook) = symbol.attributes.hook.as_deref() else {
            continue;
        };
        let claim = rule.attributes.simplification;
        let stated = match &rule.rhs {
            RuleRhs::Predicates(predicates) => Some(predicates.clone()),
            RuleRhs::Top => Some(Vec::new()),
            _ => None,
        };
        let row = host_hook_row(&loaded, symbol);
        let domain = host_hook_domain(&loaded, &rule.lhs);
        let same = |condition: &Vec<k_rust_backend::rule::Predicate>| {
            rule.requires.is_empty()
                && stated.as_ref().is_some_and(|stated| {
                    // The row states the domain beyond the arguments': a written `\ceil` of a
                    // bare variable (an argument's own definedness) is no part of it.
                    let keep = |p: &&k_rust_backend::rule::Predicate| match p {
                        k_rust_backend::rule::Predicate::True => false,
                        k_rust_backend::rule::Predicate::Ceil(t)
                        | k_rust_backend::rule::Predicate::Defined(t) => {
                            !matches!(t.kind(), TermKind::Variable(..))
                        }
                        _ => true,
                    };
                    let mut left: Vec<_> = stated.iter().filter(keep).collect();
                    let mut right: Vec<_> = condition.iter().filter(keep).collect();
                    left.sort();
                    right.sort();
                    left == right
                })
        };
        let verdict = match &domain {
            None => "none",
            Some(TableDomain::Includes(_)) => "includes",
            Some(TableDomain::Exactly(condition)) if same(condition) => "exactly-same",
            Some(TableDomain::Exactly(_)) => "exactly-other",
        };
        *counts.entry((claim, verdict)).or_default() += 1;
        let sites = admitting_sites(&loaded, rule);
        let origin = rule.attributes.origins.first();
        lines.push(format!(
            "{} {} at {} hook {hook}: row {verdict} ({}), requires {}, sites [{}]",
            if claim { "claim" } else { "plain" },
            rule.attributes.unique_id,
            symbol.name,
            row.map_or("-", |row| row.entry),
            if rule.requires.is_empty() {
                "none"
            } else {
                "some"
            },
            sites.join(", ")
        ));
        lines.push(format!(
            "  source {} location {}",
            origin.and_then(|o| o.source.as_deref()).unwrap_or("-"),
            origin.and_then(|o| o.location.as_deref()).unwrap_or("-")
        ));
        lines.push(format!("  lhs {}", print(&externalize::term(&rule.lhs))));
        if let Some(stated) = &stated {
            let sort = rule.lhs.sort();
            lines.push(format!(
                "  rhs {}",
                externalize::predicates_pattern(
                    stated,
                    &sort,
                    |p| externalize::predicate_pattern(p, &sort),
                    externalize::ConjunctionShape::Flat,
                )
                .map_or_else(|| "\\top".to_owned(), |p| print(&p))
            ));
        }
        if let Some(TableDomain::Exactly(c) | TableDomain::Includes(c)) = &domain {
            let sort = rule.lhs.sort();
            lines.push(format!(
                "  row condition {}",
                externalize::predicates_pattern(
                    c,
                    &sort,
                    |p| externalize::predicate_pattern(p, &sort),
                    externalize::ConjunctionShape::Flat,
                )
                .map_or_else(|| "\\top".to_owned(), |p| print(&p))
            ));
        }
        if claim && verdict != "exactly-same" {
            candidates.push(rule.attributes.unique_id.clone());
        }
    }
    lines.push(String::new());
    lines.push("summary (claim?, row verdict) count:".to_owned());
    for ((claim, verdict), count) in &counts {
        lines.push(format!(
            "  {} {verdict} {count}",
            if *claim { "claim" } else { "plain" }
        ));
    }
    lines.push(format!(
        "candidates (claim with no row deciding the same condition): {}",
        candidates.len()
    ));
    lines.push(format!(
        "withheld at every site by the gate: {} [{}]",
        withheld.len(),
        withheld.join(", ")
    ));
    lines.push(String::new());
    print!("{}", lines[lines.len() - counts.len() - 4..].join("\n"));
    fs::write(out, lines.join("\n")).unwrap();
}
