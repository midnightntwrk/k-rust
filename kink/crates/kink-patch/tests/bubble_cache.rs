//! The process's bubble-parse cache ([`kink_patch::bubble_parse_cache`]) behind every kink load.
//!
//! This file holds one test, so its process's cache sees no other test's loads and the counters'
//! deltas are this test's alone.

#[path = "../../../testdata/k/support.rs"]
mod support;

use k_rust::builtin;
use k_rust::definition::Sentence;
use k_rust::outer::{ResolvedSource, load_for_compilation};
use kink_patch::{Baseline, bubble_parse_stats};

/// `a + a + b` groups to the left under `[left] ` and to the right under `[right]`; the two
/// spellings have the same length, so the rule has the same text at the same offsets in both
/// sources, and only the grammar tells its two parses apart.
const ASSOC: &str = r#"module ASSOC
  imports INT
  syntax Exp ::= "a" | "b" | Exp "+" Exp ASSOCIATIVITY
  rule [r]: a + a + b => b
endmodule
"#;

fn text(associativity: &str) -> String {
    ASSOC.replace("ASSOCIATIVITY", associativity)
}

fn cached(text: &str) -> Baseline {
    let mut resolver = |_: &str, name: &str| {
        builtin::embedded(name).ok_or_else(|| format!("{name} is not embedded"))
    };
    Baseline::load(
        ResolvedSource::new("assoc.k", text),
        "ASSOC",
        None,
        &mut resolver,
        &support::options(),
    )
    .expect("the fixture loads")
}

fn uncached(text: &str) -> Baseline {
    let mut resolver = |_: &str, name: &str| {
        builtin::embedded(name).ok_or_else(|| format!("{name} is not embedded"))
    };
    let (loaded, _) = load_for_compilation(
        ResolvedSource::new("assoc.k", text),
        "ASSOC",
        None,
        &mut resolver,
        &support::options(),
    )
    .expect("the fixture loads");
    Baseline::new(loaded)
}

/// The loaded definition and its load-time warnings, which a load through the cache must keep.
fn loaded(
    baseline: &Baseline,
) -> (
    &k_rust::definition::Definition,
    &[k_rust::diagnostic::Diagnostic],
) {
    (baseline.definition(), baseline.loaded().diagnostics())
}

fn rule(baseline: &Baseline) -> Sentence {
    baseline
        .sentence(&support::rule(baseline, "ASSOC.r"))
        .expect("the rule is a sentence")
        .clone()
}

/// A second load of a definition, on another thread, parses no bubble it can take from the
/// cache and returns what an uncached load returns; a load whose grammar groups `+` the other
/// way parses that module's bubbles again, and its rule is the uncached load's, not the cached
/// parse made under the first grammar.
#[test]
fn loads_share_parses_and_a_grammar_edit_parses_again() {
    let left = text("[left] ");
    let start = bubble_parse_stats();
    let first = cached(&left);
    let after_first = bubble_parse_stats();
    assert!(after_first.misses > start.misses, "{after_first:?}");

    let second = std::thread::scope(|scope| scope.spawn(|| cached(&left)).join().unwrap());
    let after_second = bubble_parse_stats();
    assert!(after_second.hits > after_first.hits, "{after_second:?}");
    // Only what the first load could not store is parsed again.
    assert_eq!(
        after_second.misses - after_first.misses,
        after_first.uncacheable - start.uncacheable,
        "{after_second:?}"
    );
    assert_eq!(loaded(&second), loaded(&first));
    assert_eq!(loaded(&first), loaded(&uncached(&left)));

    let right = text("[right]");
    let edited = cached(&right);
    let after_edit = bubble_parse_stats();
    // The edited module's bubbles miss besides those no load can store; the prelude's, whose
    // grammars do not see the edit, hit.
    assert!(
        after_edit.misses - after_second.misses > after_first.uncacheable - start.uncacheable,
        "{after_edit:?}"
    );
    assert!(after_edit.hits > after_second.hits, "{after_edit:?}");
    assert_ne!(rule(&edited), rule(&first), "the grouping is the grammar's");
    assert_eq!(loaded(&edited), loaded(&uncached(&right)));
}
