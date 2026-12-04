//! Timing of the rule-bubble parse cache on a large definition: two loads of one definition in
//! one process, the second with the cache warm, as kink loads an edited definition per
//! mutation. Ignored; run by hand, preferably in a release build:
//!
//! ```sh
//! cargo test --release -p k-rust --no-default-features --features z3-inference,cli \
//!     --test all -- --ignored --nocapture bubble_cache_timing::
//! ```
//!
//! `BUBBLE_CACHE_TIMING_DEFINITION`, `_MAIN` and `_SYNTAX` choose another definition (default
//! KRS's `krs/semantics/kore/native/kore.k`, `KORE-NATIVE`, `KORE-NATIVE-SYNTAX`), loaded with the
//! options kink's corpus resolver uses.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use k_rust::builtin;
use k_rust::inner::{BubbleParseCache, with_bubble_parse_cache};
use k_rust::kompile::CompilationBackend;
use k_rust::native::FileResolver;
use k_rust::outer::{LoadOptions, load_for_compilation_timed};

#[test]
#[ignore = "loads a large definition twice; run by hand for the timings"]
fn a_second_load_of_a_large_definition_reads_its_bubbles_from_the_cache() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let definition = std::env::var("BUBBLE_CACHE_TIMING_DEFINITION").map_or_else(
        |_| root.join("krs/semantics/kore/native/kore.k"),
        PathBuf::from,
    );
    let main = std::env::var("BUBBLE_CACHE_TIMING_MAIN").unwrap_or_else(|_| "KORE-NATIVE".into());
    let syntax =
        std::env::var("BUBBLE_CACHE_TIMING_SYNTAX").unwrap_or_else(|_| "KORE-NATIVE-SYNTAX".into());
    let options = LoadOptions {
        implicit_sources: vec![
            builtin::embedded("kast.md").expect("embedded kast"),
            builtin::embedded("prelude.md").expect("embedded prelude"),
        ],
        excluded_module_attributes: vec![
            CompilationBackend::Rust
                .excluded_module_attribute()
                .to_owned(),
        ],
        ..LoadOptions::default()
    };
    let cache = Arc::new(BubbleParseCache::new());
    let mut printed = Vec::new();
    let mut rounds = Vec::new();
    for round in ["cold", "warm"] {
        let mut resolver = FileResolver::new(&root, []);
        let entry = resolver
            .load_entry(&definition)
            .expect("the definition is readable");
        let started = Instant::now();
        let (loaded, _, timings) = with_bubble_parse_cache(&cache, || {
            load_for_compilation_timed(entry, &main, Some(&syntax), &mut resolver, &options)
        })
        .unwrap_or_else(|error| panic!("{} loads: {error}", definition.display()));
        let seconds = started.elapsed().as_secs_f64();
        let stats = cache.stats();
        eprintln!("{round} load: {seconds:.1} s; cache {stats:?}");
        for phase in &timings.phases {
            if phase.name.contains("bubble") {
                eprintln!(
                    "  {}{}: {:.1} s",
                    "  ".repeat(usize::from(phase.depth)),
                    phase.name,
                    phase.seconds
                );
            }
        }
        printed.push(k_rust::definition::json::to_string(loaded.definition()).expect("encodes"));
        rounds.push(stats);
    }
    assert_eq!(printed[0], printed[1], "the warm load is the cold load");
    let (cold, warm) = (rounds[0], rounds[1]);
    assert_eq!(warm.uncacheable, 0);
    // A cold load can hit already, where two bubbles of one module have the same text.
    assert_eq!(warm.misses, cold.misses, "the warm load parses no bubble");
    assert!(warm.hits > cold.hits);
}

#[test]
fn the_cache_handle_can_be_shared_across_threads() {
    fn shared<T: Send + Sync>() {}
    shared::<BubbleParseCache>();
    let cache = Arc::new(BubbleParseCache::new());
    let other = Arc::clone(&cache);
    std::thread::spawn(move || with_bubble_parse_cache(&other, || ()))
        .join()
        .expect("the thread runs");
    assert_eq!(cache.stats().hits, 0);
}
