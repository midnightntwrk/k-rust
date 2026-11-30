//! The process's one rule-bubble parse cache, shared by every load kink makes.
//!
//! kink loads one definition many times: its baseline, then the definition each mutation edits
//! (kink-flow resolves every mutation by loading the patched definition). Nearly all of a load is
//! parsing rule bubbles, and an edit leaves most bubbles' parses unchanged. k-rust's
//! [`BubbleParseCache`] keys a parse on everything it is a function of: the digest of the inputs
//! of the rule grammar of the bubble's module (every syntax sentence that module's rule grammar
//! is built from, without position attributes), the bubble's text, and the parse's flags. So an
//! edit to a rule body misses only on that rule, and an edit to a production, token, priority or
//! configuration re-keys every module whose grammar sees it; neither reuses a parse made under a
//! different grammar or text. Failed parses are never cached, and a hit's spans are re-stamped
//! at its own source and offset, so a load through the cache returns the definition an uncached
//! load returns (k-rust re-parses the first hit of every load and panics on a difference).
//!
//! The active cache is per thread in k-rust; [`load_for_compilation_cached`] enters it on the
//! thread that makes the load, so a load on a job thread uses the same cache as one on the
//! calling thread.
//!
//! The cache holds at most [`BubbleParseCache::DEFAULT_CAPACITY`] entries, evicting the least
//! recently used; one entry per distinct (grammar digest, module, bubble text, flags).

use std::sync::{Arc, OnceLock};

use k_rust::inner::{BubbleParseCache, BubbleParseCacheStats, with_bubble_parse_cache};
use k_rust::outer::{
    LoadError, LoadOptions, LoadedDefinition, ResolvedSource, SourceResolver, load_for_compilation,
};

/// The process's bubble-parse cache.
#[must_use]
pub fn bubble_parse_cache() -> &'static Arc<BubbleParseCache> {
    static CACHE: OnceLock<Arc<BubbleParseCache>> = OnceLock::new();
    CACHE.get_or_init(|| Arc::new(BubbleParseCache::new()))
}

/// What the process's bubble-parse cache has done so far.
#[must_use]
pub fn bubble_parse_stats() -> BubbleParseCacheStats {
    bubble_parse_cache().stats()
}

/// k-rust `load_for_compilation`, with its rule bubbles parsed through the process's cache.
///
/// # Errors
///
/// Returns the k-rust load error unchanged.
pub fn load_for_compilation_cached(
    entry: ResolvedSource,
    main_module: impl Into<String>,
    syntax_module: Option<&str>,
    resolver: &mut impl SourceResolver,
    options: &LoadOptions,
) -> Result<(LoadedDefinition, String), LoadError> {
    with_bubble_parse_cache(bubble_parse_cache(), || {
        load_for_compilation(entry, main_module, syntax_module, resolver, options)
    })
}
