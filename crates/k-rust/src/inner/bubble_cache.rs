//! A cache of rule-bubble parses that lives across loads, so that a
//! load of an edited definition parses only the bubbles whose parse can differ.
//!
//! The cache is opt-in: a caller creates a [`BubbleParseCache`] and runs its loads inside
//! [`with_bubble_parse_cache`]. Nothing is cached otherwise, so a single compilation pays
//! neither the keys nor the memory.
//!
//! **What a parse is a function of.** `resolve_rule_bubbles_with_resolved` parses a bubble with
//! `Grammar::parse_recording_with_context` over the rule grammar `rule_grammar` builds for the
//! bubble's module. The successful result is a function of:
//! - the grammar, which `rule_grammar` builds from `rule_grammar_view_and_signature` (the
//!   module's signature, with the boundary of its program syntax, plus the ML-SYNTAX and
//!   RULE-CELLS sentences it injects), the synonym denotations of the module's visible sentences
//!   (`SortSynonyms::of_module`, read only when `declares_sort_synonyms` holds), the production
//!   catalog of the module's visible and local sentences (`production_catalog`, the source
//!   production identities a parsed node names), and the attributes of KSEQ's bracket
//!   (`implicit_kseq_bracket`); every other piece of it is fixed by the build (features,
//!   kernel seeds). [`GrammarKeys`] digests exactly these inputs.
//! - the text, the start sort `#RuleContent`, whether the sentence is an anywhere rule, whether
//!   lexing may halt (every sentence type but `alias`), and whether the parse has provenance:
//!   the rest of [`BubbleKey`]. The sentence type and module name are in the key as well,
//!   though they are only reached through `halts` and the grammar.
//! - the parse's source and base offset, which reach the term only as the `span` of its
//!   metadata (`term_metadata`, `build_packed_term`): `base_offset + local`. A cached term holds
//!   its spans relative to its base, and a hit re-stamps them with its own source and base, so
//!   a hit is the term a fresh parse at the new place returns ([`relative_term`],
//!   [`restamped_term`]). A term whose spans are not all of the parse's source at or after its
//!   base, or that carries an origin receipt, is not cached.
//! - process constants: the parse diagnostic work (`DiagnosticWork::from_environment`, read
//!   once per process) and the linked Z3 build. `KRUST_TYPE_INFERENCE_MODE=checked`, read per
//!   parse, bypasses the cache for the whole load, so a checked load always checks.
//!
//! **What the in-memory grammar key leaves out, and why that is sound.** Grammar construction reads no
//! field of a rule, claim, context, context alias, configuration or bubble sentence: every
//! construction step (`from_collected_sentences`, `SortUniverse::new`, `unbound_sorts`,
//! `helpers_over`, the catalog, which keeps productions) gives those kinds nothing. Their only
//! effect is the position of the program-syntax boundary in the view, which the key keeps as one
//! bit per syntax sentence. The position and provenance attributes of a syntax sentence
//! (location, source, offsets, origin, input addresses) reach the grammar only as the
//! declaration sites of lexing halts and precedence conflicts and as rendered production texts,
//! which only errors report; a successful parse's metadata names a production by its identity,
//! which is position-free (`production_identity`). So a rule-body edit, or an edit that shifts
//! the positions of later sentences, keeps every grammar key; a syntax or configuration edit
//! changes the key of every module that sees it, and those bubbles are parsed again.
//!
//! **Errors are never cached.** A failed parse reports declaration sites, halt spans and work
//! limits, and fails the load; it is always recomputed.
//!
//! **Z3.** In-rule sort inference may ask Z3 (`infer_packed_forest_z3`). What decides the parse
//! there is the set of maximal typings of the forest's constraints, enumerated until the solver
//! reports none left, and the candidates are collected into an ordered set before lowering, so
//! the order in which Z3 offers models never reaches the term. The solver is fresh per problem,
//! has no time or resource limit, and the build is one linked Z3 per process. The answer is
//! therefore a function of the grammar and the text, both in the key, and such bubbles are
//! cached; the self-check below re-derives one with Z3 on every load.
//!
//! **Readings.** The parse's registry readings (`LexingWalk::readings`) are stored with the term
//! and returned on a hit, so a caller that keeps them gets the same list.
//!
//! **Self-check.** The first hit of every load, and every `check_interval`-th hit of the handle,
//! is parsed again; the fresh term must be [`Term::identical`] (metadata included) to the
//! re-stamped one and the readings equal. A mismatch in memory panics naming the bubble.
//! A mismatch on disk uses the fresh answer and bypasses the store for the rest of the load.
//!
//! **Bounds.** The in-memory cache holds at most `capacity` entries, evicting the least recently used.
//! The opt-in kcompile disk store uses stricter keys and keeps no in-memory copies (see `disk`).
//!
//! **Cost.** The grammar key of a module combines one digest per syntax sentence of its inputs,
//! each distinct sentence encoded once per load; a hit costs one copy of the term.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use k_rust_backend::open_point::ParameterReading;
use sha2::{Digest, Sha256};

use super::config::implicit_kseq_bracket;
use super::parser::ParseError;
use super::rules::rule_grammar_view_and_signature;
use crate::definition::{AttributeKey, Attributes, ModuleId, ResolvedDefinition, Sentence};
use crate::kast::{Term, TermMetadata, TermSpan};
use crate::provenance::SourceId;

mod disk;

/// The parse of one bubble: the term or the error, with the readings the parse rests on.
pub(super) type BubbleParse = (Result<Term, ParseError>, Vec<ParameterReading>);

/// The position and provenance attributes, which a successful parse never reads from a grammar
/// sentence (module documentation).
const POSITION_KEYS: [AttributeKey; 10] = [
    AttributeKey::Location,
    AttributeKey::Source,
    AttributeKey::SourceId,
    AttributeKey::SentenceStartOffset,
    AttributeKey::SentenceEndOffset,
    AttributeKey::ContentStartLine,
    AttributeKey::ContentStartColumn,
    AttributeKey::ContentStartOffset,
    AttributeKey::Origin,
    AttributeKey::InputAddresses,
];

/// A cache of rule-bubble parses, shared by the loads run inside
/// [`with_bubble_parse_cache`] (module documentation).
pub struct BubbleParseCache {
    disk: Option<disk::Store>,
    capacity: usize,
    check_interval: u64,
    entries: Mutex<Entries>,
    hits: AtomicU64,
    misses: AtomicU64,
    uncacheable: AtomicU64,
    bypassed: AtomicU64,
    self_checks: AtomicU64,
    evictions: AtomicU64,
}

/// What a [`BubbleParseCache`] has done so far.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct BubbleParseCacheStats {
    /// Bubbles answered from the cache.
    pub hits: u64,
    /// Bubbles parsed because no entry had their key.
    pub misses: u64,
    /// Parses that failed or whose term could not be re-stamped, so were not stored.
    pub uncacheable: u64,
    /// Loads run without the cache because checked sort inference was requested.
    pub bypassed: u64,
    /// Hits parsed again and compared with the cached term.
    pub self_checks: u64,
    /// Entries dropped to stay within the capacity.
    pub evictions: u64,
    /// Entries held in memory now.
    pub entries: usize,
}

impl BubbleParseCache {
    /// The default number of entries: several times the bubbles of the largest definitions
    /// measured (about 5,640 in KRS's `kore.k`), so one definition and its edits fit.
    pub const DEFAULT_CAPACITY: usize = 65_536;
    /// The default number of hits between two self-checks, besides the first hit of each load.
    pub const DEFAULT_CHECK_INTERVAL: u64 = 1_024;

    pub fn new() -> Self {
        Self::with_limits(Self::DEFAULT_CAPACITY, Self::DEFAULT_CHECK_INTERVAL)
    }

    /// A cache of at most `capacity` entries that parses again every `check_interval`-th hit
    /// (and the first hit of every load); `check_interval` 1 checks every hit.
    pub fn with_limits(capacity: usize, check_interval: u64) -> Self {
        Self {
            disk: None,
            capacity: capacity.max(1),
            check_interval: check_interval.max(1),
            entries: Mutex::new(Entries::default()),
            hits: AtomicU64::new(0),
            misses: AtomicU64::new(0),
            uncacheable: AtomicU64::new(0),
            bypassed: AtomicU64::new(0),
            self_checks: AtomicU64::new(0),
            evictions: AtomicU64::new(0),
        }
    }

    pub fn stats(&self) -> BubbleParseCacheStats {
        BubbleParseCacheStats {
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
            uncacheable: self.uncacheable.load(Ordering::Relaxed),
            bypassed: self.bypassed.load(Ordering::Relaxed),
            self_checks: self.self_checks.load(Ordering::Relaxed),
            evictions: self.evictions.load(Ordering::Relaxed),
            entries: self.lock().map.len(),
        }
    }

    /// Drop every in-memory entry. The counters and any on-disk entries are kept.
    pub fn clear(&self) {
        let mut entries = self.lock();
        entries.map.clear();
        entries.order.clear();
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Entries> {
        // A panic while the lock is held leaves the map and order consistent: every update of
        // both happens without an intervening call that can panic.
        self.entries
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    pub(super) fn note_bypassed(&self) {
        self.bypassed.fetch_add(1, Ordering::Relaxed);
    }

    /// The parse of the bubble `key` names at `(source, base)`, from the cache or from `parse`,
    /// which must be the uncached parse of exactly that bubble there.
    pub(super) fn parse(
        &self,
        load: &mut LoadState,
        key: BubbleKey,
        (source, base): (SourceId, usize),
        attributes: &Attributes,
        parse: impl Fn() -> BubbleParse,
    ) -> BubbleParse {
        if load.distrust_disk {
            return parse();
        }
        let file = self
            .disk
            .as_ref()
            .map(|store| store.file(&key, source, base, attributes));
        let cached = if let Some(file) = &file {
            file.read(key.contents.len())
                .map(|(term, readings)| (restamped_term(&term, source, base), readings))
        } else {
            let mut entries = self.lock();
            entries.touch(&key).map(|entry| {
                (
                    restamped_term(&entry.term, source, base),
                    entry.readings.clone(),
                )
            })
        };
        if let Some((term, readings)) = cached {
            let hit = self.hits.fetch_add(1, Ordering::Relaxed) + 1;
            if !load.checked || hit.is_multiple_of(self.check_interval) {
                load.checked = true;
                self.self_checks.fetch_add(1, Ordering::Relaxed);
                let (fresh, fresh_readings) = parse();
                let agrees = match &fresh {
                    Ok(fresh) => fresh.identical(&term),
                    Err(_) => false,
                };
                if self.disk.is_some() && (!agrees || fresh_readings != readings) {
                    // A suspect disk entry must never turn a valid compile into a failure.
                    load.distrust_disk = true;
                    self.hits.fetch_sub(1, Ordering::Relaxed);
                    self.misses.fetch_add(1, Ordering::Relaxed);
                    return (fresh, fresh_readings);
                }
                assert!(
                    agrees && fresh_readings == readings,
                    "bubble parse cache self-check failed for a {} bubble of module {:?} at \
                     source {} offset {}: the cached parse re-stamped here differs from a fresh \
                     parse (fresh {:?}, readings fresh {:?} cached {:?}); text: {:?}",
                    key.sentence_type,
                    key.module,
                    source.0,
                    base,
                    fresh.as_ref().map(|_| "a different term"),
                    fresh_readings,
                    readings,
                    key.contents,
                );
            }
            return (Ok(term), readings);
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        let parsed = parse();
        let relative = match &parsed.0 {
            Ok(term) => relative_term(term, source, base),
            Err(_) => None,
        };
        match relative {
            Some(term) => {
                if let Some(file) = file {
                    file.write(&term, &parsed.1, key.contents.len());
                    return parsed;
                }
                let evicted = self.lock().insert(
                    key,
                    Entry {
                        term,
                        readings: parsed.1.clone(),
                        used: 0,
                    },
                    self.capacity,
                );
                self.evictions.fetch_add(evicted, Ordering::Relaxed);
            }
            None => {
                self.uncacheable.fetch_add(1, Ordering::Relaxed);
            }
        }
        parsed
    }
}

impl Default for BubbleParseCache {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for BubbleParseCache {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("BubbleParseCache")
            .field("capacity", &self.capacity)
            .field("check_interval", &self.check_interval)
            .field("stats", &self.stats())
            .finish()
    }
}

thread_local! {
    static CURRENT: RefCell<Option<std::sync::Arc<BubbleParseCache>>> = const { RefCell::new(None) };
}

/// Run `work` with `cache` as the bubble-parse cache of every load it makes on this thread.
///
/// Scopes nest: the innermost cache is used, and the previous one is restored when `work`
/// returns or unwinds. Several threads may share one cache.
pub fn with_bubble_parse_cache<R>(
    cache: &std::sync::Arc<BubbleParseCache>,
    work: impl FnOnce() -> R,
) -> R {
    struct Restore(Option<std::sync::Arc<BubbleParseCache>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            CURRENT.with(|current| *current.borrow_mut() = previous);
        }
    }
    let previous =
        CURRENT.with(|current| current.borrow_mut().replace(std::sync::Arc::clone(cache)));
    let _restore = Restore(previous);
    work()
}

/// The cache of the innermost [`with_bubble_parse_cache`] scope on this thread.
pub(super) fn current_cache() -> Option<std::sync::Arc<BubbleParseCache>> {
    CURRENT.with(|current| current.borrow().clone())
}

/// The self-check state of one load.
#[derive(Debug, Default)]
pub(super) struct LoadState {
    checked: bool,
    distrust_disk: bool,
}

/// Everything a cached bubble parse is a function of besides its source and base offset.
#[derive(Clone, Debug, Eq, Hash, PartialEq, serde::Serialize)]
pub(super) struct BubbleKey {
    pub(super) grammar: GrammarDigest,
    pub(super) module: String,
    pub(super) sentence_type: String,
    pub(super) contents: String,
    pub(super) is_anywhere: bool,
    pub(super) halts: bool,
    pub(super) provenance: bool,
}

/// The digest of a module's rule-grammar inputs ([`GrammarKeys::of_module`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize)]
pub(super) struct GrammarDigest([u8; 32]);

/// The grammar digests of one load, sharing the digest of each sentence across its modules.
#[derive(Default)]
pub(super) struct GrammarKeys {
    keep_positions: bool,
    sentences: HashMap<*const Sentence, Option<[u8; 32]>>,
}

impl GrammarKeys {
    pub(super) fn for_cache(cache: Option<&BubbleParseCache>) -> Self {
        Self {
            keep_positions: cache.is_some_and(|cache| cache.disk.is_some()),
            ..Self::default()
        }
    }

    /// The digest of every input `rule_grammar` reads for `module` (module documentation).
    pub(super) fn of_module(
        &mut self,
        resolved: &ResolvedDefinition,
        module: ModuleId,
    ) -> GrammarDigest {
        let mut hasher = Sha256::new();
        hasher.update(b"k-rust/rule-grammar-inputs/v1\0");
        let synonyms = resolved.declares_sort_synonyms();
        hasher.update([u8::from(synonyms)]);
        match implicit_kseq_bracket(resolved) {
            None => hasher.update([0]),
            Some(attributes) => {
                hasher.update([1]);
                hasher.update(attributes_digest(attributes, self.keep_positions));
            }
        }
        let (visible, signature) = rule_grammar_view_and_signature(resolved, module);
        self.sequence(
            &mut hasher,
            b'V',
            visible
                .iter()
                .enumerate()
                .map(|(index, sentence)| (index < signature, *sentence)),
        );
        self.sequence(
            &mut hasher,
            b'C',
            resolved
                .sentences(module)
                .into_iter()
                .map(|sentence| (false, sentence)),
        );
        self.sequence(
            &mut hasher,
            b'L',
            resolved
                .module(module)
                .local_sentences
                .iter()
                .map(|sentence| (false, sentence.as_ref())),
        );
        GrammarDigest(hasher.finalize().into())
    }

    /// Feed the syntax sentences of `sentences` to `hasher`, each with its flag, under `tag`.
    fn sequence<'a>(
        &mut self,
        hasher: &mut Sha256,
        tag: u8,
        sentences: impl Iterator<Item = (bool, &'a Sentence)>,
    ) {
        hasher.update([tag]);
        let mut count = 0u64;
        for (flag, sentence) in sentences {
            let Some(digest) = *self
                .sentences
                .entry(std::ptr::from_ref(sentence))
                .or_insert_with(|| syntax_sentence_digest(sentence, self.keep_positions))
            else {
                continue;
            };
            hasher.update([u8::from(flag)]);
            hasher.update(digest);
            count += 1;
        }
        hasher.update(count.to_le_bytes());
    }
}

/// The digest of a syntax sentence, retaining positions for disk, or `None` for a sentence
/// kind grammar construction does not read.
fn syntax_sentence_digest(sentence: &Sentence, keep_positions: bool) -> Option<[u8; 32]> {
    match sentence {
        Sentence::SyntaxSort { .. }
        | Sentence::SortSynonym { .. }
        | Sentence::SyntaxLexical { .. }
        | Sentence::Production { .. }
        | Sentence::SyntaxAssociativity { .. }
        | Sentence::SyntaxPriority { .. } => {}
        Sentence::ContextAlias { .. }
        | Sentence::Context { .. }
        | Sentence::Rule { .. }
        | Sentence::Claim { .. }
        | Sentence::Configuration { .. }
        | Sentence::Bubble { .. } => return None,
    }
    let mut stripped = sentence.clone();
    if !keep_positions {
        strip_positions(stripped.attributes_mut());
    }
    // The derived `Debug` of a syntax sentence spells every field (strings escaped) and every
    // remaining attribute in key order, so equal texts are equal sentences.
    let mut hasher = Sha256::new();
    hasher.update(b"k-rust/rule-grammar-sentence/v1\0");
    hasher.update(format!("{stripped:?}").as_bytes());
    Some(hasher.finalize().into())
}

fn attributes_digest(attributes: &Attributes, keep_positions: bool) -> [u8; 32] {
    let mut stripped = attributes.clone();
    if !keep_positions {
        strip_positions(&mut stripped);
    }
    let mut hasher = Sha256::new();
    hasher.update(b"k-rust/rule-grammar-attributes/v1\0");
    hasher.update(format!("{stripped:?}").as_bytes());
    hasher.finalize().into()
}

fn strip_positions(attributes: &mut Attributes) {
    for key in POSITION_KEYS {
        attributes.remove(key.as_str());
    }
}

/// `term` with every span made relative to `base` in `source`, or `None` when a span lies in
/// another source or before `base`, or a node carries an origin receipt: such a term cannot be
/// re-stamped to the term of another place.
pub(super) fn relative_term(term: &Term, source: SourceId, base: usize) -> Option<Term> {
    map_spans(term, &|span| {
        (span.source == source && span.start >= base && span.end >= span.start).then(|| TermSpan {
            source: SourceId(0),
            start: span.start - base,
            end: span.end - base,
        })
    })
}

/// A relative term ([`relative_term`]) with its spans placed at `base` in `source`.
pub(super) fn restamped_term(term: &Term, source: SourceId, base: usize) -> Term {
    map_spans(term, &|span| {
        Some(TermSpan {
            source,
            start: span.start + base,
            end: span.end + base,
        })
    })
    .expect("re-stamping a relative term maps every span")
}

fn map_spans(term: &Term, map: &impl Fn(TermSpan) -> Option<TermSpan>) -> Option<Term> {
    crate::stack::guarded(|| {
        Some(match term {
            Term::Annotated { term, metadata } => {
                if metadata.origin.is_some() {
                    return None;
                }
                let span = match metadata.span {
                    Some(span) => Some(map(span)?),
                    None => None,
                };
                Term::Annotated {
                    term: Box::new(map_spans(term, map)?),
                    metadata: TermMetadata {
                        span,
                        production: metadata.production,
                        sort: metadata.sort.clone(),
                        origin: None,
                    },
                }
            }
            Term::Apply { label, arguments } => Term::Apply {
                label: label.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| map_spans(argument, map))
                    .collect::<Option<_>>()?,
            },
            Term::Rewrite { left, right } => Term::Rewrite {
                left: Box::new(map_spans(left, map)?),
                right: Box::new(map_spans(right, map)?),
            },
            Term::As { pattern, alias } => Term::As {
                pattern: Box::new(map_spans(pattern, map)?),
                alias: Box::new(map_spans(alias, map)?),
            },
            Term::Sequence(items) => Term::Sequence(
                items
                    .iter()
                    .map(|item| map_spans(item, map))
                    .collect::<Option<_>>()?,
            ),
            Term::InjectedLabel(label) => Term::InjectedLabel(label.clone()),
            Term::Variable { name, sort } => Term::Variable {
                name: name.clone(),
                sort: sort.clone(),
            },
            Term::Token { token, sort } => Term::Token {
                token: token.clone(),
                sort: sort.clone(),
            },
        })
    })
}

struct Entry {
    term: Term,
    readings: Vec<ParameterReading>,
    used: u64,
}

/// The entries with their recency: `order` maps each entry's last use to its key.
#[derive(Default)]
struct Entries {
    map: HashMap<BubbleKey, Entry>,
    order: BTreeMap<u64, BubbleKey>,
    clock: u64,
}

impl Entries {
    fn touch(&mut self, key: &BubbleKey) -> Option<&Entry> {
        self.clock += 1;
        let clock = self.clock;
        let entry = self.map.get_mut(key)?;
        let previous = std::mem::replace(&mut entry.used, clock);
        let key = self
            .order
            .remove(&previous)
            .expect("every entry's last use is ordered");
        self.order.insert(clock, key);
        Some(entry)
    }

    /// Insert `entry` under `key` and evict down to `capacity`; returns the number evicted.
    fn insert(&mut self, key: BubbleKey, mut entry: Entry, capacity: usize) -> u64 {
        self.clock += 1;
        entry.used = self.clock;
        if let Some(previous) = self.map.insert(key.clone(), entry) {
            self.order.remove(&previous.used);
        }
        self.order.insert(self.clock, key);
        let mut evicted = 0;
        while self.map.len() > capacity {
            let (_, oldest) = self
                .order
                .pop_first()
                .expect("a non-empty map has an oldest entry");
            self.map.remove(&oldest);
            evicted += 1;
        }
        evicted
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::definition::Definition;

    const BASE: &str = "module MAIN
  imports INT
  syntax KItem ::= foo(Int) | bar(Int)
  syntax Int ::= f(Int) [function]
  rule f(X) => X +Int 1 requires X >Int 0
  rule f(0) => 7
  rule foo(X) => bar(f(X))
  rule bar(X) => foo(X -Int 1) requires X >Int 3
endmodule
";

    /// [`BASE`] with the first rule's body longer, so every later bubble of the file moves.
    const BODY_EDIT: &str = "module MAIN
  imports INT
  syntax KItem ::= foo(Int) | bar(Int)
  syntax Int ::= f(Int) [function]
  rule f(X) => (X +Int 1) *Int (X +Int 1000) requires X >Int 0
  rule f(0) => 7
  rule foo(X) => bar(f(X))
  rule bar(X) => foo(X -Int 1) requires X >Int 3
endmodule
";

    /// [`BASE`] with one more production in MAIN, which changes MAIN's rule grammar.
    const SYNTAX_EDIT: &str = "module MAIN
  imports INT
  syntax KItem ::= foo(Int) | bar(Int) | baz(Int)
  syntax Int ::= f(Int) [function]
  rule f(X) => X +Int 1 requires X >Int 0
  rule f(0) => 7
  rule foo(X) => bar(f(X))
  rule bar(X) => foo(X -Int 1) requires X >Int 3
endmodule
";

    /// The rule bubbles of MAIN in every text above.
    const MAIN_BUBBLES: u64 = 4;

    fn load(source: &str) -> Definition {
        let prelude = crate::builtin::embedded("prelude.md").expect("embedded prelude");
        let mut resolver = |_: &str, required: &str| {
            crate::builtin::embedded(required)
                .ok_or_else(|| format!("unexpected require {required}"))
        };
        crate::outer::load_with_options(
            crate::outer::ResolvedSource::new("main.k", source.to_owned()),
            "MAIN",
            &mut resolver,
            &crate::outer::LoadOptions {
                implicit_sources: vec![prelude],
                ..crate::outer::LoadOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("MAIN loads: {error}"))
        .definition()
        .clone()
    }

    fn cached_load(cache: &Arc<BubbleParseCache>, source: &str) -> Definition {
        with_bubble_parse_cache(cache, || load(source))
    }

    /// The metadata of every node of `term` in preorder, `None` at an unannotated node.
    fn metadata(term: &Term, out: &mut Vec<Option<TermMetadata>>) {
        match term {
            Term::Annotated {
                term,
                metadata: own,
            } => {
                out.push(Some(own.clone()));
                metadata(term, out);
            }
            term => {
                out.push(None);
                for child in term.children() {
                    metadata(child, out);
                }
            }
        }
    }

    /// Equality of two terms with their metadata (spans, productions, sorts, origin receipts by
    /// value) compared too, which `Term`'s equality ignores. Two loads build their own origin
    /// receipts, so receipts are compared by value, not by allocation as `Term::identical` does.
    fn same_term(left: &Term, right: &Term) -> bool {
        let (mut left_metadata, mut right_metadata) = (Vec::new(), Vec::new());
        metadata(left, &mut left_metadata);
        metadata(right, &mut right_metadata);
        left == right && left_metadata == right_metadata
    }

    /// Whether two sentences are equal with their terms' metadata compared too ([`same_term`]).
    fn identical(left: &Sentence, right: &Sentence) -> bool {
        match (left, right) {
            (
                Sentence::Rule {
                    body,
                    requires,
                    ensures,
                    attributes,
                },
                Sentence::Rule {
                    body: right_body,
                    requires: right_requires,
                    ensures: right_ensures,
                    attributes: right_attributes,
                },
            )
            | (
                Sentence::Claim {
                    body,
                    requires,
                    ensures,
                    attributes,
                },
                Sentence::Claim {
                    body: right_body,
                    requires: right_requires,
                    ensures: right_ensures,
                    attributes: right_attributes,
                },
            ) => {
                same_term(body, right_body)
                    && same_term(requires, right_requires)
                    && same_term(ensures, right_ensures)
                    && attributes == right_attributes
            }
            (
                Sentence::Context {
                    body,
                    requires,
                    attributes,
                },
                Sentence::Context {
                    body: right_body,
                    requires: right_requires,
                    attributes: right_attributes,
                },
            )
            | (
                Sentence::ContextAlias {
                    body,
                    requires,
                    attributes,
                },
                Sentence::ContextAlias {
                    body: right_body,
                    requires: right_requires,
                    attributes: right_attributes,
                },
            )
            | (
                Sentence::Configuration {
                    body,
                    ensures: requires,
                    attributes,
                },
                Sentence::Configuration {
                    body: right_body,
                    ensures: right_requires,
                    attributes: right_attributes,
                },
            ) => {
                same_term(body, right_body)
                    && same_term(requires, right_requires)
                    && attributes == right_attributes
            }
            _ => left == right,
        }
    }

    fn assert_identical(cached: &Definition, fresh: &Definition) {
        assert_eq!(cached.main_module, fresh.main_module);
        assert_eq!(cached.modules.len(), fresh.modules.len());
        for (cached, fresh) in cached.modules.iter().zip(&fresh.modules) {
            assert_eq!(cached.name, fresh.name);
            assert_eq!(cached.local_sentences.len(), fresh.local_sentences.len());
            for (left, right) in cached.local_sentences.iter().zip(&fresh.local_sentences) {
                assert!(
                    identical(left, right),
                    "module {}: cached {left:?} differs from fresh {right:?}",
                    cached.name
                );
            }
        }
        assert_eq!(
            crate::definition::json::to_string(cached).expect("the cached load encodes"),
            crate::definition::json::to_string(fresh).expect("the fresh load encodes"),
        );
    }

    fn delta(after: BubbleParseCacheStats, before: BubbleParseCacheStats) -> (u64, u64, u64) {
        (
            after.hits - before.hits,
            after.misses - before.misses,
            after.uncacheable - before.uncacheable,
        )
    }

    #[test]
    fn a_rule_body_edit_hits_every_other_bubble_and_loads_as_a_fresh_load() {
        // Every hit is checked against a fresh parse.
        let cache = Arc::new(BubbleParseCache::with_limits(1 << 16, 1));
        let base = cached_load(&cache, BASE);
        let cold = cache.stats();
        assert_eq!(cold.hits, 0);
        assert_eq!(
            cold.uncacheable, 0,
            "every bubble of the base load is cached"
        );
        assert!(cold.misses > MAIN_BUBBLES, "the prelude has bubbles too");
        assert_identical(&base, &load(BASE));

        let edited = cached_load(&cache, BODY_EDIT);
        let (hits, misses, uncacheable) = delta(cache.stats(), cold);
        assert_eq!(
            (hits, misses, uncacheable),
            (cold.misses - 1, 1, 0),
            "only the edited rule is parsed again"
        );
        assert!(cache.stats().self_checks >= hits);
        assert_identical(&edited, &load(BODY_EDIT));
    }

    #[test]
    fn a_syntax_edit_misses_in_the_module_that_sees_it() {
        let cache = Arc::new(BubbleParseCache::new());
        cached_load(&cache, BASE);
        let cold = cache.stats();
        let edited = cached_load(&cache, SYNTAX_EDIT);
        let (hits, misses, uncacheable) = delta(cache.stats(), cold);
        // MAIN's grammar changed, so its bubbles are parsed again; the prelude's modules do not
        // see MAIN, so theirs keep their grammar keys.
        assert_eq!(
            (hits, misses, uncacheable),
            (cold.misses - MAIN_BUBBLES, MAIN_BUBBLES, 0)
        );
        assert_identical(&edited, &load(SYNTAX_EDIT));
    }

    #[test]
    fn a_term_is_restamped_to_the_term_of_its_new_place() {
        let span = |source, start, end| TermSpan {
            source: SourceId(source),
            start,
            end,
        };
        let annotated = |term: Term, span| Term::Annotated {
            term: Box::new(term),
            metadata: TermMetadata {
                span: Some(span),
                ..TermMetadata::default()
            },
        };
        let token = |text: &str| Term::Token {
            token: text.to_owned(),
            sort: crate::kast::Sort::new("Int"),
        };
        let at = |source, base| {
            annotated(
                Term::Rewrite {
                    left: Box::new(annotated(token("1"), span(source, base, base + 1))),
                    right: Box::new(annotated(token("2"), span(source, base + 5, base + 6))),
                },
                span(source, base, base + 6),
            )
        };
        let relative = relative_term(&at(3, 100), SourceId(3), 100).expect("relative");
        assert!(restamped_term(&relative, SourceId(4), 250).identical(&at(4, 250)));
        assert!(
            relative_term(&at(3, 100), SourceId(2), 100).is_none(),
            "another source"
        );
        assert!(
            relative_term(&at(3, 100), SourceId(3), 101).is_none(),
            "before the base"
        );
    }

    #[test]
    fn the_cache_evicts_the_least_recently_used_entry() {
        let key = |contents: &str| BubbleKey {
            grammar: GrammarDigest([0; 32]),
            module: "M".into(),
            sentence_type: "rule".into(),
            contents: contents.into(),
            is_anywhere: false,
            halts: true,
            provenance: true,
        };
        let entry = || Entry {
            term: Term::Sequence(Vec::new()),
            readings: Vec::new(),
            used: 0,
        };
        let mut entries = Entries::default();
        assert_eq!(entries.insert(key("a"), entry(), 2), 0);
        assert_eq!(entries.insert(key("b"), entry(), 2), 0);
        assert!(entries.touch(&key("a")).is_some());
        assert_eq!(entries.insert(key("c"), entry(), 2), 1);
        assert!(
            entries.touch(&key("b")).is_none(),
            "b was the least recently used"
        );
        assert!(entries.touch(&key("a")).is_some());
        assert!(entries.touch(&key("c")).is_some());
        assert_eq!(entries.order.len(), entries.map.len());
    }
}
