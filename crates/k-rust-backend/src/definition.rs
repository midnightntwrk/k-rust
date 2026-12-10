//! ```toml algorithm
//! id = "backend.definition.internalize"
//! name = "KORE definition validation and internalization"
//! sites = ["BackendDefinition::internalize", "BackendDefinition::internalize_with_hook_table", "BackendDefinition::internalize_with_added", "BackendDefinition::internalize_for_source_execution", "BackendDefinition::internalize_for_source_execution_with_hook_table", "BackendDefinition::internalize_canonical", "BackendDefinition::internalize_term", "BackendDefinition::internalize_pattern", "visit_module"]
//! variable = "d = definition sentences and pattern nodes; a = axioms and claims of the modules the main module reaches, each module counted once; r = ground terms recorded by record_pattern_tokens"
//! counters = []
//! no_counter = "the internalize phase of kprove timings measures the whole boundary; TermConstructed, and through definedness discharge MatchingProblems, MatchingPairs and SimplifyInvocations, are bumped by callees"
//! span = "per problem"
//! consumes = [
//!   { type = "k_rust_kore::kore::ast::Definition", role = "compiled definition" },
//!   { type = "k_rust_kore::kore::ast::Pattern", role = "converted term" },
//!   { type = "k_rust_backend::confluence::ValueClaims", role = "checked value claims" },
//! ]
//! produces = [
//!   { type = "k_rust_backend::definition::BackendDefinition", role = "internalized theory" },
//!   { type = "k_rust_backend::term::Term", role = "internalized term" },
//!   { type = "k_rust_backend::rewrite::Pattern", role = "internalized pattern" },
//! ]
//! constrains = [{ id = "kompile.sentences.number", site = "BackendDefinition::internalize_for_source_execution", via = "the UNIQUE_ID attribute survives KORE emission and determines source rewrite order" }]
//!
//! [[cost]]
//! mode = "one definition load"
//! bound = "O(d) for the module, sort and symbol passes, plus O(a) axiom pushes each with one alias expansion and one classification, plus one walk of each predicate simplification lemma's left-hand side bringing it to its written form (simplify::written_lemma_left_side, one ceil_term call per atom of each conjunction that holds a \\ceil, deferred, membership, absence or negation conjunct), plus collapse_equal_axioms (one traversal per comparison, comparing only axioms with one UNIQUE_ID), plus a fixed-root symbol index pass and one result-head bucket and schema scan per finite-domain candidate with recursive sort matching, plus verify_definition, backend.definition.closure, one backend.confluence.critical_pairs check in Gate scope (including its witness rechecks), and backend.definedness.discharge, plus, after the critical-pair check, one walk of the executable left-hand sides and of the predicate simplification lemmas' left-hand sides and at most r + 1 rounds of one instance-normality scan per ground term an equation-head application of them denotes, not yet recorded, for r recorded terms (record_pattern_tokens), plus, per reachability claim and side (its left-hand side and each right-hand disjunct) whose constraints are not ceil_free, one definedness statement of those constraints (claim::with_explicit_definedness, definedness::request_definedness)"
//!
//! [[cost]]
//! mode = "one term or pattern request (internalize_term, internalize_pattern)"
//! bound = "one alias expansion plus O(pattern nodes)"
//! ```
//!
//! ```toml algorithm
//! id = "backend.definition.closure"
//! name = "subsort and overload transitive-closure construction"
//! sites = ["build_sort_graph", "OverloadGraph::from_relations", "OverloadGraph"]
//! variable = "S = nodes of the subsort order (declared sorts without parameters and the sorts the subsort axioms name) or overload symbols; C = closure pairs; h = longest relation chain"
//! counters = []
//! no_counter = "closure construction runs once per definition load and has no dedicated counter"
//! span = "per call"
//! invariant = "each closure grows monotonically and is bounded by |S| squared pairs"
//!
//! [[cost]]
//! mode = "subsort closure (build_sort_graph)"
//! bound = "at most h rounds, each O(|S| x |C|)"
//!
//! [[cost]]
//! mode = "overload closure (OverloadGraph::from_relations)"
//! bound = "at most h rounds, each O(|C|^2)"
//! ```
//!
//! Validation and internalization of textual KORE definitions, O(|definition|) for the module, sort
//! and symbol passes plus one axiom push, alias expansion and classification per axiom or claim of
//! each module the main module reaches, once per load: one import DFS with a path stack for cycle
//! detection, which visits each module once and gives the declaration order (postorder) and the
//! axiom order (first-visit preorder), axiom-shape classification, term internalization; subsort
//! and overload transitive closures by naive iteration, rounds <= longest chain, each
//! O(|S| x |closure|) for subsorts and O(|closure|^2) for overloads.
//! No counter; the `internalize` phase of `kprove --timings` measures it,
//! `Counter::TermConstructed` indirectly.

use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    fmt,
    mem::Discriminant,
    sync::{Arc, OnceLock},
};

pub use k_rust_domain::{DomainValueBound, InvalidDomainValueReason};
use k_rust_kore::kore::ast as kore;
use k_rust_kore::kore::errata::{self, Erratum};
use k_rust_kore::kore::silence::Silence;
use k_rust_kore::kore::string as kore_string;
use k_rust_kore::measure::{self, Algorithm};
use k_rust_kore::names::{BuiltinSort, KoreAttribute, MalformedAttribute, WellKnownSymbol};
use rustc_hash::FxHashMap;

pub use crate::priority_conjunct::{DisjunctFailure, DisjunctStep, PriorityConjunctFailure};

use crate::{
    alias::{
        AliasDefinition, UnfoldingBudget, collect as collect_aliases, expand as expand_aliases,
        expand_within as expand_aliases_within,
    },
    builtin::{CollectionRole, KVarSorts},
    claim::{ClaimError, ReachabilityClaim, internalize_reachability_claim},
    externalize,
    matching::{ClosedSort, SortError, SortGraph},
    priority_conjunct::Discharge,
    rewrite::Pattern,
    rule::{
        AxiomError, ClassifiedAxiom, InternalizedRule, MALFORMED_OVERLOAD, Predicate,
        PredicateReading, PredicateTheory, RewriteRule, RewriteTheory, RuleKind, RulePatternError,
        SentenceKey, TermIndex, Theory, algebraic_axiom_roots, classify_axiom,
        collapse_equal_axioms, insert_rewrite_theory, insert_theory, internalize_axiom,
        internalize_model_predicate as internalize_rule_model_predicate,
        internalize_predicate as internalize_rule_predicate, internalize_rule_pattern,
        overload_pair, rule_index,
    },
    smt::{SExpr, SmtType},
    term::{
        AlgebraicAxioms, AnywhereRoots, CollectionMetadata, CollectionSymbols, DomainKind,
        FunctionType, HeadRole, ListDefinition, MapDefinition, Name, SetSortKind, Sort, SortNode,
        Sorts, StatedSymbolFacts, Symbol, SymbolAttributes, SymbolDeclaration, SymbolType, Term,
        TermKind, Variable, VariableKind, WrittenSelectedCount,
        domain::{TextRejection, validate_text},
        names::{HookName, variable_name_problems},
        sort_name,
    },
};

/// What the backend reads a KORE attribute for ([`execution_role`]).
///
/// The contract. Let D be a KORE definition the backend accepts (every `Origin` and `RuleName`
/// attribute in it is well formed; a malformed one refuses D, while D' below would not carry it).
/// Let D' be D with:
/// - every [`Self::Origin`] attribute removed from the definition, every module and every
///   sentence;
/// - every [`Self::RuleName`] attribute removed from each axiom that carries a `UNIQUE_ID`
///   (a label on an axiom without one is that rule's id, and stays);
/// - each axiom that is exactly equal to an earlier axiom of its module removed.
///
/// Then a backend built from D alone and one built from D' alone (`Backend::new`,
/// `Backend::from_definition`, or `Backend::from_internalized` of
/// `Backend::internalize_definition`) answer the requests below alike, up to a renaming of the
/// variables the backend mints (existentials and fresh variables are numbered by a counter that
/// extra paths advance):
/// - `execute_kore` and `execute_observed_kore` give the same set of (leaf state, halt reason)
///   pairs under strategy `all`, and the same leaves under strategy `any`;
/// - `search_kore` and `search_pattern_kore` give the same set of result states.
///
/// The requests covered are those whose `cut_point_rules` and `terminal_rules` are empty, whose
/// observation rule list, if any, names no rule, with `stop_at_branch` false, no `max_breadth`,
/// no `max_results`, no step timeout and no cancellation; `max_depth` and
/// `max_simplification_iterations` are covered (each condition attempt gets its own
/// simplification budget, so a duplicated equation adds no pass to it). The excluded
/// fields count branches, paths, witnesses or work, or stop on the clock, and identifying equal
/// axioms changes how many paths reach a state, so they may stop D and D' at different states.
/// The same holds for any other bound that counts states visited or work done. The path-search
/// routes (`search_paths_kore`, `search_pattern_paths_kore`), which report a witness per path,
/// and `prove_kore`, whose claims are selected by label, are outside the contract.
/// Every form of these requests that writes its result as JSON text (`execute_json`,
/// `search_json`, ...) answers alike when its pattern form does.
/// Within it, D and D' may differ in rule names (trace labels, a leaf's `rule_label`, observation
/// events), in the origins and texts of diagnostics, in the rule catalog's origins and entry
/// count, and in the multiplicity and order of path-set leaves.
///
/// Why it holds: an origin feeds only a rule's or declaration's origin, which names it in
/// diagnostics and in the catalog. A label is a rule's name, the fallback of its unique id when it
/// has no `UNIQUE_ID`, the key by which a request's cut-point and terminal rules select rules, and
/// part of the equality that collapses equal axioms into one rule. As a rule's id it also keys the
/// guard that keeps a rule's side condition from re-entering itself during simplification, so it
/// is removed only where a `UNIQUE_ID` is the id. A request that names rules selects by exactly
/// these names, so it is outside the contract; the collapse keeps two axioms that differ only in
/// their labels as two rules, because such a request can tell them apart, which adds a path but
/// no state. Removing an axiom equal to an earlier one leaves the rewrite relation, a set of
/// axioms, unchanged, and the first occurrence keeps the order of distinct rules.
///
/// The execution order a source-compiled definition supplies
/// (`internalize_for_source_execution`) is outside this contract.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ExecutionRole {
    /// A position in the source (`Source`, `Location`): it names a rule or a declaration in
    /// diagnostics and the rule catalog, and nothing else.
    Origin,
    /// Names a rule (`label`); requests that select rules by name observe it.
    RuleName,
    /// May affect execution. The class is conservative: it claims nothing about attributes the
    /// backend happens not to read.
    Semantic,
}

/// The role of `attribute` in execution ([`ExecutionRole`], whose rustdoc states the contract).
#[deny(clippy::wildcard_enum_match_arm)]
pub const fn execution_role(attribute: KoreAttribute) -> ExecutionRole {
    match attribute {
        KoreAttribute::Source | KoreAttribute::Location => ExecutionRole::Origin,
        KoreAttribute::Label => ExecutionRole::RuleName,
        KoreAttribute::Concrete
        | KoreAttribute::Symbolic
        | KoreAttribute::Token
        | KoreAttribute::Hook
        | KoreAttribute::Comm
        | KoreAttribute::Priority
        | KoreAttribute::Circularity
        | KoreAttribute::Trusted
        | KoreAttribute::Depends
        | KoreAttribute::Cool
        | KoreAttribute::NonExecutable
        | KoreAttribute::Owise
        | KoreAttribute::PreservesDefinedness
        | KoreAttribute::SmtLemma
        | KoreAttribute::Anywhere
        | KoreAttribute::Simplification
        | KoreAttribute::Syntactic
        | KoreAttribute::Colors
        | KoreAttribute::Element
        | KoreAttribute::Format
        | KoreAttribute::Klabel
        | KoreAttribute::Smtlib
        | KoreAttribute::SmtHook
        | KoreAttribute::Unit
        | KoreAttribute::Update
        | KoreAttribute::Symbol
        | KoreAttribute::Alias
        | KoreAttribute::AliasRec
        | KoreAttribute::Assoc
        | KoreAttribute::Binder
        | KoreAttribute::Bracket
        | KoreAttribute::Cell
        | KoreAttribute::Constructor
        | KoreAttribute::Deprecated
        | KoreAttribute::FreshGenerator
        | KoreAttribute::Function
        | KoreAttribute::Functional
        | KoreAttribute::Idem
        | KoreAttribute::Impure
        | KoreAttribute::Injective
        | KoreAttribute::Macro
        | KoreAttribute::MacroRec
        | KoreAttribute::Memo
        | KoreAttribute::NoEvaluators
        | KoreAttribute::Total
        | KoreAttribute::Concat
        | KoreAttribute::CoolLike
        | KoreAttribute::HasDomainValues
        | KoreAttribute::Nat
        | KoreAttribute::Priorities
        | KoreAttribute::SymbolOverload
        | KoreAttribute::Terminals
        | KoreAttribute::UniqueId
        | KoreAttribute::ValueProduction
        | KoreAttribute::SortInjection
        | KoreAttribute::Subsort
        | KoreAttribute::TopCellInitializer
        | KoreAttribute::Overload
        | KoreAttribute::ClaimReadings
        | KoreAttribute::AxiomReadings => ExecutionRole::Semantic,
    }
}

/// The version of the canonical form [`execution_digest`] hashes. It changes when the
/// [`ExecutionRole::Origin`] attributes, the rule that decides whether an origin is readable, or
/// the canonical form changes, including a change of the compact KORE printer or the parser
/// that moves the pinned digest (which then gets a new row in the pin test); a digest is never
/// compared across versions. A change of what the backend does with a definition does not
/// change it: the build identity, another component of a cache key, covers that. Neither does
/// a change of the KORE that compiling one source gives, which gives that source another
/// digest under the same version, so a digest over k-rust output is comparable only under one
/// k-rust revision ("Format versions" in `docs/compatibility.md`).
pub const EXECUTION_DIGEST_VERSION: u32 = 1;

/// The execution digest of a KORE definition ([`execution_digest`], whose rustdoc states what
/// equal digests mean): a SHA-256 value, written as 64 lower-case hexadecimal digits. A host
/// stores it as that text, through `Display` and `FromStr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExecutionDigest([u8; 32]);

impl ExecutionDigest {
    /// The 32 bytes of the digest.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// The digest as 64 lower-case hexadecimal digits.
impl fmt::Display for ExecutionDigest {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// A text that is not 64 hexadecimal digits ([`ExecutionDigest`]'s `FromStr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParseExecutionDigestError;

impl fmt::Display for ParseExecutionDigestError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("an execution digest is 64 hexadecimal digits")
    }
}

impl Error for ParseExecutionDigestError {}

/// Reads the text [`ExecutionDigest`]'s `Display` writes; upper-case digits are accepted.
impl std::str::FromStr for ExecutionDigest {
    type Err = ParseExecutionDigestError;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let text = text.as_bytes();
        if text.len() != 64 {
            return Err(ParseExecutionDigestError);
        }
        let digit = |byte: u8| {
            char::from(byte)
                .to_digit(16)
                .map(|value| value as u8)
                .ok_or(ParseExecutionDigestError)
        };
        let mut bytes = [0; 32];
        for (index, byte) in bytes.iter_mut().enumerate() {
            *byte = digit(text[2 * index])? << 4 | digit(text[2 * index + 1])?;
        }
        Ok(Self(bytes))
    }
}

/// Why a definition has no execution digest.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ExecutionDigestError {
    /// Some application of an origin attribute, on some attribute list, is not exactly the
    /// attribute applied without sort parameters to one UTF-8 string. Every definition the
    /// backend refuses for an unreadable origin is refused here too, and so are some it loads
    /// (the backend reads origins at load only on the axioms and claims of the selected module's
    /// imports, and on declarations only to cite them in an error); a definition refused here
    /// only misses.
    MalformedOrigin {
        /// The origin attribute (`Source` or `Location`).
        attribute: KoreAttribute,
        /// Where: `definition`, `module M`, or `module M sentence i` (counting from 0).
        at: String,
    },
    /// The definition without its origins does not print to a text that parses back to it
    /// (a string payload that is not UTF-8, or a name the printer cannot spell unambiguously),
    /// so its print would not identify it. The KORE parser never produces such a definition.
    NotCanonical,
}

impl fmt::Display for ExecutionDigestError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MalformedOrigin { attribute, at } => write!(
                formatter,
                "the {} attribute of the {at} is not one UTF-8 string",
                attribute.as_str()
            ),
            Self::NotCanonical => formatter.write_str(
                "the definition without its origins does not print to a text that parses back to it",
            ),
        }
    }
}

impl Error for ExecutionDigestError {}

/// The execution digest of `definition`: a SHA-256 hash of the definition with its
/// [`ExecutionRole::Origin`] attributes removed (`Source` and `Location`, from the definition,
/// every module and every sentence) and nothing else changed, printed in compact KORE, under the
/// domain tag `k-rust/execution-digest/v` [`EXECUTION_DIGEST_VERSION`].
///
/// What equal digests mean. Let D1 and D2 have equal digests. Within one k-rust build, for an
/// equal module name, `BackendOptions`, request (`ExecuteRequest`, `SearchRequest`, observation
/// options), added modules (`Backend::add_module`) that a request names, SMT prelude,
/// simplification stack budget and stack size of the executing thread, and in Z3 builds an
/// equal Z3 library, a backend built from D1 and one built from D2 by `Backend::new`,
/// `Backend::from_definition` or `Backend::from_internalized` of
/// `Backend::internalize_definition` give equal results, except in what rule and declaration
/// origins reach:
/// - texts that cite a position: diagnostics and the names they give rules (a rule's name ends
///   with its position), error messages of a refused load or request, value-claim findings, a
///   leaf's halt `detail`, and `contradictedTotal.origin`;
/// - which diagnostics are kept, since equal diagnostics are reported once and their equality
///   includes the origin;
/// - the rule catalog's origins.
///
/// The promise has the exclusions of the backend's determinism contract: a request bounded by
/// the clock or cancelled; a stop for lack of stack, including an `InsufficientStack` depth
/// refusal and a load-time stack stop; a `Bytes` result refused at the memory allowance; and in
/// Z3 builds an SMT query that can time out. Unequal digests imply nothing.
///
/// Why: equal digests mean equal printed texts (up to a SHA-256 collision), and a digest exists
/// only when the definition without its origins parses back from its print, so equal digests
/// mean equal definitions without origins. A digest exists only when every application of an
/// origin attribute, on every attribute list, is the attribute applied without sort parameters
/// to one UTF-8 string, so D1 and D2 differ from their common form only by such applications.
/// The backend reads an origin's first application as that string, which reaches only rule and
/// declaration origins ([`ExecutionRole`]); it also measures the nesting height of every
/// attribute pattern, which decides whether a load or a request has enough stack, and an
/// application of this shape is never the deepest pattern of a definition with an axiom. This
/// check refuses every definition the backend refuses for an unreadable origin, and some it
/// loads ([`ExecutionDigestError::MalformedOrigin`]); a refused definition only misses.
/// Everything else the definition says is kept:
/// - labels, because they name rules, select a request's cut-point and terminal rules, and keep
///   two otherwise equal axioms apart, which changes path counts;
/// - `UNIQUE_ID`s, because they identify rules for names, filters and the axiom collapse;
/// - the order of modules and sentences, because strategy `any` takes the first rule that
///   applies, equations of one priority apply in order, strategy `all` orders its leaves by it,
///   and a bound that counts work decides by it what is reached;
/// - the order of one attribute's applications, because the backend's accessors read the first;
/// - exact duplicate axioms and the order of distinct attributes, which execution does not
///   read (a duplicate collapses into one rule), because canonicalising them is not needed for
///   the promise: keeping them can only cause a miss.
///
/// The digest is one component of an execution cache key, not the key: the build, the module,
/// the options, the added modules a request names, the SMT prelude, the Z3 library in Z3 builds,
/// the simplification stack budget and the executing thread's stack size, the initial state as
/// a pattern (not the program text, which another grammar parses differently) and the request
/// are the others. On the route `Backend::internalize_source_definition`,
/// `execution_rewrite_order` reorders the rewrite rules of each priority, so it is a further
/// component there.
/// The digest is not a congruence for edits: compiling turns several source definitions into one
/// KORE definition, so one source edit applied to two definitions with one digest can give two
/// different digests; hash the edited definition.
/// Digests are comparable within one k-rust build only.
pub fn execution_digest(
    definition: &kore::Definition,
) -> Result<ExecutionDigest, ExecutionDigestError> {
    let origins = KoreAttribute::ALL
        .into_iter()
        .filter(|attribute| execution_role(*attribute) == ExecutionRole::Origin)
        .collect::<Vec<_>>();
    // Every application of an origin attribute must be `name{}(s)` for one UTF-8 string `s`:
    // the backend reads the first one as a string, and the height of every one.
    let readable = |attributes: &kore::Attributes, at: &dyn Fn() -> String| {
        for pattern in &attributes.0 {
            let kore::Pattern::Application { symbol, arguments } = pattern else {
                continue;
            };
            let Some(attribute) = origins.iter().find(|origin| origin.as_str() == symbol.name)
            else {
                continue;
            };
            let well_formed = symbol.sort_parameters.is_empty()
                && matches!(arguments.as_slice(),
                    [kore::Pattern::String(value)] if value.as_utf8().is_ok());
            if !well_formed {
                return Err(ExecutionDigestError::MalformedOrigin {
                    attribute: *attribute,
                    at: at(),
                });
            }
        }
        Ok(())
    };
    let strip = |attributes: &mut kore::Attributes| {
        attributes.0.retain(|attribute| {
            !matches!(attribute, kore::Pattern::Application { symbol, .. }
                if origins.iter().any(|origin| origin.as_str() == symbol.name))
        });
    };
    readable(&definition.attributes, &|| "definition".to_owned())?;
    let mut stripped = definition.clone();
    strip(&mut stripped.attributes);
    for module in &mut stripped.modules {
        let name = module.name.clone();
        readable(&module.attributes, &|| format!("module {name}"))?;
        strip(&mut module.attributes);
        for (index, sentence) in module.sentences.iter_mut().enumerate() {
            let attributes = match sentence {
                kore::Sentence::Import { attributes, .. }
                | kore::Sentence::SortDeclaration { attributes, .. }
                | kore::Sentence::SymbolDeclaration { attributes, .. }
                | kore::Sentence::AliasDeclaration { attributes, .. }
                | kore::Sentence::Axiom { attributes, .. }
                | kore::Sentence::Claim { attributes, .. } => attributes,
            };
            readable(attributes, &|| format!("module {name} sentence {index}"))?;
            strip(attributes);
        }
    }
    let printed = k_rust_kore::kore::printer::Printer::compact().print_definition(&stripped);
    if !matches!(k_rust_kore::kore::parser::parse_definition(&printed),
        Ok(parsed) if parsed == stripped)
    {
        return Err(ExecutionDigestError::NotCanonical);
    }
    use sha2::{Digest as _, Sha256};
    let mut hasher = Sha256::new();
    hasher.update(b"k-rust/execution-digest/v");
    hasher.update(EXECUTION_DIGEST_VERSION.to_string().as_bytes());
    hasher.update([0]);
    hasher.update(printed.as_bytes());
    Ok(ExecutionDigest(hasher.finalize().into()))
}

/// How `constructor{}()` states two symbols apart where no written sentence does
/// ([`BackendDefinition::constructors_apart_by_attribute`]).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum AttributeApartness {
    /// Under every reading of kk:t396-ctor-attribute-alone: two free constructors no sentence
    /// equates with another term (reason (4), "Where no sentence stands against it, it holds";
    /// (11)). No reading is taken.
    EveryReading,
    /// Only under its default `constructors-unless-equated`, where the readings part: a free
    /// constructor a written sentence equates with a variable of its sort, which heads no left
    /// side, so the default keeps its no confusion.
    DefaultReading,
}

/// A collection sort whose key names a symbol that carries no hook, so that the sort has no
/// symbol of that role ([`BackendDefinition::unwritten_collection_roles`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnwrittenCollectionRole {
    /// The collection sort.
    pub sort: Name,
    /// The first role, in unit, element, concatenation order, whose named symbol carries no
    /// hook.
    pub role: CollectionRole,
    /// That named symbol, a plain symbol of its own declaration.
    pub symbol: Name,
    /// Every hooked symbol whose result sort is the sort, each of which builds a value of it.
    pub builders: BTreeSet<Name>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SortInfo {
    pub parameters: Vec<Name>,
    pub hook: Option<Name>,
    pub has_domain_values: bool,
    collection: Option<CollectionSort>,
    /// At a collection sort, the collection it is and of what (`attach_collection_metadata`),
    /// whichever symbols play its roles: the sort's hook makes it a collection sort, and the
    /// argument sorts of the symbol its `element{}()` key names are its element sorts
    /// (kk:t794-collection-sort-keys (3)), hooked or not.
    collection_description: Option<CollectionMetadata>,
    /// At a collection sort whose declaration names its element and concatenation, carries no
    /// `unit{}()` key, and has no one symbol hooked with its domain's unit hook, that hook and
    /// the symbols so hooked ([`resolve_unnamed_units`]); `None` at every other sort
    /// ([`BackendDefinition::collection_sorts_without_a_unit`]).
    unit_unresolved: Option<UnresolvedUnit>,
    /// At such a sort, what its collection holds, read from its hook and the argument sorts of
    /// the symbol its `element{}()` key names; `None` at every other sort, which has its
    /// `collection_description` or is no collection sort.
    shape_without_unit: Option<crate::builtin::CollectionShape<Sort>>,
    /// At a sort hooked `RANGEMAP.RangeMap`, the unit, element and concatenation symbols its
    /// `unit`, `element` and `concat` attributes name ([`BackendDefinition::range_map_symbols`]).
    /// A range map has no other term: it is written with these symbols, its normal form.
    range_map: Option<CollectionSymbols>,
    /// At a cell collection's sort, its instance sort and how one instance is held
    /// ([`CellCollection`]).
    cell_collection: Option<CellCollection>,
    /// At a cell collection's instance sort, the collection's sort, where the sort is the
    /// instance sort of exactly one cell collection.
    instance_of: Option<Name>,
}

/// A cell collection's sort `Y` (kk:t405-hook-attribute [ruling.kore] (5)'s reader test,
/// `k_rust_kore::kore::query::cell_collection_parts`), as the registry row
/// `cell-below-its-collection` (kk:t260-cell-collection-subsort, decided `one-cell-collection`)
/// reads it: `inj{C, Y}(c)` is the collection of the one instance `c`
/// ([`BackendDefinition::one_instance_collection`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CellCollection {
    /// The instance sort `C`.
    instance: Sort,
    /// The collection sort's description, the one its role symbols carry.
    collection: CollectionMetadata,
    /// At a `MAP.Map` collection, what each function of the definition whose one equation
    /// projects the key out of an instance cell's application states ([`KeyProjection`]). The key
    /// is read only where there is exactly one ([`CellCollection::key`]).
    key_equations: Vec<KeyProjection>,
}

impl CellCollection {
    /// The key equation, where exactly one function has one. With none there is nothing to read
    /// the key from, and with several the text states no one key; either way no key is read and
    /// every instance keeps its injection.
    fn key(&self) -> Option<&KeyProjection> {
        match self.key_equations.as_slice() {
            [equation] => Some(equation),
            _ => None,
        }
    }
}

/// The key of an instance of a `MAP.Map` cell collection, read from the one equation of the
/// definition that states it (`k_rust_kore::kore::query::cell_collection_key_equations`): the
/// function `f` declared at `(C) : K` whose only equation is `f(cell(X1, ..., Xn)) = Xi`, as the
/// compiled `AcctCellMapKey(<acct>(Key, _)) = Key` (t39 kore.txt:325-341). That equation makes the
/// key of the instance `cell(a1, ..., an)` its argument `ai`, so the instance's one-instance map
/// is `ai |-> cell(a1, ..., an)`. The equation is found by its shape, used only where exactly one
/// function of the definition has it; that the key is the instance's first subcell (k-tutorial
/// 17_cell_multiplicity/README.md:90-92) agrees with it, and is no part of the reading.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct KeyProjection {
    /// The key function `f`, whose equation supplies the key.
    function: Name,
    /// The instance cell `cell` the equation's left side applies.
    cell: Name,
    /// The position `i` of the argument the equation's right side is.
    position: usize,
}

/// The unit, element and concatenation symbols of a `RANGEMAP.RangeMap` sort
/// ([`BackendDefinition::range_map_symbols`]): a range map has no other term, and a value of the
/// sort is written with these, which stand as its normal form (`builtin::rangemap`).
#[derive(Clone, Debug)]
pub(crate) struct RangeMapSymbols {
    pub(crate) unit: Arc<Symbol>,
    pub(crate) element: Arc<Symbol>,
    pub(crate) concat: Arc<Symbol>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum CollectionSort {
    Map(CollectionSymbols),
    List(CollectionSymbols),
    Set(CollectionSymbols),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum UnlicensedInjectionSite {
    /// Requests, claims, no-junk alternatives and initial configurations require a subsort path.
    Refuse,
    /// Definition axioms also admit sort-variable schemas; closed pairs still require a path.
    /// The axiom loader drops dead matched alternatives and refuses unlicensed written terms.
    InAxiom,
    /// A matched predicate of a definition axiom (a predicate simplification's left-hand side):
    /// sort-variable pairs are licensed as in InAxiom, but a membership whose pattern operand
    /// holds an unlicensed injection is refused, so the axiom is dead rather than matching
    /// \bottom.
    InAxiomMatched,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PatternOrPredicate {
    Term(Pattern),
    Predicate(crate::rule::Predicate, Sort),
}

/// How a KORE pattern from outside the definition was admitted to internalization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Admission {
    /// Every check of the standalone verifier passed under the witness's sort variables.
    Verified,
    /// No standalone verification. Internalization still rejects undeclared heads and sorts,
    /// arity and sort mismatches, and domain values at sorts without domain values.
    Unverified,
}

/// A KORE pattern admitted to internalization against one definition, with the sort variables
/// it is read under.
///
/// A pattern from outside the definition denotes something only once it is checked against the
/// definition's signature, and how far it was checked is a decision of the boundary that read it.
/// [`BackendDefinition::verify_standalone_pattern`] and [`BackendDefinition::admit_unverified`]
/// make that decision explicit and are the only constructors. Internalization is a method of the
/// witness, so the definition that admitted a pattern is the one that internalizes it, and the
/// sort-variable context the verifier checked is the one the internalizer uses.
///
/// Every predicate an internalization method returns is definedness-explicit and equivalent to
/// the request's: each atom has its terms' definedness beside it where it stands, so a solver
/// decision on it is a decision on the request's instances, including those on which a term of
/// the predicate is undefined (`Admitted::explicit_constraints`).
///
/// Outside this crate a definition does not internalize a bare pattern:
///
/// ```compile_fail,E0624
/// # use k_rust_backend::definition::BackendDefinition;
/// # fn f(definition: &BackendDefinition, pattern: &k_rust_kore::kore::ast::Pattern) {
/// let _ = definition.internalize_pattern(pattern, &[]);
/// # }
/// ```
///
/// It internalizes an admitted one:
///
/// ```
/// # use k_rust_backend::definition::BackendDefinition;
/// # fn f(definition: &BackendDefinition, pattern: &k_rust_kore::kore::ast::Pattern) {
/// let _ = definition.admit_unverified(pattern, &[]).internalize_pattern();
/// # }
/// ```
///
/// A verification whose witness is dropped is rejected, since its result decides nothing:
///
/// ```compile_fail
/// # #![deny(unused_must_use)]
/// # use k_rust_backend::definition::{BackendDefinition, DefinitionError};
/// # fn f(d: &BackendDefinition, p: &k_rust_kore::kore::ast::Pattern) -> Result<(),
/// # DefinitionError> {
/// d.verify_standalone_pattern(p, &[])?;
/// # Ok(()) }
/// ```
///
/// ```
/// # #![deny(unused_must_use)]
/// # use k_rust_backend::definition::{BackendDefinition, DefinitionError};
/// # fn f(d: &BackendDefinition, p: &k_rust_kore::kore::ast::Pattern) -> Result<(),
/// # DefinitionError> {
/// let _admitted = d.verify_standalone_pattern(p, &[])?;
/// # Ok(()) }
/// ```
///
/// Binary KORE is decoded to syntax by `k_rust_kore` and admitted like text; this crate has no
/// decoder that internalizes on its own:
///
/// ```compile_fail
/// use k_rust_backend::binary;
/// # fn main() { let _ = binary::decode_term; }
/// ```
///
/// ```
/// use k_rust_kore::kore::binary;
/// # fn main() { let _ = binary::decode_term; }
/// ```
#[derive(Clone, Copy)]
#[must_use = "internalize an admitted pattern through its methods"]
pub struct Admitted<'a> {
    definition: &'a BackendDefinition,
    pattern: &'a kore::Pattern,
    sort_variables: &'a [Name],
    admission: Admission,
    /// Where an execution's internalization adds the open literals it reads
    /// ([`Admitted::for_execution`]); `None` refuses them.
    literals: Option<&'a RequestLiterals>,
    /// Whether the pattern's term may hold set variables ([`Admitted::as_match_target`]).
    match_target: bool,
}

/// The machine-integer literals of a request its width cannot hold (`crate::literal`), as written,
/// in first-read order: the internalizations of a default-mode run's patterns add them
/// ([`Admitted::for_execution`]), and every leaf of the run records the reading `residue`
/// (`rewrite::ExecutionOptions::request_literals`).
#[derive(Debug, Default)]
pub struct RequestLiterals(std::cell::RefCell<Vec<std::sync::Arc<str>>>);

impl RequestLiterals {
    pub fn new() -> Self {
        Self::default()
    }

    fn extend(&self, literals: Vec<std::sync::Arc<str>>) {
        let mut held = self.0.borrow_mut();
        for literal in literals {
            if !held.contains(&literal) {
                held.push(literal);
            }
        }
    }

    /// The literals read so far.
    pub fn to_vec(&self) -> Vec<std::sync::Arc<str>> {
        self.0.borrow().clone()
    }
}

/// Whether `predicate` holds at a set exactly where it holds at each of the set's elements, read
/// as a constraint on the one set variable it holds ([`Admitted::as_match_target`]): an equation
/// `t = v` (either way round) of terms of total symbols ([`denotes_one_element`]) where `t` holds
/// one set variable once and `v` holds none.
///
/// Each `t[e]` has a value, which every reading of kk:t400-ctor-functional gives a constructor
/// term, so `⋃_{e ∈ S} t[e] = v` gives `t[e] = v` at each `e` exactly where `v` is at most one
/// element: were `v` the two elements `{a, b}`, `t[e1] = {a}` and `t[e2] = {b}` would satisfy
/// it at `S = {e1, e2}` and neither element alone. So `v` holding a constructor no written
/// sentence states one value of (`Term::constructor_resting_on_one_value`) would rest on the
/// reading `one-value`; the admission is decided where the pattern is internalized, outside a
/// run, where no reading is taken, so such an equation is not admitted, which holds in every
/// reading.
fn holds_at_each_element(predicate: &crate::rule::Predicate) -> bool {
    let crate::rule::Predicate::Equals(left, right) = predicate else {
        return false;
    };
    let (with, without) = match (
        crate::definedness::holds_set_variable(left),
        crate::definedness::holds_set_variable(right),
    ) {
        (true, false) => (left, right),
        (false, true) => (right, left),
        _ => return false,
    };
    let mut occurrences = BTreeMap::new();
    count_set_variable_occurrences(with, &mut occurrences);
    occurrences.len() == 1
        && occurrences.values().all(|count| *count == 1)
        && denotes_one_element(with)
        && denotes_one_element(without)
        && without.constructor_resting_on_one_value().is_none()
}

/// Whether `term` denotes exactly one element when each of its set variables is read at one
/// element: it is built of variables, domain values, injections and applications of
/// constructors and of symbols declared total, each of which maps elements to one element.
fn denotes_one_element(term: &Term) -> bool {
    match term.kind() {
        TermKind::Variable(_) | TermKind::DomainValue { .. } => true,
        TermKind::Injection { term, .. } => denotes_one_element(term),
        TermKind::Application {
            symbol, arguments, ..
        } => {
            if !symbol.attributes.owes_definedness() {
                symbol.note_definedness_trusted();
                arguments.iter().all(denotes_one_element)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Add to `occurrences` each occurrence of a set variable in `term`, descending only into the
/// subterms that hold one (`definedness::holds_set_variable`).
fn count_set_variable_occurrences(term: &Term, occurrences: &mut BTreeMap<Variable, usize>) {
    if let TermKind::Variable(variable) = term.kind() {
        if variable.kind == VariableKind::Set {
            *occurrences.entry(variable.clone()).or_default() += 1;
        }
        return;
    }
    for child in crate::term::immediate_children(term.kind()) {
        if crate::definedness::holds_set_variable(child) {
            count_set_variable_occurrences(child, occurrences);
        }
    }
}

impl<'a> Admitted<'a> {
    /// The admission decision this witness records.
    pub fn admission(self) -> Admission {
        self.admission
    }

    /// The admitted pattern.
    pub fn pattern(self) -> &'a kore::Pattern {
        self.pattern
    }

    /// The sort variables the pattern is read under.
    pub fn sort_variables(self) -> &'a [Name] {
        self.sort_variables
    }

    /// The definition that admitted the pattern.
    pub(crate) fn definition(self) -> &'a BackendDefinition {
        self.definition
    }

    /// The pattern admitted for a run (an execution or a search), which answers for each
    /// machine-integer literal its width cannot hold (`crate::literal`, the parameter
    /// mint-literal-out-of-range): every internalization adds the pattern's open literals, as
    /// written, to `literals`, which the caller hands to the run
    /// (`rewrite::ExecutionOptions::request_literals`); in default reading mode every path of the
    /// run records the reading `residue`, and in strict mode every initial state answers
    /// `open(mint-literal-out-of-range)` (`crate::literal::note_request_literals`). Without it an
    /// internalization refuses a pattern holding one ([`DefinitionError::OpenLiteral`]), as a
    /// request that is no run must not rest on a reading.
    pub fn for_execution(self, literals: &'a RequestLiterals) -> Self {
        Self {
            literals: Some(literals),
            ..self
        }
    }

    /// The pattern admitted as a match target, a pattern other patterns are matched against
    /// (a search target, `kore-match-disjunction`'s pattern): a set variable that occurs exactly
    /// once in its term and in none of its constraints is admitted, and every other set variable
    /// is still refused ([`UnstatedDefinedness::SetVariable`]).
    ///
    /// A match target's variables are read existentially, as a rule's left-hand-side variables
    /// are: a state `s` matches when some valuation puts `s` in the target. Every application,
    /// injection, collection and term conjunction denotes the pointwise union over its
    /// arguments' elements, `C[S] = ⋃_{e ∈ S} C[e]`, so for a set variable `S` that occurs once
    /// in the term `C[S]` and in no constraint, `∃S. s ∈ C[S]` holds iff `∃e. s ∈ C[e]` for an
    /// element `e`. That is the element-variable reading, which matching computes: the subterm
    /// `t` the match binds is a witness, and the reported `S = t` names one (the condition
    /// itself is `t ∈ S`). With two occurrences, or one also in a constraint, a set of several
    /// elements can do what no element does, and matching's one binding would answer a definite
    /// "no match": against `p(a, b)`, `p(@X, @X)` matches at `@X = {a, b}`, and so does
    /// `p(@X, b) /\ \not(@X = a)`, since `{a, b} = {a}` is false. So those are refused, as is a
    /// set variable only the constraints hold, which no match binds.
    ///
    /// A constraint may hold the variable when it holds at `S` only if it holds at each element
    /// of `S` ([`holds_at_each_element`]): the equation `t[S] = v` of a term `t` of total symbols
    /// holding `S` once, and a term `v` of total symbols holding no set variable. Each `t[e]` and
    /// `v` is then one element, so `t[S] = ⋃_{e ∈ S} t[e]` equals `v` exactly when `S` is not
    /// empty and `t[e] = v` for each `e ∈ S`; with `C[S]` as above, the element the match binds
    /// satisfies it. The search pattern compiler states one for every variable it reads at a
    /// sort, `isK(@_) = true` for `@_` at `K` (`isK` is total), so `<k> @_ </k>` is admitted; the
    /// match condition instantiates the constraint at the bound subterm before it is read.
    pub fn as_match_target(self) -> Self {
        Self {
            match_target: true,
            ..self
        }
    }

    /// Refuse the pattern when the internalized `term` or `predicates` hold a set variable that
    /// the admission does not admit ([`UnstatedDefinedness::SetVariable`]).
    ///
    /// A set variable denotes any set of elements, `\bottom` and sets of several elements
    /// included, while every other term denotes at most one element. The simplifier's rewrites
    /// (`true = notBool c` read as `\not(c = true)`, say) and the solver's reading of a term as
    /// one value hold only for terms that denote at most one element: with `@P = @Q = {true,
    /// false}`, `notBool(@P /\ @Q)` is `{false, true}`, so `true = notBool(@P /\ @Q)` is false,
    /// and its rewrite `\not(true = @P /\ @Q)` is true. So a request holds none, and no answer
    /// rests on that reading. A match target's term may hold one that occurs once in it and in
    /// none of its constraints but equations that hold at each of its elements
    /// ([`Self::as_match_target`]).
    fn refuse_set_variables<'p>(
        self,
        term: Option<&Term>,
        predicates: impl IntoIterator<Item = &'p crate::rule::Predicate>,
    ) -> Result<(), DefinitionError> {
        let predicates = predicates.into_iter().collect::<Vec<_>>();
        // The set variables a match target admits: those the term holds exactly once and no
        // constraint holds, except an equation that holds at a set exactly where it holds at
        // each of its elements ([`holds_at_each_element`]).
        let mut admitted = BTreeSet::new();
        if self.match_target
            && let Some(term) = term
            && crate::definedness::holds_set_variable(term)
        {
            let mut occurrences = BTreeMap::new();
            count_set_variable_occurrences(term, &mut occurrences);
            admitted.extend(
                occurrences
                    .into_iter()
                    .filter_map(|(variable, count)| (count == 1).then_some(variable)),
            );
            for predicate in predicates
                .iter()
                .filter(|predicate| !holds_at_each_element(predicate))
            {
                predicate.visit_terms(&mut |term: &Term| {
                    if crate::definedness::holds_set_variable(term) {
                        for variable in &term.attributes().variables {
                            admitted.remove(variable);
                        }
                    }
                });
            }
        }
        let mut refused = None;
        let mut check = |term: &Term| {
            if refused.is_none()
                && crate::definedness::holds_set_variable(term)
                && let Some(variable) = term.attributes().variables.iter().find(|variable| {
                    variable.kind == VariableKind::Set && !admitted.contains(*variable)
                })
            {
                refused = Some(variable.name.to_string());
            }
        };
        if let Some(term) = term {
            check(term);
        }
        for predicate in predicates {
            predicate.visit_terms(&mut check);
        }
        match refused {
            Some(variable) => Err(DefinitionError::UnstatedDefinedness(
                UnstatedDefinedness::SetVariable(variable),
            )),
            None => Ok(()),
        }
    }

    /// Run `internalize`, an internalization of the pattern, reading its literals as the
    /// admission says ([`Self::for_execution`]).
    fn reading_literals<T>(
        self,
        internalize: impl FnOnce() -> Result<T, DefinitionError>,
    ) -> Result<T, DefinitionError> {
        let (result, open) = crate::literal::recording(internalize);
        let result = result?;
        match self.literals {
            Some(literals) => literals.extend(open),
            // A request that read its own literals in default mode (`open_point::read_request`)
            // admits them as their residue, the reading it recorded.
            None if crate::open_point::request_literals_read() => {}
            None => {
                if let Some(literal) = open.first() {
                    return Err(DefinitionError::OpenLiteral(literal.to_string()));
                }
            }
        }
        Ok(result)
    }

    /// `subpattern`, a subpattern of the admitted pattern, admitted as the pattern was: by the
    /// same definition, under the same sort variables, with the same admission.
    pub(crate) fn subpattern(self, subpattern: &'a kore::Pattern) -> Self {
        Self {
            pattern: subpattern,
            ..self
        }
    }

    /// Internalize the pattern as a term, checking its sort injections.
    pub fn internalize_term(self) -> Result<Term, DefinitionError> {
        let term = self.reading_literals(|| {
            self.definition
                .internalize_term(self.pattern, self.sort_variables)
        })?;
        self.refuse_set_variables(Some(&term), [])?;
        Ok(term)
    }

    /// Internalize a constrained KORE pattern into its term and predicate components.
    ///
    /// The constraints are definedness-explicit (`Admitted::explicit_constraints`).
    pub fn internalize_pattern(self) -> Result<Pattern, DefinitionError> {
        let pattern = self.reading_literals(|| {
            self.definition
                .internalize_pattern(self.pattern, self.sort_variables)
        })?;
        self.refuse_set_variables(Some(&pattern.term), &pattern.constraints)?;
        self.explicit_pattern(pattern)
    }

    /// Internalize KORE as a constrained term, or as a predicate when it has no term leaf.
    ///
    /// The constraints, or the predicate, are definedness-explicit
    /// (`Admitted::explicit_constraints`).
    pub fn internalize_pattern_or_predicate(self) -> Result<PatternOrPredicate, DefinitionError> {
        Ok(
            match self.reading_literals(|| {
                self.definition
                    .internalize_pattern_or_predicate(self.pattern, self.sort_variables)
            })? {
                PatternOrPredicate::Term(pattern) => {
                    self.refuse_set_variables(Some(&pattern.term), &pattern.constraints)?;
                    PatternOrPredicate::Term(self.explicit_pattern(pattern)?)
                }
                PatternOrPredicate::Predicate(predicate, sort) => {
                    self.refuse_set_variables(None, [&predicate])?;
                    PatternOrPredicate::Predicate(self.explicit_predicate(predicate)?, sort)
                }
            },
        )
    }

    /// Internalize the pattern as an ML predicate and retain its result sort.
    ///
    /// The predicate is definedness-explicit (`Admitted::explicit_constraints`).
    pub fn internalize_predicate(self) -> Result<(crate::rule::Predicate, Sort), DefinitionError> {
        let (predicate, sort) = self.reading_literals(|| {
            self.definition
                .internalize_predicate(self.pattern, self.sort_variables)
        })?;
        self.refuse_set_variables(None, [&predicate])?;
        Ok((self.explicit_predicate(predicate)?, sort))
    }

    /// Extract the predicate portion used by the backend get-model operation.
    ///
    /// The predicate is definedness-explicit (`Admitted::explicit_constraints`).
    pub fn internalize_model_predicate(
        self,
    ) -> Result<Option<(crate::rule::Predicate, Sort)>, DefinitionError> {
        self.reading_literals(|| {
            self.definition
                .internalize_model_predicate(self.pattern, self.sort_variables)
        })?
        .map(|(predicate, sort)| {
            self.refuse_set_variables(None, [&predicate])?;
            Ok((self.explicit_predicate(predicate)?, sort))
        })
        .transpose()
    }

    /// Internalize one side of an implication, peeling its leading existential binders.
    ///
    /// The constraints are definedness-explicit (`Admitted::explicit_constraints`).
    pub fn internalize_implication_pattern(
        self,
    ) -> Result<(Pattern, BTreeSet<Variable>), DefinitionError> {
        let (pattern, existentials) = self.reading_literals(|| {
            self.definition
                .internalize_implication_pattern(self.pattern, self.sort_variables)
        })?;
        // A quantifier binds an element variable, so a set variable it names is refused too.
        if let Some(variable) = existentials
            .iter()
            .find(|variable| variable.kind == VariableKind::Set)
        {
            return Err(DefinitionError::UnstatedDefinedness(
                UnstatedDefinedness::SetVariable(variable.name.to_string()),
            ));
        }
        self.refuse_set_variables(Some(&pattern.term), &pattern.constraints)?;
        Ok((self.explicit_pattern(pattern)?, existentials))
    }

    /// Internalize the alternatives of a top-level KORE disjunction.
    ///
    /// The constraints of each alternative are definedness-explicit
    /// (`Admitted::explicit_constraints`).
    pub fn internalize_disjunction(self) -> Result<Vec<Pattern>, DefinitionError> {
        self.reading_literals(|| {
            self.definition
                .internalize_disjunction(self.pattern, self.sort_variables)
        })?
        .into_iter()
        .map(|pattern| {
            self.refuse_set_variables(Some(&pattern.term), &pattern.constraints)?;
            self.explicit_pattern(pattern)
        })
        .collect()
    }

    /// The predicates a request brings in, in definedness-explicit form: every method that
    /// returns predicates passes them through here.
    ///
    /// A request's constraint `φ` is a predicate over the instances of its pattern, and a Boolean
    /// atom `b` of it means `\equals(b, true)`, which is `\bottom` where a term of `b` is
    /// undefined, so under a negation it holds there. A solver reads a partial hook as a total
    /// operation, which gives the term a value there, so it would refute `φ` on instances that
    /// satisfy it. The predicates are therefore restated as an equivalent list in which every
    /// atom over a partial term has that term's definedness as a conjunct of a conjunction
    /// enclosing the atom, and an equality of two possibly undefined terms that are not both
    /// shown defined by the conjuncts beside it is stated as
    /// `(⌈a⌉ /\ ⌈b⌉ /\ a = b) \/ (\not ⌈a⌉ /\ \not ⌈b⌉)` (`definedness::request_definedness`).
    /// The request's denotation is unchanged, including its instances on which a term of `φ` is
    /// undefined, and a solver `Unsat` on the result shows that no instance satisfies `φ`
    /// (docs/compatibility.md, "Solver decisions over partial operations"). The form is a fixed
    /// point: admitting the result again leaves it unchanged. A leaf k-rust returns may gain
    /// in-place guards when admitted (a remainder whose guard is a top-level conjunct, say), an
    /// equivalent form that prints back as the leaf did.
    ///
    /// A predicate whose definedness depends on an impure application in an operand a
    /// conditional does not evaluate has no such form and is refused
    /// ([`DefinitionError::UnstatedDefinedness`]). An atom over a term-level `\and` has one: its
    /// definedness is `ceil_term`'s, the equality of the conjunction's sides beside their own
    /// obligations (GAP K30). A request with an `\equals` that
    /// would read a term as a predicate is refused before, by the reading of its predicates
    /// itself ([`crate::rule::PredicateReading`]), with
    /// [`UnstatedDefinedness::TermReadAsPredicate`].
    fn explicit_constraints(
        self,
        predicates: Vec<crate::rule::Predicate>,
    ) -> Result<Vec<crate::rule::Predicate>, DefinitionError> {
        crate::definedness::request_definedness(self.definition, predicates)
            .map_err(|failure| DefinitionError::UnstatedDefinedness(failure.into()))
    }

    fn explicit_pattern(self, mut pattern: Pattern) -> Result<Pattern, DefinitionError> {
        pattern.constraints = self.explicit_constraints(pattern.constraints)?;
        Ok(pattern)
    }

    /// One predicate in definedness-explicit form: the conjunction of the list
    /// [`Self::explicit_constraints`] gives for it, or its only member.
    fn explicit_predicate(
        self,
        predicate: crate::rule::Predicate,
    ) -> Result<crate::rule::Predicate, DefinitionError> {
        let mut predicates = self.explicit_constraints(vec![predicate])?;
        Ok(if predicates.len() == 1 {
            predicates.pop().expect("one predicate")
        } else {
            crate::rule::Predicate::And(predicates.into())
        })
    }
}

/// Transitive strict ordering between overloaded KORE symbols.
///
/// A relation `(greater, lesser)` records that `greater` overloads `lesser`. Symbols which share
/// a strict upper bound may be unified by lifting both applications to a common overload.
/// ```toml algorithm-site
/// id = "backend.matching.relation_query"
/// role = "part"
/// sites = ["OverloadGraph::is_overloading", "OverloadGraph::common_overloads", "OverloadGraph::overloaded_by"]
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct OverloadGraph {
    greater_than: BTreeMap<Name, BTreeSet<Name>>,
    members: BTreeSet<Name>,
    /// The members of the families closed under meets ([`FamilyClosure::MeetClosed`]).
    meet_closed: BTreeSet<Name>,
    /// The members of the families with a function production ([`FamilyClosure::Unruled`]).
    unruled: BTreeSet<Name>,
    /// Each member's family, a connected component of the relation, by an index unique among
    /// the families ([`Self::family_index`]).
    family_indices: BTreeMap<Name, u32>,
    /// The relation's pairs reached through written overload equations alone
    /// ([`Self::step_written`]).
    written_greater_than: BTreeMap<Name, BTreeSet<Name>>,
}

/// How kk:t407-overload-uncovered reads an overload family, a connected component of the
/// overload relation, computed once at load ([`OverloadGraph::family`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum FamilyClosure {
    /// The family has a production declared `function`: the entry rules families of constructor
    /// productions only, and no reading is taken.
    Unruled,
    /// For any two productions whose argument sorts share a lower bound (at every position a
    /// common subsort), the family has a production at their meet, more specific than both
    /// through the overload relation: a term at uncovered arguments has one most specific
    /// production, and `overload-equal` has a model.
    MeetClosed,
    /// Some two productions share a lower bound and the family has no production at its meet
    /// (or the order does not decide the meet: a sort variable, an unknown sort, two maximal
    /// common subsorts at a position, which can only pick the weaker reading).
    NotMeetClosed,
}

impl OverloadGraph {
    /// The closure kind of the family of `symbol`; `None` where `symbol` is overloaded by no
    /// symbol and overloads none.
    pub fn family(&self, symbol: &Name) -> Option<FamilyClosure> {
        if !self.members.contains(symbol) {
            None
        } else if self.unruled.contains(symbol) {
            Some(FamilyClosure::Unruled)
        } else if self.meet_closed.contains(symbol) {
            Some(FamilyClosure::MeetClosed)
        } else {
            Some(FamilyClosure::NotMeetClosed)
        }
    }

    /// The index of the family of `symbol`, unique among the definition's families; `None`
    /// where [`Self::family`] is.
    pub fn family_index(&self, symbol: &Name) -> Option<u32> {
        self.family_indices.get(symbol).copied()
    }

    /// Classify each family, a connected component of the relation, as [`FamilyClosure`] says:
    /// the test is on the declared argument sorts and the subsort order alone, and ignores whether
    /// a meet is inhabited.
    fn close_families(
        &mut self,
        symbols: &BTreeMap<Name, Arc<crate::term::Symbol>>,
        sorts: &SortGraph,
    ) {
        let mut neighbours = BTreeMap::<&Name, BTreeSet<&Name>>::new();
        for (greater, lessers) in &self.greater_than {
            for lesser in lessers {
                neighbours.entry(greater).or_default().insert(lesser);
                neighbours.entry(lesser).or_default().insert(greater);
            }
        }
        let mut seen = BTreeSet::<&Name>::new();
        let mut meet_closed = BTreeSet::new();
        let mut unruled = BTreeSet::new();
        let mut family_indices = BTreeMap::new();
        for start in &self.members {
            if !seen.insert(start) {
                continue;
            }
            let mut family = vec![start];
            let mut index = 0;
            while let Some(&member) = family.get(index) {
                index += 1;
                for &next in neighbours.get(member).into_iter().flatten() {
                    if seen.insert(next) {
                        family.push(next);
                    }
                }
            }
            let index = u32::try_from(family_indices.len()).unwrap_or(u32::MAX);
            for name in &family {
                family_indices.insert((*name).clone(), index);
            }
            let productions = family
                .iter()
                .map(|name| symbols.get(*name))
                .collect::<Option<Vec<_>>>();
            let target = match productions {
                Some(productions)
                    if productions.iter().any(|symbol| {
                        matches!(
                            symbol.attributes.head_role(),
                            crate::term::HeadRole::Function { declared: true, .. }
                        )
                    }) =>
                {
                    Some(&mut unruled)
                }
                Some(productions) if self.meets_closed(&productions, sorts) => {
                    Some(&mut meet_closed)
                }
                _ => None,
            };
            if let Some(target) = target {
                target.extend(family.into_iter().cloned());
            }
        }
        self.meet_closed = meet_closed;
        self.unruled = unruled;
        self.family_indices = family_indices;
    }

    /// Whether every two of `productions` whose argument sorts share a lower bound have a
    /// production among them at their meet, below both through the relation.
    fn meets_closed(&self, productions: &[&Arc<crate::term::Symbol>], sorts: &SortGraph) -> bool {
        if productions
            .iter()
            .any(|symbol| !symbol.sort_variables.is_empty())
        {
            return false;
        }
        let below = |greater: &crate::term::Symbol, lesser: &crate::term::Symbol| {
            greater.name == lesser.name || self.is_overloading(&greater.name, &lesser.name)
        };
        productions.iter().enumerate().all(|(index, left)| {
            productions[index + 1..].iter().all(|right| {
                if left.argument_sorts.len() != right.argument_sorts.len() {
                    return true;
                }
                let mut meet = Vec::with_capacity(left.argument_sorts.len());
                for (left_sort, right_sort) in left.argument_sorts.iter().zip(&right.argument_sorts)
                {
                    match sorts.maximal_common_subsorts(left_sort, right_sort) {
                        // No common subsort at a position: the two share no lower bound.
                        Some(common) if common.is_empty() => return true,
                        Some(common) if common.len() == 1 => meet.push(common[0]),
                        _ => return false,
                    }
                }
                productions.iter().any(|candidate| {
                    candidate.argument_sorts == meet
                        && below(left, candidate)
                        && below(right, candidate)
                })
            })
        })
    }
    fn from_relations(
        relations: impl IntoIterator<Item = (Name, Name)>,
    ) -> Result<Self, DefinitionError> {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionClosure);
        let mut pairs = relations.into_iter().collect::<BTreeSet<_>>();
        // Invariant: `pairs` only grows, bounded by |S|^2; exit when a round adds no pair.
        loop {
            let inferred = pairs
                .iter()
                .flat_map(|(greater, middle)| {
                    pairs
                        .iter()
                        .filter(move |(candidate, _)| candidate == middle)
                        .map(move |(_, lesser)| (greater.clone(), lesser.clone()))
                })
                .collect::<Vec<_>>();
            let previous = pairs.len();
            pairs.extend(inferred);
            if pairs.len() == previous {
                break;
            }
        }
        if let Some((symbol, _)) = pairs.iter().find(|(greater, lesser)| greater == lesser) {
            return Err(DefinitionError::MalformedAttribute(format!(
                "symbol-overload relation contains a cycle through {symbol}"
            )));
        }
        let mut graph = Self::default();
        for (greater, lesser) in pairs {
            graph.members.insert(greater.clone());
            graph.members.insert(lesser.clone());
            graph
                .greater_than
                .entry(greater)
                .or_default()
                .insert(lesser);
        }
        Ok(graph)
    }

    pub fn is_overloaded(&self, symbol: &Name) -> bool {
        self.members.contains(symbol)
    }

    pub fn is_overloading(&self, greater: &Name, lesser: &Name) -> bool {
        self.greater_than
            .get(greater)
            .is_some_and(|lessers| lessers.contains(lesser))
    }

    pub fn common_overloads(&self, left: &Name, right: &Name) -> BTreeSet<Name> {
        self.greater_than
            .iter()
            .filter(|(_, lessers)| lessers.contains(left) && lessers.contains(right))
            .map(|(greater, _)| greater.clone())
            .collect()
    }

    pub fn overloaded_by(&self, greater: &Name) -> BTreeSet<Name> {
        self.greater_than.get(greater).cloned().unwrap_or_default()
    }

    /// Whether `greater`'s terms at the arguments `lesser` covers are `lesser`'s through
    /// written overload equations alone: a chain of overload pairs from `greater` down to
    /// `lesser` each of whose axioms writes the equation (`written_overload_equation`). Such a
    /// step is sentences of the text in every reading; any other pair of the relation rests on
    /// some step only the attribute names, kk:t197-overload-ctor's reading of K's text
    /// (k-rust-a8's ruling Q43c of 2026-12-04).
    pub(crate) fn step_written(&self, greater: &Name, lesser: &Name) -> bool {
        self.written_greater_than
            .get(greater)
            .is_some_and(|lessers| lessers.contains(lesser))
    }

    /// Record the written pairs `written` and their chains ([`Self::step_written`]).
    fn close_written_steps(&mut self, written: &BTreeSet<(Name, Name)>) {
        let mut pairs = written.clone();
        // Invariant: `pairs` only grows, bounded by |S|^2; exit when a round adds no pair.
        loop {
            let inferred = pairs
                .iter()
                .flat_map(|(greater, middle)| {
                    pairs
                        .iter()
                        .filter(move |(candidate, _)| candidate == middle)
                        .map(move |(_, lesser)| (greater.clone(), lesser.clone()))
                })
                .collect::<Vec<_>>();
            let previous = pairs.len();
            pairs.extend(inferred);
            if pairs.len() == previous {
                break;
            }
        }
        for (greater, lesser) in pairs {
            self.written_greater_than
                .entry(greater)
                .or_default()
                .insert(lesser);
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingAxiom {
    pub module: Name,
    pub parameters: Vec<Name>,
    pub pattern: kore::Pattern,
    pub attributes: kore::Attributes,
}

impl PendingAxiom {
    /// Whether the axiom rests on a reading of its K text, as its loaded rule's
    /// `RuleAttributes::rests_on_readings` says: it lists `kRustAxiomReadings`. A list that does
    /// not read counts, since what the axiom rests on is then unknown. Work that uses the axiom
    /// as written outside a run's step or equation application, and asks no reading there (a
    /// kompiled start's unfolding of an initializer), concludes nothing from it.
    #[must_use]
    pub fn rests_on_readings(&self) -> bool {
        !matches!(crate::rule::axiom_readings(&self.attributes), Ok(readings) if readings.is_empty())
    }

    /// The readings the axiom's `kRustAxiomReadings` lists, in its order, none without the
    /// attribute; `None` where the list does not read, so what the axiom rests on is unknown.
    #[must_use]
    pub fn listed_readings(&self) -> Option<Vec<crate::open_point::ParameterReading>> {
        crate::rule::axiom_readings(&self.attributes).ok()
    }
}

/// The symbol the one `topCellInitializer{}(F{}())` attribute of `attributes` names.
fn written_top_cell_initializer(attributes: &kore::Attributes) -> Option<Name> {
    let mut named = attributes.0.iter().filter_map(|attribute| match attribute {
        kore::Pattern::Application { symbol, arguments }
            if symbol.name == KoreAttribute::TopCellInitializer.as_str() =>
        {
            Some(arguments.as_slice())
        }
        _ => None,
    });
    let found = named.next()?;
    if named.next().is_some() {
        return None;
    }
    match found {
        [kore::Pattern::Application { symbol, arguments }]
            if arguments.is_empty() && symbol.sort_parameters.is_empty() =>
        {
            Some(Name::from(symbol.name.as_str()))
        }
        _ => None,
    }
}

/// An axiom of the loaded text that is a compiler erratum, left out of every theory the
/// definition builds ([`BackendDefinition::left_out_errata`]): a written sentence the K text does
/// not state, recognised by the exact form its entry rules (`k_rust_kore::kore::errata`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LeftOutErratum {
    /// The module that writes the sentence.
    pub module: Name,
    /// The sentence's position among its module's sentences.
    pub index: usize,
    /// The erratum the sentence's form is; its `id()` names the entry that rules it.
    pub erratum: Erratum,
}

/// The stops the load's discharge of rewrite-rule definedness met
/// ([`BackendDefinition::discharge_counts`]), one per rule whose discharge met a stop. A rule
/// whose discharge stopped stays undischarged: each application of it states the definedness of
/// its right-hand side again at run time.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct DischargeCounts {
    /// Rules whose discharge spent its budget of polls for a stop. Where the budget stops is a
    /// function of the definition, so these are the same on every load.
    pub budget_stops: usize,
    /// Rules whose discharge ran out of native stack (a `StackExhausted` stop was minted, whether
    /// or not a site dismissed it). The stack the simplifier may use depends on the loading
    /// thread's stack and on the stack other threads of the process hold, so the loaded rewrite
    /// theory is a function of the definition only when this is zero.
    pub stack_stops: usize,
}

/// The readings of KCore's open parameters a definition's theory rests on, read off its
/// signature ([`BackendDefinition::load_readings`]): `is-value` of `anywhere-production-value`
/// (kk:t491-anywhere-production-value) where some symbol of `value_productions` is a head whose
/// definedness no written sentence states (`owes_definedness`: neither a constructor, nor a total
/// function, nor a plain symbol a sentence states one value of), the heads at which
/// [`BackendDefinition::irreducible_application_is_defined`] decides a definedness that only
/// that reading gives. A head that states its own definedness gets the same answer from the
/// sentence, so it rests on nothing; a definition without such heads records nothing.
///
/// The reading's source is the catalogue entry `kk:t491-anywhere-production-value`, whose
/// registry row decides it as the default. Such heads arise from krust's own from-source
/// translation, which emits `value-production` without a functional axiom where kompile writes
/// `functional` and the axiom; that gap is a translation mutant (KK-ANYWHERE-VALUE in
/// `native/TICKETS.toml`, krust's ticket krust-frontend-value-production-follows-t491), not the
/// ruled translation. The record covers how this backend reads what krust emits.
///
/// This reads the signature, not whether the discharge ever fired: the route answers at run time
/// too (`definedness::apply_ceil_equation`), so every run over such a definition may rest on it.
///
/// Beside it, a reading weaker than its row's default, which krust takes wherever the
/// attribute is read alone (`symbol_attributes`), recorded where the signature has such a symbol
/// whose answers it could change: `kk:t464-total-attribute-alone#states-nothing` where some
/// symbol of `totals` (declared `total{}()`) owes definedness. With `function{}()`,
/// `functional{}()` or `constructor{}()` beside it the symbol has exactly one value at every
/// argument, and a written sentence that states one value states its definedness too, so
/// neither rests on what `total{}()` alone means.
///
/// Nothing of kk:t493-injective-attribute-alone is listed here. Its default
/// `injectivity-unless-equated` states no value count, so krust's reading no one value from
/// `injective{}()` is the default's; and the one way it states at an injective symbol of its
/// scope whose terms no sentence equates
/// (`term::SymbolAttributes::one_way_rests_on_injective_attribute`) is asked where a step uses
/// it (`open_point::rests_on_injectivity_unless_equated`), as kk:t400's `one-value` is, and the
/// load's own work, which no run encloses, withholds there.
///
/// Each only withholds (`open_point::load_reading_withholds_only`): default-mode runs record it,
/// and no run stops at it.
///
/// A symbol whose one value rests on `functional{}()` alone
/// (`term::SymbolAttributes::one_value_rests_on_functional_axiom`) counts as one with exactly one
/// value here: under kk:t397's default it has one, and a step that uses it records that reading
/// where it does (`open_point::rests_on_functional_axiom`), so none of these readings is needed
/// for it. The load lists no reading of kk:t397 (a8 ruling 2026-11-28: a reading is recorded
/// where an answer rests on it, nowhere else).
///
/// Last, `kk:t197-overload-ctor#overload-equal` (`open_point::OVERLOAD_COVERED_EQUAL`, the
/// registry's decided default of `overload-covered-arguments`) where some constructor production
/// overloads a lesser constructor production in `overloads`, neither declared a function
/// (`open_point::covered_overload_point`): lifting a term to a greater production of such a
/// family, or lowering one to a lesser constructor, through the overload equation is that
/// reading, and the load's verdicts and a client's analyses outside a run
/// (`BackendDefinition::data_heads`) take it there (`open_point::takes_overload_equations`).
/// It is listed at every such definition, whether or not any verdict of the load in fact rests on
/// it: telling those apart would take a second full critical-pair check without the reading at
/// every load. An over-listed decided reading is sound; it says the answers hold under it. A run's
/// own scope asks the reading at each lift and lowering as at any other point, so a strict run
/// stops there and a default run records it there too. This is interim (orchestrator ruling a8,
/// 2026-11-28); ticket krust-load-claims-carry-readings replaces it with readings carried by
/// each load claim and asked again in the run's scope.
///
/// And `kk:t409-priority-not-numeral#as-integer` (`open_point::PRIORITY_AS_INTEGER`, a pick of
/// the policy of `priority-not-a-numeral`) where the load read some axiom's priority, a sign
/// and digits naming a non-negative integer, by that pick beside another axiom of its group, whose
/// order against it the number decides (`rule_order::order_rests_on_as_integer`): the theory's
/// rule order, and the load's verdicts over it (a `next` axiom's competitors), are that
/// reading's. An axiom so read alone in its group is ordered against nothing, so nothing rests
/// on its number. This is as coarse as the overload reading's record, for the load's own work;
/// a run's steps ask the reading where their order rests on it (`rule_order`), so a strict run
/// stops there and a default run records it there too. The load's own verdicts over the order
/// (a `next` axiom's competitors, an `owise` premise's discharge) are asked of no step, so a
/// strict run over a definition that records it stops before its first step
/// (`open_point::unread_load_verdict_reading`), as coarse as the record (ticket
/// krust-priority-as-integer-load-precision: a default run may record, and a strict run stop at,
/// a reading none of the verdicts its work meets rested on).
fn load_readings(
    value_productions: &BTreeSet<Name>,
    totals: &BTreeSet<Name>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    overloads: &OverloadGraph,
    axioms: &[ClassifiedAxiom],
) -> Vec<crate::open_point::ParameterReading> {
    let owes_definedness = |name: &Name| {
        symbols.get(name).is_some_and(|symbol| {
            symbol.attributes.owes_definedness()
                && !symbol.attributes.one_value_rests_on_functional_axiom()
        })
    };
    let mut readings = Vec::new();
    if value_productions.iter().any(owes_definedness) {
        readings.push(crate::open_point::ANYWHERE_PRODUCTION_IS_VALUE);
    }
    if totals.iter().any(owes_definedness) {
        readings.push(crate::open_point::TOTAL_ALONE_STATES_NOTHING);
    }
    let covered_constructor_overload = overloads.greater_than.iter().any(|(greater, lessers)| {
        symbols.get(greater).is_some_and(|greater| {
            lessers
                .iter()
                .filter_map(|lesser| symbols.get(lesser))
                .any(|lesser| {
                    crate::open_point::covered_overload_point(greater, lesser)
                        == Some(crate::open_point::OpenPoint::OVERLOAD_COVERED_ARGUMENTS)
                })
        })
    });
    // TODO(OVLREC-4924 a): a default run lists this reading before its first step
    // (`open_point::take_load_readings`), so a run that takes no step through an overload
    // equation at covered arguments still records it (native control
    // c4924-ovlctrl-member-unwritten-cycle-conditioned, whose answer rests on kk:t407 at uncovered
    // arguments only, and whose overload equation is written). Recording it only where a run's
    // work rests on it is ticket krust-load-claims-carry-readings.
    if covered_constructor_overload {
        readings.push(crate::open_point::OVERLOAD_COVERED_EQUAL);
    }
    if crate::rule_order::order_rests_on_as_integer(axioms) {
        readings.push(crate::open_point::PRIORITY_AS_INTEGER);
    }
    readings.sort();
    readings
}

/// Add to `heads` the symbol `pattern`, an axiom's pattern that is no claim, gives values to:
/// kk:t493's and kk:t396's one syntactic test of a sentence that equates the symbol's terms
/// (ruling a8, 2026-11-29; `term::SymbolAttributes::one_way_rests_on_injective_attribute` and
/// `term::SymbolAttributes::constructor_equated`). The axiom's body, read through the premise of
/// an `\implies` and as the left operand of an `\and` (the spellings of an equation under its
/// requires clause and beside its ensures clause), is `\equals(A, B)` with `A` an application:
/// `A`'s symbol is the one marked. Equality is symmetric in matching logic, so the side is the
/// text's convention: its equations put the term they give a value to on the left. A prefix of
/// `\forall` binders at the top of the body is read through first (ruling a8, 2026-11-29): an
/// axiom holds at every valuation of its free variables, so `∀X. f(X) = t` states what
/// `f(X) = t` states. Only that prefix is read through; a `\forall` below any other connective
/// is not.
///
/// Nothing else marks. An `\equals` under `\or`, `\exists` or `\not` is no equation the theory
/// states of the symbol's terms (the functional sentence `∃y. f(x̄) = y` among them), a rewrite
/// axiom gives no value, and the caller passes no simplification: a simplification is a lemma
/// outside the main semantics (user_manual.md:1388), so it narrows nothing (else the prelude's
/// `kseq(project:KItem(X), dotk) = X` would take `kseq`'s no confusion away). Nor does the unit
/// law a convention adds at a symbol with `unit{}()`: it is no written axiom, and its symbol is
/// marked from its declaration (`term::SymbolAttributes::unit_law`, ruling a8 2026-12-01),
/// which the default of kk:t396 reads as this mark is read. A symbol with an
/// algebraic attribute is left out of both rows' one way where those are read.
fn equation_left_heads(pattern: &kore::Pattern, heads: &mut BTreeSet<Name>) {
    if let Some((
        kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. },
        _,
    )) = stated_equation(pattern)
    {
        heads.insert(Name::from(symbol.name.as_str()));
    }
}

/// Add to `heads` the symbol at the top of the other side of an equation of `pattern` (read as
/// [`equation_left_heads`] reads it) whose left side is a variable: `X = c(...)`. kk:t396-ctor-
/// attribute-alone (4), "the test is pairwise": a variable side ranges over every term of its
/// sort, so such a sentence speaks of `c` against every constructor of the sort, `c` itself
/// included, and the readings of the row part there; it does not make `c` head the sentence's
/// left side, so the default `constructors-unless-equated` keeps `c`'s no confusion (ruling a8,
/// 2026-12-01). An equation whose left side is an application marks its head by
/// [`equation_left_heads`] instead, whatever its right side.
fn variable_side_heads(pattern: &kore::Pattern, heads: &mut BTreeSet<Name>) {
    if let Some((
        kore::Pattern::Variable(_),
        kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. },
    )) = stated_equation(pattern)
    {
        heads.insert(Name::from(symbol.name.as_str()));
    }
}

/// Add to `heads` the symbol at the top of each side of an equality its `ensures` states, at an
/// equation of `pattern` (read as [`equation_left_heads`] reads it): the `\equals` atoms, read
/// through `\and`, of the operands after the first of the `\and` that is the equation's right
/// side (kompile's spelling, `L = \and(R, E)`) or that holds the equation as its left operand
/// (`\and(L = R, E)`). Such an equation states that the application `L` denotes `R` where `E`
/// holds and nothing elsewhere, so where `L` has a value, by a `total{}()` or one-value sentence,
/// the sentences together state `E`: `\equals(g1(), d())` beside `d() = g2()` states `g1()` and
/// `g2()` one element. The theory's own sentences then stand against the no confusion of a
/// constructor at a side of `E`, and kk:t396-ctor-attribute-alone's readings part there as at a
/// variable side ((4), "the test is pairwise"): under `stated-laws-only` the sentences hold (a
/// model may make the two terms one element), while `constructors-unless-equated`, at a
/// constructor that heads no equation's left side, keeps its no confusion. So the side's
/// constructor is marked as a variable side's is ([`variable_side_heads`],
/// `SymbolAttributes::equated_with_variable`): its injectivity and its distinctness from its
/// sort's other constructors are no reading-free fact, and a step resting on them asks the row.
/// Each side is marked, whatever the other: a function's term ranges, as a variable does, over
/// values the attribute's syntactic test does not see, and a constructor's term on the other
/// side is the pair the sentence speaks of. An `\equals` under `\or`, `\exists` or `\not`
/// states no equality and marks nothing.
fn ensures_side_heads(pattern: &kore::Pattern, heads: &mut BTreeSet<Name>) {
    fn equalities<'p>(condition: &'p kore::Pattern, sides: &mut Vec<&'p kore::Pattern>) {
        match condition {
            kore::Pattern::And { arguments, .. } => {
                for argument in arguments {
                    equalities(argument, sides);
                }
            }
            kore::Pattern::Equals { left, right, .. } => {
                sides.push(left.as_ref());
                sides.push(right.as_ref());
            }
            _ => {}
        }
    }
    let mut body = pattern;
    while let kore::Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    if let kore::Pattern::Implies { right, .. } = body {
        body = right.as_ref();
    }
    let mut sides = Vec::new();
    if let kore::Pattern::And { arguments, .. } = body {
        let Some((first, conditions)) = arguments.split_first() else {
            return;
        };
        for condition in conditions {
            equalities(condition, &mut sides);
        }
        body = first;
    }
    let kore::Pattern::Equals { right, .. } = body else {
        return;
    };
    if let kore::Pattern::And { arguments, .. } = right.as_ref() {
        for condition in arguments.iter().skip(1) {
            equalities(condition, &mut sides);
        }
    }
    for side in sides {
        if let kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. } = side
        {
            heads.insert(Name::from(symbol.name.as_str()));
        }
    }
}

/// Add to `unclean` the overload families (by [`OverloadGraph::family_index`]) the axiom
/// `pattern` with `attributes` keeps from being clean (`SymbolAttributes::overload_family_clean`).
///
/// A family is clean where the overload equations alone relate its members' terms to other
/// terms: every reading of kk:t407-overload-uncovered speaks of the terms those equations
/// relate (krs/semantics/kore/texts/t407-overload-uncovered/entry.toml), and `overload-equal`'s
/// distinctness, or a written decomposition's arguments, hold of the family only where no other
/// sentence equates a member's term with another term (k-rust-a8's criterion of 2026-12-04,
/// OVLCLEAN). The caller passes only the theory's no-claim axioms that are not read as stated
/// facts (a one-value, apart, or one-way sentence states no positive equality between two
/// terms) and not simplifications (claims, which restrict no model). Of those, this one leaves
/// out the family's own overload axioms (`symbol-overload{}()`, `overload{}()`), the relations of
/// states that assert nothing of terms ([`states_relation_inert`]: a rewrite or next claim whose
/// next state is nonempty at every valuation; any other is read, a8's ruling 2 of 2026-12-04,
/// OVLTOP-4b), and kompile's no-junk axioms, by
/// their exact listing form ([`crate::rule::no_junk_listing`]; KCore's ruling Q-O6 (4) of
/// 2026-12-04, OVLTOP-4), whatever their attributes (kk:t396-ctor-attribute-alone (3):
/// attributes do not change what a sentence states; k-rust-a8's ruling (a) of 2026-12-05,
/// NOJUNKFORM-2, the shape condition kept), which state that a sort's
/// elements are among its generators' terms, never that two are equal. Kompile's no-confusion
/// axioms are read as stated facts and do not reach here; any other `constructor{}()` axiom is
/// read as every sentence is.
///
/// A no-junk states no equality only where its generators are complete (KCore's ruling,
/// 2026-12-04, OVLCLEAN-5): every term of the sort is then one of its alternatives' already.
/// Where a generator is left out, a member or a symbol whose terms may be members' terms, the
/// sentence equates each of its terms with a listed generator's: the caller reads that
/// (`incomplete_no_junk`) and makes unclean every family with a member at the sort or below.
///
/// Any other axiom that holds an `\equals` or an `\in`, or asserts an equality or a sharing
/// without one (a `\ceil` of an `\and`, a `\floor`, a claim that is no predicate;
/// [`asserted_pairs`], KCore's ruling Q-O6), can state a positive equality or membership
/// between terms. It makes unclean the family of every member it applies where the
/// application can be a side of what the axiom claims. And each side of every equality or
/// membership it asserts ([`asserted_pairs`]: its stated equation, and every nested one but the
/// requires clause and the one-value form `\exists V. V = t`), kompile's ensures conjunct
/// `\and(R, \top)` read as `R`, makes unclean the family of every member whose result sort is at
/// the side's sort or below it (`members_below`, [`side_ranging_sort`]; KCore's ruling Q-O1..3 of
/// 2026-12-04, OVLTOP-2): such a side may hold each such member's terms, a bare variable, a side
/// that denotes the whole sort, `\top{S}()`, and an application of any head alike. The side is
/// read per position ([`side_positions_sorts`], TOPSIDEFIX-2, OVLTOP-3): each of its subterms
/// and variables counts at its own sort, so a side whose top sort no member reaches still counts
/// for the members at its arguments' sorts.
///
/// A use equation (below) is the one exemption beside sorts: its left side, its own head's
/// application, and its right side proper where that is an application, give the head a value
/// and state nothing of other terms (KCore's item-5 rule, conditions (i), (ii), (a), (b) in
/// [`right_side_use_heads`], (c) here).
///
/// Two places claim nothing of a member's term, and an application there is not counted
/// ([`claimed_applications`]): the premise of an `\implies` on the axiom's spine (the argument
/// memberships and requires clause of kompile's equation), only where `premise_exempt` holds of
/// its claim (KCore's rule of 2026-12-05, OVLTOP-4d: a model can make the claim true wherever
/// the premise holds, so it conditions the claim and asserts nothing; `Some` with the readings
/// that rests on, carried into `clean_rests` for the families only that premise would make
/// unclean), except a membership `X \in P` where the claim reaches `X`, which there claims of
/// `P`'s term;
/// and the arguments of a symbol `opaque` holds of, one injective in no reading: neither a
/// constructor, an injection or a member, nor declaring `injective{}()` (a declared function,
/// an anywhere production without it), nor stated one way by a written sentence (form F3). `f(g(Y)) = t` gives `f` a value at `g(Y)`; where `f` is
/// injective in no reading, no equation of `f`'s terms, nor two of them together, equates its
/// arguments with anything (equalities pass up a congruence, never down; two equations of `f`
/// at one argument equate their sides, which are read). Below a symbol that may be injective a
/// member is counted: `top(g(Y)) = top(c())` equates `g(Y)` with `c()` through `top`'s no
/// confusion.
///
/// A left inverse (`inverse`, [`left_inverse_equation`]; KCore's ruling OVLCLEAN-4) counts
/// neither side of its equation: its right side ranges over the members' terms, but the sentence
/// only gives its head a value at each argument, the one the argument determines, and states no
/// equality of two members' terms. Nor does its exact domain count any pair it asserts
/// ([`LeftInverse::exact_domain`]): `\ceil(f(I)) = \exists K. I = P` holds with the inverse
/// defined on the image and nowhere else in every model of the other sentences, whose members'
/// terms stay as they are. Its `K` is reached below `P`'s injective symbols, but bound by the
/// `\exists`, so no forcing at every `K` ([`side_positions_sorts`]) arises.
///
/// An equation of a head `uses` holds ([`right_side_use_heads`]) gives that head values and
/// claims nothing of its right side proper, which is not read (KCore's ruling of 2026-12-04,
/// OVLCLEAN-7). Every other sentence that applies such a head, anywhere in what it claims, below
/// opaque symbols too (an opaque `h(X) = go(X)` passes its argument on), reaches the families
/// the head's right sides reach, and makes them unclean: `f() = d()`, `f() = c()` relate `d()`'s
/// value, a member's term, to `c()`. So does a use equation that applies its own head again
/// beside its left side's root.
#[allow(clippy::too_many_arguments)]
fn overload_unclean_by(
    pattern: &kore::Pattern,
    attributes: &kore::Attributes,
    member_family: &dyn Fn(&str) -> Option<u32>,
    opaque: &dyn Fn(&str) -> bool,
    stops: &dyn Fn(&str) -> bool,
    members_below: &dyn Fn(SideSort<'_>) -> Vec<u32>,
    inert: Inertness<'_>,
    inverse: InverseRole,
    uses: &BTreeMap<Name, BTreeSet<u32>>,
    premise_exempt: &dyn Fn(&kore::Pattern) -> Option<WrittenSelectedCount>,
    unclean: &mut BTreeSet<u32>,
    clean_rests: &mut BTreeMap<u32, WrittenSelectedCount>,
) {
    if attributes.has(KoreAttribute::SymbolOverload)
        || attributes.has(KoreAttribute::Overload)
        || crate::rule::no_junk_listing(pattern, attributes).is_some()
    {
        return;
    }
    let mut body = pattern;
    while let kore::Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    // A relation of states asserts nothing only where its next state is nonempty at every
    // valuation (a8's ruling 2 of 2026-12-04, OVLTOP-4b), and under the conditions of
    // [`states_relation_inert`] (a8's item 1 of 2026-12-05); any other is read below.
    if relates_states(body) && states_relation_inert(body, inert) {
        return;
    }
    // A premise is exempt where `premise_exempt` holds of its claim, perhaps resting on readings
    // of the claim's one value: those exemptions are taken, and the families only the
    // premises they exempt would make unclean are clean on those readings (a8's ruling (ii) of
    // 2026-12-05, OVLTOP-4d), recorded in `clean_rests`.
    let rests = std::cell::Cell::new(WrittenSelectedCount::default());
    let exempt = |claim: &kore::Pattern| {
        premise_exempt(claim)
            .inspect(|found| rests.set(rests.get().or(*found)))
            .is_some()
    };
    let mut counted = BTreeSet::new();
    let read = |premises: Premises<'_>, counted: &mut BTreeSet<u32>| {
        overload_unclean_in(
            pattern,
            body,
            member_family,
            opaque,
            stops,
            members_below,
            inert,
            inverse,
            uses,
            premises,
            counted,
        );
    };
    read(Premises::ReadUnlessExempt(&exempt), &mut counted);
    let rests = rests.get();
    if rests != WrittenSelectedCount::default() {
        let firm =
            |claim: &kore::Pattern| premise_exempt(claim) == Some(WrittenSelectedCount::default());
        let mut without = BTreeSet::new();
        read(Premises::ReadUnlessExempt(&firm), &mut without);
        for family in without.difference(&counted) {
            let entry = clean_rests.entry(*family).or_default();
            *entry = entry.or(rests);
        }
    }
    unclean.extend(counted);
}

/// [`overload_unclean_by`]'s count of the families `pattern`, whose body below its `\forall`
/// prefix is `body`, keeps from being clean, each premise on the spine read as `premises` says.
#[allow(clippy::too_many_arguments)]
fn overload_unclean_in(
    pattern: &kore::Pattern,
    body: &kore::Pattern,
    member_family: &dyn Fn(&str) -> Option<u32>,
    opaque: &dyn Fn(&str) -> bool,
    stops: &dyn Fn(&str) -> bool,
    members_below: &dyn Fn(SideSort<'_>) -> Vec<u32>,
    inert: Inertness<'_>,
    inverse: InverseRole,
    uses: &BTreeMap<Name, BTreeSet<u32>>,
    premises: Premises<'_>,
    unclean: &mut BTreeSet<u32>,
) {
    let mut states_equality = false;
    k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
        states_equality |= matches!(
            node,
            kore::Pattern::Equals { .. } | kore::Pattern::In { .. }
        );
    });
    // The forms that assert an equality or a sharing without `\equals` (KCore's ruling Q-O6).
    asserted_pairs(body, inert, premises, &mut |_, _, _| states_equality = true);
    if !states_equality {
        return;
    }
    let own_head = match stated_equation(pattern) {
        Some((kore::Pattern::Application { symbol, .. }, _))
            if uses.contains_key(&Name::from(symbol.name.as_str())) =>
        {
            Some(symbol.name.as_str())
        }
        _ => None,
    };
    let skip_right = own_head.is_some();
    claimed_applications(body, opaque, skip_right, premises, &mut |symbol| {
        unclean.extend(member_family(symbol));
    });
    let mut own_roots = 0usize;
    claimed_applications(body, &|_| false, skip_right, premises, &mut |symbol| {
        if Some(symbol) == own_head {
            own_roots += 1;
            if own_roots == 1 {
                return;
            }
        }
        if let Some(families) = uses.get(&Name::from(symbol)) {
            unclean.extend(families.iter().copied());
        }
    });
    asserted_pairs(body, inert, premises, &mut |left, right, stated| {
        match inverse {
            InverseRole::Equation if stated => return,
            InverseRole::ExactDomain => return,
            _ => {}
        }
        let right = match right {
            Paired::Pattern(right) => right,
            // `t = \top` (Q-O6 (2), (3)): `\top` counts at `t`'s sort, a whole-sort side, and
            // `t` at each of its positions, `t` itself among them at that sort; unless `t` is a
            // predicate, the whole carrier or empty, beside the predicate `\top`. `t` is read
            // whole, an `\and` too: `\and(a, b) = \top` makes each operand `\top`.
            Paired::Top => {
                if !predicate_shaped(left) {
                    side_positions_sorts(left, stops, &mut |_, sort| {
                        unclean.extend(members_below(sort));
                    });
                }
                return;
            }
        };
        for (side, other) in [(left, right), (right, left)] {
            // A side that is an `\and` denotes what all its operands share, so `k() = \and(t1,
            // t2)` equates `k()` with each `ti` (a8's ruling 1 of 2026-12-04, OVLTOP-4b): every
            // operand that is no predicate is a side, nested `\and`s read through. A predicate
            // operand (kompile's ensures conjunct `\top`, or a clause) is no term beside `k()`;
            // the equalities it asserts inside are pairs of their own ([`asserted_pairs`]). With
            // no operand but predicates, the side is read whole.
            let mut operands = Vec::new();
            flatten_and(side, &mut operands);
            operands.retain(|operand| !predicate_shaped(operand));
            if operands.is_empty() {
                operands.push(side);
            }
            // The use equation's right side proper ([`right_side_use_heads`]) is its first
            // operand alone; any other operand is counted.
            let proper = match side {
                kore::Pattern::And { arguments, .. } => arguments.first().unwrap_or(side),
                _ => side,
            };
            for operand in operands {
                if stated
                    && own_head.is_some()
                    && std::ptr::eq(operand, proper)
                    && matches!(
                        operand,
                        kore::Pattern::Application { .. }
                            | kore::Pattern::AssociativeApplication { .. }
                    )
                {
                    continue;
                }
                if side_ranging_sort(operand, other).is_some() {
                    side_positions_sorts(operand, stops, &mut |_, sort| {
                        unclean.extend(members_below(sort));
                    });
                }
            }
        }
    });
}

/// A sentence's part in a left inverse [`overload_unclean_by`] exempts (KCore's ruling
/// OVLCLEAN-4).
#[derive(Clone, Copy)]
enum InverseRole {
    /// No part.
    None,
    /// The left inverse's equation ([`left_inverse_equation`]): its stated pair is not counted.
    Equation,
    /// Its exact domain ([`LeftInverse::exact_domain`]): no pair it asserts is counted.
    ExactDomain,
}

/// Visit the sort of every position of `side`, a side [`overload_unclean_by`] counts, itself
/// included ([`position_sort`]; KCore's ruling TOPSIDEFIX-2 of 2026-12-04, OVLTOP-3). A side is
/// read per position, not at its top sort alone: `h() = c2(Y)`, with `Y` universal at `Exp` and
/// `c2` injective into a sort no member reaches, holds at every `Y` only where all of `Exp`'s
/// elements are one, `c2(Y1) = h() = c2(Y2)` giving `Y1 = Y2`, which equates every two members'
/// terms at `Exp` while the top sort names none. So each variable, domain value, application or
/// connective inside the side counts at its own sort, a sort variable at every member's.
///
/// Not entered: the operands of a nested `\equals` or `\in`, which [`asserted_pairs`] reads as a
/// pair of its own (its one-value form exempt there), and the arguments of a symbol `stops`
/// holds of ([`carrying_candidates`]). The forcing above runs down through `c2`'s injectivity:
/// `c2(Y1) = c2(Y2)` gives `Y1 = Y2`. Below a function `f` whose values carry no equality down,
/// `f(Y1) = f(Y2)` states only that `f` takes one value at `Y1` and `Y2`, equating no two of its
/// arguments; the application `f(Y)` itself counts at its own sort. Each position is visited
/// with its pattern.
fn side_positions_sorts<'p>(
    side: &'p kore::Pattern,
    stops: &dyn Fn(&str) -> bool,
    visit: &mut dyn FnMut(&'p kore::Pattern, SideSort<'p>),
) {
    let mut work = vec![side];
    while let Some(node) = work.pop() {
        if let Some(sort) = position_sort(node) {
            visit(node, sort);
        }
        let enters = match node {
            kore::Pattern::Equals { .. } | kore::Pattern::In { .. } => false,
            kore::Pattern::Application { symbol, .. }
            | kore::Pattern::AssociativeApplication { symbol, .. } => !stops(&symbol.name),
            _ => true,
        };
        if enters {
            work.extend(k_rust_kore::kore::walk::children(node));
        }
    }
}

/// The `candidate`s at whose arguments [`side_positions_sorts`] does not stop, their values
/// carrying an equality down (KCore's ruling Q-O8 of 2026-12-04, OVLTOP-3b). The walk stops at
/// a `candidate`'s arguments, a symbol injective in no reading and with no hook (a hook's
/// semantics may be injective), except where it is in the returned set.
///
/// The stop is sound only where `f(Y1) = f(Y2)` states nothing of `Y1` and `Y2`. That is a fact
/// of `f`'s values, not of `f`'s attributes: with `f(X) = c2(X)`, `c2` injective, `f(Y1) =
/// f(Y2)` gives `c2(Y1) = c2(Y2)` and `Y1 = Y2`, so `kb() = f(Y)` at every `Y` makes `Y`'s sort
/// one element; `h(W) = W` below `kb() = h(c2(Y))` the same, though `W`'s sort reaches no
/// member. So each sentence's asserted pairs ([`asserted_pairs`]) with an application of `f`
/// at a side (past kompile's ensures conjunct) give `f` the other side as a value, and `f`
/// stops only where no such value has a position the walk, stopping at the symbols already
/// found, reaches that is a variable (of any sort: the value then varies with what the variable
/// ranges over, `f`'s argument among it) or that `counted` holds of (a sort some member's terms
/// are at). `f` with no such sentence stops, and so does `f(X) = c3()`.
///
/// The stopping set grows from empty, so a symbol whose condition rests on its own, through a
/// cycle, does not stop. A stated equation `g(X) = f(X)` whose two sides' roots are candidates
/// gives `g` the value `f(X)` alone: reading it both ways would hold each of `g` and `f` on the
/// other, so neither would stop beside `f(X) = c3()`. Instead `f` is struck, not stopping, where
/// `g` does not stop (`f` then takes `g`'s values at every argument: `g(W) = f(W)` and `g(W) =
/// W` make `f` the identity), and the set is grown again until nothing more is struck.
fn carrying_candidates(
    sentences: &[(&kore::Pattern, &kore::Attributes)],
    candidate: &dyn Fn(&str) -> bool,
    counted: &dyn Fn(SideSort<'_>) -> bool,
    inert: Inertness<'_>,
) -> BTreeSet<Name> {
    // The candidate at the root of `side` (past kompile's ensures conjunct), with the root's
    // address, recorded in `read` as an occurrence read as a value.
    fn root_of(
        side: &kore::Pattern,
        candidate: &dyn Fn(&str) -> bool,
        read: &mut BTreeSet<usize>,
    ) -> Option<Name> {
        let side = match side {
            kore::Pattern::And { arguments, .. } => arguments.first().unwrap_or(side),
            _ => side,
        };
        match side {
            kore::Pattern::Application { symbol, .. }
            | kore::Pattern::AssociativeApplication { symbol, .. }
                if candidate(&symbol.name) =>
            {
                read.insert(std::ptr::from_ref(side) as usize);
                Some(Name::from(symbol.name.as_str()))
            }
            _ => None,
        }
    }
    // KCore's ruling Q-O11 (OVLTOP-4): the sentences giving a candidate's values are every
    // sentence in which it occurs, on either side, in any form. An occurrence read here as a
    // value is one at the root of an asserted pair's side; one at the operand of its own
    // one-value sentence `\exists V. V = f(X̄)` states one value and is passed. Any other
    // occurrence (below another symbol, in a premise, in a sentence of no pair) is not read,
    // and the candidate is struck from the start: it does not stop (conservative).
    let mut struck = BTreeSet::<Name>::new();
    // Each value is a side, or with `true` `\top` at that side's sort (KCore's ruling Q-O6:
    // `\floor(f(X))`, or an axiom `f(X)`, gives `f` every element of its sort as its value),
    // which carries where that sort is counted, as a value at it does.
    let mut values = BTreeMap::<Name, Vec<(&kore::Pattern, bool)>>::new();
    // `(g, f)` for each stated equation `g(..) = f(..)`.
    let mut callees = Vec::<(Name, Name)>::new();
    for &(pattern, _) in sentences {
        let mut body = pattern;
        while let kore::Pattern::Forall { body: inner, .. } = body {
            body = inner;
        }
        // Rewrite and next axioms are read too (a8's ruling 2 of 2026-12-04, OVLTOP-4b): their
        // pairs as every sentence's, and an occurrence of a candidate in one at no pair's root
        // strikes it, as below. One that asserts nothing of terms ([`states_relation_inert`])
        // gives no symbol a value and is passed over, as the clean check passes it.
        if relates_states(body) && states_relation_inert(body, inert) {
            continue;
        }
        let mut read = BTreeSet::<usize>::new();
        if let kore::Pattern::Exists { variable, body, .. } = body
            && let Some(value) = one_value_operand(variable, body)
        {
            read.insert(std::ptr::from_ref(value) as usize);
        }
        asserted_pairs(
            body,
            inert,
            Premises::ExemptUnlessEmpty,
            &mut |left, right, stated| {
                let left_head = root_of(left, candidate, &mut read);
                let right = match right {
                    Paired::Pattern(right) => right,
                    Paired::Top => {
                        if let Some(head) = left_head {
                            values.entry(head).or_default().push((left, true));
                        }
                        return;
                    }
                };
                if let Some(head) = &left_head {
                    values.entry(head.clone()).or_default().push((right, false));
                }
                if let Some(head) = root_of(right, candidate, &mut read) {
                    match (&left_head, stated) {
                        (Some(caller), true) => callees.push((caller.clone(), head)),
                        _ => values.entry(head).or_default().push((left, false)),
                    }
                }
            },
        );
        k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
            if let kore::Pattern::Application { symbol, .. }
            | kore::Pattern::AssociativeApplication { symbol, .. } = node
                && candidate(&symbol.name)
                && !read.contains(&(std::ptr::from_ref(node) as usize))
            {
                struck.insert(Name::from(symbol.name.as_str()));
            }
        });
    }
    loop {
        let mut stops = BTreeSet::<Name>::new();
        loop {
            let stop = |name: &str| {
                candidate(name) && {
                    let name = Name::from(name);
                    !struck.contains(&name)
                        && (stops.contains(&name) || !values.contains_key(&name))
                }
            };
            let found = values
                .iter()
                .filter(|(name, _)| !stops.contains(*name) && !struck.contains(*name))
                .filter(|(_, others)| {
                    others.iter().all(|&(other, top)| {
                        if top {
                            return !position_sort(other).is_some_and(counted);
                        }
                        let mut carries = false;
                        side_positions_sorts(other, &stop, &mut |position, sort| {
                            carries |=
                                matches!(position, kore::Pattern::Variable(_)) || counted(sort);
                        });
                        !carries
                    })
                })
                .map(|(name, _)| name.clone())
                .collect::<Vec<_>>();
            if found.is_empty() {
                break;
            }
            stops.extend(found);
        }
        let carrying = values
            .keys()
            .filter(|name| !stops.contains(*name))
            .chain(&struck)
            .cloned()
            .collect::<BTreeSet<_>>();
        let newly = callees
            .iter()
            .filter(|(caller, callee)| carrying.contains(caller) && !carrying.contains(callee))
            .map(|(_, callee)| callee.clone())
            .collect::<Vec<_>>();
        if newly.is_empty() {
            return carrying;
        }
        struck.extend(newly);
    }
}

/// Visit the two sides of each equality or membership the axiom body `body` (its pattern below
/// the `\forall` prefix) asserts, the stated equation ([`stated_equation`]) marked `true`
/// (KCore's ruling Q-O1..3 of 2026-12-04, OVLTOP-2: every `\equals` and `\in` the theory asserts
/// is read). Along the spine [`stated_equation`] reads, the premise of an `\implies` is passed
/// over only where `premises` exempts it beside its claim ([`Premises`]): a requires clause, and
/// the arguments' memberships kompile writes there, condition a claim nothing forces false and
/// assert nothing; beside any other claim the sentence asserts the premise false wherever the
/// claim is, and the premise is read as below. Everything else is read at any depth: the conjuncts of a spine
/// `\and` but the first (kompile's ensures clause), and both sides of each `\equals` or `\in`
/// reached, under `\not` too (reading one there as asserted is over-unclean, the sound
/// direction). A nested `\equals` inside a predicate side holds wherever its context does:
/// `\ceil(go(c())) = \and(\equals(Z, done()), \top)` states `Z = done()` wherever `go(c())` has a
/// value.
///
/// The form `\exists V. V = t` ([`one_value_operand`]) is no equality of two terms: it states
/// that `t` has one value, kompile's one-value, functional and subsort sentences; only `t` is read
/// further.
///
/// Three more forms assert an equality or a sharing without `\equals` (KCore's ruling Q-O6 of
/// 2026-12-04, OVLTOP-4), each visited as a pair the caller counts by its side rules:
/// - `\ceil(\and(t1, .., tn))` asserts that the operands share an element, exactly what
///   kk:t407-overload-uncovered's apartness denies, and so does an `\and` at any depth inside a
///   `\ceil` argument or a side whose nonemptiness the sentence needs (a8's item 2 of
///   2026-12-05, OVLTOP-4c): every `\and` at any depth is read so, every two of its operands
///   that are no predicate a pair (an operand that is an `\and` read through, so each is one);
/// - `\floor(t)` asserts `t = \top`: the pair `t`/[`Paired::Top`];
/// - an axiom asserts that its pattern denotes the whole carrier, so the claim the spine reaches,
///   and each of its spine `\and`'s other conjuncts, that is no predicate ([`predicate_shaped`])
///   is the pair `t`/[`Paired::Top`]: `axiom{} p(one())`, or an `\or` of terms. An `\implies`
///   on the spine whose premise is no predicate states that the premise is a subset of the claim
///   (`\implies(c(X), d())` equates every `c(X)` with `d()`), so the whole `\implies` is such a
///   pair. A rewrite `\rewrites(φ, ψ)`, or a next claim `\implies(φ, \next(ψ))`, relates states
///   (a8's ruling 2 of 2026-12-04, OVLTOP-4b): it is no such pair only where it asserts nothing
///   of terms, its next state nonempty at every valuation, under the conditions `inert` carries
///   ([`states_relation_inert`]). Any other is such a pair, and every equality nested in it, its
///   premise's too, is read as above. Only the spine and its `\and`'s conjuncts, positive
///   positions, are asked whether they are such a relation (a8's item 1 (a), OVLTOP-4c).
fn asserted_pairs<'p>(
    body: &'p kore::Pattern,
    inert: Inertness<'_>,
    premises: Premises<'_>,
    visit: &mut dyn FnMut(&'p kore::Pattern, Paired<'p>, bool),
) {
    fn nested<'p>(
        pattern: &'p kore::Pattern,
        visit: &mut dyn FnMut(&'p kore::Pattern, Paired<'p>, bool),
    ) {
        nested_except(pattern, &BTreeSet::new(), visit);
    }
    /// [`nested`], passing over the nodes `skipped` lists by address, and all below them.
    fn nested_except<'p>(
        pattern: &'p kore::Pattern,
        skipped: &BTreeSet<usize>,
        visit: &mut dyn FnMut(&'p kore::Pattern, Paired<'p>, bool),
    ) {
        let mut work = vec![pattern];
        while let Some(node) = work.pop() {
            if skipped.contains(&(std::ptr::from_ref(node) as usize)) {
                continue;
            }
            match node {
                kore::Pattern::Exists { variable, body, .. } => {
                    if let Some(value) = one_value_operand(variable, body) {
                        work.push(value);
                        continue;
                    }
                }
                kore::Pattern::Equals { left, right, .. }
                | kore::Pattern::In { left, right, .. } => {
                    visit(left, Paired::Pattern(right), false);
                }
                // An `\and` of terms at any depth (a8's item 2 of 2026-12-05, OVLTOP-4c): where
                // the sentence needs it nonempty, its operands share an element. Below `\ceil`
                // at any depth, `\ceil(go(\and(Z, done())))` asserted at every `Z` needs
                // `\and(Z, done())` nonempty (an application over an empty argument is empty,
                // whatever its head, an opaque one too), so `Z = done()` at every `Z`; the same
                // below a side, `kb() = fo(\and(Z, done()))` with `kb()` one value. Every `\and`
                // is read so, under `\or`, `\not` or `\exists` too, where its emptiness may be
                // what the sentence states: over-unclean, the sound direction. Its predicate
                // operands (a clause, kompile's `\top` conjunct) are no term; the equalities they
                // assert are read on their own below.
                kore::Pattern::And { .. } => {
                    let mut operands = Vec::new();
                    flatten_and(node, &mut operands);
                    operands.retain(|operand| !predicate_shaped(operand));
                    for (index, one) in operands.iter().enumerate() {
                        for other in &operands[index + 1..] {
                            visit(one, Paired::Pattern(other), false);
                        }
                    }
                }
                kore::Pattern::Floor { argument, .. } => visit(argument, Paired::Top, false),
                _ => {}
            }
            work.extend(k_rust_kore::kore::walk::children(node));
        }
    }
    // A pattern the axiom asserts is the whole carrier, a pair with `\top` unless a predicate
    // or a relation of states that asserts nothing (a8's ruling 2, OVLTOP-4b).
    fn whole<'p>(
        claim: &'p kore::Pattern,
        inert: Inertness<'_>,
        visit: &mut dyn FnMut(&'p kore::Pattern, Paired<'p>, bool),
    ) {
        if !predicate_shaped(claim)
            && !(relates_states(claim) && states_relation_inert(claim, inert))
        {
            visit(claim, Paired::Top, false);
        }
    }
    let mut spine = body;
    // The variables the premises read so far bind ([`variable_bindings`]).
    let mut bound = BTreeSet::new();
    loop {
        // A relation of states on the spine (a8's ruling 2): one that asserts nothing has no
        // pair; any other is the pair with `\top`, and every equality nested in it is read, its
        // premise `φ` too, whose negation it states where the next state may be empty.
        if relates_states(spine) {
            if !states_relation_inert(spine, inert) {
                visit(spine, Paired::Top, false);
                nested(spine, visit);
            }
            return;
        }
        match spine {
            kore::Pattern::Implies { left, right, .. } => {
                if !predicate_shaped(left) {
                    whole(spine, inert, visit);
                }
                // The premise conditions the claim only where nothing forces the claim false
                // ([`Premises`]): `\implies(φ, ψ)` states `φ ⊆ ψ`, so wherever `ψ` can be empty
                // it states `\not φ` there, and the premise is read as everything off the spine
                // is: `\implies(\not(Z = c()), \bottom)` asserts `Z = c()` at every `Z`.
                if premises.read(right) {
                    let bindings = if surely_empty(right) {
                        BTreeSet::new()
                    } else {
                        variable_bindings(left, &mut bound)
                    };
                    nested_except(left, &bindings, visit);
                }
                spine = right.as_ref();
            }
            kore::Pattern::And { arguments, .. } if !arguments.is_empty() => {
                for conjunct in &arguments[1..] {
                    whole(conjunct, inert, visit);
                    nested(conjunct, visit);
                }
                spine = &arguments[0];
            }
            kore::Pattern::Equals { left, right, .. } => {
                visit(left, Paired::Pattern(right), true);
                nested(left, visit);
                nested(right, visit);
                return;
            }
            other => {
                whole(other, inert, visit);
                nested(other, visit);
                return;
            }
        }
    }
}

/// How [`asserted_pairs`] and [`claimed_applications`] read the premise `φ` of an `\implies` on
/// an axiom's spine, by its claim `ψ`. The sentence states `φ ⊆ ψ`: wherever `ψ` is empty it
/// states `\not φ`, and `φ`'s equalities are asserted there.
#[derive(Clone, Copy)]
enum Premises<'a> {
    /// Passed over unless the claim is empty at every valuation ([`surely_empty`]; a8's item 3
    /// of 2026-12-05, OVLTOP-4c): what [`carrying_candidates`] reads, where a candidate named in
    /// a premise passed over is struck, which is the conservative side there.
    ExemptUnlessEmpty,
    /// Read unless the closure holds of the claim, which it does only where a model can make the
    /// claim true wherever the premise holds, whatever the premise's terms are (KCore's rule of
    /// 2026-12-05, OVLTOP-4d, [`overload_unclean_by`]).
    ReadUnlessExempt(&'a dyn Fn(&kore::Pattern) -> bool),
}

impl Premises<'_> {
    /// Whether the premise beside `claim` is read.
    fn read(self, claim: &kore::Pattern) -> bool {
        match self {
            Self::ExemptUnlessEmpty => surely_empty(claim),
            Self::ReadUnlessExempt(exempt) => !exempt(claim),
        }
    }
}

/// Whether `pattern` is empty at every valuation in every model by its form alone (a8's item 3
/// of 2026-12-05, OVLTOP-4c): `\bottom`, `\not \top`, an `\and` with such an operand, an `\or`
/// whose every operand is one, a quantifier, `\ceil` or `\floor` over such a body, or an
/// application with such an argument (an application over an empty argument is empty, whatever
/// its head). An `\implies` whose claim is one states the negation of its premise.
fn surely_empty(pattern: &kore::Pattern) -> bool {
    match pattern {
        kore::Pattern::Bottom { .. } => true,
        kore::Pattern::Not { argument, .. } => {
            matches!(argument.as_ref(), kore::Pattern::Top { .. })
        }
        kore::Pattern::And { arguments, .. }
        | kore::Pattern::Application { arguments, .. }
        | kore::Pattern::AssociativeApplication { arguments, .. } => {
            arguments.iter().any(surely_empty)
        }
        kore::Pattern::Or { arguments, .. } => arguments.iter().all(surely_empty),
        kore::Pattern::Exists { body, .. } | kore::Pattern::Forall { body, .. } => {
            surely_empty(body)
        }
        kore::Pattern::Ceil { argument, .. } | kore::Pattern::Floor { argument, .. } => {
            surely_empty(argument)
        }
        _ => false,
    }
}

/// The operands of `pattern` read through nested `\and`s, in order: `pattern` itself where it is
/// no `\and`.
fn flatten_and<'p>(pattern: &'p kore::Pattern, output: &mut Vec<&'p kore::Pattern>) {
    if let kore::Pattern::And { arguments, .. } = pattern {
        for argument in arguments {
            flatten_and(argument, output);
        }
    } else {
        output.push(pattern);
    }
}

/// The addresses of the conjuncts of `premise` (the premise of an `\implies` on an axiom's
/// spine) that only bind a variable: a membership `V \in W` of two distinct bare element
/// variables (neither under any symbol), the first such of `V` among the premise's conjuncts
/// (a8's answer (a) of 2026-12-05, OVLTOP-4d: it holds on the diagonal under every reading of
/// kk:t407, binds `V` and asserts no pair; a symbol on either side and the membership is read
/// as a pair). Below the axiom's `\forall` prefix both are
/// universally quantified, and `V \in W` holds exactly where `V = W`, so
/// `∀V W. (V \in W ∧ R) → Q` states what `∀W. (R → Q)[W/V]` states: the membership asserts
/// nothing of its own, whatever `Q` is, and `R` and `Q` are read as they stand, a renaming of a
/// variable by another of its sort changing no pair they assert (where it makes two sides one,
/// reading them apart is over-unclean, the sound direction). A second membership of `V`, `V \in
/// W2`, is `W \in W2` after the first is taken, and is read. Kompile writes such a binding for
/// each variable argument of a function's equation (`X0 \in VarX`); read as a pair it is two
/// variables at the argument's sort, whole-sort sides.
/// `bound` holds the variables an earlier premise of the same spine bound
/// (`\implies(P1, \implies(P2, Q))` is `\implies(P1 ∧ P2, Q)`), and gains this premise's.
fn variable_bindings<'p>(
    premise: &'p kore::Pattern,
    bound: &mut BTreeSet<&'p kore::Variable>,
) -> BTreeSet<usize> {
    let mut conjuncts = Vec::new();
    flatten_and(premise, &mut conjuncts);
    let mut bindings = BTreeSet::new();
    for conjunct in conjuncts {
        if let kore::Pattern::In { left, right, .. } = conjunct
            && let (kore::Pattern::Variable(variable), kore::Pattern::Variable(value)) =
                (left.as_ref(), right.as_ref())
            && variable.kind == kore::VariableKind::Element
            && value.kind == kore::VariableKind::Element
            && variable != value
            && bound.insert(variable)
        {
            bindings.insert(std::ptr::from_ref(conjunct) as usize);
        }
    }
    bindings
}

/// The second side of a pair [`asserted_pairs`] visits.
#[derive(Clone, Copy)]
enum Paired<'p> {
    /// A pattern of the sentence.
    Pattern(&'p kore::Pattern),
    /// `\top` at the first side's sort, a side denoting the whole sort (KCore's ruling Q-O6 of
    /// 2026-12-04): `\floor(t)` and an asserted pattern `t` that is no predicate state `t = \top`.
    Top,
}

/// Whether `pattern` relates states rather than terms: a rewrite `\rewrites(φ, ψ)`, or a next
/// claim `\implies(φ, \next(ψ))` (`rule::next_axiom_sides`), whose model holds exactly where
/// every element of `φ` has a successor in `ψ`, or its claim `\next(ψ)`. None states an
/// equality of two terms.
fn relates_states(pattern: &kore::Pattern) -> bool {
    match pattern {
        kore::Pattern::Rewrites { .. } | kore::Pattern::Next { .. } => true,
        kore::Pattern::Implies { right, .. } => {
            matches!(right.as_ref(), kore::Pattern::Next { .. })
        }
        _ => false,
    }
}

/// Whether `pattern`, a relation of states ([`relates_states`]), asserts nothing of terms (a8's
/// ruling 2 of 2026-12-04, OVLTOP-4b). As a whole-carrier claim, `\rewrites(φ, ψ)` and
/// `\implies(φ, \next ψ)` state `φ ⊆ •ψ`, and `\next ψ` states that `•ψ` is everything: where `ψ`
/// may be empty, they state that `φ` is empty there (`\implies(φ, \next ⊥)` states `¬φ`), and
/// `φ` may hold `\equals`, `\in`, or terms whose emptiness rests on equalities (`\not(c())`
/// empty makes its sort one element). Where `ψ` is nonempty at every valuation in every model
/// ([`surely_nonempty`]), a transition relation that takes every element to every element
/// satisfies the sentence whatever its terms are, and no other sentence the clean check reads
/// constrains the transitions: the sentence asserts nothing. Any other relation of states is
/// counted as every sentence is.
///
/// The argument, and the three conditions it holds under (a8's item 1 of 2026-12-05,
/// OVLTOP-4c). Take any model of the theory's other sentences and replace its transition
/// relation by the all-to-all one: then `\next ψ` is the whole carrier wherever `ψ` is nonempty,
/// and every element has a successor in such a `ψ`, so the sentence holds, and no sentence that
/// speaks of terms alone changes value. So the sentence excludes no model of the terms, and no
/// equality of two terms rests on it.
/// - (a) The relation sits in a positive position of its sentence: a rewrite's right side, an
///   `\implies` conclusion, the spine of the axiom. Enlarging the transitions only enlarges
///   `\next ψ` there, which keeps the sentence true. The caller asks only on the spine and its
///   `\and`'s conjuncts ([`asserted_pairs`]), which are such positions; a relation anywhere else
///   is read as part of its sentence, never passed over.
/// - (b) No sentence of the text writes `\next` or `\rewrites` at a position that is not
///   positive (under `\not`, in an `\implies` premise or a rewrite's left side, in an `\equals`,
///   `\in` or `\iff`, under a fixpoint): such a sentence may be false of the all-to-all relation
///   (`\not(\next(done()))` is), so replacing the relation would leave the theory's models, and
///   the argument fails for the whole text ([`Inertness::negative_transition`]): every relation
///   of states is counted.
/// - (c) `ψ` is nonempty by form only through symbols whose applications have a value by a
///   written sentence or by every reading of the entries that speak of them
///   ([`Inertness::total`]); where that rests on one reading, the relation is counted.
fn states_relation_inert(pattern: &kore::Pattern, inert: Inertness<'_>) -> bool {
    if inert.negative_transition {
        return false;
    }
    let next = match pattern {
        kore::Pattern::Rewrites { right, .. } => right.as_ref(),
        kore::Pattern::Next { argument, .. } => argument.as_ref(),
        kore::Pattern::Implies { right, .. } => match right.as_ref() {
            kore::Pattern::Next { argument, .. } => argument.as_ref(),
            _ => return false,
        },
        _ => return false,
    };
    surely_nonempty(next, inert.total)
}

/// What [`states_relation_inert`] reads of the whole text (a8's item 1 of 2026-12-05,
/// OVLTOP-4c).
#[derive(Clone, Copy)]
struct Inertness<'a> {
    /// The symbols whose application over arguments with values has a value, by a written
    /// sentence or by every reading of the entries that speak of them (condition (c)).
    total: &'a dyn Fn(&str) -> bool,
    /// Some axiom of the theory writes `\next` or `\rewrites` at a position that is not positive
    /// ([`transitions_positive`]; condition (b)): no relation of states is inert.
    negative_transition: bool,
}

/// Whether every `\next` and `\rewrites` in `pattern`, an axiom's pattern, sits at a positive
/// position ([`states_relation_inert`]'s condition (b)): the axiom itself, below `\forall`,
/// `\exists`, `\and`, `\or`, an application, `\ceil` or `\floor` at a positive position, the
/// conclusion of an `\implies` there, a rewrite's right side or `\next`'s argument there. Each of
/// those is monotone in the operand, so a larger transition relation keeps a true sentence
/// true. Everything else (`\not`, an `\implies` premise, a rewrite's left side, `\equals`, `\in`,
/// `\iff`, a fixpoint, and every position below one of them) is not positive.
fn transitions_positive(pattern: &kore::Pattern) -> bool {
    let mut work = vec![(pattern, true)];
    while let Some((node, positive)) = work.pop() {
        match node {
            kore::Pattern::Rewrites { left, right, .. } => {
                if !positive {
                    return false;
                }
                work.push((left, false));
                work.push((right, true));
            }
            kore::Pattern::Next { argument, .. } => {
                if !positive {
                    return false;
                }
                work.push((argument, true));
            }
            kore::Pattern::Implies { left, right, .. } => {
                work.push((left, false));
                work.push((right, positive));
            }
            kore::Pattern::Forall { .. }
            | kore::Pattern::Exists { .. }
            | kore::Pattern::And { .. }
            | kore::Pattern::Or { .. }
            | kore::Pattern::Application { .. }
            | kore::Pattern::AssociativeApplication { .. }
            | kore::Pattern::Ceil { .. }
            | kore::Pattern::Floor { .. } => {
                work.extend(
                    k_rust_kore::kore::walk::children(node)
                        .into_iter()
                        .map(|child| (child, positive)),
                );
            }
            _ => {
                work.extend(
                    k_rust_kore::kore::walk::children(node)
                        .into_iter()
                        .map(|child| (child, false)),
                );
            }
        }
    }
    true
}

/// Whether `pattern` is nonempty at every valuation in every model, by its form alone
/// ([`states_relation_inert`]): an element variable, a domain value, `\top`, an application of a
/// symbol `total` holds of (exactly one value at every argument) over such arguments, an `\or`
/// with such an operand, an `\exists` over such a body, or an `\and` of such a pattern with
/// `\top`s (kompile's conjunct with no ensures clause). An `\and` of two terms, a predicate other
/// than `\top`, a partial function, `\bottom` or `\not` may be empty.
fn surely_nonempty(pattern: &kore::Pattern, total: &dyn Fn(&str) -> bool) -> bool {
    match pattern {
        kore::Pattern::Variable(variable) => variable.kind == kore::VariableKind::Element,
        kore::Pattern::DomainValue { .. } | kore::Pattern::Top { .. } => true,
        kore::Pattern::Application { symbol, arguments }
        | kore::Pattern::AssociativeApplication {
            symbol, arguments, ..
        } => {
            total(&symbol.name)
                && arguments
                    .iter()
                    .all(|argument| surely_nonempty(argument, total))
        }
        kore::Pattern::Or { arguments, .. } => arguments
            .iter()
            .any(|argument| surely_nonempty(argument, total)),
        kore::Pattern::Exists { body, .. } => surely_nonempty(body, total),
        kore::Pattern::And { arguments, .. } => {
            let mut operands = Vec::new();
            for argument in arguments {
                flatten_and(argument, &mut operands);
            }
            let terms = operands
                .into_iter()
                .filter(|operand| !matches!(operand, kore::Pattern::Top { .. }))
                .collect::<Vec<_>>();
            match terms.as_slice() {
                [] => true,
                [term] => surely_nonempty(term, total),
                _ => false,
            }
        }
        _ => false,
    }
}

/// The operand `t` of `\exists V. body` where `body` is `V = t` (or `t = V`) in the
/// functional-axiom form: `t` an application of a head over pairwise different element
/// variables, `V` not among them ([`asserted_pairs`]; KCore's ruling (d) of 2026-12-04,
/// OVLTOP-4b, exemption (i)). The sentence then states only that `t` has exactly one value, a
/// count, not an equality of `t` with another term (KCore's ruling Q-O1..3 of 2026-12-04: exempt
/// by form, or every member's own one-value sentence would count). Every other `\exists`-bound
/// variable counts per position as a universal one does: `\exists V. V = t1 ∧ V = t2` gives
/// `t1 = t2`, `\exists V. V = \top{S}()` states that `S` has one element, and
/// `\exists V. V = g(\and(a, b))` that `a` and `b` share an element, which reading only `t`'s
/// nested equalities would miss.
fn one_value_operand<'p>(
    variable: &kore::Variable,
    body: &'p kore::Pattern,
) -> Option<&'p kore::Pattern> {
    let kore::Pattern::Equals { left, right, .. } = body else {
        return None;
    };
    let value = match (left.as_ref(), right.as_ref()) {
        (kore::Pattern::Variable(bound), value) | (value, kore::Pattern::Variable(bound))
            if bound == variable =>
        {
            value
        }
        _ => return None,
    };
    let (kore::Pattern::Application { arguments, .. }
    | kore::Pattern::AssociativeApplication { arguments, .. }) = value
    else {
        return None;
    };
    let mut seen = Vec::<&kore::Variable>::new();
    for argument in arguments {
        let kore::Pattern::Variable(argument) = argument else {
            return None;
        };
        if argument.kind != kore::VariableKind::Element
            || argument == variable
            || seen.contains(&argument)
        {
            return None;
        }
        seen.push(argument);
    }
    Some(value)
}

/// The sort a side of an asserted equality or membership ranges at ([`side_ranging_sort`]): a
/// sort written on the pattern, or the result sort of a symbol's application, its declaration's
/// result sort at the application's sort parameters.
enum SideSort<'p> {
    Written(&'p kore::Sort),
    Applied(&'p kore::Symbol),
}

/// The sort at which `side`, a side of an equality or membership [`overload_unclean_by`] reads
/// (an operand of an `\and` side, each of which is read: a8's ruling 1, OVLTOP-4b), may hold
/// a member's term, so that the sentence may equate that term with its other side, `other`
/// (KCore's ruling Q-O1..3 of 2026-12-04, OVLTOP-2). The caller makes unclean every family with
/// a member whose result sort is at that sort or below it: where none is, sorts alone exclude
/// the members' terms from the side.
///
/// An application counts at its result sort by its head and sort, and the caller counts each of
/// its positions at its own sort too ([`side_positions_sorts`]): a constructor head no member
/// shares does not exempt it, since whether its terms share
/// elements with a member's is kk:t407-overload-uncovered's question (a member's no confusion
/// with its sort's other constructors belongs to t407, krs/semantics/kore/texts/
/// t396-ctor-attribute-alone/entry.toml). `k() = \and(go(Z), \top)` counts both sides at
/// their sorts. The one exemption beside sorts, the side of a function equation that is its own
/// head's application where the equation is a use ([`right_side_use_heads`]), is the caller's.
///
/// `None` only for a string literal (no pattern of a sort) and a predicate beside a predicate,
/// such as a `\ceil` equation's two sides: each is the whole carrier or empty at a valuation, so
/// the pair states only that the two hold together; an equality one of them asserts inside
/// (`\equals(Z, d())`) is read as its own pair ([`asserted_pairs`]).
///
/// Everything else counts at its sort (a sort variable reaching every member's): a bare variable
/// ranges over every term of its sort, a domain value is a term of its sort, and a predicate
/// beside a term, or any other shape, may hold every element of its sort. So `k() = \top{S}()`,
/// with `k()` one element, states that `S` has one element, every member's term at `S` equal to
/// it, though it names no member; `\not(\bottom)`, `\exists Z. Z`, `\or(d(), Z)`, `\not(c())` and
/// `\or(d(), \top)` hold members' terms too.
fn side_ranging_sort<'p>(side: &'p kore::Pattern, other: &kore::Pattern) -> Option<SideSort<'p>> {
    if !matches!(
        side,
        kore::Pattern::Variable(_)
            | kore::Pattern::Application { .. }
            | kore::Pattern::AssociativeApplication { .. }
    ) && predicate_shaped(side)
        && predicate_shaped(other)
    {
        return None;
    }
    position_sort(side)
}

/// The sort `position`, a subpattern of a counted side ([`side_positions_sorts`]), ranges at: a
/// variable's, a domain value's or a connective's written sort, or an application's result sort
/// by its head. `None` only for a string literal, a pattern of no sort.
fn position_sort(position: &kore::Pattern) -> Option<SideSort<'_>> {
    let sort = match position {
        kore::Pattern::Variable(variable) => &variable.sort,
        kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. } => {
            return Some(SideSort::Applied(symbol));
        }
        kore::Pattern::String(_) => return None,
        kore::Pattern::DomainValue { sort, .. }
        | kore::Pattern::Top { sort }
        | kore::Pattern::Bottom { sort }
        | kore::Pattern::And { sort, .. }
        | kore::Pattern::Or { sort, .. }
        | kore::Pattern::Not { sort, .. }
        | kore::Pattern::Next { sort, .. }
        | kore::Pattern::Implies { sort, .. }
        | kore::Pattern::Iff { sort, .. }
        | kore::Pattern::Rewrites { sort, .. }
        | kore::Pattern::Exists { sort, .. }
        | kore::Pattern::Forall { sort, .. }
        | kore::Pattern::Ceil {
            result_sort: sort, ..
        }
        | kore::Pattern::Floor {
            result_sort: sort, ..
        }
        | kore::Pattern::Equals {
            result_sort: sort, ..
        }
        | kore::Pattern::In {
            result_sort: sort, ..
        } => sort,
        kore::Pattern::Mu { variable, .. } | kore::Pattern::Nu { variable, .. } => &variable.sort,
    };
    Some(SideSort::Written(sort))
}

/// Whether `pattern` is a predicate by its shape ([`side_ranging_sort`]): `\ceil`, `\floor`,
/// `\equals`, `\in`, `\top` or `\bottom`, or a connective or quantifier every operand of which
/// is one. Each is the whole carrier of its sort or empty at every valuation.
fn predicate_shaped(pattern: &kore::Pattern) -> bool {
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match node {
            kore::Pattern::Ceil { .. }
            | kore::Pattern::Floor { .. }
            | kore::Pattern::Equals { .. }
            | kore::Pattern::In { .. }
            | kore::Pattern::Top { .. }
            | kore::Pattern::Bottom { .. } => {}
            kore::Pattern::And { arguments, .. } | kore::Pattern::Or { arguments, .. } => {
                work.extend(arguments);
            }
            kore::Pattern::Not { argument, .. } => work.push(argument),
            kore::Pattern::Implies { left, right, .. } | kore::Pattern::Iff { left, right, .. } => {
                work.push(left);
                work.push(right);
            }
            kore::Pattern::Exists { body, .. } | kore::Pattern::Forall { body, .. } => {
                work.push(body);
            }
            _ => return false,
        }
    }
    true
}

/// Whether the axiom `pattern` gives its head only a left inverse's values (KCore's ruling,
/// 2026-12-04, OVLCLEAN-4): an equation `f(X1, ..., Xn) = K` ([`stated_equation`], kompile's
/// ensures conjunct `\and(K, \top)` read as `K`) whose arguments are element variables, whose
/// right side is an element variable `K` the arguments determine through the memberships of its
/// premises, and whose head `f` is no overload member and is applied by no other sentence the
/// clean check counts but its exact domain ([`LeftInverse::exact_domain`]); the caller tests
/// that, from the returned [`LeftInverse`]. kompile's projection equation
/// `\implies(X0 \in kseq(inj{S,KItem}(K), dotk), project:S(X0) = K)` is one (for `S` `KItem`
/// kompile writes `kseq(K, dotk)`, with no injection).
///
/// Such a sentence states an equality of two members' terms only where two of its instances, or
/// an instance and one of another sentence applying `f`, agree on `f`'s arguments while their
/// right sides differ. With no other sentence applying `f`, only two instances of this one can.
/// The arguments are variables, each one element, so two instances agree on them only at equal
/// elements. A premise `Xi \in P` with `Xi` determined determines each variable of `P` reached
/// through symbols injective in every reading (`injective`): two instances at one `Xi` have `P`
/// and `P'` share that element, and an injective symbol's applications share an element only
/// where their arguments do, down to the variable, which is one element. So two instances that
/// agree on the arguments agree on `K`, and the sentence states only `f`'s value there: every
/// model of the other sentences gives `f` those values and keeps its members' terms as they are.
/// A requires clause beside the memberships only drops instances. This holds whatever `f`'s own
/// attributes are; `f` applied elsewhere, a non-variable argument, or `K` reached through a symbol
/// that may be non-injective (a function, an overload member, a constructor some equation heads)
/// is no left inverse here, and its bare variable side counts.
fn left_inverse_equation<'p>(
    pattern: &'p kore::Pattern,
    member_family: &dyn Fn(&str) -> Option<u32>,
    injective: &dyn Fn(&kore::Symbol) -> bool,
) -> Option<LeftInverse<'p>> {
    fn element(pattern: &kore::Pattern) -> Option<&kore::Variable> {
        match pattern {
            kore::Pattern::Variable(variable) if variable.kind == kore::VariableKind::Element => {
                Some(variable)
            }
            _ => None,
        }
    }
    fn determined<'p>(
        pattern: &'p kore::Pattern,
        injective: &dyn Fn(&kore::Symbol) -> bool,
        found: &mut BTreeSet<&'p kore::Variable>,
    ) {
        match pattern {
            kore::Pattern::Variable(_) => found.extend(element(pattern)),
            kore::Pattern::Application { symbol, arguments } if injective(symbol) => {
                for argument in arguments {
                    determined(argument, injective, found);
                }
            }
            _ => {}
        }
    }
    let Some((
        kore::Pattern::Application {
            symbol: head,
            arguments,
        },
        right,
    )) = stated_equation(pattern)
    else {
        return None;
    };
    if member_family(&head.name).is_some() {
        return None;
    }
    let right = match right {
        kore::Pattern::And { arguments, .. }
            if arguments.len() == 2 && matches!(arguments[1], kore::Pattern::Top { .. }) =>
        {
            &arguments[0]
        }
        other => other,
    };
    let value = element(right)?;
    let mut known = BTreeSet::new();
    for argument in arguments {
        known.insert(element(argument)?);
    }
    let mut premises = Vec::new();
    let mut body = pattern;
    while let kore::Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    loop {
        match body {
            kore::Pattern::Implies { left, right, .. } => {
                premise_memberships(left, &mut premises);
                body = right.as_ref();
            }
            kore::Pattern::And { arguments, .. } if !arguments.is_empty() => body = &arguments[0],
            _ => break,
        }
    }
    loop {
        let before = known.len();
        for (variable, pattern) in &premises {
            if known.contains(variable) {
                determined(pattern, injective, &mut known);
            }
        }
        if known.len() == before {
            break;
        }
    }
    known.contains(value).then(|| LeftInverse {
        head: head.name.as_str(),
        image: match (arguments.as_slice(), premises.as_slice()) {
            ([kore::Pattern::Variable(argument)], [(variable, image)]) if argument == *variable => {
                Some(*image)
            }
            _ => None,
        },
        value,
    })
}

/// A sentence [`left_inverse_equation`] reads as a left inverse.
struct LeftInverse<'p> {
    /// The symbol it gives values to.
    head: &'p str,
    /// Where the head is unary and the premise's one membership binds its argument: the pattern
    /// the argument is a member of, `P` in `X0 \in P`.
    image: Option<&'p kore::Pattern>,
    /// The right side's variable.
    value: &'p kore::Variable,
}

impl LeftInverse<'_> {
    /// Whether the axiom `pattern` states the inverse's exact domain: under no premise,
    /// `\ceil(f(I)) = \exists K. I = P`, with `f` the head, `I` an element variable, and `K` and
    /// `P` the inverse's value variable and image, written alike. k-rust's kompile writes it
    /// beside a projection equation (`selector-domain`). The domain is exactly the image, so the
    /// inverse defined on the image and nowhere else satisfies both sentences in every model of
    /// the others, which keeps the members' terms as they are: the two state no equality of two
    /// members' terms. A narrower domain would (with the forward equation at a member's term
    /// outside it, that term must be one in it), so any other form counts against the inverse.
    fn exact_domain(&self, pattern: &kore::Pattern) -> bool {
        let Some(image) = self.image else {
            return false;
        };
        let mut body = pattern;
        while let kore::Pattern::Forall { body: inner, .. } = body {
            body = inner;
        }
        if let kore::Pattern::Implies { left, right, .. } = body
            && matches!(left.as_ref(), kore::Pattern::Top { .. })
        {
            body = right;
        }
        let kore::Pattern::Equals { left, right, .. } = body else {
            return false;
        };
        let (
            kore::Pattern::Ceil { argument, .. },
            kore::Pattern::Exists {
                variable,
                body: domain,
                ..
            },
        ) = (left.as_ref(), right.as_ref())
        else {
            return false;
        };
        let (
            kore::Pattern::Application { symbol, arguments },
            kore::Pattern::Equals {
                left: input,
                right: member,
                ..
            },
        ) = (argument.as_ref(), domain.as_ref())
        else {
            return false;
        };
        symbol.name == self.head
            && matches!(
                arguments.as_slice(),
                [kore::Pattern::Variable(argument)]
                    if argument.kind == kore::VariableKind::Element
                        && argument != self.value
                        && matches!(input.as_ref(), kore::Pattern::Variable(input) if input == argument)
            )
            && variable.as_ref() == self.value
            && member.as_ref() == image
    }
}

/// The memberships `X \in P` of `premise`, an `\implies`'s premise read as a conjunction, whose
/// left side `X` is an element variable: each as `(X, P)`.
fn premise_memberships<'p>(
    premise: &'p kore::Pattern,
    found: &mut Vec<(&'p kore::Variable, &'p kore::Pattern)>,
) {
    match premise {
        kore::Pattern::And { arguments, .. } => {
            for argument in arguments {
                premise_memberships(argument, found);
            }
        }
        kore::Pattern::In { left, right, .. } => {
            if let kore::Pattern::Variable(variable) = left.as_ref()
                && variable.kind == kore::VariableKind::Element
            {
                found.push((variable, right));
            }
        }
        _ => {}
    }
}

/// Visit the name of every symbol `body` (an axiom's pattern below its `\forall` prefix) applies
/// where the application can be a side of what the axiom claims ([`overload_unclean_by`]): along
/// the spine [`stated_equation`] reads, the premise of an `\implies` is passed over where
/// `premises` exempts it beside its claim ([`Premises`]) and read whole elsewhere, every
/// conjunct of an `\and` but the first is read whole, and both sides of the `\equals` reached
/// are read whole; off that spine, everything is read. Reading a pattern whole visits each
/// application but descends into no argument of a symbol `opaque` holds of: one injective in
/// no reading, below which an equality of the application states none of its arguments.
///
/// A premise's membership `X \in P` ([`premise_memberships`]) is not passed over where the whole
/// read reaches `X`: `X` is one element, `P`'s, so the claim at `X` is the claim at `P`, and `P`
/// is read whole there too (and so on through the variables `P`'s own read reaches). Below a
/// symbol injective in some reading, `X0 \in p(Y) -> f(X0) = c()` is `f(p(Y)) = c()`, which with
/// `f` injective equates `p(Y)` with `c()` (and `p(1)` with `p(2)`); below an opaque one `X` is
/// never reached.
///
/// With `skip_right` the equation's right side proper, the first conjunct of an `\and` there (or
/// the whole side), is not read: a use ([`right_side_use_heads`]). Its ensures conjuncts, the
/// `\and`'s others, are read whole as before.
fn claimed_applications(
    body: &kore::Pattern,
    opaque: &dyn Fn(&str) -> bool,
    skip_right: bool,
    premises: Premises<'_>,
    visit: &mut dyn FnMut(&str),
) {
    fn whole<'p>(
        pattern: &'p kore::Pattern,
        bound: &[(&'p kore::Variable, &'p kore::Pattern)],
        read: &mut BTreeSet<&'p kore::Variable>,
        opaque: &dyn Fn(&str) -> bool,
        visit: &mut dyn FnMut(&str),
    ) {
        let mut work = vec![pattern];
        while let Some(node) = work.pop() {
            match node {
                kore::Pattern::Application { symbol, .. }
                | kore::Pattern::AssociativeApplication { symbol, .. } => {
                    visit(symbol.name.as_str());
                    if opaque(symbol.name.as_str()) {
                        continue;
                    }
                }
                kore::Pattern::Variable(variable) if read.insert(variable) => {
                    work.extend(
                        bound
                            .iter()
                            .filter(|(member, _)| *member == variable)
                            .map(|(_, membership)| *membership),
                    );
                }
                _ => {}
            }
            work.extend(k_rust_kore::kore::walk::children(node));
        }
    }
    let mut bound = Vec::new();
    let mut spine = body;
    loop {
        match spine {
            kore::Pattern::Implies { left, right, .. } => {
                premise_memberships(left, &mut bound);
                spine = right.as_ref();
            }
            kore::Pattern::And { arguments, .. } if !arguments.is_empty() => {
                spine = &arguments[0];
            }
            _ => break,
        }
    }
    let mut read = BTreeSet::new();
    let mut body = body;
    loop {
        match body {
            // A premise `premises` does not exempt beside its claim is asserted false wherever
            // the claim is empty, and read whole ([`Premises`], [`asserted_pairs`]).
            kore::Pattern::Implies { left, right, .. } => {
                if premises.read(right) {
                    whole(left, &bound, &mut read, opaque, visit);
                }
                body = right.as_ref();
            }
            kore::Pattern::And { arguments, .. } if !arguments.is_empty() => {
                for conjunct in &arguments[1..] {
                    whole(conjunct, &bound, &mut read, opaque, visit);
                }
                body = &arguments[0];
            }
            kore::Pattern::Equals { left, right, .. } => {
                if !skip_right {
                    whole(right, &bound, &mut read, opaque, visit);
                } else if let kore::Pattern::And { arguments, .. } = right.as_ref() {
                    for conjunct in arguments.iter().skip(1) {
                        whole(conjunct, &bound, &mut read, opaque, visit);
                    }
                }
                whole(left, &bound, &mut read, opaque, visit);
                return;
            }
            other => {
                whole(other, &bound, &mut read, opaque, visit);
                return;
            }
        }
    }
}

/// The heads whose equations' right sides are uses, not claims (KCore's ruling of 2026-12-04,
/// OVLCLEAN-7), each with the overload families its right sides reach, directly or through
/// other such heads, transitively. A right side proper (its ensures conjuncts read as before)
/// states no equality of two members' terms where every model of the other sentences can give
/// its head the values the equations give, keeping the members' terms as they are: where the
/// head's equations give it at most one value at each argument and nothing else gives it any.
/// That holds of a head `h` where all of:
/// - `eligible` holds of `h`: a declared function injective in no reading, so no equation of its
///   terms equates its arguments, with no hook (a hook's value is one more equation of `h`,
///   overlapping every written one), no algebraic or unit law (a convention's equations of `h`),
///   and no equation of `h` carrying `anywhere{}()`;
/// - every two of its equations clash at some argument: their arguments there are apart in
///   every model, so no argument is an instance of both. Only written apartness counts here
///   (`written_apart`, form F2), through symbols injective in every reading (`injective`): a
///   clash that rests on a reading (kk:t396's constructors-unless-equated, kk:t407's
///   overload-equal) leaves the right sides claims, which is sound and imprecise. A requires
///   clause, an `[owise]` negation among them, is no clash;
/// - each equation's own instances equate no two terms: its arguments (a variable that one
///   premise membership `X \in P` binds read as `P`, as kompile writes the left side) are
///   constructor patterns, variables, domain values and applications of symbols `injective`
///   holds of, so two instances at one argument agree on the patterns' variables; and every
///   variable of its right side proper is one of them. `d(f(X)) = p(X)` with `f` a function, or
///   `d() = p(X)` with `X` free, stays a claim (kk:t407-overload-uncovered's self-injectivity).
///   A right side proper with no variable is one term, the same at every instance, so two
///   instances at one argument agree whatever the arguments: `fi(X0) = c()` under the premise
///   `X0 \in p(Y)`, `p` a member and so no constructor pattern, gives `fi` the value `c()` at
///   each element of `p`'s image and equates no two terms (OVLCLEAN-7 (b) by its purpose: any
///   model of the other sentences extends by that value).
///
/// The closure, (c) of the ruling, is the caller's: where a sentence that is no use reaches such
/// a head, every family the head's right sides reach is read as that sentence reaches it
/// ([`overload_unclean_by`]): `f() = d()`, `f() = c()` with `d() = p(one())` equates `p(one())`
/// with `c()` through `d`.
///
/// Beside these, [`UseHeads::ranked`] lists the heads that pass the same test where two
/// equations of different numbers count as separated too (KCore's binding whitelist (d),
/// 2026-12-05, OVLTOP-4d): what [`premise_exempt_heads`]' condition (1) reads. The priority
/// restriction of equations (kk:t12-eq-priority-owise [ruling.kore]) enters each equation axiom
/// of a number `p` into the theory under the premise `P ∧ ¬A_p`, `A_p` the disjunction of the
/// premises and argument matches of its siblings of smaller numbers, so two equation axioms of
/// different numbers never both apply at one argument: the larger's restricted premise fails
/// wherever the smaller applies. Its key is the written form, so an equation is ranked only where
/// its pattern below the `\forall` prefix is an equation axiom of its head as the convention
/// keys it (`\implies(P, \equals(f(T̄), Q))`, the application of `f` the first operand) and its
/// marks state one number, no reading choosing it (no two numbers, kk:t410 or kk:t425; no
/// `as-integer` pick, kk:t409; not `non-executable{}()`, kk:t214-eq-nonexec-owise's open point).
/// Equations of one number are separated only where they clash, as above: a requires clause
/// whose premises are disjoint is not decided here, which is sound and imprecise.
fn right_side_use_heads(
    sentences: &[(&kore::Pattern, &kore::Attributes)],
    eligible: &dyn Fn(&str) -> bool,
    injective: &dyn Fn(&kore::Symbol) -> bool,
    written_apart: &dyn Fn(&str, &str) -> bool,
    member_family: &dyn Fn(&str) -> Option<u32>,
) -> UseHeads {
    /// An equation of an eligible head: its arguments, read through the premise's memberships,
    /// whether its instances equate no two terms, its right side proper, and its number where
    /// the priority restriction of equations ranks it.
    struct Equation<'p> {
        arguments: Vec<&'p kore::Pattern>,
        one_instance: bool,
        right: &'p kore::Pattern,
        number: Option<u64>,
    }
    /// The one number the priority restriction of equations gives the axiom `pattern` with
    /// `attributes`, where it is an equation axiom of its head by the written form and its marks
    /// state one number on no reading.
    fn restricted_number(pattern: &kore::Pattern, attributes: &kore::Attributes) -> Option<u64> {
        let mut body = pattern;
        while let kore::Pattern::Forall { body: inner, .. } = body {
            body = inner;
        }
        let kore::Pattern::Implies { right, .. } = body else {
            return None;
        };
        let kore::Pattern::Equals { left, .. } = right.as_ref() else {
            return None;
        };
        if !matches!(left.as_ref(), kore::Pattern::Application { .. }) {
            return None;
        }
        let read = crate::rule::RuleAttributes::parse(attributes).ok()?;
        if read.simplification
            || !read.executable
            || read.numbers.as_integer
            || read.numbers.several().is_some()
        {
            return None;
        }
        let candidates = read.numbers.candidates();
        match (candidates.first(), candidates.len()) {
            (Some(number), 1) => Some(*number),
            _ => None,
        }
    }
    fn constructor_pattern<'p>(
        pattern: &'p kore::Pattern,
        injective: &dyn Fn(&kore::Symbol) -> bool,
        variables: &mut BTreeSet<&'p kore::Variable>,
    ) -> bool {
        match pattern {
            kore::Pattern::Variable(variable) => {
                variables.insert(variable);
                true
            }
            kore::Pattern::DomainValue { .. } => true,
            kore::Pattern::Application { symbol, arguments } => {
                injective(symbol)
                    && arguments
                        .iter()
                        .all(|argument| constructor_pattern(argument, injective, variables))
            }
            _ => false,
        }
    }
    fn clash(
        left: &kore::Pattern,
        right: &kore::Pattern,
        injective: &dyn Fn(&kore::Symbol) -> bool,
        written_apart: &dyn Fn(&str, &str) -> bool,
    ) -> bool {
        match (left, right) {
            (
                kore::Pattern::Application {
                    symbol: left_symbol,
                    arguments: left_arguments,
                },
                kore::Pattern::Application {
                    symbol: right_symbol,
                    arguments: right_arguments,
                },
            ) => {
                if left_symbol.name != right_symbol.name {
                    written_apart(&left_symbol.name, &right_symbol.name)
                } else {
                    left_symbol.sort_parameters == right_symbol.sort_parameters
                        && injective(left_symbol)
                        && left_arguments.len() == right_arguments.len()
                        && left_arguments
                            .iter()
                            .zip(right_arguments)
                            .any(|(left, right)| clash(left, right, injective, written_apart))
                }
            }
            _ => false,
        }
    }
    let mut groups = BTreeMap::<Name, Vec<Equation<'_>>>::new();
    let mut disqualified = BTreeSet::<Name>::new();
    for &(pattern, attributes) in sentences {
        let Some((
            kore::Pattern::Application {
                symbol: head,
                arguments,
            },
            right,
        )) = stated_equation(pattern)
        else {
            continue;
        };
        let name = Name::from(head.name.as_str());
        if !eligible(&head.name) {
            continue;
        }
        if attributes.has(KoreAttribute::Anywhere) {
            disqualified.insert(name);
            continue;
        }
        let mut bound = Vec::new();
        let mut body = pattern;
        while let kore::Pattern::Forall { body: inner, .. } = body {
            body = inner;
        }
        loop {
            match body {
                kore::Pattern::Implies { left, right, .. } => {
                    premise_memberships(left, &mut bound);
                    body = right.as_ref();
                }
                kore::Pattern::And { arguments, .. } if !arguments.is_empty() => {
                    body = &arguments[0];
                }
                _ => break,
            }
        }
        let mut variables = BTreeSet::new();
        let mut constructor_arguments = true;
        let arguments = arguments
            .iter()
            .map(|argument| {
                let read = match argument {
                    kore::Pattern::Variable(variable) => {
                        variables.insert(variable);
                        let mut memberships = bound
                            .iter()
                            .filter(|(member, _)| *member == variable)
                            .map(|(_, membership)| *membership);
                        match (memberships.next(), memberships.next()) {
                            (Some(membership), None) => membership,
                            (None, None) => argument,
                            _ => {
                                constructor_arguments = false;
                                argument
                            }
                        }
                    }
                    _ => argument,
                };
                constructor_arguments &= constructor_pattern(read, injective, &mut variables);
                read
            })
            .collect::<Vec<_>>();
        let right = match right {
            kore::Pattern::And { arguments, .. } if !arguments.is_empty() => &arguments[0],
            other => other,
        };
        let (mut ground, mut bound_right) = (true, true);
        k_rust_kore::kore::walk::for_each_post_order(right, |node| {
            if let kore::Pattern::Variable(variable) = node {
                ground = false;
                bound_right &= variables.contains(variable);
            }
        });
        let one_instance = ground || (constructor_arguments && bound_right);
        groups.entry(name).or_default().push(Equation {
            arguments,
            one_instance,
            right,
            number: restricted_number(pattern, attributes),
        });
    }
    let passing = |ranked: bool| {
        groups
            .iter()
            .filter(|(name, _)| !disqualified.contains(*name))
            .filter(|(_, equations)| {
                equations.iter().all(|equation| equation.one_instance)
                    && equations.iter().enumerate().all(|(index, first)| {
                        equations[index + 1..].iter().all(|second| {
                            let by_number = ranked
                                && matches!(
                                    (first.number, second.number),
                                    (Some(one), Some(other)) if one != other
                                );
                            by_number
                                || (first.arguments.len() == second.arguments.len()
                                    && first.arguments.iter().zip(&second.arguments).any(
                                        |(left, right)| {
                                            clash(left, right, injective, written_apart)
                                        },
                                    ))
                        })
                    })
            })
            .map(|(name, _)| name.clone())
            .collect::<BTreeSet<_>>()
    };
    let qualified = passing(false);
    let ranked = passing(true);
    let mut reach = BTreeMap::<Name, BTreeSet<u32>>::new();
    let mut through = BTreeMap::<Name, BTreeSet<Name>>::new();
    for name in &qualified {
        let families = reach.entry(name.clone()).or_default();
        let heads = through.entry(name.clone()).or_default();
        for equation in &groups[name] {
            k_rust_kore::kore::walk::for_each_post_order(equation.right, |node| {
                if let kore::Pattern::Application { symbol, .. }
                | kore::Pattern::AssociativeApplication { symbol, .. } = node
                {
                    families.extend(member_family(&symbol.name));
                    let other = Name::from(symbol.name.as_str());
                    if qualified.contains(&other) && other != *name {
                        heads.insert(other);
                    }
                }
            });
        }
    }
    loop {
        let mut grown = false;
        for (name, heads) in &through {
            let gained = heads
                .iter()
                .flat_map(|head| reach[head].iter().copied())
                .filter(|family| !reach[name].contains(family))
                .collect::<Vec<_>>();
            if !gained.is_empty()
                && let Some(families) = reach.get_mut(name)
            {
                grown = true;
                families.extend(gained);
            }
        }
        if !grown {
            return UseHeads { reach, ranked };
        }
    }
}

/// What [`right_side_use_heads`] finds.
struct UseHeads {
    /// The heads whose equations' right sides are uses, each with the overload families its
    /// right sides reach.
    reach: BTreeMap<Name, BTreeSet<u32>>,
    /// The heads that pass the use test where equations of different numbers count as
    /// separated (kk:t12-eq-priority-owise's restriction): a superset of `reach`'s keys.
    ranked: BTreeSet<Name>,
}

/// The heads beside whose equations a premise on the spine is exempt (KCore's rule of
/// 2026-12-05, OVLTOP-4d, condition (1) and (2)), each with the readings of kk:t400 its
/// equations' right sides' one value rests on. `\implies(P, f(args) = t)` states `P ⊆ (f(args) =
/// t)`: it asserts nothing of `P`'s terms exactly where a model of the other sentences can give
/// `f` the value `t` wherever `P` holds, keeping every other term as it is. A head `f` of
/// `ranked` ([`UseHeads::ranked`]) is such where:
/// - (1) every sentence naming `f` (`naming`, every axiom but a relation of states asserting
///   nothing, a8's ruling (i)) is one of `f`'s own equations, its left side's root the only
///   occurrence of `f`, or `f`'s one-value form `\exists V. V = f(X̄)` ([`one_value_form_head`]),
///   or at most one domain sentence `\ceil(f(Ī)) = D` ([`DomainSentence`]; a8's ruling 1 of
///   2026-12-05, OVLTOP-4d, KCore's Q-O) whose `D` is exact or wider than every equation's
///   premise region ([`DomainSentence::covers`]). Such a sentence states only where `f` has a
///   value: a model gives `f` its equations' values on their regions and any one value on the
///   rest of `D`. With it `f` has a value throughout `D`, so `(2)` asks exactly one element of
///   every right side (an empty one would contradict the domain and force `\not P`), and it is
///   whitelisted only beside a head of at most one value (`function{}()`'s convention), or
///   where `D` is `\top`: beside a head of one value everywhere, a proper `D` would state of
///   every argument outside it that it is none, which is a claim of the arguments' terms. A
///   narrower `D` counts (its "no value there" can meet an equation giving one, kk:t836), as do
///   two domain sentences (together they equate their `D`s).
///   So nothing but those sentences speaks of `f`'s values, and `ranked` gives that every two of
///   them are separated, by a clash or by different numbers under kk:t12-eq-priority-owise's
///   restriction (KCore's binding whitelist (d)), so no two of them speak of one argument;
/// - each equation's arguments are nonempty at every valuation ([`surely_nonempty`]), so that
///   `f(args)` is one application wherever the premise holds;
/// - (2) by the fact that gives `f` a value count at every argument (a8's answer (b) of
///   2026-12-05, OVLTOP-4d), each equation's right side proper (kompile's `\top` conjuncts
///   dropped) denotes, at every valuation by its form ([`elements_by_form`]):
///   - exactly one element, where the fact is exactly one value (a total function, a written
///     one-value sentence, or `functional{}()`, whose one value alone is kk:t397's reading):
///     `f(args) = t` with `t` empty or several elements contradicts it, so it is false and would
///     force `\not P`. Where `f`'s fact is `functional{}()` alone, its other reading gives it
///     none, so the exemption holds in both and rests only on what `t`'s one element rests on;
///   - at most one element, where the fact is at most one value (`function{}()`'s convention,
///     kk:t244-eq-many-valued-no-functional): `t` of several elements contradicts it, while an
///     empty `t` is a value `f` may have;
///   - any `t` where no fact counts `f`'s values (KCore's rule: "with no one-value fact on f,
///     any t"). Every head of `ranked` is a declared function, so this case is not met today.
fn premise_exempt_heads<'a>(
    ranked: &BTreeSet<Name>,
    naming: &BTreeMap<Name, Vec<&kore::Pattern>>,
    total: &dyn Fn(&str) -> bool,
    attributes: &dyn Fn(&str) -> Option<&'a SymbolAttributes>,
) -> BTreeMap<Name, WrittenSelectedCount> {
    let mut heads = BTreeMap::new();
    'heads: for head in ranked {
        let count = attributes(head).and_then(|symbol| {
            if symbol.exactly_one_value() || symbol.one_value_rests_on_functional_axiom() {
                Some(crate::term::OneValue::Exactly)
            } else {
                symbol
                    .at_most_one_value()
                    .then_some(crate::term::OneValue::AtMost)
            }
        });
        // A domain sentence of `f` (a8's ruling 1 of 2026-12-05, OVLTOP-4d): at most one, and
        // with one every equation's right side must denote exactly one element.
        let sentences = naming.get(head).map(Vec::as_slice).unwrap_or_default();
        let domains = sentences
            .iter()
            .filter_map(|sentence| domain_sentence(sentence, head))
            .collect::<Vec<_>>();
        let count = match domains.as_slice() {
            [] => count,
            [domain] => match count {
                Some(crate::term::OneValue::AtMost) => Some(crate::term::OneValue::Exactly),
                Some(crate::term::OneValue::Exactly) if domain.constraints.is_empty() => count,
                _ => continue 'heads,
            },
            _ => continue 'heads,
        };
        let mut rests = WrittenSelectedCount::default();
        for &sentence in sentences {
            if one_value_form_head(sentence) == Some(&**head) {
                continue;
            }
            if let [domain] = domains.as_slice()
                && domain_sentence(sentence, head).is_some()
            {
                if !sentences.iter().all(|equation| {
                    domain_sentence(equation, head).is_some()
                        || one_value_form_head(equation) == Some(&**head)
                        || domain.covers(equation, attributes)
                }) {
                    continue 'heads;
                }
                continue;
            }
            let Some((
                kore::Pattern::Application {
                    symbol, arguments, ..
                },
                right,
            )) = stated_equation(sentence)
            else {
                continue 'heads;
            };
            let mut occurrences = 0usize;
            k_rust_kore::kore::walk::for_each_post_order(sentence, |node| {
                if let kore::Pattern::Application { symbol, .. }
                | kore::Pattern::AssociativeApplication { symbol, .. } = node
                    && symbol.name.as_str() == &**head
                {
                    occurrences += 1;
                }
            });
            if symbol.name.as_str() != &**head
                || occurrences != 1
                || !arguments
                    .iter()
                    .all(|argument| surely_nonempty(argument, total))
            {
                continue 'heads;
            }
            let Some(count) = count else {
                continue;
            };
            let Some(found) = elements_by_form(right, count, attributes) else {
                continue 'heads;
            };
            rests = rests.or(found);
        }
        heads.insert(head.clone(), rests);
    }
    heads
}

/// A domain sentence of a head `f` ([`domain_sentence`]): `\ceil(f(I1, …, In)) = D`, under no
/// premise, `I1`, …, `In` distinct element variables, where `D` is `\top` or `\exists K̄. \and(Ij =
/// sj, …)`, each `sj` built of the `K̄` alone (each at most once over all of them), domain
/// values, and applications of symbols of at most one value. It states only where `f` has a
/// value, `D`, and equates no member term.
struct DomainSentence<'p> {
    /// Each argument position `D` constrains, with the pattern `sj` the argument is there.
    constraints: Vec<(usize, &'p kore::Pattern)>,
    /// The `K̄`.
    bound: Vec<&'p kore::Variable>,
}

impl DomainSentence<'_> {
    /// Whether `D` holds wherever the premise of `equation`, an equation of the head, holds: its
    /// domain is exact or wider than the equation's premise region (a8's ruling 1 of 2026-12-05,
    /// OVLTOP-4d). Read by form, position by position: at a position `D` constrains to `sj`, the
    /// equation's argument is an element variable `X` with a premise membership `X \in t`, or is
    /// itself `t`, and `t` is an instance of `sj` at the `K̄` alone ([`domain_instance`]). Then
    /// `X \in sj[ū/K̄]`, which is the union of `sj[k̄/K̄]` over the elements `k̄` of `ū`, each
    /// of at most one element (its symbols' count), so `X = sj[k̄/K̄]` for some `k̄`: `D` holds
    /// at `X`. The `K̄` occur once each, so the positions' witnesses are independent. A
    /// requires clause only narrows the region. A narrower `D` (a pattern of `sj` more
    /// specific than `t`, as `I = kseq(inj(c()), dotk)` beside `X0 \in kseq(inj(K), dotk)`)
    /// is no such instance, and the sentence counts: its "no value there" can meet an
    /// equation giving one (kk:t836).
    fn covers<'a>(
        &self,
        equation: &kore::Pattern,
        attributes: &dyn Fn(&str) -> Option<&'a SymbolAttributes>,
    ) -> bool {
        let Some((kore::Pattern::Application { arguments, .. }, _)) = stated_equation(equation)
        else {
            return false;
        };
        let mut body = equation;
        while let kore::Pattern::Forall { body: inner, .. } = body {
            body = inner;
        }
        let mut memberships = Vec::new();
        if let kore::Pattern::Implies { left, .. } = body {
            premise_memberships(left, &mut memberships);
        }
        self.constraints.iter().all(|&(position, pattern)| {
            let Some(argument) = arguments.get(position) else {
                return false;
            };
            let instance =
                |target: &kore::Pattern| domain_instance(pattern, target, &self.bound, attributes);
            match argument {
                kore::Pattern::Variable(variable) => memberships
                    .iter()
                    .any(|&(member, target)| member == variable && instance(target)),
                _ => instance(argument),
            }
        })
    }
}

/// `sentence` read as a domain sentence of `head` ([`DomainSentence`]), its `\forall` prefix and
/// a `\top` premise read through. `head` occurs once in it.
fn domain_sentence<'p>(sentence: &'p kore::Pattern, head: &str) -> Option<DomainSentence<'p>> {
    let mut body = sentence;
    while let kore::Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    if let kore::Pattern::Implies { left, right, .. } = body
        && matches!(left.as_ref(), kore::Pattern::Top { .. })
    {
        body = right;
    }
    let kore::Pattern::Equals { left, right, .. } = body else {
        return None;
    };
    let kore::Pattern::Ceil { argument, .. } = left.as_ref() else {
        return None;
    };
    let kore::Pattern::Application { symbol, arguments } = argument.as_ref() else {
        return None;
    };
    if symbol.name.as_str() != head {
        return None;
    }
    let mut inputs = Vec::new();
    for argument in arguments {
        match argument {
            kore::Pattern::Variable(variable)
                if variable.kind == kore::VariableKind::Element && !inputs.contains(&variable) =>
            {
                inputs.push(variable);
            }
            _ => return None,
        }
    }
    let mut occurrences = 0usize;
    k_rust_kore::kore::walk::for_each_post_order(sentence, |node| {
        if let kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. } = node
            && symbol.name.as_str() == head
        {
            occurrences += 1;
        }
    });
    if occurrences != 1 {
        return None;
    }
    let mut domain = right.as_ref();
    let mut bound = Vec::new();
    while let kore::Pattern::Exists { variable, body, .. } = domain {
        if variable.kind != kore::VariableKind::Element || bound.contains(&&**variable) {
            return None;
        }
        bound.push(&**variable);
        domain = body;
    }
    let mut constraints = Vec::new();
    if !(bound.is_empty() && matches!(domain, kore::Pattern::Top { .. })) {
        let mut operands = Vec::new();
        flatten_and(domain, &mut operands);
        for operand in operands {
            let kore::Pattern::Equals { left, right, .. } = operand else {
                return None;
            };
            let (input, pattern) = match (left.as_ref(), right.as_ref()) {
                (kore::Pattern::Variable(input), pattern) if inputs.contains(&input) => {
                    (input, pattern)
                }
                (pattern, kore::Pattern::Variable(input)) if inputs.contains(&input) => {
                    (input, pattern)
                }
                _ => return None,
            };
            let position = inputs.iter().position(|other| *other == input)?;
            if constraints.iter().any(|&(other, _)| other == position) {
                return None;
            }
            constraints.push((position, pattern));
        }
    }
    // The `K̄` alone, each at most once over all the constraints: no input `Ij` and no free
    // variable, which would range over every element and narrow `D`.
    let mut seen = Vec::<kore::Variable>::new();
    for &(_, pattern) in &constraints {
        let mut free = false;
        k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
            if let kore::Pattern::Variable(variable) = node {
                if bound.contains(&variable) && !seen.contains(variable) {
                    seen.push(variable.clone());
                } else {
                    free = true;
                }
            }
        });
        if free {
            return None;
        }
    }
    Some(DomainSentence { constraints, bound })
}

/// Whether `target` is an instance of `pattern` at the variables `bound` alone, each bound
/// variable standing for any pattern of its sort: `pattern` is a bound variable, or a domain
/// value equal to `target`, or an application of a symbol of at most one value
/// ([`SymbolAttributes::at_most_one_value`]) to patterns that are, argument by argument, of
/// which `target` is the application of the same symbol. Nothing else is read.
fn domain_instance<'a>(
    pattern: &kore::Pattern,
    target: &kore::Pattern,
    bound: &[&kore::Variable],
    attributes: &dyn Fn(&str) -> Option<&'a SymbolAttributes>,
) -> bool {
    match (pattern, target) {
        (kore::Pattern::Variable(variable), _) => bound.contains(&variable),
        (kore::Pattern::DomainValue { .. }, _) => pattern == target,
        (
            kore::Pattern::Application { symbol, arguments },
            kore::Pattern::Application {
                symbol: other,
                arguments: instances,
            },
        ) => {
            symbol == other
                && attributes(&symbol.name).is_some_and(SymbolAttributes::at_most_one_value)
                && arguments.len() == instances.len()
                && arguments.iter().zip(instances).all(|(argument, instance)| {
                    domain_instance(argument, instance, bound, attributes)
                })
        }
        _ => false,
    }
}

/// Whether the premise of an `\implies` on an axiom's spine beside `claim` is exempt (KCore's
/// rule of 2026-12-05, OVLTOP-4d), and on which readings: `claim` (through further `\implies`
/// conclusions, `\implies(P1, \implies(P2, Q))` being `\implies(P1 ∧ P2, Q)`) is `\top`, or an
/// `\and` of `\top`s, which nothing can make false (a8's ruling (iii)); or an equation
/// `f(args) = t` of a head of `heads` ([`premise_exempt_heads`]) beside `\top`s alone. Any other
/// claim (`\bottom`, a predicate that can be false, `\not`, `\in`, an `\equals` headed by
/// another symbol, a relation of states) can be empty where the premise holds, and the
/// premise is read.
fn premise_exempt_claim(
    claim: &kore::Pattern,
    heads: &BTreeMap<Name, WrittenSelectedCount>,
) -> Option<WrittenSelectedCount> {
    let mut claim = claim;
    while let kore::Pattern::Implies { right, .. } = claim
        && !relates_states(claim)
    {
        claim = right;
    }
    let mut operands = Vec::new();
    flatten_and(claim, &mut operands);
    let mut equation = None;
    for operand in operands {
        match operand {
            kore::Pattern::Top { .. } => {}
            kore::Pattern::Equals { left, .. } if equation.is_none() => {
                equation = Some(left.as_ref());
            }
            _ => return None,
        }
    }
    let Some(left) = equation else {
        return Some(WrittenSelectedCount::default());
    };
    let kore::Pattern::Application { symbol, .. } = left else {
        return None;
    };
    heads.get(&Name::from(symbol.name.as_str())).copied()
}

/// The head `f` of `pattern` where it is `f`'s one-value form `\exists V. V = f(X̄)` below its
/// `\forall` prefix ([`one_value_operand`]), which states only that `f` has one value.
fn one_value_form_head(pattern: &kore::Pattern) -> Option<&str> {
    let mut body = pattern;
    while let kore::Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    let kore::Pattern::Exists { variable, body, .. } = body else {
        return None;
    };
    match one_value_operand(variable, body)? {
        kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. } => Some(symbol.name.as_str()),
        _ => None,
    }
}

/// Whether `pattern` denotes `count` elements (exactly one, or at most one) at every valuation
/// in every model by its form, and the readings of kk:t400 that rests on (`None` where it does
/// not): an element variable, a domain value, at most one only `\bottom`, an application over
/// such arguments of a symbol whose attributes state that count under every reading: for
/// exactly one, at least one value ([`SymbolAttributes::exactly_one_value`]: a constructor, a
/// total function, a written one-value sentence; not a partial function or a hooked partial
/// one) and at most one ([`SymbolAttributes::at_most_one_value`]); for at most one, the latter
/// alone (a partial function too, by `function{}()`'s convention, kk:t244), as the image of at
/// most one argument under at most one value is at most one element. The at most one value
/// rests on kk:t400's reading at a constructor where it does
/// ([`SymbolAttributes::one_value_rests_on_constructor_reading`]), and the count on kk:t397's
/// `functional-axiom` at a symbol written `functional{}()` alone; or an `\and` of one such
/// pattern with `\top`s. Not `\or`, `\top` at a sort, `\exists`, or any other connective.
fn elements_by_form<'a>(
    pattern: &kore::Pattern,
    count: crate::term::OneValue,
    attributes: &dyn Fn(&str) -> Option<&'a SymbolAttributes>,
) -> Option<WrittenSelectedCount> {
    use crate::term::OneValue;
    match pattern {
        kore::Pattern::Variable(variable) => {
            (variable.kind == kore::VariableKind::Element).then(WrittenSelectedCount::default)
        }
        kore::Pattern::DomainValue { .. } => Some(WrittenSelectedCount::default()),
        kore::Pattern::Bottom { .. } if count == OneValue::AtMost => {
            Some(WrittenSelectedCount::default())
        }
        kore::Pattern::Application { symbol, arguments }
        | kore::Pattern::AssociativeApplication {
            symbol, arguments, ..
        } => {
            let symbol = attributes(&symbol.name)?;
            let stated = match count {
                OneValue::Exactly => symbol.exactly_one_value() && symbol.at_most_one_value(),
                OneValue::AtMost => symbol.at_most_one_value(),
            };
            // `functional{}()` alone: the one value is kk:t397's `functional-axiom`.
            let functional = symbol.one_value_rests_on_functional_axiom();
            if !(stated || functional) {
                return None;
            }
            let mut rests = if symbol.one_value_rests_on_constructor_reading() {
                let (reading, pair) = symbol.value_count_ask();
                WrittenSelectedCount::of_reading(reading, pair)
            } else {
                WrittenSelectedCount::default()
            };
            if !stated {
                rests = rests.or(WrittenSelectedCount::of_reading(
                    Some(crate::open_point::ValueCountReading::FunctionalAxiom),
                    false,
                ));
            }
            for argument in arguments {
                rests = rests.or(elements_by_form(argument, count, attributes)?);
            }
            Some(rests)
        }
        kore::Pattern::And { .. } => {
            let mut operands = Vec::new();
            flatten_and(pattern, &mut operands);
            operands.retain(|operand| !matches!(operand, kore::Pattern::Top { .. }));
            match operands.as_slice() {
                [operand] => elements_by_form(operand, count, attributes),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The two sides of the equation an axiom's pattern states, read as [`equation_left_heads`]
/// reads it: through the `\forall` prefix at the top, then through the conclusion of an
/// `\implies` and the left operand of an `\and`, to an `\equals`.
fn stated_equation(pattern: &kore::Pattern) -> Option<(&kore::Pattern, &kore::Pattern)> {
    let mut body = pattern;
    while let kore::Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    loop {
        match body {
            kore::Pattern::Implies { right, .. } => body = right.as_ref(),
            kore::Pattern::And { arguments, .. } => body = arguments.first()?,
            kore::Pattern::Equals { left, right, .. } => {
                return Some((left.as_ref(), right.as_ref()));
            }
            _ => return None,
        }
    }
}

/// Whether the equation `pattern` (an axiom's pattern, its `\forall` prefix read through as
/// [`equation_left_heads`] reads it) states its equality under a condition beyond the sorts of
/// its arguments: the premise of its `\implies`, read as a conjunction, has a conjunct other
/// than `\top` and a membership `\in`. kompile writes an equation with no requires clause with
/// `\top` there beside the arguments' memberships. An equation that is no `\implies` has none.
fn equation_has_requires(pattern: &kore::Pattern) -> bool {
    fn conditions(premise: &kore::Pattern) -> bool {
        match premise {
            kore::Pattern::Top { .. } | kore::Pattern::In { .. } => false,
            kore::Pattern::And { arguments, .. } => arguments.iter().any(conditions),
            _ => true,
        }
    }
    let mut body = pattern;
    while let kore::Pattern::Forall { body: inner, .. } = body {
        body = inner;
    }
    match body {
        kore::Pattern::Implies { left, .. } => conditions(left),
        _ => false,
    }
}

/// Whether the equation `pattern`, an axiom carrying the axiom attribute `anywhere{}()`, is one
/// kk:t818-kore-anywhere-apart's readings speak of, by the words of its (7): an anywhere
/// equation "with no requires whose two sides are built from" symbols "with no assoc, comm,
/// idem, unit or overload attribute" and variables. So it has no requires clause
/// ([`equation_has_requires`]), and every symbol it applies, the head of its left side, the
/// arguments its memberships bind and its right side, is declared in `symbols`, carries none of
/// `assoc{}()`, `comm{}()`, `idem{}()` and `unit{}()` ([`AlgebraicAxioms`]) and is named by no
/// `overload{}()` axiom attribute (`SymbolAttributes::overload_family`, read before this), nor
/// writes `function{}()` (`SymbolAttributes::written_function`, read as written,
/// `value-production{}()` beside it or not). A domain value is no symbol and is in the scope: it
/// is a ground
/// constant of its sort, two distinct ones denote distinct elements (kk:t405-hook-attribute
/// (D)), and the congruence stays syntactic over them. Elsewhere the congruence the entry
/// describes is not the one the text's equations generate under those attributes' axioms, and
/// the entry rules nothing (its (7), kk:t816-anywhere-production-apart's "others are not ruled
/// here").
///
/// The function symbols are out of the scope (its (7), as amended by k-rust-a8's ruling of
/// 2026-12-01: the scope's symbols are the anywhere symbol, the sort's constructors and domain
/// values). The readings speak of "two ground terms built from" the anywhere symbol "and the
/// sort's constructors"; a function application's element is fixed by the function's own
/// equations, which may give it the value of other terms, so where a side applies a function
/// which terms the anywhere equations relate depends on those equations, and the congruence
/// the anywhere equations alone generate does not fix it. No sentence states it there.
fn anywhere_equation_in_apart_scope(
    pattern: &kore::Pattern,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
) -> bool {
    if equation_has_requires(pattern) {
        return false;
    }
    let mut in_scope = true;
    k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
        if let kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. } = node
        {
            in_scope &= symbols
                .get(&Name::from(symbol.name.as_str()))
                .is_some_and(|symbol| {
                    symbol.attributes.algebraic_axioms().is_empty()
                        && symbol.attributes.overload_family.is_none()
                        && !symbol.attributes.written_function
                });
        }
    });
    in_scope
}

/// The root of one side of an anywhere equation, for [`anywhere_root_classes`]: the symbol it
/// applies at its root, if any, and whether that root bounds its class. A conjunction's
/// elements are among its first conjunct's (kompile writes the right side beside its ensures
/// clause as `\and(right, ensures)`), so its root is that conjunct's. A root bounds its class
/// where it is a symbol declared in `symbols` whose terms no axiom of its own relates to terms
/// of another root: not an injection, not written `function{}()` (as written,
/// `value-production{}()` beside it or not, `SymbolAttributes::written_function`), named by no
/// `overload{}()` attribute, with neither
/// `unit{}()` nor `idem{}()` ([`AlgebraicAxioms::keeps_root`]), no macro or alias, and heading
/// the left side of no equation of `other_equation_heads` (the theory's equations without
/// `anywhere{}()`, its own root-keeping algebraic laws left out: [`keeps_own_root`]).
/// `assoc{}()` and `comm{}()` relate the root's terms to terms of that root alone, written
/// flattened (an associative application) or not, so a root carrying them keeps its head (a8
/// 2026-12-02 Q2). Anything else, a variable or a domain value among them, may be any term of
/// its sort.
fn anywhere_side_root(
    side: &kore::Pattern,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    other_equation_heads: &BTreeSet<Name>,
) -> (Option<Name>, bool) {
    let mut side = side;
    while let kore::Pattern::And { arguments, .. } = side {
        match arguments.first() {
            Some(first) => side = first,
            None => return (None, false),
        }
    }
    let root = |name: &str| {
        let name = Name::from(name);
        let bounds = !other_equation_heads.contains(&name)
            && symbols.get(&name).is_some_and(|symbol| {
                let attributes = &symbol.attributes;
                !attributes.written_function
                    && attributes.overload_family.is_none()
                    && attributes.algebraic_axioms().keeps_root()
                    && attributes.head_role() != HeadRole::Residual
            });
        (Some(name), bounds)
    };
    match side {
        kore::Pattern::Application { symbol, .. } if symbol.is(WellKnownSymbol::Inj) => {
            (None, false)
        }
        kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. } => root(symbol.name.as_str()),
        _ => (None, false),
    }
}

/// Whether the axiom `pattern` with `attributes` is a law of an algebraic attribute that relates
/// its symbol's terms to terms of that symbol alone ([`crate::rule::algebraic_axiom_roots`]):
/// an `\equals` whose two sides are applications of one symbol, tagged with `assoc{}()` or
/// `comm{}()` and neither `unit{}()` nor `idem{}()` ([`AlgebraicAxioms::keeps_root`]). It
/// changes no root head, so [`anywhere_side_root`] does not count it among the equations that
/// relate a root to other roots (a8 2026-12-02 Q2).
fn keeps_own_root(pattern: &kore::Pattern, attributes: &kore::Attributes) -> bool {
    matches!(
        crate::rule::algebraic_axiom_roots(pattern, attributes),
        Some(Ok((facts, roots)))
            if facts.keeps_root() && matches!(&roots[..], [left, right] if left == right)
    )
}

/// Whether the equation `pattern` applies, anywhere in it, a symbol not declared in `symbols`:
/// a symbol whose attributes are unknown, so nothing says what its terms are
/// ([`anywhere_root_classes`]). What a declared symbol below a side's root is, a function, an
/// overloaded or an algebraic symbol among them, bears on no root head (a8 2026-12-02 Q2), and
/// a side's root is [`anywhere_side_root`]'s.
fn applies_undeclared_symbol(
    pattern: &kore::Pattern,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
) -> bool {
    let mut applies = false;
    k_rust_kore::kore::walk::for_each_post_order(pattern, |node| match node {
        kore::Pattern::Application { symbol, .. }
        | kore::Pattern::AssociativeApplication { symbol, .. } => {
            applies |= !symbols.contains_key(&Name::from(symbol.name.as_str()));
        }
        _ => {}
    });
    applies
}

/// The class of each symbol at the root of a side of the anywhere equations `equations`
/// ([`AnywhereRoots`]; k-rust-a8's ruling of 2026-12-02 on kk:t818-kore-anywhere-apart
/// (7), scope by root-head closures): the classes of the equivalence that relates the roots of
/// each equation's two sides ([`anywhere_side_root`]), all of them bounded where every side of
/// every anywhere equation bounds its class and none otherwise: a side that does not, a bare
/// variable among them, may be any term, so it relates every root to its equation's other side
/// (kk:t818-kore-anywhere-apart (7): a variable side is unbounded, and such a side "leaves R
/// unbounded"). Each equation relates a term rooted at its left side's head to one rooted at
/// its right side's root, so where a class is bounded the congruence the anywhere
/// equations generate relates a term rooted in it to terms rooted in it alone, whatever the
/// functions and symbols named by an overload attribute below the roots compute. A symbol at no
/// side's root is left out (its class is its own root). Where an anywhere equation has no form
/// whose sides can be read ([`stated_equation`]), no class is known to be bounded and the map is
/// empty.
///
/// An equation with a requires clause joins its side roots like any other: the clause narrows
/// the instances the equation relates, never the roots of its sides, so the class
/// over-approximates the roots a term's class reaches, which keeps an apartness drawn from
/// disjoint classes sound (a8 2026-12-02 Q2). What a symbol below a side's root is, an algebraic
/// symbol among them, bears on no root head either (Q2); only a symbol the definition does not
/// declare, anywhere in the equation, leaves its class without bound
/// ([`applies_undeclared_symbol`]).
fn anywhere_root_classes(
    equations: &[&kore::Pattern],
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    other_equation_heads: &BTreeSet<Name>,
) -> BTreeMap<Name, AnywhereRoots> {
    fn find(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        node
    }
    let mut index: BTreeMap<Name, usize> = BTreeMap::new();
    let mut parent: Vec<usize> = Vec::new();
    let mut heads = BTreeSet::new();
    // Whether every side of every equation bounds its class. A side that does not, a bare
    // variable (the collapse `p(X, Y) = X`) as much as a function's application, may be any
    // term of its sort, a term of every other root among them, so its equation relates its
    // other side's root to every root: equality is symmetric, and the class that side leaves
    // without bound holds every root, the roots of the other classes and the roots at no side
    // alike. So where one side leaves its class without bound, no class is bounded.
    let mut every_side_bounds = true;
    for equation in equations {
        let Some((left, right)) = stated_equation(equation) else {
            return BTreeMap::new();
        };
        let left = anywhere_side_root(left, symbols, other_equation_heads);
        let right = anywhere_side_root(right, symbols, other_equation_heads);
        if let Some(head) = &left.0 {
            heads.insert(head.clone());
        }
        every_side_bounds &= left.1 && right.1 && !applies_undeclared_symbol(equation, symbols);
        let mut class: Option<usize> = None;
        for name in [left.0, right.0].into_iter().flatten() {
            let node = *index.entry(name).or_insert_with(|| {
                parent.push(parent.len());
                parent.len() - 1
            });
            let node = find(&mut parent, node);
            if let Some(other) = class
                && other != node
            {
                parent[node] = other;
            }
            class = Some(find(&mut parent, node));
        }
    }
    index
        .iter()
        .map(|(name, &node)| {
            let class = find(&mut parent, node);
            let roots = if every_side_bounds {
                AnywhereRoots::Class {
                    class: u32::try_from(class).unwrap_or(u32::MAX),
                    head: heads.contains(name),
                }
            } else {
                AnywhereRoots::Unbounded
            };
            (name.clone(), roots)
        })
        .collect()
}

/// For each bounded class of anywhere side roots among `symbols`' [`AnywhereRoots`], the source
/// sorts `S'` at which an injection `inj{S', S}(x)` is apart from every term of the class under
/// kk:t818-kore-anywhere-apart's `congruence-apart` (its (7), k-rust-a8's ruling of 2026-12-03,
/// Q3): the sorts `scope` gives every member of the class, `scope` being
/// kk:t401-inj-ctor-distinct's scope test ([ruling.kore] (4)) with `anywhere{}()` set aside.
///
/// t401's argument that an injection's term shares no element with a term of `c` (its reason
/// (3)) uses of `c` only that its terms are built by a production of sort `S` that is no
/// function, and that such a term at arguments that have values has one (its reason (2));
/// t401 leaves the anywhere symbols out of its scope only because anywhere equations can equate
/// `c`'s terms with other terms. Under `congruence-apart` those equations are the only further
/// source of equality, and a bounded class holds every root they relate `c`'s terms to, none of
/// them an injection (an injection side leaves no class bounded, [`anywhere_side_root`]). So
/// where every member of the class passes t401's test at `S'` but for `anywhere{}()` (no
/// overload, no `idem{}()` or `unit{}()`, no function, `S'` strictly below `S`), no term of the
/// class is `inj{S', S}(x)`. The decision rests on `congruence-apart` and on t401 together; t401's
/// own scope is unchanged (`SymbolAttributes::apart_from_injections`). An unbounded class has
/// no entry: there no apartness is drawn from `R` at all.
///
/// t401's reason (2) asks that a member's term at arguments that have values have one
/// (k-rust-a8's ruling of 2026-12-03). Where a written sentence states it (a constructor, a
/// total function, a written functional axiom: kk:t818-kore-anywhere-apart (4); the member owes
/// no definedness), the decision rests on nothing more. Where the member is a
/// `value-production` head whose value no written sentence states, its value is
/// kk:t491-anywhere-production-value's `is-value` and nothing else, so the class's apartness
/// rests on that reading too ([`crate::term::ClassApartness`]). Where the member's one value
/// rests on `functional{}()` alone, its value is kk:t397-functional-attribute-alone's
/// `functional-axiom` (the reading the end-count pair records with kk:t400), and the class's
/// apartness rests on that reading (k-rust-a8's ruling Q2 of 2026-12-03). A plain anywhere head
/// (no `function{}()`, `functional{}()` or `value-production{}()`) states no value (kk:t490),
/// and t491 does not reach it (e1's application of a8's Q3, 2026-12-03): a member whose value
/// nothing states gives the class no source, the argument not going through for it.
fn anywhere_class_sources(
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    scope: &BTreeMap<Name, BTreeSet<Sort>>,
    value_productions: &BTreeSet<Name>,
) -> BTreeMap<u32, Arc<crate::term::ClassApartness>> {
    let mut classes: BTreeMap<u32, crate::term::ClassApartness> = BTreeMap::new();
    for (name, symbol) in symbols {
        let attributes = &symbol.attributes;
        let AnywhereRoots::Class { class, .. } = attributes.anywhere_roots else {
            continue;
        };
        let functional_axiom =
            attributes.owes_definedness() && attributes.one_value_rests_on_functional_axiom();
        let readings = crate::term::ValueReadings {
            production_value: attributes.owes_definedness()
                && !functional_axiom
                && value_productions.contains(name),
            functional_axiom,
            overload_equal: false,
        };
        // A function's terms may be those of any root, so t401 excludes it: a member that
        // writes `function{}()` has no entry in `scope`, read from the written text alone,
        // `value-production{}()` beside it or not ([ruling.kore] (4); k-rust-a8's ruling of
        // 2026-12-03).
        let valued = !attributes.owes_definedness() || !readings.is_empty();
        let own = if valued {
            scope.get(name).cloned().unwrap_or_default()
        } else {
            BTreeSet::new()
        };
        match classes.entry(class) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(crate::term::ClassApartness {
                    sources: own,
                    readings,
                });
            }
            std::collections::btree_map::Entry::Occupied(mut entry) => {
                let entry = entry.get_mut();
                entry.sources.retain(|sort| own.contains(sort));
                entry.readings = entry.readings.union(readings);
            }
        }
    }
    classes
        .into_iter()
        .map(|(class, apartness)| (class, Arc::new(apartness)))
        .collect()
}

/// The memberships `X ∈ P` the antecedent of the equation `pattern` states (below its `\forall`
/// prefix, the conjuncts of its `\implies`'s left), by the name of `X`: the patterns kompile
/// binds an equation's left-side arguments to, `get(X0, X1)` with `X0 ∈ arr(L)`. Where one
/// variable has several, the first is kept: the argument is in each.
fn equation_memberships(pattern: &kore::Pattern) -> BTreeMap<&str, &kore::Pattern> {
    fn conjuncts<'a>(pattern: &'a kore::Pattern, found: &mut BTreeMap<&'a str, &'a kore::Pattern>) {
        match pattern {
            kore::Pattern::And { arguments, .. } => {
                for argument in arguments {
                    conjuncts(argument, found);
                }
            }
            kore::Pattern::In { left, right, .. } => {
                if let kore::Pattern::Variable(variable) = left.as_ref() {
                    found.entry(variable.name.as_str()).or_insert(right);
                }
            }
            _ => {}
        }
    }
    let mut found = BTreeMap::new();
    let mut body = pattern;
    loop {
        match body {
            kore::Pattern::Forall { body: inner, .. } => body = inner,
            kore::Pattern::Implies { left, .. } => {
                conjuncts(left, &mut found);
                return found;
            }
            _ => return found,
        }
    }
}

/// `sort` as an internal sort, `None` where it holds a sort variable.
fn closed_kore_sort(sort: &kore::Sort) -> Option<Sort> {
    match sort {
        kore::Sort::Application { name, arguments } => Some(Sort::application(
            name.as_str(),
            arguments
                .iter()
                .map(closed_kore_sort)
                .collect::<Option<_>>()?,
        )),
        kore::Sort::Variable(_) => None,
    }
}

/// The roots of the pattern `pattern` at an argument of an anywhere equation's side
/// ([`crate::term::head::ArgumentRoots`], read as `ArgumentRoots::of_term` reads a term): an
/// application of a declared symbol, keyed by the symbol's final attributes (its class among
/// `symbols`' [`AnywhereRoots`] and its role), an injection from a closed sort (of such an
/// application, or of any other pattern with any roots), or a conjunction, whose elements are
/// each conjunct's, with the roots of the first conjunct known; anything else any roots.
fn anywhere_pattern_roots(
    pattern: &kore::Pattern,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
) -> crate::term::head::ArgumentRoots {
    anywhere_pattern_roots_within(pattern, symbols, crate::term::head::MOST_ARGUMENT_DEPTH)
}

/// [`anywhere_pattern_roots`], the arguments of an application read `depth` levels down
/// (`ArgumentRoots::of_term`'s bound). An associative application's arguments are not read:
/// its laws relate its terms at other arguments.
fn anywhere_pattern_roots_within(
    pattern: &kore::Pattern,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    depth: usize,
) -> crate::term::head::ArgumentRoots {
    use crate::term::head::ArgumentRoots;
    let application = |pattern: &kore::Pattern| match pattern {
        kore::Pattern::Application { symbol, arguments } if !symbol.is(WellKnownSymbol::Inj) => {
            symbols
                .get(&Name::from(symbol.name.as_str()))
                .map_or(ArgumentRoots::Any, |symbol| {
                    ArgumentRoots::of_symbol(symbol, || {
                        depth.checked_sub(1).map(|depth| {
                            arguments
                                .iter()
                                .map(|argument| {
                                    anywhere_pattern_roots_within(argument, symbols, depth)
                                })
                                .collect()
                        })
                    })
                })
        }
        kore::Pattern::AssociativeApplication { symbol, .. } => symbols
            .get(&Name::from(symbol.name.as_str()))
            .map_or(ArgumentRoots::Any, |symbol| {
                ArgumentRoots::of_symbol(symbol, || None)
            }),
        _ => ArgumentRoots::Any,
    };
    match pattern {
        kore::Pattern::Application { symbol, arguments } if symbol.is(WellKnownSymbol::Inj) => {
            let inner = arguments.first().map_or(ArgumentRoots::Any, application);
            match symbol.sort_parameters.first().and_then(closed_kore_sort) {
                Some(source) => ArgumentRoots::Injection(source, Box::new(inner)),
                None => ArgumentRoots::Any,
            }
        }
        // The argument is in each conjunct, so its roots are any one conjunct's.
        kore::Pattern::And { arguments, .. } => arguments
            .iter()
            .map(|conjunct| anywhere_pattern_roots_within(conjunct, symbols, depth))
            .find(|roots| *roots != ArgumentRoots::Any)
            .unwrap_or(ArgumentRoots::Any),
        pattern => application(pattern),
    }
}

/// The steps of the definition's anywhere equations `equations` one level below their roots
/// ([`crate::term::head::AnywhereSteps`]; k-rust-a8's ruling of 2026-12-03 on
/// kk:t818-kore-anywhere-apart (7), congruence-apart-one-level): each equation's two sides,
/// read as [`anywhere_side_root`] reads their roots (a conjunction's first conjunct), each
/// argument the pattern its membership binds ([`equation_memberships`]) or the one it writes. A
/// variable at an argument is kept as such; any other pattern is read for its roots
/// ([`anywhere_pattern_roots`]). Nothing is known where an equation has no sides that can be
/// read ([`stated_equation`]), applies a symbol `symbols` does not declare
/// ([`applies_undeclared_symbol`]), or has a side whose root does not bound its class: such a
/// side may step from any form to any. Read once the symbols' attributes are final, as the
/// roots of the sides' arguments are read from them.
fn anywhere_steps(
    equations: &[&kore::Pattern],
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    other_equation_heads: &BTreeSet<Name>,
) -> crate::term::head::AnywhereSteps {
    use crate::term::head::{AnywhereSide, AnywhereSteps, SideArgument};
    let read = |equation: &&kore::Pattern| -> Option<[AnywhereSide; 2]> {
        let (left, right) = stated_equation(equation)?;
        if applies_undeclared_symbol(equation, symbols) {
            return None;
        }
        let memberships = equation_memberships(equation);
        let side = |side: &kore::Pattern| -> Option<AnywhereSide> {
            let (Some(root), true) = anywhere_side_root(side, symbols, other_equation_heads) else {
                return None;
            };
            // A root carrying `assoc{}()` or `comm{}()` bounds its class, but its own laws relate
            // its terms at other arguments than an anywhere equation's, so its forms are not
            // compared argument by argument.
            if symbols
                .get(&root)
                .is_none_or(|symbol| !symbol.attributes.algebraic_axioms().is_empty())
            {
                return None;
            }
            let mut side = side;
            while let kore::Pattern::And { arguments, .. } = side {
                side = arguments.first()?;
            }
            let kore::Pattern::Application { arguments, .. } = side else {
                return None;
            };
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let argument = match argument {
                        kore::Pattern::Variable(variable) => memberships
                            .get(variable.name.as_str())
                            .copied()
                            .unwrap_or(argument),
                        _ => argument,
                    };
                    match argument {
                        kore::Pattern::Variable(variable) => {
                            SideArgument::Variable(Name::from(variable.name.as_str()))
                        }
                        pattern => SideArgument::Roots(anywhere_pattern_roots(pattern, symbols)),
                    }
                })
                .collect();
            Some(AnywhereSide { root, arguments })
        };
        Some([side(left)?, side(right)?])
    };
    AnywhereSteps::new(equations.iter().map(read).collect())
}

/// Whether a symbol of `attributes`, declared `functional{}()` (and `total{}()` too where
/// `declared_total`), has its one value at every argument from that attribute alone, so that its
/// answers rest on `kk:t397-functional-attribute-alone`'s reading: the load marks such a symbol
/// (`term::SymbolAttributes::one_value_rests_on_functional_axiom`) where its attributes are built
/// from its declaration ([`symbol_attributes`]), so no reader ever sees it unmarked, and each
/// step that uses its one value asks the reading there. Every input is the declaration's own:
/// its attributes and the written sentences' stated facts. Not where something else gives the
/// one value:
///
/// - a written sentence of form F1 (`\exists V. V = f(X̄)`, `term::StatedSymbolFacts::one_value`),
///   which states it whatever the attribute is read to state (kk:t397 reason (2)); kompile
///   writes one for every K production it marks `functional`, so in a kompiled text this leaves
///   the prelude's symbols declared without it;
/// - `constructor{}()` or `sortInjection{}()`: krust reads the one value of a constructed symbol
///   from that role (`term::SymbolAttributes::exactly_one_value`, and injections' embedding),
///   not from `functional{}()` alone; where no sentence states a constructor's one value, a
///   step that uses its at most one value records `one-value` of
///   `constructor-term-value-count`, or `functional-axiom` alone where the constructor is
///   declared `functional{}()` (`term::SymbolAttributes::value_count_reading`);
/// - `function{}()` beside `total{}()`, which states exactly one value by itself
///   (kk:t465-total-with-function, settled).
fn functional_attribute_alone(attributes: &SymbolAttributes, declared_total: bool) -> bool {
    !attributes.stated_facts().one_value()
        && !attributes.is_constructed()
        && !(declared_total && attributes.declaration().declared_function)
}

/// The names of a definition's symbols that carry a hook ([`BackendDefinition::hooked_symbols`]):
/// the symbols that may play a collection role, since a symbol plays a role only by the role's
/// hook (kk:t794-collection-sort-keys). They decide which values have a writing in the text's
/// symbols, so a holder of them marks a state as the definition does, without the definition.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct HookedSymbols(Arc<BTreeSet<Name>>);

impl HookedSymbols {
    /// [`BackendDefinition::unwritable_value`] of the definition these were taken from.
    pub fn unwritable_value(&self, pattern: &Pattern) -> Option<externalize::UnwritableValue> {
        externalize::unwritable_value(pattern, &|name| self.0.contains(name))
    }
}

/// A validated immutable semantic snapshot of a selected KORE module closure.
///
/// Its signature, source sentences, executable theories, constructor-domain facts and lazy
/// caches describe the same input for the lifetime of the value.
/// Shared getters expose the stored data without granting authority to edit it.
/// To change semantics, edit the KORE syntax and construct a separate validated value with
/// [`Self::internalize`] or [`Self::internalize_for_source_execution`].
/// Rule-only module additions use [`crate::session::BackendSession::add_module`].
/// Cloning preserves the snapshot and its derived facts.
///
/// Each stored component is private, including to other backend modules:
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.main_module = "OTHER".into();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.modules.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.sorts.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.symbols.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.sort_graph = Default::default();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.overloads = Default::default();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.axioms.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.classified_axioms.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.claims.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.reachability_claims.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.rewrite_theory.clear();
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &mut BackendDefinition) {
///     definition.ceil_theory.clear();
/// }
/// ```
///
/// Shared views also prevent editing the signature, relations, nested symbol or rule handles,
/// and stored claim consequents:
///
/// ```compile_fail
/// use k_rust_backend::{definition::BackendDefinition, term::Name};
///
/// fn edit(definition: &BackendDefinition) {
///     definition.sorts().get_mut(&Name::from("SortS")).unwrap().has_domain_values = true;
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &BackendDefinition) {
///     definition.sort_graph().insert("SortS", []);
/// }
/// ```
///
/// ```compile_fail
/// use std::sync::Arc;
/// use k_rust_backend::{definition::BackendDefinition, term::Name};
///
/// fn edit(definition: &BackendDefinition) {
///     Arc::make_mut(definition.symbols().get(&Name::from("a")).unwrap()).name = "other".into();
/// }
/// ```
///
/// ```compile_fail
/// use std::sync::Arc;
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &BackendDefinition) {
///     let stored = definition.rewrite_theory().values().next().unwrap()
///         .values().next().unwrap().first().unwrap();
///     Arc::make_mut(&mut stored.rule).attributes.preserves_definedness = false;
/// }
/// ```
///
/// ```compile_fail
/// use k_rust_backend::definition::BackendDefinition;
///
/// fn edit(definition: &BackendDefinition) {
///     definition.reachability_claims()[0].rhs.clear();
/// }
/// ```
///
/// Construction, every shared view, cloning and session installation remain available:
///
/// ```
/// use k_rust_backend::{definition::BackendDefinition, session::BackendSession};
/// use k_rust_kore::kore::parser::parse_definition;
///
/// let syntax = parse_definition(r#"[] module MAIN
///     sort SortS{} []
///     symbol a{}() : SortS{} [constructor{}()]
/// endmodule []"#).unwrap();
/// let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
/// assert_eq!(definition.main_module().to_string(), "MAIN");
/// assert_eq!(definition.modules().len(), 1);
/// assert_eq!(definition.sorts().len(), 1);
/// assert_eq!(definition.symbols().len(), 1);
/// let _sort_graph = definition.sort_graph();
/// let _overloads = definition.overloads();
/// assert!(definition.axioms().is_empty());
/// assert!(definition.classified_axioms().is_empty());
/// assert!(definition.claims().is_empty());
/// assert!(definition.reachability_claims().is_empty());
/// assert!(definition.rewrite_theory().is_empty());
/// assert!(definition.ceil_theory().is_empty());
/// assert!(definition.function_theory().is_empty());
/// assert!(definition.simplification_theory().is_empty());
/// assert!(definition.predicate_simplification_theory().is_empty());
/// let session = BackendSession::with_definition(definition.clone());
/// assert_eq!(session.default_module(), "MAIN");
/// assert_eq!(session.definition(None).unwrap().main_module(), definition.main_module());
/// ```
///
/// A cloned symbol handle may be edited as a detached copy.
/// Its edit leaves the stored signature unchanged, and no API installs the copy into this snapshot:
///
/// ```
/// use std::sync::Arc;
/// use k_rust_backend::{definition::BackendDefinition, term::{Name, Sort}};
/// use k_rust_kore::kore::parser::parse_definition;
///
/// let syntax = parse_definition(r#"[] module MAIN
///     sort SortS{} []
///     symbol a{}() : SortS{} [constructor{}()]
/// endmodule []"#).unwrap();
/// let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
/// let stored = definition.symbols().get(&Name::from("a")).unwrap();
/// let mut detached = Arc::clone(stored);
/// Arc::make_mut(&mut detached).argument_sorts.push(Sort::simple("SortS"));
/// assert_eq!(detached.argument_sorts.len(), 1);
/// assert!(stored.argument_sorts.is_empty());
/// assert!(definition.symbols()["a"].argument_sorts.is_empty());
/// ```
/// How [`BackendDefinition::internalize_axioms`] runs the load-time critical-pair check.
enum ConfluenceLoadPlan<'a> {
    Scope(crate::confluence::CheckScope),
    RecordBaseline(&'a mut Option<Arc<crate::confluence::BaselineConfluenceCache>>),
    Incremental(&'a crate::confluence::BaselineConfluenceCache),
}

/// The identity of one [`BackendDefinition`] value, for caches on shared terms that hold what a
/// definition decides (`definedness::pair_cache`): every new value takes a fresh number, and so
/// does every clone, since a clone may be changed afterwards (`with_claims_withheld` and the like)
/// while terms built under the original are walked under it. A number is never given twice in a
/// process, so an entry never serves a definition it was not computed under, even one that
/// takes a freed definition's address.
#[derive(Debug)]
pub(crate) struct DefinitionIdentity(u64);

impl DefinitionIdentity {
    fn fresh() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        Self(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

impl Clone for DefinitionIdentity {
    fn clone(&self) -> Self {
        Self::fresh()
    }
}

#[derive(Clone, Debug)]
pub struct BackendDefinition {
    /// This value's identity ([`DefinitionIdentity`]).
    identity: DefinitionIdentity,
    main_module: Name,
    modules: BTreeSet<Name>,
    /// Shared, so that a debug build's construction checks (`term::domain::DomainScope`) can
    /// hold the table of sorts without the definition.
    sorts: Arc<BTreeMap<Name, SortInfo>>,
    symbols: BTreeMap<Name, Arc<Symbol>>,
    /// The K label each symbol declaration's `symbol'Kywd'` attribute holds (K's `symbol`
    /// attribute), mapped to the symbol's KORE name; `None` where two declarations hold one
    /// label. Read by [`Self::symbol_labelled`].
    symbol_labels: BTreeMap<String, Option<Name>>,
    aliases: BTreeMap<String, AliasDefinition>,
    sort_graph: SortGraph,
    overloads: OverloadGraph,
    axioms: Vec<PendingAxiom>,
    /// The symbol the definition attribute `topCellInitializer{}(F{}())` names, as written;
    /// `None` where the definition carries no such attribute or it names no symbol so.
    top_cell_initializer: Option<Name>,
    /// The axioms of the loaded modules left out as compiler errata (`left_out_errata`), in the
    /// order the load reads the modules.
    left_out_errata: Vec<LeftOutErratum>,
    classified_axioms: Vec<ClassifiedAxiom>,
    /// The sentences the load passed at a named silence
    /// (`k_rust_kore::kore::stated_facts::passed_silence`), each by its position with its
    /// silence: read as no fact and classified as no axiom, and kept in the theory.
    passed_silences: Vec<(SentenceKey, Silence)>,
    /// The sorts at which the order of the rewrite axioms is an open point (`rule_order`), each
    /// with how a step from a term of the sort answers it.
    open_rule_orders: BTreeMap<Sort, crate::rule_order::OpenRuleOrder>,
    /// The function symbols at whose applications the order of two equations may rest on a
    /// parameter (`rule_order::order_point_heads`).
    order_point_heads: BTreeSet<Name>,
    claims: Vec<PendingAxiom>,
    reachability_claims: Vec<ReachabilityClaim>,
    rewrite_theory: RewriteTheory,
    function_theory: Theory,
    simplification_theory: Theory,
    predicate_simplification_theory: PredicateTheory,
    /// `predicate_simplification_theory` by the top connective of each equation's left-hand
    /// side, each group in the same order: an equation matches only a predicate of its own top
    /// connective, so the simplifier tries a predicate's equations here. Built by `internalize`
    /// from the theory, which is fixed from then on.
    predicate_theory_by_connective: FxHashMap<Discriminant<Predicate>, PredicateTheory>,
    ceil_theory: Theory,
    /// The symbols declared with the KORE `value-production` attribute, which states that an
    /// application no equation reduces is a value of its sort; read by
    /// [`Self::irreducible_application_is_defined`].
    value_productions: BTreeSet<Name>,
    /// The readings of KCore's open parameters that this definition's theory, as loaded, rests
    /// on, sorted, each once ([`Self::load_readings`]); set by `internalize` from the signature.
    load_readings: Vec<crate::open_point::ParameterReading>,
    /// The symbols declared with the KORE `impure` attribute, K's mark of an operation with an
    /// effect; read by [`Self::is_impure`].
    impure_symbols: BTreeSet<Name>,
    /// The symbols whose applications may perform a console effect, closed over the equations;
    /// computed by `internalize` once the theories are complete; read by
    /// [`Self::console_reach`].
    console_reach: crate::deferred::ConsoleReach,
    pub(crate) selector_contracts: OnceLock<crate::observation::Selectors>,
    pub(crate) map_observations: OnceLock<BTreeMap<Sort, crate::observation::maps::Operations>>,
    pub(crate) list_observations: OnceLock<BTreeMap<Sort, crate::observation::lists::Operations>>,
    pub(crate) product_observations: OnceLock<crate::observation::products::Products>,
    /// The cells whose content no step reads (`rewrite::unread_cells`); computed on first use by
    /// [`Self::unread_cells`], from the theories, which are fixed from then on.
    unread_cells: OnceLock<crate::rewrite::unread_cells::UnreadCells>,
    finite_sort_constructors: BTreeMap<Sort, FiniteConstructorDomain>,
    /// [`domain_kind_in`] of the sorts table at each builtin sort, in the order of
    /// `BuiltinSort::ALL`, computed once at load: [`Self::domain_kind`] answers from it for a
    /// builtin sort (`Sort::shared_builtin_index`), without looking its name up in the table.
    builtin_domain_kinds: [Option<DomainKind>; BuiltinSort::ALL.len()],
    /// Which sorts may contain a `KVar` token; computed on first use by `SUBSTITUTION.substOne`.
    kvar_sorts: OnceLock<KVarSorts>,
    /// The sorts known to have a value; computed on first use by `sort_is_inhabited`.
    inhabited_sorts: OnceLock<BTreeSet<ClosedSort>>,
    /// The verdict of the load-time critical-pair check (`confluence::check`): which indexes may
    /// carry value claims. [`crate::confluence::ValueClaims::withheld`] until `internalize`
    /// computes it, so that the check itself runs with every claim withheld.
    value_claims: crate::confluence::ValueClaims,
    /// Cached [`crate::confluence::CheckScope::All`] verdict computed lazily on first demand
    /// (`value_claims_in_scope(CheckScope::All)` / `hook_value_claims`), stored only when
    /// `condition_stack_stops == 0` and no test-only switch or overlap recorder is active.
    all_value_claims: OnceLock<crate::confluence::ValueClaims>,
    /// The stops the load's discharge of rewrite-rule definedness met
    /// (`discharge_rewrite_definedness`).
    discharge_counts: DischargeCounts,
    /// What the load's analyses met that undone work never rolls back (`crate::path_facts`):
    /// the contradicted claims, allowance refusals and unsupported hooks of the critical-pair
    /// check, the discharge and the claims' definedness, in first-observed order.
    load_record: Vec<crate::path_facts::PathFact>,
    /// The provided hooks the load evaluated (`crate::provided_hooks`), anywhere in its
    /// construction: every proof on this definition reads the verdicts they decided
    /// (value claims, discharged definedness, the claims' stated definedness, the lemmas' written
    /// left sides) without evaluating them again, so it reports them with its own
    /// ([`crate::proof::ProofResult::provided_hooks`]).
    load_provided_hooks: crate::provided_hooks::ProvidedHooks,
    /// Whether some simplification axiom states an equation between terms but was filed in
    /// `predicate_simplification_theory`, because its left-hand side is not a term pattern (an
    /// `\and` of term patterns). The term simplifier never tries it. Set by `internalize`; see
    /// [`Self::equation_selection_complete`].
    term_equation_in_predicate_theory: bool,
    /// Whether the definition makes a claim that evaluation can find contradicted: a rewrite rule
    /// declared `preserves-definedness`, an equation of a symbol declared `total` (or
    /// `functional`), or a ceil equation that may state an application it matches defined
    /// (`definedness::may_state_defined`). Set by `internalize`; see [`Self::declares_claims`].
    declares_claims: bool,
    /// The ceil theory's indices under which some ceil equation may state an application it
    /// matches defined (`definedness::may_state_defined`): the only applications whose reduction
    /// to `\bottom` can contradict a ceil equation's claim
    /// (`crate::path_facts::ContradictedCeilEquation`). Set by `internalize`.
    ceil_claim_heads: BTreeSet<TermIndex>,
    /// The ceil axioms the load keeps no rule of, their left-hand sides holding an injection at a
    /// pair the text writes no subsort for, in load order (`rule::UnlicensedCeilAxiom`). Set by
    /// `internalize`; see [`Self::unlicensed_ceil_axioms`].
    unlicensed_ceil_axioms: Vec<crate::rule::UnlicensedCeilAxiom>,
    /// The anywhere equations' sides one level below their roots, by which the matcher tells two
    /// terms in one class of side roots apart (`anywhere_steps`; k-rust-a8's ruling of
    /// 2026-12-03, congruence-apart-one-level). Set by `internalize`.
    anywhere_steps: crate::term::head::AnywhereSteps,
    /// Every term equation's left-hand side by root symbol, for the normal-form checker; built
    /// on first use by `normal_form_catalog`.
    #[cfg(feature = "check-normal-forms")]
    normal_form_catalog: OnceLock<crate::term::head::check::Catalog>,
    /// The height (`nesting::height`) of the deepest pattern or sort of the loaded modules, with
    /// their aliases unfolded: the depth below which the internal rules, claims, and sorts of
    /// the definition lie, and above which an operation's own patterns can be substituted.
    deepest: usize,
    /// The hook table the definition is evaluated with, its constructor requirements resolved
    /// against `symbols` at load (`crate::hook_table`). It is the definition's own, never the
    /// process's, so definitions with different providers coexist.
    hooks: crate::hook_table::HookHost,
}

/// Minted only by `BackendDefinition::equation_selection_complete`: equation selection reaches
/// every term equation that could match an application (CBC-02 I3 (i)).
pub(crate) struct SelectionComplete(());

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ConstructorHead {
    Symbol { name: Name, sort_arguments: Sorts },
    Injection { source: Sort, target: Sort },
}

/// I5: every value of the sort is an alternative of its no-junk axiom.
/// Minted only by `complete`, which checks that every fixed-root symbol instance is listed.
/// An `EquationHead` can have a normal form with its own root, so constructor heads alone
/// cannot cover a sort that such a symbol can build.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FiniteConstructorDomain {
    heads: BTreeSet<ConstructorHead>,
}

impl FiniteConstructorDomain {
    fn complete(
        index: &FixedRootSymbols<'_>,
        sort: &Sort,
        listed: BTreeSet<ConstructorHead>,
    ) -> Option<Self> {
        let bucket = match sort.node() {
            SortNode::Application { name, .. } => index.by_result_head.get(name),
            SortNode::Variable(_) => None,
        };
        for symbol in bucket.into_iter().flatten().chain(&index.schemas) {
            let mut bindings = BTreeMap::new();
            if !match_declaration_sort(
                &symbol.result_sort,
                sort,
                &symbol.sort_variables,
                &mut bindings,
            ) {
                continue;
            }
            if symbol.attributes.head_role() == HeadRole::EquationHead {
                return None;
            }
            let sort_arguments = symbol
                .sort_variables
                .iter()
                .map(|variable| bindings.get(variable).cloned())
                .collect::<Option<Vec<_>>>()?;
            if !listed.contains(&ConstructorHead::Symbol {
                name: symbol.name.clone(),
                sort_arguments: sort_arguments.into(),
            }) {
                return None;
            }
        }
        Some(Self { heads: listed })
    }

    pub(crate) fn contains(&self, head: &ConstructorHead) -> bool {
        self.heads.contains(head)
    }

    pub(crate) fn is_covered_by(&self, excluded: &BTreeSet<ConstructorHead>) -> bool {
        self.heads.is_subset(excluded)
    }
}

struct FixedRootSymbols<'a> {
    by_result_head: BTreeMap<Name, Vec<&'a Symbol>>,
    schemas: Vec<&'a Symbol>,
}

impl<'a> FixedRootSymbols<'a> {
    fn of(definition: &'a BackendDefinition) -> Self {
        let mut index = Self {
            by_result_head: BTreeMap::new(),
            schemas: Vec::new(),
        };
        for symbol in definition.symbols.values() {
            if symbol.is(WellKnownSymbol::Inj)
                || !matches!(
                    symbol.attributes.head_role(),
                    HeadRole::FreeConstructor | HeadRole::EquationHead
                )
            {
                continue;
            }
            match symbol.result_sort.node() {
                SortNode::Application { name, .. } => index
                    .by_result_head
                    .entry(name.clone())
                    .or_default()
                    .push(symbol),
                SortNode::Variable(name) if symbol.sort_variables.contains(name) => {
                    index.schemas.push(symbol);
                }
                SortNode::Variable(_) => {}
            }
        }
        index
    }
}

/// Match a symbol's result sort, binding only variables declared by that symbol.
fn match_declaration_sort(
    declaration: &Sort,
    instance: &Sort,
    variables: &[Name],
    bindings: &mut BTreeMap<Name, Sort>,
) -> bool {
    match (declaration.node(), instance.node()) {
        (SortNode::Variable(name), _) if variables.contains(name) => {
            if let Some(bound) = bindings.get(name) {
                bound == instance
            } else {
                bindings.insert(name.clone(), *instance);
                true
            }
        }
        (
            SortNode::Application { name, arguments },
            SortNode::Application {
                name: instance_name,
                arguments: instance_arguments,
            },
        ) => {
            name == instance_name
                && arguments.len() == instance_arguments.len()
                && arguments
                    .iter()
                    .zip(instance_arguments)
                    .all(|(left, right)| match_declaration_sort(left, right, variables, bindings))
        }
        (SortNode::Variable(_), SortNode::Variable(_)) => declaration == instance,
        (SortNode::Variable(_), SortNode::Application { .. })
        | (SortNode::Application { .. }, SortNode::Variable(_)) => false,
    }
}

/// Whether two literals of a sort with a builtin domain's hook denote one element
/// ([`BackendDefinition::literal_pair`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LiteralPair {
    /// One element: the two texts write one value.
    One,
    /// Two elements in every reading: K's text states both values, and they differ.
    Apart,
    /// The two zero tokens of one Float format: two elements under `written-sign`, the default
    /// of `float-zero-literal-sign` (kk:t290-float-literal-neg-zero), and possibly one under its
    /// `rest`.
    ZeroSigns,
    /// A Float pair whose identity K's text does not state in every reading: two NaN literals
    /// (kk:t90-float-literal-forms (3) leaves which NaN each names open, and the identity across
    /// formats), a NaN literal against another format's value, or a pair with an above-range side
    /// (`float-literal-above-range`, under whose `rest` it names no value). A class merging such
    /// a pair is refused, not run (KCore, 2026-12-04, lane FINCARRIER-4).
    Unstated,
}

/// Why a definition, module, or pattern was refused.
///
/// An error outlives the operation that found it, and so the stack that operation was given
/// (`nesting::with_stack`): the caller drops, formats, and compares it on its own stack. Its
/// sorts are therefore held in their KORE form, which is cloned, compared, formatted, and
/// dropped with explicit work lists, so an error naming a sort of any depth is safe to handle on
/// any thread.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DefinitionError {
    NoSuchModule(String),
    ImportCycle(Vec<String>),
    DuplicateModule(String),
    DuplicateSort(String),
    DuplicateSymbol(String),
    DuplicateAlias(String),
    DuplicateRewriteOrderId(String),
    MissingRewriteOrderIds(Vec<String>),
    DuplicateName {
        name: String,
        first_module: String,
        second_module: String,
    },
    DuplicateParameter(String),
    UnknownSort(String),
    UnknownSymbol(String),
    WrongSortArity {
        sort: String,
        expected: usize,
        actual: usize,
    },
    WrongSortArgumentCount {
        symbol: String,
        expected: usize,
        actual: usize,
    },
    WrongSymbolArity {
        symbol: String,
        expected: usize,
        actual: usize,
    },
    WrongAliasSortArgumentCount {
        alias: String,
        expected: usize,
        actual: usize,
    },
    WrongAliasArity {
        alias: String,
        expected: usize,
        actual: usize,
    },
    IncorrectArgumentSort {
        symbol: String,
        index: usize,
        expected: Box<kore::Sort>,
        actual: Box<kore::Sort>,
    },
    NotSubsort {
        source: Box<kore::Sort>,
        target: Box<kore::Sort>,
    },
    /// An executable axiom would write an injection with no subsort path.
    UnlicensedInjection {
        source: Box<kore::Sort>,
        target: Box<kore::Sort>,
        axiom: String,
        /// Declaring module and zero-based position of the representative axiom that failed
        /// in that module's sentence list, counting all sentences, including sorts, symbols
        /// and imports.
        sentence: Box<SentenceKey>,
    },
    /// A plain symbol (no constructor, function or anywhere role) that carries `hook{}(..)`: a
    /// hook evaluates a computed symbol, so the backend does not run this one (ticket
    /// `hooked-symbol-without-function-role`). Valid KORE, not a text without meaning.
    HookedSymbolWithoutFunctionRole(String),
    /// A sort declared under the KORE name of a builtin (`SortInt`, `SortBool`, `SortString`,
    /// `SortBytes`, `SortFloat`, `SortMInt`) with a hook other than that builtin's
    /// (`reject_builtin_names_with_other_hooks`). The hook states the sort's domain, but the
    /// backend's readers, its SMT translation and its literal storage take a value for the
    /// builtin by the sort's name where no definition is at hand, and no mark on the value says
    /// otherwise: they would read `\dv{SortBool{}}("false")` of a sort hooked `STRING.String`
    /// as the Boolean `false`. The text is valid KORE; the backend does not run it until its
    /// values carry their kind (ticket `krust-foreign-hook-bool-by-name`). A sort of that name
    /// declared with no hook is not refused: it is a sort with no hook, read as one.
    BuiltinNameWithOtherHook {
        sort: String,
        hook: String,
    },
    /// The text breaks a condition of `kore-syntax.md`'s validity
    /// (`k_rust_kore::kore::validity`): it names no theory, so it is refused before anything is
    /// read from it.
    Invalid(Box<k_rust_kore::kore::validity::Violation>),
    ConstructorAtFixedSort {
        symbol: String,
        sort: Box<kore::Sort>,
    },
    InvalidSortParameter,
    MalformedAttribute(String),
    MalformedCollection(String),
    /// A symbol hooked to a collection hook whose declaration denotes no value of its result
    /// sort (`builtin::hook_signature`), with its written position (`path:line:column`).
    CollectionHookMisfit {
        symbol: String,
        position: Option<String>,
        reason: String,
    },
    /// A symbol that a collection sort's `unit`, `element` or `concat` attribute names
    /// (`role`), whose declaration does not have that role's signature
    /// (`builtin::collection_role_misfit`): every application of the symbol is built as a
    /// value of the collection sort `sort`, so its declaration must give it that sort, the
    /// role's arguments and no other hook than the role's own. Reported with the symbol's
    /// written position (`path:line:column`).
    CollectionRoleMisfit {
        sort: String,
        role: String,
        symbol: String,
        position: Option<String>,
        reason: String,
    },
    MalformedAlias(String),
    AliasCycle(Vec<String>),
    /// Unfolding the aliases of a request pattern, or of the axioms of a definition or of a
    /// module added to it, would add `added` to the size of what is unfolded (`alias::Size`: its
    /// pattern and sort nodes and the bytes of their names), more than the `available` part of
    /// the budget of the operation that supplied them that is left: the larger of
    /// `alias::UNFOLDING_LIMIT` and `alias::UNFOLDING_FACTOR` times the size of the patterns that
    /// operation supplied.
    AliasUnfoldingTooLarge {
        added: u64,
        available: u64,
    },
    MacroOrAliasInImplication(String),
    MacroOrAliasInExecutablePattern(String),
    PredicateInTermPosition {
        count: usize,
    },
    SortWithoutDomainValues {
        sort: Box<kore::Sort>,
    },
    InvalidDomainValue {
        sort: Box<kore::Sort>,
        value: String,
        reason: InvalidDomainValueReason,
    },
    /// A domain value whose canonical text the backend declines to compute (`bound`). The
    /// literal names an element of its sort; the refusal is a resource bound of k-rust.
    DomainValueTooLarge {
        sort: Box<kore::Sort>,
        value: String,
        bound: DomainValueBound,
    },
    /// A domain value of a sort declared with domain values, no hook and sort arguments: what it
    /// denotes is outside kk:t440-hookless-token-dv's scope ([ruling.kore] (3)), so the backend
    /// builds no value there, in either reading mode, rather than one it would compare by text.
    HooklessParametricDomainValue {
        sort: Box<kore::Sort>,
        value: String,
    },
    ExpectedTerm(&'static str),
    EmptyAssociativeApplication(String),
    /// A variable whose name is not a KORE identifier (`@` and an identifier for a set
    /// variable). Textual and JSON KORE cannot spell one; binary KORE and patterns built in
    /// process can.
    VariableName {
        name: String,
        set: bool,
    },
    /// The recursive passes over patterns and sorts nested `depth` levels deep need about
    /// `required` bytes of stack, more than the `limit` that the backend provides for one
    /// operation (`nesting::with_stack`).
    InsufficientStack {
        depth: usize,
        required: usize,
        limit: usize,
    },
    /// The recursive passes over patterns and sorts nested `depth` levels deep need a stack
    /// segment within the limit of [`InsufficientStack`](Self::InsufficientStack), and the system
    /// refused to map it (`nesting::map_segment`).
    StackSegmentRefused {
        depth: usize,
        refused: crate::nesting::SegmentRefused,
    },
    Axiom(AxiomError),
    /// The priority conjunct `\not(alias{}())` of the left-hand side of the rewrite axiom
    /// `sentence` is not discharged: what `alias` denotes is not shown to lie where a rule of
    /// strictly smaller priority applies (`priority_conjunct`).
    PriorityConjunct {
        sentence: Box<SentenceKey>,
        alias: String,
        failure: PriorityConjunctFailure,
    },
    RulePattern(RulePatternError),
    /// An axiom with an `\equals` whose operands are not both terms and not both predicates
    /// (`PredicateReading`), such as `\equals{Bool, R}(\and{Bool}(B1, B2), false)` or
    /// `\equals{Int, R}(X, \or{Int}(1, 2))`, outside the encoding `\equals{Bool, R}(P, true)`
    /// of a condition at a frontend's condition slot (`crate::rule::ConditionSlot`): an operand
    /// that is a matching-logic connective over terms denotes a set of values, and a term beside a
    /// predicate is no predicate, so no predicate the backend reads states what the equality
    /// states. Carries the axiom's name and position
    /// ([`RuleAttributes::written_name`](crate::rule::RuleAttributes::written_name), `None` when
    /// it has neither) and its sentence.
    AxiomReadsTermAsPredicate {
        axiom: Option<String>,
        sentence: Box<SentenceKey>,
    },
    Claim(ClaimError),
    Verification(crate::verify::VerificationError),
    /// A request's predicate whose definedness the backend cannot state as an equivalent
    /// predicate ([`Admitted`]), so it is refused rather than decided as written.
    UnstatedDefinedness(UnstatedDefinedness),
    /// A request holds this machine-integer literal, as written, which its width cannot hold
    /// (`crate::literal`, the parameter mint-literal-out-of-range), and reads no reading of it
    /// (neither a run, [`Admitted::for_execution`], nor a request read through
    /// `open_point::read_request`): it is refused, naming the parameter, rather than answered
    /// on a reading no one records.
    OpenLiteral(String),
}

/// Why a request's predicate has no definedness-explicit form ([`Admitted`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnstatedDefinedness {
    /// The definedness of an operand that `#if`, `andThenBool` or `orElseBool` does not
    /// evaluate depends on an impure application (of the hook or symbol `hook`), which deciding
    /// it would perform, and a constraint must not hold one (`crate::deferred`).
    Impure { hook: String, detail: String },
    /// An `\equals` whose operands are not both terms holds a term where a predicate is read
    /// (`\equals{Bool, R}(\and{Bool}(B1, B2), false)`, `\equals{Bool, R}(B, \top{Bool}())`):
    /// that equality would be read as the `\iff` of its operands taken as predicates, which is
    /// not its meaning (`PredicateReading`). Outside an axiom, this is also the error the
    /// reading itself returns for such an equality.
    TermReadAsPredicate,
    /// A claim's side has a predicate the backend's reading refuses
    /// (`PredicateReading`): a connective over terms conjoined to a term
    /// ([`RulePatternError::TermConnectiveInConjunction`]), a term of another sort than Bool
    /// read as a predicate ([`RulePatternError::NonBoolTermAsPredicate`]), or one of a `SortBool`
    /// with no hook and no value `true` ([`RulePatternError::UnhookedBoolTermWithoutTrue`]).
    RefusedReading(Box<RulePatternError>),
    /// Not a definedness: the pattern holds this set variable, as written, free
    /// ([`Admitted::refuse_set_variables`]). It denotes any set of elements, while the
    /// backend's simplifier and solver read each term as denoting at most one, so no decision
    /// over it is given; a claim holding one is not proven.
    SetVariable(String),
    /// Not a definedness: the claim rests on this reading of a registry parameter, which the
    /// frontend took of its K text and lists on it (`kRustAxiomReadings`; for
    /// `hookless-token-beyond-regex`, a `#token` of a hookless sort beyond its token
    /// productions). A proof has no channel for such readings yet (ticket
    /// krust-hookless-dv-reading-claims), so a proof would state the claim under a reading it
    /// neither records nor stops at: the claim is not proven.
    AxiomReading(crate::open_point::ParameterReading),
}

impl From<crate::definedness::PredicateDefinednessFailure> for UnstatedDefinedness {
    fn from(failure: crate::definedness::PredicateDefinednessFailure) -> Self {
        match failure {
            crate::definedness::PredicateDefinednessFailure::Deferred(outcome) => Self::Impure {
                hook: outcome.hook().to_owned(),
                detail: outcome.reason().to_string(),
            },
        }
    }
}

/// Why a pattern's predicates have no definedness-explicit form, without naming whose they are.
impl fmt::Display for UnstatedDefinedness {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Impure { hook, detail } => write!(
                formatter,
                "the definedness of a predicate depends on an impure application: {detail} \
                 ({hook})"
            ),
            Self::TermReadAsPredicate => formatter.write_str(
                "an \\equals whose operands are not both terms holds a term where a predicate is \
                 read",
            ),
            Self::RefusedReading(error) => write!(formatter, "{error}"),
            Self::SetVariable(variable) => write!(
                formatter,
                "it holds the set variable `{variable}` free, which may denote several elements \
                 or none, and the backend reads each term as denoting at most one element"
            ),
            Self::AxiomReading(reading) => write!(
                formatter,
                "it rests on the reading {}={} of its K text, which a proof neither records nor \
                 stops at yet (ticket krust-hookless-dv-reading-claims)",
                reading.parameter, reading.reading
            ),
        }
    }
}

impl fmt::Display for DefinitionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoSuchModule(module) => write!(formatter, "Module {module} not found."),
            Self::ImportCycle(modules) => {
                write!(formatter, "Import cycle: {}", modules.join(" -> "))
            }
            Self::DuplicateModule(module) => write!(formatter, "Duplicate module '{module}'"),
            Self::DuplicateSort(sort) => write!(formatter, "Duplicate sort '{sort}'"),
            Self::DuplicateSymbol(symbol) => write!(formatter, "Duplicate symbol '{symbol}'"),
            Self::DuplicateAlias(alias) => write!(formatter, "Duplicate alias '{alias}'"),
            Self::DuplicateRewriteOrderId(unique_id) => {
                write!(formatter, "Duplicate rewrite-order UNIQUE_ID '{unique_id}'")
            }
            Self::MissingRewriteOrderIds(unique_ids) => write!(
                formatter,
                "Rewrite order is missing executable UNIQUE_ID{}: {}",
                if unique_ids.len() == 1 { "" } else { "s" },
                unique_ids.join(", ")
            ),
            Self::DuplicateName { name, .. } => write!(formatter, "Duplicated name: {name}."),
            Self::DuplicateParameter(parameter) => {
                write!(formatter, "Duplicate sort parameter '{parameter}'")
            }
            Self::UnknownSort(sort) => write!(formatter, "Unknown sort '{sort}'"),
            Self::UnknownSymbol(symbol) => write!(formatter, "Unknown symbol '{symbol}'"),
            Self::WrongSortArity {
                sort,
                expected,
                actual,
            } => write!(
                formatter,
                "Sort '{sort}' expected {expected} parameters but got {actual}"
            ),
            Self::WrongSortArgumentCount {
                symbol,
                expected,
                actual,
            } => write!(
                formatter,
                "Symbol '{symbol}' expected {expected} sort arguments but got {actual}"
            ),
            Self::WrongSymbolArity {
                symbol,
                expected,
                actual,
            } => write!(
                formatter,
                "Symbol '{symbol}' expected {expected} arguments but got {actual}"
            ),
            Self::WrongAliasSortArgumentCount {
                alias,
                expected,
                actual,
            } => write!(
                formatter,
                "Alias '{alias}' expected {expected} sort arguments but got {actual}"
            ),
            Self::WrongAliasArity {
                alias,
                expected,
                actual,
            } => write!(
                formatter,
                "Alias '{alias}' expected {expected} arguments but got {actual}"
            ),
            Self::IncorrectArgumentSort {
                symbol,
                index,
                expected,
                actual,
            } => write!(
                formatter,
                "Argument {index} of symbol '{symbol}' expected sort {expected} but got {actual}"
            ),
            Self::NotSubsort { source, target } => {
                write!(formatter, "{source} is not a subsort of {target}")
            }
            Self::UnlicensedInjection {
                source,
                target,
                axiom,
                ..
            } => write!(
                formatter,
                "Unlicensed injection from {source} to {target} in axiom {axiom}"
            ),
            Self::HookedSymbolWithoutFunctionRole(symbol) => write!(
                formatter,
                "unsupported: symbol '{symbol}' carries a hook but neither `function` nor `anywhere`, and the backend runs the hook of a computed symbol only (ticket hooked-symbol-without-function-role); the text is valid KORE, which this backend does not run"
            ),
            Self::BuiltinNameWithOtherHook { sort, hook } => write!(
                formatter,
                "unsupported: sort '{sort}' is declared with the hook '{hook}', while the backend's readers take a value of a sort of that name for its builtin by the name, with no mark of the hook's domain on the value; admitting it is the work of ticket krust-foreign-hook-bool-by-name; the text is valid KORE, which this backend does not run"
            ),
            Self::Invalid(violation) => {
                write!(
                    formatter,
                    "invalid KORE ({}): module '{}'",
                    violation.condition.entry(),
                    violation.module
                )?;
                if let Some(index) = violation.sentence {
                    write!(formatter, ", sentence {index}")?;
                }
                write!(
                    formatter,
                    ": {} ({})",
                    violation.message,
                    violation.condition.citation()
                )
            }
            Self::ConstructorAtFixedSort { symbol, sort } => write!(
                formatter,
                "Constructor {symbol} is applied at sort {sort}, which is hooked or has domain values."
            ),
            Self::InvalidSortParameter => write!(formatter, "Invalid sort parameter"),
            Self::MalformedAttribute(attribute) => {
                write!(formatter, "Malformed attribute: {attribute}")
            }
            Self::MalformedCollection(error) => {
                write!(formatter, "Malformed collection: {error}")
            }
            Self::CollectionHookMisfit {
                symbol,
                position,
                reason,
            } => {
                if let Some(position) = position {
                    write!(formatter, "{position}: ")?;
                }
                write!(
                    formatter,
                    "Malformed collection hook: the hooked symbol {symbol} denotes no value of \
                     its result sort: {reason}"
                )
            }
            Self::CollectionRoleMisfit {
                sort,
                role,
                symbol,
                position,
                reason,
            } => {
                write!(
                    formatter,
                    "collection sort {sort}: its {role} symbol {symbol} "
                )?;
                if let Some(position) = position {
                    write!(formatter, "({position}) ")?;
                }
                write!(formatter, "{reason}")
            }
            Self::MalformedAlias(error) => write!(formatter, "Malformed alias: {error}"),
            Self::AliasCycle(aliases) => {
                write!(formatter, "Alias cycle: {}", aliases.join(" -> "))
            }
            Self::AliasUnfoldingTooLarge { added, available } => {
                write!(
                    formatter,
                    "Unfolding the aliases would add {added} nodes and name bytes, more than the {available} left of what alias unfolding may add: the larger of {} and {} times the size of the patterns supplied by the operation that unfolds them",
                    crate::alias::UNFOLDING_LIMIT,
                    crate::alias::UNFOLDING_FACTOR
                )
            }
            Self::MacroOrAliasInImplication(symbol) => {
                write!(
                    formatter,
                    "A symbol cannot be an alias or a macro: '{symbol}'"
                )
            }
            Self::MacroOrAliasInExecutablePattern(symbol) => write!(
                formatter,
                "invalid executable input: macro or alias symbol '{symbol}' survived expansion"
            ),
            Self::PredicateInTermPosition { count } => write!(
                formatter,
                "predicate in term position ({count} floated conjuncts) where a term is required"
            ),
            Self::SortWithoutDomainValues { sort } => write!(
                formatter,
                "Sort {sort} used with a domain value must have the hasDomainValues attribute."
            ),
            Self::InvalidDomainValue {
                sort,
                value,
                reason,
            } => {
                write!(formatter, "Invalid domain value {value:?} for sort {sort}")?;
                match reason {
                    InvalidDomainValueReason::NotALiteral => Ok(()),
                    InvalidDomainValueReason::OtherWidth => write!(
                        formatter,
                        ": its width suffix names another width than the sort's"
                    ),
                    InvalidDomainValueReason::NoWidth => write!(
                        formatter,
                        ": a sort hooked MINT.MInt has domain values only as SortMInt applied to \
                         a numeral width"
                    ),
                    InvalidDomainValueReason::NoFloatFormat => write!(
                        formatter,
                        ": a Float precision or exponent-bits field of 0 names no format"
                    ),
                }
            }
            Self::HooklessParametricDomainValue { sort, value } => write!(
                formatter,
                "Domain value {value:?} of sort {sort} is unsupported: the sort has domain values, \
                 no hook and sort arguments, where what a domain value denotes is outside \
                 hookless-token-literal's scope (kk:t440-hookless-token-dv)"
            ),
            Self::DomainValueTooLarge { sort, value, bound } => {
                write!(
                    formatter,
                    "Domain value {value:?} of sort {sort} is beyond a resource bound: "
                )?;
                match bound {
                    DomainValueBound::MIntResidue { limit_bits } => write!(
                        formatter,
                        "its canonical text, the residue modulo 2^W, would need more than \
                         {limit_bits} bits (MAX_INT_RESULT_BITS)"
                    ),
                    DomainValueBound::FloatCanonicalText {
                        limit_bits,
                        estimate_bits,
                    } => write!(
                        formatter,
                        "its canonical text, the exact decimal of the value it rounds to, is \
                         estimated at {estimate_bits} bits, more than {limit_bits} \
                         (MAX_FLOAT_CANONICAL_BITS)"
                    ),
                    DomainValueBound::FloatFormat => write!(
                        formatter,
                        "k-rust does not compute a Float format whose precision or exponent-bits \
                         field is 1"
                    ),
                }
            }
            Self::ExpectedTerm(pattern) => {
                write!(
                    formatter,
                    "Pattern not supported where a term is required: {pattern}"
                )
            }
            Self::EmptyAssociativeApplication(symbol) => {
                write!(formatter, "Associative symbol '{symbol}' has no arguments")
            }
            Self::VariableName { name, set } => {
                let problems = variable_name_problems(name, *set)
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ");
                let kind = if *set { "set" } else { "element" };
                write!(
                    formatter,
                    "Invalid {kind} variable name '{name}': {problems}"
                )
            }
            Self::InsufficientStack {
                depth,
                required,
                limit,
            } => write!(
                formatter,
                "Patterns and sorts nested {depth} levels deep need about {required} bytes of stack, more than the {limit} bytes the backend provides for one operation"
            ),
            Self::StackSegmentRefused { depth, refused } => write!(
                formatter,
                "Patterns and sorts nested {depth} levels deep need about {} bytes of stack, a native stack segment the system refused to map",
                refused.size
            ),
            // Valid KORE the backend does not run says so, and names its ticket.
            Self::Axiom(error) if error.is_unsupported() => write!(formatter, "{error}"),
            Self::Axiom(error) => write!(formatter, "Invalid axiom: {error}"),
            Self::PriorityConjunct {
                sentence,
                alias,
                failure,
            } => {
                let (module, index) = sentence.as_ref();
                write!(
                    formatter,
                    "The priority conjunct \\not({alias}{{}}()) of the rewrite axiom at sentence \
                     {index} of module {module} is not discharged: {failure}"
                )
            }
            Self::RulePattern(error) => write!(formatter, "Invalid pattern: {error}"),
            Self::AxiomReadsTermAsPredicate { axiom, sentence } => write!(
                formatter,
                "Axiom {} has an equality whose operand is a matching-logic connective over \
                 terms, or a predicate beside a term; such an operand denotes a set of values, \
                 which the backend does not read; write the connective at the root of the \
                 condition, or use a Bool operation",
                crate::rule::located_axiom(axiom.as_deref(), sentence)
            ),
            Self::Claim(error) => write!(formatter, "Invalid claim: {error}"),
            Self::Verification(error) => write!(formatter, "{error}"),
            Self::UnstatedDefinedness(UnstatedDefinedness::Impure { hook, detail }) => write!(
                formatter,
                "The definedness of a predicate of the request cannot be stated: {detail} ({hook})"
            ),
            Self::UnstatedDefinedness(UnstatedDefinedness::TermReadAsPredicate) => formatter
                .write_str(
                    "The predicates of the request cannot be read faithfully: an \\equals whose \
                     operands are not both terms holds a term where a predicate is read",
                ),
            Self::UnstatedDefinedness(UnstatedDefinedness::RefusedReading(error)) => write!(
                formatter,
                "The predicates of the pattern cannot be read faithfully: {error}"
            ),
            Self::UnstatedDefinedness(
                reason @ (UnstatedDefinedness::SetVariable(_)
                | UnstatedDefinedness::AxiomReading(_)),
            ) => {
                write!(formatter, "The pattern cannot be read faithfully: {reason}")
            }
            Self::OpenLiteral(literal) => write!(
                formatter,
                "The request holds the literal `{literal}`, which its width cannot hold \
                 (mint-literal-out-of-range); this route takes no reading of it, and only a run \
                 or request in default reading mode takes the reading residue, and records it"
            ),
        }
    }
}

impl Error for DefinitionError {}

/// The backend variable a KORE variable denotes: its name verbatim, at `sort`.
///
/// Only a KORE identifier is accepted as a name (`@` and an identifier for a set variable). No
/// identifier contains `#` or `!`, the characters every name the backend makes from another
/// one adds (`term::names`), so no variable read from KORE is ever a rule variable or a mint
/// of the backend, whatever it is spelled.
fn read_variable(variable: &kore::Variable, sort: Sort) -> Result<Variable, DefinitionError> {
    let set = variable.kind == kore::VariableKind::Set;
    if !variable_name_problems(&variable.name, set).is_empty() {
        return Err(DefinitionError::VariableName {
            name: variable.name.clone(),
            set,
        });
    }
    Ok(if set {
        Variable::set(variable.name.as_str(), sort)
    } else {
        Variable::new(variable.name.as_str(), sort)
    })
}

impl From<MalformedAttribute> for DefinitionError {
    /// `"{name} must contain one string"` and `"{name} must contain one nullary symbol"`, the
    /// two texts this crate has always rendered.
    fn from(malformed: MalformedAttribute) -> Self {
        Self::MalformedAttribute(format!(
            "{} must contain {}",
            malformed.attribute.as_str(),
            malformed.expected
        ))
    }
}

impl crate::nesting::Unfolding for BackendDefinition {
    fn alias_height(&self, name: &str) -> Option<usize> {
        self.aliases.get(name).map(|alias| alias.height)
    }

    /// An associative application of a collection symbol folds its entries into one flat
    /// collection; only the arguments that are not an element or unit of the collection can
    /// stay as the collection's opaque rest, a chain of binary concatenations. Any other
    /// symbol folds into a chain of binary applications, one per argument.
    fn associative_levels(&self, symbol: &kore::Symbol, arguments: &[kore::Pattern]) -> usize {
        let Some(collection) = self
            .symbols
            .get(symbol.name.as_str())
            .and_then(|symbol| symbol.attributes.collection.as_ref())
        else {
            return arguments.len();
        };
        let symbols = collection_symbols(collection);
        let opaque = arguments
            .iter()
            .filter(|argument| {
                !matches!(
                    argument,
                    kore::Pattern::Application { symbol, .. }
                        if *symbols.element == *symbol.name || *symbols.unit == *symbol.name
                )
            })
            .count();
        1 + opaque
    }
}

/// Drops the parts of a definition that hold its internal terms and sorts on a stack measured
/// for them, as loading built them on (`nesting`): their destruction recurses once per level.
impl Drop for BackendDefinition {
    fn drop(&mut self) {
        let parts = (
            std::mem::take(&mut self.symbols),
            std::mem::take(&mut self.sort_graph),
            std::mem::take(&mut self.overloads),
            std::mem::take(&mut self.axioms),
            std::mem::take(&mut self.classified_axioms),
            std::mem::take(&mut self.claims),
            std::mem::take(&mut self.reachability_claims),
            std::mem::take(&mut self.rewrite_theory),
            std::mem::take(&mut self.function_theory),
            std::mem::take(&mut self.simplification_theory),
            std::mem::take(&mut self.predicate_simplification_theory),
            std::mem::take(&mut self.predicate_theory_by_connective),
            std::mem::take(&mut self.ceil_theory),
            std::mem::take(&mut self.finite_sort_constructors),
            std::mem::take(&mut self.inhabited_sorts),
            std::mem::take(&mut self.selector_contracts),
            std::mem::take(&mut self.map_observations),
            std::mem::take(&mut self.list_observations),
            std::mem::take(&mut self.product_observations),
            std::mem::take(&mut self.all_value_claims),
        );
        // A refusal drops the parts here, on the current stack. Only a definition deeper than
        // any segment holds is refused, and only a thread with more stack than that loads one.
        let _ = crate::nesting::with_stack(self.deepest, move || drop(parts));
    }
}

impl BackendDefinition {
    /// The aliases of the definition, by name.
    #[cfg(test)]
    pub(crate) fn aliases(&self) -> &BTreeMap<String, AliasDefinition> {
        &self.aliases
    }

    /// The depth that the recursive passes of an operation over `patterns` in this definition
    /// descend to, as counted by `nesting::height`: the deepest of the patterns with its aliases
    /// unfolded, above the deepest pattern of the definition, since a rule of the definition
    /// can place the operation's terms below its own.
    pub fn operation_depth(&self, patterns: &[&kore::Pattern]) -> usize {
        patterns
            .iter()
            .map(|pattern| crate::nesting::height(pattern, self))
            .max()
            .unwrap_or(0)
            .saturating_add(self.deepest)
    }

    /// [`Self::operation_depth`] of an operation over the application to `state` of a symbol
    /// without sort arguments, or a bound above it: one level above the state's height
    /// ([`crate::externalize::HeldState::height`]), above the deepest pattern of the
    /// definition. The state's pattern is not built.
    pub fn operation_depth_under(&self, state: &crate::externalize::HeldState) -> usize {
        state
            .height()
            .saturating_add(1)
            .saturating_add(self.deepest)
    }

    /// Run `work`, an operation of this definition over `patterns`, with everything it does to
    /// them and to the internal terms built from them, on a stack that holds the recursion
    /// over [`Self::operation_depth`] levels (`nesting::with_stack`). The work's result must
    /// hold no internal term built from `patterns`, since it is dropped outside that stack.
    ///
    /// The stack is sized for `patterns` as given, so `work` must read those patterns and no
    /// deeper form of them; [`Self::with_stack_for_associated`] sizes it for their associated
    /// form and hands that form to `work`.
    pub fn with_stack_for<R>(
        &self,
        patterns: &[&kore::Pattern],
        work: impl FnOnce() -> R,
    ) -> Result<R, DefinitionError> {
        crate::nesting::with_stack(self.operation_depth(patterns), work)
    }

    /// [`Self::with_stack_for`] over the associated form of `patterns`
    /// ([`Self::associated_collections`]), which `work` receives in place of `patterns`, in
    /// the same order: the stack holds the recursion over the associated patterns, which is
    /// what `work` must read.
    pub fn with_stack_for_associated<R>(
        &self,
        patterns: &[&kore::Pattern],
        work: impl FnOnce(&[&kore::Pattern]) -> R,
    ) -> Result<R, DefinitionError> {
        let associated = patterns
            .iter()
            .map(|pattern| self.associated_collections(pattern))
            .collect::<Vec<_>>();
        let associated = associated.iter().map(AsRef::as_ref).collect::<Vec<_>>();
        self.with_stack_for(&associated, || work(&associated))
    }

    /// Whether `symbol` is the concatenation symbol of one of the definition's builtin
    /// collections, applied with as many sort arguments as it declares, to two arguments: the
    /// spines [`Self::associate_collections`] writes as associative applications.
    fn associates(&self, symbol: &kore::Symbol) -> bool {
        self.symbols
            .get(symbol.name.as_str())
            .is_some_and(|declared| {
                declared
                    .attributes
                    .collection
                    .as_ref()
                    .is_some_and(|collection| {
                        *collection_symbols(collection).concat == *symbol.name
                    })
                    && declared.sort_variables.len() == symbol.sort_parameters.len()
                    && declared.argument_sorts.len() == 2
            })
    }

    /// Write each spine of three or more applications of a builtin collection's concatenation
    /// symbol in `pattern` as the associative application it is notation for, in place
    /// (`k_rust_kore::kore::associate`), so that a collection's length adds no level to the
    /// height of `pattern` ([`crate::nesting::Unfolding::associative_levels`]).
    ///
    /// The result denotes the pattern `pattern` denotes, by the definition of the notation.
    /// This definition also internalizes the two to the same internal term, constraints and
    /// floated predicates included and in the same order, and refuses them with the same
    /// error, since the internalization of an associative application performs the steps of
    /// the nested applications it denotes in their order:
    ///
    /// - A right spine `s(a1, s(a2, … s(a(n-1), an)…))` is internalized node by node, each node
    ///   internalizing its arguments in order before it applies `s`, so the arguments are
    ///   internalized in the order a1, …, an before any application, and the applications run
    ///   innermost first: `s(a(n-1), an)`, then `s(a(n-2), ·)`, up to `s(a1, ·)`. The `\right-assoc`
    ///   arm internalizes a1, …, an in order and folds from the last in the same order.
    /// - A left spine `s(…s(s(a1, a2), a3)…, an)` internalizes a1 and a2, applies `s`, then
    ///   internalizes a3 and applies `s`, and so on; the `\left-assoc` arm folds each argument
    ///   as soon as it is internalized, in the same order.
    /// - Each node of the nested form also checks its symbol's shape before its arguments
    ///   (`validate_application_shape`: the symbol is declared, with as many sort arguments and
    ///   arguments as it takes). Only applications for which that check succeeds are rewritten
    ///   (a declared concatenation symbol, with its declared number of sort arguments, applied
    ///   to two arguments), so the check the associative form omits cannot fail.
    ///
    /// Each step is the same call on the same internal arguments, so it builds the same term
    /// or fails with the same error first; predicates are floated while the arguments are
    /// internalized, in document order in both forms.
    pub fn associate_collections(&self, pattern: &mut kore::Pattern) {
        k_rust_kore::kore::associate::associate(pattern, |symbol| self.associates(symbol));
    }

    /// `pattern` with its builtin collections associated ([`Self::associate_collections`]):
    /// borrowed when it has no spine to rewrite, which one walk decides, and otherwise a copy
    /// associated in place.
    pub fn associated_collections<'p>(
        &self,
        pattern: &'p kore::Pattern,
    ) -> std::borrow::Cow<'p, kore::Pattern> {
        let associates = |symbol: &kore::Symbol| self.associates(symbol);
        if k_rust_kore::kore::associate::is_associated(pattern, associates) {
            std::borrow::Cow::Borrowed(pattern)
        } else {
            let mut copy = pattern.clone();
            self.associate_collections(&mut copy);
            std::borrow::Cow::Owned(copy)
        }
    }
}

/// The unit, element and concatenation symbols of `collection`.
fn collection_symbols(collection: &CollectionMetadata) -> &CollectionSymbols {
    match collection {
        CollectionMetadata::Map(definition) => &definition.symbols,
        CollectionMetadata::List(definition) | CollectionMetadata::Set(definition) => {
            &definition.symbols
        }
    }
}

/// The equation-head applications that denote one ground term, written strictly below the root
/// of the left-hand side of an executable function, simplification or ceil equation, or at or
/// below a term of the left-hand side of a predicate simplification lemma, grouped by that term,
/// each written application once, in the order a depth-first walk of the theories meets them:
/// the subterms equation matching may read as values (`BackendDefinition::record_pattern_tokens`).
///
/// The root of a term equation's left-hand side is compared, by its arguments, with the
/// application the equation is tried on, which has its symbol; a term of a predicate lemma's
/// left-hand side is compared with a term of the subject predicate (`simplify::match_predicate`),
/// which may have any root, so the term itself is a subterm equation matching may read as a
/// value.
///
/// An application denotes one ground term when it is ground once each `\and` in it is replaced
/// by its structured conjunct (`confluence::collapse_conjunctions`): a left-hand side may name a
/// subterm with a variable, `\and(1, X)`, to reuse it on its right-hand side, and an instance of
/// the conjunction is an instance of each conjunct, so the application has at most the one value
/// of the collapsed term. The walk keeps its pending subterms on a work list.
fn ground_equation_head_patterns(definition: &BackendDefinition) -> Vec<(Term, Vec<Term>)> {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut groups: Vec<(Term, Vec<Term>)> = Vec::new();
    let mut group_of = rustc_hash::FxHashMap::default();
    let mut work: Vec<&Term> = Vec::new();
    let theories = [
        &definition.function_theory,
        &definition.simplification_theory,
        &definition.ceil_theory,
    ];
    // A left-hand side holding a literal whose element the definition leaves open denotes no
    // value the load may record (`crate::literal`).
    let mut predicate_terms = Vec::new();
    for rule in definition
        .predicate_simplification_theory
        .values()
        .flatten()
        .filter(|rule| rule.open_literals.is_empty() && !rule.attributes.rests_on_readings())
    {
        rule.lhs
            .visit_terms(&mut |term| predicate_terms.push(term.clone()));
    }
    let starts = theories
        .into_iter()
        .flat_map(BTreeMap::values)
        .flat_map(BTreeMap::values)
        .flatten()
        // Nor does one resting on a reading of its K text (`RuleAttributes::frontend_readings`),
        // whose terms denote what they denote under that reading only.
        .filter(|rule| {
            rule.computed_attributes.open_literals.is_empty()
                && !rule.attributes.rests_on_readings()
        })
        .map(|rule| crate::term::immediate_children(rule.lhs.kind()))
        .chain(predicate_terms.iter().map(|term| vec![term]));
    for start in starts {
        work.extend(start);
        while let Some(term) = work.pop() {
            if term.shape() == crate::term::head::Shape::Application(HeadRole::EquationHead) {
                if !seen.insert(term) {
                    continue;
                }
                let value = if term.attributes().variables.is_empty() {
                    term.clone()
                } else {
                    crate::confluence::collapse_conjunctions(term)
                };
                if value.attributes().variables.is_empty() {
                    let group = *group_of.entry(value.clone()).or_insert_with(|| {
                        groups.push((value, Vec::new()));
                        groups.len() - 1
                    });
                    groups[group].1.push(term.clone());
                }
            }
            work.extend(crate::term::immediate_children(term.kind()));
        }
    }
    groups
}

impl BackendDefinition {
    /// After the check, record in the verdict an instance-normal token for each equation-head
    /// application written below the root of an executable equation's left-hand side, or in a
    /// term of a predicate simplification lemma's left-hand side, that denotes one ground term,
    /// when that term has one (`confluence::ValueClaims::pattern_token`).
    /// Equation matching reads a recorded application as the value it denotes
    /// (`term::head::RecordedPatterns`), so that a ground normal form is compared by the same
    /// evidence whether the equation writes it or the subject holds it.
    ///
    /// A ground term is its own only instance, so its token is a fact about the one value it
    /// denotes, the fact the scan establishes for an equal subject. The root of a term
    /// equation's left-hand side is not recorded: it is compared with the application the
    /// equation is tried on, which has its symbol, by its arguments.
    ///
    /// The scan of a term matches the left-hand sides of the equations that could reach it, and
    /// those may hold applications of this record, so a token recorded here can let the scan of
    /// another term find it normal. A recorded token only adds refutations to equation
    /// matching, never removes one, so a term the scan found normal stays normal as the record
    /// grows. The record is therefore built in rounds, each scanning the terms not yet recorded
    /// against the record so far, until a round records nothing. Then the scan, run against the
    /// final record, finds every recorded term normal and no other one: what the pattern side
    /// reads of a ground term is what the subject side reads of it. With `g` such terms, there
    /// are at most `r + 1` rounds for `r` recorded ones, and at most `g` scans per round.
    fn record_pattern_tokens(&mut self) {
        let mut pending = ground_equation_head_patterns(self);
        while !pending.is_empty() {
            let mut recorded = Vec::new();
            let mut rest = Vec::new();
            for (value, written) in pending {
                match self.instance_normal(&value) {
                    Some(token) => recorded.push((written, token)),
                    None => rest.push((value, written)),
                }
            }
            if recorded.is_empty() {
                break;
            }
            for (written, token) in recorded {
                for pattern in written {
                    self.value_claims.record_pattern_token(pattern, token);
                }
            }
            pending = rest;
        }
    }

    /// Discharge rewrite annotations only after the semantic input has been assembled.
    ///
    /// ```toml algorithm-site
    /// id = "backend.definedness.discharge"
    /// role = "part"
    /// sites = ["BackendDefinition::discharge_rewrite_definedness"]
    /// ```
    ///
    /// The discharge is cached with the definition, so, like the critical-pair check, it runs
    /// detached from the request that loads it (no cancellation, deadline or solver signal of the
    /// caller reaches it), and each rule's discharge, which may simplify a ceil equation's
    /// instance, runs under the check's budget of polls (`confluence::budgeted`). A rule whose
    /// discharge met a budget or stack stop stays undischarged, which only keeps its definedness
    /// obligation for run time, and the stop is counted ([`Self::discharge_counts`]).
    fn discharge_rewrite_definedness(&mut self) {
        let _span = measure::algorithm_span(Algorithm::BackendDefinedness);
        let mut discharged = Vec::new();
        let mut counts = DischargeCounts::default();
        {
            let definition: &BackendDefinition = self;
            crate::stop::detached(|| {
                for (index, groups) in &definition.rewrite_theory {
                    for (priority, rules) in groups {
                        for (position, rule) in rules.iter().enumerate() {
                            // The equations the discharge applies or decides are what a run of
                            // the rule relies on in place of the obligations it removes
                            // (`crate::coverage`).
                            let answered = crate::open_point::rested_mark();
                            // Inside the marking, so that a step resting on kk:t397's reading
                            // answers by it here and marks the rule below.
                            let (((is_defined, coverage), stops), _) =
                                crate::open_point::marking_functional_axiom(|| {
                                    crate::confluence::budgeted(|| {
                                        crate::coverage::collect(|| {
                                            crate::definedness::rule_is_defined(
                                                definition, &rule.rule,
                                            )
                                        })
                                    })
                                });
                            // A discharge that met an open point withheld it (the load takes
                            // no reading, `crate::open_point`): whether the rule's terms are
                            // defined may rest on the point's reading, so it keeps its
                            // obligation, as a rule holding an open literal does.
                            let withheld = answered.answered_otherwise();
                            // One that rested on a reading of the load itself
                            // (`Self::load_readings`) stands, under that reading: the rule is
                            // marked, and a run that does not take the reading stops at, or
                            // needs, each step by it (`open_point::rests_on_load_reading`).
                            // Which reading: kk:t491's, or kk:t397's functional-axiom
                            // (`open_point::rests_on_functional_axiom`).
                            let rested = (answered.rested(), answered.rested_on_functional_axiom());
                            counts.budget_stops += usize::from(stops.budget_exhausted);
                            counts.stack_stops += usize::from(stops.stack_exhausted);
                            // A rule declared `preserves-definedness` had its obligation cleared
                            // when it was built, so its discharge succeeds without showing
                            // anything: the load records no discharge for it.
                            let declared = rule.rule.attributes.preserves_definedness;
                            // A rule holding a literal whose element the definition leaves open
                            // keeps its obligation: whether its terms are defined may depend on
                            // that element (`crate::literal`).
                            // So does one resting on a reading of its K text
                            // (`RuleAttributes::frontend_readings`).
                            let open = !rule.rule.computed_attributes.open_literals.is_empty()
                                || rule.rule.attributes.rests_on_readings();
                            discharged.push((
                                index.clone(),
                                *priority,
                                position,
                                is_defined && !stops.any() && !declared && !open && !withheld,
                                coverage,
                                rested,
                            ));
                        }
                    }
                }
            });
        }
        self.discharge_counts = counts;

        for (index, priority, position, is_defined, coverage, rested) in discharged {
            if !is_defined {
                continue;
            }
            let rule = Arc::make_mut(
                &mut self
                    .rewrite_theory
                    .get_mut(&index)
                    .expect("indexed rewrite group should remain present")
                    .get_mut(&priority)
                    .expect("indexed rewrite priority should remain present")[position]
                    .rule,
            );
            // A rule without partial symbols needed no discharge, and one discharged before
            // keeps the coverage of that discharge.
            if !rule.computed_attributes.undefined_symbols.is_empty() {
                rule.computed_attributes.discharged_by = Arc::new(coverage);
                rule.computed_attributes.discharge_rests_on_production_value = rested.0;
                rule.computed_attributes.discharge_rests_on_functional_axiom = rested.1;
            }
            // The declared attribute stays the author's claim; the discharge is recorded apart.
            rule.computed_attributes.definedness_discharged = true;
            rule.computed_attributes.undefined_symbols.clear();
        }
    }

    /// Whether the rest of the theory entails each of `next_axioms`, the sides of the text's next
    /// axioms `\implies{S}(φ, \next{S}(ψ))` (`rule::next_axiom_sides`); the first that the load
    /// does not show entailed is refused (`AxiomError::NextNotEntailed`).
    ///
    /// A next axiom holds in a model exactly where every element of φ has a successor in ψ
    /// (introduction-to-matching-logic.tex:1965-1970). It is no rule (kk:t421-next-control
    /// [ruling] (2)), so the steps are the rewrite axioms' alone, and it only constrains the
    /// models: where the rest of the theory entails it, the theory has the models it has without
    /// it and every answer is the one without it; elsewhere it may leave fewer models, or none,
    /// which the load does not decide.
    ///
    /// The load shows it entailed by a rewrite axiom of the same sides, under one renaming
    /// (`rule::same_rewrite_sides`): that axiom enters the theory as
    /// `\rewrites{S}(\and{S}(φ, \not{S}(A_p), \ceil{S,S}(ψ)), ψ)` (kk:t02-step-successors
    /// [ruling.kore] (1), (3)), which states φ => ψ, the next axiom, where both restrictions
    /// are no restriction: `A_p` is `\bottom` when no other rewrite axiom of sort S may have a
    /// number smaller than the axiom's (each candidate number of every other one is at least
    /// each of its own), and `\ceil(ψ)` holds wherever φ does when the load discharged the
    /// definedness of each of the axiom's rules (`definedness_discharged`) on no reading: neither
    /// kk:t491's `is-value` nor kk:t397-functional-attribute-alone's `functional-axiom`, which
    /// the discharge takes inside `open_point::marking_functional_axiom` and leaves for each step
    /// by the rule to ask. The refusal is the load's own conclusion, kept past every run, so it
    /// must hold in every reading, and no run is there to record one; a discharge that rested on
    /// either reading leaves `\ceil(ψ)` unshown. Its right side is a term with no ensures. A
    /// rule the load does not take on every instance of φ (not executable, or under a `concrete`
    /// or `symbolic` constraint) is not read. A named limit: a next axiom whose sides no one rewrite axiom has, or that the
    /// closure would entail through several, is refused though it may be entailed.
    fn check_next_axioms(&self, next_axioms: &[ClassifiedAxiom]) -> Result<(), DefinitionError> {
        let refused = |why| Err(DefinitionError::Axiom(AxiomError::NextNotEntailed(why)));
        let sort_of = |axiom: &ClassifiedAxiom| match axiom {
            ClassifiedAxiom::Rewrite {
                lhs: kore::Pattern::And { sort, .. },
                ..
            } => Some(sort.clone()),
            _ => None,
        };
        for next in next_axioms {
            let Some((position, rewrite)) = self
                .classified_axioms
                .iter()
                .enumerate()
                .find(|(_, axiom)| crate::rule::same_rewrite_sides(next, axiom))
            else {
                return refused(crate::rule::NextNotEntailed::NoRewriteAxiom);
            };
            let attributes = rewrite.attributes();
            let own = attributes.numbers.candidates();
            let largest = own.last().copied().unwrap_or(crate::rule::UNSTATED_NUMBER);
            let sort = sort_of(rewrite);
            let competitor = self
                .classified_axioms
                .iter()
                .enumerate()
                .filter(|&(other, axiom)| {
                    other != position
                        && matches!(axiom, ClassifiedAxiom::Rewrite { .. })
                        && sort_of(axiom) == sort
                })
                .any(|(_, axiom)| {
                    axiom
                        .attributes()
                        .numbers
                        .candidates()
                        .iter()
                        .any(|&number| number < largest)
                });
            if competitor {
                return refused(crate::rule::NextNotEntailed::Competitor);
            }
            if !attributes.executable
                || !matches!(
                    attributes.concreteness,
                    crate::rule::Concreteness::Unconstrained
                )
            {
                return refused(crate::rule::NextNotEntailed::Restricted);
            }
            let Some(origin) = attributes
                .origins
                .first()
                .and_then(|origin| origin.sentence.clone())
            else {
                return refused(crate::rule::NextNotEntailed::RightSideNotShownDefined);
            };
            let rules = self
                .rewrite_theory
                .values()
                .flat_map(BTreeMap::values)
                .flatten()
                .filter(|rule| {
                    rule.attributes
                        .origins
                        .first()
                        .and_then(|origin| origin.sentence.as_ref())
                        == Some(&origin)
                })
                .collect::<Vec<_>>();
            let defined = !rules.is_empty()
                && rules.iter().all(|rule| {
                    matches!(rule.rhs, crate::rule::RuleRhs::Term(_))
                        && rule.ensures.is_empty()
                        && rule.computed_attributes.definedness_discharged
                        && !rule.computed_attributes.discharge_rests_on_production_value
                        && !rule.computed_attributes.discharge_rests_on_functional_axiom
                });
            if !defined {
                return refused(crate::rule::NextNotEntailed::RightSideNotShownDefined);
            }
        }
        Ok(())
    }

    /// The stored main module of this semantic snapshot.
    #[inline]
    pub fn main_module(&self) -> &Name {
        &self.main_module
    }

    /// The stored modules of this semantic snapshot.
    #[inline]
    pub fn modules(&self) -> &BTreeSet<Name> {
        &self.modules
    }

    /// The stored sorts of this semantic snapshot.
    #[inline]
    pub fn sorts(&self) -> &BTreeMap<Name, SortInfo> {
        &self.sorts
    }

    /// The shared table of [`Self::sorts`].
    pub(crate) fn sort_table(&self) -> &Arc<BTreeMap<Name, SortInfo>> {
        &self.sorts
    }

    /// The stored symbols of this semantic snapshot.
    #[inline]
    /// The hook table the definition is evaluated with.
    pub fn hook_table(&self) -> &k_rust_hooks::HookTable {
        self.hooks.table()
    }

    /// Every hook name the definition's table serves, aliases included, in order: the names
    /// its providers evaluate rather than the backend's own dispatch
    /// ([`crate::hook_table::default_table_names`] for the default table's).
    pub fn served_hook_names(&self) -> impl Iterator<Item = &str> {
        self.hooks.table().names()
    }

    /// The definition's hook table with its constructor requirements resolved.
    pub fn hook_host(&self) -> &crate::hook_table::HookHost {
        &self.hooks
    }

    pub fn symbols(&self) -> &BTreeMap<Name, Arc<Symbol>> {
        &self.symbols
    }

    /// Whether `constructor{}()` states the two loaded symbols `left` and `right` apart where no
    /// written sentence does, and on what ground: the clash ground the matcher reads for two of
    /// their applications (`head::ConstructorGround::of_clash`), so that a reader outside a run
    /// asks the load's own classification rather than recomputing it. `None` where the symbols
    /// are one, where either is not loaded or neither is a free constructor, where a written
    /// sentence states them apart (the text's own fact, read from its sentences), or where the
    /// attribute states them apart under no reading of kk:t396-ctor-attribute-alone (a symbol
    /// heading a no-claim equation, an overload family's member, a symbol that does not carry
    /// the attribute).
    #[must_use]
    pub fn constructors_apart_by_attribute(
        &self,
        left: &str,
        right: &str,
    ) -> Option<AttributeApartness> {
        use crate::term::{HeadRole, head::ConstructorGround};
        let (left, right) = (self.symbols.get(left)?, self.symbols.get(right)?);
        let free = |symbol: &Symbol| symbol.attributes.head_role() == HeadRole::FreeConstructor;
        if left.name == right.name || !(free(left) || free(right)) {
            return None;
        }
        match ConstructorGround::of_clash(left, right) {
            ConstructorGround::ReadingFree => Some(AttributeApartness::EveryReading),
            ConstructorGround::AttributeOnly => Some(AttributeApartness::DefaultReading),
            _ => None,
        }
    }

    /// The one symbol whose declaration's `symbol'Kywd'` attribute holds `label`, the K label
    /// K's `symbol(label)` gives a production; `None` where no declaration, or more than one,
    /// holds it. A builtin that builds terms of a sort its K source declares (`JSON-SYNTAX`'s
    /// `JSONnull`, `JSONObject`, ...) finds the definition's own symbols so.
    pub(crate) fn symbol_labelled(&self, label: &str) -> Option<&Arc<Symbol>> {
        let name = self.symbol_labels.get(label)?.as_ref()?;
        self.symbols.get(name)
    }

    /// This value's identity ([`DefinitionIdentity`]).
    pub(crate) fn identity(&self) -> u64 {
        self.identity.0
    }

    /// The stored sort graph of this semantic snapshot.
    #[inline]
    pub fn sort_graph(&self) -> &SortGraph {
        &self.sort_graph
    }

    /// The stored overloads of this semantic snapshot.
    #[inline]
    pub fn overloads(&self) -> &OverloadGraph {
        &self.overloads
    }

    /// The stored axioms of this semantic snapshot: as written, with each discharged priority
    /// conjunct of a rewrite left-hand side replaced by `\top` (`priority_conjunct`) and the
    /// aliases of every axiom unfolded.
    #[inline]
    pub fn axioms(&self) -> &[PendingAxiom] {
        &self.axioms
    }

    /// The symbol the definition attribute `topCellInitializer{}(F{}())` names, as written; `None`
    /// where the definition carries no such attribute, carries more than one, or its argument is
    /// not the nullary application of a symbol with no sort parameter. The attribute names a
    /// symbol and states nothing else (kk:t439-kompiled-start [ruling.kore] (1)).
    #[inline]
    pub fn top_cell_initializer(&self) -> Option<&str> {
        self.top_cell_initializer.as_deref()
    }

    /// The axioms of the loaded modules that the load left out as compiler errata, each with its
    /// module, its position there and the erratum its form is: none of them is in
    /// [`Self::axioms`] or in any theory. A left-out sentence is never silent: this names each one
    /// by the entry that rules it.
    #[inline]
    pub fn left_out_errata(&self) -> &[LeftOutErratum] {
        &self.left_out_errata
    }

    /// The stored classified axioms of this semantic snapshot.
    #[inline]
    /// How a step from a term of `sort` answers where the order of the rules at `sort` is open
    /// (`rule_order`), if it is.
    pub(crate) fn open_rule_order(
        &self,
        sort: impl FnOnce() -> Sort,
    ) -> Option<&crate::rule_order::OpenRuleOrder> {
        if self.open_rule_orders.is_empty() {
            return None;
        }
        self.open_rule_orders.get(&sort())
    }

    /// Whether `symbol` has an executable function equation marked `owise{}()` beside one other
    /// number, or one whose number priority-not-a-numeral's `as-integer` read beside another
    /// executable equation (`rule_order::order_point_heads`): where its scan applies an
    /// equation, the order it read may be equation-owise-beside-priority's point or
    /// priority-not-a-numeral's.
    pub(crate) fn has_equation_order_point(&self, symbol: &Name) -> bool {
        !self.order_point_heads.is_empty() && self.order_point_heads.contains(symbol)
    }

    pub fn classified_axioms(&self) -> &[ClassifiedAxiom] {
        &self.classified_axioms
    }

    /// The sentences the load passed at a named silence, each by its position (its module's
    /// name and its index among that module's sentences) with its silence: read as no fact and
    /// classified as no axiom, and kept in the theory. A step whose answer depends on one
    /// answers unsupported, naming it.
    pub fn passed_silences(&self) -> &[(SentenceKey, Silence)] {
        &self.passed_silences
    }

    /// The stored claims of this semantic snapshot.
    #[inline]
    pub fn claims(&self) -> &[PendingAxiom] {
        &self.claims
    }

    /// The stored reachability claims of this semantic snapshot.
    #[inline]
    pub fn reachability_claims(&self) -> &[ReachabilityClaim] {
        &self.reachability_claims
    }

    /// The stored rewrite theory of this semantic snapshot.
    #[inline]
    pub fn rewrite_theory(&self) -> &RewriteTheory {
        &self.rewrite_theory
    }

    /// The stored ceil theory of this semantic snapshot.
    #[inline]
    pub fn ceil_theory(&self) -> &Theory {
        &self.ceil_theory
    }

    /// The ceil axioms the load keeps no rule of, so that no reader of [`Self::ceil_theory`] sees
    /// them: each left-hand side holds an injection at a pair the text writes no subsort for.
    /// Such an axiom still states something of the text's models
    /// ([`crate::definedness::CeilEquationUnread::UnlicensedInjection`]), and the whole-text
    /// answer names it unread.
    #[inline]
    pub fn unlicensed_ceil_axioms(&self) -> &[crate::rule::UnlicensedCeilAxiom] {
        &self.unlicensed_ceil_axioms
    }

    /// Whether the definition declares `symbol` `impure`: its applications are effects, which
    /// must be performed in order, not values that may be computed whenever they are needed.
    pub(crate) fn is_impure(&self, symbol: &Name) -> bool {
        self.impure_symbols.contains(symbol)
    }

    /// The symbols whose applications may perform a console effect, closed over the
    /// definition's equations ([`crate::deferred::ConsoleReach`]).
    pub(crate) fn console_reach(&self) -> &crate::deferred::ConsoleReach {
        &self.console_reach
    }

    pub(crate) fn symbol_labels(&self) -> &BTreeMap<String, Option<Name>> {
        &self.symbol_labels
    }

    pub(crate) fn order_point_heads(&self) -> &BTreeSet<Name> {
        &self.order_point_heads
    }

    pub(crate) fn impure_symbols(&self) -> &BTreeSet<Name> {
        &self.impure_symbols
    }

    /// The names of the symbols whose applications may perform a console effect, as the load
    /// computes them (the crate's private `ConsoleReach`), sorted; `None` when an equation whose
    /// left-hand side has no symbol at its root mentions one, so that every term may.
    pub fn console_effect_symbols(&self) -> Option<std::collections::BTreeSet<String>> {
        self.console_reach.symbol_names()
    }

    /// Whether `term` is an application of a `value-production` symbol that no equation of the
    /// definition reduces, on any instance, so that the application is defined wherever its
    /// arguments are.
    ///
    /// `value-production` states that an application no equation reduces is a value of its
    /// sort: it is defined. The authority for that reading is `kk:t491`'s row, which keeps the
    /// marker's *defined* claim and not a *free* one: the application need not be a value apart
    /// from the others, so the discharge reads no rigidity, and it holds at a plain
    /// `value-production` head (`anywhere` without `function` or `functional`, whose normal
    /// forms are never rigid, `kk:t490`) as at a rigid one. If that row lands with a default
    /// weaker than existence, this discharge changes to follow it.
    ///
    /// Evidence that no equation reduces the application is either the simplifier's certificate
    /// on a ground normal form (`term::head::certified_ground_normal_form`, at a rigid head) or
    /// the instance-normality scan: every equation equation selection could offer the
    /// application or one of its instances fails to unify with it or to match it. At an
    /// equation head, rigid or not, the scan is read as `irreducible_on_every_instance`, which
    /// states only that no equation applies and mints no instance-normal token; at any other
    /// head as `instance_normal`. Each is given only at an index the load-time critical-pair
    /// check leaves untainted (`confluence::ValueClaims::admit`), where the definition's
    /// normal-form model is a model of it, so the application is an element there. Either holds
    /// for every valuation, so the answer does not depend on a path condition. Without the
    /// marker an equation head claims nothing about its irreducible applications, and a
    /// conditional equation whose left-hand side reaches the application withholds both kinds
    /// of evidence, so the answer is `false` there (`docs/compatibility.md`, "Anywhere rules").
    ///
    /// At a head whose definedness no written sentence states (no `functional` axiom, no
    /// constructor; `term::SymbolAttributes::owes_definedness`) the answer rests on the reading
    /// `kk:t491-anywhere-production-value#is-value` and nothing else; the entry's mutant
    /// `#may-denote-nothing` withholds it. `is-value` is the registry's decided default. The
    /// answer is reached at load (the discharge of rewrite-rule definedness) and at run time
    /// alike, so the reading is recorded once, on the definition ([`Self::load_readings`]), and
    /// every default-mode run over it takes it. Where it is reached is asked of
    /// `open_point::rests_on_load_reading`: the load answers by it and marks each rule whose
    /// discharge rested on it (`ComputedRuleAttributes::discharge_rests_on_production_value`),
    /// which does not withhold the discharge as another open point would; a strict run stops
    /// there, naming the parameter.
    ///
    /// Such heads come from krust's from-source frontend, which emits `value-production` without
    /// a functional axiom where kompile writes `functional` and the axiom: a translation mutant
    /// (KK-ANYWHERE-VALUE), not the ruled translation. When krust's frontend writes the
    /// functional sentence (krust-frontend-value-production-follows-t491), such a head states its
    /// own definedness, this route no longer decides anything there, and the recording goes
    /// away with it.
    pub(crate) fn irreducible_application_is_defined(&self, term: &Term) -> bool {
        let TermKind::Application { symbol, .. } = term.kind() else {
            return false;
        };
        // kk:t491: an irreducible `value-production` application with defined arguments, at an
        // untainted index, is defined; no freeness and no rigidity is read. A weaker default on
        // that row changes this discharge to follow it.
        self.is_value_production(&symbol.name)
            && (crate::term::head::certified_ground_normal_form(term)
                || if symbol.attributes.head_role() == HeadRole::EquationHead {
                    self.irreducible_on_every_instance(term)
                } else {
                    self.instance_normal(term).is_some()
                })
            // At a head whose definedness no written sentence states, the answer is the reading
            // kk:t491-anywhere-production-value#is-value: given where the work takes it, a stop
            // or a need where it does not. A head whose one value rests on `functional{}()`
            // alone has its definedness from kk:t397's reading, asked before this route
            // (`definedness::apply_ceil_equation`), and from no reading of kk:t491.
            && !symbol.attributes.one_value_rests_on_functional_axiom()
            && (if !symbol.attributes.owes_definedness() {
                symbol.note_definedness_trusted();
                true
            } else {
                crate::open_point::rests_on_load_reading(
                    crate::open_point::ANYWHERE_PRODUCTION_IS_VALUE,
                )
            })
    }

    /// Whether the definition declares `symbol` a `value-production`: an application of it that
    /// no equation reduces is a value of its sort.
    pub(crate) fn is_value_production(&self, symbol: &Name) -> bool {
        self.value_productions.contains(symbol)
    }

    /// Names of the symbols declared with the KORE `function` attribute whose role is a function
    /// ([`HeadRole::Function`]); a declared function that is also a macro or alias, or also a
    /// constructor or sort injection, has another role.
    pub fn function_symbol_names(&self) -> BTreeSet<String> {
        self.symbols
            .iter()
            .filter(|(_, symbol)| {
                matches!(
                    symbol.attributes.head_role(),
                    HeadRole::Function { declared: true, .. }
                )
            })
            .map(|(name, _)| name.to_string())
            .collect()
    }

    /// Internalizes `definition` at `main_module`, evaluated with the default hook table
    /// ([`crate::hook_table::default_table`]).
    pub fn internalize(
        definition: &kore::Definition,
        main_module: &str,
    ) -> Result<Self, DefinitionError> {
        Self::internalize_with_added(
            definition,
            main_module,
            &BTreeSet::new(),
            crate::hook_table::default_table(),
        )
    }

    /// Internalizes `definition` at `main_module`, evaluated with `hooks` in place of the default
    /// table: the providers of the hooks it serves, whose constructor requirements are resolved
    /// against the definition's symbols here, before the load's own analyses evaluate any hook.
    /// Build it from [`crate::hook_table::new_table`], which refuses a provider of one of the
    /// backend's own namespaces; a table's entries in those namespaces are never consulted.
    pub fn internalize_with_hook_table(
        definition: &kore::Definition,
        main_module: &str,
        hooks: k_rust_hooks::HookTable,
    ) -> Result<Self, DefinitionError> {
        Self::internalize_with_hook_table_and_scope(
            definition,
            main_module,
            hooks,
            crate::confluence::CheckScope::Gate,
        )
    }

    /// [`Self::internalize_with_hook_table`], running the load's critical-pair check in `scope`
    /// (`CheckScope::All` pre-populates the full critical-pair cache in one pass without
    /// duplicating `CheckScope::Gate` + `BackendDefinition::clone()`).
    pub fn internalize_with_hook_table_and_scope(
        definition: &kore::Definition,
        main_module: &str,
        hooks: k_rust_hooks::HookTable,
        scope: crate::confluence::CheckScope,
    ) -> Result<Self, DefinitionError> {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionInternalize);
        Self::internalize_canonical(
            definition,
            main_module,
            &BTreeSet::new(),
            hooks,
            ConfluenceLoadPlan::Scope(scope),
        )
    }

    /// [`Self::internalize_with_hook_table_and_scope`] in `CheckScope::All`, also returning a
    /// reusable [`crate::confluence::BaselineConfluenceCache`] when the load met no stack stops,
    /// no host stops, no witness proposals, and emitted no load-record path facts.
    pub fn internalize_with_hook_table_and_cache(
        definition: &kore::Definition,
        main_module: &str,
        hooks: k_rust_hooks::HookTable,
    ) -> Result<(Self, Option<Arc<crate::confluence::BaselineConfluenceCache>>), DefinitionError>
    {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionInternalize);
        let mut cache = None;
        let loaded = Self::internalize_canonical(
            definition,
            main_module,
            &BTreeSet::new(),
            hooks,
            ConfluenceLoadPlan::RecordBaseline(&mut cache),
        )?;
        Ok((loaded, cache))
    }

    /// [`Self::internalize_with_hook_table_and_scope`] in `CheckScope::All`, accelerating the
    /// critical-pair check incrementally against `baseline` (falling back to full `CheckScope::All`
    /// whenever any global invariant fails, stage 1 changes a family, or a witness is proposed).
    pub fn internalize_with_hook_table_against_baseline(
        definition: &kore::Definition,
        main_module: &str,
        hooks: k_rust_hooks::HookTable,
        baseline: &crate::confluence::BaselineConfluenceCache,
    ) -> Result<Self, DefinitionError> {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionInternalize);
        Self::internalize_canonical(
            definition,
            main_module,
            &BTreeSet::new(),
            hooks,
            ConfluenceLoadPlan::Incremental(baseline),
        )
    }

    /// Internalizes `definition` at `main_module`, where each module named in `added` was added
    /// to the definition by an operation of its own after the rest of it was given
    /// ([`crate::session::BackendSession::add_module`]).
    ///
    /// Unfolding the aliases of an axiom is charged to the operation that supplied the axiom:
    /// the axioms of the modules given with the definition share one budget relative to their
    /// size, and those of each added module one relative to that module's own size
    /// (`alias::UnfoldingBudget`), so what an addition may make the backend build is bounded by
    /// what it sent, however large the definition it extends.
    ///
    /// It is evaluated with `hooks`: a session passes the table of the definition it was created
    /// with, so a module added to a definition loaded with an explicit table
    /// ([`Self::internalize_with_hook_table`]) is evaluated by the same providers.
    pub(crate) fn internalize_with_added(
        definition: &kore::Definition,
        main_module: &str,
        added: &BTreeSet<&str>,
        hooks: k_rust_hooks::HookTable,
    ) -> Result<Self, DefinitionError> {
        Self::internalize_with_added_and_scope(
            definition,
            main_module,
            added,
            hooks,
            crate::confluence::CheckScope::Gate,
        )
    }

    pub(crate) fn internalize_with_added_and_scope(
        definition: &kore::Definition,
        main_module: &str,
        added: &BTreeSet<&str>,
        hooks: k_rust_hooks::HookTable,
        scope: crate::confluence::CheckScope,
    ) -> Result<Self, DefinitionError> {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionInternalize);
        Self::internalize_canonical(
            definition,
            main_module,
            added,
            hooks,
            ConfluenceLoadPlan::Scope(scope),
        )
    }

    pub(crate) fn internalize_with_added_against_baseline(
        definition: &kore::Definition,
        main_module: &str,
        added: &BTreeSet<&str>,
        hooks: k_rust_hooks::HookTable,
        baseline: &crate::confluence::BaselineConfluenceCache,
    ) -> Result<Self, DefinitionError> {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionInternalize);
        Self::internalize_canonical(
            definition,
            main_module,
            added,
            hooks,
            ConfluenceLoadPlan::Incremental(baseline),
        )
    }

    /// Internalizes a definition and orders semantic rewrites by their stable identifiers.
    ///
    /// This is the source-compiled execution boundary: the frontend supplies the order from its
    /// transformed definition before KORE emission structurally sorts the rules. Function,
    /// simplification, predicate, and definedness theories keep declaration order. Every
    /// executable rewrite must have exactly one entry; extra frontend entries are accepted.
    ///
    /// It is evaluated with the default table; [`Self::internalize_for_source_execution_with_hook_table`]
    /// takes an explicit one.
    pub fn internalize_for_source_execution<T: AsRef<str>>(
        definition: &kore::Definition,
        main_module: &str,
        rewrite_order: &[T],
    ) -> Result<Self, DefinitionError> {
        Self::internalize_for_source_execution_with_hook_table(
            definition,
            main_module,
            rewrite_order,
            crate::hook_table::default_table(),
        )
    }

    /// [`Self::internalize_for_source_execution`] evaluated with `hooks` in place of the default
    /// table, as [`Self::internalize_with_hook_table`] is: a definition loaded again for source
    /// execution keeps the providers it was loaded with when it is given its own table
    /// ([`Self::hook_table`]).
    pub fn internalize_for_source_execution_with_hook_table<T: AsRef<str>>(
        definition: &kore::Definition,
        main_module: &str,
        rewrite_order: &[T],
        hooks: k_rust_hooks::HookTable,
    ) -> Result<Self, DefinitionError> {
        let mut result = Self::internalize_with_hook_table(definition, main_module, hooks)?;
        let mut ranks = BTreeMap::new();
        for (rank, unique_id) in rewrite_order.iter().enumerate() {
            let unique_id = unique_id.as_ref();
            if ranks.insert(unique_id, rank).is_some() {
                return Err(DefinitionError::DuplicateRewriteOrderId(
                    unique_id.to_owned(),
                ));
            }
        }
        let missing = result
            .rewrite_theory
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .filter(|stored| !ranks.contains_key(stored.rule.attributes.unique_id.as_str()))
            .map(|stored| stored.rule.attributes.unique_id.clone())
            .collect::<BTreeSet<_>>();
        if !missing.is_empty() {
            return Err(DefinitionError::MissingRewriteOrderIds(
                missing.into_iter().collect(),
            ));
        }
        result.order_rewrites_by(|rule| {
            ranks
                .get(rule.attributes.unique_id.as_str())
                .copied()
                .expect("all executable rewrites were checked above")
        });
        Ok(result)
    }

    /// Orders the rewrite rules of each priority by `key`, rules with equal keys keeping their
    /// order, within each index bucket of the rewrite theory (the top symbol of the rule's
    /// left-hand side).
    ///
    /// Rule selection lists a priority's rules in bucket order, each bucket's in this order, and
    /// a step that follows one path takes the first of them that gives a defined result, so this
    /// order selects the successor such a step takes where several rules of one priority apply:
    /// an execution's step under `ExecutionMode::Any`, and a `one_path` proof's step, so a
    /// `one_path` proof's verdict follows this order too. It is not part of the semantics.
    /// A result that explores all successors keeps the same set of successors, while the order
    /// it lists them in and the names of the fresh variables their steps introduce may change.
    pub fn order_rewrites_by<K: Ord>(&mut self, mut key: impl FnMut(&RewriteRule) -> K) {
        for priority_groups in self.rewrite_theory.values_mut() {
            for rules in priority_groups.values_mut() {
                rules.sort_by_cached_key(|stored| key(&stored.rule));
            }
        }
    }

    /// Every constructor ends here ([`Self::internalize`], [`Self::internalize_with_hook_table`],
    /// the source-execution variants and [`crate::session::BackendSession::add_module`]), so the
    /// record of the provided hooks the load evaluates is opened here, around the whole
    /// construction: the load's analyses run on both sides of its path-facts record (the predicate
    /// lemmas' written left sides before it, the critical-pair check, the discharge and the claims'
    /// definedness inside it). It is the load's own record (`provided_hooks::capture`): a load run
    /// while a proof's record is open holds only what the load evaluated, and the proof's record
    /// gains it too, an over-report, sound. The memos a load could be served from are keyed by
    /// the address of the definition being built, so no result an enclosing run computed is served
    /// to it unrecorded.
    /// Internalizes `definition` at `main_module` with `plan`.
    fn internalize_canonical(
        definition: &kore::Definition,
        main_module: &str,
        added: &BTreeSet<&str>,
        hooks: k_rust_hooks::HookTable,
        plan: ConfluenceLoadPlan<'_>,
    ) -> Result<Self, DefinitionError> {
        let (loaded, evaluated) = crate::provided_hooks::capture(|| {
            Self::internalize_uncaptured(definition, main_module, added, hooks, plan)
        });
        // A text that breaks a condition of validity is no valid KORE definition, whichever module
        // holds the violation, every module read in its own scope (`k_rust_kore::kore::validity`,
        // refused naming the entry that rules the condition: kk:t412 and kk:t414 to kk:t419).
        // Validity is a property of the text alone, so it decides before anything the load does:
        // whichever of the load's checks failed, and for whatever reason, an invalid text is
        // refused as invalid, naming the first condition it breaks in the family's order
        // (`first_violation`), and a load that succeeded is refused the same way when the rest of
        // the text, which the load does not read, is invalid. Only on a valid text does the load's
        // own error stand: a symbol the backend does not execute, say, is refused as unsupported
        // only in a text that is valid. Validity is read once either way, after the load; its
        // walks keep their own stacks, so it is decided even where the load ran out of stack.
        //
        // A load that an RPC `add-module` extended (`added` not empty) keeps the load's own
        // errors, which are the RPC protocol's answers for the module the request writes
        // ("Module M not found.", "Unknown symbol 'f'" located at its term), naming the module
        // as the request names it; there validity first decides only the refusals of a valid
        // text the backend does not run (a plain hooked symbol, a builtin's name with another
        // hook).
        let invalid = || {
            k_rust_kore::kore::validity::first_violation(definition)
                .map(|violation| DefinitionError::Invalid(Box::new(violation)))
        };
        let loaded = match loaded {
            Ok(loaded) => invalid().map_or(Ok(loaded), Err),
            Err(error) if added.is_empty() => Err(invalid().unwrap_or(error)),
            Err(
                error @ (DefinitionError::HookedSymbolWithoutFunctionRole(_)
                | DefinitionError::BuiltinNameWithOtherHook { .. }),
            ) => Err(invalid().unwrap_or(error)),
            Err(error) => Err(error),
        };
        loaded.map(|mut loaded| {
            loaded.load_provided_hooks = evaluated;
            loaded
        })
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn internalize_uncaptured(
        definition: &kore::Definition,
        main_module: &str,
        added: &BTreeSet<&str>,
        hooks: k_rust_hooks::HookTable,
        plan: ConfluenceLoadPlan<'_>,
    ) -> Result<Self, DefinitionError> {
        let mut module_map = BTreeMap::new();
        for module in &definition.modules {
            if module_map.insert(module.name.as_str(), module).is_some() {
                return Err(DefinitionError::DuplicateModule(module.name.clone()));
            }
        }

        let mut visiting = Vec::new();
        let mut visited = BTreeSet::new();
        let mut ordered = Vec::new();
        let mut preorder = Vec::new();
        visit_module(
            main_module,
            &module_map,
            &mut visiting,
            &mut visited,
            &mut ordered,
            &mut preorder,
        )?;
        // Every later pass recurses over the sentences, with their aliases unfolded, and over
        // the internal terms built from them, so each runs on a stack measured for what it
        // descends through before it starts (`nesting`): the declarations here, each axiom and
        // claim where it is verified, and the passes after verification all of them.
        let alias_heights = crate::nesting::alias_heights(ordered.iter().flat_map(|module| {
            module
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    kore::Sentence::AliasDeclaration { alias, right, .. } => {
                        Some((alias.name.as_str(), right.as_ref()))
                    }
                    kore::Sentence::Import { .. }
                    | kore::Sentence::SortDeclaration { .. }
                    | kore::Sentence::SymbolDeclaration { .. }
                    | kore::Sentence::Axiom { .. }
                    | kore::Sentence::Claim { .. } => None,
                })
        }));
        let unfolding = crate::nesting::Aliases(&alias_heights);
        let declared = crate::nesting::declarations_height(&ordered, &unfolding);
        crate::nesting::with_stack(declared, || {
            Self::internalize_modules(
                definition,
                &preorder,
                main_module,
                added,
                &ordered,
                &alias_heights,
                declared,
                hooks,
                plan,
            )
        })
        .and_then(|loaded| loaded)
        .map_err(|error| {
            // A definition deeper than any stack the backend provides cannot be loaded, whatever
            // else the load refuses in it, so that is the error it is refused with, as a request
            // is (`with_stack_for`); a whole text that is invalid is still refused as invalid,
            // validity deciding first (`internalize_canonical`). The passes before verification
            // measure only what they
            // descend through, and they or the verification of an earlier sentence can fail
            // before the deepest sentence is measured, so the whole definition is measured here,
            // only on that failure path.
            crate::nesting::refusal(crate::nesting::definition_height(&ordered, &unfolding))
                .unwrap_or(error)
        })
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    #[allow(clippy::too_many_arguments)]
    fn internalize_modules(
        definition: &kore::Definition,
        preorder: &[&kore::Module],
        main_module: &str,
        added: &BTreeSet<&str>,
        ordered: &[&kore::Module],
        alias_heights: &BTreeMap<String, usize>,
        declared: usize,
        hooks: k_rust_hooks::HookTable,
        plan: ConfluenceLoadPlan<'_>,
    ) -> Result<Self, DefinitionError> {
        let aliases = collect_aliases(ordered, alias_heights)?;

        let mut sorts = BTreeMap::new();
        let mut unnamed_units = BTreeMap::new();
        for module in ordered {
            for sentence in &module.sentences {
                let kore::Sentence::SortDeclaration {
                    name,
                    parameters,
                    attributes,
                    ..
                } = sentence
                else {
                    continue;
                };
                reject_duplicates(parameters)?;
                let (collection, unnamed_unit) = match collection_sort(attributes)? {
                    DeclaredCollection::None => (None, None),
                    DeclaredCollection::Named(collection) => (Some(collection), None),
                    DeclaredCollection::UnitUnnamed(unnamed) => (None, Some(unnamed)),
                };
                let range_map = range_map_sort(attributes)?;
                let info = SortInfo {
                    parameters: parameters.iter().cloned().map(Into::into).collect(),
                    hook: attributes.string(KoreAttribute::Hook)?.map(Into::into),
                    has_domain_values: attributes.has(KoreAttribute::HasDomainValues),
                    collection,
                    range_map,
                    collection_description: None,
                    unit_unresolved: None,
                    shape_without_unit: None,
                    cell_collection: None,
                    instance_of: None,
                };
                let sort = sort_name(name.as_str());
                if sorts.insert(sort.clone(), info).is_some() {
                    return Err(DefinitionError::DuplicateSort(name.clone()));
                }
                if let Some(unnamed) = unnamed_unit {
                    unnamed_units.insert(sort, unnamed);
                }
            }
        }
        reject_builtin_names_with_other_hooks(&sorts)?;
        validate_alias_declarations(ordered, &sorts)?;

        // The compiler errata are out of the theory before anything reads a sentence: no fact,
        // algebraic or stated, comes from one, and none is classified.
        let declarations = errata::Declarations::indexed(definition);
        let left_out = left_out_errata(&declarations, preorder);
        let left_out_positions = left_out
            .iter()
            .map(|left_out| (&*left_out.module, left_out.index))
            .collect::<BTreeSet<_>>();
        let mut algebraic_facts = BTreeMap::<Name, AlgebraicAxioms>::new();
        for module in ordered {
            for (index, sentence) in module.sentences.iter().enumerate() {
                if left_out_positions.contains(&(module.name.as_str(), index)) {
                    continue;
                }
                let kore::Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } = sentence
                else {
                    continue;
                };
                if let Some(facts) = algebraic_axiom_roots(pattern, attributes) {
                    let (facts, roots) = facts.map_err(DefinitionError::Axiom)?;
                    for root in roots {
                        let entry = algebraic_facts.entry(root).or_default();
                        *entry = entry.union(facts);
                    }
                }
            }
        }

        // The facts the written sentences state, each read by its form: every symbol holds its
        // own, and the sentences read as facts are classified as nothing else.
        // A sentence at a named silence is passed the same way: read as no fact, left out of no
        // theory, classified as no rule, and kept on the definition by its position.
        let reading = k_rust_kore::kore::stated_facts::stated_facts_of(
            &declarations,
            ordered.iter().copied(),
        );
        let stated_facts = reading.facts;
        let passed_silences = reading
            .passed
            .into_iter()
            .map(|((module, index), silence)| ((Name::from(module), index), silence))
            .collect::<Vec<(SentenceKey, Silence)>>();
        let stated_sentences = reading
            .read
            .into_iter()
            .map(|(module, index)| (Name::from(module), index))
            .chain(passed_silences.iter().map(|(position, _)| position.clone()))
            .collect::<BTreeSet<SentenceKey>>();
        let mut symbols = BTreeMap::new();
        let mut symbol_labels = BTreeMap::<String, Option<Name>>::new();
        for module in ordered {
            for sentence in &module.sentences {
                let kore::Sentence::SymbolDeclaration {
                    symbol,
                    argument_sorts,
                    result_sort,
                    attributes,
                    ..
                } = sentence
                else {
                    continue;
                };
                if let Ok(Some(label)) = attributes.string(KoreAttribute::Symbol)
                    && !label.is_empty()
                {
                    symbol_labels
                        .entry(label.to_owned())
                        .and_modify(|named| *named = None)
                        .or_insert_with(|| Some(Name::from(symbol.name.as_str())));
                }
                let sort_variables = symbol
                    .sort_parameters
                    .iter()
                    .map(|sort| match sort {
                        kore::Sort::Variable(name) => Ok(Name::from(name.as_str())),
                        kore::Sort::Application { .. } => {
                            Err(DefinitionError::InvalidSortParameter)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                reject_name_duplicates(&sort_variables)?;
                let known = sort_variables.iter().cloned().collect();
                let argument_sorts = argument_sorts
                    .iter()
                    .map(|sort| internalize_sort(sort, &sorts, &known))
                    .collect::<Result<Vec<_>, _>>()?;
                let result_sort = internalize_sort(result_sort, &sorts, &known)?;
                let facts = algebraic_facts
                    .get(symbol.name.as_str())
                    .copied()
                    .unwrap_or_default();
                let name = symbol.name.as_str();
                // An F1 written at less than every instance, over its axiom's sort variables,
                // which stand for any sort there (`StatedSymbolFacts::one_value_at`).
                let one_value_instances = stated_facts
                    .one_value_instances(name)
                    .map(|instance| {
                        let mut variables = BTreeSet::new();
                        for sort in instance {
                            kore_sort_variables(sort, &mut variables);
                        }
                        instance
                            .iter()
                            .map(|sort| internalize_sort(sort, &sorts, &variables))
                            .collect::<Result<Vec<_>, _>>()
                    })
                    .collect::<Result<BTreeSet<_>, _>>()?;
                let stated = StatedSymbolFacts::new(
                    stated_facts.one_value(name),
                    stated_facts.one_way(name),
                    stated_facts
                        .apart_from(name)
                        .into_iter()
                        .map(Name::from)
                        .collect(),
                )
                .with_one_value_instances(one_value_instances);
                let attributes = symbol_attributes(name, attributes, facts, stated)?;
                validate_binder_attribute(&attributes, &argument_sorts, &sorts)?;
                let internal = Arc::new(Symbol {
                    name: symbol.name.as_str().into(),
                    sort_variables,
                    argument_sorts,
                    result_sort,
                    attributes,
                });
                if symbols
                    .insert(Name::from(symbol.name.as_str()), internal)
                    .is_some()
                {
                    return Err(DefinitionError::DuplicateSymbol(symbol.name.clone()));
                }
            }
        }

        resolve_unnamed_units(unnamed_units, &mut sorts, &symbols);
        attach_collection_metadata(definition, &mut sorts, &mut symbols)?;
        attach_cell_collections(definition, &mut sorts, &mut symbols);
        attach_array_constructor(&sorts, &mut symbols);
        // Before any axiom is internalized through a role symbol, which builds a value of the
        // collection sort wherever it is applied.
        reject_collection_role_misfits(ordered, &sorts, &symbols)?;
        let verified = crate::verify::verify_definition(
            ordered,
            &definition.modules,
            &sorts,
            &symbols,
            &aliases,
            &crate::nesting::Aliases(alias_heights),
        )?;
        let deepest = declared.max(verified);
        crate::nesting::with_stack(deepest, || {
            Self::internalize_axioms(
                preorder,
                main_module,
                added,
                ordered,
                sorts,
                symbols,
                aliases,
                &stated_sentences,
                passed_silences,
                deepest,
                hooks,
                left_out,
                plan,
            )
            .map(|mut built| {
                built.top_cell_initializer = written_top_cell_initializer(&definition.attributes);
                built.symbol_labels = symbol_labels;
                built
            })
        })?
    }

    /// The definition of the modules `ordered`, whose declarations have been read into `sorts`,
    /// `symbols`, and `aliases` and verified with its axioms and claims, built from those axioms
    /// and claims. Its patterns and sorts are at most `deepest` levels deep. The modules named in
    /// `added` were each added by an operation of their own ([`Self::internalize_with_added`]).
    #[deny(clippy::wildcard_enum_match_arm)]
    #[allow(clippy::too_many_arguments)]
    fn internalize_axioms(
        preorder: &[&kore::Module],
        main_module: &str,
        added: &BTreeSet<&str>,
        ordered: &[&kore::Module],
        sorts: BTreeMap<Name, SortInfo>,
        mut symbols: BTreeMap<Name, Arc<Symbol>>,
        aliases: BTreeMap<String, AliasDefinition>,
        stated_sentences: &BTreeSet<SentenceKey>,
        passed_silences: Vec<(SentenceKey, Silence)>,
        deepest: usize,
        hooks: k_rust_hooks::HookTable,
        left_out_errata: Vec<LeftOutErratum>,
        plan: ConfluenceLoadPlan<'_>,
    ) -> Result<Self, DefinitionError> {
        let left_out = left_out_errata
            .iter()
            .map(|left_out| (left_out.module.clone(), left_out.index))
            .collect::<BTreeSet<_>>();
        // Every analysis of the load (the critical-pair check behind the value claims, the
        // rewrite rules' definedness) computes facts that proofs read later, so it evaluates only
        // consequences of the definition, whatever scope the caller loads it in
        // (`crate::evaluation`). The load reads no reading mode: it takes no reading of a
        // parameter of KCore's registry, whatever scope the caller loads it in
        // (`crate::open_point`), and answers a load reading as with no run around it.
        let _proof =
            crate::evaluation::EvaluationScope::enter(crate::evaluation::EvaluationMode::Proof);
        let _withholding = crate::open_point::ReadingScope::withholding_outside_runs();
        let mut axioms = Vec::new();
        let mut claims = Vec::new();
        let mut subsorts = Vec::new();
        let mut overloads = Vec::new();
        // The overload pairs whose axiom writes the overload equation itself
        // ([`written_overload_equation`]).
        let mut written_overloads = BTreeSet::new();
        let rule_orders = ordered
            .iter()
            .map(|module| (module.name.as_str(), rule_sentence_indices(module)))
            .collect::<BTreeMap<_, _>>();
        let mut axiom_sentences = Vec::new();
        let mut discharge = Discharge::new(preorder, &aliases);
        // Unfolding is charged to the operation that supplied each axiom: the axioms of the
        // modules given with the definition are unfolded together, within one budget relative to
        // their size, and those of each added module within one relative to its own size.
        let (added_modules, given_modules): (Vec<&kore::Module>, Vec<&kore::Module>) = ordered
            .iter()
            .copied()
            .partition(|module| added.contains(module.name.as_str()));
        let mut given_unfolding = UnfoldingBudget::for_modules(&given_modules);
        let mut added_unfolding = added_modules
            .into_iter()
            .map(|module| {
                (
                    module.name.as_str(),
                    UnfoldingBudget::for_modules(&[module]),
                )
            })
            .collect::<BTreeMap<_, _>>();
        // A module's axioms and claims are its sentences however many import paths reach it, so
        // each module is read once, in the order the main module's imports first reach it.
        for &module in preorder {
            let unfolding = match added_unfolding.get_mut(module.name.as_str()) {
                Some(budget) => budget,
                None => &mut given_unfolding,
            };
            for &index in &rule_orders[module.name.as_str()] {
                if left_out.contains(&(Name::from(module.name.as_str()), index)) {
                    continue;
                }
                let sentence = &module.sentences[index];
                let (target, parameters, pattern, attributes, expand) = match sentence {
                    kore::Sentence::Axiom {
                        parameters,
                        pattern,
                        attributes,
                    } => (&mut axioms, parameters, pattern, attributes, true),
                    kore::Sentence::Claim {
                        parameters,
                        pattern,
                        attributes,
                    } => (&mut claims, parameters, pattern, attributes, false),
                    kore::Sentence::Import { .. }
                    | kore::Sentence::SortDeclaration { .. }
                    | kore::Sentence::SymbolDeclaration { .. }
                    | kore::Sentence::AliasDeclaration { .. } => continue,
                };
                reject_duplicates(parameters)?;
                if let Some((sub, sup)) = subsort_attribute(pattern, attributes, &sorts)? {
                    subsorts.push((sub, sup));
                }
                if let Some(overload) = overload_attribute(attributes)? {
                    if expand && written_overload_equation(pattern, &overload) {
                        written_overloads.insert(overload.clone());
                    }
                    overloads.push(overload);
                }
                let key = (Name::from(module.name.as_str()), index);
                target.push(PendingAxiom {
                    module: module.name.as_str().into(),
                    parameters: parameters.iter().cloned().map(Into::into).collect(),
                    pattern: if expand {
                        // A discharged priority conjunct is `\top` before aliases are unfolded,
                        // so its alias is never unfolded.
                        let written = discharge.discharge(pattern, attributes, &key)?;
                        let expanded =
                            expand_aliases_within(&written, &aliases, unfolding)?.into_owned();
                        axiom_sentences.push(key);
                        expanded
                    } else {
                        (**pattern).clone()
                    },
                    attributes: attributes.clone(),
                });
            }
        }

        // A next axiom (`rule::next_axiom_sides`) is no rule: it is kept aside, by its sides, and
        // read once the rewrite rules are loaded (`Self::check_next_axioms`).
        let mut next_axioms = Vec::new();
        let mut rule_axioms = Vec::new();
        for (axiom, sentence) in axioms.iter().zip(axiom_sentences) {
            // A sentence read as a fact (`stated_facts_of`, on the sentence as written) is a law
            // of the theory the symbols' attributes hold, and no rule: it is classified as
            // nothing else, whatever attributes it carries.
            if stated_sentences.contains(&sentence) {
                continue;
            }
            if let Some(sides) = crate::rule::next_axiom_sides(
                axiom.module.clone(),
                axiom.parameters.clone(),
                &axiom.pattern,
                &axiom.attributes,
            ) {
                next_axioms.push(
                    sides.map_err(|error| DefinitionError::Axiom(error.at_sentence(&sentence)))?,
                );
                continue;
            }
            if let Some(classified) = classify_axiom(
                axiom.module.clone(),
                axiom.parameters.clone(),
                &axiom.pattern,
                &axiom.attributes,
            )
            .map_err(|error| DefinitionError::Axiom(error.at_sentence(&sentence)))?
            {
                rule_axioms.push((classified, sentence));
            }
        }
        let (mut classified_axioms, axiom_sentences): (Vec<_>, Vec<_>) =
            collapse_equal_axioms(rule_axioms).into_iter().unzip();
        let mut sort_graph = build_sort_graph(&sorts, subsorts);
        for (name, info) in &sorts {
            if let Some(cell_collection) = &info.cell_collection {
                sort_graph
                    .mark_cell_collection(cell_collection.instance, Sort::simple(name.clone()));
            }
        }
        if sort_injection_declarations(ordered) > 1 {
            sort_graph.mark_several_sort_injections();
        }
        reject_collection_hook_misfits(ordered, &sorts, &symbols, &sort_graph)?;
        for (greater, lesser) in &overloads {
            if !symbols.contains_key(greater) {
                return Err(DefinitionError::UnknownSymbol(greater.to_string()));
            }
            if !symbols.contains_key(lesser) {
                return Err(DefinitionError::UnknownSymbol(lesser.to_string()));
            }
        }
        let unwritten_overloads = overloads
            .iter()
            .filter(|pair| !written_overloads.contains(*pair))
            .cloned()
            .collect::<Vec<_>>();
        let mut overloads = OverloadGraph::from_relations(overloads)?;
        overloads.close_families(&symbols, &sort_graph);
        overloads.close_written_steps(&written_overloads);
        // A family some of whose overload pairs only the attribute names, with no axiom writing
        // the equation: what relates its terms is K's text (kk:t197-overload-ctor), a reading.
        let attribute_only_families = unwritten_overloads
            .iter()
            .filter_map(|(greater, _)| overloads.family_index(greater))
            .collect::<BTreeSet<_>>();
        // Before any term is built from these symbols: each production carries its family's
        // closure, which work reads where it separates or decomposes an application of it
        // (`SymbolAttributes::overload_family`, kk:t407-overload-uncovered).
        for (name, symbol) in &mut symbols {
            if let Some(closure) = overloads.family(name) {
                let attributes = &mut Arc::make_mut(symbol).attributes;
                attributes.overload_family = Some(closure);
                attributes.overload_family_id = overloads
                    .family_index(name)
                    .map(|index| crate::term::OverloadFamilyKey { index });
                // Per step (k-rust-a8's rulings Q43c, Q48 (a) of 2026-12-04): whether some pair
                // the production is the greater of, or else some pair of its family, only the
                // attribute names.
                attributes.overload_steps = if unwritten_overloads
                    .iter()
                    .any(|(greater, _)| greater == name)
                {
                    crate::term::OverloadStepsWritten::NotAsGreater
                } else if overloads
                    .family_index(name)
                    .is_some_and(|index| attribute_only_families.contains(&index))
                {
                    crate::term::OverloadStepsWritten::AsGreater
                } else {
                    crate::term::OverloadStepsWritten::All
                };
            }
        }
        // Before any term is built from these symbols, as above: each symbol in the scope of
        // kk:t401-inj-ctor-distinct's convention carries the source sorts at which the theory
        // holds it apart from an injection into its result sort
        // (`SymbolAttributes::apart_from_injections`).
        for (name, sources) in t401_scope(ordered, &left_out, &symbols, &sort_graph) {
            if let Some(symbol) = symbols.get_mut(&name) {
                Arc::make_mut(symbol).attributes.apart_from_injections = Arc::new(sources);
            }
        }
        // Before any term is built from these symbols, as above: each symbol
        // kk:t400-ctor-functional's reader's test selects is marked, so that a step whose right
        // side writes an application of one asks the reading its successor's count rests on
        // (`SymbolAttributes::t400_selected`).
        for (name, functional) in t400_scope(ordered, &symbols) {
            if let Some(symbol) = symbols.get_mut(&name) {
                let attributes = &mut Arc::make_mut(symbol).attributes;
                attributes.t400_selected = true;
                attributes.t400_functional = functional;
            }
        }
        // Then the unit of each unit law the theory states at a selected symbol, which that law
        // makes one element under both of t400's readings
        // (`SymbolAttributes::one_element_by_unit_law`).
        for law in k_rust_kore::kore::unit_law::unit_laws_in(ordered) {
            let selected = symbols
                .get(law.symbol)
                .is_some_and(|symbol| symbol.attributes.t400_selected);
            if selected && let Some(unit) = symbols.get_mut(law.unit) {
                Arc::make_mut(unit).attributes.one_element_by_unit_law = true;
            }
        }
        let declared_with = |attribute: KoreAttribute| -> BTreeSet<Name> {
            ordered
                .iter()
                .flat_map(|module| &module.sentences)
                .filter_map(|sentence| match sentence {
                    kore::Sentence::SymbolDeclaration {
                        symbol, attributes, ..
                    } => attributes
                        .has(attribute)
                        .then(|| Name::from(symbol.name.as_str())),
                    kore::Sentence::Import { .. }
                    | kore::Sentence::SortDeclaration { .. }
                    | kore::Sentence::AliasDeclaration { .. }
                    | kore::Sentence::Axiom { .. }
                    | kore::Sentence::Claim { .. } => None,
                })
                .collect()
        };
        let value_productions = declared_with(KoreAttribute::ValueProduction);
        let totals = declared_with(KoreAttribute::Total);
        // Before any term is built from these symbols, as above: an injective symbol of
        // kk:t493's scope that heads the left side of no equation of the theory is one way by
        // the row's default `injectivity-unless-equated`
        // (`SymbolAttributes::one_way_rests_on_injective_attribute`), and a constructor that
        // heads one has no no confusion by kk:t396's default `constructors-unless-equated`
        // (`SymbolAttributes::constructor_equated`). One test serves both rows
        // (`equation_left_heads`): every axiom of the theory counts but the errata left out of
        // it, the sentences read as stated facts, whose forms (`k_rust_kore::kore::stated_facts`)
        // equate no two applications of a symbol, and the simplifications.
        let mut equated = BTreeSet::new();
        // The heads of the equations that carry the axiom attribute `anywhere{}()`, and those of
        // such equations outside kk:t818-kore-anywhere-apart's scope, its (7): one with a
        // requires clause, or one whose sides apply a function or a symbol with an algebraic or
        // overload attribute ([`anywhere_equation_in_apart_scope`]).
        let mut anywhere_heads = BTreeSet::new();
        let mut unscoped_anywhere_heads = BTreeSet::new();
        // The constructors a written no-claim sentence equates with a variable of their sort, of
        // which kk:t396's readings part though no equation's left side is theirs
        // (`SymbolAttributes::equated_with_variable`): the other side of a written equation
        // whose left side is a variable (`variable_side_heads`), and each side of an equality
        // an equation's `ensures` states (`ensures_side_heads`).
        let mut variable_equated = BTreeSet::new();
        // The symbols declared with `unit{}()`, whose unit law `c(K, e()) = K`, `c(e(), K) = K`
        // a convention adds (kk:t100-ctor-unit [ruling.kore] (2)), headed by the symbol, so the
        // default of kk:t396 states no no confusion of it (`SymbolAttributes::unit_law`). At a
        // declaration of another shape than that law's `c : S, S -> S` the law's form is open
        // (the same paragraph); the symbol is marked too, so that no step reads its no
        // confusion as the default's, except where no argument sort is at, above or below the
        // result's, or the unit's sort is at or below no argument sort (no unit law of any form
        // is well sorted there, below).
        let unit_declared = declared_with(KoreAttribute::Unit);
        // The sort of each such symbol's unit where it is read off the declaration: a nullary
        // symbol of the definition with no sort parameter. Elsewhere the unit's sort is unknown
        // and read as possibly fitting an argument.
        let unit_sorts: BTreeMap<Name, Sort> = ordered
            .iter()
            .flat_map(|module| &module.sentences)
            .filter_map(|sentence| match sentence {
                kore::Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } => {
                    let unit = attributes.nullary_symbol(KoreAttribute::Unit).ok()??;
                    let unit = symbols.get(&Name::from(unit))?;
                    unit.sort_variables
                        .is_empty()
                        .then(|| (Name::from(symbol.name.as_str()), unit.result_sort))
                }
                kore::Sentence::Import { .. }
                | kore::Sentence::SortDeclaration { .. }
                | kore::Sentence::AliasDeclaration { .. }
                | kore::Sentence::Axiom { .. }
                | kore::Sentence::Claim { .. } => None,
            })
            .collect();
        // Every equation carrying `anywhere{}()`, and the left heads of the theory's other
        // equations but the `assoc{}()` and `comm{}()` laws, which keep their symbol's root
        // ([`keeps_own_root`]), for the classes of the anywhere equations' side roots
        // ([`anywhere_root_classes`]).
        let mut anywhere_equations = Vec::new();
        let mut other_equation_heads = BTreeSet::new();
        // The overload families some sentence keeps from being clean ([`overload_unclean_by`]),
        // and those with a member carrying an algebraic attribute, whose laws (a convention's)
        // equate its terms with other terms.
        let member_family = |name: &str| overloads.family_index(&Name::from(name));
        let opaque = |name: &str| {
            let name = Name::from(name);
            overloads.family_index(&name).is_none()
                && symbols.get(&name).is_some_and(|symbol| {
                    let attributes = &symbol.attributes;
                    // `declares_constructor` holds of a `sortInjection{}()` declaration too. A
                    // symbol a written sentence states one way (form F3) is injective in every
                    // model.
                    !attributes.declares_constructor()
                        && !attributes.declares_injective()
                        && !attributes.stated_facts().one_way()
                })
        };
        // A side's sort ([`SideSort`]): an application's is its declaration's result sort at the
        // application's sort parameters; an undeclared head, or a sort parameter that is a
        // variable, reaches every member's.
        let side_sort = |side: SideSort<'_>| match side {
            SideSort::Written(sort) => closed_kore_sort(sort),
            SideSort::Applied(applied) => {
                let declared = symbols.get(&Name::from(applied.name.as_str()))?;
                if declared.sort_variables.len() != applied.sort_parameters.len() {
                    return None;
                }
                let substitution = declared
                    .sort_variables
                    .iter()
                    .zip(&applied.sort_parameters)
                    .map(|(variable, sort)| Some((variable.clone(), closed_kore_sort(sort)?)))
                    .collect::<Option<BTreeMap<_, _>>>()?;
                Some(substitute_sort(&declared.result_sort, &substitution))
            }
        };
        // The members and their families, read once: [`overload_unclean_by`] asks at every
        // position of a counted side.
        let members = symbols
            .iter()
            .filter_map(|(name, symbol)| Some((&symbol.result_sort, overloads.family_index(name)?)))
            .collect::<Vec<_>>();
        // A sort is member-reached through the closure of the one-way symbols into it (KCore's
        // ruling Q-O10 of 2026-12-04, OVLTOP-4): where a sentence makes a sort `T` one element,
        // `c(X1) = c(X2)` for a symbol `c : .., S, .. -> T` injective in some reading makes `S`
        // one element too, equating the members' terms at `S` or below though no position of the
        // sentence is at `S`. One way: constructors, injections, hooked symbols (a hook's
        // semantics may be injective), and every symbol injective in some reading, so every
        // symbol `opaque` does not hold of. The sort injections are left out here: a licensed
        // one, `inj{S1,S2}` with `S1` below `S2`, reaches only sorts already below, and an
        // unlicensed one is followed where the text writes it (`written_injections`, a8's
        // ruling 3). A sort parameter
        // of the symbol that is the result sort is read at the sort itself; any other left in an
        // argument reaches every member.
        let sort_injections = declared_with(KoreAttribute::SortInjection);
        let one_way = |name: &Name, symbol: &Symbol| {
            !sort_injections.contains(name) && (!opaque(name) || symbol.attributes.hook.is_some())
        };
        let all_families = || {
            members
                .iter()
                .map(|&(_, family)| family)
                .collect::<Vec<u32>>()
        };
        // Licensed injections need no edge: the closure is already closed down the subsort
        // order. A reached sort `T` counts every member whose result sort is at `T` or below,
        // and every one-way symbol whose result sort is at `T` or below, so `inj{S1,S2}` with
        // `S1` below `S2` (`S2` reached) makes reach only `S1`, whose members and whose symbols'
        // arguments the closure at `S2` already reaches.
        //
        // An instance `inj{A,C}` the text writes with `A` not below `C` is no licensed one, and
        // nothing above reaches `A` from `C` (a8's ruling 3 of 2026-12-04, OVLTOP-4b): `inj` is
        // injective (`sortInjection{}()`), so where `C` (or a sort above it) is one element,
        // `inj{A,C}(a1) = inj{A,C}(a2)` makes `A` one element too. Each such instance written in
        // a sentence of the theory is an edge from `C` to `A` (conservative: whether the
        // instance has elements in a model is not asked). A sort parameter left as a variable
        // at `C` meets every sort, and at `A` reaches every member. Simplifications are not
        // read: they restrict no model, as for the clean check (kompile's parametric `inj`
        // composition among them).
        let mut written_injections = BTreeSet::<(Option<Sort>, Option<Sort>)>::new();
        // Whether some axiom of the theory (a simplification is a claim and restricts no model)
        // writes `\next` or `\rewrites` at a position that is not positive: then no relation of
        // states is inert ([`states_relation_inert`]'s condition (b), a8's item 1 of
        // 2026-12-05, OVLTOP-4c).
        let mut negative_transition = false;
        for module in ordered {
            for sentence in &module.sentences {
                let kore::Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } = sentence
                else {
                    continue;
                };
                if attributes.has(KoreAttribute::Simplification) {
                    continue;
                }
                negative_transition |= !transitions_positive(pattern);
                k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
                    if let kore::Pattern::Application { symbol, .. } = node
                        && sort_injections.contains(&Name::from(symbol.name.as_str()))
                        && let [from, to] = symbol.sort_parameters.as_slice()
                    {
                        let (from, to) = (closed_kore_sort(from), closed_kore_sort(to));
                        if let (Some(from), Some(to)) = (from, to)
                            && sort_graph.check_subsort(&from, &to).unwrap_or(false)
                        {
                            return;
                        }
                        written_injections.insert((from, to));
                    }
                });
            }
        }
        let reached_cache = std::cell::RefCell::new(BTreeMap::<Sort, Vec<u32>>::new());
        let reached_families = |sort: Sort| -> Vec<u32> {
            if let Some(found) = reached_cache.borrow().get(&sort) {
                return found.clone();
            }
            let mut reached = BTreeSet::from([sort]);
            let mut work = vec![sort];
            let mut every = false;
            'closure: while let Some(target) = work.pop() {
                for (name, symbol) in &symbols {
                    if !one_way(name, symbol) {
                        continue;
                    }
                    let arguments = if let SortNode::Variable(parameter) = symbol.result_sort.node()
                    {
                        let at_target = BTreeMap::from([(parameter.clone(), target)]);
                        symbol
                            .argument_sorts
                            .iter()
                            .map(|argument| substitute_sort(argument, &at_target))
                            .collect::<Vec<_>>()
                    } else if sort_graph
                        .check_subsort(&symbol.result_sort, &target)
                        .unwrap_or(true)
                    {
                        symbol.argument_sorts.clone()
                    } else {
                        continue;
                    };
                    for argument in arguments {
                        if argument.has_variable() {
                            every = true;
                            break 'closure;
                        }
                        if reached.insert(argument) {
                            work.push(argument);
                        }
                    }
                }
                for (from, to) in &written_injections {
                    if to.is_some_and(|to| !sort_graph.check_subsort(&to, &target).unwrap_or(true))
                    {
                        continue;
                    }
                    let Some(from) = from else {
                        every = true;
                        break 'closure;
                    };
                    if reached.insert(*from) {
                        work.push(*from);
                    }
                }
            }
            let families = if every {
                all_families()
            } else {
                members
                    .iter()
                    .filter(|(result_sort, _)| {
                        reached
                            .iter()
                            .any(|sort| sort_graph.check_subsort(result_sort, sort).unwrap_or(true))
                    })
                    .map(|&(_, family)| family)
                    .collect()
            };
            reached_cache.borrow_mut().insert(sort, families.clone());
            families
        };
        let members_below = |side: SideSort<'_>| match side_sort(side) {
            Some(sort) => reached_families(sort),
            // A sort variable ranges over every sort, the members' among them.
            None => all_families(),
        };
        let mut unclean_families = symbols
            .iter()
            .filter(|(_, symbol)| !symbol.attributes.algebraic_axioms().is_empty())
            .filter_map(|(name, _)| overloads.family_index(name))
            .collect::<BTreeSet<_>>();
        // The axioms the clean check reads, read once `equated` is complete (which symbols are
        // injective in every reading rests on it), and for each symbol the positions of those
        // that apply it and are no relation of states asserting nothing (such a rewrite gives no
        // symbol a value; any other may, a8's ruling 2 of 2026-12-04), for
        // [`left_inverse_equation`].
        let mut clean_check = Vec::<(&kore::Pattern, &kore::Attributes)>::new();
        let mut applying_sentences = BTreeMap::<Name, Vec<usize>>::new();
        // The symbols of exactly one value at every argument, whose applications over nonempty
        // arguments are nonempty: a relation of states whose next state is built of them
        // asserts nothing ([`states_relation_inert`], a8's ruling 2 of 2026-12-04, OVLTOP-4b).
        //
        // Condition (c) (a8's item 1 of 2026-12-05, OVLTOP-4c): only the at least one value is
        // used, and it comes from a written sentence or from what every reading states, never
        // from one reading. `exactly_one_value` holds of a symbol whose written one-value
        // sentence (form F1) states it; of `function{}()` beside `total{}()`
        // (kk:t465-total-with-function, settled); and of a declared constructor or injection,
        // whose application at arguments with values has at least one value under both readings
        // of kk:t400-ctor-functional (its reason (2), the part (5) says both share), at every
        // `constructor{}()` symbol under every reading of kk:t396-ctor-attribute-alone (its
        // reason (5)) where no written no-claim sentence gives its term no value, and at a sort
        // injection by its class, which embeds each element of its source sort as one element
        // (`SymbolAttributes::one_value_without_instance_sentences`; kompile writes the subsort
        // sentence `\exists V. V = inj{S1,S2}(X)` too).
        //
        // A written no-claim sentence that gives a constructor term no value does not make the
        // constructor counted here (a8's ruling 2 of 2026-12-05, OVLTOP-4d): constructors stay
        // surely nonempty, since kk:t400-ctor-functional's at-least part holds under each of its
        // readings, so beside such a sentence the text has no model, and the whole text answers
        // `nomodel` before any run's finals (`k_rust::whole_text`, form `written-no-value`,
        // `no_value_sentences`). That form reads a symbol t400's reader's test selects or whose
        // one-value sentence is written. A `constructor{}()` symbol the test does not select
        // (`kseq`/`dotk` at `SortK`, `anywhere{}()`, sort parameters) with no written one-value
        // sentence, whose at-least part is kk:t396-ctor-attribute-alone's (5) alone and yields
        // to such a sentence under its `stated-laws-only` (its (7)), and an injection, are not
        // taken as nonempty there: such a sentence is refused at the whole text in both modes
        // (form `written-no-value-residue`, a8's ruling 1 of 2026-12-05), so no run's finals
        // stand beside it, and this check may keep taking the constructor as nonempty.
        //
        // `total` does not hold where the one value rests on `functional{}()` alone
        // (kk:t397-functional-attribute-alone's reading `functional-axiom`) or on
        // `injective{}()` alone (kk:t493-injective-attribute-alone, a plain symbol here): a
        // next state built of such a symbol is counted, its reading not taken. Such a symbol's
        // attributes state no one value from the moment they are built
        // ([`functional_attribute_alone`], marked in [`symbol_attributes`]), so
        // `exactly_one_value` does not hold of it here.
        let total = |name: &str| {
            symbols
                .get(&Name::from(name))
                .is_some_and(|symbol| symbol.attributes.exactly_one_value())
        };
        let inert = Inertness {
            total: &total,
            negative_transition,
        };
        let mut naming_sentences = BTreeMap::<Name, Vec<&kore::Pattern>>::new();
        for module in ordered {
            for (index, sentence) in module.sentences.iter().enumerate() {
                let position: SentenceKey = (Name::from(module.name.as_str()), index);
                if left_out.contains(&position) {
                    continue;
                }
                // Every axiom naming a symbol, a fact or a `simplification{}()` one too, but a
                // relation of states asserting nothing (a8's ruling (i) of 2026-12-05,
                // OVLTOP-4d): what [`premise_exempt_heads`] reads.
                if let kore::Sentence::Axiom { pattern, .. } = sentence {
                    let mut body = &**pattern;
                    while let kore::Pattern::Forall { body: inner, .. } = body {
                        body = inner;
                    }
                    if !(relates_states(body) && states_relation_inert(body, inert)) {
                        let mut named = BTreeSet::new();
                        k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
                            if let kore::Pattern::Application { symbol, .. }
                            | kore::Pattern::AssociativeApplication { symbol, .. } = node
                            {
                                named.insert(Name::from(symbol.name.as_str()));
                            }
                        });
                        for name in named {
                            naming_sentences.entry(name).or_default().push(&**pattern);
                        }
                    }
                }
                if stated_sentences.contains(&position) {
                    continue;
                }
                if let kore::Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } = sentence
                    && !attributes.has(KoreAttribute::Simplification)
                {
                    let mut body = &**pattern;
                    while let kore::Pattern::Forall { body: inner, .. } = body {
                        body = inner;
                    }
                    if !(relates_states(body) && states_relation_inert(body, inert)) {
                        let mut applied = BTreeSet::new();
                        k_rust_kore::kore::walk::for_each_post_order(pattern, |node| {
                            if let kore::Pattern::Application { symbol, .. }
                            | kore::Pattern::AssociativeApplication { symbol, .. } = node
                            {
                                applied.insert(Name::from(symbol.name.as_str()));
                            }
                        });
                        for name in applied {
                            applying_sentences
                                .entry(name)
                                .or_default()
                                .push(clean_check.len());
                        }
                    }
                    clean_check.push((&**pattern, attributes));
                    equation_left_heads(pattern, &mut equated);
                    variable_side_heads(pattern, &mut variable_equated);
                    ensures_side_heads(pattern, &mut variable_equated);
                    if attributes.has(KoreAttribute::Anywhere) {
                        anywhere_equations.push(&**pattern);
                        if !anywhere_equation_in_apart_scope(pattern, &symbols) {
                            equation_left_heads(pattern, &mut unscoped_anywhere_heads);
                        } else {
                            equation_left_heads(pattern, &mut anywhere_heads);
                        }
                    } else if !keeps_own_root(pattern, attributes) {
                        equation_left_heads(pattern, &mut other_equation_heads);
                    }
                }
            }
        }
        // A declaration carrying `assoc{}()`, `comm{}()` or `idem{}()`, a symbol or hooked-symbol
        // sentence, is the key of a convention that adds the law to the theory, whatever axioms
        // the text writes (kk:t406-ctor-algebraic-attribute [ruling.kore] (5)): at `c : S, S -> S`
        // `c(c(K1, K2), K3) = c(K1, c(K2, K3))`, `c(K1, K2) = c(K2, K1)` and
        // `\ceil(c(K, K)) -> c(K, K) = K`, each with an application of the symbol as its left
        // side. So the symbol heads an equation of the theory, as a written law's does. At a
        // declaration of another shape the law's form is open (the same paragraph); the symbol
        // is counted too, so that no step reads its no confusion or its injectivity as a default
        // that rests on its heading none.
        equated.extend(
            [
                KoreAttribute::Assoc,
                KoreAttribute::Comm,
                KoreAttribute::Idem,
            ]
            .into_iter()
            .flat_map(declared_with),
        );
        // A symbol injective in every reading, through which [`left_inverse_equation`] reads a
        // premise's pattern: one a written sentence states one way (form F3), which holds in
        // every model; an injection at a licensed pair, `inj{S1,S2}` with `S1` a proper subsort
        // of `S2` (kk:t399-inj-coherence-convention (1), (3), closed transitively as
        // kk:t298-inj-triangle-chains reads the chains); or a declared constructor of which
        // every reading of kk:t396-ctor-attribute-alone states injectivity: no overload member
        // (no reading states a member's no confusion, its [ruling.kore] (4)), no algebraic or
        // `unit{}()` law, no hook or collection, heading no equation's left side and equated
        // with no variable (where the readings part, its [ruling] reason (4)). `kseq` is such a constructor in
        // every kompiled text. An equation that heads the injection or the symbol counts against
        // either.
        let injective = |symbol: &kore::Symbol| {
            let name = Name::from(symbol.name.as_str());
            let declared = symbols.get(&name);
            if declared.is_some_and(|declared| declared.attributes.stated_facts().one_way()) {
                return true;
            }
            if equated.contains(&name) || variable_equated.contains(&name) {
                return false;
            }
            if sort_injections.contains(&name) {
                return match symbol.sort_parameters.as_slice() {
                    [from, to] => match (closed_kore_sort(from), closed_kore_sort(to)) {
                        (Some(from), Some(to)) => {
                            from != to && sort_graph.check_subsort(&from, &to).unwrap_or(false)
                        }
                        _ => false,
                    },
                    _ => false,
                };
            }
            declared.is_some_and(|declared| {
                let attributes = &declared.attributes;
                attributes.declares_constructor()
                    && attributes.is_constructed()
                    && overloads.family_index(&name).is_none()
                    && attributes.algebraic_axioms().is_empty()
                    && !unit_declared.contains(&name)
                    && attributes.hook.is_none()
                    && attributes.collection.is_none()
            })
        };
        // The sort of a no-junk sentence, a `constructor{}()` axiom (or a no-junk listing
        // whatever its attributes, [`crate::rule::no_junk_listing`]) whose pattern is an `\or` of
        // generators (each under its `\exists` prefix), where they are not complete (KCore's
        // ruling, 2026-12-04, OVLCLEAN-5). Complete, they list every symbol of the sort that
        // declares `constructor{}()` or is an overload member; for every proper subsort, an
        // injection from it or from a sort between it and the sort (an injection from below
        // reaches the sort through the one listed, kk:t298-inj-triangle-chains); and, at a sort
        // with a hook or domain values, every element, which only an alternative that is a bare
        // variable lists. A sort with a sort variable is not checked: counted.
        let incomplete_no_junk = |pattern: &kore::Pattern| -> Option<kore::Sort> {
            let mut body = pattern;
            while let kore::Pattern::Forall { body: inner, .. } = body {
                body = inner;
            }
            let kore::Pattern::Or { sort, .. } = body else {
                return None;
            };
            // TODO(OVLCLEAN-6, a8 2026-12-04: kept, a precision gap): a no-junk at a sort with
            // a sort variable is counted incomplete without its generators being checked, so it
            // makes unclean every family with a member at some sort (`members_below` of a
            // variable). Checking the generators per instance of the parameter would keep a
            // complete parametric no-junk from making any family unclean.
            let Some(closed) = closed_kore_sort(sort) else {
                return Some(sort.clone());
            };
            let mut alternatives = Vec::new();
            flatten_or(body, &mut alternatives);
            let mut listed = BTreeSet::new();
            let mut sources = Vec::new();
            for alternative in alternatives {
                let mut generator = alternative;
                while let kore::Pattern::Exists { body, .. } = generator {
                    generator = body;
                }
                if matches!(generator, kore::Pattern::Variable(_)) {
                    return None;
                }
                if let kore::Pattern::Application { symbol, .. }
                | kore::Pattern::AssociativeApplication { symbol, .. } = generator
                {
                    let name = Name::from(symbol.name.as_str());
                    if sort_injections.contains(&name) {
                        if let [from, _] = symbol.sort_parameters.as_slice() {
                            sources.extend(closed_kore_sort(from));
                        }
                    } else {
                        listed.insert(name);
                    }
                }
            }
            let kore::Sort::Application { name, .. } = sort else {
                return Some(sort.clone());
            };
            let hooked = sorts
                .get(&Name::from(name.as_str()))
                .is_none_or(|info| info.hook.is_some() || info.has_domain_values);
            // A symbol whose result sort is a sort variable has an instance of result `closed`
            // (VARCTOR; KCore, 2026-12-05: a generator of variable result counts per instance),
            // a generator there where it is one: a constructor or a member left unlisted leaves
            // the sentence incomplete as one of result `closed` does. Read without its instance,
            // the sentence would count as complete and equate nothing it may equate.
            let generator_left_out = symbols.iter().any(|(name, symbol)| {
                (symbol.result_sort == closed || symbol.result_sort.as_variable().is_some())
                    && !sort_injections.contains(name)
                    && (symbol.attributes.declares_constructor()
                        || overloads.family_index(name).is_some())
                    && !listed.contains(name)
            });
            let below =
                |sub: &Sort, sup: &Sort| sort_graph.check_subsort(sub, sup).unwrap_or(false);
            let subsort_left_out = sort_graph
                .closures()
                .filter(|(supersort, _)| *supersort.sort() == closed)
                .flat_map(|(_, subsorts)| subsorts)
                .map(|sub| *sub.sort())
                .filter(|sub| *sub != closed)
                .any(|sub| {
                    !sources.iter().any(|source| {
                        *source != closed && below(&sub, source) && below(source, &closed)
                    })
                });
            (hooked || generator_left_out || subsort_left_out).then(|| sort.clone())
        };
        // The heads whose equations' right sides are uses (KCore's ruling of 2026-12-04,
        // OVLCLEAN-7): declared functions injective in no reading, with no hook and no
        // algebraic or unit law, whose equations clash pairwise by written apartness.
        let functions = declared_with(KoreAttribute::Function);
        let eligible = |name: &str| {
            let key = Name::from(name);
            opaque(name)
                && functions.contains(&key)
                && !unit_declared.contains(&key)
                && symbols.get(&key).is_some_and(|symbol| {
                    symbol.attributes.hook.is_none()
                        && symbol.attributes.algebraic_axioms().is_empty()
                })
        };
        let written_apart = |left: &str, right: &str| {
            symbols
                .get(&Name::from(left))
                .is_some_and(|symbol| symbol.attributes.stated_facts().apart_from(right))
        };
        let UseHeads {
            reach: uses,
            ranked,
        } = right_side_use_heads(
            &clean_check,
            &eligible,
            &injective,
            &written_apart,
            &member_family,
        );
        // The heads beside whose equations a spine premise is exempt (KCore's rule of
        // 2026-12-05, OVLTOP-4d), with the readings their right sides' one value rests on.
        let exempt_heads = premise_exempt_heads(&ranked, &naming_sentences, &total, &|name| {
            symbols
                .get(&Name::from(name))
                .map(|symbol| &symbol.attributes)
        });
        let premise_exempt = |claim: &kore::Pattern| premise_exempt_claim(claim, &exempt_heads);
        let mut clean_rests = BTreeMap::<u32, WrittenSelectedCount>::new();
        // Where a counted side's walk stops (KCore's ruling Q-O8, OVLTOP-3b): at the arguments
        // of a symbol injective in no reading (`opaque`: no constructor or injection, no
        // `injective{}()`, no written one-way sentence; a declared function or an anywhere
        // production without those), with no hook, whose values carry no equality down. With
        // no member, no side counts, and the set is not needed.
        //
        // KCore's ruling Q-O11 (2026-12-04, OVLTOP-4) closes `opaque` over the conventions: a
        // symbol carrying `unit{}()` or `idem{}()` does not stop, its law relating its
        // application to an argument (`f(x, e) = x`, `f(x, x) = x`), which carries an equality
        // down (`f(Y1, e) = f(Y2, e)` gives `Y1 = Y2`); `assoc{}()` and `comm{}()` keep the
        // symbol on top and pass. Every other sentence naming the symbol is read by
        // [`carrying_candidates`].
        let idem_declared = declared_with(KoreAttribute::Idem);
        let stop_candidate = |name: &str| {
            let key = Name::from(name);
            opaque(name)
                && !unit_declared.contains(&key)
                && !idem_declared.contains(&key)
                && symbols.get(&key).is_some_and(|symbol| {
                    symbol.attributes.hook.is_none()
                        && symbol.attributes.algebraic_axioms().keeps_root()
                })
        };
        let carrying = if members.is_empty() {
            BTreeSet::new()
        } else {
            carrying_candidates(
                &clean_check,
                &stop_candidate,
                &|sort| !members_below(sort).is_empty(),
                inert,
            )
        };
        let stops = |name: &str| stop_candidate(name) && !carrying.contains(&Name::from(name));
        // Each left inverse whose head no other sentence applies but its exact domain, and those
        // exact domains: the two state no equality of two members' terms together
        // ([`LeftInverse::exact_domain`]; KCore's ruling OVLCLEAN-4).
        let mut left_inverses = BTreeSet::<usize>::new();
        let mut inverse_domains = BTreeSet::<usize>::new();
        for (position, &(pattern, _)) in clean_check.iter().enumerate() {
            let Some(inverse) = left_inverse_equation(pattern, &member_family, &injective) else {
                continue;
            };
            let others = applying_sentences
                .get(&Name::from(inverse.head))
                .into_iter()
                .flatten()
                .copied()
                .filter(|other| *other != position)
                .collect::<Vec<_>>();
            if others
                .iter()
                .all(|&other| inverse.exact_domain(clean_check[other].0))
            {
                left_inverses.insert(position);
                inverse_domains.extend(others);
            }
        }
        for (position, &(pattern, attributes)) in clean_check.iter().enumerate() {
            // Paired with [`overload_unclean_by`]'s exemption, which selects by the one no-junk
            // predicate ([`crate::rule::no_junk_listing`]) whatever the axiom's attributes: every
            // axiom it exempts is checked here too.
            if (attributes.has(KoreAttribute::Constructor)
                || crate::rule::no_junk_listing(pattern, attributes).is_some())
                && let Some(sort) = incomplete_no_junk(pattern)
            {
                unclean_families.extend(members_below(SideSort::Written(&sort)));
            }
            overload_unclean_by(
                pattern,
                attributes,
                &member_family,
                &opaque,
                &stops,
                &members_below,
                inert,
                if left_inverses.contains(&position) {
                    InverseRole::Equation
                } else if inverse_domains.contains(&position) {
                    InverseRole::ExactDomain
                } else {
                    InverseRole::None
                },
                &uses,
                &premise_exempt,
                &mut unclean_families,
                &mut clean_rests,
            );
        }
        // Before the anywhere equations' roots are read, which key a clean family's
        // applications apart from an unclean one's (`term::head::ArgumentRoots::Overloaded`).
        for (name, symbol) in &mut symbols {
            if let Some(family) = overloads.family_index(name)
                && !unclean_families.contains(&family)
            {
                let attributes = &mut Arc::make_mut(symbol).attributes;
                attributes.overload_family_clean = true;
                // The readings the verdict rests on (a8's ruling (ii) of 2026-12-05,
                // OVLTOP-4d), asked only where it is used.
                attributes.overload_family_clean_rests =
                    clean_rests.get(&family).copied().unwrap_or_default();
            }
        }
        let anywhere_roots =
            anywhere_root_classes(&anywhere_equations, &symbols, &other_equation_heads);
        for (name, symbol) in &mut symbols {
            if let Some(roots) = anywhere_roots.get(name) {
                Arc::make_mut(symbol).attributes.anywhere_roots = *roots;
            }
            if symbol.attributes.declares_injective() && !equated.contains(name) {
                Arc::make_mut(symbol).attributes.injective_unequated = true;
            }
            if anywhere_heads.contains(name) && !unscoped_anywhere_heads.contains(name) {
                Arc::make_mut(symbol).attributes.anywhere_equated = true;
            }
            if symbol.attributes.declares_constructor()
                && symbol.attributes.is_constructed()
                && equated.contains(name)
            {
                Arc::make_mut(symbol).attributes.constructor_equated = true;
            }
            if symbol.attributes.declares_constructor()
                && symbol.attributes.is_constructed()
                && variable_equated.contains(name)
            {
                Arc::make_mut(symbol).attributes.equated_with_variable = true;
            }
            if symbol.attributes.declares_constructor()
                && symbol.attributes.is_constructed()
                && unit_declared.contains(name)
            {
                // A unit is an operand that leaves the other operand as it is, so a unit law
                // equates the symbol applied with the unit in one argument position with the
                // operand in another, both sides of the result sort, and an argument of sort A
                // takes a pattern of A or, through `inj`, of a sort below A (kk:t100-ctor-unit
                // [ruling.kore] (2)(i), KCore 2026-12-04 and its second read). So the law needs
                // an argument sort the operand reaches, the result's or one above it, as at
                // `c : U, U -> T` with `T < U`, where `c(inj{T, U}(K:T), inj{T, U}(e())) = K:T`
                // is well sorted ((2)(ii)), and one at or above the unit's. Where no argument
                // sort is related to the result's, as at an optional cell's
                // `<c> : CCell's children -> CCell` with `unit{}(.CCell)`, or the unit's sort is
                // at or below no argument sort, no sentence of the concept is well sorted, and
                // the convention heads none at the symbol: the default of kk:t396 keeps its no
                // confusion, which it alone gives there (the written no-confusion sentences of a
                // symbol with `unit{}()` are errata, kk:t100-ctor-unit [ruling.kore] (4)), so a
                // step that rests on it asks the row (`equated_with_variable`'s ground). An
                // argument sort below the result's, none at or above it, is read as possibly
                // heading one too, as is a parametric declaration or a unit whose sort is not
                // read off the declaration.
                let parametric = !symbol.sort_variables.is_empty();
                let operand_sorted = symbol.argument_sorts.iter().any(|argument| {
                    sort_graph
                        .check_subsort(&symbol.result_sort, argument)
                        .unwrap_or(true)
                        || sort_graph
                            .check_subsort(argument, &symbol.result_sort)
                            .unwrap_or(true)
                });
                let unit_fits = unit_sorts.get(name).is_none_or(|unit| {
                    symbol
                        .argument_sorts
                        .iter()
                        .any(|argument| sort_graph.check_subsort(unit, argument).unwrap_or(true))
                });
                let attributes = &mut Arc::make_mut(symbol).attributes;
                if parametric || (operand_sorted && unit_fits) {
                    attributes.unit_law = true;
                } else {
                    attributes.equated_with_variable = true;
                }
            }
        }
        // Once each symbol's class is final, and before the sides' arguments are read: each
        // member of a bounded class carries the sources of the injections apart from the whole
        // class under `congruence-apart` (`SymbolAttributes::class_apart_from_injections`).
        let class_sources = anywhere_class_sources(
            &symbols,
            &t401_scope_excluding(
                ordered,
                &left_out,
                &symbols,
                &sort_graph,
                // `anywhere{}()` set aside: under `congruence-apart` the anywhere equations are
                // the only further source of equality, and the class accounts for them. A
                // written `function{}()` stays excluded as written: t401's test is read from
                // the written text alone ([ruling.kore] (4); k-rust-a8's ruling of 2026-12-03).
                &T401_EXCLUDED
                    .into_iter()
                    .filter(|key| !matches!(key, KoreAttribute::Anywhere))
                    .collect::<Vec<_>>(),
            ),
            &value_productions,
        );
        for symbol in symbols.values_mut() {
            if let AnywhereRoots::Class { class, .. } = symbol.attributes.anywhere_roots
                && let Some(sources) = class_sources.get(&class)
            {
                Arc::make_mut(symbol).attributes.class_apart_from_injections = sources.clone();
            }
        }
        // Once each symbol's class and role are final: the sides' arguments are read by them.
        let anywhere_steps = anywhere_steps(&anywhere_equations, &symbols, &other_equation_heads);
        let load_readings = load_readings(
            &value_productions,
            &totals,
            &symbols,
            &overloads,
            &classified_axioms,
        );
        let impure_symbols = declared_with(KoreAttribute::Impure);
        let builtin_domain_kinds =
            BuiltinSort::ALL.map(|builtin| domain_kind_in(&sorts, &Sort::builtin(builtin)));
        // Bound here, when the definition is built: every hook evaluation of the load's
        // analyses below already reads this table. A symbol the table serves may not declare a
        // law of its function (`injective`, an overload): the provider does not state it.
        let hooks = crate::hook_table::HookHost::bind(hooks, symbols.values(), &overloads)?;
        let open_rule_orders = crate::rule_order::open_rule_orders(&classified_axioms, &sorts);
        let order_point_heads = crate::rule_order::order_point_heads(&classified_axioms);
        // The premises of the `owise` function equations, read against their functions' other
        // equations (`owise_premise`): discharged by the function's order, or evaluated as
        // written. Each `owise` equation beside a non-executable sibling its premise does not
        // name keeps that sibling's left-hand side (`rule::NonexecutableSiblings`).
        let nonexecutable_marks = crate::owise_premise::read_premises(&mut classified_axioms);
        let mut result = Self {
            identity: DefinitionIdentity::fresh(),
            main_module: main_module.into(),
            modules: ordered
                .iter()
                .map(|module| Name::from(module.name.as_str()))
                .collect(),
            sorts: Arc::new(sorts),
            symbols,
            // The caller sets them from the declarations it read (`internalize_modules`).
            symbol_labels: BTreeMap::new(),
            aliases,
            sort_graph,
            overloads,
            axioms,
            top_cell_initializer: None,
            left_out_errata,
            open_rule_orders,
            order_point_heads,
            classified_axioms,
            passed_silences,
            claims,
            reachability_claims: Vec::new(),
            rewrite_theory: RewriteTheory::new(),
            function_theory: Theory::new(),
            simplification_theory: Theory::new(),
            predicate_simplification_theory: PredicateTheory::new(),
            predicate_theory_by_connective: FxHashMap::default(),
            ceil_theory: Theory::new(),
            load_readings,
            value_productions,
            impure_symbols,
            console_reach: crate::deferred::ConsoleReach::default(),
            selector_contracts: OnceLock::new(),
            map_observations: OnceLock::new(),
            list_observations: OnceLock::new(),
            product_observations: OnceLock::new(),
            unread_cells: OnceLock::new(),
            finite_sort_constructors: BTreeMap::new(),
            builtin_domain_kinds,
            kvar_sorts: OnceLock::new(),
            inhabited_sorts: OnceLock::new(),
            value_claims: crate::confluence::ValueClaims::withheld(),
            all_value_claims: OnceLock::new(),
            load_record: Vec::new(),
            load_provided_hooks: crate::provided_hooks::ProvidedHooks::new(),
            discharge_counts: DischargeCounts::default(),
            term_equation_in_predicate_theory: false,
            declares_claims: false,
            ceil_claim_heads: BTreeSet::new(),
            unlicensed_ceil_axioms: Vec::new(),
            anywhere_steps,
            deepest,
            #[cfg(feature = "check-normal-forms")]
            normal_form_catalog: OnceLock::new(),
            hooks,
        };
        // A non-executable sibling an `owise` equation's premise does not name is internalized
        // for its left-hand side alone, and kept beside that equation; it is never applied.
        let nonexecutable = nonexecutable_marks
            .iter()
            .map(|(&owise, siblings)| {
                let mut kept = crate::rule::NonexecutableSiblings {
                    rules: Vec::new(),
                    unread: false,
                };
                for &sibling in siblings {
                    match internalize_axiom(
                        &result,
                        &result.classified_axioms[sibling],
                        &axiom_sentences[sibling],
                    ) {
                        Ok(rules) => {
                            for rule in rules {
                                if let InternalizedRule::Term(RuleKind::Function, mut rule) = rule {
                                    rule.computed_attributes.left_side_key =
                                        crate::matching::LeftSideKey::of(&result, &rule.lhs);
                                    kept.rules.push(Arc::new(rule));
                                }
                            }
                        }
                        Err(_) => kept.unread = true,
                    }
                }
                (owise, Arc::new(kept))
            })
            .collect::<BTreeMap<_, _>>();
        let rules = result
            .classified_axioms
            .iter()
            .zip(axiom_sentences)
            .enumerate()
            .filter(|(_, (axiom, _))| match axiom {
                ClassifiedAxiom::Rewrite { attributes, .. }
                | ClassifiedAxiom::Function { attributes, .. }
                | ClassifiedAxiom::Simplification { attributes, .. }
                | ClassifiedAxiom::Ceil { attributes, .. } => attributes.executable,
            })
            .map(|(index, (axiom, sentence))| {
                let mut rules = internalize_axiom(&result, axiom, &sentence)?;
                let ranked_after_siblings = matches!(
                    axiom,
                    ClassifiedAxiom::Function {
                        premise: Some(crate::rule::EquationPremise {
                            reading: crate::rule::PremiseReading::Discharged {
                                after_siblings: true
                            },
                            ..
                        }),
                        ..
                    }
                );
                let owise_premise = matches!(
                    axiom,
                    ClassifiedAxiom::Function {
                        premise: Some(_),
                        attributes,
                        ..
                    } if attributes.numbers.owise
                );
                let siblings = nonexecutable.get(&index);
                for rule in &mut rules {
                    if let InternalizedRule::Term(RuleKind::Function, rule) = rule {
                        rule.computed_attributes.ranked_after_siblings = ranked_after_siblings;
                        rule.computed_attributes.owise_premise = owise_premise;
                        rule.computed_attributes.nonexecutable_siblings = siblings.cloned();
                    }
                }
                Ok(rules)
            })
            .collect::<Result<Vec<_>, DefinitionError>>()?
            .into_iter()
            .flatten();
        let mut predicate_rules = Vec::new();
        for rule in rules {
            match rule {
                InternalizedRule::Term(RuleKind::Rewrite, rule) => {
                    result.declares_claims |= rule.attributes.preserves_definedness;
                    let index = rule_index(&result, &rule.lhs);
                    // A key read from a domain value an open literal may have put there is
                    // widened; a left-hand side holding none is keyed the same in every model.
                    let index = if rule.computed_attributes.open_literal_in_lhs {
                        index.reading_no_value()
                    } else {
                        index
                    };
                    insert_rewrite_theory(&mut result.rewrite_theory, rule, index);
                }
                InternalizedRule::Term(kind, mut rule) => {
                    // The two theories the term scan selects from (`simplify::scan`): their
                    // equations are keyed by what their left-hand sides' arguments state.
                    if matches!(kind, RuleKind::Function | RuleKind::Simplification) {
                        rule.computed_attributes.left_side_key =
                            crate::matching::LeftSideKey::of(&result, &rule.lhs);
                    }
                    // A symbol whose one value rests on `functional{}()` alone claims it in the
                    // reading `functional-axiom` of kk:t397-functional-attribute-alone: the claim
                    // is checked, and the check asks the reading where it uses the one value
                    // (`simplify::is_total_application`), so a strict run stops there rather
                    // than give the application's `\bottom` as if no claim were made.
                    result.declares_claims |=
                        matches!(kind, RuleKind::Function | RuleKind::Simplification)
                            && matches!(
                                rule.lhs.kind(),
                                TermKind::Application { symbol, .. }
                                    if symbol.attributes.is_total_function()
                                        || (symbol.attributes.is_computed()
                                            && symbol
                                                .attributes
                                                .one_value_rests_on_functional_axiom())
                            );
                    let theory = match kind {
                        RuleKind::Function => &mut result.function_theory,
                        RuleKind::Simplification => &mut result.simplification_theory,
                        RuleKind::Ceil => &mut result.ceil_theory,
                        RuleKind::Rewrite => unreachable!("rewrite handled above"),
                    };
                    insert_theory(theory, rule);
                }
                InternalizedRule::Predicate(rule) => predicate_rules.push(rule),
                InternalizedRule::UnlicensedCeil(axiom) => {
                    result.unlicensed_ceil_axioms.push(axiom);
                }
            }
        }
        // Mark a sole unconditional, linear-LHS single-entry AC commutative equation in its
        // unoverloaded symbol's minimum-rank priority group (when no catch-all equation exists and
        // every other rule in that minimum-rank group is an empty-collection base case at the same
        // collection argument) so concrete ground evaluation can take the `O(log n)`
        // first-matching-entry fast path.
        let offered_everywhere = [TermIndex::Variable, TermIndex::And]
            .iter()
            .any(|index| result.function_theory.contains_key(index));
        if !offered_everywhere {
            let mut fast_targets: Vec<(Name, usize)> = Vec::new();
            for (index, groups) in &result.function_theory {
                let TermIndex::Symbol(sym_name) = index else {
                    continue;
                };
                if result.overloads.is_overloaded(sym_name) {
                    continue;
                }
                let Some(min_rules) = groups.values().next() else {
                    continue;
                };
                let mut sole_ac: Option<(usize, usize, bool)> = None;
                let mut multiple_ac = false;
                for (idx, rule) in min_rules.iter().enumerate() {
                    if let Some((col_idx, is_map)) =
                        crate::confluence::ac_self_pairs::is_unconditional_commutative_ac_rule(
                            &result, rule,
                        )
                    {
                        if sole_ac.is_some() {
                            multiple_ac = true;
                            break;
                        }
                        sole_ac = Some((idx, col_idx, is_map));
                    }
                }
                let Some((ac_idx, col_idx, is_map)) = sole_ac else {
                    continue;
                };
                if multiple_ac {
                    continue;
                }
                // Every sibling rule at the same minimum rank must be an empty-collection base
                // case at `(col_idx, is_map)` so no overlapping non-commutative rule can conflict.
                let siblings_ok = min_rules.iter().enumerate().all(|(idx, rule)| {
                    idx == ac_idx
                        || crate::confluence::ac_self_pairs::is_empty_collection_rule_at(
                            rule, col_idx, is_map,
                        )
                });
                if siblings_ok {
                    fast_targets.push((sym_name.clone(), ac_idx));
                }
            }
            for (sym_name, ac_idx) in fast_targets {
                if let Some(groups) = result
                    .function_theory
                    .get_mut(&TermIndex::Symbol(sym_name))
                    && let Some(min_rules) = groups.values_mut().next()
                {
                    Arc::make_mut(&mut min_rules[ac_idx])
                        .computed_attributes
                        .commutative_ac_fast_path = true;
                }
            }
        }
        result.ceil_claim_heads = result
            .ceil_theory
            .iter()
            .filter(|(_, groups)| {
                groups
                    .values()
                    .flatten()
                    .any(|rule| crate::definedness::may_state_defined(rule))
            })
            .map(|(index, _)| index.clone())
            .collect();
        result.declares_claims |= !result.ceil_claim_heads.is_empty();
        // A hooked symbol declared `total`: its hook's stated `\bottom` refutes the claim
        // (`simplify::ContradictingAxiom::Hook`). So does the hook of a symbol whose one value
        // rests on `functional{}()` alone refute its claim in the reading `functional-axiom` of
        // kk:t397-functional-attribute-alone, which the check asks where the hook states the
        // application empty (`simplify::claimed_one_value`), as for an equation above.
        result.declares_claims |= result.symbols.values().any(|symbol| {
            symbol.attributes.hook.is_some()
                && (symbol.attributes.is_total_function()
                    || (symbol.attributes.is_computed()
                        && symbol.attributes.one_value_rests_on_functional_axiom()))
        });
        // A predicate equation's left-hand side is brought to the written form subjects are
        // matched in (`simplify::written_lemma_left_side`), once the ceil equations it reads are
        // all loaded. The sentence's open literals and the rows its `requires` reads are the
        // sentence's, whatever form its left-hand side takes, and are kept.
        for rule in predicate_rules {
            let lhs = crate::simplify::written_lemma_left_side(&result, rule.lhs.clone());
            let rule = if lhs == rule.lhs {
                rule
            } else {
                crate::rule::PredicateRewriteRule {
                    open_literals: rule.open_literals,
                    requires_reads: rule.requires_reads,
                    ..crate::rule::PredicateRewriteRule::new(
                        lhs,
                        rule.rhs,
                        rule.requires,
                        rule.attributes,
                    )
                }
            };
            result
                .predicate_simplification_theory
                .entry(rule.attributes.priority)
                .or_default()
                .push(Arc::new(rule));
        }
        result.reachability_claims = result
            .claims
            .iter()
            .enumerate()
            .map(|(sentence, claim)| internalize_reachability_claim(&result, sentence, claim))
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .flatten()
            .collect();
        result.term_equation_in_predicate_theory = result
            .predicate_simplification_theory
            .values()
            .flatten()
            .any(|rule| has_term_component(&rule.lhs));
        for (priority, rules) in &result.predicate_simplification_theory {
            for rule in rules {
                result
                    .predicate_theory_by_connective
                    .entry(std::mem::discriminant(&rule.lhs))
                    .or_default()
                    .entry(*priority)
                    .or_default()
                    .push(Arc::clone(rule));
            }
        }
        result.finite_sort_constructors = collect_finite_sort_constructors(&result)?;
        result.console_reach = crate::deferred::ConsoleReach::of(&result);
        // The load's analyses evaluate the definition's own terms; what they met that steers
        // every later use of their verdicts (a contradicted claim, an allowance refusal, an
        // unsupported hook) is the load's record, which every run reports with its own
        // (`crate::path_facts`).
        let (((), _facts), record) = crate::path_facts::run(|| {
            crate::path_facts::collect(|| {
                // The check runs while the definition still withholds every claim, and before
                // the rewrite rules' definedness is discharged, which reads the claims.
                #[cfg(test)]
                {
                    let switches = crate::confluence::switches::active();
                    if switches.claims_during_check || switches.discharge_before_check {
                        result.value_claims =
                            crate::confluence::ValueClaims::admitting_everything();
                    }
                    if switches.discharge_before_check {
                        result.discharge_rewrite_definedness();
                    }
                }
                match plan {
                    ConfluenceLoadPlan::Scope(scope) => {
                        let ((claims, all_claims), host_stop) =
                            crate::stop::observing_host_stops(|| {
                                crate::confluence::check_with_all(
                                    &result,
                                    scope,
                                    crate::confluence::ConditionMemo::On,
                                )
                            });
                        if let Some(all) = all_claims
                            && !host_stop
                            && all.counts().condition_stack_stops == 0
                            && !crate::confluence::is_cache_bypassed()
                        {
                            let _ = result.all_value_claims.set(all);
                        }
                        result.value_claims = claims;
                    }
                    ConfluenceLoadPlan::RecordBaseline(cache_slot) => {
                        let ((((claims, cache), check_provided), check_facts), host_stop) =
                            crate::stop::observing_host_stops(|| {
                                crate::path_facts::capture_run_record(|| {
                                    crate::provided_hooks::capture(|| {
                                        crate::confluence::check_recording_cache(
                                            &result,
                                            crate::confluence::ConditionMemo::On,
                                        )
                                    })
                                })
                            });
                        let check_had_facts = !check_facts.is_empty();
                        let check_had_provided = !check_provided.is_empty();
                        crate::path_facts::merge_run_record(check_facts);
                        // `provided_hooks::capture` already wrote into the open record / enclosing
                        // captures, so no `replay` is needed here.
                        if !host_stop
                            && claims.counts().condition_stack_stops == 0
                            && !crate::confluence::is_cache_bypassed()
                        {
                            let _ = result.all_value_claims.set(claims.clone());
                            if !check_had_facts
                                && !check_had_provided
                                && let Some(cache) = cache
                            {
                                *cache_slot = Some(Arc::new(cache));
                            }
                        }
                        result.value_claims = claims;
                    }
                    ConfluenceLoadPlan::Incremental(baseline) => {
                        let (((inc_result, inc_provided), inc_facts), inc_host_stop) =
                            crate::stop::observing_host_stops(|| {
                                crate::path_facts::capture_run_record(|| {
                                    crate::provided_hooks::capture_detached(|| {
                                        crate::confluence::check_incremental(
                                            &result,
                                            baseline,
                                            crate::confluence::ConditionMemo::On,
                                        )
                                    })
                                })
                            });
                        let ((claims, all_claims), host_stop) = if let Some(pair) = inc_result {
                            crate::path_facts::merge_run_record(inc_facts);
                            crate::provided_hooks::replay(&inc_provided);
                            (pair, inc_host_stop)
                        } else {
                            crate::stop::observing_host_stops(|| {
                                crate::confluence::check_with_all(
                                    &result,
                                    crate::confluence::CheckScope::All,
                                    crate::confluence::ConditionMemo::On,
                                )
                            })
                        };
                        if let Some(all) = all_claims
                            && !host_stop
                            && all.counts().condition_stack_stops == 0
                            && !crate::confluence::is_cache_bypassed()
                        {
                            let _ = result.all_value_claims.set(all);
                        }
                        result.value_claims = claims;
                    }
                }
                result.record_pattern_tokens();
                result.discharge_rewrite_definedness();
                // A claim's constraints are stated with their definedness once the definition is
                // complete: the statement reads its ceil equations and value claims.
                let claims = std::mem::take(&mut result.reachability_claims);
                result.reachability_claims = claims
                    .into_iter()
                    .map(|claim| crate::claim::with_explicit_definedness(&result, claim))
                    .collect();
            })
        });
        // Once the rewrite rules' definedness is discharged, which the check reads.
        result.check_next_axioms(&next_axioms)?;
        // Chosen values are withheld at load (the analyses run in `Proof`); none is kept. What
        // is kept is a fact about the definition, tagged so (`path_facts::ObservedIn::Load`).
        //
        // Of the short-circuit readings only the undefined ones are kept. An undecided one is an
        // obligation an analysis could not discharge: the analysis then withholds what it would
        // have concluded (a value claim, a rule's discharged definedness), which leaves every run
        // to decide that definedness itself, where the run notes its own reading. An undefined
        // one can be a conclusion the analysis reached through the strict reading (a critical
        // pair joined because one side is `\bottom` by an operand the reading skips), which every
        // run then rests on, so it stays on every run's list.
        result.load_record = record
            .into_iter()
            .filter(|fact| fact.chosen_value().is_none() && !fact.is_undecided_reading())
            .map(crate::path_facts::PathFact::observed_at_load)
            .collect();
        Ok(result)
    }

    /// What the load's analyses met that undone work never rolls back (`crate::path_facts`), which
    /// every run on this definition, execution or search, lists before its own
    /// (`rewrite::ExecutionResult`, `search::SearchResult`), and no leaf carries.
    pub(crate) fn load_record(&self) -> &[crate::path_facts::PathFact] {
        &self.load_record
    }

    /// Whether the load record has no load-time diagnostics that exclude every run
    /// (contradicted claims, allowance refusals, unsupported hooks, short-circuit readings).
    pub fn load_record_clean(&self) -> bool {
        self.load_record.is_empty()
    }

    /// Exhaustive comparison of load-time global analyses and symbol attributes between `self`
    /// and `other` for agreement pruning.
    ///
    /// Returns `Some(definedness_changed_symbols)` when every global load-time analysis (sorts,
    /// subsort graph, overloads, finite sort constructors, `value_claims` gate verdicts, open rule
    /// orders, order-point heads, anywhere steps, console reach, predicate-theory completeness,
    /// Exhaustive load-time comparison between `self` (baseline) and `other` (mutant) for sound
    /// agreement pruning. Destructures every field of [`BackendDefinition`] so any new load-time
    /// analysis fails to compile here until explicitly classified.
    ///
    /// Returns `Some(definedness_changed)` when every load-time analysis, catalog, auxiliary
    /// theory (`ceil`, `simplification`, `predicate_simplification`, `function_theory`
    /// `[smt-lemma]` rules, `non_fn_indexed`, `equated_constructor_terms`), and non-definedness
    /// symbol attribute is identical, with `definedness_changed` listing the exact set of
    /// `HeadRole::Function` symbols whose definedness/one-value claims were monotonically weakened.
    /// Returns `None` if anything else differs.
    pub fn load_analysis_diff(&self, other: &Self) -> Option<BTreeSet<String>> {
        let Self {
            identity: _,
            main_module: mm_a,
            modules: mods_a,
            sorts: sorts_a,
            symbols: syms_a,
            symbol_labels: sl_a,
            aliases: al_a,
            sort_graph: sg_a,
            overloads: ov_a,
            axioms: _,
            top_cell_initializer: tci_a,
            left_out_errata: loe_a,
            classified_axioms: _,
            passed_silences: ps_a,
            open_rule_orders: oro_a,
            order_point_heads: oph_a,
            claims: _,
            reachability_claims: _,
            rewrite_theory: _,
            function_theory: _,
            simplification_theory: _,
            predicate_simplification_theory: _,
            predicate_theory_by_connective: _,
            ceil_theory: _,
            value_productions: vp_a,
            load_readings: lr_a,
            impure_symbols: imp_a,
            console_reach: cr_a,
            selector_contracts: _,
            map_observations: _,
            list_observations: _,
            product_observations: _,
            unread_cells: _,
            finite_sort_constructors: fsc_a,
            builtin_domain_kinds: bdk_a,
            kvar_sorts: _,
            inhabited_sorts: is_a,
            value_claims: vc_a,
            all_value_claims: _,
            discharge_counts: dc_a,
            load_record: lrec_a,
            load_provided_hooks: lph_a,
            term_equation_in_predicate_theory: teipt_a,
            declares_claims: dcl_a,
            ceil_claim_heads: cch_a,
            unlicensed_ceil_axioms: uca_a,
            anywhere_steps: as_a,
            #[cfg(feature = "check-normal-forms")]
                normal_form_catalog: _,
            deepest: deep_a,
            hooks: hooks_a,
        } = self;
        let Self {
            identity: _,
            main_module: mm_b,
            modules: mods_b,
            sorts: sorts_b,
            symbols: syms_b,
            symbol_labels: sl_b,
            aliases: al_b,
            sort_graph: sg_b,
            overloads: ov_b,
            axioms: _,
            top_cell_initializer: tci_b,
            left_out_errata: loe_b,
            classified_axioms: _,
            passed_silences: ps_b,
            open_rule_orders: oro_b,
            order_point_heads: oph_b,
            claims: _,
            reachability_claims: _,
            rewrite_theory: _,
            function_theory: _,
            simplification_theory: _,
            predicate_simplification_theory: _,
            predicate_theory_by_connective: _,
            ceil_theory: _,
            value_productions: vp_b,
            load_readings: lr_b,
            impure_symbols: imp_b,
            console_reach: cr_b,
            selector_contracts: _,
            map_observations: _,
            list_observations: _,
            product_observations: _,
            unread_cells: _,
            finite_sort_constructors: fsc_b,
            builtin_domain_kinds: bdk_b,
            kvar_sorts: _,
            inhabited_sorts: is_b,
            value_claims: vc_b,
            all_value_claims: _,
            discharge_counts: dc_b,
            load_record: lrec_b,
            load_provided_hooks: lph_b,
            term_equation_in_predicate_theory: teipt_b,
            declares_claims: dcl_b,
            ceil_claim_heads: cch_b,
            unlicensed_ceil_axioms: uca_b,
            anywhere_steps: as_b,
            #[cfg(feature = "check-normal-forms")]
                normal_form_catalog: _,
            deepest: deep_b,
            hooks: hooks_b,
        } = other;
        if mm_a != mm_b
            || mods_a != mods_b
            || syms_a.len() != syms_b.len()
            || sorts_a != sorts_b
            || sg_a != sg_b
            || ov_a != ov_b
            || fsc_a != fsc_b
            || bdk_a != bdk_b
            || !vc_a.same_gate_as(vc_b)
            || oro_a != oro_b
            || oph_a != oph_b
            || as_a != as_b
            || cr_a != cr_b
            || teipt_a != teipt_b
            || lr_a != lr_b
            || lph_a != lph_b
            || lrec_a != lrec_b
            || dc_a != dc_b
            || !hooks_a.same_as(hooks_b)
            || sl_a != sl_b
            || vp_a != vp_b
            || imp_a != imp_b
            || tci_a != tci_b
            || loe_a != loe_b
            || ps_a != ps_b
            || al_a != al_b
            || dcl_a != dcl_b
            || cch_a != cch_b
            || uca_a != uca_b
            || deep_a != deep_b
            || self.kvar_sorts() != other.kvar_sorts()
            || is_a.get_or_init(|| inhabited_sorts(self))
                != is_b.get_or_init(|| inhabited_sorts(other))
            || self.selectors() != other.selectors()
            || self.products() != other.products()
            || self.unread_cells() != other.unread_cells()
            || !theories_equal_for_prune(self.ceil_theory(), other.ceil_theory())
            || !theories_equal_for_prune(
                self.simplification_theory(),
                other.simplification_theory(),
            )
            || !predicate_theories_equal_for_prune(
                self.predicate_simplification_theory(),
                other.predicate_simplification_theory(),
            )
        {
            return None;
        }
        // Map and list observation catalogs consult `has_one_value(OneValue::Exactly)` on hook
        // symbols (e.g. `MAP.in_keys` / `LIST.size`), which depends on the active `ReadingScope`
        // when `functional_axiom_alone` holds. Compute them without mutating either definition's
        // lazy `OnceLock` (so calling `load_analysis_diff` outside a `ReadingScope` can never
        // poison `map_observations` / `list_observations`), and compare them under both `Strict`
        // (withholding) and `Default` reading modes.
        let obs_equal = crate::coverage::suspend(|| {
            let strict_maps_eq = crate::open_point::reading_free(|| {
                self.compute_map_observations_for_prune()
                    == other.compute_map_observations_for_prune()
            });
            let default_maps_eq = crate::open_point::read_apart(
                crate::open_point::ReadingMode::Default,
                || {
                    self.compute_map_observations_for_prune()
                        == other.compute_map_observations_for_prune()
                },
            )
            .0;
            let strict_lists_eq = crate::open_point::reading_free(|| {
                self.compute_list_observations_for_prune()
                    == other.compute_list_observations_for_prune()
            });
            let default_lists_eq = crate::open_point::read_apart(
                crate::open_point::ReadingMode::Default,
                || {
                    self.compute_list_observations_for_prune()
                        == other.compute_list_observations_for_prune()
                },
            )
            .0;
            strict_maps_eq && default_maps_eq && strict_lists_eq && default_lists_eq
        });
        if !obs_equal {
            return None;
        }
        // `SmtPrelude::scoped` collects `[smt-lemma]` equations from `function_theory` (as well as
        // `simplification_theory`, already compared above). Any change to a `[smt-lemma]` function
        // equation — including dropped, reading-dependent, or open-literal lemmas that may become
        // translatable or newly asserted on the mutant — must fail closed.
        fn smt_lemma_fn_rules(
            def: &BackendDefinition,
        ) -> BTreeMap<(TermIndex, u64), Vec<&RewriteRule>> {
            let mut out = BTreeMap::new();
            for (index, groups) in def.function_theory() {
                for (&priority, rules) in groups {
                    let lemmas: Vec<&RewriteRule> = rules
                        .iter()
                        .map(AsRef::as_ref)
                        .filter(|r| r.attributes.smt_lemma)
                        .collect();
                    if !lemmas.is_empty() {
                        out.insert((index.clone(), priority), lemmas);
                    }
                }
            }
            out
        }
        let base_smt_lemmas = smt_lemma_fn_rules(self);
        let mut_smt_lemmas = smt_lemma_fn_rules(other);
        if base_smt_lemmas.len() != mut_smt_lemmas.len()
            || !base_smt_lemmas.iter().all(|(key, left_rules)| {
                mut_smt_lemmas.get(key).is_some_and(|right_rules| {
                    left_rules.len() == right_rules.len()
                        && left_rules
                            .iter()
                            .zip(right_rules.iter())
                            .all(|(l, r)| l.eq_for_prune(r, false))
                })
            })
        {
            return None;
        }
        // `rewrite::step::introduced_count` checks whether non-function indices (`Variable`,
        // `And`, `Injection`, and free-constructor/unhooked-plain heads) have any equation in
        // `function_theory` or `simplification_theory`.
        let non_fn_indexed = |def: &Self| -> BTreeSet<TermIndex> {
            let mut out = BTreeSet::new();
            for theory in [def.function_theory(), def.simplification_theory()] {
                for (index, groups) in theory {
                    if !groups.values().any(|rules| !rules.is_empty()) {
                        continue;
                    }
                    let relevant = match index {
                        TermIndex::Variable | TermIndex::And | TermIndex::Injection => true,
                        TermIndex::Symbol(name) => def.symbols.get(name).is_some_and(|sym| {
                            matches!(
                                sym.attributes.head_role(),
                                HeadRole::FreeConstructor | HeadRole::Plain
                            )
                        }),
                        _ => false,
                    };
                    if relevant {
                        out.insert(index.clone());
                    }
                }
            }
            out
        };
        if non_fn_indexed(self) != non_fn_indexed(other) {
            return None;
        }
        #[cfg(feature = "z3")]
        {
            let base_eq = crate::smt::equated_constructor_terms(self);
            let mut_eq = crate::smt::equated_constructor_terms(other);
            if base_eq.len() != mut_eq.len()
                || !base_eq
                    .iter()
                    .all(|a| mut_eq.iter().any(|b| a.eq_ignoring_symbol_attrs(b)))
            {
                return None;
            }
        }
        let mut definedness_changed = BTreeSet::new();
        for (name, left) in &self.symbols {
            let right = other.symbols.get(name)?;
            if left.sort_variables != right.sort_variables
                || left.argument_sorts != right.argument_sorts
                || left.result_sort != right.result_sort
            {
                return None;
            }
            match left.attributes.diff_for_prune(&right.attributes) {
                crate::term::SymbolAttrPruneDiff::Identical => {}
                crate::term::SymbolAttrPruneDiff::DefinednessClaimOnly => {
                    definedness_changed.insert(name.to_string());
                }
                crate::term::SymbolAttrPruneDiff::Other => return None,
            }
        }
        Some(definedness_changed)
    }

    /// The provided hooks this definition's load evaluated, each by its hook-table entry's name
    /// (`crate::provided_hooks`), which every proof on it reports with its own
    /// ([`crate::proof::ProofResult::provided_hooks`]): the load's verdicts hold of the providers
    /// that gave these values.
    pub fn load_provided_hooks(&self) -> &crate::provided_hooks::ProvidedHooks {
        &self.load_provided_hooks
    }

    /// The readings of KCore's open parameters (`crate::open_point`) that this definition's
    /// theory, as loaded, rests on, sorted, each once: the definition's own record of them,
    /// which every run over it takes before its first step (an execution's and a search's
    /// leaves, a proof's and a request's readings; `open_point::take_load_readings`), since any
    /// of its answers may rest on a verdict decided under them. Empty where the theory rests on
    /// none.
    ///
    /// Two such readings are `kk:t464-total-attribute-alone#states-nothing` and
    /// `kk:t493-injective-attribute-alone#attribute-only`, the weakest readings of their rows,
    /// recorded where the signature has a symbol whose answers they could change (`total{}()` on
    /// a symbol that owes definedness; `injective{}()` on a plain symbol without a stated one
    /// value, or on a partial function written with `anywhere{}()`): krust is weaker than those
    /// rows' defaults there, and the record says so. Every
    /// mode shows them here; no run stops at them (`open_point::load_reading_withholds_only`).
    ///
    /// Beside them is `is-value` of `anywhere-production-value`
    /// (kk:t491-anywhere-production-value#is-value), recorded where the signature has a
    /// `value-production` head whose definedness no written sentence states
    /// ([`Self::irreducible_application_is_defined`]). Its source is the catalogue entry
    /// `kk:t491-anywhere-production-value`, whose registry row decides it as the default.
    /// It covers how this backend reads what krust's frontend emits, `value-production` without
    /// a functional axiom, which is a translation mutant of kompile's (KK-ANYWHERE-VALUE), not
    /// the ruled translation. `kk:t490`'s fact that `anywhere` adds no sentence is settled text
    /// and is recorded nowhere.
    ///
    /// And `overload-equal` of `overload-covered-arguments` (kk:t197-overload-ctor#overload-equal,
    /// the row's decided default), recorded at every definition where a constructor production
    /// overloads a constructor production (`load_readings`): the load's critical-pair check and
    /// a client's [`Self::data_heads`] lift and lower through those overload equations under it
    /// (`open_point::takes_overload_equations`). It is listed whether or not a verdict in fact
    /// rests on it; an over-listed decided reading is sound. A strict run takes it nowhere and
    /// stops at each lift or lowering of its own steps that rests on it; a verdict of the load
    /// that rested on it (a value claim it admitted) is not yet marked, and is read by a strict
    /// run as by any other until ticket krust-load-claims-carry-readings carries readings on
    /// each load claim.
    ///
    /// `functional-axiom` of `functional-attribute-meaning`
    /// (kk:t397-functional-attribute-alone#functional-axiom) is not among them: a symbol
    /// declared `functional{}()` whose one value nothing else gives, such as the prelude's
    /// `append`, has it recorded at each step whose answer rests on it
    /// (`open_point::rests_on_functional_axiom`), and a strict run stops there.
    pub fn load_readings(&self) -> &[crate::open_point::ParameterReading] {
        &self.load_readings
    }

    /// The verdict of the load-time critical-pair check: which term indexes may carry value
    /// claims, and the pairs that withdrew the others (`confluence`).
    pub fn value_claims(&self) -> &crate::confluence::ValueClaims {
        &self.value_claims
    }

    /// The stops the load's discharge of rewrite-rule definedness met. The discharge runs after
    /// the critical-pair check, so its stops are not part of the check's verdict
    /// ([`crate::confluence::CheckCounts`]), which [`Self::value_claims_checked`] can compute
    /// again on its own; they are read beside it.
    pub fn discharge_counts(&self) -> DischargeCounts {
        self.discharge_counts
    }

    /// The verdict of the critical-pair check run again in `scope`, on a copy of this definition
    /// that withholds every claim while it runs, as the load does. The load runs
    /// [`crate::confluence::CheckScope::Gate`]; [`crate::confluence::CheckScope::All`] also
    /// classifies the pairs that can change no claim, for a report of every pair that does not
    /// join and for the test that both scopes admit the same claims
    /// ([`crate::confluence::ValueClaims::claim_differences`]).
    ///
    /// Under [`crate::confluence::CheckScope::All`] every candidate pair of the definition is
    /// classified, whatever it declares (`counts().skipped == 0`); `[symbolic]` function
    /// equations, simplification equations and rewrite rules are paired by no check. Root pairs
    /// are formed within one index and priority group; inner pairs pair an equation with the
    /// equations of every priority group offered at a subterm's index, its overload family and
    /// the bare-variable index. The precondition rows ([`crate::confluence::ValueClaims::violations`])
    /// name the equations outside the check's reasoning. `refuted` and `joined` are sound (no
    /// overlap is set aside because it ranges over a sort with no normal form), "joined" meaning
    /// joined by steps of the executable equations and the adopted witness equations
    /// ([`crate::confluence::ValueClaims::witnesses`]) in the model `M+`, which adds a constant
    /// to each sort that is not surely inhabited; a non-joined pair is not shown to join and may
    /// be spurious, and the verdicts rest on the definition's declarations and axioms and, for
    /// `M+` to be a model, on the termination of those equations over the added constants (A1+,
    /// not checked): the contract is stated at [`crate::confluence::CheckScope::All`].
    #[must_use]
    pub fn value_claims_in_scope(
        &self,
        scope: crate::confluence::CheckScope,
    ) -> crate::confluence::ValueClaims {
        self.value_claims_checked(scope, crate::confluence::ConditionMemo::On)
    }

    /// [`Self::value_claims_in_scope`], with the check's memo of condition simplifications on or
    /// off ([`crate::confluence::ConditionMemo`]; every load runs it on), for the tests that show
    /// the memo changes no verdict and no count but the simplifier's calls.
    #[must_use]
    ///
    /// ```toml algorithm-site
    /// id = "backend.confluence.critical_pairs"
    /// role = "part"
    /// sites = ["BackendDefinition::value_claims_in_scope", "BackendDefinition::value_claims_checked"]
    /// ```
    pub fn value_claims_checked(
        &self,
        scope: crate::confluence::CheckScope,
        memo: crate::confluence::ConditionMemo,
    ) -> crate::confluence::ValueClaims {
        let cacheable = scope == crate::confluence::CheckScope::All
            && memo == crate::confluence::ConditionMemo::On
            && !crate::confluence::is_cache_bypassed();
        if cacheable && let Some(cached) = self.all_value_claims.get() {
            return cached.clone();
        }
        let _proof =
            crate::evaluation::EvaluationScope::enter(crate::evaluation::EvaluationMode::Proof);
        let _withholding = crate::open_point::ReadingScope::withholding_outside_runs();
        let mut copy = self.clone();
        copy.value_claims = crate::confluence::ValueClaims::withheld();
        copy.all_value_claims = OnceLock::new();
        let (claims, host_stop) =
            crate::stop::observing_host_stops(|| crate::confluence::check(&copy, scope, memo));
        if cacheable && !host_stop && claims.counts().condition_stack_stops == 0 {
            let _ = self.all_value_claims.set(claims.clone());
        }
        claims
    }

    /// The critical-pair verdict needed to decide hook sentences (every unjoined hook pair and
    /// every `UnmodelledHook` equation, matching [`Self::value_claims_in_scope`] at
    /// [`crate::confluence::CheckScope::All`]).
    ///
    /// Reuses a cached [`crate::confluence::CheckScope::All`] verdict if already computed;
    /// otherwise runs the hook-only fast path first and falls back to `CheckScope::All` only when
    /// a hook pair stays unjoined in pass 1 (so witness equations from pass 2 could join it) or a
    /// host-dependent stack/hook stop occurs.
    ///
    /// On the fast path, non-hook fields of the returned [`crate::confluence::ValueClaims`]
    /// (non-hook `unjoined` pairs, `violations`, and non-hook `counts`) are partial; callers must
    /// inspect only hook pairs (`pair.hook.is_some()`) and `UnmodelledHook` reports.
    #[must_use]
    pub fn hook_value_claims(&self) -> crate::confluence::ValueClaims {
        if crate::confluence::is_cache_bypassed() {
            return self.value_claims_in_scope(crate::confluence::CheckScope::All);
        }
        if let Some(cached) = self.all_value_claims.get() {
            return cached.clone();
        }
        let _proof =
            crate::evaluation::EvaluationScope::enter(crate::evaluation::EvaluationMode::Proof);
        let _withholding = crate::open_point::ReadingScope::withholding_outside_runs();
        let mut copy = self.clone();
        copy.value_claims = crate::confluence::ValueClaims::withheld();
        copy.all_value_claims = OnceLock::new();
        let (hooks, host_stop) = crate::stop::observing_host_stops(|| {
            crate::confluence::check_hooks_only(&copy, crate::confluence::ConditionMemo::On)
        });
        let any_unjoined_hook_pair = hooks.unjoined().iter().any(|pair| pair.hook.is_some());
        if !any_unjoined_hook_pair && !host_stop && hooks.counts().condition_stack_stops == 0 {
            return hooks;
        }
        self.value_claims_in_scope(crate::confluence::CheckScope::All)
    }

    /// Test builds: this definition with every value claim withheld, as while its check runs, so
    /// that a test can compare what the evaluator decides without claims with what it decides
    /// with them.
    #[cfg(test)]
    pub(crate) fn with_claims_withheld(&self) -> Self {
        let mut copy = self.clone();
        copy.value_claims = crate::confluence::ValueClaims::withheld();
        copy.all_value_claims = OnceLock::new();
        copy
    }

    /// Test builds: this definition with each constructor of `names` marked as one a written
    /// sentence equates with a variable of its sort (`SymbolAttributes::equated_with_variable`),
    /// as the load marks it, so that a clash of two of them rests on
    /// kk:t396-ctor-attribute-alone's `constructors-unless-equated`
    /// (`head::ConstructorGround::AttributeOnly`). No text the backend loads writes that sentence
    /// (`X = c(..)` is no axiom it classifies, ruling a8 2026-12-02: reachable once the
    /// constructor-headed equation loader is complete), so the path is built here. Only the
    /// symbol table is marked: a term internalized afterwards carries the mark, while the
    /// definition's own rules and equations keep the symbols they were loaded with.
    #[cfg(test)]
    pub(crate) fn with_constructors_equated_with_variable(&self, names: &[&str]) -> Self {
        let mut copy = self.clone();
        copy.all_value_claims = OnceLock::new();
        for name in names {
            let symbol = copy
                .symbols
                .get_mut(*name)
                .unwrap_or_else(|| panic!("no symbol {name}"));
            assert!(symbol.attributes.declares_constructor(), "{name}");
            Arc::make_mut(symbol).attributes.equated_with_variable = true;
        }
        copy
    }

    /// Test builds: this definition with each constructor of `names` marked as heading the left
    /// side of a written equation that is no claim (`SymbolAttributes::constructor_equated`), as
    /// the load marks it. The load refuses such an equation at a constructor that carries no
    /// algebraic or overload attribute (`verify::verify_function_head`), so a written
    /// `c(a()) = a()` is built here. Only the symbol table is marked, as
    /// [`Self::with_constructors_equated_with_variable`] marks it.
    #[cfg(test)]
    pub(crate) fn with_constructors_equated(&self, names: &[&str]) -> Self {
        let mut copy = self.clone();
        copy.all_value_claims = OnceLock::new();
        for name in names {
            let symbol = copy
                .symbols
                .get_mut(*name)
                .unwrap_or_else(|| panic!("no symbol {name}"));
            assert!(symbol.attributes.declares_constructor(), "{name}");
            Arc::make_mut(symbol).attributes.constructor_equated = true;
        }
        copy
    }

    /// The cells of a configuration whose content no step of the definition reads
    /// (`rewrite::unread_cells`), computed once, on first use.
    pub(crate) fn unread_cells(&self) -> &crate::rewrite::unread_cells::UnreadCells {
        self.unread_cells
            .get_or_init(|| crate::rewrite::unread_cells::analyze(self))
    }

    /// The paths of cell symbols, from the configuration's top cell down, of the cells whose
    /// content no step of the definition reads, as a probe names a cell
    /// ([`crate::rewrite::ProbeState::cell`]): the cells a probe's return is recognized up to
    /// where neither the probe nor a stop condition reads them ([`crate::rewrite::Probe`],
    /// "Cycles").
    pub fn unread_cell_paths(&self) -> Vec<Vec<String>> {
        self.unread_cells()
            .cells()
            .iter()
            .map(|cell| cell.path().map(str::to_owned).collect())
            .collect()
    }

    /// Every candidate cell of the unread-cell analysis (`rewrite::unread_cells`, "Explanation"):
    /// each position some rewrite rule's left-hand side holds as a cell of a `List` sort, in path
    /// order, with the first rule or equation found to read it, or none where no step reads it
    /// (the cells [`Self::unread_cell_paths`] lists).
    pub fn unread_cell_candidates(&self) -> Vec<crate::rewrite::CandidateCell> {
        self.unread_cells().candidates().to_vec()
    }

    /// The paths of the unread cells a run with a probe compares states up to when it looks for a
    /// return ([`crate::rewrite::Probe`], "Cycles"): those neither the probe's read cells
    /// (`probe_reads`, [`crate::rewrite::Probe::read_cells`]) nor, in a run that asks a stop
    /// condition at its stop rules, the condition's (`condition_reads`: `Some` of what
    /// [`crate::rewrite::StopCondition::read_cells`] declares) designate, hold or lie inside; with
    /// a condition that declares none, nothing. This is the rule every run applies, so a report
    /// built from it states what the runs blank.
    pub fn blanked_cell_paths(
        &self,
        probe_reads: &[Vec<String>],
        condition_reads: Option<Option<&[Vec<String>]>>,
    ) -> Vec<Vec<String>> {
        crate::rewrite::unread_cells::blanked_cells(self, probe_reads, condition_reads)
            .iter()
            .map(|cell| cell.path().map(str::to_owned).collect())
            .collect()
    }

    /// The `List` collection of `sort`, where `sort` is a `List` collection sort.
    pub(crate) fn list_collection(&self, sort: Sort) -> Option<Arc<ListDefinition>> {
        let SortNode::Application { name, .. } = sort.node() else {
            return None;
        };
        let played = played_roles(
            self.sorts.get(name)?.collection.as_ref()?,
            name,
            &self.symbols,
        );
        let CollectionSort::List(names) = &played else {
            return None;
        };
        // Each symbol that plays a role carries the description; one that plays none carries
        // nothing ([`played_roles`]).
        [&names.unit, &names.element, &names.concat]
            .into_iter()
            .find_map(
                |role| match &self.symbols.get(role)?.attributes.collection {
                    Some(CollectionMetadata::List(list)) => Some(list.clone()),
                    _ => None,
                },
            )
    }

    /// The `LIST.List`, `SET.Set` and `MAP.Map` sorts whose declaration names their element and
    /// concatenation, carries no `unit{}()` key, and has no one symbol hooked with the domain's
    /// unit hook to play the unit (none, or several), each with that hook and the symbols so
    /// hooked ([`UnresolvedUnit`]), in the sorts' order. Read from the loaded declarations and
    /// symbols, not from any pattern. The key states nothing (kk:t794-collection-sort-keys), so
    /// where one symbol carries the unit hook the load takes it as the unit and the sort is not
    /// reported (`resolve_unnamed_units`); a reported sort loads with no collection, and a host
    /// decides what it answers of such a text.
    pub fn collection_sorts_without_a_unit(&self) -> Vec<(Name, UnresolvedUnit)> {
        self.sorts
            .iter()
            .filter_map(|(sort, info)| Some((sort.clone(), info.unit_unresolved.clone()?)))
            .collect()
    }

    /// The `LIST.List`, `SET.Set` and `MAP.Map` collection sorts with a role that no symbol
    /// plays: its key names a symbol that carries no hook, and no symbol at the sort carries
    /// the role's hook ([`played_roles`]). Each comes with the hooked symbols whose application
    /// builds a value of it ([`UnwrittenCollectionRole`]), in the sorts' order.
    ///
    /// A symbol plays a role only by the role's hook (kk:t794-collection-sort-keys), so the
    /// named symbol is a plain symbol and the sort has no symbol of that role: a value that
    /// needs the role (the empty collection, one item, or two) has no writing in the text's
    /// symbols, though a hook builds it.
    pub fn unwritten_collection_roles(&self) -> Vec<UnwrittenCollectionRole> {
        let mut found = Vec::new();
        for (sort, info) in self.sorts.iter() {
            let Some(collection) = &info.collection else {
                continue;
            };
            let played = played_roles(collection, sort, &self.symbols);
            let names = match &played {
                CollectionSort::List(names)
                | CollectionSort::Set(names)
                | CollectionSort::Map(names) => names,
            };
            let roles = [
                (CollectionRole::Unit, &names.unit),
                (CollectionRole::Element, &names.element),
                (CollectionRole::Concat, &names.concat),
            ];
            let Some((role, symbol)) = roles.into_iter().find(|(_, name)| {
                self.symbols
                    .get(*name)
                    .is_some_and(|symbol| symbol.attributes.hook.is_none())
            }) else {
                continue;
            };
            let builders = self
                .symbols
                .iter()
                // The sort's hooked role symbols (R2 gives them the sort as result) and every
                // other hooked symbol at the sort; an unhooked symbol builds no collection value.
                .filter(|(_, built)| {
                    built.attributes.hook.is_some()
                        && matches!(
                            built.result_sort.node(),
                            SortNode::Application { name, .. } if name == sort
                        )
                })
                .map(|(name, _)| name.clone())
                .collect();
            found.push(UnwrittenCollectionRole {
                sort: sort.clone(),
                role,
                symbol: symbol.clone(),
                builders,
            });
        }
        found
    }

    /// The first collection value `pattern` holds that has no writing in the text's symbols: a
    /// role its writing needs is played by no symbol of the signature
    /// ([`externalize::unwritable_value`]). A role's symbol plays it only where it carries a
    /// hook ([`played_roles`]: the role's own, since `reject_collection_role_misfits` refuses
    /// another), so a name the collection keeps for a role carrying no hook is a plain symbol.
    pub fn unwritable_value(
        &self,
        pattern: &crate::rewrite::Pattern,
    ) -> Option<externalize::UnwritableValue> {
        externalize::unwritable_value(pattern, &|name| {
            self.symbols
                .get(name)
                .is_some_and(|symbol| symbol.attributes.hook.is_some())
        })
    }

    /// The names of the symbols that carry a hook, all that [`Self::unwritable_value`] reads of
    /// the definition, kept apart from it ([`HookedSymbols`]).
    pub fn hooked_symbols(&self) -> HookedSymbols {
        HookedSymbols(Arc::new(
            self.symbols
                .iter()
                .filter(|(_, symbol)| symbol.attributes.hook.is_some())
                .map(|(name, _)| name.clone())
                .collect(),
        ))
    }

    /// The symbols a range map of `sort` is written with, where `sort` is hooked
    /// `RANGEMAP.RangeMap`: the unit, element and concatenation its attributes name, each
    /// declared without sort parameters at the result sort `sort`, taking no argument, two (a
    /// range and a value) and two of `sort`. `None` elsewhere: such a sort names no symbols a
    /// value of it can be written with.
    pub(crate) fn range_map_symbols(&self, sort: &Sort) -> Option<RangeMapSymbols> {
        let SortNode::Application { name, .. } = sort.node() else {
            return None;
        };
        let names = self.sorts.get(name)?.range_map.as_ref()?;
        let declared = |name: &Name, arguments: &[Option<&Sort>]| {
            let symbol = self.symbols.get(name)?;
            (symbol.sort_variables.is_empty()
                && symbol.result_sort == *sort
                && symbol.argument_sorts.len() == arguments.len()
                && symbol
                    .argument_sorts
                    .iter()
                    .zip(arguments)
                    .all(|(declared, wanted)| wanted.is_none_or(|wanted| declared == wanted)))
            .then(|| symbol.clone())
        };
        Some(RangeMapSymbols {
            unit: declared(&names.unit, &[])?,
            element: declared(&names.element, &[None, None])?,
            concat: declared(&names.concat, &[Some(sort), Some(sort)])?,
        })
    }

    /// The anywhere equations' sides one level below their roots
    /// ([`crate::term::head::AnywhereSteps`]).
    pub(crate) fn anywhere_steps(&self) -> &crate::term::head::AnywhereSteps {
        &self.anywhere_steps
    }

    /// Returns the equations for function applications.
    pub fn function_theory(&self) -> &Theory {
        &self.function_theory
    }

    /// Returns the simplification equations indexed by term head.
    pub fn simplification_theory(&self) -> &Theory {
        &self.simplification_theory
    }

    /// Returns simplification rules whose left-hand sides are predicates.
    ///
    /// The three theories are fixed by `internalize`, and `equation_selection_complete` is
    /// computed from them, so even a caller holding `&mut BackendDefinition` only reads them:
    ///
    /// ```
    /// use k_rust_backend::definition::BackendDefinition;
    /// fn inspect(definition: &mut BackendDefinition) {
    ///     let _ = definition.predicate_simplification_theory().len();
    /// }
    /// ```
    ///
    /// ```compile_fail
    /// use k_rust_backend::definition::BackendDefinition;
    /// fn inspect(definition: &mut BackendDefinition) {
    ///     definition.predicate_simplification_theory.clear();
    /// }
    /// ```
    pub fn predicate_simplification_theory(&self) -> &PredicateTheory {
        &self.predicate_simplification_theory
    }

    /// The predicate equations whose left-hand side has the top connective of `predicate`, by
    /// priority: the only ones that can match it.
    pub(crate) fn predicate_equations_for(
        &self,
        predicate: &Predicate,
    ) -> Option<&PredicateTheory> {
        self.predicate_theory_by_connective
            .get(&std::mem::discriminant(predicate))
    }

    /// Whether the definition makes a claim that evaluation can find contradicted
    /// (`crate::path_facts::ContradictedClaim`): a rewrite rule declared `preserves-definedness`,
    /// an equation of a symbol declared `total` or a hooked symbol declared `total` (an
    /// equation's result and the hook's stated `\bottom` are the only places a `total` claim can
    /// be refuted), either one at a symbol whose one value rests on `functional{}()` alone
    /// (`term::SymbolAttributes::one_value_rests_on_functional_axiom`), whose claim is the
    /// reading `functional-axiom` of kk:t397-functional-attribute-alone, or a ceil equation that may state an application it matches defined
    /// (`definedness::may_state_defined`). The work done only to find a contradicted claim is
    /// done only for such a definition.
    pub(crate) fn declares_claims(&self) -> bool {
        self.declares_claims
    }

    /// Whether some ceil equation that may state an application it matches defined
    /// (`definedness::may_state_defined`) may match `term`: one stored under `term`'s index or
    /// under a variable's. Only then can an evaluation of `term` to `\bottom` contradict a ceil
    /// equation's claim (`definedness::ceil_equations_stating_defined` decides which).
    pub(crate) fn may_state_defined(&self, term: &Term) -> bool {
        !self.ceil_claim_heads.is_empty()
            && (self.ceil_claim_heads.contains(&TermIndex::Variable)
                || self
                    .ceil_claim_heads
                    .contains(&crate::rule::term_index(term)))
    }

    /// Whether the term simplifier's equation selection (`rule::applicable_groups` on
    /// `rule::term_index`) offers an application every equation of the definition whose
    /// left-hand side could match it. Selection offers the function and simplification equations
    /// indexed by the application's symbol, plus those indexed by a bare variable.
    ///
    /// Two shapes of term equation escape it; a definition holding either gives no evaluated
    /// mark (`Term::with_evaluated_cache`):
    ///
    /// - A simplification axiom whose left-hand side is not a term pattern (an `\and` of term
    ///   patterns) is filed in `predicate_simplification_theory` as a predicate over those terms.
    ///   The term simplifier never tries it, yet it states an equation between terms.
    ///   Internalization records this. kompile does not emit it for anywhere or overload
    ///   equations, but hand-written KORE (RPC, library callers) can.
    /// - A term-theory entry indexed `TermIndex::And`. Internalization never produces one:
    ///   function equations need an application left-hand side, and a conjunction goes to the
    ///   predicate theory.
    ///
    /// Every other left-hand side fails to match an application it is not offered to. A head of
    /// another symbol is refuted by equation matching. So is a domain value, an injection, or a
    /// collection against a concrete subject.
    #[must_use]
    pub(crate) fn equation_selection_complete(&self) -> Option<SelectionComplete> {
        (!self.term_equation_in_predicate_theory
            && !self.function_theory.contains_key(&TermIndex::And)
            && !self.simplification_theory.contains_key(&TermIndex::And))
        .then_some(SelectionComplete(()))
    }

    /// The term equations the normal-form checker tries (`term::head::check`), catalogued at most
    /// once per definition. The theories it reads are fixed by `internalize`, so the catalog
    /// cannot go stale.
    #[cfg(feature = "check-normal-forms")]
    pub(crate) fn normal_form_catalog(&self) -> &crate::term::head::check::Catalog {
        self.normal_form_catalog
            .get_or_init(|| crate::term::head::check::Catalog::of(self))
    }

    /// The may-contain-`KVar` sort fact, a least fixpoint computed at most once per definition.
    pub(crate) fn kvar_sorts(&self) -> &KVarSorts {
        self.kvar_sorts.get_or_init(|| KVarSorts::of(self))
    }

    /// Whether `sort` is known to have at least one value.
    ///
    /// The known-inhabited sorts are the least fixed point of: a hooked sort, a sort with domain
    /// values, and a collection sort (it has its empty collection) are inhabited; the result sort
    /// of a constructor or total function without sort parameters is inhabited when every
    /// argument sort is, since applying it to values of those sorts denotes a value; and a
    /// supersort of an inhabited sort is inhabited through the injection. A sort outside the
    /// fixed point and a sort with a sort variable answer false; a closed instance is analysed
    /// like any sort. Instances of a hooked or domain-value parametric constructor are not
    /// inhabited by declaration alone: which instances have values is the hook's to say.
    pub(crate) fn sort_is_inhabited(&self, sort: &Sort) -> bool {
        self.inhabited_sorts
            .get_or_init(|| inhabited_sorts(self))
            .contains(sort)
    }

    /// I5: every value of `sort` is covered by an alternative of a complete no-junk axiom.
    /// Returns no domain if an `EquationHead` can build the sort: its normal form may keep
    /// that root, which no listed constructor head covers.
    pub(crate) fn finite_constructor_heads(&self, sort: &Sort) -> Option<&FiniteConstructorDomain> {
        self.finite_sort_constructors.get(sort)
    }

    pub(crate) fn finite_sort_constructors(&self) -> &BTreeMap<Sort, FiniteConstructorDomain> {
        &self.finite_sort_constructors
    }

    /// Actual closed instances whose complete source no-junk domain has one head.
    pub(crate) fn sole_constructor_heads(&self) -> impl Iterator<Item = (Sort, &ConstructorHead)> {
        self.finite_sort_constructors
            .iter()
            .filter(|(_, domain)| domain.heads.len() == 1)
            .map(|(sort, domain)| (*sort, domain.heads.first().expect("one head")))
    }

    pub(crate) fn internalize_term(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<Term, DefinitionError> {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionInternalize);
        self.internalize_term_with_validation(
            pattern,
            sort_variables,
            UnlicensedInjectionSite::Refuse,
        )
    }

    fn injection_licensed(
        &self,
        source: &Sort,
        target: &Sort,
        role: UnlicensedInjectionSite,
    ) -> bool {
        match role {
            UnlicensedInjectionSite::Refuse => self
                .sort_graph
                .check_subsort(source, target)
                .unwrap_or(false),
            UnlicensedInjectionSite::InAxiom | UnlicensedInjectionSite::InAxiomMatched => {
                match self.sort_graph.check_subsort(source, target) {
                    Ok(licensed) => licensed,
                    Err(SortError::FoundSortVariable(_)) => true,
                    Err(_) => false,
                }
            }
        }
    }

    pub(crate) fn internalize_term_with_validation(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
        injection_role: UnlicensedInjectionSite,
    ) -> Result<Term, DefinitionError> {
        let mut floated = Vec::new();
        // A condition conjoined to a term here is refused whatever it states, so it is read
        // without the refusals of the predicate reading, which would only replace this error.
        let term = self.internalize_term_collecting(
            pattern,
            sort_variables,
            injection_role,
            &mut floated,
            None,
            PredicateReading::Unchecked,
        )?;
        if !floated.is_empty() {
            return Err(DefinitionError::PredicateInTermPosition {
                count: floated.len(),
            });
        }
        Ok(term)
    }

    pub(crate) fn internalize_term_collecting(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
        injection_role: UnlicensedInjectionSite,
        floated: &mut Vec<crate::rule::Predicate>,
        deferred_predicates: Option<&mut Vec<kore::Pattern>>,
        reading: PredicateReading,
    ) -> Result<Term, DefinitionError> {
        let known = sort_variables.iter().cloned().collect::<BTreeSet<_>>();
        let pattern = expand_aliases(pattern, &self.aliases)?;
        self.internalize_term_with(
            &pattern,
            &known,
            injection_role,
            floated,
            deferred_predicates,
            reading,
        )
    }

    /// Internalize a constrained KORE pattern into its term and predicate components.
    pub(crate) fn internalize_pattern(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<Pattern, DefinitionError> {
        let _span = measure::algorithm_span(Algorithm::BackendDefinitionInternalize);
        let pattern = expand_aliases(pattern, &self.aliases)?;
        let (term, constraints) = internalize_rule_pattern(
            self,
            &pattern,
            sort_variables,
            UnlicensedInjectionSite::Refuse,
        )?;
        Ok(Pattern { term, constraints })
    }

    /// Internalize KORE as a constrained term, or as a predicate when it states no term and no
    /// term stands in a predicate position of it ([`Self::internalize_predicate`]); a pattern
    /// with no term conjunct but with a term below a connective, such as
    /// `\not{SortBool{}}(\dv{SortBool{}}("true"))` (the set `{false}`), is refused.
    pub(crate) fn internalize_pattern_or_predicate(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<PatternOrPredicate, DefinitionError> {
        match self.internalize_pattern(pattern, sort_variables) {
            Ok(pattern) => Ok(PatternOrPredicate::Term(pattern)),
            Err(DefinitionError::RulePattern(RulePatternError::MissingTerm)) => {
                let (predicate, sort) = self.internalize_predicate(pattern, sort_variables)?;
                Ok(PatternOrPredicate::Predicate(predicate, sort))
            }
            Err(error) => Err(error),
        }
    }

    /// Verify a standalone KORE pattern under `sort_variables` and admit it to internalization.
    ///
    /// Well-formedness is relative to the declared sort variables: the pattern's sort variables
    /// are parameters of the query, and one outside `sort_variables` is an error. The witness
    /// carries the same `sort_variables`, so the pattern is internalized under the context it was
    /// verified under.
    pub fn verify_standalone_pattern<'a>(
        &'a self,
        pattern: &'a kore::Pattern,
        sort_variables: &'a [Name],
    ) -> Result<Admitted<'a>, DefinitionError> {
        self.standalone_pattern_sort(pattern, sort_variables)?;
        Ok(Admitted {
            definition: self,
            pattern,
            sort_variables,
            admission: Admission::Verified,
            literals: None,
            match_target: false,
        })
    }

    /// The sort of a standalone KORE pattern under `sort_variables`, verified as
    /// [`Self::verify_standalone_pattern`] verifies it: the sort its head's declaration, or its
    /// domain value's or variable's written sort, gives it in this definition's main module.
    pub fn standalone_pattern_sort(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<kore::Sort, DefinitionError> {
        crate::verify::verify_standalone(
            &self.main_module,
            pattern,
            &self.sorts,
            &self.symbols,
            &self.aliases,
            sort_variables,
        )
        .map(|sort| crate::externalize::sort(&sort))
        .map_err(DefinitionError::Verification)
    }

    /// Admit a KORE pattern to internalization under `sort_variables` without standalone
    /// verification.
    ///
    /// Internalization still rejects undeclared heads and sorts, arity and sort mismatches, and
    /// domain values at sorts without domain values; the standalone verifier's further checks,
    /// such as one sort per variable name, are not made.
    pub fn admit_unverified<'a>(
        &'a self,
        pattern: &'a kore::Pattern,
        sort_variables: &'a [Name],
    ) -> Admitted<'a> {
        Admitted {
            definition: self,
            pattern,
            sort_variables,
            admission: Admission::Unverified,
            literals: None,
            match_target: false,
        }
    }

    /// Internalize a predicate-shaped KORE pattern as an ML predicate and retain its result sort.
    ///
    /// A pattern with a term in a predicate position (after alias unfolding,
    /// [`crate::rule::has_term_in_predicate_position`]) is a term or a connective over terms, a
    /// set of values rather than a predicate, and is refused
    /// ([`RulePatternError::TermInPredicatePosition`]); a request has no condition slot in
    /// which a Boolean term would stand for the condition that it is `true`.
    pub(crate) fn internalize_predicate(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<(crate::rule::Predicate, Sort), DefinitionError> {
        let pattern = expand_aliases(pattern, &self.aliases)?;
        if crate::rule::has_term_in_predicate_position(&pattern) {
            return Err(DefinitionError::RulePattern(
                RulePatternError::TermInPredicatePosition {
                    connective: crate::rule::term_connective(&pattern),
                },
            ));
        }
        let known = sort_variables.iter().cloned().collect::<BTreeSet<_>>();
        let result_sort = self.internalize_pattern_result_sort(
            &pattern,
            &known,
            UnlicensedInjectionSite::Refuse,
        )?;
        let predicate = internalize_rule_predicate(
            self,
            &pattern,
            sort_variables,
            UnlicensedInjectionSite::Refuse,
        )?;
        Ok((predicate, result_sort))
    }

    /// Extract the predicate portion used by the backend get-model operation.
    pub(crate) fn internalize_model_predicate(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<Option<(crate::rule::Predicate, Sort)>, DefinitionError> {
        let pattern = expand_aliases(pattern, &self.aliases)?;
        let known = sort_variables.iter().cloned().collect::<BTreeSet<_>>();
        let result_sort = self.internalize_pattern_result_sort(
            &pattern,
            &known,
            UnlicensedInjectionSite::Refuse,
        )?;
        Ok(internalize_rule_model_predicate(
            self,
            &pattern,
            sort_variables,
            UnlicensedInjectionSite::Refuse,
        )?
        .map(|predicate| (predicate, result_sort)))
    }

    /// Internalize one side of an implication, peeling its leading existential binders.
    pub(crate) fn internalize_implication_pattern(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<(Pattern, BTreeSet<Variable>), DefinitionError> {
        self.validate_implication_pattern(pattern)?;
        let pattern = expand_aliases(pattern, &self.aliases)?;
        let mut body = &*pattern;
        let mut existentials = BTreeSet::new();
        while let kore::Pattern::Exists {
            variable,
            body: next,
            ..
        } = body
        {
            existentials.insert(self.internalize_variable(variable, sort_variables)?);
            body = next;
        }
        let (term, constraints) =
            internalize_rule_pattern(self, body, sort_variables, UnlicensedInjectionSite::Refuse)?;
        Ok((Pattern { term, constraints }, existentials))
    }

    /// Reject syntax that the implication RPC boundary does not permit.
    pub fn validate_implication_pattern(
        &self,
        pattern: &kore::Pattern,
    ) -> Result<(), DefinitionError> {
        if let Some(name) = self.macro_or_alias_in_pattern(pattern) {
            Err(DefinitionError::MacroOrAliasInImplication(name))
        } else {
            Ok(())
        }
    }

    /// Reject preprocessing symbols before executable KORE is internalized.
    ///
    /// Alias internalization expands alias applications, so callers that execute a raw pattern
    /// must validate it first to preserve the invalid-input boundary.
    pub fn validate_executable_pattern(
        &self,
        pattern: &kore::Pattern,
    ) -> Result<(), DefinitionError> {
        if let Some(name) = self.macro_or_alias_in_pattern(pattern) {
            Err(DefinitionError::MacroOrAliasInExecutablePattern(name))
        } else {
            Ok(())
        }
    }

    fn macro_or_alias_in_pattern(&self, pattern: &kore::Pattern) -> Option<String> {
        let mut pending = vec![pattern];
        // Each pop pushes only proper subpatterns of the popped one, so the loop terminates.
        // Invariant: `pending` holds exactly the subpatterns not yet inspected.
        while let Some(pattern) = pending.pop() {
            match pattern {
                kore::Pattern::Application { symbol, arguments }
                | kore::Pattern::AssociativeApplication {
                    symbol, arguments, ..
                } => {
                    if self.aliases.contains_key(&symbol.name)
                        || self
                            .symbols
                            .get(symbol.name.as_str())
                            .is_some_and(|symbol| symbol.attributes.macro_or_alias)
                    {
                        return Some(symbol.name.clone());
                    }
                    pending.extend(arguments.iter().rev());
                }
                kore::Pattern::And { arguments, .. } | kore::Pattern::Or { arguments, .. } => {
                    pending.extend(arguments.iter().rev());
                }
                kore::Pattern::Not { argument, .. }
                | kore::Pattern::Next { argument, .. }
                | kore::Pattern::Ceil { argument, .. }
                | kore::Pattern::Floor { argument, .. } => pending.push(argument),
                kore::Pattern::Implies { left, right, .. }
                | kore::Pattern::Iff { left, right, .. }
                | kore::Pattern::Rewrites { left, right, .. }
                | kore::Pattern::Equals { left, right, .. }
                | kore::Pattern::In { left, right, .. } => {
                    pending.push(right);
                    pending.push(left);
                }
                kore::Pattern::Exists { body, .. }
                | kore::Pattern::Forall { body, .. }
                | kore::Pattern::Mu { body, .. }
                | kore::Pattern::Nu { body, .. } => pending.push(body),
                kore::Pattern::String(_)
                | kore::Pattern::Variable(_)
                | kore::Pattern::Top { .. }
                | kore::Pattern::Bottom { .. }
                | kore::Pattern::DomainValue { .. } => {}
            }
        }
        None
    }

    /// Internalize the alternatives of a top-level KORE disjunction.
    pub(crate) fn internalize_disjunction(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &[Name],
    ) -> Result<Vec<Pattern>, DefinitionError> {
        let pattern = expand_aliases(pattern, &self.aliases)?;
        crate::rule::term_disjuncts(&pattern)
            .into_iter()
            .map(|alternative| {
                let (term, constraints) = internalize_rule_pattern(
                    self,
                    &alternative,
                    sort_variables,
                    UnlicensedInjectionSite::Refuse,
                )?;
                Ok(Pattern { term, constraints })
            })
            .collect()
    }

    pub(crate) fn internalize_syntax_sort(
        &self,
        sort: &kore::Sort,
        sort_variables: &[Name],
    ) -> Result<Sort, DefinitionError> {
        let known = sort_variables.iter().cloned().collect::<BTreeSet<_>>();
        internalize_sort(sort, &self.sorts, &known)
    }

    pub(crate) fn internalize_variable(
        &self,
        variable: &kore::Variable,
        sort_variables: &[Name],
    ) -> Result<Variable, DefinitionError> {
        let sort = self.internalize_syntax_sort(&variable.sort, sort_variables)?;
        read_variable(variable, sort)
    }

    fn internalize_term_with(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &BTreeSet<Name>,
        injection_role: UnlicensedInjectionSite,
        floated: &mut Vec<crate::rule::Predicate>,
        mut deferred_predicates: Option<&mut Vec<kore::Pattern>>,
        reading: PredicateReading,
    ) -> Result<Term, DefinitionError> {
        match pattern {
            kore::Pattern::String(value) => {
                // A string pattern is a value of `SortString`, of the kind the definition gives
                // that sort and validated for it, as a `\dv` is; where the definition gives it
                // none, the code points of a string.
                let sort = Sort::builtin(BuiltinSort::String);
                let kind = match self.domain_kind(&sort) {
                    Some(_) => self.validate_domain_value(&sort, value)?,
                    None => DomainKind::String,
                };
                Ok(Term::domain_value_of(kind, sort, value.clone()))
            }
            kore::Pattern::Variable(variable) => {
                let sort = internalize_sort(&variable.sort, &self.sorts, sort_variables)?;
                Ok(Term::variable(read_variable(variable, sort)?))
            }
            kore::Pattern::Application { symbol, arguments } => {
                self.validate_application_shape(symbol, arguments.len())?;
                let arguments = arguments
                    .iter()
                    .map(|argument| {
                        self.internalize_term_with(
                            argument,
                            sort_variables,
                            injection_role,
                            floated,
                            deferred_predicates.as_deref_mut(),
                            reading,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.internalize_application(symbol, arguments, sort_variables, injection_role)
            }
            kore::Pattern::DomainValue { sort, value } => {
                let sort = internalize_sort(sort, &self.sorts, sort_variables)?;
                let kind = self.validate_domain_value(&sort, value)?;
                Ok(Term::domain_value_of(kind, sort, value.clone()))
            }
            kore::Pattern::And { arguments, .. } => {
                let (terms, predicates): (Vec<_>, Vec<_>) = arguments
                    .iter()
                    .partition(|argument| crate::rule::contains_term_component(argument));
                let sort_variables = sort_variables.iter().cloned().collect::<Vec<_>>();
                for predicate in predicates {
                    if let Some(deferred) = deferred_predicates.as_deref_mut() {
                        deferred.push(predicate.clone());
                    } else {
                        // A condition conjoined to a term is read as written; a connective over
                        // terms there is a set of values, not a condition.
                        crate::rule::refuse_term_connective(predicate, reading)?;
                        floated.push(crate::rule::internalize_predicate_reading(
                            self,
                            predicate,
                            &sort_variables,
                            injection_role,
                            reading,
                        )?);
                    }
                }
                let known = sort_variables.iter().cloned().collect::<BTreeSet<_>>();
                let mut arguments = terms
                    .into_iter()
                    .map(|argument| {
                        self.internalize_term_with(
                            argument,
                            &known,
                            injection_role,
                            floated,
                            deferred_predicates.as_deref_mut(),
                            reading,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let Some(mut result) = arguments.pop() else {
                    return Err(DefinitionError::ExpectedTerm("top"));
                };
                // Invariant: `result` is the conjunction of the arguments popped so far.
                while let Some(left) = arguments.pop() {
                    result = Term::and(left, result);
                }
                Ok(result)
            }
            kore::Pattern::AssociativeApplication {
                associativity,
                symbol,
                arguments,
            } => {
                // The steps, and their order, of the nested applications the notation denotes
                // (`BackendDefinition::associate_collections`), so the two forms build the same
                // term and report the same error first.
                let mut internalize = |argument| {
                    self.internalize_term_with(
                        argument,
                        sort_variables,
                        injection_role,
                        floated,
                        deferred_predicates.as_deref_mut(),
                        reading,
                    )
                };
                let apply = |pair| {
                    self.internalize_application(symbol, pair, sort_variables, injection_role)
                };
                let empty = || DefinitionError::EmptyAssociativeApplication(symbol.name.clone());
                match associativity {
                    // `s(…s(s(a1, a2), a3)…, an)` applies `s` to what it has internalized
                    // before it internalizes the next argument.
                    kore::Associativity::Left => {
                        let mut arguments = arguments.iter();
                        let mut result = internalize(arguments.next().ok_or_else(empty)?)?;
                        for argument in arguments {
                            let argument = internalize(argument)?;
                            result = apply(vec![result, argument])?;
                        }
                        Ok(result)
                    }
                    // `s(a1, s(a2, … s(a(n-1), an)…))` internalizes every argument, in order,
                    // before its innermost application, and applies `s` from there outwards.
                    kore::Associativity::Right => {
                        let arguments = arguments
                            .iter()
                            .map(&mut internalize)
                            .collect::<Result<Vec<_>, _>>()?;
                        let mut arguments = arguments.into_iter().rev();
                        let mut result = arguments.next().ok_or_else(empty)?;
                        for argument in arguments {
                            result = apply(vec![argument, result])?;
                        }
                        Ok(result)
                    }
                }
            }
            kore::Pattern::Top { .. } => Err(DefinitionError::ExpectedTerm("top")),
            kore::Pattern::Bottom { .. } => Err(DefinitionError::ExpectedTerm("bottom")),
            kore::Pattern::Or { .. } => Err(DefinitionError::ExpectedTerm("or")),
            kore::Pattern::Not { .. } => Err(DefinitionError::ExpectedTerm("not")),
            kore::Pattern::Next { .. } => Err(DefinitionError::ExpectedTerm("next")),
            kore::Pattern::Implies { .. } => Err(DefinitionError::ExpectedTerm("implies")),
            kore::Pattern::Iff { .. } => Err(DefinitionError::ExpectedTerm("iff")),
            kore::Pattern::Rewrites { .. } => Err(DefinitionError::ExpectedTerm("rewrites")),
            kore::Pattern::Exists { .. } => Err(DefinitionError::ExpectedTerm("exists")),
            kore::Pattern::Forall { .. } => Err(DefinitionError::ExpectedTerm("forall")),
            kore::Pattern::Mu { .. } => Err(DefinitionError::ExpectedTerm("mu")),
            kore::Pattern::Nu { .. } => Err(DefinitionError::ExpectedTerm("nu")),
            kore::Pattern::Ceil { .. } => Err(DefinitionError::ExpectedTerm("ceil")),
            kore::Pattern::Floor { .. } => Err(DefinitionError::ExpectedTerm("floor")),
            kore::Pattern::Equals { .. } => Err(DefinitionError::ExpectedTerm("equals")),
            kore::Pattern::In { .. } => Err(DefinitionError::ExpectedTerm("in")),
        }
    }

    /// How the domain values of `sort` denote its elements, read from the hook and
    /// `hasDomainValues` attribute its head was declared with:
    /// - `INT.Int` gives [`DomainKind::Int`] (`syntax MyInt [hook(INT.Int)]` included),
    ///   `BOOL.Bool` gives [`DomainKind::Bool`], `FLOAT.Float` gives [`DomainKind::Float`],
    ///   `STRING.String` gives [`DomainKind::String`] and `BYTES.Bytes` gives
    ///   [`DomainKind::Bytes`];
    /// - `MINT.MInt` gives [`DomainKind::MInt`] of the width of `SortMInt{Sort<digits>{}}`, and
    ///   no kind for any other sort with that hook, which names no width;
    /// - a sort with domain values and no hook gives [`DomainKind::Token`] (an unhooked
    ///   `SortFloat` included), one with a hook the backend does not know
    ///   [`DomainKind::UnknownHook`], and a sort without domain values gives none.
    ///
    /// The kind is never read from a sort's name: the hook attribute of a sort states which
    /// domain it is, whichever its name (kk:t405-hook-attribute D and [ruling.kore] (1), (3):
    /// the convention is keyed on the attribute's string). A sort named `SortInt` or `SortBool`
    /// declared without its hook is a sort with domain values and no hook, whose texts are its
    /// values, as any other such sort's.
    pub fn domain_kind(&self, sort: &Sort) -> Option<DomainKind> {
        if let Some(index) = sort.shared_builtin_index() {
            return self.builtin_domain_kinds[index];
        }
        domain_kind_in(&self.sorts, sort)
    }

    /// Whether the definition gives `sort` the domain `kind` by its hook, whatever the sort is
    /// named ([`Self::domain_kind`], kk:t405-hook-attribute D): the domain values of `sort` are
    /// then the elements of that builtin domain, `\dv{SortN{}}("3")` the integer 3 where `SortN`
    /// is declared with `hook{}("INT.Int")`, as `\dv{SortInt{}}("3")` is where `SortInt` is.
    ///
    /// This is what the hook evaluators read: inside a hook evaluation the domain readers take a
    /// value at every sort of which this holds (`builtin::reads_as_builtin`, the same test over
    /// the same table of sorts, [`has_domain_in`]). So a caller that states what a hook
    /// evaluation computes, or which open point a value it computes rests on, asks this and
    /// agrees with the evaluation it describes: the open point of a power at a negative exponent
    /// (`builtin::power_point`), and the operand a short-circuit's literal condition discards
    /// (`deferred::bool_literal`), whose effects and definedness the bookkeeping marks.
    pub fn has_domain(&self, sort: &Sort, kind: DomainKind) -> bool {
        self.domain_kind(sort) == Some(kind)
    }

    /// Whether `sort` is the builtin domain `kind` under the builtin's own KORE name
    /// ([`DomainKind::named`]) and the definition gives it that domain by its hook
    /// ([`Self::has_domain`]). So it holds of `SortBool` declared with `hook{}("BOOL.Bool")`,
    /// and of no sort named `SortBool` declared without it: that sort's `true` is a text of a
    /// sort with no hook, which no reader takes for a Boolean.
    ///
    /// It declines a sort hooked with the domain under another name, which [`Self::has_domain`]
    /// admits. It is the test of a caller that builds or encodes the domain's values by the
    /// builtin's name, so that what it reads must stand at the sort it builds: the SMT
    /// translation, which maps `SortInt` and `SortBool` to SMT-LIB's `Int` and `Bool` and leaves
    /// every other sort uninterpreted, and the readers that compare a term with `Term::int` or
    /// `Term::bool`, or write a Boolean condition as `Predicate::Term`, whose truth is its
    /// equality with `\dv{SortBool{}}("true")`. At a renamed sort such a comparison would be
    /// one of terms of two sorts; declining the sort there leaves its values uninterpreted,
    /// which states less than the hook gives, and nothing false.
    pub fn reads_as(&self, sort: &Sort, kind: DomainKind) -> bool {
        let builtin = match kind {
            DomainKind::Int => BuiltinSort::Int,
            DomainKind::Bool => BuiltinSort::Bool,
            DomainKind::String => BuiltinSort::String,
            DomainKind::Bytes => BuiltinSort::Bytes,
            DomainKind::Float => BuiltinSort::Float,
            _ => return false,
        };
        sort.is_builtin(builtin) && self.has_domain(sort, kind)
    }

    /// The domain value of `sort` that `value` names in this definition, built with the kind
    /// [`Self::domain_kind`] gives the sort and stored in that kind's canonical text: `07` at a
    /// sort hooked `INT.Int` is `7`, and `-1p8` at `MInt{8}` is `255p8`. A text that names no
    /// element of the sort is refused with [`DefinitionError::InvalidDomainValue`], as at load.
    ///
    /// This is how a library caller builds a domain value of a definition's sort; a value of a
    /// builtin-named sort can also be built without a definition by [`Term::int`],
    /// [`Term::bool`], [`Term::string`] and [`Term::bytes`].
    pub fn domain_value(
        &self,
        sort: Sort,
        value: impl Into<kore::KoreString>,
    ) -> Result<Term, DefinitionError> {
        let value = value.into();
        let kind = self.validate_domain_value(&sort, &value)?;
        Ok(Term::domain_value_of(kind, sort, value))
    }

    /// Whether the two literals `one` and `other` of `sort` denote one element or two, by the
    /// domain the sort's hook states it is (kk:t405-hook-attribute D: each literal denotes the
    /// value it writes, literals of one value one element, of different values different
    /// elements). Read only at a sort of `INT.Int`'s, `BOOL.Bool`'s, `STRING.String`'s,
    /// `BYTES.Bytes`'s or `FLOAT.Float`'s kind; `None` at any other sort and where either text
    /// names no element of the sort ([`Self::domain_value`]).
    ///
    /// The values are compared as the definition stores them, in their kind's canonical text, so
    /// `7` and `07` at a sort hooked `INT.Int` are [`LiteralPair::One`]. At a Float sort a pair
    /// is [`LiteralPair::Apart`] only where K's text states both values and they differ, or where
    /// one side is a NaN literal and the other a number of its format (no NaN datum is a number);
    /// two zero tokens of one format are [`LiteralPair::ZeroSigns`]; two NaN literals (of one
    /// stored text too), a NaN against another format's value, and a pair with an above-range
    /// side are [`LiteralPair::Unstated`].
    pub fn literal_pair(
        &self,
        sort: Sort,
        one: &kore::KoreString,
        other: &kore::KoreString,
    ) -> Option<LiteralPair> {
        let kind = self.domain_kind(&sort)?;
        if !matches!(
            kind,
            DomainKind::Int
                | DomainKind::Bool
                | DomainKind::String
                | DomainKind::Bytes
                | DomainKind::Float
        ) {
            return None;
        }
        let one = self.domain_value(sort, one.clone()).ok()?;
        let other = self.domain_value(sort, other.clone()).ok()?;
        let (
            crate::term::TermKind::DomainValue { value: one, .. },
            crate::term::TermKind::DomainValue { value: other, .. },
        ) = (one.kind(), other.kind())
        else {
            return None;
        };
        if kind == DomainKind::Float {
            // Read before the stored texts are compared: two NaN literals of one format share
            // one stored text, and t90 leaves which NaN each names open.
            let (Ok(one), Ok(other)) = (one.as_utf8(), other.as_utf8()) else {
                return Some(LiteralPair::Unstated);
            };
            return Some(crate::term::float_class::literal_pair(one, other));
        }
        Some(if one == other {
            LiteralPair::One
        } else {
            LiteralPair::Apart
        })
    }

    /// The kind of the domain value `value` of `sort` when it names an element of the sort;
    /// otherwise the reason it is refused.
    fn validate_domain_value(
        &self,
        sort: &Sort,
        value: &kore::KoreString,
    ) -> Result<DomainKind, DefinitionError> {
        let SortNode::Application { name, .. } = sort.node() else {
            return Err(DefinitionError::SortWithoutDomainValues {
                sort: Box::new(externalize::sort(sort)),
            });
        };
        let Some(info) = self.sorts.get(name) else {
            return Err(DefinitionError::UnknownSort(name.to_string()));
        };
        // A sort declared with a builtin domain's hook is that domain whether or not it carries
        // hasDomainValues (kk:t405-hook-attribute [ruling.kore] (3), keyed on the hook alone).
        if !info.has_domain_values
            && !info
                .hook
                .as_deref()
                .is_some_and(DomainKind::is_builtin_domain_hook)
        {
            return Err(DefinitionError::SortWithoutDomainValues {
                sort: Box::new(externalize::sort(sort)),
            });
        }
        let text = value.as_utf8().ok();
        let invalid = |reason| DefinitionError::InvalidDomainValue {
            sort: Box::new(externalize::sort(sort)),
            value: text.map_or_else(|| kore_string::quote(value), str::to_owned),
            reason,
        };
        // Only a sort hooked `MINT.MInt` that names no width has domain values and no kind.
        let kind = self
            .domain_kind(sort)
            .ok_or_else(|| invalid(InvalidDomainValueReason::NoWidth))?;
        match validate_text(kind, sort, value) {
            Ok(()) => {
                // A text of a sentence or a request is classified as it is read
                // (`crate::literal`).
                crate::literal::observe(kind, value.as_bytes());
                Ok(kind)
            }
            Err(TextRejection::NamesNoElement(reason)) => Err(invalid(reason)),
            Err(TextRejection::BeyondBound(bound)) => Err(DefinitionError::DomainValueTooLarge {
                sort: Box::new(externalize::sort(sort)),
                value: text.unwrap_or_default().to_owned(),
                bound,
            }),
            Err(TextRejection::HooklessParametricSort) => {
                Err(DefinitionError::HooklessParametricDomainValue {
                    sort: Box::new(externalize::sort(sort)),
                    value: text.unwrap_or_default().to_owned(),
                })
            }
        }
    }

    fn validate_application_shape(
        &self,
        syntax: &kore::Symbol,
        argument_count: usize,
    ) -> Result<(), DefinitionError> {
        let symbol = self
            .symbols
            .get(syntax.name.as_str())
            .ok_or_else(|| DefinitionError::UnknownSymbol(syntax.name.clone()))?;
        if syntax.sort_parameters.len() != symbol.sort_variables.len() {
            return Err(DefinitionError::WrongSortArgumentCount {
                symbol: syntax.name.clone(),
                expected: symbol.sort_variables.len(),
                actual: syntax.sort_parameters.len(),
            });
        }
        if argument_count != symbol.argument_sorts.len() {
            return Err(DefinitionError::WrongSymbolArity {
                symbol: syntax.name.clone(),
                expected: symbol.argument_sorts.len(),
                actual: argument_count,
            });
        }
        Ok(())
    }

    fn internalize_pattern_result_sort(
        &self,
        pattern: &kore::Pattern,
        sort_variables: &BTreeSet<Name>,
        injection_role: UnlicensedInjectionSite,
    ) -> Result<Sort, DefinitionError> {
        let syntax_sort = match pattern {
            kore::Pattern::Variable(variable) => Some(&variable.sort),
            kore::Pattern::Top { sort }
            | kore::Pattern::Bottom { sort }
            | kore::Pattern::Not { sort, .. }
            | kore::Pattern::Next { sort, .. }
            | kore::Pattern::And { sort, .. }
            | kore::Pattern::Or { sort, .. }
            | kore::Pattern::Rewrites { sort, .. }
            | kore::Pattern::Implies { sort, .. }
            | kore::Pattern::Iff { sort, .. }
            | kore::Pattern::Exists { sort, .. }
            | kore::Pattern::Forall { sort, .. } => Some(sort),
            kore::Pattern::Ceil { result_sort, .. }
            | kore::Pattern::Floor { result_sort, .. }
            | kore::Pattern::Equals { result_sort, .. }
            | kore::Pattern::In { result_sort, .. } => Some(result_sort),
            kore::Pattern::Mu { variable, .. } | kore::Pattern::Nu { variable, .. } => {
                Some(&variable.sort)
            }
            kore::Pattern::DomainValue { sort, .. } => Some(sort),
            kore::Pattern::String(_) => return Ok(Sort::builtin(BuiltinSort::String)),
            kore::Pattern::Application { .. } | kore::Pattern::AssociativeApplication { .. } => {
                None
            }
        };
        match syntax_sort {
            Some(sort) => internalize_sort(sort, &self.sorts, sort_variables),
            None => Ok(self
                .internalize_term_with_validation(
                    pattern,
                    &sort_variables.iter().cloned().collect::<Vec<_>>(),
                    injection_role,
                )?
                .sort()),
        }
    }

    /// Build a symbol application after alias expansion, rejecting constructor-schema
    /// instances at sorts whose values are fixed by a hook or domain values.
    fn internalize_application(
        &self,
        syntax: &kore::Symbol,
        arguments: Vec<Term>,
        sort_variables: &BTreeSet<Name>,
        injection_role: UnlicensedInjectionSite,
    ) -> Result<Term, DefinitionError> {
        let symbol = self
            .symbols
            .get(syntax.name.as_str())
            .ok_or_else(|| DefinitionError::UnknownSymbol(syntax.name.clone()))?
            .clone();
        if syntax.sort_parameters.len() != symbol.sort_variables.len() {
            return Err(DefinitionError::WrongSortArgumentCount {
                symbol: syntax.name.clone(),
                expected: symbol.sort_variables.len(),
                actual: syntax.sort_parameters.len(),
            });
        }
        if arguments.len() != symbol.argument_sorts.len() {
            return Err(DefinitionError::WrongSymbolArity {
                symbol: syntax.name.clone(),
                expected: symbol.argument_sorts.len(),
                actual: arguments.len(),
            });
        }
        let sort_arguments = syntax
            .sort_parameters
            .iter()
            .map(|sort| internalize_sort(sort, &self.sorts, sort_variables))
            .collect::<Result<Vec<_>, _>>()?;
        let substitution = symbol
            .sort_variables
            .iter()
            .cloned()
            .zip(sort_arguments.iter().cloned())
            .collect::<BTreeMap<_, _>>();
        if symbol.attributes.declares_constructor()
            && matches!(symbol.result_sort.node(), SortNode::Variable(_))
        {
            let result = substitute_sort(&symbol.result_sort, &substitution);
            if let SortNode::Application { name, .. } = result.node()
                && self
                    .sorts
                    .get(name)
                    .is_some_and(|info| info.hook.is_some() || info.has_domain_values)
            {
                return Err(DefinitionError::ConstructorAtFixedSort {
                    symbol: syntax.name.clone(),
                    sort: Box::new(externalize::sort(&result)),
                });
            }
        }
        if syntax.is(WellKnownSymbol::Inj)
            && let [source, target] = sort_arguments.as_slice()
            && !self.injection_licensed(source, target, injection_role)
        {
            return Err(DefinitionError::NotSubsort {
                source: Box::new(externalize::sort(source)),
                target: Box::new(externalize::sort(target)),
            });
        }
        // An injection `inj{S, T}(t)` is an application whose argument sort is `S`, so its
        // operand is checked like every other argument: an operand of any other sort, a strict
        // subsort of `S` included, is refused on every route, as the verifier refuses it.
        for (index, (expected, argument)) in symbol
            .argument_sorts
            .iter()
            .map(|sort| substitute_sort(sort, &substitution))
            .zip(&arguments)
            .enumerate()
        {
            let actual = argument.sort();
            if expected != actual {
                return Err(DefinitionError::IncorrectArgumentSort {
                    symbol: syntax.name.clone(),
                    index,
                    expected: Box::new(externalize::sort(&expected)),
                    actual: Box::new(externalize::sort(&actual)),
                });
            }
        }
        if syntax.is(WellKnownSymbol::Inj)
            && let ([source, target], [argument]) =
                (sort_arguments.as_slice(), arguments.as_slice())
        {
            return Ok(self.canonical_injection(*source, *target, argument.clone()));
        }
        Ok(Term::application(symbol, sort_arguments, arguments))
    }

    /// The cell collection whose sort is `sort`, where it is one ([`CellCollection`]).
    fn cell_collection(&self, sort: &Sort) -> Option<&CellCollection> {
        let SortNode::Application { name, arguments } = sort.node() else {
            return None;
        };
        if !arguments.is_empty() {
            return None;
        }
        self.sorts.get(name)?.cell_collection.as_ref()
    }

    /// Whether `collection` is the sort of a cell collection whose instance sort is `instance`
    /// ([`CellCollection`]).
    pub(crate) fn is_cell_collection_of(&self, collection: &Sort, instance: &Sort) -> bool {
        self.cell_collection(collection)
            .is_some_and(|cell_collection| &cell_collection.instance == instance)
    }

    /// At the `MAP.Map` cell collection's sort `collection`, the functions whose one equation
    /// projects the key out of an instance cell's application ([`KeyProjection`]), each with the
    /// cell it reads and the argument position it projects; `None` at a sort that is no cell
    /// collection's. The key is read only when there is exactly one.
    #[must_use]
    pub fn cell_collection_key_equations(
        &self,
        collection: &Sort,
    ) -> Option<Vec<(&str, &str, usize)>> {
        Some(
            self.cell_collection(collection)?
                .key_equations
                .iter()
                .map(|key| (&*key.function, &*key.cell, key.position))
                .collect(),
        )
    }

    /// The sort of the one cell collection whose instance sort is `sort`, where there is one.
    fn instance_collection_sort(&self, sort: &Sort) -> Option<Sort> {
        let SortNode::Application { name, arguments } = sort.node() else {
            return None;
        };
        if !arguments.is_empty() {
            return None;
        }
        let collection = self.sorts.get(name)?.instance_of.as_ref()?;
        Some(Sort::simple(collection.clone()))
    }

    /// `inj{C, Y}(instance)` at the cell collection's sort `collection_sort` (`Y`, instance sort
    /// `C`) as the registry row `cell-below-its-collection` reads it at its decided reading
    /// `one-cell-collection` (kk:t260-cell-collection-subsort): the collection of the one
    /// instance, `YItem(instance)` for a Set or a List, and for a Map the binding of the
    /// instance's key to the instance. The key is what the definition's one key equation states
    /// ([`KeyProjection`]): of an application `cell(a1, ..., an)` of the cell its left side
    /// reads, the argument `ai` its right side projects. Of any other instance of a Map
    /// collection (a variable, a function application, another cell), and of every instance where
    /// the definition has no key equation or several, no key is computed here, and `None` is
    /// answered, as it is at a sort that is no cell collection's or for an instance of another
    /// sort: the caller keeps the injection, and leaves its comparison with a collection open.
    pub(crate) fn one_instance_collection(
        &self,
        collection_sort: &Sort,
        instance: &Term,
    ) -> Option<Term> {
        let cell_collection = self.cell_collection(collection_sort)?;
        if instance.sort() != cell_collection.instance {
            return None;
        }
        match &cell_collection.collection {
            CollectionMetadata::Set(set) => {
                Some(Term::set(set.clone(), vec![instance.clone()], None))
            }
            CollectionMetadata::List(list) => {
                Some(Term::list(list.clone(), vec![instance.clone()], None))
            }
            CollectionMetadata::Map(map) => {
                let key = cell_collection.key()?;
                let TermKind::Application {
                    symbol, arguments, ..
                } = instance.kind()
                else {
                    return None;
                };
                if symbol.name != key.cell {
                    return None;
                }
                let key = arguments.get(key.position)?;
                if key.sort() != map.key_sort {
                    return None;
                }
                Some(Term::map(
                    map.clone(),
                    vec![(key.clone(), instance.clone())],
                    None,
                ))
            }
        }
    }

    /// The instance `c` of which `collection`, a term of the cell collection's sort
    /// `collection_sort`, is the one-instance collection ([`Self::one_instance_collection`]),
    /// where it is one: a rest-free collection of one element (Set, List) or one binding (Map)
    /// that the instance builds back.
    pub(crate) fn sole_instance(&self, collection_sort: &Sort, collection: &Term) -> Option<Term> {
        let instance = match collection.kind() {
            TermKind::Set {
                elements,
                rest: None,
                ..
            } if elements.iter().count() == 1 => elements.iter().next()?.clone(),
            TermKind::List {
                heads, rest: None, ..
            } if heads.iter().count() == 1 => heads.iter().next()?.clone(),
            TermKind::Map {
                entries,
                rest: None,
                ..
            } if entries.iter().count() == 1 => entries.iter().next()?.1.clone(),
            _ => return None,
        };
        (self
            .one_instance_collection(collection_sort, &instance)
            .as_ref()
            == Some(collection))
        .then_some(instance)
    }

    /// `inj{source, target}(term)` in the one form the registry row `cell-below-its-collection`
    /// (decided `one-cell-collection`) leaves it, so that a cell's injection and the collection
    /// of that one cell never coexist:
    ///
    /// - at a cell collection's sort `Y` with instance sort `source`, the one-instance collection
    ///   ([`Self::one_instance_collection`]);
    /// - at a sort `target` above `Y`, from `Y`'s instance sort `source`, the injection of that
    ///   collection from `Y`: the written chain `C < Y < target` carries the injection triangle
    ///   (kk:t399-inj-coherence-convention), so `inj{C, target}(c)` is
    ///   `inj{Y, target}(inj{C, Y}(c))`, which the reading makes `inj{Y, target}({c})`.
    ///
    /// Where the collection is not built (a Map instance whose key no constructor shows), and at
    /// every other pair of sorts, the injection is [`Term::injection`]'s.
    pub(crate) fn canonical_injection(&self, source: Sort, target: Sort, term: Term) -> Term {
        if source != target {
            if let Some(collection) = self.one_instance_collection(&target, &term) {
                return collection;
            }
            if let Some(collection_sort) = self.instance_collection_sort(&source)
                && collection_sort != target
                && matches!(
                    self.sort_graph.check_subsort(&collection_sort, &target),
                    Ok(true)
                )
                && let Some(collection) = self.one_instance_collection(&collection_sort, &term)
            {
                return Term::injection(collection_sort, target, collection);
            }
        }
        Term::injection(source, target, term)
    }
}

/// [`BackendDefinition::domain_kind`] in the table of sorts `sorts`.
pub(crate) fn domain_kind_in(sorts: &BTreeMap<Name, SortInfo>, sort: &Sort) -> Option<DomainKind> {
    let SortNode::Application { name, .. } = sort.node() else {
        return None;
    };
    let info = sorts.get(name)?;
    DomainKind::of_declared_sort(sort, info.has_domain_values, info.hook.as_deref())
}

/// [`BackendDefinition::has_domain`] in the table of sorts `sorts`: the one test of whether a
/// sort is a builtin domain by its hook, which the hook evaluators' readers ask of the table of
/// the definition under evaluation (`builtin::reads_as_builtin`).
pub(crate) fn has_domain_in(
    sorts: &BTreeMap<Name, SortInfo>,
    sort: &Sort,
    kind: DomainKind,
) -> bool {
    domain_kind_in(sorts, sort) == Some(kind)
}

fn theories_equal_for_prune(left: &Theory, right: &Theory) -> bool {
    if left.len() != right.len() {
        return false;
    }
    left.iter().zip(right.iter()).all(|((lk, lg), (rk, rg))| {
        lk == rk
            && lg.len() == rg.len()
            && lg.iter().zip(rg.iter()).all(|((lp, lr), (rp, rr))| {
                lp == rp
                    && lr.len() == rr.len()
                    && lr
                        .iter()
                        .zip(rr.iter())
                        .all(|(a, b)| a.eq_for_prune(b, false))
            })
    })
}

fn predicate_theories_equal_for_prune(left: &PredicateTheory, right: &PredicateTheory) -> bool {
    if left.len() != right.len() {
        return false;
    }
    left.iter().zip(right.iter()).all(|((lp, lr), (rp, rr))| {
        lp == rp
            && lr.len() == rr.len()
            && lr.iter().zip(rr.iter()).all(|(a, b)| a.eq_for_prune(b))
    })
}

/// The least fixed point described at [`BackendDefinition::sort_is_inhabited`]; each round
/// scans the symbols and subsort sets once, and a round that adds no sort ends the iteration.
fn inhabited_sorts(definition: &BackendDefinition) -> BTreeSet<ClosedSort> {
    let mut inhabited = definition
        .sorts
        .iter()
        .filter(|(_, info)| {
            info.parameters.is_empty()
                && (info.hook.is_some() || info.has_domain_values || info.collection.is_some())
        })
        .map(|(name, _)| ClosedSort::simple(name.clone()))
        .collect::<BTreeSet<_>>();
    let builders = definition
        .symbols
        .values()
        .filter(|symbol| symbol.sort_variables.is_empty() && !symbol.attributes.owes_definedness())
        .filter_map(|symbol| {
            let result = ClosedSort::new(symbol.result_sort).ok()?;
            let arguments = symbol
                .argument_sorts
                .iter()
                .map(|sort| ClosedSort::new(*sort).ok())
                .collect::<Option<Vec<_>>>()?;
            Some((result, arguments))
        })
        .collect::<Vec<_>>();
    // Invariant: `inhabited` holds only sorts shown to have a value; a round that adds none ends.
    loop {
        let before = inhabited.len();
        for (result, arguments) in &builders {
            if !inhabited.contains(result)
                && arguments
                    .iter()
                    .all(|argument| inhabited.contains(argument))
            {
                inhabited.insert(result.clone());
            }
        }
        for (supersort, below) in definition.sort_graph.closures() {
            if !inhabited.contains(supersort) && below.iter().any(|sort| inhabited.contains(sort)) {
                inhabited.insert(supersort.clone());
            }
        }
        if inhabited.len() == before {
            return inhabited;
        }
    }
}

/// The sentences of `modules` that the load leaves out as compiler errata: each whose form, read
/// in the whole text `declarations` indexes, is an erratum (`errata::matching_in`, the function
/// the frontend's emission and `erratumSentences` also call), so the three leave out the same
/// sentences.
///
/// An erratum's ruling says the sentence is not in the theory of the K text, so it is in no
/// theory the load builds: no fact, algebraic or stated, is read from it, and it is classified as
/// nothing. That holds of [`Erratum::T35`] (kk:t35-set-concat-overlap), whose sentence states
/// `K K = K` where the concatenation has no value; of [`Erratum::T100`] (kk:t100-ctor-unit),
/// whose sentence the unit law of its symbol makes false; and of [`Erratum::T446`]
/// (kk:t446-cell-collection-nojunk-erratum), whose sentence K's text does not state. Each is
/// left out by its form, whoever wrote the text, and never silently:
/// [`BackendDefinition::left_out_errata`] names each by the entry that rules it.
///
/// The declarations are indexed once: T100's shape is every no-confusion axiom's, so a scan per
/// axiom would read the declarations once for each of them.
fn left_out_errata(
    declarations: &errata::Declarations<'_>,
    modules: &[&kore::Module],
) -> Vec<LeftOutErratum> {
    modules
        .iter()
        .flat_map(|module| {
            module
                .sentences
                .iter()
                .enumerate()
                .filter_map(move |(index, sentence)| {
                    errata::matching_in(declarations, sentence).map(|erratum| LeftOutErratum {
                        module: Name::from(module.name.as_str()),
                        index,
                        erratum,
                    })
                })
        })
        .collect()
}

fn collect_finite_sort_constructors(
    definition: &BackendDefinition,
) -> Result<BTreeMap<Sort, FiniteConstructorDomain>, DefinitionError> {
    let index = FixedRootSymbols::of(definition);
    let mut domains = BTreeMap::new();
    for axiom in &definition.axioms {
        // A no-junk sentence, selected by the one predicate every confinement reader shares
        // ([`crate::rule::no_junk_listing`]; k-rust-a8's ruling (a) of 2026-12-05,
        // NOJUNKFORM-2): a listing, with or without `constructor{}()` and a `\bottom` operand,
        // `\or`'s unit, and so with one alternative too; never a simplification, a claim. An
        // `\or` with a diagonal or a fixed argument is no listing and gives no domain.
        if crate::rule::no_junk_listing(&axiom.pattern, &axiom.attributes).is_none() {
            continue;
        }
        let mut alternatives = Vec::new();
        flatten_or(&axiom.pattern, &mut alternatives);
        let mut domain_sort = None;
        let mut constructors = BTreeSet::new();
        let mut valid = true;
        for alternative in alternatives {
            match alternative {
                kore::Pattern::Bottom { sort } => {
                    let Ok(sort) = definition.internalize_syntax_sort(sort, &axiom.parameters)
                    else {
                        valid = false;
                        break;
                    };
                    if domain_sort.get_or_insert(sort) != &sort {
                        valid = false;
                        break;
                    }
                }
                alternative => {
                    let mut constructor = alternative;
                    let mut binders = BTreeSet::new();
                    while let kore::Pattern::Exists { variable, body, .. } = constructor {
                        let Ok(sort) =
                            definition.internalize_syntax_sort(&variable.sort, &axiom.parameters)
                        else {
                            valid = false;
                            break;
                        };
                        binders.insert(read_variable(variable, sort)?);
                        constructor = body;
                    }
                    if !valid {
                        break;
                    }
                    let Ok(term) = definition.internalize_term_with_validation(
                        constructor,
                        &axiom.parameters,
                        UnlicensedInjectionSite::Refuse,
                    ) else {
                        valid = false;
                        break;
                    };
                    let Some(head) = constructor_head(&term) else {
                        valid = false;
                        break;
                    };
                    if !term.attributes().variables.is_subset(&binders) {
                        valid = false;
                        break;
                    }
                    let sort = term.sort();
                    if domain_sort.get_or_insert(sort) != &sort {
                        valid = false;
                        break;
                    }
                    constructors.insert(head);
                }
            }
        }
        if valid && !constructors.is_empty() {
            let sort = domain_sort.expect("a nonempty domain has a sort");
            if let Some(domain) = FiniteConstructorDomain::complete(&index, &sort, constructors) {
                domains.insert(sort, domain);
            }
        }
    }
    Ok(domains)
}

pub(crate) fn constructor_head(term: &Term) -> Option<ConstructorHead> {
    match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            ..
        } if symbol.attributes.head_role() == HeadRole::FreeConstructor => {
            Some(ConstructorHead::Symbol {
                name: symbol.name.clone(),
                sort_arguments: *sort_arguments,
            })
        }
        TermKind::Injection { source, target, .. } => Some(ConstructorHead::Injection {
            source: *source,
            target: *target,
        }),
        _ => None,
    }
}

fn flatten_or<'a>(pattern: &'a kore::Pattern, output: &mut Vec<&'a kore::Pattern>) {
    if let kore::Pattern::Or { arguments, .. } = pattern {
        for argument in arguments {
            flatten_or(argument, output);
        }
    } else {
        output.push(pattern);
    }
}

/// Refuses a sort declared under the KORE name of a builtin with a hook other than that
/// builtin's ([`DefinitionError::BuiltinNameWithOtherHook`]).
///
/// The hook decides which domain a sort is ([`BackendDefinition::domain_kind`]), but the
/// readers that work without the definition at hand (the truth of a Boolean term, the integer,
/// string and byte readers, the SMT translation, the literal storage of
/// `LiteralEncoding::of_domain_value`) take a value of `SortInt`, `SortBool`, `SortString`,
/// `SortBytes`, `SortFloat` or `SortMInt{W}` for that builtin by the sort's name. A value is
/// marked only where its sort has no hook ([`DomainKind::Token`]), so at a sort of such a name
/// hooked otherwise (another builtin's hook, or one the backend does not know) nothing on the
/// value tells those readers apart from the builtin: `\dv{SortBool{}}("false")` of a `SortBool`
/// hooked `STRING.String` would be read as the Boolean `false`, an answer about a string. Such
/// a definition is refused at load rather than run on that reading.
///
/// Not refused: a sort of such a name with no hook (its values carry the mark of a sort with no
/// hook), one with its builtin's own hook, and a sort hooked like a builtin under another name
/// (no reader reads it by name, [`BackendDefinition::reads_as`]).
fn reject_builtin_names_with_other_hooks(
    sorts: &BTreeMap<Name, SortInfo>,
) -> Result<(), DefinitionError> {
    for (name, info) in sorts {
        let Some(hook) = info.hook.as_deref() else {
            continue;
        };
        let Some(builtin_hook) = name
            .strip_prefix("Sort")
            .and_then(|k_name| k_rust_domain::prelude_hook(k_name, info.parameters.len()))
        else {
            continue;
        };
        if hook != builtin_hook {
            return Err(DefinitionError::BuiltinNameWithOtherHook {
                sort: name.to_string(),
                hook: hook.to_owned(),
            });
        }
    }
    Ok(())
}

fn validate_alias_declarations(
    modules: &[&kore::Module],
    sorts: &BTreeMap<Name, SortInfo>,
) -> Result<(), DefinitionError> {
    for module in modules {
        for sentence in &module.sentences {
            let kore::Sentence::AliasDeclaration {
                alias,
                argument_sorts,
                result_sort,
                ..
            } = sentence
            else {
                continue;
            };
            let known = alias
                .sort_parameters
                .iter()
                .map(|sort| match sort {
                    kore::Sort::Variable(name) => Ok(Name::from(name.as_str())),
                    kore::Sort::Application { .. } => Err(DefinitionError::InvalidSortParameter),
                })
                .collect::<Result<BTreeSet<_>, _>>()?;
            for sort in argument_sorts.iter().chain([result_sort]) {
                internalize_sort(sort, sorts, &known)?;
            }
        }
    }
    Ok(())
}

/// Visits the modules `name` reaches, each once: `ordered` lists them in postorder (a module
/// after the modules it imports), `preorder` in the order the imports, read in declaration
/// order, first reach them.
fn visit_module<'a>(
    name: &str,
    modules: &BTreeMap<&str, &'a kore::Module>,
    visiting: &mut Vec<String>,
    visited: &mut BTreeSet<String>,
    ordered: &mut Vec<&'a kore::Module>,
    preorder: &mut Vec<&'a kore::Module>,
) -> Result<(), DefinitionError> {
    if visited.contains(name) {
        return Ok(());
    }
    if let Some(start) = visiting.iter().position(|module| module == name) {
        let mut cycle = visiting[start..].to_vec();
        cycle.push(name.to_owned());
        return Err(DefinitionError::ImportCycle(cycle));
    }
    let module = modules
        .get(name)
        .copied()
        .ok_or_else(|| DefinitionError::NoSuchModule(name.to_owned()))?;
    visiting.push(name.to_owned());
    preorder.push(module);
    // A module found in `visiting` closes an import cycle; `visited` skips finished modules.
    // Invariant: `visiting` is the import path down to `name`; `visited` holds finished modules;
    // a module is in `preorder` exactly when it is in `visiting` or `visited`.
    for sentence in &module.sentences {
        if let kore::Sentence::Import { module, .. } = sentence {
            visit_module(module, modules, visiting, visited, ordered, preorder)?;
        }
    }
    visiting.pop();
    visited.insert(name.to_owned());
    ordered.push(module);
    Ok(())
}

/// Axiom and claim sentences of `module` in declaration order. Within one priority group the
/// backend tries rules in this order, main module first and imports depth-first in their written
/// order; which rule an engine follows among equal-priority rules is not a K contract
/// (docs/compatibility.md#search-results).
fn rule_sentence_indices(module: &kore::Module) -> Vec<usize> {
    module
        .sentences
        .iter()
        .enumerate()
        .filter(|(_, sentence)| {
            matches!(
                sentence,
                kore::Sentence::Axiom { .. } | kore::Sentence::Claim { .. }
            )
        })
        .map(|(index, _)| index)
        .collect()
}

/// Adds the name of every sort variable of `sort` to `variables`.
fn kore_sort_variables(sort: &kore::Sort, variables: &mut BTreeSet<Name>) {
    match sort {
        kore::Sort::Variable(name) => {
            variables.insert(Name::from(name.as_str()));
        }
        kore::Sort::Application { arguments, .. } => {
            for argument in arguments {
                kore_sort_variables(argument, variables);
            }
        }
    }
}

pub(crate) fn internalize_sort(
    sort: &kore::Sort,
    sorts: &BTreeMap<Name, SortInfo>,
    variables: &BTreeSet<Name>,
) -> Result<Sort, DefinitionError> {
    match sort {
        kore::Sort::Variable(name) => match variables.get(name.as_str()) {
            Some(name) => Ok(Sort::variable(name.clone())),
            None => Err(DefinitionError::UnknownSort(name.clone())),
        },
        kore::Sort::Application { name, arguments } => {
            // The table's own name: every sort of one name shares one allocation, so comparing
            // two of them takes the pointer shortcut of `Ord for Sort` and `Arc`'s equality.
            let (table_name, info) = sorts
                .get_key_value(name.as_str())
                .ok_or_else(|| DefinitionError::UnknownSort(name.clone()))?;
            if arguments.len() != info.parameters.len() {
                return Err(DefinitionError::WrongSortArity {
                    sort: name.clone(),
                    expected: info.parameters.len(),
                    actual: arguments.len(),
                });
            }
            Ok(Sort::application(
                table_name.clone(),
                arguments
                    .iter()
                    .map(|sort| internalize_sort(sort, sorts, variables))
                    .collect::<Result<Vec<_>, _>>()?,
            ))
        }
    }
}

pub(crate) fn substitute_sort(sort: &Sort, substitution: &BTreeMap<Name, Sort>) -> Sort {
    match sort.node() {
        SortNode::Variable(name) => substitution.get(name).cloned().unwrap_or(*sort),
        SortNode::Application { name, arguments } => Sort::application(
            name.clone(),
            arguments
                .iter()
                .map(|argument| substitute_sort(argument, substitution))
                .collect(),
        ),
    }
}

fn symbol_attributes(
    symbol_name: &str,
    attributes: &kore::Attributes,
    axiom_facts: AlgebraicAxioms,
    stated: StatedSymbolFacts,
) -> Result<SymbolAttributes, DefinitionError> {
    let constructor =
        attributes.has(KoreAttribute::Constructor) || attributes.has(KoreAttribute::SortInjection);
    let function = attributes.has(KoreAttribute::Function);
    // Exactly one value at every argument is read from `functional{}()` (the reading
    // functional-axiom, kk:t397-functional-attribute-alone) or from `function{}()` and
    // `total{}()` together. `total{}()` alone states no more than that an application has at
    // least one element, or nothing, under its readings; exactly one holds under none, so it
    // gives no one-value fact here, and with no other role attribute the symbol is plain. This
    // is the reading states-nothing of the row total-attribute-meaning
    // (kk:t464-total-attribute-alone), weaker than its default at-least-one (definedness at
    // every argument), which krust does not take yet (ticket krust-total-alone-at-least-one);
    // the load records it (`load_readings`, `open_point::TOTAL_ALONE_STATES_NOTHING`).
    let total = attributes.has(KoreAttribute::Functional)
        || (function && attributes.has(KoreAttribute::Total));
    // `anywhere{}()` on a symbol adds no sentence (kk:t490), so it states no fact of it: no
    // upper bound on its values, and no one value. It makes the symbol computed (its anywhere
    // rules are equations of it, `SymbolAttributes::is_computed`) but gives it no type: with no
    // other role attribute the symbol is plain, settled by kk:t490, as a symbol with no
    // attribute is (a symbol under no axiom is any relation, kk:t490). With `total{}()` and no
    // `function{}()` it is the `total{}()`-alone case above, as `anywhere{}()` adds nothing
    // (kk:t490 (6)): plain, under the same states-nothing reading of kk:t464. With
    // `injective{}()` alone it is plain too, with no injectivity and no one value: the reading
    // attribute-only of the row injective-attribute-meaning (kk:t493-injective-attribute-alone),
    // weaker than its default unique-output (the functional pattern, exactly one value at every
    // argument). The load records it for every injective symbol in the row's scope (written
    // without `function{}()` or with `anywhere{}()`) with no exactly-one-value fact, a partial
    // anywhere function among them, and for no function written without `anywhere{}()`, which
    // the row does not reach (`load_readings`, `open_point::INJECTIVE_ALONE_ATTRIBUTE_ONLY`).
    let evaluated_by_preprocessing = [
        KoreAttribute::Macro,
        KoreAttribute::MacroRec,
        KoreAttribute::Alias,
        KoreAttribute::AliasRec,
    ]
    .into_iter()
    .any(|key| attributes.has(key));
    let symbol_type = if constructor {
        SymbolType::Constructor
    } else if total {
        SymbolType::Function(FunctionType::Total)
    } else if function || evaluated_by_preprocessing {
        // A symbol evaluated by its equations without a totality claim is partial:
        // its applications carry definedness obligations. A macro or alias with `total{}()`
        // and no `function{}()` is one: `total{}()` without `function{}()` states nothing
        // (the reading states-nothing of kk:t464-total-attribute-alone, as above), so a symbol
        // evaluated by preprocessing is partial.
        SymbolType::Function(FunctionType::Partial)
    } else {
        // A relation: its applications have a value, one value or a root apart from another
        // only where a written sentence says so (`stated`). A hook evaluates a computed
        // symbol, and a plain one is computed only by anywhere rules; the backend runs no hook
        // of a symbol that is neither.
        if attributes.has(KoreAttribute::Hook) && !attributes.has(KoreAttribute::Anywhere) {
            return Err(DefinitionError::HookedSymbolWithoutFunctionRole(
                symbol_name.to_owned(),
            ));
        }
        SymbolType::Plain
    };
    let mut algebraic = axiom_facts;
    for (attribute, fact) in [
        (KoreAttribute::Assoc, AlgebraicAxioms::assoc()),
        (KoreAttribute::Comm, AlgebraicAxioms::comm()),
        (KoreAttribute::Idem, AlgebraicAxioms::idem()),
    ] {
        if attributes.has(attribute) {
            algebraic = algebraic.union(fact);
        }
    }
    // A constructor with an algebraic fact loads: the laws an attribute's convention adds
    // (kk:t406-ctor-algebraic-attribute [ruling.kore] (5)) or a written law states head the
    // symbol, so kk:t396-ctor-attribute-alone's default `constructors-unless-equated` states no
    // no confusion of it and the theory keeps a model (`SymbolAttributes::constructor_equated`;
    // the role is no free constructor's, `SymbolAttributes::head_role`). A sort injection with
    // one is refused as before: an injection is unary, a shape at which t406 (5) states no form
    // of the law and leaves the point open.
    //
    // Follow-up (k-rust-a8, 2026-12-04, lane T406CONV-2): KORE's validity names no attribute
    // (kk:t396-ctor-attribute-alone (1)), so this text is valid, and a load refusal of a valid
    // text refuses before any step depends on the open point. It should become an unsupported
    // answer naming the point, at the steps (or the whole-text sentence) that read it; kept a
    // load refusal here until then.
    if attributes.has(KoreAttribute::SortInjection) && !algebraic.is_empty() {
        let claim = "sortInjection";
        let facts = [
            ("assoc", AlgebraicAxioms::assoc()),
            ("comm", AlgebraicAxioms::comm()),
            ("idem", AlgebraicAxioms::idem()),
            ("unit", AlgebraicAxioms::unit()),
        ]
        .into_iter()
        .filter_map(|(name, fact)| (algebraic.union(fact) == algebraic).then_some(name))
        .collect::<Vec<_>>()
        .join(", ");
        return Err(DefinitionError::MalformedAttribute(format!(
            "symbol {symbol_name} is declared {claim} but algebraic axioms identify its applications: {facts}"
        )));
    }
    let smt_hook = attributes
        .string(KoreAttribute::SmtHook)?
        .map(str::to_owned);
    let smtlib = attributes.string(KoreAttribute::Smtlib)?.map(str::to_owned);
    let hook = attributes.string(KoreAttribute::Hook)?;
    let smt = if let Some(smt_hook) = smt_hook {
        let template = SExpr::parse(&smt_hook).map_err(|error| {
            DefinitionError::MalformedAttribute(format!("invalid smt-hook {smt_hook:?}: {error}"))
        })?;
        // The solver reads `^%Int` by its value, the t-division remainder of the power, not by
        // the `smt-hook` written on it (`smt::power_remainder_encoding`): the hook names the
        // operation, whatever template its declaration gives it.
        Some(SmtType::Hook(if hook == Some("INT.powmod") {
            crate::smt::power_remainder_encoding()
        } else {
            template
        }))
    } else {
        smtlib.map(SmtType::Lib)
    };
    // `symbol'Kywd'` is an attribute no sentence describes (kk:t756-symbol-label-names): only
    // the `BYTES` conversions ask it, where the registry row hook-constant-recognition decides
    // that a constant is recognised by its id and the keyword's other answer is recorded. So it
    // is read leniently, a string argument as the keyword it writes and any other shape as none,
    // and it fails no load.
    let keywords: Vec<&str> = attributes
        .0
        .iter()
        .filter_map(|pattern| match pattern {
            kore::Pattern::Application { symbol, arguments }
                if symbol.name == KoreAttribute::Symbol.as_str() =>
            {
                match arguments.as_slice() {
                    [kore::Pattern::String(value)] => value.as_utf8().ok(),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    let parted_constant_keywords = crate::builtin::constant_marks_part(symbol_name, &keywords)
        .then(|| {
            keywords
                .iter()
                .map(|keyword| Name::from(*keyword))
                .collect()
        });
    // Every field is named, so a new declared field of `SymbolAttributes` does not compile here
    // until the internalizer decides it from the declaration (`cell_collection_instance` is not
    // declared: `attach_cell_collections` sets it).
    let mut symbol: SymbolAttributes = SymbolDeclaration {
        symbol_type,
        declared_constructor: attributes.has(KoreAttribute::Constructor),
        anywhere: attributes.has(KoreAttribute::Anywhere),
        // A value production is single-valued, but its irreducible applications are values,
        // rather than stuck computations. `function` alone declares the computed role.
        declared_function: function && !attributes.has(KoreAttribute::ValueProduction),
        binder: attributes.has(KoreAttribute::Binder),
        injective: attributes.has(KoreAttribute::Injective),
        algebraic,
        macro_or_alias: attributes.has(KoreAttribute::Macro)
            || attributes.has(KoreAttribute::Alias),
        has_evaluators: !attributes.has(KoreAttribute::NoEvaluators),
        smt,
        hook: hook.map(Into::into),
        // Both are decided once every sort is known (`attach_collection_metadata`).
        collection: None,
        result_collection: None,
        stated,
        parted_constant_keywords,
    }
    .into();
    // kk:t818-kore-anywhere-apart's scope reads a written `function{}()` as a function, as
    // written, `value-production{}()` beside it or not (a8, 2026-12-03: decision A retired once
    // the frontend writes an anywhere base head's value by `functional{}()` and its functional
    // axiom; docs/compatibility.md, "value-production"). The role reads the pair otherwise
    // (`declared_function` above).
    symbol.written_function = function;
    // Each of the three is read from the declaration alone (its attributes and the stated facts
    // of the written sentences, both in hand), so it is set here, where the attributes are
    // built: no reader of the symbol's value count, at load or after, sees the attributes
    // without it (FUNCALONE; OVLTOP-4c found the overload clean check reading a
    // `functional{}()`-alone symbol's one value before a later mark, taking kk:t397's reading
    // unrecorded).
    //
    // A symbol whose one value rests on `functional{}()` alone states no one value in its
    // attributes, and the step that uses that one value asks kk:t397's reading where it does
    // (`SymbolAttributes::one_value_rests_on_functional_axiom`). Whether a constructor declared
    // `functional{}()` too has its at most one value from that reading or from kk:t400's is
    // `SymbolAttributes::value_count_reading`'s one choice.
    let declared_total = attributes.has(KoreAttribute::Total);
    if attributes.has(KoreAttribute::Functional) {
        symbol.functional_axiom_alone = functional_attribute_alone(&symbol, declared_total);
        symbol.functional_constructor = symbol.declares_constructor();
    }
    // `function{}()` beside `total{}()` states exactly one value at every argument
    // (kk:t465-total-with-function): the fact a contradicted one value's record names
    // (`SymbolAttributes::total_declared_with_function`).
    symbol.total_with_function =
        declared_total && !symbol.is_constructed() && symbol.declaration().declared_function;
    Ok(symbol)
}

fn validate_binder_attribute(
    attributes: &SymbolAttributes,
    argument_sorts: &[Sort],
    sorts: &BTreeMap<Name, SortInfo>,
) -> Result<(), DefinitionError> {
    if !attributes.binder {
        return Ok(());
    }
    if argument_sorts.len() < 2 {
        return Err(DefinitionError::MalformedAttribute(
            "Binder productions must have at least two nonterminals.".into(),
        ));
    }
    let SortNode::Application { name, .. } = argument_sorts[0].node() else {
        return Err(DefinitionError::MalformedAttribute(
            "First child of binder must have a sort with the 'KVAR.KVar' hook attribute.".into(),
        ));
    };
    if sorts
        .get(name)
        .and_then(|info| info.hook.as_deref())
        .and_then(HookName::parse)
        != Some(HookName {
            namespace: "KVAR",
            operation: "KVar",
        })
    {
        return Err(DefinitionError::MalformedAttribute(
            "First child of binder must have a sort with the 'KVAR.KVar' hook attribute.".into(),
        ));
    }
    Ok(())
}

/// What a sort declaration's `element`, `concat`, `unit` and `hook` keys declare of a collection
/// ([`collection_sort`]).
enum DeclaredCollection {
    /// No collection: none of the three keys, or all three at a hook that is no `LIST.List`,
    /// `SET.Set` or `MAP.Map`.
    None,
    /// A collection whose three keys are all written.
    Named(CollectionSort),
    /// A `LIST.List`, `SET.Set` or `MAP.Map` sort whose `element` and `concat` keys are written
    /// and whose `unit` key is not.
    UnitUnnamed(UnitUnnamed),
}

/// A `LIST.List`, `SET.Set` or `MAP.Map` sort declared with its `element` and `concat` keys and
/// no `unit{}()` key, at which no one symbol carries the domain's unit hook
/// ([`BackendDefinition::collection_sorts_without_a_unit`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnresolvedUnit {
    /// The domain's unit hook, as `LIST.unit`.
    pub hook: String,
    /// The symbols whose result sort is the sort and whose hook is `hook`, in the symbols'
    /// order: none, or more than one.
    pub hooked: Vec<Name>,
}

/// A collection sort declared with its `element` and `concat` keys and no `unit` key: its unit
/// is the symbol at the sort hooked with its domain's unit hook ([`resolve_unnamed_units`]).
struct UnitUnnamed {
    kind: crate::builtin::CollectionKind,
    element: Name,
    concat: Name,
}

fn collection_sort(attributes: &kore::Attributes) -> Result<DeclaredCollection, DefinitionError> {
    let element = attributes
        .nullary_symbol(KoreAttribute::Element)?
        .map(str::to_owned);
    let concat = attributes
        .nullary_symbol(KoreAttribute::Concat)?
        .map(str::to_owned);
    let unit = attributes
        .nullary_symbol(KoreAttribute::Unit)?
        .map(str::to_owned);
    let hook = attributes.string(KoreAttribute::Hook)?.map(str::to_owned);
    match (element, concat, unit, hook.as_deref()) {
        (None, None, None, _) => Ok(DeclaredCollection::None),
        (Some(element), Some(concat), Some(unit), Some(hook)) => {
            let symbols = CollectionSymbols {
                unit: unit.into(),
                element: element.into(),
                concat: concat.into(),
            };
            match hook {
                "MAP.Map" => Ok(DeclaredCollection::Named(CollectionSort::Map(symbols))),
                "LIST.List" => Ok(DeclaredCollection::Named(CollectionSort::List(symbols))),
                "SET.Set" => Ok(DeclaredCollection::Named(CollectionSort::Set(symbols))),
                _ => Ok(DeclaredCollection::None),
            }
        }
        // The key unit{}() states no sentence of its own, and the collection's unit is the
        // symbol at the sort hooked with its domain's unit hook, not the symbol the key names
        // (kk:t794-collection-sort-keys [ruling] and its (3)): a text without the key is a
        // valid text that means what it means with it, so it is no load refusal.
        (Some(element), Some(concat), None, Some(hook))
            if let Some(kind) = crate::builtin::CollectionKind::of_sort_hook(hook) =>
        {
            Ok(DeclaredCollection::UnitUnnamed(UnitUnnamed {
                kind,
                element: element.into(),
                concat: concat.into(),
            }))
        }
        _ => Err(DefinitionError::MalformedCollection(
            "collection sorts require unit, element, concat, and a collection hook".into(),
        )),
    }
}

/// Gives each collection sort declared with no `unit{}()` key (`unnamed`, [`collection_sort`])
/// its collection, its unit the one symbol whose result sort is the sort and whose hook is its
/// domain's unit hook: the unit kk:t34-collection-values [ruling.kore] (2) and
/// kk:t405-hook-attribute [ruling.kore] (5) take, by the hook, whatever symbol a key names
/// (kk:t794-collection-sort-keys (3)): the text means what it means with the key written, so
/// the sort is the collection it would be with it. Where no symbol, or more than one, is so
/// hooked, the sort has no one symbol to build its unit with: it loads with no collection, as a
/// valid text is no load refusal, and keeps the hook and the symbols so hooked
/// ([`BackendDefinition::collection_sorts_without_a_unit`]), for a host to answer.
fn resolve_unnamed_units(
    unnamed: BTreeMap<Name, UnitUnnamed>,
    sorts: &mut BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
) {
    for (
        sort,
        UnitUnnamed {
            kind,
            element,
            concat,
        },
    ) in unnamed
    {
        let hook = format!("{}.{}", kind.namespace(), CollectionRole::Unit.name());
        let hooked = symbols
            .iter()
            .filter(|(_, symbol)| {
                symbol.attributes.hook.as_deref() == Some(hook.as_str())
                    && matches!(
                        symbol.result_sort.node(),
                        SortNode::Application { name, .. } if *name == sort
                    )
            })
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        let Some(info) = sorts.get_mut(&sort) else {
            continue;
        };
        match <[Name; 1]>::try_from(hooked) {
            Ok([unit]) => {
                let symbols = CollectionSymbols {
                    unit,
                    element,
                    concat,
                };
                info.collection = Some(match kind {
                    crate::builtin::CollectionKind::List => CollectionSort::List(symbols),
                    crate::builtin::CollectionKind::Set => CollectionSort::Set(symbols),
                    crate::builtin::CollectionKind::Map => CollectionSort::Map(symbols),
                });
            }
            Err(hooked) => {
                // Still a collection sort, and of what its element symbol's argument sorts say
                // (kk:t794-collection-sort-keys (3)): the hooks at it are checked against that
                // shape (`reject_collection_hook_misfits`), though no description is built.
                let arguments = symbols
                    .get(&element)
                    .map(|symbol| symbol.argument_sorts.as_slice());
                info.shape_without_unit = match (kind, arguments) {
                    (crate::builtin::CollectionKind::List, Some([element])) => {
                        Some(crate::builtin::CollectionShape::List(*element))
                    }
                    (crate::builtin::CollectionKind::Set, Some([element])) => {
                        Some(crate::builtin::CollectionShape::Set(*element))
                    }
                    (crate::builtin::CollectionKind::Map, Some([key, value])) => {
                        Some(crate::builtin::CollectionShape::Map {
                            key: *key,
                            value: *value,
                        })
                    }
                    _ => None,
                };
                info.unit_unresolved = Some(UnresolvedUnit { hook, hooked });
            }
        }
    }
}

/// The unit, element and concatenation symbols a sort hooked `RANGEMAP.RangeMap` names in its
/// `unit`, `element` and `concat` attributes, the symbols a range map of the sort is written
/// with; `None` at any other sort, or one that names them not all ([`collection_sort`] has
/// already refused a sort that names only some).
fn range_map_sort(
    attributes: &kore::Attributes,
) -> Result<Option<CollectionSymbols>, DefinitionError> {
    if attributes.string(KoreAttribute::Hook)? != Some("RANGEMAP.RangeMap") {
        return Ok(None);
    }
    let symbol = |attribute| {
        attributes
            .nullary_symbol(attribute)
            .map(|name| name.map(Name::from))
    };
    Ok(
        match (
            symbol(KoreAttribute::Unit)?,
            symbol(KoreAttribute::Element)?,
            symbol(KoreAttribute::Concat)?,
        ) {
            (Some(unit), Some(element), Some(concat)) => Some(CollectionSymbols {
                unit,
                element,
                concat,
            }),
            _ => None,
        },
    )
}

/// `collection` with each role's symbol replaced by the symbol that plays it at `sort`. The keys
/// `unit`, `element` and `concat` state no sentence of their own, and a collection's unit,
/// element and concatenation are the symbols at the sort hooked with the role's hook
/// (kk:t794-collection-sort-keys; kk:t34-collection-values [ruling.kore] (2)). So a named symbol
/// that carries a hook plays its role (`reject_collection_role_misfits` refuses another hook
/// than the role's own); where it carries none, the one symbol whose result sort is `sort` and
/// whose hook is the role's own plays it. Where there is no such symbol, or more than one, the
/// named symbol is kept, carrying no hook: it plays no role, and the sort has no symbol to write
/// that role's values with ([`BackendDefinition::unwritten_collection_roles`]).
fn played_roles(
    collection: &CollectionSort,
    sort: &Name,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
) -> CollectionSort {
    let (kind, names) = match collection {
        CollectionSort::List(names) => (crate::builtin::CollectionKind::List, names),
        CollectionSort::Set(names) => (crate::builtin::CollectionKind::Set, names),
        CollectionSort::Map(names) => (crate::builtin::CollectionKind::Map, names),
    };
    let played = |named: &Name, role: CollectionRole| -> Name {
        if symbols
            .get(named)
            .is_none_or(|symbol| symbol.attributes.hook.is_some())
        {
            return named.clone();
        }
        let own = format!("{}.{}", kind.namespace(), role.name());
        let mut hooked = symbols.iter().filter(|(_, symbol)| {
            symbol.attributes.hook.as_deref() == Some(own.as_str())
                && matches!(
                    symbol.result_sort.node(),
                    SortNode::Application { name, .. } if name == sort
                )
        });
        match (hooked.next(), hooked.next()) {
            (Some((name, _)), None) => name.clone(),
            _ => named.clone(),
        }
    };
    let names = CollectionSymbols {
        unit: played(&names.unit, CollectionRole::Unit),
        element: played(&names.element, CollectionRole::Element),
        concat: played(&names.concat, CollectionRole::Concat),
    };
    match collection {
        CollectionSort::List(_) => CollectionSort::List(names),
        CollectionSort::Set(_) => CollectionSort::Set(names),
        CollectionSort::Map(_) => CollectionSort::Map(names),
    }
}

/// Builds each collection sort's description from its declaration, the one place a collection's
/// shape is constructed, and gives it to the sort's unit, element and concatenation symbols
/// (`collection`) and to every hooked symbol whose result sort is that sort
/// (`result_collection`): a value of the sort is built from its own symbols, whatever computes it.
/// The sort keeps its description (`SortInfo::collection_description`) whether or not any symbol
/// plays a role.
fn attach_collection_metadata(
    definition: &kore::Definition,
    sorts: &mut BTreeMap<Name, SortInfo>,
    symbols: &mut BTreeMap<Name, Arc<Symbol>>,
) -> Result<(), DefinitionError> {
    let mut metadata = BTreeMap::new();
    let mut by_sort = BTreeMap::new();
    for (sort_name, info) in sorts.iter() {
        let Some(collection) = &info.collection else {
            continue;
        };
        // The three attributes name one symbol each, fixing one collection sort; collection
        // terms carry that sort without arguments.
        if !info.parameters.is_empty() {
            return Err(DefinitionError::MalformedCollection(format!(
                "collection sort {sort_name} must have no sort parameters"
            )));
        }
        let collection = &played_roles(collection, sort_name, symbols);
        let (names, collection) = match collection {
            CollectionSort::Map(names) => {
                let element = symbols.get(&names.element).ok_or_else(|| {
                    DefinitionError::MalformedCollection(format!(
                        "missing map element symbol {}",
                        names.element
                    ))
                })?;
                let [key_sort, value_sort] = element.argument_sorts.as_slice() else {
                    return Err(DefinitionError::MalformedCollection(format!(
                        "map element symbol {} must take key and value sorts",
                        names.element
                    )));
                };
                closed_element_sort(&names.element, key_sort)?;
                closed_element_sort(&names.element, value_sort)?;
                let definition = Arc::new(MapDefinition {
                    symbols: names.clone(),
                    key_sort: *key_sort,
                    value_sort: *value_sort,
                    map_sort: sort_name.clone(),
                    map_kind: SetSortKind::of(
                        definition,
                        sort_name,
                        "MAP.Map",
                        element.attributes.stated_facts().one_value_at(&[]),
                    ),
                });
                (names, CollectionMetadata::Map(definition))
            }
            CollectionSort::List(names) | CollectionSort::Set(names) => {
                let element = symbols.get(&names.element).ok_or_else(|| {
                    DefinitionError::MalformedCollection(format!(
                        "missing collection element symbol {}",
                        names.element
                    ))
                })?;
                let [element_sort] = element.argument_sorts.as_slice() else {
                    return Err(DefinitionError::MalformedCollection(format!(
                        "collection element symbol {} must take one sort",
                        names.element
                    )));
                };
                closed_element_sort(&names.element, element_sort)?;
                // A list's kind is told by the test a set's is: a List cell collection's sort
                // and a text's own `LIST.List` sort whose element is not at `KItem` come out
                // `Other` (kk:t207-hook-result-sort (6), (7)).
                let hook = match collection {
                    CollectionSort::Set(_) => "SET.Set",
                    CollectionSort::List(_) | CollectionSort::Map(_) => "LIST.List",
                };
                let set_kind = SetSortKind::of(
                    definition,
                    sort_name,
                    hook,
                    element.attributes.stated_facts().one_value_at(&[]),
                );
                let definition = Arc::new(ListDefinition {
                    symbols: names.clone(),
                    element_sort: *element_sort,
                    list_sort: sort_name.clone(),
                    set_kind,
                });
                let collection = match collection {
                    CollectionSort::List(_) => CollectionMetadata::List(definition),
                    CollectionSort::Set(_) => CollectionMetadata::Set(definition),
                    CollectionSort::Map(_) => unreachable!(),
                };
                (names, collection)
            }
        };
        by_sort.insert(sort_name.clone(), collection.clone());
        for name in [&names.unit, &names.element, &names.concat] {
            if metadata.insert(name.clone(), collection.clone()).is_some() {
                return Err(DefinitionError::MalformedCollection(format!(
                    "symbol {name} belongs to multiple collections"
                )));
            }
        }
    }
    for (name, collection) in metadata {
        let symbol = symbols.get_mut(&name).ok_or_else(|| {
            DefinitionError::MalformedCollection(format!("missing collection symbol {name}"))
        })?;
        // A sort's `unit`, `element` and `concat` keys state no sentence of their own: a symbol
        // plays a role, and its applications are built as values of the collection, only by its
        // own hook (kk:t794-collection-sort-keys; kk:t34-collection-values [ruling.kore] (2)
        // takes the unit, element and concatenation as the symbols hooked with the role's
        // hook). An unhooked symbol a key names is a plain symbol of its own declaration. A
        // hook that is not the role's own is refused (`reject_collection_role_misfits`).
        if symbol.attributes.hook.is_some() {
            Arc::make_mut(symbol).attributes.collection = Some(collection);
        }
    }
    for symbol in symbols.values_mut() {
        let SortNode::Application { name, .. } = symbol.result_sort.node() else {
            continue;
        };
        if symbol.attributes.hook.is_some()
            && let Some(collection) = by_sort.get(name)
        {
            Arc::make_mut(symbol).attributes.result_collection = Some(collection.clone());
        }
    }
    for (sort_name, collection) in by_sort {
        if let Some(info) = sorts.get_mut(&sort_name) {
            info.collection_description = Some(collection);
        }
    }
    Ok(())
}

/// Marks each `SET.Set`, `MAP.Map` or `LIST.List` collection sort whose parts pass
/// kk:t405-hook-attribute [ruling.kore] (5)'s reader test of a cell collection
/// (`query::cell_collection_parts`, which reads a `LIST.List` sort's parts as a `SET.Set`
/// sort's) with its [`CellCollection`], and its instance sort with the collection's sort where
/// that sort is the instance of no other cell collection. Runs after `attach_collection_metadata`,
/// whose description of the sort it reuses. At a `MAP.Map` collection the key is read from the
/// definition's key equation where exactly one function has one
/// (`query::cell_collection_key_equations`, [`KeyProjection`]).
fn attach_cell_collections(
    definition: &kore::Definition,
    sorts: &mut BTreeMap<Name, SortInfo>,
    symbols: &mut BTreeMap<Name, Arc<Symbol>>,
) {
    let mut marked = Vec::new();
    for (sort_name, info) in sorts.iter() {
        let (Some(keyed), true) = (&info.collection, info.parameters.is_empty()) else {
            continue;
        };
        let Some(parts) = k_rust_kore::kore::query::cell_collection_parts(definition, sort_name)
        else {
            continue;
        };
        if !parts.passes() {
            continue;
        }
        // The collection's element is the symbol that plays the role, by its hook, not the one
        // the key names (kk:t794-collection-sort-keys; [`played_roles`]); only a symbol that
        // plays a role carries the collection's description. Where none plays it, no cell is an
        // instance of the collection.
        let played = played_roles(keyed, sort_name, symbols);
        let (CollectionSort::Set(played)
        | CollectionSort::Map(played)
        | CollectionSort::List(played)) = &played;
        let Some(collection) = symbols
            .get(&played.element)
            .and_then(|element| element.attributes.collection.clone())
        else {
            continue;
        };
        let instance = match &collection {
            CollectionMetadata::Set(set) => set.element_sort,
            CollectionMetadata::Map(map) => map.value_sort,
            CollectionMetadata::List(list) => list.element_sort,
        };
        let key_equations =
            k_rust_kore::kore::query::cell_collection_key_equations(definition, &parts)
                .iter()
                .map(|equation| KeyProjection {
                    function: Name::from(equation.function),
                    cell: Name::from(equation.cell),
                    position: equation.position,
                })
                .collect();
        marked.push((
            sort_name.clone(),
            CellCollection {
                instance,
                collection,
                key_equations,
            },
        ));
    }
    let instance_sorts = marked
        .iter()
        .map(|(_, cell_collection)| cell_collection.instance)
        .collect::<BTreeSet<Sort>>();
    let mut instances: BTreeMap<Name, Vec<Name>> = BTreeMap::new();
    for (sort_name, cell_collection) in &marked {
        if let SortNode::Application { name, arguments } = cell_collection.instance.node()
            && arguments.is_empty()
        {
            instances
                .entry(name.clone())
                .or_default()
                .push(sort_name.clone());
        }
    }
    for (sort_name, cell_collection) in marked {
        if let Some(info) = sorts.get_mut(&sort_name) {
            info.cell_collection = Some(cell_collection);
        }
    }
    for (instance, collections) in instances {
        if let ([collection], Some(info)) = (collections.as_slice(), sorts.get_mut(&instance)) {
            info.instance_of = Some(collection.clone());
        }
    }
    // Before any term is built from these symbols: a kept injection of an instance is not
    // constructor-like (`SymbolAttributes::cell_collection_instance`).
    for symbol in symbols.values_mut() {
        if instance_sorts.contains(&symbol.result_sort) {
            Arc::make_mut(symbol).attributes.cell_collection_instance = true;
        }
    }
}

/// Marks the constructor of K's `Array` ([`crate::term::SymbolAttributes::array_constructor`]).
/// kk:t764-array-sort rules about the arrays of the sort K's `ARRAY` module declares, which no
/// hook identifies: arr sits over the `LIST` and `INT` hooks and the sort `Array` carries none.
/// So the sort is read by its declared name, `SortArray{}` (the entry's `[rules]`), and arr by
/// its declaration (domains.md:166): a symbol carrying `constructor{}()` and no hook, with no
/// sort variable, of result `SortArray{}` and arguments a sort hooked `LIST.List`, a sort hooked
/// `INT.Int` and `SortKItem{}`. Both are required: a structural twin under another sort name
/// keeps its constructor's no confusion at every pair, and a sort merely named `SortArray{}`
/// without that constructor is no array of the entry's. No symbol's name is read. Runs before
/// any term is built from these symbols.
fn attach_array_constructor(
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &mut BTreeMap<Name, Arc<Symbol>>,
) {
    let hooked = |sort: &Sort, hook: &str| {
        let SortNode::Application { name, arguments } = sort.node() else {
            return false;
        };
        arguments.is_empty()
            && sorts
                .get(name)
                .is_some_and(|info| info.hook.as_deref() == Some(hook))
    };
    for symbol in symbols.values_mut() {
        let attributes = &symbol.attributes;
        let array = attributes.declares_constructor()
            && attributes.hook.is_none()
            && symbol.sort_variables.is_empty()
            && symbol.result_sort == Sort::simple("SortArray")
            && matches!(
                symbol.argument_sorts.as_slice(),
                [list, int, item] if hooked(list, "LIST.List")
                    && hooked(int, "INT.Int")
                    && *item == Sort::simple("SortKItem")
            );
        if array {
            Arc::make_mut(symbol).attributes.array_constructor = true;
        }
    }
}

/// Rejects an element, key or value sort with a sort variable: the collection sort has no sort
/// parameters, so nothing would instantiate the variable, and a collection's elements need one
/// sort that every element of the collection is compared and converted at. A closed sort, however
/// built (`SortInt{}`, `SortMInt{Sort64{}}`), is such a sort.
fn closed_element_sort(element: &Name, sort: &Sort) -> Result<(), DefinitionError> {
    if sort.has_variable() {
        return Err(DefinitionError::MalformedCollection(format!(
            "collection element symbol {element} takes a sort with a sort variable"
        )));
    }
    Ok(())
}

/// Rejects a collection sort whose unit, element or concat attribute names a symbol without that
/// role's signature (`builtin::collection_role_misfit`): every application of the symbol is
/// built as a value of the collection sort, so a declaration that gives it another sort,
/// other arguments or another hook gives a role application two sorts. Runs after
/// `attach_collection_metadata`, whose refusals come first, and decides the collection sorts in
/// name order and each one's unit, element and concat in that order. Reported where the symbol
/// is declared.
fn reject_collection_role_misfits(
    ordered: &[&kore::Module],
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
) -> Result<(), DefinitionError> {
    use crate::builtin::{CollectionKind, RoleDeclaration};
    for (sort_name, info) in sorts {
        let (kind, names) = match &info.collection {
            Some(CollectionSort::List(names)) => (CollectionKind::List, names),
            Some(CollectionSort::Set(names)) => (CollectionKind::Set, names),
            Some(CollectionSort::Map(names)) => (CollectionKind::Map, names),
            None => continue,
        };
        let collection = Sort::simple(sort_name.clone());
        for role in CollectionRole::ALL {
            let name = match role {
                CollectionRole::Unit => &names.unit,
                CollectionRole::Element => &names.element,
                CollectionRole::Concat => &names.concat,
            };
            // `attach_collection_metadata` has refused a collection whose symbol is missing.
            let Some(symbol) = symbols.get(name) else {
                continue;
            };
            let declaration = RoleDeclaration {
                sort_parameters: symbol.sort_variables.len(),
                argument_sorts: &symbol.argument_sorts,
                result_sort: &symbol.result_sort,
                hook: symbol.attributes.hook.as_deref(),
            };
            if let Some(reason) = crate::builtin::collection_role_misfit(
                kind,
                role,
                &collection,
                &declaration,
                crate::builtin::render_sort,
            ) {
                return Err(DefinitionError::CollectionRoleMisfit {
                    sort: sort_name.to_string(),
                    role: role.to_string(),
                    symbol: name.to_string(),
                    position: declared_position(ordered, name)?,
                    reason,
                });
            }
        }
    }
    Ok(())
}

/// The written position of the declaration of the symbol `name` in `ordered`, if it has one.
fn declared_position(
    ordered: &[&kore::Module],
    name: &Name,
) -> Result<Option<String>, DefinitionError> {
    for module in ordered {
        for sentence in &module.sentences {
            if let kore::Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } = sentence
                && symbol.name.as_str() == name.as_ref()
            {
                return written_position(attributes);
            }
        }
    }
    Ok(None)
}

/// Rejects a symbol hooked to a collection hook under whose declaration the hook gives no value
/// of the symbol's result sort (`builtin::collection_hook_misfit`): the declaration has no model
/// in which the hook computes the symbol. Reported where the symbol is declared.
///
/// Which sorts are collections, and of what, is each sort's own description
/// (`SortInfo::collection_description`), not read off the symbols that play its roles: whether a
/// symbol plays a role decides how the collection's values are written
/// (kk:t794-collection-sort-keys), not whether the sort is a collection sort.
fn reject_collection_hook_misfits(
    ordered: &[&kore::Module],
    sorts: &BTreeMap<Name, SortInfo>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    sort_graph: &SortGraph,
) -> Result<(), DefinitionError> {
    // A collection sort declared with no unit key and no one unit-hooked symbol has no
    // description, but is a collection sort of the shape its element symbol gives
    // (`SortInfo::shape_without_unit`).
    let collection = |sort: &Sort| match sort.node() {
        SortNode::Application { name, arguments } if arguments.is_empty() => {
            sorts.get(name).and_then(|info| {
                info.collection_description
                    .as_ref()
                    .map(crate::builtin::CollectionShape::of_metadata)
                    .or_else(|| info.shape_without_unit.clone())
            })
        }
        SortNode::Application { .. } | SortNode::Variable(_) => None,
    };
    let facts = crate::builtin::LoadedSorts {
        collection,
        sorts: sort_graph,
    };
    for module in ordered {
        for sentence in &module.sentences {
            let kore::Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } = sentence
            else {
                continue;
            };
            let Some(declared) = symbols.get(symbol.name.as_str()) else {
                continue;
            };
            let Some(hook) = declared.attributes.hook.as_deref() else {
                continue;
            };
            if let Some(reason) = crate::builtin::collection_hook_misfit(
                hook,
                &declared.argument_sorts,
                &declared.result_sort,
                &facts,
            ) {
                return Err(DefinitionError::CollectionHookMisfit {
                    symbol: symbol.name.clone(),
                    position: written_position(attributes)?,
                    reason,
                });
            }
        }
    }
    Ok(())
}

/// A declaration's written position, `path:line:column`, from its KORE `Source` and `Location`
/// attributes; `None` when it carries neither.
fn written_position(attributes: &kore::Attributes) -> Result<Option<String>, DefinitionError> {
    let origin = crate::rule::RuleOrigin {
        source: attributes.string(KoreAttribute::Source)?.map(str::to_owned),
        location: attributes
            .string(KoreAttribute::Location)?
            .map(str::to_owned),
        sentence: None,
    };
    Ok(origin.written_position())
}

/// The symbols kk:t401-inj-ctor-distinct's convention ([ruling] (1), settled) holds of, each
/// with the source sorts `S'` at which it does, by the scope test of its [ruling.kore] (4),
/// read from the written text alone:
/// - the symbol is declared by a symbol sentence, not a hooked-symbol sentence, with no sort
///   variable, and its result sort `S` is not `SortK`;
/// - its attributes as written hold none of `function{}()`, `sortInjection{}()`,
///   `anywhere{}()`, `macro{}()`, `macro-rec{}()`, `alias{}()`, `alias-rec{}()`, `idem{}()` and
///   `unit{}()` (a written law under no such key is not read: [ruling.kore] (7));
/// - no axiom or claim of the theory carries `symbol-overload{}()` with the symbol applied to
///   no argument among its arguments (the attribute's arguments and nothing else of the
///   sentence);
/// - `S'` is strictly below `S` in `sort_graph`, the closure of the written subsort axioms
///   (`build_sort_graph`), and `S` is not below or equal to `S'`.
///
/// `assoc` and `comm` are no exclusion ([ruling.kore] (5)), and neither is the kind of the
/// production: a symbol written with `constructor{}()`, a list's cons and terminator, and a
/// symbol with no attribute are all in scope. A symbol in scope with no such `S'` is left out.
fn t401_scope(
    ordered: &[&kore::Module],
    left_out: &BTreeSet<(Name, usize)>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    sort_graph: &SortGraph,
) -> BTreeMap<Name, BTreeSet<Sort>> {
    t401_scope_excluding(ordered, left_out, symbols, sort_graph, &T401_EXCLUDED)
}

/// The attributes kk:t401-inj-ctor-distinct's scope test excludes ([ruling.kore] (4)).
const T401_EXCLUDED: [KoreAttribute; 9] = [
    KoreAttribute::Function,
    KoreAttribute::SortInjection,
    KoreAttribute::Anywhere,
    KoreAttribute::Macro,
    KoreAttribute::MacroRec,
    KoreAttribute::Alias,
    KoreAttribute::AliasRec,
    KoreAttribute::Idem,
    KoreAttribute::Unit,
];

/// [`t401_scope`]'s test with the attributes `excluded` in place of [`T401_EXCLUDED`].
///
/// Nothing where the text declares several `sortInjection{}()` symbols
/// (`SortGraph::several_sort_injections`): which of them kk:t401-inj-ctor-distinct's convention
/// is about is unstated, with no reading (kk:t841-several-sort-injections [ruling] (4)), so the
/// convention adds no sentence there and holds no symbol apart from any injection. Every reader
/// of the scope only parts terms by it, so an empty scope parts nothing and withholds where it
/// would have parted.
fn t401_scope_excluding(
    ordered: &[&kore::Module],
    left_out: &BTreeSet<(Name, usize)>,
    symbols: &BTreeMap<Name, Arc<Symbol>>,
    sort_graph: &SortGraph,
    excluded: &[KoreAttribute],
) -> BTreeMap<Name, BTreeSet<Sort>> {
    if sort_graph.several_sort_injections() {
        return BTreeMap::new();
    }
    let mut overloaded = BTreeSet::new();
    for module in ordered {
        for (index, sentence) in module.sentences.iter().enumerate() {
            let (kore::Sentence::Axiom { attributes, .. }
            | kore::Sentence::Claim { attributes, .. }) = sentence
            else {
                continue;
            };
            if left_out.contains(&(Name::from(module.name.as_str()), index)) {
                continue;
            }
            for argument in attributes
                .arguments(KoreAttribute::SymbolOverload)
                .unwrap_or_default()
            {
                if let kore::Pattern::Application { symbol, arguments } = argument
                    && arguments.is_empty()
                {
                    overloaded.insert(symbol.name.as_str());
                }
            }
        }
    }
    let below = sort_graph
        .closures()
        .map(|(sort, below)| (sort.sort(), below))
        .collect::<BTreeMap<_, _>>();
    let mut scope = BTreeMap::new();
    for module in ordered {
        for sentence in &module.sentences {
            let kore::Sentence::SymbolDeclaration {
                hooked: false,
                symbol,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if !symbol.sort_parameters.is_empty()
                || excluded.iter().any(|key| attributes.has(*key))
                || overloaded.contains(symbol.name.as_str())
            {
                continue;
            }
            let Some(declared) = symbols.get(symbol.name.as_str()) else {
                continue;
            };
            let result = &declared.result_sort;
            if result.is_builtin(BuiltinSort::K) {
                continue;
            }
            let Some(lower) = below.get(result) else {
                continue;
            };
            let sources = lower
                .iter()
                .map(ClosedSort::sort)
                .filter(|lower| {
                    *lower != result && sort_graph.check_subsort(result, lower) == Ok(false)
                })
                .cloned()
                .collect::<BTreeSet<_>>();
            if !sources.is_empty() {
                scope.insert(Name::from(symbol.name.as_str()), sources);
            }
        }
    }
    scope
}

/// The symbols kk:t400-ctor-functional's reader's test selects ([ruling.kore] (3)), read from the
/// written text alone: those declared by a symbol sentence, not a hooked-symbol sentence (nor an
/// alias sentence, which declares no symbol), with a result sort other than `SortK`, whose
/// attributes as written hold none of `function{}()`, `sortInjection{}()`, `anywhere{}()`,
/// `macro{}()`, `macro-rec{}()`, `alias{}()` and `alias-rec{}()`. The test reads no
/// `constructor{}()`, no `assoc`, `comm`, `idem` or `unit`, no sort parameter, and no written
/// one-value sentence: under `at-least-one` such a sentence states its at-least part alone
/// ([ruling.kore] (1), (4)), so it does not take the symbol out of the reading's reach. Each is
/// paired with whether its sentence writes `functional{}()` (`SymbolAttributes::t400_functional`).
fn t400_scope(
    ordered: &[&kore::Module],
    symbols: &BTreeMap<Name, Arc<Symbol>>,
) -> Vec<(Name, bool)> {
    const EXCLUDED: [KoreAttribute; 7] = [
        KoreAttribute::Function,
        KoreAttribute::SortInjection,
        KoreAttribute::Anywhere,
        KoreAttribute::Macro,
        KoreAttribute::MacroRec,
        KoreAttribute::Alias,
        KoreAttribute::AliasRec,
    ];
    let mut scope = Vec::new();
    for module in ordered {
        for sentence in &module.sentences {
            let kore::Sentence::SymbolDeclaration {
                hooked: false,
                symbol,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if EXCLUDED.into_iter().any(|key| attributes.has(key)) {
                continue;
            }
            let Some(declared) = symbols.get(symbol.name.as_str()) else {
                continue;
            };
            if declared.result_sort.is_builtin(BuiltinSort::K) {
                continue;
            }
            scope.push((
                Name::from(symbol.name.as_str()),
                attributes.has(KoreAttribute::Functional),
            ));
        }
    }
    scope
}

/// The number of symbol sentences, hooked or not, of `ordered` whose attributes as written carry
/// `sortInjection{}()`. Each names its own symbol (names are unique in a definition), so this is
/// the number of symbols the text declares with the attribute; above one, which of them K's
/// account of subsorts is about is unstated (`SortGraph::several_sort_injections`).
fn sort_injection_declarations(ordered: &[&kore::Module]) -> usize {
    ordered
        .iter()
        .flat_map(|module| &module.sentences)
        .filter(|sentence| {
            matches!(
                sentence,
                kore::Sentence::SymbolDeclaration { attributes, .. }
                    if attributes.has(KoreAttribute::SortInjection)
            )
        })
        .count()
}

fn build_sort_graph(
    sorts: &BTreeMap<Name, SortInfo>,
    pairs: Vec<(ClosedSort, ClosedSort)>,
) -> SortGraph {
    let _span = measure::algorithm_span(Algorithm::BackendDefinitionClosure);
    let names = sorts
        .iter()
        .filter(|(_, info)| info.parameters.is_empty())
        .map(|(name, _)| ClosedSort::simple(name.clone()))
        .chain(
            pairs
                .iter()
                .flat_map(|(sub, sup)| [sub.clone(), sup.clone()]),
        )
        .collect::<BTreeSet<_>>();
    let mut closure = names
        .iter()
        .cloned()
        .map(|name| (name.clone(), BTreeSet::from([name])))
        .collect::<BTreeMap<_, _>>();
    for (sub, sup) in &pairs {
        closure.entry(sup.clone()).or_default().insert(sub.clone());
    }
    // Invariant: `closure` only grows, bounded by |S|^2 pairs; exit when a round adds nothing.
    loop {
        let previous = closure.clone();
        for subsorts in closure.values_mut() {
            let descendants = subsorts
                .iter()
                .filter_map(|sort| previous.get(sort))
                .flatten()
                .cloned()
                .collect::<Vec<_>>();
            subsorts.extend(descendants);
        }
        if closure == previous {
            break;
        }
    }
    let graph = SortGraph::from_closure(sorts.keys().cloned(), closure).with_builtin_readings(
        [
            (BuiltinSort::Int, DomainKind::Int),
            (BuiltinSort::Bool, DomainKind::Bool),
            (BuiltinSort::String, DomainKind::String),
            (BuiltinSort::Bytes, DomainKind::Bytes),
            (BuiltinSort::Float, DomainKind::Float),
        ]
        .into_iter()
        .map(|(builtin, kind)| (Sort::builtin(builtin), kind))
        .filter(|(sort, kind)| domain_kind_in(sorts, sort) == Some(*kind)),
    );
    #[cfg(debug_assertions)]
    for (sub, sup) in &pairs {
        debug_assert_eq!(
            graph.check_subsort(sub.sort(), sup.sort()),
            Ok(true),
            "the subsort order misses a declared subsort axiom: {:?} <= {:?}",
            sub.sort(),
            sup.sort()
        );
    }
    graph
}

fn subsort_attribute(
    pattern: &kore::Pattern,
    attributes: &kore::Attributes,
    sorts: &BTreeMap<Name, SortInfo>,
) -> Result<Option<(ClosedSort, ClosedSort)>, DefinitionError> {
    let Some((symbol, arguments)) = attributes.application(KoreAttribute::Subsort) else {
        return Ok(None);
    };
    if !arguments.is_empty() || symbol.sort_parameters.len() != 2 {
        return Err(DefinitionError::MalformedAttribute(
            "subsort must have two sort parameters and no arguments".into(),
        ));
    }
    let known = BTreeSet::new();
    let sub = internalize_sort(&symbol.sort_parameters[0], sorts, &known)?;
    let sup = internalize_sort(&symbol.sort_parameters[1], sorts, &known)?;
    let kore::Pattern::Exists { variable, body, .. } = pattern else {
        return Err(DefinitionError::MalformedAttribute(
            "subsort attribute must annotate the generated existential axiom".into(),
        ));
    };
    let kore::Pattern::Equals { left, right, .. } = body.as_ref() else {
        return Err(DefinitionError::MalformedAttribute(
            "subsort existential must contain an equality".into(),
        ));
    };
    let kore::Pattern::Variable(left_variable) = left.as_ref() else {
        return Err(DefinitionError::MalformedAttribute(
            "subsort equality must bind its existential variable".into(),
        ));
    };
    let kore::Pattern::Application {
        symbol: injection,
        arguments,
    } = right.as_ref()
    else {
        return Err(DefinitionError::MalformedAttribute(
            "subsort equality must contain an injection".into(),
        ));
    };
    if left_variable != variable.as_ref()
        || !injection.is(WellKnownSymbol::Inj)
        || injection.sort_parameters.as_slice()
            != [
                symbol.sort_parameters[0].clone(),
                symbol.sort_parameters[1].clone(),
            ]
        || !matches!(arguments.as_slice(), [kore::Pattern::Variable(inner)] if inner.sort == symbol.sort_parameters[0])
        || variable.sort != symbol.sort_parameters[1]
    {
        return Err(DefinitionError::MalformedAttribute(
            "subsort axiom does not agree with its sub- and supersort parameters".into(),
        ));
    }
    let closed = |sort| {
        ClosedSort::new(sort).map_err(|_| {
            DefinitionError::MalformedAttribute("subsort arguments must be concrete sorts".into())
        })
    };
    Ok(Some((closed(sub)?, closed(sup)?)))
}

fn overload_attribute(
    attributes: &kore::Attributes,
) -> Result<Option<(Name, Name)>, DefinitionError> {
    overload_pair(attributes)
        .map_err(|()| DefinitionError::MalformedAttribute(MALFORMED_OVERLOAD.into()))
}

/// Whether an axiom carrying the overload attribute `(greater, lesser)` writes the overload
/// equation itself, as kompile writes it (texts/t197-overload-ctor/kore.txt:90): with no premise,
/// `greater(p1, ..., pn) = inj{L,G}(lesser(x1, ..., xn))` (or `= lesser(x1, ..., xn)`), each `pi`
/// a variable or an injection of one, each `xi` a variable. Where it does, the step between the
/// two productions' terms is a written sentence, holding at every valuation, and asks no reading
/// of K's text; where only the attribute names the pair (kk:t407-overload-uncovered [ruling.kore]
/// (2): the members are named by the attribute whatever its axiom's pattern), what relates the
/// two productions' terms is kk:t197-overload-ctor's reading of K's text (k-rust-a8's ruling Q35
/// of 2026-12-04).
fn written_overload_equation(pattern: &kore::Pattern, (greater, lesser): &(Name, Name)) -> bool {
    fn variable_or_injected_variable(pattern: &kore::Pattern) -> bool {
        match pattern {
            kore::Pattern::Variable(_) => true,
            kore::Pattern::Application { symbol, arguments } => {
                symbol.name.as_str() == "inj"
                    && matches!(arguments.as_slice(), [kore::Pattern::Variable(_)])
            }
            _ => false,
        }
    }
    let kore::Pattern::Equals { left, right, .. } = pattern else {
        return false;
    };
    let kore::Pattern::Application {
        symbol: left_symbol,
        arguments: left_arguments,
    } = left.as_ref()
    else {
        return false;
    };
    let right = match right.as_ref() {
        kore::Pattern::Application { symbol, arguments } if symbol.name.as_str() == "inj" => {
            match arguments.as_slice() {
                [inner] => inner,
                _ => return false,
            }
        }
        other => other,
    };
    let kore::Pattern::Application {
        symbol: right_symbol,
        arguments: right_arguments,
    } = right
    else {
        return false;
    };
    left_symbol.name.as_str() == &**greater
        && right_symbol.name.as_str() == &**lesser
        && left_arguments.len() == right_arguments.len()
        && left_arguments.iter().all(variable_or_injected_variable)
        && right_arguments
            .iter()
            .all(|argument| matches!(argument, kore::Pattern::Variable(_)))
}

fn reject_duplicates(parameters: &[String]) -> Result<(), DefinitionError> {
    let mut seen = BTreeSet::new();
    for parameter in parameters {
        if !seen.insert(parameter) {
            return Err(DefinitionError::DuplicateParameter(parameter.clone()));
        }
    }
    Ok(())
}

fn reject_name_duplicates(parameters: &[Name]) -> Result<(), DefinitionError> {
    let mut seen = BTreeSet::new();
    for parameter in parameters {
        if !seen.insert(parameter) {
            return Err(DefinitionError::DuplicateParameter(parameter.to_string()));
        }
    }
    Ok(())
}

/// Whether `predicate` has a term in predicate position (`Predicate::Term`), at any depth of its
/// connectives: the internalized form of a term pattern inside a non-term left-hand side.
fn has_term_component(predicate: &Predicate) -> bool {
    match predicate {
        Predicate::Term(_) => true,
        Predicate::True
        | Predicate::False
        | Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => false,
        Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            has_term_component(inner)
        }
        Predicate::And(inner) | Predicate::Or(inner) => inner.iter().any(has_term_component),
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            has_term_component(left) || has_term_component(right)
        }
    }
}

#[cfg(test)]
mod tests {
    use indoc::indoc;
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use crate::term::TermKind;

    use super::*;

    /// A small definition whose `Source`/`Location` origins are well formed.
    const DIGESTED: &str = r#"[org'Stop'kframework'Stop'attributes'Stop'Source{}("whole.k")]
        module MAIN
            sort SortS{} []
            symbol a{}() : SortS{} [constructor{}()]
            symbol b{}() : SortS{} [constructor{}()]
            symbol c{}() : SortS{} [constructor{}()]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                \and{SortS{}}(b{}(), \top{SortS{}}())
            ) [label{}("a-to-b"), UNIQUE'Unds'ID{}("one"),
                org'Stop'kframework'Stop'attributes'Stop'Source{}("main.k"),
                org'Stop'kframework'Stop'attributes'Stop'Location{}("(1,1,1,9)")]
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(a{}(), \top{SortS{}}()),
                \and{SortS{}}(c{}(), \top{SortS{}}())
            ) [UNIQUE'Unds'ID{}("two")]
        endmodule [org'Stop'kframework'Stop'attributes'Stop'Location{}("(1,1,20,9)")]"#;

    fn digested() -> kore::Definition {
        parse_definition(DIGESTED).unwrap()
    }

    /// The attribute list of sentence `index` of the main module.
    fn sentence_attributes(
        definition: &mut kore::Definition,
        index: usize,
    ) -> &mut kore::Attributes {
        match &mut definition.modules[0].sentences[index] {
            kore::Sentence::Axiom { attributes, .. } => attributes,
            _ => panic!("sentence {index} is not an axiom"),
        }
    }

    fn application(name: &str, arguments: Vec<kore::Pattern>) -> kore::Pattern {
        kore::Pattern::Application {
            symbol: kore::Symbol {
                name: name.to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments,
        }
    }

    /// The symbols `equation_left_heads` marks in the axiom pattern `source`.
    fn left_heads(source: &str) -> BTreeSet<Name> {
        let mut heads = BTreeSet::new();
        equation_left_heads(
            &parse_pattern(source).expect("the axiom parses"),
            &mut heads,
        );
        heads
    }

    /// The left-side test reads through the axiom's top-level `\forall` prefix (ruling a8,
    /// 2026-11-29): an axiom holds at every valuation of its free variables, so
    /// `∀X0. k(X0) = c` states what `k(X0) = c` states and marks `k`, under one binder or two,
    /// and so does the prefix above a requires clause. A `\forall` below `\or` or `\not` is no
    /// part of that prefix, and its equation marks nothing.
    #[test]
    fn the_left_side_test_reads_through_a_top_level_forall_only() {
        let equals = r"\equals{SortS{}, R}(k{}(X0:SortNat{}), c{}())";
        let forall = format!(r"\forall{{R}}(X0:SortNat{{}}, {equals})");
        let k = BTreeSet::from([Name::from("k")]);
        assert_eq!(left_heads(equals), k);
        assert_eq!(left_heads(&forall), k);
        assert_eq!(
            left_heads(&format!(r"\forall{{R}}(X1:SortNat{{}}, {forall})")),
            k
        );
        assert_eq!(
            left_heads(&format!(
                r"\forall{{R}}(X0:SortNat{{}}, \implies{{R}}(\top{{R}}(), {equals}))"
            )),
            k
        );
        assert!(left_heads(&format!(r"\or{{R}}({forall}, \bottom{{R}}())")).is_empty());
        assert!(left_heads(&format!(r"\not{{R}}({forall})")).is_empty());
    }

    /// The symbols `variable_side_heads` marks in the axiom pattern `source`.
    fn variable_side(source: &str) -> BTreeSet<Name> {
        let mut heads = BTreeSet::new();
        variable_side_heads(
            &parse_pattern(source).expect("the axiom parses"),
            &mut heads,
        );
        heads
    }

    /// kk:t396 (4)'s variable side: `X = c(...)` marks `c` as equated with a variable and leaves
    /// the left-side test unmarked, while `c(...) = X` is the contrast, `c` heading the left
    /// side and no variable-side mark. Both read through the `\forall` prefix and a requires
    /// clause as the left-side test does; an application on both sides marks no variable side.
    #[test]
    fn a_variable_left_side_marks_the_other_side_only() {
        let variable_left = r"\equals{SortS{}, R}(X:SortS{}, c{}(Y:SortS{}))";
        let constructor_left = r"\equals{SortS{}, R}(c{}(Y:SortS{}), X:SortS{})";
        let c = BTreeSet::from([Name::from("c")]);
        assert_eq!(variable_side(variable_left), c);
        assert!(left_heads(variable_left).is_empty());
        assert_eq!(
            variable_side(&format!(
                r"\forall{{R}}(X:SortS{{}}, \implies{{R}}(\top{{R}}(), {variable_left}))"
            )),
            c
        );
        assert!(variable_side(constructor_left).is_empty());
        assert_eq!(left_heads(constructor_left), c);
        assert!(variable_side(r"\equals{SortS{}, R}(k{}(X0:SortNat{}), c{}())").is_empty());
        assert!(variable_side(&format!(r"\not{{R}}({variable_left})")).is_empty());
    }

    /// The symbols `ensures_side_heads` marks in the axiom pattern `source`.
    fn ensures_sides(source: &str) -> BTreeSet<Name> {
        let mut heads = BTreeSet::new();
        ensures_side_heads(
            &parse_pattern(source).expect("the axiom parses"),
            &mut heads,
        );
        heads
    }

    /// An equation's `ensures` that states an equality marks the top symbol of each side, in
    /// kompile's spelling `L = \and(R, E)` and in `\and(L = R, E)`, under a requires clause and
    /// the `\forall` prefix, and through a conjunction of conditions. The equation's own sides
    /// are not marked, nor an equality under `\not` or `\or`, nor a variable side; an equation
    /// with no `ensures` marks nothing.
    #[test]
    fn an_ensures_equality_marks_the_heads_of_its_sides() {
        let ensures = r"\equals{SortS{}, SortS{}}(g1{}(), d{}())";
        let kompiled = format!(
            r"\implies{{R}}(\and{{R}}(\top{{R}}(), \top{{R}}()), \equals{{SortS{{}}, R}}(h{{}}(), \and{{SortS{{}}}}(g2{{}}(), {ensures})))"
        );
        let both = BTreeSet::from([Name::from("d"), Name::from("g1")]);
        assert_eq!(ensures_sides(&kompiled), both);
        assert_eq!(
            ensures_sides(&format!(r"\forall{{R}}(X:SortS{{}}, {kompiled})")),
            both
        );
        assert_eq!(
            ensures_sides(&format!(
                r"\and{{R}}(\equals{{SortS{{}}, R}}(h{{}}(), g2{{}}()), \and{{R}}(\top{{R}}(), {ensures}))"
            )),
            both
        );
        assert_eq!(
            ensures_sides(
                r"\equals{SortS{}, R}(h{}(), \and{SortS{}}(g2{}(), \equals{SortS{}, SortS{}}(X:SortS{}, g1{}())))"
            ),
            BTreeSet::from([Name::from("g1")])
        );
        for unmarked in [
            r"\equals{SortS{}, R}(h{}(), \and{SortS{}}(g2{}(), \top{SortS{}}()))".to_owned(),
            r"\equals{SortS{}, R}(h{}(), g2{}())".to_owned(),
            format!(
                r"\equals{{SortS{{}}, R}}(h{{}}(), \and{{SortS{{}}}}(g2{{}}(), \not{{SortS{{}}}}({ensures})))"
            ),
            format!(
                r"\equals{{SortS{{}}, R}}(h{{}}(), \and{{SortS{{}}}}(g2{{}}(), \or{{SortS{{}}}}({ensures}, \bottom{{SortS{{}}}}())))"
            ),
        ] {
            assert!(ensures_sides(&unmarked).is_empty(), "{unmarked}");
        }
    }

    /// Adding an application of an attribute to an axiom leaves the digest unchanged exactly
    /// when the attribute's role is `Origin`, so the stripping and the role table cannot drift
    /// apart.
    #[test]
    fn the_digest_ignores_exactly_the_origin_attributes() {
        let base = execution_digest(&digested()).unwrap();
        for attribute in KoreAttribute::ALL {
            let mut definition = digested();
            sentence_attributes(&mut definition, 4).0.push(application(
                attribute.as_str(),
                vec![kore::Pattern::String("x".into())],
            ));
            let digest = execution_digest(&definition);
            if execution_role(attribute) == ExecutionRole::Origin {
                assert_eq!(digest, Ok(base), "{attribute:?}");
            } else {
                assert_ne!(digest, Ok(base), "{attribute:?}");
            }
        }
    }

    /// A malformed origin is refused by the backend and gets no digest; a malformed application
    /// after a well-formed first one is never read, and is removed like it.
    #[test]
    fn a_malformed_origin_has_no_digest() {
        for attribute in [KoreAttribute::Source, KoreAttribute::Location] {
            let mut definition = digested();
            let attributes = sentence_attributes(&mut definition, 4);
            attributes.0.retain(|pattern| {
                !matches!(pattern, kore::Pattern::Application { symbol, .. }
                    if symbol.name == attribute.as_str())
            });
            attributes
                .0
                .push(application(attribute.as_str(), Vec::new()));
            assert_eq!(
                execution_digest(&definition),
                Err(ExecutionDigestError::MalformedOrigin {
                    attribute,
                    at: "module MAIN sentence 4".to_owned(),
                })
            );
            assert!(BackendDefinition::internalize(&definition, "MAIN").is_err());
        }
        // An application after a well-formed first one is refused too: the backend never reads
        // its value, but it measures its height, which can decide whether the definition loads.
        let deep = (0..200).fold(kore::Pattern::String("x".into()), |inner, _| {
            application("w", vec![inner])
        });
        let malformed_second = [
            application(KoreAttribute::Source.as_str(), Vec::new()),
            application(KoreAttribute::Source.as_str(), vec![deep]),
            kore::Pattern::Application {
                symbol: kore::Symbol {
                    name: KoreAttribute::Location.as_str().to_owned(),
                    sort_parameters: vec![kore::Sort::Application {
                        name: "SortS".to_owned(),
                        arguments: Vec::new(),
                    }],
                },
                arguments: vec![kore::Pattern::String("(1,1,1,1)".into())],
            },
        ];
        for second in malformed_second {
            let mut definition = digested();
            sentence_attributes(&mut definition, 4)
                .0
                .push(second.clone());
            assert!(
                matches!(
                    execution_digest(&definition),
                    Err(ExecutionDigestError::MalformedOrigin { ref at, .. })
                        if at == "module MAIN sentence 4"
                ),
                "{second:?}"
            );
        }
        // Every attribute list is checked, also those the backend does not read.
        let mut on_definition = digested();
        on_definition
            .attributes
            .0
            .push(application(KoreAttribute::Location.as_str(), Vec::new()));
        assert_eq!(
            execution_digest(&on_definition),
            Err(ExecutionDigestError::MalformedOrigin {
                attribute: KoreAttribute::Location,
                at: "definition".to_owned(),
            })
        );
        let mut on_module = digested();
        on_module.modules[0]
            .attributes
            .0
            .push(application(KoreAttribute::Source.as_str(), Vec::new()));
        assert_eq!(
            execution_digest(&on_module),
            Err(ExecutionDigestError::MalformedOrigin {
                attribute: KoreAttribute::Source,
                at: "module MAIN".to_owned(),
            })
        );
    }

    /// Nothing but origins is removed: the order of axioms and a label, which execution reads,
    /// and a duplicate axiom and the order of distinct attributes, which it does not, each change
    /// the digest.
    #[test]
    fn the_digest_removes_nothing_but_origins() {
        let base = execution_digest(&digested()).unwrap();
        let mut swapped = digested();
        swapped.modules[0].sentences.swap(4, 5);
        let mut unlabelled = digested();
        sentence_attributes(&mut unlabelled, 4).0.remove(0);
        let mut duplicated = digested();
        let copy = duplicated.modules[0].sentences[5].clone();
        duplicated.modules[0].sentences.push(copy);
        let mut reordered = digested();
        sentence_attributes(&mut reordered, 4).0.swap(0, 1);
        for (name, definition) in [
            ("swapped", swapped),
            ("unlabelled", unlabelled),
            ("duplicated", duplicated),
            ("reordered", reordered),
        ] {
            assert_ne!(execution_digest(&definition), Ok(base), "{name}");
        }
    }

    /// A string payload that is not UTF-8 prints like a UTF-8 one, so its print does not
    /// identify it: no digest.
    #[test]
    fn a_definition_whose_print_does_not_parse_back_has_no_digest() {
        let mut readable = digested();
        sentence_attributes(&mut readable, 4).0[0] =
            application("label", vec![kore::Pattern::String("é".into())]);
        assert!(execution_digest(&readable).is_ok());
        let mut raw = digested();
        sentence_attributes(&mut raw, 4).0[0] =
            application("label", vec![kore::Pattern::String(vec![0xE9_u8].into())]);
        assert_eq!(
            execution_digest(&raw),
            Err(ExecutionDigestError::NotCanonical)
        );
    }

    /// The digest of a fixed text, one row per digest version. Historical rows never change; a
    /// new version adds a row.
    #[test]
    fn the_digest_of_a_fixed_text_is_pinned() {
        const PINNED: &str = r#"[org'Stop'kframework'Stop'attributes'Stop'Source{}("pin.k"), topAttr{}("\t\"q\"")]
            module PIN
                sort SortS{} []
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol a{}() : SortS{} [constructor{}(), functional{}()]
                symbol g{}(SortS{}) : SortS{} [function{}()]
                alias al{}() : SortS{} where al{}() := a{}() []
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(al{}(), \top{SortS{}}()), a{}()
                ) [label{}("al"), UNIQUE'Unds'ID{}("u1"),
                    org'Stop'kframework'Stop'attributes'Stop'Location{}("(2,3,2,9)")]
                axiom{R} \equals{SortS{}, R}(g{}(X:SortS{}), X:SortS{}) [UNIQUE'Unds'ID{}("u2")]
                claim{} \implies{SortS{}}(\top{SortS{}}(), a{}()) [label{}("c")]
            endmodule [moduleAttr{}("m\n")]"#;
        const ROWS: [(u32, &str); 1] = [(
            1,
            "225e3e81ea8a663b09c304c4fe905268a61b644a7686c366e0be2ac76976f1b5",
        )];
        let rows = ROWS.iter().map(|(_, hex)| *hex).collect::<BTreeSet<_>>();
        assert_eq!(rows.len(), ROWS.len(), "rows are pairwise distinct");
        assert!(
            ROWS.iter()
                .map(|(version, _)| *version)
                .eq(1..=EXECUTION_DIGEST_VERSION)
        );
        let digest = execution_digest(&parse_definition(PINNED).unwrap()).unwrap();
        assert_eq!(digest.to_string(), ROWS[ROWS.len() - 1].1);
        assert_eq!(digest.to_string().parse(), Ok(digest));
    }

    /// Exactly `Source` and `Location` are origins and exactly `label` names rules; every other
    /// attribute may affect execution.
    #[test]
    fn execution_roles_partition_the_kore_attributes() {
        let with_role = |role: ExecutionRole| {
            KoreAttribute::ALL
                .into_iter()
                .filter(|attribute| execution_role(*attribute) == role)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            with_role(ExecutionRole::Origin),
            [KoreAttribute::Source, KoreAttribute::Location]
        );
        assert_eq!(with_role(ExecutionRole::RuleName), [KoreAttribute::Label]);
        assert_eq!(
            with_role(ExecutionRole::Semantic).len(),
            KoreAttribute::ALL.len() - 3
        );
    }

    fn algebraic_symbol_definition(
        attributes: &str,
        axiom: &str,
    ) -> Result<BackendDefinition, DefinitionError> {
        let symbol_keyword = if attributes.contains("hook{}(") {
            "hooked-symbol"
        } else {
            "symbol"
        };
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} []
                symbol c{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
                {symbol_keyword} g{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [{attributes}]
                {axiom}
            endmodule []"#
        );
        let syntax = parse_definition(&source).expect("algebraic definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN")
    }

    const COMM_AXIOM: &str = r"axiom{R} \equals{SortS{}, R}(
        g{}(X:SortS{}, Y:SortS{}), g{}(Y:SortS{}, X:SortS{})
    ) [comm{}()]";

    #[test]
    fn algebraic_facts_refuse_sort_injection_claims() {
        for (attributes, axiom, tag) in [
            ("sortInjection{}(), comm{}()", "", "comm"),
            ("sortInjection{}()", COMM_AXIOM, "comm"),
        ] {
            let error = algebraic_symbol_definition(attributes, axiom)
                .expect_err("an algebraic fact at a sort injection is refused");
            let DefinitionError::MalformedAttribute(message) = error else {
                panic!("expected a sort-injection/algebraic refusal, got {error}");
            };
            assert_eq!(
                message,
                format!(
                    "symbol g is declared sortInjection but algebraic axioms identify its applications: {tag}"
                )
            );
        }
    }

    /// A constructor with an algebraic fact loads (kk:t406-ctor-algebraic-attribute
    /// [ruling.kore] (5)): the law, an attribute's convention or a written axiom, heads the
    /// symbol, so kk:t396's default states no no confusion of it, and the symbol is no free
    /// constructor. Before t406 (5) the load refused these texts, though they have a model under
    /// that default. The contrast is the same declaration without the fact: a free constructor
    /// no equation heads.
    #[test]
    fn a_constructor_with_algebraic_facts_loads_as_equated() {
        for (attributes, axiom) in [
            ("constructor{}(), functional{}(), assoc{}()", ""),
            ("constructor{}(), functional{}(), comm{}()", ""),
            ("constructor{}(), functional{}(), idem{}()", ""),
            ("constructor{}(), functional{}()", COMM_AXIOM),
            (
                "constructor{}(), functional{}(), assoc{}(), comm{}(), idem{}()",
                r"axiom{R} \equals{SortS{}, R}(g{}(X:SortS{}, c{}()), X:SortS{}) [unit{}()]",
            ),
        ] {
            let definition = algebraic_symbol_definition(attributes, axiom)
                .unwrap_or_else(|error| panic!("{attributes} {axiom}: loads: {error}"));
            let g = &definition.symbols[&Name::from("g")].attributes;
            assert!(g.constructor_equated(), "{attributes} {axiom}");
            assert_eq!(
                g.head_role(),
                HeadRole::Uninterpreted,
                "{attributes} {axiom}"
            );
        }
        let definition = algebraic_symbol_definition("constructor{}(), functional{}()", "")
            .expect("a constructor without algebraic facts loads");
        let g = &definition.symbols[&Name::from("g")].attributes;
        assert!(!g.constructor_equated());
        assert_eq!(g.head_role(), HeadRole::FreeConstructor);
    }

    #[test]
    fn other_malformed_symbol_attributes_keep_their_diagnostics() {
        let error = algebraic_symbol_definition(r#"function{}(), smt-hook{}("(")"#, "")
            .expect_err("an unclosed smt expression is malformed");
        let DefinitionError::MalformedAttribute(message) = error else {
            panic!("expected an invalid smt-hook, got {error}");
        };
        assert!(message.starts_with("invalid smt-hook"), "{message}");
    }

    #[test]
    fn a_cell_constructor_unit_attribute_states_no_algebraic_axiom() {
        let definition =
            algebraic_symbol_definition("constructor{}(), functional{}(), unit{}(c{}())", "")
                .expect("a unit declaration names the empty cell without identifying applications");
        let attributes = &definition.symbols[&Name::from("g")].attributes;
        assert_eq!(attributes.head_role(), HeadRole::FreeConstructor);
        assert!(attributes.algebraic_axioms().is_empty());
    }

    #[test]
    fn loaded_symbol_roles_read_declarations_and_algebraic_axioms_together() {
        for (attributes, axiom, expected) in [
            ("functional{}()", COMM_AXIOM, HeadRole::Uninterpreted),
            (
                "functional{}(), anywhere{}()",
                COMM_AXIOM,
                HeadRole::Uninterpreted,
            ),
            ("functional{}(), anywhere{}()", "", HeadRole::EquationHead),
            (
                r#"function{}(), total{}(), hook{}("STRING.concat"), assoc{}()"#,
                "",
                HeadRole::Function {
                    declared: true,
                    refutable_arguments: false,
                },
            ),
            // `injective` adds nothing to `functional` (kk:t493 unique-output).
            ("functional{}(), injective{}()", "", HeadRole::Uninterpreted),
            ("functional{}()", "", HeadRole::Uninterpreted),
        ] {
            let definition = algebraic_symbol_definition(attributes, axiom)
                .expect("consistent declaration should internalize");
            assert_eq!(
                definition.symbols[&Name::from("g")].attributes.head_role(),
                expected,
                "attributes {attributes}, axiom {axiom}"
            );
        }
    }

    #[test]
    fn algebraic_axiom_facts_union_tags_and_both_application_roots() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortS{} []
                symbol g{}(SortS{}) : SortS{} [functional{}(), anywhere{}(), idem{}()]
                symbol h{}(SortS{}) : SortS{} [functional{}(), anywhere{}()]
                axiom{R} \equals{SortS{}, R}(g{}(X:SortS{}), h{}(X:SortS{}))
                    [assoc{}(), comm{}(), unit{}()]
            endmodule []
        "#})
        .expect("tagged root equation should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("algebraic tags conservatively remove freeness from both roots");
        let axiom_facts = AlgebraicAxioms::assoc()
            .union(AlgebraicAxioms::comm())
            .union(AlgebraicAxioms::unit());
        for (name, expected) in [
            ("g", axiom_facts.union(AlgebraicAxioms::idem())),
            ("h", axiom_facts),
        ] {
            let attributes = &definition.symbols[&Name::from(name)].attributes;
            assert_eq!(attributes.algebraic_axioms(), expected);
            assert_eq!(attributes.head_role(), HeadRole::Uninterpreted);
        }
    }

    #[test]
    fn an_algebraic_axiom_without_application_roots_is_malformed() {
        let error = algebraic_symbol_definition(
            "functional{}()",
            r"axiom{R} \equals{SortS{}, R}(X:SortS{}, Y:SortS{}) [comm{}()]",
        )
        .expect_err("an algebraic fact must identify the applications it constrains");
        assert!(matches!(
            error,
            DefinitionError::Axiom(AxiomError::MalformedEquation)
        ));
    }

    fn selection_complete_source(guarded: bool, attribute: &str) -> String {
        let attribute = if attribute.is_empty() {
            String::new()
        } else {
            format!(", {attribute}")
        };
        let requires = if guarded {
            r#"\equals{SortBool{}, R}(condition{}(), \dv{SortBool{}}("true"))"#
        } else {
            r#"\top{R}()"#
        };
        format!(
            r#"[]
                module MAIN
                    sort SortNat{{}} []
                    sort SortAddress{{}} []
                    sort SortCell{{}} []
                    sort SortSub{{}} []
                    sort SortKItem{{}} []
                    symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
                    axiom{{R}} \exists{{R}}(
                        Value:SortAddress{{}},
                        \equals{{SortAddress{{}}, R}}(
                            Value:SortAddress{{}},
                            inj{{SortSub{{}}, SortAddress{{}}}}(From:SortSub{{}})
                        )
                    ) [subsort{{SortSub{{}}, SortAddress{{}}}}()]
                    axiom{{R}} \exists{{R}}(
                        Value:SortKItem{{}},
                        \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortSub{{}}, SortKItem{{}}}}(From:SortSub{{}}))
                    ) [subsort{{SortSub{{}}, SortKItem{{}}}}()]
                    axiom{{R}} \exists{{R}}(
                        Value:SortKItem{{}},
                        \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortNat{{}}, SortKItem{{}}}}(From:SortNat{{}}))
                    ) [subsort{{SortNat{{}}, SortKItem{{}}}}()]
                    axiom{{R}} \exists{{R}}(
                        Value:SortKItem{{}},
                        \equals{{SortKItem{{}}, R}}(Value:SortKItem{{}}, inj{{SortAddress{{}}, SortKItem{{}}}}(From:SortAddress{{}}))
                    ) [subsort{{SortAddress{{}}, SortKItem{{}}}}()]
                    symbol sub{{}}() : SortSub{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol item{{}}(SortKItem{{}}) : SortCell{{}}
                        [constructor{{}}(), functional{{}}(), injective{{}}()]
                    hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                    hooked-sort SortCellSet{{}}
                        [hook{{}}("SET.Set"), unit{{}}(setUnit{{}}()), element{{}}(setItem{{}}()),
                         concat{{}}(setConcat{{}}())]
                    symbol z{{}}() : SortNat{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol s{{}}(SortNat{{}}) : SortNat{{}}
                        [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol wrap{{}}(SortNat{{}}) : SortAddress{{}}
                        [anywhere{{}}(), functional{{}}(), injective{{}}()]
                    symbol tag{{}}(SortNat{{}}) : SortAddress{{}} [anywhere{{}}(), functional{{}}()]
                    symbol pick{{}}(SortNat{{}}) : SortNat{{}} [anywhere{{}}(), functional{{}}()]
                    symbol addr{{}}(SortNat{{}}) : SortAddress{{}}
                        [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol cell{{}}(SortAddress{{}}) : SortCell{{}}
                        [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol spare{{}}(SortAddress{{}}) : SortCell{{}}
                        [constructor{{}}(), functional{{}}(), injective{{}}()]
                    symbol condition{{}}() : SortBool{{}} [function{{}}(), total{{}}(), no-evaluators{{}}()]
                    hooked-symbol setUnit{{}}() : SortCellSet{{}}
                        [function{{}}(), total{{}}(), hook{{}}("SET.unit")]
                    hooked-symbol setItem{{}}(SortCell{{}}) : SortCellSet{{}}
                        [function{{}}(), total{{}}(), hook{{}}("SET.element")]
                    hooked-symbol setConcat{{}}(SortCellSet{{}}, SortCellSet{{}}) : SortCellSet{{}}
                        [function{{}}(), hook{{}}("SET.concat"), assoc{{}}(), comm{{}}(), idem{{}}()]
                    axiom{{R}} \implies{{R}}(
                        \and{{R}}(
                            {requires},
                            \and{{R}}(\in{{SortNat{{}}, R}}(X0:SortNat{{}}, s{{}}(X:SortNat{{}})), \top{{R}}())
                        ),
                        \equals{{SortAddress{{}}, R}}(
                            wrap{{}}(X0:SortNat{{}}),
                            \and{{SortAddress{{}}}}(wrap{{}}(X:SortNat{{}}), \top{{SortAddress{{}}}}())
                        )
                    ) [label{{}}("unwrap"), anywhere{{}}(){attribute}]
                endmodule []"#
        )
    }

    #[test]
    fn equation_selection_complete_requires_every_term_equation_to_be_offered() {
        let lemma = r#"
                    axiom{R} \implies{R}(
                        \top{R}(),
                        \equals{SortAddress{}, R}(
                            \and{SortAddress{}}(tag{}(s{}(X:SortNat{})), tag{}(s{}(X:SortNat{}))),
                            \and{SortAddress{}}(tag{}(X:SortNat{}), \top{SortAddress{}}())
                        )
                    ) [simplification{}()]
                endmodule []"#;
        let with_axiom =
            selection_complete_source(false, "").replace("\n                endmodule []", lemma);
        let without_axiom = selection_complete_source(false, "");
        let syntax = parse_definition(&with_axiom).expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        assert!(definition.equation_selection_complete().is_none());

        let syntax = parse_definition(&without_axiom).expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        assert!(definition.equation_selection_complete().is_some());
    }

    #[test]
    fn retains_valid_binder_attribute() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
                sort SortExp{} []
                symbol lambda{}(SortKVar{}, SortExp{}) : SortExp{}
                    [constructor{}(), binder{}()]
                symbol apply{}(SortExp{}, SortExp{}) : SortExp{} [constructor{}()]
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");

        assert!(definition.symbols["lambda"].attributes.binder);
        assert!(!definition.symbols["apply"].attributes.binder);
    }

    #[test]
    fn retains_three_argument_binder_attribute() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
                sort SortExp{} []
                symbol letWithAnnotation{}(SortKVar{}, SortExp{}, SortExp{}) : SortExp{}
                    [constructor{}(), binder{}()]
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");

        assert!(definition.symbols["letWithAnnotation"].attributes.binder);
    }

    #[test]
    fn rejects_unary_binder_attribute() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
                sort SortExp{} []
                symbol malformed{}(SortKVar{}) : SortExp{} [constructor{}(), binder{}()]
            endmodule []
        "#})
        .expect("definition should parse");

        assert!(matches!(
            BackendDefinition::internalize(&syntax, "MAIN"),
            Err(DefinitionError::MalformedAttribute(message))
                if message == "Binder productions must have at least two nonterminals."
        ));
    }

    #[test]
    fn rejects_binder_attribute_without_kvar_hook() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortExp{} []
                symbol malformed{}(SortExp{}, SortExp{}) : SortExp{}
                    [constructor{}(), binder{}()]
            endmodule []
        "#})
        .expect("definition should parse");

        assert!(matches!(
            BackendDefinition::internalize(&syntax, "MAIN"),
            Err(DefinitionError::MalformedAttribute(message))
                if message == "First child of binder must have a sort with the 'KVAR.KVar' hook attribute."
        ));
    }

    #[test]
    fn rejects_binder_attribute_with_first_sort_variable() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortExp{} []
                symbol malformed{S}(S, SortExp{}) : SortExp{} [constructor{}(), binder{}()]
            endmodule []
        "#})
        .expect("definition should parse");

        assert!(matches!(
            BackendDefinition::internalize(&syntax, "MAIN"),
            Err(DefinitionError::MalformedAttribute(message))
                if message == "First child of binder must have a sort with the 'KVAR.KVar' hook attribute."
        ));
    }

    fn classified_rule_labels(definition: &BackendDefinition) -> Vec<&str> {
        definition
            .classified_axioms
            .iter()
            .filter_map(|axiom| match axiom {
                ClassifiedAxiom::Rewrite { attributes, .. }
                | ClassifiedAxiom::Function { attributes, .. }
                | ClassifiedAxiom::Simplification { attributes, .. }
                | ClassifiedAxiom::Ceil { attributes, .. } => attributes.label.as_deref(),
            })
            .collect()
    }

    #[test]
    fn indexes_main_module_before_imports_in_declaration_order() {
        let syntax = parse_definition(indoc! {r#"
            []
            module BASE
                sort SortS{} []
                symbol base{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(base{}(), \top{SortS{}}()),
                    base{}()
                ) [label{}("base")]
            endmodule []
            module A
                import BASE []
                symbol a{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    a{}()
                ) [label{}("a")]
            endmodule []
            module B
                import BASE []
                symbol b{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(b{}(), \top{SortS{}}()),
                    b{}()
                ) [label{}("b")]
            endmodule []
            module MAIN
                import A []
                import B []
                symbol main{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(main{}(), \top{SortS{}}()),
                    main{}()
                ) [label{}("main")]
            endmodule []
        "#})
        .expect("definition should parse");

        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");

        // `BASE` is reached through `A` and through `B`; its one sentence is one rule, kept at
        // its first position, with one origin.
        assert_eq!(
            classified_rule_labels(&definition),
            ["main", "a", "base", "b"]
        );
        assert_eq!(
            definition.classified_axioms[2].attributes().origins.len(),
            1
        );
    }

    #[test]
    fn indexes_axioms_in_declaration_order() {
        let heat = r#"
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    wrap{}(injectiveFunction{}(X:SortV{})),
                    \top{SortS{}}()
                ),
                heatResult{}()
            ) [label{}("heat")]
        "#;
        let lookup = r#"
            axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    wrap{}(\dv{SortV{}}("value")),
                    \top{SortS{}}()
                ),
                lookupResult{}()
            ) [label{}("lookup")]
        "#;

        for (rules, expected) in [
            (format!("{heat}{lookup}"), ["heat", "lookup"]),
            (format!("{lookup}{heat}"), ["lookup", "heat"]),
        ] {
            let source = format!(
                r#"[]
                module MAIN
                    sort SortV{{}} [hasDomainValues{{}}()]
                    sort SortS{{}} []
                    symbol wrap{{}}(SortV{{}}) : SortS{{}} [constructor{{}}()]
                    symbol injectiveFunction{{}}(SortV{{}}) : SortV{{}}
                        [function{{}}(), total{{}}(), injective{{}}()]
                    symbol heatResult{{}}() : SortS{{}} [constructor{{}}()]
                    symbol lookupResult{{}}() : SortS{{}} [constructor{{}}()]
                    {rules}
                endmodule []"#
            );
            let syntax = parse_definition(&source).expect("definition should parse");
            let definition = BackendDefinition::internalize(&syntax, "MAIN")
                .expect("definition should internalize");

            assert_eq!(classified_rule_labels(&definition), expected);
        }
    }

    fn source_execution_order_definition() -> kore::Definition {
        parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}()]
                symbol b{}() : SortS{} [constructor{}()]
                symbol c{}() : SortS{} [constructor{}()]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    b{}()
                ) [UNIQUE'Unds'ID{}("first")]
                axiom{} \rewrites{SortS{}}(
                    \and{SortS{}}(a{}(), \top{SortS{}}()),
                    c{}()
                ) [UNIQUE'Unds'ID{}("second")]
            endmodule []
        "#})
        .expect("source-execution definition should parse")
    }

    #[test]
    fn source_execution_rejects_missing_and_duplicate_rewrite_order_ids() {
        let syntax = source_execution_order_definition();
        assert_eq!(
            BackendDefinition::internalize_for_source_execution(&syntax, "MAIN", &["first"])
                .unwrap_err(),
            DefinitionError::MissingRewriteOrderIds(vec!["second".into()])
        );
        assert_eq!(
            BackendDefinition::internalize_for_source_execution(
                &syntax,
                "MAIN",
                &["first", "first", "second"],
            )
            .unwrap_err(),
            DefinitionError::DuplicateRewriteOrderId("first".into())
        );
    }

    #[test]
    fn source_execution_accepts_frontend_order_entries_not_emitted_as_rewrites() {
        BackendDefinition::internalize_for_source_execution(
            &source_execution_order_definition(),
            "MAIN",
            &["first", "equation-or-macro", "second"],
        )
        .expect("extra frontend ranks do not make rewrite precedence ambiguous");
    }

    fn reference_definition_fixture(name: &str) -> kore::Definition {
        let source = match name {
            "undef" => include_str!("../../k-rust/tests/fixtures/reference/definition/undef.kore"),
            "arity" => include_str!("../../k-rust/tests/fixtures/reference/definition/arity.kore"),
            "boolbad" => {
                include_str!("../../k-rust/tests/fixtures/reference/definition/boolbad.kore")
            }
            "varsort" => {
                include_str!("../../k-rust/tests/fixtures/reference/definition/varsort.kore")
            }
            "claimrhs" => {
                include_str!("../../k-rust/tests/fixtures/reference/definition/claimrhs.kore")
            }
            "unbound" => {
                include_str!("../../k-rust/tests/fixtures/reference/definition/unbound.kore")
            }
            "selfsub" => {
                include_str!("../../k-rust/tests/fixtures/reference/definition/selfsub.kore")
            }
            "dupsym" => {
                include_str!("../../k-rust/tests/fixtures/reference/definition/dupsym.kore")
            }
            "ok" => include_str!("../../k-rust/tests/fixtures/reference/definition/ok.kore"),
            _ => panic!("unknown definition fixture {name}"),
        };
        parse_definition(source).expect("reference definition fixture should parse")
    }

    fn reference_pattern_fixture(name: &str) -> kore::Pattern {
        let source = match name {
            "dv" => include_str!("../../k-rust/tests/fixtures/reference/definition/dv.kore"),
            "pat" => include_str!("../../k-rust/tests/fixtures/reference/definition/pat.kore"),
            "var" => include_str!("../../k-rust/tests/fixtures/reference/definition/var.kore"),
            _ => panic!("unknown pattern fixture {name}"),
        };
        parse_pattern(source).expect("reference pattern fixture should parse")
    }

    /// These verification fixtures constrain application roots by algebraic axioms.
    /// Their roots must not claim constructor freeness, so verification reaches the
    /// original undeclared-symbol and arity defects rather than a declaration contradiction.
    fn algebraic_verification_fixture(name: &str, roots: &[&str]) -> kore::Definition {
        let mut definition = reference_definition_fixture(name);
        for module in &mut definition.modules {
            for sentence in &mut module.sentences {
                if let kore::Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } = sentence
                    && roots.contains(&symbol.name.as_str())
                {
                    for attribute in &mut attributes.0 {
                        if let kore::Pattern::Application { symbol, .. } = attribute
                            && symbol.name == "constructor"
                        {
                            symbol.name = "functional".into();
                        }
                    }
                }
            }
        }
        definition
    }

    /// The refusal of a whole text at `M` that breaks a condition of validity: the violation,
    /// whichever of the load's own checks met the text first.
    fn whole_text_violation(
        definition: &kore::Definition,
    ) -> k_rust_kore::kore::validity::Violation {
        match BackendDefinition::internalize(definition, "M") {
            Err(DefinitionError::Invalid(violation)) => *violation,
            other => panic!("the text is refused as invalid: {:?}", other.err()),
        }
    }

    /// `definition`'s last axiom, sent instead as the RPC `add-module` `added` extending
    /// `definition` without it. That load keeps the load's own error beside the extended text's
    /// violation, so it shows which of the load's checks refuses the axiom. `definition` without
    /// the axiom loads (the contrast).
    fn added_axiom_refusal(
        mut definition: kore::Definition,
        added: &str,
    ) -> (DefinitionError, k_rust_kore::kore::validity::Violation) {
        let axiom = definition.modules[0]
            .sentences
            .pop()
            .expect("the fixture ends with the axiom");
        assert!(matches!(axiom, kore::Sentence::Axiom { .. }), "{axiom:?}");
        BackendDefinition::internalize(&definition, "M").expect("M without the axiom loads");
        let mut session = crate::session::BackendSession::new(definition, "M");
        let module = k_rust_kore::kore::parser::parse_module(added).expect("module should parse");
        match session.add_module(added, module, false) {
            Err(crate::session::SessionError::InvalidText { error, violation }) => {
                (*error, *violation)
            }
            other => panic!("the added module is refused with the load's error: {other:?}"),
        }
    }

    /// An ignored (algebraic) axiom applying an undeclared symbol makes the text invalid
    /// (pattern 3), and a whole-text load is refused with that violation. Sent as an added
    /// module, whose load keeps its own error, the same axiom reaches the verification of
    /// ignored axioms, which refuses the undeclared head.
    #[test]
    fn reference_rejects_undeclared_symbols_in_ignored_axioms() {
        use k_rust_kore::kore::validity::Condition;
        let definition = algebraic_verification_fixture("undef", &["c"]);
        let violation = whole_text_violation(&definition);
        assert_eq!(violation.condition, Condition::UndeclaredHead);
        assert_eq!(violation.condition.entry(), "kk:t417-undeclared-use");
        assert_eq!(
            (violation.module.as_str(), violation.sentence),
            ("M", Some(7))
        );
        assert!(
            violation.message.contains("g is not declared"),
            "{violation:?}"
        );

        let (error, violation) = added_axiom_refusal(
            definition,
            r"module ADDED
                import M []
                axiom{} \equals{SortA{}, SortA{}}(g{}(), c{}()) [assoc{}()]
            endmodule []",
        );
        assert!(
            matches!(error, DefinitionError::Verification(_)),
            "{error:?}"
        );
        assert!(
            format!("{error}").contains("Head 'g' not defined."),
            "{error}"
        );
        assert_eq!(violation.condition, Condition::UndeclaredHead);
    }

    /// An ignored (algebraic) axiom applying a symbol to too few arguments makes the text invalid
    /// (pattern 1b), and a whole-text load is refused with that violation. Sent as an added
    /// module, whose load keeps its own error, the same axiom reaches the verification of
    /// ignored axioms, which refuses the arity.
    #[test]
    fn reference_rejects_arity_errors_in_ignored_axioms() {
        use k_rust_kore::kore::validity::Condition;
        let definition = algebraic_verification_fixture("arity", &["c", "d"]);
        let violation = whole_text_violation(&definition);
        assert_eq!(violation.condition, Condition::ArgumentCount);
        assert_eq!(
            violation.condition.entry(),
            "kk:t412-ill-sorted-application"
        );
        assert_eq!(
            (violation.module.as_str(), violation.sentence),
            ("M", Some(3))
        );

        let (error, violation) = added_axiom_refusal(
            definition,
            r"module ADDED
                import M []
                axiom{} \equals{SortA{}, SortA{}}(d{}(), c{}()) [assoc{}()]
            endmodule []",
        );
        assert!(
            matches!(error, DefinitionError::Verification(_)),
            "{error:?}"
        );
        assert!(
            format!("{error}")
                .contains("Expected 1 operands, but got 0. (kk:t412-ill-sorted-application)"),
            "{error}"
        );
        assert_eq!(violation.condition, Condition::ArgumentCount);
    }

    #[test]
    fn reference_rejects_domain_values_on_unmarked_sorts() {
        let definition = BackendDefinition::internalize(&reference_definition_fixture("ok"), "M")
            .expect("control definition should internalize");
        let error = definition
            .internalize_term(&reference_pattern_fixture("dv"), &[])
            .expect_err("domain values require hasDomainValues");
        assert!(format!("{error}").contains("hasDomainValues"), "{error}");
    }

    /// A standalone pattern (a search target, a pattern a host hands over) is verified before
    /// it is internalized, and verification itself refuses a domain value of a sort without
    /// `hasDomainValues`: a sort that declares no domain values has no value to name.
    #[test]
    fn standalone_verification_rejects_domain_values_on_unmarked_sorts() {
        let definition = BackendDefinition::internalize(&reference_definition_fixture("ok"), "M")
            .expect("control definition should internalize");
        let pattern = reference_pattern_fixture("dv");
        let error = definition
            .verify_standalone_pattern(&pattern, &[])
            .err()
            .expect("domain values require hasDomainValues");
        assert!(format!("{error}").contains("hasDomainValues"), "{error}");
    }

    #[test]
    fn reference_rejects_non_boolean_bool_literals() {
        let error = BackendDefinition::internalize(&reference_definition_fixture("boolbad"), "M")
            .expect_err("Bool literals must be true or false");
        assert!(format!("{error}").contains("BOOL.Bool"), "{error}");
    }

    #[test]
    fn rejects_non_decimal_int_literals() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortToken{} [hasDomainValues{}()]
            endmodule []
        "#})
        .expect("domain-value definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("domain-value definition should internalize");

        for value in ["3.0", "three"] {
            let pattern = parse_pattern(&format!(r#"\dv{{SortInt{{}}}}("{value}")"#))
                .expect("malformed Int domain value should parse as KORE");
            assert!(matches!(
                definition.internalize_term(&pattern, &[]),
                Err(DefinitionError::InvalidDomainValue { sort, value: actual, .. })
                    if *sort == crate::externalize::sort(&Sort::simple("SortInt")) && actual == value
            ));
        }

        let token = parse_pattern(r#"\dv{SortToken{}}("value")"#)
            .expect("unhooked domain value should parse");
        definition
            .internalize_term(&token, &[])
            .expect("an unhooked hasDomainValues sort stays accepted");
    }

    /// The text a domain value of `pattern` internalizes to in `definition`.
    fn internalized_text(definition: &BackendDefinition, pattern: &str) -> String {
        let pattern = parse_pattern(pattern).expect("domain value should parse as KORE");
        let term = definition
            .internalize_term(&pattern, &[])
            .unwrap_or_else(|error| panic!("{error}"));
        let TermKind::DomainValue { value, .. } = term.kind() else {
            panic!("not a domain value: {term:?}");
        };
        value.as_utf8().unwrap().to_owned()
    }

    /// The error internalizing `pattern` in `definition` gives, as displayed.
    fn internalize_error(definition: &BackendDefinition, pattern: &str) -> String {
        let parsed = parse_pattern(pattern).expect("domain value should parse as KORE");
        match definition.internalize_term(&parsed, &[]) {
            Ok(term) => panic!("{pattern} internalized to {term:?}"),
            Err(error) => error.to_string(),
        }
    }

    /// A literal of `SortMInt{W}` internalizes to its residue modulo `2^W`; a text that is no
    /// literal, a literal whose suffix names another width, and a literal of a sort hooked
    /// `MINT.MInt` that names no width are refused, and so is a negative literal whose residue
    /// would be a decimal wider than the backend computes.
    #[test]
    fn machine_integer_literals_are_read_as_their_residue_or_refused() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
                hooked-sort SortWord{} [hook{}("MINT.MInt"), hasDomainValues{}()]
                sort Sort8{} []
                sort SortFoo{} []
                sort Sort33554432{} []
                sort Sort99999999999999999999{} []
            endmodule []
        "#})
        .expect("machine-integer definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("machine-integer definition should internalize");

        assert_eq!(
            internalized_text(&definition, r#"\dv{SortMInt{Sort8{}}}("256p8")"#),
            "0p8"
        );
        assert_eq!(
            internalized_text(&definition, r#"\dv{SortMInt{Sort8{}}}("-1p8")"#),
            "255p8"
        );
        assert_eq!(
            internalized_text(
                &definition,
                r#"\dv{SortMInt{Sort33554432{}}}("7p33554432")"#
            ),
            "7p33554432"
        );
        for pattern in [
            r#"\dv{SortMInt{Sort8{}}}("1p16")"#,
            r#"\dv{SortMInt{Sort8{}}}("12")"#,
            r#"\dv{SortMInt{Sort8{}}}("0x1p8")"#,
            r#"\dv{SortMInt{Sort8{}}}("abcp8")"#,
            r#"\dv{SortMInt{SortFoo{}}}("1p8")"#,
            r#"\dv{SortWord{}}("7w")"#,
            r#"\dv{SortWord{}}("7p8")"#,
        ] {
            let error = internalize_error(&definition, pattern);
            assert!(
                error.starts_with("Invalid domain value"),
                "{pattern}: {error}"
            );
        }
        let error = internalize_error(
            &definition,
            r#"\dv{SortMInt{Sort33554432{}}}("-1p33554432")"#,
        );
        assert!(error.contains("resource bound"), "{error}");

        // A width beyond `u64` (`MIntWidth::Unrepresentable`) is still a width: a nonnegative
        // literal is below `2^W` and is its own residue, while a negative one is refused by the
        // same resource bound.
        let wide = "SortMInt{Sort99999999999999999999{}}";
        assert_eq!(
            internalized_text(
                &definition,
                &format!(r#"\dv{{{wide}}}("+05P099999999999999999999")"#)
            ),
            "5p99999999999999999999"
        );
        let parsed = parse_pattern(&format!(r#"\dv{{{wide}}}("-5p99999999999999999999")"#))
            .expect("domain value should parse as KORE");
        assert!(matches!(
            definition.internalize_term(&parsed, &[]),
            Err(DefinitionError::DomainValueTooLarge { .. })
        ));
    }

    /// The kind of a domain value comes from its sort's hook, not its name: a sort hooked
    /// `INT.Int` under another name reads its literals as integers, and a sort named `SortFloat`
    /// without a hook keeps every text as its own value.
    #[test]
    fn domain_value_kind_comes_from_the_sort_hook() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortMyInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortFloat{} [hasDomainValues{}()]
            endmodule []
        "#})
        .expect("hooked definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("hooked definition should internalize");

        assert_eq!(
            internalized_text(&definition, r#"\dv{SortMyInt{}}("07")"#),
            "7"
        );
        assert_eq!(
            internalized_text(&definition, r#"\dv{SortFloat{}}("1.00")"#),
            "1.00"
        );
    }

    /// The sorts named `SortInt` and `SortBool` are the integers and the Booleans by their hooks
    /// only (kk:t405-hook-attribute D, [ruling.kore] (1)). Declared without them, as a definition
    /// compiled without the prelude declares them, they are sorts with domain values and no hook:
    /// `07` is its own text, and `maybe` and `seven` are texts like any other. The contrast is
    /// the same declarations with the hooks: `07` is `7`, and a text that is no Boolean or no
    /// decimal integer is refused.
    #[test]
    fn builtin_names_take_their_builtin_kind_from_their_hooks_only() {
        for hooked in [false, true] {
            let (int, bool) = if hooked {
                (
                    r#"hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]"#,
                    r#"hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}(), token{}()]"#,
                )
            } else {
                (
                    "sort SortInt{} [hasDomainValues{}()]",
                    "sort SortBool{} [hasDomainValues{}(), token{}()]",
                )
            };
            let source = format!("[]\nmodule MAIN\n    {int}\n    {bool}\nendmodule []\n");
            let syntax = parse_definition(&source).expect("definition should parse");
            let definition = BackendDefinition::internalize(&syntax, "MAIN")
                .expect("definition should internalize");
            assert_eq!(
                definition.domain_kind(&Sort::simple("SortInt")),
                Some(if hooked {
                    DomainKind::Int
                } else {
                    DomainKind::Token
                })
            );
            assert_eq!(
                definition.domain_kind(&Sort::simple("SortBool")),
                Some(if hooked {
                    DomainKind::Bool
                } else {
                    DomainKind::Token
                })
            );
            assert_eq!(
                internalized_text(&definition, r#"\dv{SortInt{}}("07")"#),
                if hooked { "7" } else { "07" }
            );
            assert_eq!(
                internalized_text(&definition, r#"\dv{SortBool{}}("true")"#),
                "true"
            );
            for pattern in [r#"\dv{SortBool{}}("maybe")"#, r#"\dv{SortInt{}}("seven")"#] {
                if hooked {
                    let error = internalize_error(&definition, pattern);
                    assert!(
                        error.starts_with("Invalid domain value"),
                        "{pattern}: {error}"
                    );
                } else {
                    internalized_text(&definition, pattern);
                }
            }
        }
    }

    #[test]
    fn reference_rejects_inconsistent_free_variable_sorts() {
        let error = BackendDefinition::internalize(&reference_definition_fixture("varsort"), "M")
            .expect_err("one free variable name must have one sort");
        assert!(
            format!("{error}").contains("Inconsistent free variable usage"),
            "{error}"
        );
    }

    #[test]
    fn reference_rejects_claims_with_free_rhs_variables() {
        let error = BackendDefinition::internalize(&reference_definition_fixture("claimrhs"), "M")
            .expect_err("claim RHS variables must be bound on the LHS or existential");
        assert!(
            format!("{error}").contains("universally-quantified variables"),
            "{error}"
        );
    }

    #[test]
    fn reference_accepts_free_rhs_variables_in_axioms() {
        BackendDefinition::internalize(&reference_definition_fixture("unbound"), "M")
            .expect("Kore permits free variables appearing only on an axiom RHS");
    }

    #[test]
    fn reference_accepts_reflexive_subsort_axioms() {
        BackendDefinition::internalize(&reference_definition_fixture("selfsub"), "M")
            .expect("subsort order is reflexive; S <= S adds nothing");
    }

    #[test]
    fn reference_reports_duplicate_names_across_modules() {
        let error = BackendDefinition::internalize(&reference_definition_fixture("dupsym"), "N")
            .expect_err("duplicate names in an import closure must be rejected");
        assert!(format!("{error}").contains("c"), "{error}");
    }

    #[test]
    fn reference_accepts_free_standalone_variables() {
        let definition = BackendDefinition::internalize(&reference_definition_fixture("ok"), "M")
            .expect("control definition should internalize");
        definition
            .internalize_pattern(&reference_pattern_fixture("var"), &[])
            .expect("Kore permits free variables in standalone patterns");
    }

    /// A schematic pattern's sort variables are parameters of the query: the standalone verifier
    /// accepts one the witness declares and rejects an undeclared one, and the witness
    /// internalizes under the context it was verified under.
    #[test]
    fn standalone_verification_reads_the_witness_sort_variables() {
        let definition = BackendDefinition::internalize(&reference_definition_fixture("ok"), "M")
            .expect("control definition should internalize");
        let pattern = parse_pattern(r"\top{S}()").expect("pattern should parse");

        let Err(error) = definition.verify_standalone_pattern(&pattern, &[]) else {
            panic!("an undeclared sort variable must be rejected");
        };
        assert!(
            format!("{error}").contains("Sort variable S not declared."),
            "{error}"
        );

        let sort_variables = [Name::from("S")];
        let admitted = definition
            .verify_standalone_pattern(&pattern, &sort_variables)
            .expect("a declared sort variable verifies");
        assert_eq!(admitted.admission(), Admission::Verified);
        assert_eq!(admitted.sort_variables(), &sort_variables);
        let (_, sort) = admitted
            .internalize_predicate()
            .expect("the verified context internalizes");
        assert_eq!(sort, Sort::variable(Name::from("S")));
    }

    /// An associative application denotes the fold of its binary head over its operands, so the
    /// standalone verifier accepts every fold that internalizes, of one or more operands, and
    /// checks the sorts of each fold step.
    #[test]
    fn standalone_verification_reads_an_associative_application_as_a_fold() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortA{} []
                sort SortB{} []
                symbol a{}() : SortA{} [constructor{}(), functional{}()]
                symbol b{}() : SortB{} [constructor{}(), functional{}()]
                symbol pair{}(SortA{}, SortA{}) : SortA{} [constructor{}(), functional{}()]
                symbol push{}(SortA{}, SortB{}) : SortA{} [constructor{}(), functional{}()]
                symbol one{}(SortA{}) : SortA{} [constructor{}(), functional{}()]
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let verify = |source: &str| {
            let pattern = parse_pattern(source).expect("pattern should parse");
            definition
                .verify_standalone_pattern(&pattern, &[])
                .and_then(|admitted| admitted.internalize_term())
                .map_err(|error| error.to_string())
        };

        for source in [
            r"\left-assoc{}(pair{}(a{}()))",
            r"\left-assoc{}(pair{}(a{}(), a{}()))",
            r"\left-assoc{}(pair{}(a{}(), a{}(), a{}()))",
            r"\right-assoc{}(pair{}(a{}(), a{}(), a{}()))",
            r"\left-assoc{}(push{}(a{}(), b{}(), b{}()))",
        ] {
            verify(source).unwrap_or_else(|error| panic!("{source}: {error}"));
        }
        for (source, message) in [
            (
                r"\right-assoc{}(push{}(a{}(), b{}(), b{}()))",
                "Expecting sort SortA{} but got SortB{}.",
            ),
            (
                r"\left-assoc{}(one{}(a{}()))",
                "Associative application needs a binary head, but 'one' takes 1 operands.",
            ),
        ] {
            let error = verify(source).expect_err(source);
            assert!(error.contains(message), "{source}: {error}");
        }
    }

    fn predicate_floating_definition() -> BackendDefinition {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortToken{} [hasDomainValues{}()]
                sort SortK{} []
                symbol item{}(SortToken{}) : SortK{} [constructor{}()]
                symbol cell{}(SortK{}) : SortK{} [constructor{}()]
            endmodule []
        "#})
        .expect("predicate-floating definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("predicate-floating definition should internalize")
    }

    fn nested_predicate_pattern() -> kore::Pattern {
        parse_pattern(indoc! {r#"
            cell{}(
                \and{SortK{}}(
                    item{}(\dv{SortToken{}}("2")),
                    \equals{SortToken{}, SortK{}}(
                        \dv{SortToken{}}("3"),
                        X:SortToken{}
                    )
                )
            )
        "#})
        .expect("nested predicate pattern should parse")
    }

    #[test]
    fn floats_predicates_under_constructors_into_rule_constraints() {
        let definition = predicate_floating_definition();
        let pattern = definition
            .internalize_pattern(&nested_predicate_pattern(), &[])
            .expect("nested predicates should float to the pattern condition");

        assert_eq!(pattern.constraints.len(), 1);
        let TermKind::Application {
            symbol, arguments, ..
        } = pattern.term.kind()
        else {
            panic!("expected outer cell application: {:?}", pattern.term);
        };
        assert_eq!(symbol.name.as_ref(), "cell");
        assert_eq!(arguments.len(), 1);
        assert!(matches!(
            arguments[0].kind(),
            TermKind::Application { symbol, .. } if symbol.name.as_ref() == "item"
        ));
    }

    #[test]
    fn rejects_floated_predicates_at_pure_term_entry_points() {
        let error = predicate_floating_definition()
            .internalize_term(&nested_predicate_pattern(), &[])
            .expect_err("a pure term boundary must not discard floated predicates");

        assert_eq!(
            format!("{error}"),
            "predicate in term position (1 floated conjuncts) where a term is required"
        );
    }

    #[test]
    fn keeps_term_conjunctions_as_and_terms() {
        let definition = predicate_floating_definition();
        let syntax = parse_pattern(indoc! {r#"
            \and{SortToken{}}(
                \dv{SortToken{}}("2"),
                \dv{SortToken{}}("3")
            )
        "#})
        .expect("term conjunction should parse");

        let term = definition
            .internalize_term(&syntax, &[])
            .expect("two term components stay a term conjunction");
        assert!(matches!(term.kind(), TermKind::And(..)));
    }

    fn disjunction_definition(sentences: &str) -> Result<BackendDefinition, DefinitionError> {
        let source = format!(
            r#"[]
            module MAIN
                sort SortS{{}} []
                symbol a{{}}() : SortS{{}} [constructor{{}}()]
                symbol b{{}}() : SortS{{}} [constructor{{}}()]
                symbol c{{}}() : SortS{{}} [constructor{{}}()]
                symbol box{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()]
                alias weakAlwaysFinally{{S}}(S) : S
                    where weakAlwaysFinally{{S}}(@X:S) := @X:S []
                {sentences}
            endmodule []"#
        );
        BackendDefinition::internalize(
            &parse_definition(&source).expect("disjunction definition should parse"),
            "MAIN",
        )
    }

    #[test]
    fn splits_lhs_disjunctions_into_one_rule_per_disjunct() {
        let definition = disjunction_definition(
            r#"axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(
                    box{}(\or{SortS{}}(a{}(), b{}())),
                    \top{SortS{}}()
                ),
                c{}()
            ) [label{}("split-lhs")]"#,
        )
        .expect("term disjunctions on rewrite LHSs should split");

        let rules = definition
            .rewrite_theory
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .collect::<Vec<_>>();
        assert_eq!(rules.len(), 2);
        assert!(
            rules
                .iter()
                .all(|rule| rule.attributes.unique_id == "split-lhs")
        );
    }

    #[test]
    fn internalizes_rhs_disjunctions_without_splitting_the_source_rule() {
        let definition = disjunction_definition(
            r#"axiom{} \rewrites{SortS{}}(
                \and{SortS{}}(c{}(), \top{SortS{}}()),
                \or{SortS{}}(a{}(), b{}())
            ) [label{}("split-rhs")]"#,
        )
        .expect("term disjunctions on rewrite RHSs should internalize");

        let rule_count = definition
            .rewrite_theory
            .values()
            .flat_map(BTreeMap::values)
            .map(Vec::len)
            .sum::<usize>();
        assert_eq!(rule_count, 1);
    }

    #[test]
    fn splits_claim_lhs_disjunctions_into_several_claims() {
        let definition = disjunction_definition(
            r#"claim{} \implies{SortS{}}(
                \or{SortS{}}(a{}(), b{}()),
                weakAlwaysFinally{SortS{}}(c{}())
            ) [label{}("split-claim"), all-path{}()]"#,
        )
        .expect("term disjunctions on claim LHSs should split");

        assert_eq!(definition.reachability_claims.len(), 2);
        assert!(
            definition
                .reachability_claims
                .iter()
                .all(|claim| claim.attributes.unique_id == "split-claim")
        );
    }

    #[test]
    fn nested_initial_disjunctions_expand_but_single_pattern_entry_rejects_them() {
        let definition = disjunction_definition("").expect("control definition should load");
        let syntax = parse_pattern(r#"box{}(\or{SortS{}}(a{}(), b{}()))"#)
            .expect("nested initial disjunction should parse");

        let alternatives = definition
            .internalize_disjunction(&syntax, &[])
            .expect("nested initial disjunction should distribute");
        assert_eq!(alternatives.len(), 2);

        let error = definition
            .internalize_pattern(&syntax, &[])
            .expect_err("a single-pattern boundary must reject a term disjunction");
        assert!(
            format!("{error:?}").contains("TermDisjunction"),
            "{error:?}"
        );
    }

    fn definition() -> BackendDefinition {
        let syntax = parse_definition(indoc! {r#"
            []
            module BASE
                sort SortKey{} []
                sort SortValue{} []
                sort SortBox{S} []
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(dot{}()), element{}(item{}()), concat{}(concat{}())]
                hooked-symbol dot{}() : SortMap{} [function{}(), functional{}(), hook{}("MAP.unit")]
                hooked-symbol item{}(SortKey{}, SortValue{}) : SortMap{}
                    [function{}(), functional{}(), hook{}("MAP.element")]
                hooked-symbol concat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), assoc{}(), hook{}("MAP.concat")]
                symbol value{}() : SortValue{} [constructor{}()]
                symbol wrap{}(SortValue{}) : SortValue{} [constructor{}()]
                symbol injectiveFunction{}(SortValue{}) : SortValue{}
                    [function{}(), total{}(), injective{}()]
                symbol box{S}(S) : SortBox{S} [constructor{}()]
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R}
                    \exists{R}(
                        Val:SortValue{},
                        \equals{SortValue{}, R}(
                            Val:SortValue{},
                            inj{SortKey{}, SortValue{}}(From:SortKey{})
                        )
                    )
                    [subsort{SortKey{}, SortValue{}}()]
            endmodule []
            module MAIN
                import BASE []
                symbol key{}() : SortKey{} [constructor{}()]
                axiom{}
                    \rewrites{SortValue{}}(
                        \and{SortValue{}}(
                            wrap{}(X:SortValue{}),
                            \equals{SortValue{}, SortValue{}}(X:SortValue{}, value{}())
                        ),
                        \exists{SortValue{}}(
                            Y:SortValue{},
                            \and{SortValue{}}(
                                wrap{}(Y:SortValue{}),
                                \equals{SortValue{}, SortValue{}}(Y:SortValue{}, X:SortValue{})
                            )
                        )
                    )
                    [label{}("kept-for-rule-internalization")]
            endmodule []
        "#})
        .expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    fn overload_definition() -> BackendDefinition {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortS{} []
                symbol A{}() : SortS{} [constructor{}()]
                symbol B{}() : SortS{} [constructor{}()]
                symbol C{}() : SortS{} [constructor{}()]
                symbol D{}() : SortS{} [constructor{}()]
                symbol E{}() : SortS{} [constructor{}()]
                axiom{} \equals{SortS{}, SortS{}}(D{}(), B{}())
                    [symbol-overload{}(D{}(), B{}())]
                axiom{} \equals{SortS{}, SortS{}}(D{}(), C{}())
                    [symbol-overload{}(D{}(), C{}())]
                axiom{} \equals{SortS{}, SortS{}}(B{}(), A{}())
                    [symbol-overload{}(B{}(), A{}())]
                axiom{} \equals{SortS{}, SortS{}}(C{}(), A{}())
                    [symbol-overload{}(C{}(), A{}())]
            endmodule []
        "#})
        .expect("overload definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("overload definition should internalize")
    }

    #[test]
    fn model_predicates_require_an_atomic_ml_condition() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            endmodule []"#,
        )
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let term_only =
            parse_pattern(r"\and{SortBool{}}(\not{SortBool{}}(X:SortBool{}), X:SortBool{})")
                .unwrap();
        let predicate = parse_pattern(
            r"\equals{SortBool{}, SortBool{}}(\not{SortBool{}}(\top{SortBool{}}()), \bottom{SortBool{}}())",
        )
        .unwrap();
        // `Bool ∖ {X} = {X}` equates two sets of Boolean values, which no backend predicate
        // states.
        let set_equality = parse_pattern(
            r"\equals{SortBool{}, SortBool{}}(\not{SortBool{}}(X:SortBool{}), X:SortBool{})",
        )
        .unwrap();

        assert_eq!(
            definition.internalize_model_predicate(&term_only, &[]),
            Ok(None)
        );
        assert!(matches!(
            definition.internalize_model_predicate(&predicate, &[]),
            Ok(Some((crate::rule::Predicate::Iff(..), _)))
        ));
        assert_eq!(
            definition.internalize_model_predicate(&set_equality, &[]),
            Err(DefinitionError::UnstatedDefinedness(
                UnstatedDefinedness::TermReadAsPredicate
            ))
        );
    }

    #[test]
    fn resolves_transitive_module_scope_and_subsorts() {
        let definition = definition();
        assert_eq!(
            definition.modules,
            BTreeSet::from([Name::from("BASE"), Name::from("MAIN")])
        );
        assert!(definition.sorts.contains_key("SortBox"));
        assert!(definition.symbols.contains_key("key"));
        assert_eq!(definition.axioms.len(), 2);
        assert_eq!(definition.classified_axioms.len(), 1);
        let priorities = definition
            .rewrite_theory
            .get(&crate::rule::TermIndex::Symbol("wrap".into()))
            .expect("rewrite should be indexed by its head symbol");
        let rule = &priorities[&50][0];
        assert_eq!(rule.requires.len(), 1);
        assert_eq!(rule.ensures.len(), 1);
        assert!(
            rule.lhs
                .attributes()
                .variables
                .iter()
                .any(|variable| variable.name.as_ref() == "Rule#X")
        );
        assert_eq!(
            rule.existentials
                .iter()
                .map(|variable| variable.name.as_ref())
                .collect::<Vec<_>>(),
            vec!["Ex#Y"]
        );
        assert_eq!(
            definition
                .sort_graph
                .check_subsort(&Sort::simple("SortKey"), &Sort::simple("SortValue")),
            Ok(true)
        );
    }

    #[test]
    fn validates_and_instantiates_parametric_symbol_sorts() {
        let definition = definition();
        let pattern = parse_pattern("box{SortValue{}}(value{}())").expect("pattern should parse");
        let term = definition
            .internalize_term(&pattern, &[])
            .expect("term should internalize");
        assert_eq!(
            term.sort(),
            Sort::application("SortBox", vec![Sort::simple("SortValue")])
        );
    }

    #[test]
    fn preserves_injective_symbol_metadata() {
        let definition = definition();

        // The declaration keeps `injective` as written, and the role does not read it (kk:t493
        // does not reach a function without `anywhere`): it is that of `item`, a declared
        // function without the attribute.
        let injective = &definition.symbols["injectiveFunction"].attributes;
        assert!(injective.declaration().injective);
        assert!(
            !definition.symbols["item"]
                .attributes
                .declaration()
                .injective
        );
        assert_eq!(
            injective.head_role(),
            HeadRole::Function {
                declared: true,
                refutable_arguments: true
            }
        );
        assert_eq!(
            definition.symbols["item"].attributes.head_role(),
            injective.head_role()
        );
        assert_eq!(
            definition.symbols["wrap"].attributes.head_role(),
            HeadRole::FreeConstructor
        );
    }

    #[test]
    fn internalizes_the_transitive_symbol_overload_graph() {
        let definition = overload_definition();
        let a = Name::from("A");
        let b = Name::from("B");
        let c = Name::from("C");
        let d = Name::from("D");
        let e = Name::from("E");

        assert!(definition.overloads.is_overloaded(&a));
        assert!(definition.overloads.is_overloaded(&d));
        assert!(!definition.overloads.is_overloaded(&e));
        assert!(definition.overloads.is_overloading(&d, &a));
        assert!(!definition.overloads.is_overloading(&a, &d));
        assert_eq!(
            definition.overloads.common_overloads(&a, &a),
            BTreeSet::from([b, c, d.clone()])
        );
        assert_eq!(
            definition
                .overloads
                .common_overloads(&Name::from("B"), &Name::from("C")),
            BTreeSet::from([d])
        );
    }

    #[test]
    fn rejects_cyclic_symbol_overloads() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortS{} []
                symbol A{}() : SortS{} [constructor{}()]
                symbol B{}() : SortS{} [constructor{}()]
                axiom{} \equals{SortS{}, SortS{}}(A{}(), B{}())
                    [symbol-overload{}(A{}(), B{}())]
                axiom{} \equals{SortS{}, SortS{}}(B{}(), A{}())
                    [symbol-overload{}(B{}(), A{}())]
            endmodule []
        "#})
        .expect("cyclic overload definition should parse");

        assert!(matches!(
            BackendDefinition::internalize(&syntax, "MAIN"),
            Err(DefinitionError::MalformedAttribute(message))
                if message.contains("cycle")
        ));
    }

    #[test]
    fn canonicalizes_collection_symbol_applications() {
        let definition = definition();
        let pattern = parse_pattern("concat{}(item{}(key{}(), value{}()), REST:SortMap{})")
            .expect("pattern should parse");
        let term = definition
            .internalize_term(&pattern, &[])
            .expect("term should internalize");

        let TermKind::Map {
            definition,
            entries,
            rest,
        } = term.kind()
        else {
            panic!("expected internal map, found {term:?}");
        };
        assert_eq!(definition.map_sort.as_ref(), "SortMap");
        assert_eq!(entries.len(), 1);
        assert!(matches!(
            rest.as_ref().map(Term::kind),
            Some(TermKind::Variable(Variable { name, .. })) if name.as_ref() == "REST"
        ));
    }

    /// Two modules importing each other: the first imports a later module, which breaks the import
    /// order (definition 6a), so a whole-text load is refused with that violation. A module sent
    /// as an RPC `add-module` to a session over that text, whose load keeps its own error, reaches
    /// the load's cycle check through its import, which names the cycle's path. The same two
    /// modules in import order load (the contrast).
    #[test]
    fn rejects_import_cycles_with_the_cycle_path() {
        use k_rust_kore::kore::validity::Condition;
        let syntax = parse_definition(indoc! {"
            []
            module A
                import B []
            endmodule []
            module B
                import A []
            endmodule []
        "})
        .expect("definition should parse");

        let Err(DefinitionError::Invalid(violation)) = BackendDefinition::internalize(&syntax, "A")
        else {
            panic!("the text is refused as invalid");
        };
        assert_eq!(violation.condition, Condition::ImportNotEarlier);
        assert_eq!(violation.condition.entry(), "kk:t415-import-order");
        assert_eq!(
            (
                violation.module.as_str(),
                violation.module_position,
                violation.sentence
            ),
            ("A", 0, Some(0))
        );

        let added = "module ADDED import A [] endmodule []";
        let mut session = crate::session::BackendSession::new(syntax, "A");
        let module = k_rust_kore::kore::parser::parse_module(added).expect("module should parse");
        let Err(crate::session::SessionError::InvalidText { error, violation }) =
            session.add_module(added, module, false)
        else {
            panic!("the added module is refused with the load's error");
        };
        assert_eq!(
            *error,
            DefinitionError::ImportCycle(vec!["A".into(), "B".into(), "A".into()])
        );
        assert_eq!(violation.condition, Condition::ImportNotEarlier);

        let ordered = parse_definition(indoc! {"
            []
            module B
            endmodule []
            module A
                import B []
            endmodule []
        "})
        .expect("definition should parse");
        BackendDefinition::internalize(&ordered, "A").expect("modules in import order load");
    }

    #[test]
    fn rejects_term_sort_mismatches() {
        let definition = definition();
        let pattern = parse_pattern("box{SortKey{}}(value{}())").expect("pattern should parse");

        assert!(matches!(
            definition.internalize_term(&pattern, &[]),
            Err(DefinitionError::IncorrectArgumentSort {
                symbol,
                index: 0,
                expected,
                actual,
            }) if symbol == "box"
                && *expected == crate::externalize::sort(&Sort::simple("SortKey"))
                && *actual == crate::externalize::sort(&Sort::simple("SortValue"))
        ));
    }

    #[test]
    fn validates_application_shape_before_internalizing_children() {
        let definition = definition();
        let pattern = parse_pattern("box{SortKey{}}(box{SortKey{}}(value{}()), value{}())")
            .expect("pattern should parse");

        assert_eq!(
            definition.internalize_term(&pattern, &[]).unwrap_err(),
            DefinitionError::WrongSymbolArity {
                symbol: "box".into(),
                expected: 1,
                actual: 2,
            }
        );
    }

    #[test]
    fn rejects_injections_between_unrelated_sorts() {
        let definition = definition();
        let pattern =
            parse_pattern("inj{SortValue{}, SortKey{}}(key{}())").expect("pattern should parse");

        assert_eq!(
            definition.internalize_term(&pattern, &[]).unwrap_err(),
            DefinitionError::NotSubsort {
                source: Box::new(crate::externalize::sort(&Sort::simple("SortValue"))),
                target: Box::new(crate::externalize::sort(&Sort::simple("SortKey"))),
            }
        );
    }

    #[test]
    fn dead_rewrite_injection_is_not_loaded() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortA{} []
                sort SortB{} []
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{}
                    \rewrites{SortB{}}(
                        \and{SortB{}}(
                            inj{SortA{}, SortB{}}(X:SortA{}),
                            \top{SortB{}}()
                        ),
                        inj{SortA{}, SortB{}}(X:SortA{})
                    ) []
            endmodule []
        "#})
        .expect("definition should parse");

        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("dead matched injection should not load a rewrite rule");
        assert!(definition.rewrite_theory.is_empty());
    }

    #[test]
    fn expands_parametric_aliases_without_treating_them_as_symbols() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortValue{} []
                symbol value{}() : SortValue{} [constructor{}()]
                alias identity{S}(S) : S
                    where identity{S}(X:S) := X:S []
            endmodule []
        "#})
        .expect("definition should parse");

        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("alias definition should internalize");
        assert!(!definition.symbols.contains_key("identity"));
        let application = parse_pattern("identity{SortValue{}}(value{}())")
            .expect("alias application should parse");
        assert_eq!(
            definition.internalize_term(&application, &[]).unwrap(),
            definition
                .internalize_term(&parse_pattern("value{}()").unwrap(), &[])
                .unwrap()
        );
    }

    #[test]
    fn expands_aliases_before_classifying_rewrite_axioms() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortValue{} []
                sort SortState{} []
                symbol value{}() : SortValue{} [constructor{}()]
                symbol state{}(SortValue{}) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                alias stateAlias{}(SortValue{}) : SortState{}
                    where stateAlias{}(X:SortValue{}) := state{}(X:SortValue{}) []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        stateAlias{}(value{}()),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("aliased-rewrite")]
            endmodule []
        "#})
        .expect("aliased rewrite definition should parse");

        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("aliased rewrite should internalize");
        let rules = definition
            .rewrite_theory
            .values()
            .flat_map(|groups| groups.values())
            .flatten()
            .collect::<Vec<_>>();
        let [rule] = rules.as_slice() else {
            panic!("expected one expanded rewrite rule, found {rules:?}");
        };
        assert_eq!(
            rule.lhs,
            definition
                .internalize_term(&parse_pattern("state{}(value{}())").unwrap(), &[])
                .unwrap()
        );
    }

    /// A module of `aliases` chained as `al{i}(X) := pair(al{i+1}(X), al{i+1}(X))`, so that
    /// `al0` unfolds to `2^aliases` occurrences of its argument, and of `axioms`.
    fn doubling_alias_chain(aliases: usize, axioms: &str) -> kore::Definition {
        let mut source = String::from(indoc! {r#"
            []
            module MAIN
                sort S{} []
                symbol pair{}(S{}, S{}) : S{} [constructor{}()]
                symbol a{}() : S{} [constructor{}()]
        "#});
        for index in 0..aliases {
            let body = if index + 1 == aliases {
                "pair{}(X:S{}, X:S{})".to_owned()
            } else {
                let next = index + 1;
                format!("pair{{}}(al{next}{{}}(X:S{{}}), al{next}{{}}(X:S{{}}))")
            };
            source.push_str(&format!(
                "    alias al{index}{{}}(S{{}}) : S{{}} where al{index}{{}}(X:S{{}}) := {body} []\n"
            ));
        }
        source.push_str(axioms);
        source.push_str("endmodule []\n");
        parse_definition(&source).expect("the chain should parse")
    }

    /// Alias unfolding can be exponential in the definition: a module of a few kilobytes can
    /// imply an unfolding of 2^64 nodes. Loading measures the aliases without unfolding them, and
    /// refuses the axioms or request patterns whose unfolding would be too large to build.
    #[test]
    fn refuses_alias_unfoldings_too_large_to_use_before_building_them() {
        // The aliases alone load: what an alias unfolds to depends on what it is applied to.
        let definition = BackendDefinition::internalize(&doubling_alias_chain(64, ""), "MAIN")
            .expect("the chain should load");
        let pattern = parse_pattern("al0{}(a{}())").unwrap();
        assert!(matches!(
            definition.internalize_pattern(&pattern, &[]),
            Err(DefinitionError::AliasUnfoldingTooLarge { .. })
        ));
        assert!(matches!(
            BackendDefinition::internalize(
                &doubling_alias_chain(64, "axiom{} \\equals{S{}, S{}}(a{}(), al0{}(a{}())) []\n"),
                "MAIN"
            ),
            Err(DefinitionError::AliasUnfoldingTooLarge { .. })
        ));

        // `al0` of an 18-alias chain adds about 2.4 million to an application, within the limit,
        // and twice that is beyond it.
        let axiom = indoc! {r#"
            axiom{} \rewrites{S{}}(
                \and{S{}}(pair{}(al0{}(X:S{}), al0{}(X:S{})), \top{S{}}()),
                a{}()
            ) []
        "#};
        assert!(matches!(
            BackendDefinition::internalize(&doubling_alias_chain(18, axiom), "MAIN"),
            Err(DefinitionError::AliasUnfoldingTooLarge { .. })
        ));
        let definition = BackendDefinition::internalize(&doubling_alias_chain(18, ""), "MAIN")
            .expect("the chain should load");
        let pattern = parse_pattern("pair{}(al0{}(X:S{}), al0{}(X:S{}))").unwrap();
        assert!(matches!(
            definition.internalize_pattern(&pattern, &[]),
            Err(DefinitionError::AliasUnfoldingTooLarge { .. })
        ));
    }

    /// A closed alias applied by many axioms unfolds to a copy of its body at each application,
    /// here a condition every rule shares: an unfolding that grows with the product of the axioms
    /// and the body, not exponentially. A definition whose axioms add more than the floor
    /// `UNFOLDING_LIMIT` (12 copies of a body of about 360,000 units), but less than
    /// `UNFOLDING_FACTOR` times the definition's own size, loads.
    #[test]
    fn loads_a_closed_alias_applied_by_many_axioms_beyond_the_floor() {
        const DISJUNCTS: usize = 40_000;
        const RULES: usize = 12;
        let mut source = String::from(indoc! {r#"
            []
            module MAIN
                sort S{} []
                symbol pair{}(S{}, S{}) : S{} [constructor{}()]
                symbol a{}() : S{} [constructor{}()]
        "#});
        let body = vec![r"\equals{S{}, S{}}(a{}(), a{}())"; DISJUNCTS].join(", ");
        source.push_str(&format!(
            "    alias earlier{{}}() : S{{}} where earlier{{}}() := \\or{{S{{}}}}({body}) []\n"
        ));
        for rule in 0..RULES {
            source.push_str(&format!(
                "    axiom{{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(earlier{{}}(), pair{{}}(X:S{{}}, a{{}}())), a{{}}()) [label{{}}(\"later{rule}\")]\n"
            ));
        }
        source.push_str("endmodule []\n");
        let definition = parse_definition(&source).expect("the definition should parse");

        let loaded = BackendDefinition::internalize(&definition, "MAIN")
            .expect("an unfolding within a multiple of the definition's size should load");
        assert_eq!(loaded.classified_axioms().len(), RULES);
    }

    /// A definition's budget is `UNFOLDING_FACTOR` times its own size as written, each axiom,
    /// claim, and alias body counted once, and no more: one axiom that applies a closed alias of
    /// about 360,000 units 40 times, more than 32 times the definition's size, is refused before
    /// anything is built, with exactly that budget available.
    #[test]
    fn refuses_a_definition_whose_unfolding_exceeds_a_multiple_of_its_size() {
        const DISJUNCTS: usize = 40_000;
        const APPLICATIONS: usize = 40;
        let mut source = String::from(indoc! {r#"
            []
            module MAIN
                sort S{} []
                symbol pair{}(S{}, S{}) : S{} [constructor{}()]
                symbol a{}() : S{} [constructor{}()]
        "#});
        let body = vec!["pair{}(a{}(), a{}())"; DISJUNCTS].join(", ");
        source.push_str(&format!(
            "    alias earlier{{}}() : S{{}} where earlier{{}}() := \\or{{S{{}}}}({body}) []\n"
        ));
        let applications = vec!["earlier{}()"; APPLICATIONS].join(", ");
        source.push_str(&format!(
            "    axiom{{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}(\\not{{S{{}}}}(\\or{{S{{}}}}({applications})), pair{{}}(X:S{{}}, a{{}}())), a{{}}()) [label{{}}(\"later\")]\n"
        ));
        source.push_str("endmodule []\n");
        let definition = parse_definition(&source).expect("the definition should parse");
        let written = definition.modules[0]
            .sentences
            .iter()
            .map(|sentence| match sentence {
                kore::Sentence::AliasDeclaration { right, .. } => crate::alias::size(right),
                kore::Sentence::Axiom { pattern, .. } => crate::alias::size(pattern),
                kore::Sentence::Import { .. }
                | kore::Sentence::SortDeclaration { .. }
                | kore::Sentence::SymbolDeclaration { .. }
                | kore::Sentence::Claim { .. } => 0,
            })
            .sum::<u64>();
        let budget = crate::alias::UNFOLDING_FACTOR * written;
        assert!(budget > crate::alias::UNFOLDING_LIMIT);

        match BackendDefinition::internalize(&definition, "MAIN") {
            Err(DefinitionError::AliasUnfoldingTooLarge { added, available }) => {
                assert_eq!(available, budget);
                assert!(added > available);
            }
            Ok(_) => panic!("an unfolding beyond a multiple of the definition's size loaded"),
            Err(error) => panic!("unexpected error: {error:?}"),
        }
    }

    /// An alias argument that the alias keeps no copy of is not unfolded at all: an axiom and a
    /// request that wrap the 64-alias chain in `drop`, which ignores its parameter, or in
    /// `shadow`, which only uses it under a binder that shadows it, load and internalize at
    /// once, and so does an alias whose body drops an application of the chain.
    #[test]
    fn alias_arguments_that_are_dropped_are_never_unfolded() {
        let aliases = indoc! {r#"
            alias drop{}(S{}) : S{} where drop{}(X:S{}) := a{}() []
            alias shadow{}(S{}) : S{} where shadow{}(X:S{}) := \exists{S{}}(X:S{}, X:S{}) []
            alias hide{}(S{}) : S{} where hide{}(X:S{}) := drop{}(al0{}(X:S{})) []
        "#};
        for applied in ["drop{}(al0{}(X:S{}))", "hide{}(X:S{})"] {
            let axiom = format!(
                "axiom{{}} \\rewrites{{S{{}}}}(\\and{{S{{}}}}({applied}, \\top{{S{{}}}}()), a{{}}()) []\n"
            );
            BackendDefinition::internalize(
                &doubling_alias_chain(64, &format!("{aliases}{axiom}")),
                "MAIN",
            )
            .unwrap_or_else(|error| panic!("{applied}: {error}"));
        }
        let definition = BackendDefinition::internalize(&doubling_alias_chain(64, aliases), "MAIN")
            .expect("the chain should load");
        let pattern = parse_pattern("drop{}(al0{}(a{}()))").unwrap();
        assert!(definition.internalize_pattern(&pattern, &[]).is_ok());
        // `\exists{S{}}(X:S{}, X:S{})` is no term, and its body, a term of sort `S`, is no
        // predicate, which internalization refuses once unfolded.
        let pattern = parse_pattern("shadow{}(al0{}(a{}()))").unwrap();
        assert!(matches!(
            definition.internalize_pattern(&pattern, &[]),
            Err(DefinitionError::RulePattern(
                RulePatternError::NonBoolTermAsPredicate { .. }
            ))
        ));
    }

    #[test]
    fn rejects_recursive_alias_expansion_with_the_cycle() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortValue{} []
                symbol value{}() : SortValue{} [constructor{}()]
                alias loop{}(SortValue{}) : SortValue{}
                    where loop{}(X:SortValue{}) := loop{}(X:SortValue{}) []
            endmodule []
        "#})
        .expect("recursive alias definition should parse");
        assert_eq!(
            BackendDefinition::internalize(&syntax, "MAIN").unwrap_err(),
            DefinitionError::AliasCycle(vec!["loop".into(), "loop".into()])
        );
    }

    #[test]
    fn implication_patterns_reject_aliases_and_macros() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortValue{} []
                symbol value{}() : SortValue{} [constructor{}()]
                symbol macroValue{}() : SortValue{} [constructor{}(), macro{}()]
                alias identity{}(SortValue{}) : SortValue{}
                    where identity{}(X:SortValue{}) := X:SortValue{} []
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");

        for (source, expected) in [
            (
                "identity{}(value{}())",
                DefinitionError::MacroOrAliasInImplication("identity".into()),
            ),
            (
                "macroValue{}()",
                DefinitionError::MacroOrAliasInImplication("macroValue".into()),
            ),
        ] {
            let pattern = parse_pattern(source).expect("pattern should parse");
            let symbol = match &expected {
                DefinitionError::MacroOrAliasInImplication(symbol) => symbol.clone(),
                _ => unreachable!("the table contains only macro-or-alias failures"),
            };
            let refused = definition
                .validate_executable_pattern(&pattern)
                .unwrap_err();
            // The refusal names the symbol a host must expand before execution.
            assert_eq!(
                refused.to_string(),
                format!(
                    "invalid executable input: macro or alias symbol '{symbol}' survived expansion"
                )
            );
            assert_eq!(
                refused,
                DefinitionError::MacroOrAliasInExecutablePattern(symbol)
            );
            assert_eq!(
                definition
                    .internalize_implication_pattern(&pattern, &[])
                    .unwrap_err(),
                expected
            );
        }

        let pattern = parse_pattern(r#"\and{SortValue{}}(macroValue{}(), identity{}(value{}()))"#)
            .expect("pattern should parse");
        assert_eq!(
            definition.validate_implication_pattern(&pattern),
            Err(DefinitionError::MacroOrAliasInImplication(
                "macroValue".into()
            ))
        );
    }

    #[test]
    fn builds_function_simplification_and_ceil_theories() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortValue{} []
                symbol value{}() : SortValue{} [constructor{}()]
                symbol wrap{}(SortValue{}) : SortValue{} [constructor{}()]
                symbol f{}(SortValue{}) : SortValue{} [function{}()]
                axiom{R}
                    \implies{R}(
                        \and{R}(
                            \top{R}(),
                            \and{R}(
                                \in{SortValue{}, R}(X0:SortValue{}, wrap{}(X:SortValue{})),
                                \top{R}()
                            )
                        ),
                        \equals{SortValue{}, R}(
                            f{}(X0:SortValue{}),
                            \and{SortValue{}}(value{}(), \top{SortValue{}}())
                        )
                    )
                    [label{}("evaluate-f")]
                axiom{R}
                    \implies{R}(
                        \top{R}(),
                        \equals{SortValue{}, R}(
                            f{}(X:SortValue{}),
                            \and{SortValue{}}(X:SortValue{}, \top{SortValue{}}())
                        )
                    )
                    [label{}("simplify-f"), simplification{}()]
                axiom{R}
                    \implies{R}(
                        \top{R}(),
                        \equals{R, R}(
                            \ceil{SortValue{}, R}(f{}(X:SortValue{})),
                            \top{R}()
                        )
                    )
                    [label{}("ceil-f")]
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let index = crate::rule::TermIndex::Symbol("f".into());

        let function = &definition.function_theory[&index][&50][0];
        assert!(
            function
                .lhs
                .attributes()
                .variables
                .iter()
                .any(|variable| variable.name.as_ref() == "Eq#X")
        );
        assert!(definition.simplification_theory.contains_key(&index));
        let ceil = &definition.ceil_theory[&index][&50][0];
        assert!(matches!(
            ceil.rhs,
            crate::rule::RuleRhs::Predicates(ref predicates) if predicates.is_empty()
        ));
    }

    #[test]
    fn source_execution_order_changes_only_the_rewrite_theory() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortValue{} []
                symbol value{}() : SortValue{} [constructor{}()]
                symbol other{}() : SortValue{} [constructor{}()]
                symbol wrap{}(SortValue{}) : SortValue{} [constructor{}()]
                symbol f{}(SortValue{}) : SortValue{} [function{}()]
                axiom{} \rewrites{SortValue{}}(
                    \and{SortValue{}}(value{}(), \top{SortValue{}}()),
                    other{}()
                ) [UNIQUE'Unds'ID{}("rewrite-value")]
                axiom{} \rewrites{SortValue{}}(
                    \and{SortValue{}}(value{}(), \top{SortValue{}}()),
                    wrap{}(other{}())
                ) [UNIQUE'Unds'ID{}("rewrite-wrap")]
                axiom{R}
                    \implies{R}(
                        \and{R}(
                            \top{R}(),
                            \and{R}(
                                \in{SortValue{}, R}(X0:SortValue{}, wrap{}(X:SortValue{})),
                                \top{R}()
                            )
                        ),
                        \equals{SortValue{}, R}(
                            f{}(X0:SortValue{}),
                            \and{SortValue{}}(value{}(), \top{SortValue{}}())
                        )
                    )
                    [label{}("evaluate-f"), UNIQUE'Unds'ID{}("function")]
                axiom{R}
                    \implies{R}(
                        \top{R}(),
                        \equals{SortValue{}, R}(
                            f{}(X:SortValue{}),
                            \and{SortValue{}}(X:SortValue{}, \top{SortValue{}}())
                        )
                    )
                    [label{}("simplify-f"), UNIQUE'Unds'ID{}("simplification"), simplification{}()]
                axiom{R}
                    \implies{R}(
                        \top{R}(),
                        \equals{R, R}(
                            \ceil{SortValue{}, R}(f{}(X:SortValue{})),
                            \top{R}()
                        )
                    )
                    [label{}("ceil-f"), UNIQUE'Unds'ID{}("ceil")]
            endmodule []
        "#})
        .expect("mixed-theory definition should parse");
        let canonical = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("mixed-theory definition should internalize");
        let canonical_order = canonical
            .rewrite_theory
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .map(|rule| rule.attributes.unique_id.clone())
            .collect::<Vec<_>>();
        assert_eq!(canonical_order.len(), 2);
        let requested = canonical_order.iter().rev().cloned().collect::<Vec<_>>();

        let ordered =
            BackendDefinition::internalize_for_source_execution(&syntax, "MAIN", &requested)
                .expect("explicit rewrite order should internalize");
        let ordered_rewrites = ordered
            .rewrite_theory
            .values()
            .flat_map(BTreeMap::values)
            .flatten()
            .map(|rule| rule.attributes.unique_id.clone())
            .collect::<Vec<_>>();

        assert_eq!(ordered_rewrites, requested);
        assert_eq!(ordered.function_theory, canonical.function_theory);
        assert_eq!(
            ordered.simplification_theory,
            canonical.simplification_theory
        );
        assert_eq!(
            ordered.predicate_simplification_theory,
            canonical.predicate_simplification_theory
        );
        assert_eq!(ordered.ceil_theory, canonical.ceil_theory);
        assert_eq!(ordered.claims, canonical.claims);
        assert_eq!(ordered.classified_axioms, canonical.classified_axioms);
    }

    #[test]
    fn internalizes_smt_hooks_and_smtlib_symbol_names() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol absolute{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), smt-hook{}("(ite (< #1 0) (- 0 #1) #1)")]
                symbol opaque{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), smtlib{}("opaque_int")]
                symbol hookWins{}(SortInt{}) : SortInt{}
                    [function{}(), total{}(), smt-hook{}("+"), smtlib{}("ignored")]
                hooked-symbol powmod{}(SortInt{}, SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.powmod"), smt-hook{}("(mod (^ #1 #2) #3)")]
                symbol euclideanPowmod{}(SortInt{}, SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), smt-hook{}("(mod (^ #1 #2) #3)")]
            endmodule []
        "#})
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");

        assert_eq!(
            definition.symbols["absolute"].attributes.smt,
            Some(SmtType::Hook(
                SExpr::parse("(ite (< #1 0) (- 0 #1) #1)").unwrap()
            ))
        );
        assert_eq!(
            definition.symbols["opaque"].attributes.smt,
            Some(SmtType::Lib("opaque_int".into()))
        );
        assert_eq!(
            definition.symbols["hookWins"].attributes.smt,
            Some(SmtType::Hook(SExpr::atom("+")))
        );
        // `^%Int`'s hook is read by its value, the t-division remainder of the power, in place
        // of `domains.md`'s `smt-hook`, SMT-LIB's Euclidean `mod` (kk:t203-int-powmod (5));
        // the same template on a symbol without that hook is read as written.
        assert_eq!(
            definition.symbols["powmod"].attributes.smt,
            Some(SmtType::Hook(crate::smt::power_remainder_encoding()))
        );
        assert_eq!(
            crate::smt::power_remainder_encoding(),
            SExpr::parse("(ite (>= (^ #1 #2) 0) (mod (^ #1 #2) #3) (- (mod (- (^ #1 #2)) #3)))")
                .unwrap()
        );
        assert_eq!(
            definition.symbols["euclideanPowmod"].attributes.smt,
            Some(SmtType::Hook(SExpr::parse("(mod (^ #1 #2) #3)").unwrap()))
        );
    }

    /// A variable name read from KORE is kept verbatim and must be a KORE identifier: patterns
    /// handed over in process (or as binary KORE) cannot spell a marked name of the backend.
    #[test]
    fn variable_names_are_read_verbatim_and_must_be_identifiers() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}(), functional{}()]
            endmodule []
        "#})
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let sort_s = || kore::Sort::Application {
            name: "SortS".into(),
            arguments: Vec::new(),
        };
        let variable = |name: &str, kind| {
            kore::Pattern::Variable(kore::Variable {
                kind,
                name: name.into(),
                sort: sort_s(),
            })
        };
        for (name, kind) in [
            ("Ex-hX-b0", kore::VariableKind::Element),
            ("a-x", kore::VariableKind::Element),
            ("@Rule-hM", kore::VariableKind::Set),
        ] {
            let term = definition
                .internalize_term(&variable(name, kind), &[])
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            let TermKind::Variable(read) = term.kind() else {
                panic!("{name} should read as a variable");
            };
            assert_eq!(read.name.as_ref(), name);
            assert_eq!(read.provenance(), None);
        }
        for (name, kind) in [
            ("Ex#X!0", kore::VariableKind::Element),
            ("Rule#X", kore::VariableKind::Element),
            ("X!apart0", kore::VariableKind::Element),
            ("@M", kore::VariableKind::Element),
            ("M", kore::VariableKind::Set),
            ("@Rule#M", kore::VariableKind::Set),
        ] {
            let error = definition
                .internalize_term(&variable(name, kind), &[])
                .expect_err(name);
            assert!(
                matches!(&error, DefinitionError::VariableName { name: read, .. } if read == name),
                "{name}: {error:?}"
            );
        }
        // A definition carries the same check: its rule variables are marked by the backend.
        let constrained = |term| kore::Pattern::And {
            sort: sort_s(),
            arguments: vec![term, kore::Pattern::Top { sort: sort_s() }],
        };
        let mut syntax = syntax;
        syntax.modules[0].sentences.push(kore::Sentence::Axiom {
            parameters: Vec::new(),
            pattern: Box::new(kore::Pattern::Rewrites {
                sort: sort_s(),
                left: Box::new(constrained(variable("X!0", kore::VariableKind::Element))),
                right: Box::new(constrained(variable("X!0", kore::VariableKind::Element))),
            }),
            attributes: Default::default(),
        });
        let result = BackendDefinition::internalize(&syntax, "MAIN");
        assert!(
            matches!(result, Err(DefinitionError::VariableName { .. })),
            "{:?}",
            result.err()
        );
    }

    /// Every internalized sort is the interned handle of its content, a builtin sort the one
    /// `Sort::builtin` reads, and the sorts table names a builtin sort with the builtin's own name
    /// allocation: comparing two sorts is a pointer comparison, not a reading of their text.
    #[test]
    fn internalized_sorts_are_the_interned_handles() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortFoo{} []
                sort SortBox{S} []
                symbol f{}(SortFoo{}, SortInt{}) : SortFoo{} [constructor{}()]
                symbol g{}(SortFoo{}) : SortInt{} [function{}()]
                symbol box{S}(S) : SortBox{S} [constructor{}()]
            endmodule []
        "#})
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let table = |name: &str| {
            definition
                .sorts()
                .get_key_value(name)
                .map(|(name, _)| name.clone())
                .unwrap()
        };
        let int = Sort::builtin(BuiltinSort::Int);
        assert!(Arc::ptr_eq(&table("SortInt"), int.name()));
        let foo = Sort::simple("SortFoo");

        let symbol = |name: &str| definition.symbols()[name].clone();
        let (f, g, boxed) = (symbol("f"), symbol("g"), symbol("box"));
        assert_eq!(f.argument_sorts[0], foo);
        assert_eq!(f.argument_sorts[1], int);
        assert_eq!(
            f.argument_sorts[1].shared_builtin_index(),
            int.shared_builtin_index()
        );
        assert!(int.shared_builtin_index().is_some());
        assert_eq!(f.result_sort, foo);
        assert_eq!(g.argument_sorts[0], foo);
        assert_eq!(g.result_sort, int);
        let parameter = Sort::variable(boxed.sort_variables[0].clone());
        assert_eq!(boxed.argument_sorts[0], parameter);
        assert_eq!(
            boxed.result_sort,
            Sort::application("SortBox", vec![parameter])
        );

        let pattern = parse_pattern(r#"f{}(X:SortFoo{}, \dv{SortInt{}}("1"))"#).unwrap();
        let term = definition.internalize_term(&pattern, &[]).unwrap();
        let TermKind::Application { arguments, .. } = term.kind() else {
            panic!("{term:?}")
        };
        let TermKind::Variable(variable) = arguments[0].kind() else {
            panic!("{term:?}")
        };
        assert_eq!(variable.sort, foo);
        let TermKind::DomainValue { sort, .. } = arguments[1].kind() else {
            panic!("{term:?}")
        };
        assert_eq!(*sort, int);
    }

    /// The kinds held for the builtin sorts are the sorts table's: `domain_kind` of a builtin
    /// sort, however it is built, equals the table lookup the shortcut skips
    /// (`domain_kind_in`), for builtin sorts the definition declares with and without a hook and
    /// for ones it does not declare.
    #[test]
    fn builtin_domain_kinds_are_the_sort_tables() {
        let syntax = parse_definition(indoc! {r#"
            []
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortBool{} [hasDomainValues{}()]
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                sort SortBytes{} []
                sort SortK{} [hasDomainValues{}()]
            endmodule []
        "#})
        .unwrap();
        let definition = BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        for builtin in BuiltinSort::ALL {
            let shared = Sort::builtin(builtin);
            let built = Sort::simple(builtin.kore_name());
            assert_eq!(shared, built);
            assert!(built.shared_builtin_index().is_some());
            assert_eq!(
                definition.domain_kind(&built),
                domain_kind_in(&definition.sorts, &built),
                "{builtin:?}"
            );
        }
        assert_eq!(
            definition.domain_kind(&Sort::builtin(BuiltinSort::Int)),
            Some(DomainKind::Int)
        );
        assert_eq!(
            definition.domain_kind(&Sort::builtin(BuiltinSort::String)),
            Some(DomainKind::String)
        );
        assert_eq!(
            definition.domain_kind(&Sort::builtin(BuiltinSort::Bytes)),
            None
        );
        // `SortBool` is declared with domain values and no hook: a sort like any other, whose
        // kind is the hook's (kk:t405-hook-attribute D), not its name's. `SortInt`, declared
        // the same way with the hook, is the integers.
        let (int, bool) = (
            Sort::builtin(BuiltinSort::Int),
            Sort::builtin(BuiltinSort::Bool),
        );
        assert_eq!(definition.domain_kind(&bool), Some(DomainKind::Token));
        assert!(definition.reads_as(&int, DomainKind::Int));
        assert!(!definition.reads_as(&bool, DomainKind::Bool));
        assert!(definition.sort_graph().reads_as(&int, DomainKind::Int));
        assert!(!definition.sort_graph().reads_as(&bool, DomainKind::Bool));
    }

    /// FUNCALONE: the marks read from a declaration alone (`functional_axiom_alone`,
    /// `functional_constructor`, `total_with_function`) are set where its attributes are built,
    /// so no load-time reader of the symbol's value count sees them unset: a `functional{}()`
    /// symbol no written one-value sentence speaks of states no one value from the start, and its
    /// one value is kk:t397's reading, asked where a step uses it.
    #[test]
    fn declaration_marks_are_set_where_the_attributes_are_built() {
        let definition = parse_definition(indoc! {r#"
            []
            module MAIN
                sort SortS{} []
                symbol alone{}(SortS{}) : SortS{} [functional{}()]
                symbol ctor{}() : SortS{} [constructor{}(), functional{}()]
                symbol tot{}(SortS{}) : SortS{} [function{}(), total{}()]
                symbol both{}(SortS{}) : SortS{} [function{}(), total{}(), functional{}()]
                symbol part{}(SortS{}) : SortS{} [function{}()]
            endmodule []
        "#})
        .unwrap();
        let built = |wanted: &str, one_value: bool| {
            definition.modules[0]
                .sentences
                .iter()
                .find_map(|sentence| match sentence {
                    kore::Sentence::SymbolDeclaration {
                        symbol, attributes, ..
                    } if symbol.name == wanted => Some(
                        symbol_attributes(
                            wanted,
                            attributes,
                            AlgebraicAxioms::default(),
                            StatedSymbolFacts::new(one_value, false, BTreeSet::new()),
                        )
                        .unwrap(),
                    ),
                    _ => None,
                })
                .unwrap()
        };
        // `functional{}()` alone: marked, and its attributes state no one value.
        let alone = built("alone", false);
        assert!(alone.one_value_rests_on_functional_axiom());
        assert!(!alone.exactly_one_value());
        assert!(alone.owes_definedness());
        assert!(!alone.functional_constructor && !alone.total_declared_with_function());
        // A written one-value sentence (form F1) states the one value: no reading rests on it.
        let stated = built("alone", true);
        assert!(!stated.one_value_rests_on_functional_axiom());
        assert!(stated.exactly_one_value());
        // A constructor declared `functional{}()`: its role gives the one value, and the
        // constructor mark is set.
        let ctor = built("ctor", false);
        assert!(!ctor.one_value_rests_on_functional_axiom());
        assert!(ctor.functional_constructor);
        assert!(ctor.exactly_one_value());
        // `function{}()` beside `total{}()` (kk:t465), with or without `functional{}()`.
        for name in ["tot", "both"] {
            let total = built(name, false);
            assert!(!total.one_value_rests_on_functional_axiom(), "{name}");
            assert!(total.total_declared_with_function(), "{name}");
            assert!(total.exactly_one_value(), "{name}");
        }
        let part = built("part", false);
        assert!(!part.one_value_rests_on_functional_axiom());
        assert!(!part.total_declared_with_function());
    }
}
