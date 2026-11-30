//! This definition-layer algorithm scans or transforms its model in deterministic declaration order.
//! Cost is linear in visited syntax unless its local documentation states another bound; no dedicated counter.
//!
//! The flat, serializable K definition model.

use std::{collections::BTreeMap, fmt, sync::Arc};

use serde_json::Value;

use super::attribute_keys::AttributeKey;
use crate::kast::json::JsonLabel;
use crate::kast::{Label, Sort, Term};
use crate::provenance::{InputAddress, InputAddresses, OriginReceipt, OriginRecord, SourceId};

// String aliases of registry rows, kept for callers that index the map by name.
pub const LOCATION_ATTRIBUTE: &str = AttributeKey::Location.as_str();
pub const SOURCE_ATTRIBUTE: &str = AttributeKey::Source.as_str();
pub const SOURCE_ID_ATTRIBUTE: &str = AttributeKey::SourceId.as_str();
pub const SENTENCE_START_OFFSET_ATTRIBUTE: &str = AttributeKey::SentenceStartOffset.as_str();
pub const SENTENCE_END_OFFSET_ATTRIBUTE: &str = AttributeKey::SentenceEndOffset.as_str();

pub(super) fn is_provenance_only_attribute(key: &str) -> bool {
    AttributeKey::from_name(key).is_some_and(AttributeKey::is_provenance_only)
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Location {
    pub start_line: u32,
    pub start_column: u32,
    pub end_line: u32,
    pub end_column: u32,
}

/// Definition attributes as represented by KAST JSON.
///
/// Values remain JSON values because KAST JSON attribute values are a mixture of
/// strings and typed values, and unknown internal attributes must round-trip.
/// Semantic equality ignores the reserved origin receipt and input-address carrier while
/// [`Self::entries`] continues to expose both to provenance consumers.
#[derive(Default)]
pub struct Attributes {
    entries: BTreeMap<String, Value>,
    // A one-word summary of the well-known keys `entries` holds (`AttributeKey::from_name`):
    // every held key's bit is set, so a key whose bit is clear is absent and is answered without
    // searching the map; a set bit may be shared with another key and only sends the lookup to
    // the map. Every write of `entries` goes through `new`, `insert` and `remove`, which keep it.
    present: KeySet,
    // Generated receipts can contain a module-wide origin set and must remain cheap to carry
    // through the definition clones made by the kompile pipeline; the structured receipt shares
    // that set and renders its JSON form only for consumers of the public map view.
    origin: Option<Arc<OriginReceipt>>,
    // The input sentences this sentence derives from; shared by clones like the receipt.
    inputs: Option<Arc<InputAddresses>>,
}

/// One attribute key whose distinct values cannot be represented by the semantic map.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AttributeConflict {
    pub key: String,
    pub values: Vec<Value>,
}

/// Typed loss report paired with the result of [`Attributes::merge`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AttributeMergeError {
    pub merged: Attributes,
    pub conflicts: Vec<AttributeConflict>,
}

impl std::fmt::Display for AttributeMergeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "attribute merge has {} conflicting key(s): {}",
            self.conflicts.len(),
            self.conflicts
                .iter()
                .map(|conflict| conflict.key.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

impl std::error::Error for AttributeMergeError {}

impl PartialEq for Attributes {
    fn eq(&self, other: &Self) -> bool {
        self.entries
            .iter()
            .filter(|(key, _)| !is_provenance_only_attribute(key))
            .eq(other
                .entries
                .iter()
                .filter(|(key, _)| !is_provenance_only_attribute(key)))
    }
}

impl Eq for Attributes {}

/// A superset of the well-known attribute keys a map holds: key `k` sets bit `k mod 64`.
///
/// One word rather than one bit per key (147 keys would take three words) because every sentence
/// carries an `Attributes`, so each word is resident once per sentence for the whole compile. A
/// sentence holds a handful of keys, so a lookup of an absent key is still almost always answered
/// by a clear bit.
#[derive(Clone, Copy, Default)]
struct KeySet(u64);

impl KeySet {
    fn of_entries(entries: &BTreeMap<String, Value>) -> Self {
        let mut set = Self::default();
        for key in entries.keys() {
            set.note_inserted(key);
        }
        set
    }

    #[inline]
    fn bit(key: AttributeKey) -> u64 {
        1 << (key as usize % 64)
    }

    /// Whether `key` may be held; `false` means it is not.
    #[inline]
    fn may_contain(self, key: AttributeKey) -> bool {
        self.0 & Self::bit(key) != 0
    }

    fn note_inserted(&mut self, name: &str) {
        if let Some(key) = AttributeKey::from_name(name) {
            self.0 |= Self::bit(key);
        }
    }

    /// Restores the summary after `name` left `entries`: its bit is cleared unless a remaining key
    /// shares it.
    fn note_removed(&mut self, name: &str, entries: &BTreeMap<String, Value>) {
        if let Some(key) = AttributeKey::from_name(name) {
            let bit = Self::bit(key);
            if self.0 & bit != 0
                && !entries
                    .keys()
                    .filter_map(|name| AttributeKey::from_name(name))
                    .any(|other| Self::bit(other) == bit)
            {
                self.0 &= !bit;
            }
        }
    }
}

impl Clone for Attributes {
    fn clone(&self) -> Self {
        Self {
            entries: self.entries.clone(),
            present: self.present,
            origin: self.origin.as_ref().map(Arc::clone),
            inputs: self.inputs.as_ref().map(Arc::clone),
        }
    }
}

impl fmt::Debug for Attributes {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Attributes")
            .field("entries", &self.wire_map())
            .finish()
    }
}

/// One wire value of [`Attributes::transient_wire_entries`], rendered only when read.
pub(crate) enum TransientWireValue<'a> {
    Entry(&'a Value),
    Origin(&'a OriginReceipt),
    Inputs(&'a InputAddresses),
}

impl<'a> TransientWireValue<'a> {
    /// The value: borrowed when stored or already rendered, otherwise rendered for the caller.
    pub(crate) fn get(&self) -> std::borrow::Cow<'a, Value> {
        match self {
            Self::Entry(value) => std::borrow::Cow::Borrowed(value),
            Self::Origin(origin) => origin.transient_value(),
            Self::Inputs(inputs) => inputs.transient_value(),
        }
    }
}

impl Attributes {
    pub fn new(mut entries: BTreeMap<String, Value>) -> Self {
        let origin = entries
            .remove(AttributeKey::Origin.as_str())
            .map(|value| Arc::new(OriginReceipt::from_value(value)));
        let mut attributes = Self {
            present: KeySet::of_entries(&entries),
            entries,
            origin,
            inputs: None,
        };
        if let Some(value) = attributes
            .entries
            .remove(AttributeKey::InputAddresses.as_str())
        {
            attributes
                .present
                .note_removed(AttributeKey::InputAddresses.as_str(), &attributes.entries);
            attributes.insert(AttributeKey::InputAddresses.as_str(), value);
        }
        attributes
    }

    /// Iterate over the wire representation, including the compiler-only origin receipt and
    /// input-address carrier.
    ///
    /// The temporary vector is deliberately scoped to this call, but a structured receipt or
    /// carrier caches the rendering it returns on the shared value, which lives as long as any
    /// sentence that carries it; one-off readers in this crate use `transient_wire_entries`.
    pub fn wire_entries(&self) -> impl Iterator<Item = (&str, &Value)> {
        let mut entries = self
            .entries
            .iter()
            .map(|(key, value)| (key.as_str(), value))
            .collect::<Vec<_>>();
        if let Some(origin) = &self.origin {
            let key = AttributeKey::Origin.as_str();
            let index = entries
                .binary_search_by(|(candidate, _)| (*candidate).cmp(key))
                .unwrap_or_else(|index| index);
            entries.insert(index, (key, origin.value()));
        }
        if let Some(inputs) = &self.inputs {
            let key = AttributeKey::InputAddresses.as_str();
            let index = entries
                .binary_search_by(|(candidate, _)| (*candidate).cmp(key))
                .unwrap_or_else(|index| index);
            entries.insert(index, (key, inputs.value()));
        }
        entries.into_iter()
    }

    /// Iterate over the wire representation like [`Self::wire_entries`], for one-off readers:
    /// each value is produced on demand by [`TransientWireValue::get`], and a receipt or carrier
    /// whose JSON form has not been rendered yet is rendered for that call only instead of being
    /// cached on the shared value, which outlives the reader. A reader that filters on the key
    /// first renders nothing for the entries it skips.
    pub(crate) fn transient_wire_entries(
        &self,
    ) -> impl Iterator<Item = (&str, TransientWireValue<'_>)> {
        let mut entries = self
            .entries
            .iter()
            .map(|(key, value)| (key.as_str(), TransientWireValue::Entry(value)))
            .collect::<Vec<_>>();
        if let Some(origin) = &self.origin {
            let key = AttributeKey::Origin.as_str();
            let index = entries
                .binary_search_by(|(candidate, _)| (*candidate).cmp(key))
                .unwrap_or_else(|index| index);
            entries.insert(index, (key, TransientWireValue::Origin(origin)));
        }
        if let Some(inputs) = &self.inputs {
            let key = AttributeKey::InputAddresses.as_str();
            let index = entries
                .binary_search_by(|(candidate, _)| (*candidate).cmp(key))
                .unwrap_or_else(|index| index);
            entries.insert(index, (key, TransientWireValue::Inputs(inputs)));
        }
        entries.into_iter()
    }

    /// Return the complete wire representation as an owned map for serde and callers that need
    /// map operations.
    pub fn wire_map(&self) -> BTreeMap<String, Value> {
        self.wire_entries()
            .map(|(key, value)| (key.to_owned(), value.clone()))
            .collect()
    }

    /// Compatibility map view. New code should prefer [`Self::wire_map`] or [`Self::wire_entries`].
    pub fn entries(&self) -> BTreeMap<String, Value> {
        self.wire_map()
    }

    pub fn get(&self, key: &str) -> Option<&Value> {
        if key == AttributeKey::Origin.as_str() {
            self.origin.as_deref().map(OriginReceipt::value)
        } else if key == AttributeKey::InputAddresses.as_str() && self.inputs.is_some() {
            self.inputs.as_deref().map(InputAddresses::value)
        } else {
            self.entries.get(key)
        }
    }

    pub fn get_str(&self, key: &str) -> Option<&str> {
        self.get(key).and_then(Value::as_str)
    }

    /// Whether a well-known key is present.
    pub fn has(&self, key: AttributeKey) -> bool {
        self.value(key).is_some()
    }

    /// Whether any of the well-known keys is present.
    pub fn has_any(&self, keys: &[AttributeKey]) -> bool {
        keys.iter().any(|key| self.has(*key))
    }

    /// The value of a well-known key: what [`Self::get`] gives for its spelling, without
    /// searching the entries for a key they do not hold.
    ///
    /// Every key is named: `Origin` and `InputAddresses` may be held outside `entries`, so a key
    /// added later must say here where its value is held.
    pub fn value(&self, key: AttributeKey) -> Option<&Value> {
        use AttributeKey as K;
        match key {
            K::Origin => self.origin.as_deref().map(OriginReceipt::value),
            K::InputAddresses => match self.inputs.as_deref() {
                Some(inputs) => Some(inputs.value()),
                None => self.entry(key),
            },
            K::Group
            | K::Label
            | K::AllPath
            | K::OnePath
            | K::Concrete
            | K::Symbolic
            | K::CellCollection
            | K::Token
            | K::Hook
            | K::Comm
            | K::Initializer
            | K::Priority
            | K::Result
            | K::Private
            | K::Public
            | K::Stream
            | K::UnboundVariables
            | K::Circularity
            | K::Trusted
            | K::Depends
            | K::Context
            | K::Cool
            | K::Heat
            | K::NonExecutable
            | K::Owise
            | K::PreservesDefinedness
            | K::SmtLemma
            | K::Anywhere
            | K::Simplification
            | K::Syntactic
            | K::Haskell
            | K::NotLr1
            | K::Locations
            | K::ApplyPriority
            | K::CellName
            | K::Color
            | K::Colors
            | K::Element
            | K::Format
            | K::Index
            | K::Klabel
            | K::Latex
            | K::Multiplicity
            | K::Overload
            | K::Parser
            | K::Prec
            | K::Smtlib
            | K::SmtHook
            | K::TerminatorSymbol
            | K::Type
            | K::Unit
            | K::Update
            | K::WrapElement
            | K::Hybrid
            | K::Seqstrict
            | K::Strict
            | K::Symbol
            | K::Alias
            | K::AliasRec
            | K::Assoc
            | K::Avoid
            | K::Bag
            | K::Binder
            | K::Bracket
            | K::Cell
            | K::Constructor
            | K::Deprecated
            | K::Exit
            | K::FreshGenerator
            | K::Function
            | K::Functional
            | K::Idem
            | K::Impure
            | K::Initial
            | K::Injective
            | K::Internal
            | K::Left
            | K::Macro
            | K::MacroRec
            | K::Maincell
            | K::Memo
            | K::MlBinder
            | K::MlOp
            | K::NonAssoc
            | K::NoEvaluators
            | K::Prefer
            | K::ReturnsUnit
            | K::Right
            | K::Total
            | K::UnparseAvoid
            | K::Unused
            | K::Unobservable
            | K::Anonymous
            | K::BracketLabel
            | K::CellFragment
            | K::CellOptAbsent
            | K::CellSort
            | K::Concat
            | K::ContentStartColumn
            | K::ContentStartLine
            | K::ContentStartOffset
            | K::CoolLike
            | K::Denormal
            | K::Digest
            | K::DummyCell
            | K::FilterElement
            | K::Fresh
            | K::HasDomainValues
            | K::Nat
            | K::NotInjection
            | K::NotLr1Modules
            | K::OriginalPrd
            | K::Predicate
            | K::PrettyPrintWithSortAnnotation
            | K::Priorities
            | K::ProductionClass
            | K::Projection
            | K::RecordPrd
            | K::RecordPrdZero
            | K::RecordPrdOne
            | K::RecordPrdMain
            | K::RecordPrdEmpty
            | K::RecordPrdSubsort
            | K::RecordPrdRepeat
            | K::RecordPrdItem
            | K::Refreshed
            | K::SmtPrelude
            | K::SortClass
            | K::SortParams
            | K::Source
            | K::SourceId
            | K::Location
            | K::SymbolOverload
            | K::SyntaxModule
            | K::TemporaryCellSortDecl
            | K::Terminals
            | K::UniqueId
            | K::UserList
            | K::UserListTerminator
            | K::WithConfig
            | K::SentenceStartOffset
            | K::SentenceEndOffset
            | K::GeneratedRuleSyntax
            | K::BisonParsingOnlySubsort
            | K::LambdaRefutation
            | K::ClaimUnmentionedCounter
            | K::ParseReadings => self.entry(key),
        }
    }

    /// The value `entries` holds for a well-known key, answered from `present` when it is absent.
    fn entry(&self, key: AttributeKey) -> Option<&Value> {
        if self.present.may_contain(key) {
            self.entries.get(key.as_str())
        } else {
            None
        }
    }

    /// The `prec` a production's attributes write where it has an effect: on a token production
    /// only. `prec(_)` has the type `token`, and an attribute is ignored outside the categories
    /// its type names (K user manual, attribute index), so a `prec` written on an ordinary
    /// production gives its keywords no precedence and is `None` here: they are literals that
    /// write no `prec`, which `kk:t432-literal-before-regex` takes ahead of every regex of their
    /// length (`kk:t436-nontoken-prec`, settled).
    pub fn token_precedence(&self) -> Option<&str> {
        if self.has(AttributeKey::Token) {
            self.string(AttributeKey::Prec)
        } else {
            None
        }
    }

    /// The string value of a well-known key; `None` when absent or not a string.
    pub fn string(&self, key: AttributeKey) -> Option<&str> {
        self.value(key).and_then(Value::as_str)
    }

    /// Read a typed K label while accepting the string form emitted by older krust builds.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Value is not a sentence kind; only the listed variants are special here"
    )]
    pub fn label(&self, key: AttributeKey) -> Option<Label> {
        match self.value(key)? {
            Value::String(name) => Some(Label::new(name.clone())),
            value => serde_json::from_value::<JsonLabel>(value.clone())
                .ok()
                .map(Into::into),
        }
    }

    pub fn insert(&mut self, key: impl Into<String>, value: Value) -> Option<Value> {
        let key = key.into();
        if key == AttributeKey::Origin.as_str() {
            self.origin
                .replace(Arc::new(OriginReceipt::from_value(value)))
                .map(receipt_into_value)
        } else if key == AttributeKey::InputAddresses.as_str() {
            // A malformed carrier stays an ordinary entry so the wire form still round-trips;
            // it names no input address.
            let previous = self
                .inputs
                .take()
                .map(|inputs| inputs.value().clone())
                .or_else(|| self.entries.remove(&key));
            self.present.note_removed(&key, &self.entries);
            match InputAddresses::from_value(&value) {
                Some(inputs) => self.inputs = Some(Arc::new(inputs)),
                None => {
                    self.present.note_inserted(&key);
                    self.entries.insert(key, value);
                }
            }
            previous
        } else {
            self.present.note_inserted(&key);
            self.entries.insert(key, value)
        }
    }

    pub fn remove(&mut self, key: &str) -> Option<Value> {
        if key == AttributeKey::Origin.as_str() {
            self.origin.take().map(receipt_into_value)
        } else if key == AttributeKey::InputAddresses.as_str() && self.inputs.is_some() {
            self.inputs.take().map(|inputs| inputs.value().clone())
        } else {
            let removed = self.entries.remove(key);
            self.present.note_removed(key, &self.entries);
            removed
        }
    }

    /// Write a well-known key.
    ///
    /// # Panics
    ///
    /// Panics in debug builds for `total`, `functional`, `constructor` and `injective`.
    /// A user-asserted claim must be written through [`Self::insert`].
    pub fn set(&mut self, key: AttributeKey, value: Value) -> Option<Value> {
        debug_assert!(
            !key.is_emission_claim(),
            "`{}` on a production needs its evidence; use Attributes::declare_total",
            key.as_str()
        );
        self.insert(key.as_str(), value)
    }

    /// Write a well-known key as a bare marker (the empty string K uses for a parameterless key).
    ///
    /// # Panics
    ///
    /// Panics in debug builds for `total`, `functional`, `constructor` and `injective`.
    /// A user-asserted claim must be written through [`Self::insert`].
    pub fn mark(&mut self, key: AttributeKey) -> Option<Value> {
        self.set(key, Value::String(String::new()))
    }

    /// Remove a well-known key.
    pub fn unset(&mut self, key: AttributeKey) -> Option<Value> {
        self.remove(key.as_str())
    }

    /// Build a map from well-known keys.
    ///
    /// # Panics
    ///
    /// Panics in debug builds for `total`, `functional`, `constructor` and `injective`.
    /// A user-asserted claim must be written through [`Self::insert`].
    pub fn from_pairs<I: IntoIterator<Item = (AttributeKey, Value)>>(pairs: I) -> Self {
        Self::new(
            pairs
                .into_iter()
                .map(|(key, value)| {
                    debug_assert!(
                        !key.is_emission_claim(),
                        "`{}` on a production needs its evidence; use Attributes::declare_total",
                        key.as_str()
                    );
                    (key.as_str().to_owned(), value)
                })
                .collect(),
        )
    }

    pub fn is_empty(&self) -> bool {
        self.entries
            .keys()
            .all(|key| is_provenance_only_attribute(key))
    }

    /// Merge attribute sets into one.
    ///
    /// Equal key/value entries survive deduplication. A key given multiple distinct values has
    /// no single merged value, so every value for that key is omitted from the result and the
    /// key is reported as a conflict.
    /// The compiler-only origin receipt is retained only when all present receipts agree and never
    /// creates a semantic merge conflict; the merged attributes carry the union of every input
    /// address in first-occurrence order.
    pub fn merge<'a>(
        attributes: impl IntoIterator<Item = &'a Self>,
    ) -> Result<Self, AttributeMergeError> {
        let mut values = BTreeMap::<String, Vec<Value>>::new();
        let mut origin = None::<Arc<OriginReceipt>>;
        let mut conflicting_origin = false;
        let mut inputs = Self::default();
        for attributes in attributes {
            inputs.union_input_addresses(attributes);
            // Invariant: `values` maps every key of the earlier attribute sets and of the entries before `key` to its distinct values in first-occurrence order; each iteration consumes one entry of `attributes.entries` and scans that key's `candidates` once.
            for (key, value) in &attributes.entries {
                let candidates = values.entry(key.clone()).or_default();
                if !candidates.contains(value) {
                    candidates.push(value.clone());
                }
            }
            if let Some(candidate) = &attributes.origin {
                if origin.as_ref().is_some_and(|existing| {
                    !Arc::ptr_eq(existing, candidate) && existing.as_ref() != candidate.as_ref()
                }) {
                    conflicting_origin = true;
                } else if origin.is_none() {
                    origin = Some(Arc::clone(candidate));
                }
            }
        }
        let mut merged = BTreeMap::new();
        let mut conflicts = Vec::new();
        for (key, mut values) in values {
            if values.len() == 1 {
                merged.insert(key, values.pop().expect("length was one"));
            } else {
                conflicts.push(AttributeConflict { key, values });
            }
        }
        let mut merged = Self::new(merged);
        if !conflicting_origin {
            merged.origin = origin;
        }
        merged.inputs = inputs.inputs;
        if conflicts.is_empty() {
            Ok(merged)
        } else {
            Err(AttributeMergeError { merged, conflicts })
        }
    }

    pub fn source(&self) -> Option<&str> {
        self.string(AttributeKey::Source)
    }

    pub fn source_id(&self) -> Option<SourceId> {
        self.value(AttributeKey::SourceId)?
            .as_u64()
            .and_then(|value| usize::try_from(value).ok())
            .map(SourceId)
    }

    pub fn location(&self) -> Option<Location> {
        let values = self.value(AttributeKey::Location)?.as_array()?;
        let [start_line, start_column, end_line, end_column] = values.as_slice() else {
            return None;
        };
        Some(Location {
            start_line: u32::try_from(start_line.as_u64()?).ok()?,
            start_column: u32::try_from(start_column.as_u64()?).ok()?,
            end_line: u32::try_from(end_line.as_u64()?).ok()?,
            end_column: u32::try_from(end_column.as_u64()?).ok()?,
        })
    }

    pub(crate) fn semantic_entries(&self) -> &BTreeMap<String, Value> {
        &self.entries
    }

    /// Store a structured receipt; its JSON form is rendered only when a map view asks for it.
    pub(crate) fn set_origin_record(&mut self, record: OriginRecord) {
        self.origin = Some(Arc::new(OriginReceipt::from_record(record)));
    }

    pub(crate) fn origin_receipt(&self) -> Option<&OriginReceipt> {
        self.origin.as_deref()
    }

    /// Strict equality used when deciding whether a resolved module can be reused.
    /// Unlike `PartialEq`, this includes provenance-only entries and receipts.
    pub(crate) fn identical(&self, other: &Self) -> bool {
        self.entries == other.entries
            && match (&self.origin, &other.origin) {
                (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left.identical(right),
                (None, None) => true,
                _ => false,
            }
            && match (&self.inputs, &other.inputs) {
                (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
                (None, None) => true,
                _ => false,
            }
    }

    /// The structured receipt written by a kompile pass, if this sentence carries one.
    pub fn origin_record(&self) -> Option<&OriginRecord> {
        self.origin_receipt().and_then(OriginReceipt::record)
    }

    /// The input sentences these attributes' sentence derives from, in first-occurrence order;
    /// empty for a sentence generated without an input author.
    pub fn input_addresses(&self) -> &[InputAddress] {
        self.inputs
            .as_deref()
            .map(InputAddresses::addresses)
            .unwrap_or_default()
    }

    /// The wire form of the input-address carrier, if there is one.
    pub(crate) fn input_addresses_value(&self) -> Option<&Value> {
        self.inputs.as_deref().map(InputAddresses::value)
    }

    /// Replace the input-address carrier; an empty list removes it.
    pub(crate) fn set_input_addresses(&mut self, addresses: Vec<InputAddress>) {
        self.inputs = InputAddresses::new(addresses).map(Arc::new);
    }

    /// Append the input addresses of `source` that these attributes do not carry yet.
    pub(crate) fn union_input_addresses(&mut self, source: &Self) {
        let Some(added) = &source.inputs else {
            return;
        };
        match &self.inputs {
            None => self.inputs = Some(Arc::clone(added)),
            Some(existing) if Arc::ptr_eq(existing, added) => {}
            Some(existing) => {
                if let Some(union) = InputAddresses::union(existing.addresses(), added.addresses())
                {
                    self.inputs = Some(Arc::new(union));
                }
            }
        }
    }

    pub(crate) fn inherit_origin(&mut self, source: &Self) {
        let Some(origin) = &source.origin else {
            return;
        };
        self.origin = Some(Arc::clone(origin));
    }
}

fn receipt_into_value(receipt: Arc<OriginReceipt>) -> Value {
    Arc::try_unwrap(receipt)
        .map(OriginReceipt::into_value)
        .unwrap_or_else(|receipt| receipt.value().clone())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Associativity {
    Left,
    Right,
    NonAssoc,
    Unspecified,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProductionItem {
    NonTerminal {
        sort: Sort,
        name: Option<String>,
    },
    /// A token regex. Its tokens are the matches of `regex`, whatever text surrounds them.
    RegexTerminal {
        regex: String,
    },
    Terminal(String),
}

impl ProductionItem {
    pub fn regex(regex: impl Into<String>) -> Self {
        Self::RegexTerminal {
            regex: regex.into(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Sentence {
    SyntaxSort {
        parameters: Vec<Sort>,
        sort: Sort,
        attributes: Attributes,
    },
    SortSynonym {
        new_sort: Sort,
        old_sort: Sort,
        attributes: Attributes,
    },
    SyntaxLexical {
        name: String,
        regex: String,
        attributes: Attributes,
    },
    Production {
        /// The symbol a term built by this production applies.
        ///
        /// On a `bracket` production the label names only the syntax-module symbol and the
        /// priority and associativity tag: the parsers erase a bracket before a term exists, so a
        /// bracket's label is never a term symbol and is never declared in `definition.kore`.
        label: Option<Label>,
        parameters: Vec<Sort>,
        sort: Sort,
        items: Vec<ProductionItem>,
        attributes: Attributes,
    },
    SyntaxAssociativity {
        associativity: Associativity,
        tags: Vec<String>,
        attributes: Attributes,
    },
    SyntaxPriority {
        priorities: Vec<Vec<String>>,
        attributes: Attributes,
    },
    ContextAlias {
        body: Term,
        requires: Term,
        attributes: Attributes,
    },
    Context {
        body: Term,
        requires: Term,
        attributes: Attributes,
    },
    Rule {
        body: Term,
        requires: Term,
        ensures: Term,
        attributes: Attributes,
    },
    Claim {
        body: Term,
        requires: Term,
        ensures: Term,
        attributes: Attributes,
    },
    Configuration {
        body: Term,
        ensures: Term,
        attributes: Attributes,
    },
    Bubble {
        sentence_type: String,
        contents: String,
        attributes: Attributes,
    },
}

impl Sentence {
    pub fn attributes(&self) -> &Attributes {
        match self {
            Self::SyntaxSort { attributes, .. }
            | Self::SortSynonym { attributes, .. }
            | Self::SyntaxLexical { attributes, .. }
            | Self::Production { attributes, .. }
            | Self::SyntaxAssociativity { attributes, .. }
            | Self::SyntaxPriority { attributes, .. }
            | Self::ContextAlias { attributes, .. }
            | Self::Context { attributes, .. }
            | Self::Rule { attributes, .. }
            | Self::Claim { attributes, .. }
            | Self::Configuration { attributes, .. }
            | Self::Bubble { attributes, .. } => attributes,
        }
    }

    pub fn attributes_mut(&mut self) -> &mut Attributes {
        match self {
            Self::SyntaxSort { attributes, .. }
            | Self::SortSynonym { attributes, .. }
            | Self::SyntaxLexical { attributes, .. }
            | Self::Production { attributes, .. }
            | Self::SyntaxAssociativity { attributes, .. }
            | Self::SyntaxPriority { attributes, .. }
            | Self::ContextAlias { attributes, .. }
            | Self::Context { attributes, .. }
            | Self::Rule { attributes, .. }
            | Self::Claim { attributes, .. }
            | Self::Configuration { attributes, .. }
            | Self::Bubble { attributes, .. } => attributes,
        }
    }

    /// Whether the sentence declares syntax: a sort, a sort synonym, a lexical identifier, a
    /// production, or a priority or associativity relation among productions.
    ///
    /// These sentences, and no others, define a module's grammar. Rules, claims, contexts,
    /// context aliases and configuration declarations state facts about terms of that grammar,
    /// and a bubble is text not yet parsed by it.
    pub fn is_syntax(&self) -> bool {
        matches!(
            self,
            Self::SyntaxSort { .. }
                | Self::SortSynonym { .. }
                | Self::SyntaxLexical { .. }
                | Self::Production { .. }
                | Self::SyntaxAssociativity { .. }
                | Self::SyntaxPriority { .. }
        )
    }

    /// The term-bearing fields of the sentence, indexed by field number (see
    /// [`Sentence::terms`]).
    ///
    /// This function and [`Sentence::term_fields_mut`] are the only places that state which
    /// fields of which sentence kind hold terms; every walker over a sentence's terms reads them,
    /// so a kind cannot be visited by one walker and skipped by another.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn term_fields(&self) -> [Option<&Term>; 3] {
        match self {
            Self::Rule {
                body,
                requires,
                ensures,
                ..
            }
            | Self::Claim {
                body,
                requires,
                ensures,
                ..
            } => [Some(body), Some(requires), Some(ensures)],
            Self::Context { body, requires, .. } | Self::ContextAlias { body, requires, .. } => {
                [Some(body), Some(requires), None]
            }
            Self::Configuration { body, ensures, .. } => [Some(body), Some(ensures), None],
            Self::SyntaxSort { .. }
            | Self::SortSynonym { .. }
            | Self::SyntaxLexical { .. }
            | Self::Production { .. }
            | Self::SyntaxAssociativity { .. }
            | Self::SyntaxPriority { .. }
            | Self::Bubble { .. } => [None, None, None],
        }
    }

    /// The mutable counterpart of [`Sentence::term_fields`], with the same numbering.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn term_fields_mut(&mut self) -> [Option<&mut Term>; 3] {
        match self {
            Self::Rule {
                body,
                requires,
                ensures,
                ..
            }
            | Self::Claim {
                body,
                requires,
                ensures,
                ..
            } => [Some(body), Some(requires), Some(ensures)],
            Self::Context { body, requires, .. } | Self::ContextAlias { body, requires, .. } => {
                [Some(body), Some(requires), None]
            }
            Self::Configuration { body, ensures, .. } => [Some(body), Some(ensures), None],
            Self::SyntaxSort { .. }
            | Self::SortSynonym { .. }
            | Self::SyntaxLexical { .. }
            | Self::Production { .. }
            | Self::SyntaxAssociativity { .. }
            | Self::SyntaxPriority { .. }
            | Self::Bubble { .. } => [None, None, None],
        }
    }

    /// The terms of the sentence with their field numbers, in increasing field order.
    ///
    /// `body` is field 0; `requires` is field 1 of a rule, claim, context or context alias;
    /// `ensures` is field 2 of a rule or claim and field 1 of a configuration. Sort declarations,
    /// sort synonyms, lexical declarations, productions, associativity and priority blocks, and
    /// bubbles have no term fields. Provenance paths and KAST JSON term metadata address a
    /// sentence's term by this number.
    pub fn terms(&self) -> impl Iterator<Item = (u32, &Term)> {
        (0..)
            .zip(self.term_fields())
            .filter_map(|(field, term)| Some((field, term?)))
    }

    /// The mutable counterpart of [`Sentence::terms`], with the same numbering and order.
    pub fn terms_mut(&mut self) -> impl Iterator<Item = (u32, &mut Term)> {
        (0..)
            .zip(self.term_fields_mut())
            .filter_map(|(field, term)| Some((field, term?)))
    }

    /// The term in field `field`, numbered as in [`Sentence::terms`]; `None` when this kind of
    /// sentence has no such field.
    pub fn term(&self, field: u32) -> Option<&Term> {
        let index = usize::try_from(field).ok()?;
        self.term_fields().into_iter().nth(index).flatten()
    }

    /// The mutable counterpart of [`Sentence::term`], with the same numbering.
    pub fn term_mut(&mut self, field: u32) -> Option<&mut Term> {
        let index = usize::try_from(field).ok()?;
        self.term_fields_mut().into_iter().nth(index).flatten()
    }

    /// The subterm a destination path names in this sentence: the path's first entry is a field
    /// numbered as in [`Sentence::terms`], and the rest are steps from that field's term, resolved
    /// by [`Term::at_path`]. The subterm is returned as stored, its annotation included. `None`
    /// when the path is empty, the sentence has no such field, or a step names no child.
    ///
    /// A path recorded in one definition names a subterm of that definition only: a pass that
    /// adds sentences or builds terms around existing ones changes the paths of what it moves.
    pub fn term_at(&self, path: &[u32]) -> Option<&Term> {
        let (field, steps) = path.split_first()?;
        self.term(*field)?.at_path(steps)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FlatImport {
    pub name: String,
    pub public: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FlatModule {
    pub name: String,
    pub imports: Vec<FlatImport>,
    pub local_sentences: Vec<Arc<Sentence>>,
    pub attributes: Attributes,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Definition {
    pub main_module: String,
    pub modules: Vec<FlatModule>,
    pub attributes: Attributes,
}

impl Definition {
    pub fn main_module(&self) -> Option<&FlatModule> {
        self.modules
            .iter()
            .find(|module| module.name == self.main_module)
    }
}

// The raw-marker guard exists only in builds with debug assertions.
#[cfg(all(test, debug_assertions))]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "declare_total")]
    fn raw_total_marker_requires_evidence() {
        Attributes::default().mark(AttributeKey::Total);
    }
}

#[cfg(test)]
mod term_field_tests {
    use super::*;

    fn term(name: &str) -> Term {
        Term::variable(name)
    }

    /// One sentence of every kind, each term field holding a variable named after its field,
    /// paired with the fields `terms()` must yield.
    fn sentences() -> Vec<(Sentence, Vec<(u32, &'static str)>)> {
        let attributes = Attributes::default;
        let sort = || Sort::new("Foo");
        vec![
            (
                Sentence::SyntaxSort {
                    parameters: Vec::new(),
                    sort: sort(),
                    attributes: attributes(),
                },
                vec![],
            ),
            (
                Sentence::SortSynonym {
                    new_sort: sort(),
                    old_sort: Sort::new("Bar"),
                    attributes: attributes(),
                },
                vec![],
            ),
            (
                Sentence::SyntaxLexical {
                    name: "Lexical".into(),
                    regex: "[a-z]+".into(),
                    attributes: attributes(),
                },
                vec![],
            ),
            (
                Sentence::Production {
                    label: Some(Label::new("foo")),
                    parameters: Vec::new(),
                    sort: sort(),
                    items: Vec::new(),
                    attributes: attributes(),
                },
                vec![],
            ),
            (
                Sentence::SyntaxAssociativity {
                    associativity: Associativity::Left,
                    tags: vec!["foo".into()],
                    attributes: attributes(),
                },
                vec![],
            ),
            (
                Sentence::SyntaxPriority {
                    priorities: vec![vec!["foo".into()]],
                    attributes: attributes(),
                },
                vec![],
            ),
            (
                Sentence::ContextAlias {
                    body: term("aliasBody"),
                    requires: term("aliasRequires"),
                    attributes: attributes(),
                },
                vec![(0, "aliasBody"), (1, "aliasRequires")],
            ),
            (
                Sentence::Context {
                    body: term("contextBody"),
                    requires: term("contextRequires"),
                    attributes: attributes(),
                },
                vec![(0, "contextBody"), (1, "contextRequires")],
            ),
            (
                Sentence::Rule {
                    body: term("ruleBody"),
                    requires: term("ruleRequires"),
                    ensures: term("ruleEnsures"),
                    attributes: attributes(),
                },
                vec![(0, "ruleBody"), (1, "ruleRequires"), (2, "ruleEnsures")],
            ),
            (
                Sentence::Claim {
                    body: term("claimBody"),
                    requires: term("claimRequires"),
                    ensures: term("claimEnsures"),
                    attributes: attributes(),
                },
                vec![(0, "claimBody"), (1, "claimRequires"), (2, "claimEnsures")],
            ),
            (
                Sentence::Configuration {
                    body: term("configurationBody"),
                    ensures: term("configurationEnsures"),
                    attributes: attributes(),
                },
                vec![(0, "configurationBody"), (1, "configurationEnsures")],
            ),
            (
                Sentence::Bubble {
                    sentence_type: "rule".into(),
                    contents: "X => Y".into(),
                    attributes: attributes(),
                },
                vec![],
            ),
        ]
    }

    #[test]
    fn every_sentence_kind_numbers_its_term_fields() {
        let cases = sentences();
        assert_eq!(cases.len(), 12, "one case per sentence kind");
        for (mut sentence, expected) in cases {
            let expected = expected
                .into_iter()
                .map(|(field, name)| (field, term(name)))
                .collect::<Vec<_>>();
            let yielded = sentence
                .terms()
                .map(|(field, term)| (field, term.clone()))
                .collect::<Vec<_>>();
            assert_eq!(yielded, expected, "terms() of {sentence:?}");
            let yielded_mut = sentence
                .terms_mut()
                .map(|(field, term)| (field, term.clone()))
                .collect::<Vec<_>>();
            assert_eq!(yielded_mut, expected, "terms_mut() of {sentence:?}");
            for field in 0..4 {
                let listed = expected
                    .iter()
                    .find(|(listed, _)| *listed == field)
                    .map(|(_, term)| term.clone());
                assert_eq!(sentence.term(field).cloned(), listed, "term({field})");
                assert_eq!(
                    sentence.term_at(&[field]).cloned(),
                    listed,
                    "term_at([{field}])"
                );
                assert_eq!(
                    sentence.term_mut(field).map(|term| term.clone()),
                    listed,
                    "term_mut({field})"
                );
            }
            assert_eq!(sentence.term_at(&[]), None, "term_at([]) of {sentence:?}");
        }
    }

    /// A destination path names a field, then takes one step per level of that field's term.
    #[test]
    fn term_at_steps_into_the_numbered_field() {
        let sentence = Sentence::Configuration {
            body: Term::apply("cell", vec![term("first"), term("second")]),
            ensures: term("ensures"),
            attributes: Attributes::default(),
        };
        assert_eq!(sentence.term_at(&[0, 1]), Some(&term("second")));
        assert_eq!(sentence.term_at(&[0, 2]), None, "the cell has two children");
        assert_eq!(
            sentence.term_at(&[1, 0]),
            None,
            "a variable has no children"
        );
        assert_eq!(
            sentence.term_at(&[2, 0]),
            None,
            "a configuration has two fields"
        );
    }

    #[test]
    fn term_mut_reaches_the_numbered_field() {
        let mut sentence = Sentence::Configuration {
            body: term("body"),
            ensures: term("ensures"),
            attributes: Attributes::default(),
        };
        *sentence.term_mut(1).expect("configuration field 1") = term("replaced");
        let Sentence::Configuration { body, ensures, .. } = &sentence else {
            unreachable!("the sentence was built as a configuration");
        };
        assert_eq!((body, ensures), (&term("body"), &term("replaced")));
    }
}
