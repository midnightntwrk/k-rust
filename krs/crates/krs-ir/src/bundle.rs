//! Serializable collector output.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
use std::io::Write;

use serde::{Deserialize, Deserializer, Serialize};

use crate::stage::{DescriptorStage, Stage, stage_shape};
use crate::transport::{
    configuration::{FixedConfiguration as TransportFixedConfiguration, StageCellDeclaration},
    grammar::{StageGrammarDescriptor, StructuredRule},
    keys::{KeyFailure, WireKeys},
    rule::{ConfigurationRule, ContextAlias},
    validation::ValidationStage,
};

use crate::sorted::{SortKey, SortedByKey};
use crate::{
    ExplicitSymbol, GrammarTransportError, ItemKind, OriginStack, ProvenanceKey, ProvenanceRole,
    RustVisibility, SchemaVersion, StableItemId, StateTransportError, StructuredRuleDescriptor,
};

impl SortKey for Descriptor {
    type Key = Self;
    fn sort_key(&self) -> &Self::Key {
        self
    }
}

impl SortKey for DescriptorDeclaration {
    type Key = Self;
    fn sort_key(&self) -> &Self::Key {
        self
    }
}

impl SortKey for DescriptorNodeOrigin {
    type Key = ProvenanceKey;
    fn sort_key(&self) -> &Self::Key {
        &self.key
    }
}

/// Deterministic, serializable output of one host collector execution.
///
/// Its JSON is `{protocol_version, provenance, descriptors, declarations,
/// package_settings}`: the descriptors' origin stacks refer to the
/// provenance tables ([`crate::provenance_table`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DescriptorBundle {
    /// Schema and canonical-encoding version.
    protocol_version: SchemaVersion,
    /// Collected descriptors in their full derived order.
    descriptors: SortedByKey<Descriptor>,
    /// Exact Rust API metadata for every collected descriptor.
    declarations: SortedByKey<DescriptorDeclaration>,
    /// Package metadata that differs from the defaults, one entry per package,
    /// ordered by package identity. Omitted when every package uses defaults.
    package_settings: Vec<PackageSettings>,
}

impl crate::provenance_table::ArtifactRoot for DescriptorBundle {
    const NAME: &'static str = "DescriptorBundle";
    const VERSION_FIELD: &'static str = "protocol_version";
    const BODY_FIELDS: usize = 3;
    type Version = SchemaVersion;

    fn version(&self) -> &SchemaVersion {
        &self.protocol_version
    }

    fn serialize_body<M: serde::ser::SerializeStruct>(
        &self,
        fields: &mut M,
    ) -> Result<(), M::Error> {
        fields.serialize_field("descriptors", &self.descriptors)?;
        fields.serialize_field("declarations", &self.declarations)?;
        if self.package_settings.is_empty() {
            fields.skip_field("package_settings")
        } else {
            fields.serialize_field("package_settings", &self.package_settings)
        }
    }

    fn check_version(version: &serde_json::Value) -> Result<(), String> {
        let version = SchemaVersion::deserialize(version).map_err(|error| error.to_string())?;
        if version == SchemaVersion::CURRENT {
            Ok(())
        } else {
            Err(DescriptorDeclarationError::UnsupportedSchema(version).to_string())
        }
    }
}

impl Serialize for DescriptorBundle {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        crate::provenance_table::serialize_root(self, serializer)
    }
}

impl<'de> Deserialize<'de> for DescriptorBundle {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let wire = crate::provenance_table::deserialize_root::<Self, DescriptorBundleWire, D>(
            deserializer,
        )?;
        Self::try_from(wire).map_err(serde::de::Error::custom)
    }
}

/// Non-default settings of one collected package: its `package.metadata.krs` settings and the
/// crate name its `[lib]` section gives its library.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageSettings {
    /// Package the settings belong to.
    pub package: crate::PackageId,
    /// The crate name of the package's library where it is not the package's default crate
    /// name ([`crate::PackageId::default_crate_name`]); `None` for the default.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crate_name: Option<String>,
    /// Program-syntax integer literal module (`int-literals`).
    pub int_literals: crate::IntLiterals,
    /// Whether quoted hooks and `raw_k!` are allowed (`allow-raw-k`).
    #[serde(default, skip_serializing_if = "is_false")]
    pub allow_raw_k: bool,
    /// Raw K profile (`profile`).
    #[serde(default, skip_serializing_if = "is_standard")]
    pub profile: crate::RawKProfile,
    /// The package's hooks crate (`hooks`), whose `#[k::hook_fn]` functions its productions
    /// name by path; `None` for a package without one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hooks: Option<crate::HooksSettings>,
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde's skip_serializing_if passes the field by reference."
)]
const fn is_false(value: &bool) -> bool {
    !*value
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde's skip_serializing_if passes the field by reference."
)]
fn is_standard(value: &crate::RawKProfile) -> bool {
    *value == crate::RawKProfile::Standard
}

impl PackageSettings {
    /// Whether every setting has its default value.
    #[must_use]
    pub fn is_default(&self) -> bool {
        self.crate_name.is_none()
            && self.int_literals == crate::IntLiterals::default()
            && !self.allow_raw_k
            && self.profile == crate::RawKProfile::default()
            && self.hooks.is_none()
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DescriptorBundleWire {
    protocol_version: SchemaVersion,
    descriptors: Vec<Descriptor>,
    declarations: Vec<DescriptorDeclaration>,
    #[serde(default)]
    package_settings: Vec<PackageSettings>,
}

impl TryFrom<DescriptorBundleWire> for DescriptorBundle {
    type Error = DescriptorDeclarationError;

    fn try_from(wire: DescriptorBundleWire) -> Result<Self, Self::Error> {
        Self::validated(wire.protocol_version, wire.descriptors, wire.declarations)?
            .with_package_settings(wire.package_settings)
    }
}

impl DescriptorBundle {
    /// Creates a bundle using the only protocol this crate can write.
    ///
    /// # Errors
    ///
    /// Rejects duplicate identities or invalid declaration metadata coverage.
    pub fn new(descriptors: Vec<Descriptor>) -> Result<Self, DescriptorDeclarationError> {
        let declarations = descriptors
            .iter()
            .map(|descriptor| DescriptorDeclaration {
                id: descriptor.id.clone(),
                visibility: RustVisibility::Inherited,
                explicit_symbol: None,
            })
            .collect();
        Self::validated(SchemaVersion::CURRENT, descriptors, declarations)
    }

    /// Creates a bundle with parser-recovered exact declaration metadata.
    ///
    /// # Errors
    ///
    /// Rejects duplicate descriptor identities and missing, duplicate, or extra declaration metadata entries.
    pub fn with_declarations(
        descriptors: Vec<Descriptor>,
        declarations: Vec<DescriptorDeclaration>,
    ) -> Result<Self, DescriptorDeclarationError> {
        Self::validated(SchemaVersion::CURRENT, descriptors, declarations)
    }

    fn validated(
        protocol_version: SchemaVersion,
        descriptors: Vec<Descriptor>,
        declarations: Vec<DescriptorDeclaration>,
    ) -> Result<Self, DescriptorDeclarationError> {
        if protocol_version != SchemaVersion::CURRENT {
            return Err(DescriptorDeclarationError::UnsupportedSchema(
                protocol_version,
            ));
        }
        let descriptors = SortedByKey::new(descriptors);
        let mut ids = BTreeSet::new();
        for descriptor in &descriptors {
            if !ids.insert(descriptor.id()) {
                return Err(DescriptorDeclarationError::DuplicateIdentity(Box::new(
                    descriptor.id().clone(),
                )));
            }
        }
        validate_declarations(&descriptors, &declarations)?;
        Ok(Self {
            protocol_version,
            descriptors,
            declarations: SortedByKey::new(declarations),
            package_settings: Vec::new(),
        })
    }

    /// Replaces the bundle's package settings. A crate name equal to its package's default
    /// crate name is the default, and default-valued entries are dropped, so a bundle whose
    /// packages all use defaults stays unchanged.
    ///
    /// # Errors
    ///
    /// Rejects two entries for one package, a crate name that is not a Rust identifier, and two
    /// packages of the bundle with one crate name: a package's items are named by its crate
    /// name, so a name two packages share would name neither's items alone.
    pub fn with_package_settings(
        mut self,
        settings: impl IntoIterator<Item = PackageSettings>,
    ) -> Result<Self, DescriptorDeclarationError> {
        let mut settings = settings
            .into_iter()
            .map(|mut setting| {
                if setting.crate_name.as_deref()
                    == Some(setting.package.default_crate_name().as_str())
                {
                    setting.crate_name = None;
                }
                setting
            })
            .filter(|setting| !setting.is_default())
            .collect::<Vec<_>>();
        settings.sort();
        for pair in settings.windows(2) {
            if pair[0].package == pair[1].package {
                return Err(DescriptorDeclarationError::DuplicatePackageSettings(
                    pair[0].package.to_string(),
                ));
            }
        }
        for setting in &settings {
            if let Some(name) = &setting.crate_name {
                crate::PackageCrateName::new(setting.package.clone(), name.clone()).map_err(
                    |error| {
                        DescriptorDeclarationError::InvalidCrateName(
                            setting.package.to_string(),
                            error.to_string(),
                        )
                    },
                )?;
            }
        }
        self.package_settings = settings;
        self.check_crate_names()?;
        Ok(self)
    }

    /// The crate names the bundle's package settings record, in package order: each package's
    /// whose library's crate name is not its default.
    #[must_use]
    pub fn crate_names(&self) -> Vec<crate::PackageCrateName> {
        self.package_settings
            .iter()
            .filter_map(|setting| {
                crate::PackageCrateName::new(setting.package.clone(), setting.crate_name.clone()?)
                    .ok()
            })
            .collect()
    }

    /// The crate name of `package`'s library: the one its settings record, or else its default
    /// crate name.
    #[must_use]
    pub fn crate_name(&self, package: &crate::PackageId) -> String {
        self.package_settings
            .iter()
            .find(|setting| &setting.package == package)
            .and_then(|setting| setting.crate_name.clone())
            .unwrap_or_else(|| package.default_crate_name())
    }

    /// Rejects two packages of the bundle, those of its descriptors and of its settings, that
    /// have one crate name.
    fn check_crate_names(&self) -> Result<(), DescriptorDeclarationError> {
        let packages = self
            .descriptors
            .iter()
            .map(|descriptor| descriptor.id.package())
            .chain(self.package_settings.iter().map(|setting| &setting.package))
            .collect::<BTreeSet<_>>();
        let mut names = BTreeMap::<String, &crate::PackageId>::new();
        for package in packages {
            if let Some(other) = names.insert(self.crate_name(package), package) {
                let describe = |package: &crate::PackageId| {
                    format!(
                        "`{} {}` (K namespace `{}`)",
                        package.cargo_name(),
                        package.cargo_version(),
                        package.k_namespace()
                    )
                };
                return Err(DescriptorDeclarationError::DuplicateCrateName {
                    crate_name: self.crate_name(package),
                    packages: [describe(other), describe(package)],
                });
            }
        }
        Ok(())
    }

    /// Returns the non-default package settings in canonical order.
    #[must_use]
    pub fn package_settings(&self) -> &[PackageSettings] {
        &self.package_settings
    }

    /// Returns the `int-literals` setting of one package.
    #[must_use]
    pub fn int_literals(&self, package: &crate::PackageId) -> crate::IntLiterals {
        self.package_settings
            .iter()
            .find(|setting| &setting.package == package)
            .map(|setting| setting.int_literals)
            .unwrap_or_default()
    }

    /// Returns the `allow-raw-k` and `profile` settings of one package.
    #[must_use]
    pub fn raw_k(&self, package: &crate::PackageId) -> (bool, crate::RawKProfile) {
        self.package_settings
            .iter()
            .find(|setting| &setting.package == package)
            .map(|setting| (setting.allow_raw_k, setting.profile))
            .unwrap_or_default()
    }

    /// Rebuilds every set-like bundle collection from permuted inputs.
    ///
    /// # Panics
    ///
    /// Panics if this validated bundle cannot be rebuilt.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn permute_sets(&self, seed: u64) -> Self {
        let mut descriptors = self
            .descriptors
            .iter()
            .map(|descriptor| descriptor.permute_sets(seed))
            .collect::<Vec<_>>();
        let mut declarations = self.declarations.iter().cloned().collect::<Vec<_>>();
        let mut package_settings = self.package_settings.clone();
        crate::testing::permute(&mut descriptors, seed);
        crate::testing::permute(&mut declarations, seed);
        crate::testing::permute(&mut package_settings, seed);
        Self::with_declarations(descriptors, declarations)
            .and_then(|bundle| bundle.with_package_settings(package_settings))
            .unwrap_or_else(|error| {
                panic!("DescriptorBundle seed {seed}: permuted rebuild failed: {error}")
            })
    }

    /// Creates an empty bundle using the current protocol.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            protocol_version: SchemaVersion::CURRENT,
            descriptors: SortedByKey::new(Vec::new()),
            declarations: SortedByKey::new(Vec::new()),
            package_settings: Vec::new(),
        }
    }

    /// Returns the canonical descriptor-bundle schema version.
    #[must_use]
    pub const fn protocol_version(&self) -> SchemaVersion {
        self.protocol_version
    }

    /// Returns the descriptors in canonical order.
    #[must_use]
    pub fn descriptors(&self) -> &[Descriptor] {
        &self.descriptors
    }

    /// Returns exact declaration metadata in canonical order.
    #[must_use]
    pub fn declarations(&self) -> &[DescriptorDeclaration] {
        &self.declarations
    }

    /// Returns exact declaration API metadata for one stable descriptor ID.
    #[must_use]
    pub fn declaration(&self, id: &StableItemId) -> Option<&DescriptorDeclaration> {
        self.declarations
            .iter()
            .find(|declaration| declaration.id() == id)
    }

    /// Returns canonical compact JSON with one trailing newline ([`crate::json::write_canonical`]).
    ///
    /// Descriptor and declaration orders are canonical in the bundle value.
    ///
    /// # Errors
    ///
    /// Returns an error if this protocol's serde data model cannot be encoded
    /// as JSON. Current descriptor variants contain no fallible JSON values.
    pub fn to_canonical_json(&self) -> serde_json::Result<String> {
        crate::json::to_canonical_string(self)
    }

    /// Serializes this bundle as compact collector protocol JSON with
    /// one trailing newline and counts bytes encoding `provenance` values.
    ///
    /// # Errors
    ///
    /// Returns an error if the bundle cannot be encoded as JSON.
    pub fn to_collector_protocol_measured(&self) -> serde_json::Result<(Vec<u8>, u64)> {
        let mut writer = crate::measure::ProvenanceCountingWriter {
            bytes: Vec::with_capacity(self.json_capacity_hint()),
            provenance: 0,
        };
        crate::transport::collector::write(self, &mut writer)?;
        writer.write_all(b"\n").map_err(serde_json::Error::io)?;
        Ok((writer.bytes, writer.provenance))
    }

    /// Writes compact canonical collector protocol JSON.
    ///
    /// # Errors
    ///
    /// Returns an error if JSON encoding or the destination write fails.
    pub fn write_collector_protocol(&self, mut writer: impl Write) -> serde_json::Result<()> {
        crate::transport::collector::write(self, &mut writer)?;
        writer.write_all(b"\n").map_err(serde_json::Error::io)
    }

    /// Decodes the versioned collector wire into the canonical bundle model.
    ///
    /// # Errors
    ///
    /// Rejects malformed JSON, invalid table indexes, frame codes, and bundle contracts.
    pub fn from_collector_protocol(bytes: &[u8]) -> serde_json::Result<Self> {
        crate::transport::collector::decode(bytes)
    }

    fn json_capacity_hint(&self) -> usize {
        // Reserve for compact frames and the unchanged descriptor payloads.
        let origins = self.descriptors.iter().fold(0usize, |count, descriptor| {
            count.saturating_add(descriptor.provenance.origins().len())
        });
        origins
            .saturating_mul(160)
            .saturating_add(self.descriptors.len().saturating_mul(4 * 1024))
            .min(64 * 1024 * 1024)
    }
}

impl Default for DescriptorBundle {
    fn default() -> Self {
        Self::empty()
    }
}

/// Exact author-facing API metadata associated with one descriptor.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DescriptorDeclaration {
    /// Descriptor receiving this metadata.
    id: StableItemId,
    /// Exact authored Rust visibility.
    pub visibility: RustVisibility,
    /// Optional stable public identity override.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub explicit_symbol: Option<ExplicitSymbol>,
}

impl DescriptorDeclaration {
    /// Creates exact metadata for one descriptor.
    #[must_use]
    pub const fn new(
        id: StableItemId,
        visibility: RustVisibility,
        explicit_symbol: Option<ExplicitSymbol>,
    ) -> Self {
        Self {
            id,
            visibility,
            explicit_symbol,
        }
    }

    /// Returns the descriptor identity receiving this metadata.
    #[must_use]
    pub const fn id(&self) -> &StableItemId {
        &self.id
    }
}

/// Invalid bundle schema, descriptor identities, or declaration metadata coverage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DescriptorDeclarationError {
    /// The bundle uses an unsupported schema version.
    UnsupportedSchema(SchemaVersion),
    /// More than one descriptor has the same identity.
    DuplicateIdentity(Box<StableItemId>),
    /// Metadata was missing for a descriptor.
    Missing(Box<StableItemId>),
    /// Metadata named an ID not present in the descriptor set.
    Extra(Box<StableItemId>),
    /// An ID received more than one metadata entry.
    Duplicate(Box<StableItemId>),
    /// A package received more than one settings entry.
    DuplicatePackageSettings(String),
    /// A package's settings record a crate name that is not one (package, reason).
    InvalidCrateName(String, String),
    /// Two packages of the bundle have one crate name.
    DuplicateCrateName {
        /// The crate name.
        crate_name: String,
        /// The two packages, described.
        packages: [String; 2],
    },
    /// An explicit symbol had no exact parser-owned origin.
    MissingSymbolOrigin(Box<StableItemId>),
    /// A stable-symbol origin existed without explicit symbol metadata.
    UnexpectedSymbolOrigin(Box<StableItemId>),
}

impl fmt::Display for DescriptorDeclarationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedSchema(version) => write!(
                formatter,
                "unsupported descriptor bundle schema {}; expected {}",
                version.0,
                SchemaVersion::CURRENT.0
            ),
            Self::DuplicateIdentity(id) => write!(formatter, "duplicate stable descriptor {id}"),
            Self::Missing(id) => write!(formatter, "missing declaration metadata for {id}"),
            Self::Extra(id) => write!(formatter, "declaration metadata names unknown {id}"),
            Self::Duplicate(id) => write!(formatter, "duplicate declaration metadata for {id}"),
            Self::DuplicatePackageSettings(package) => {
                write!(formatter, "duplicate package settings for {package}")
            }
            Self::InvalidCrateName(package, reason) => {
                write!(formatter, "package settings for {package}: {reason}")
            }
            Self::DuplicateCrateName {
                crate_name,
                packages: [first, second],
            } => write!(
                formatter,
                "packages {first} and {second} both have the crate name `{crate_name}`, which names a package's items, so it must name one package"
            ),
            Self::MissingSymbolOrigin(id) => {
                write!(
                    formatter,
                    "explicit symbol metadata for {id} has no exact origin"
                )
            }
            Self::UnexpectedSymbolOrigin(id) => write!(
                formatter,
                "stable-symbol origin for {id} has no explicit symbol metadata"
            ),
        }
    }
}

impl Error for DescriptorDeclarationError {}

fn validate_declarations(
    descriptors: &[Descriptor],
    declarations: &[DescriptorDeclaration],
) -> Result<(), DescriptorDeclarationError> {
    let descriptor_ids = descriptors
        .iter()
        .map(|descriptor| descriptor.id.clone())
        .collect::<BTreeSet<_>>();
    let mut declaration_ids = BTreeSet::new();
    for declaration in declarations {
        let Some(descriptor) = descriptors
            .iter()
            .find(|descriptor| descriptor.id() == declaration.id())
        else {
            return Err(DescriptorDeclarationError::Extra(Box::new(
                declaration.id().clone(),
            )));
        };
        if !declaration_ids.insert(declaration.id().clone()) {
            return Err(DescriptorDeclarationError::Duplicate(Box::new(
                declaration.id().clone(),
            )));
        }
        let has_symbol_origin = descriptor.provenance.origins().iter().any(|origin| {
            origin.key.role() == ProvenanceRole::StableSymbol && origin.key.ordinal() == 0
        });
        if declaration.explicit_symbol.is_some() != has_symbol_origin {
            return Err(if declaration.explicit_symbol.is_some() {
                DescriptorDeclarationError::MissingSymbolOrigin(Box::new(declaration.id().clone()))
            } else {
                DescriptorDeclarationError::UnexpectedSymbolOrigin(Box::new(
                    declaration.id().clone(),
                ))
            });
        }
    }
    if let Some(missing) = descriptor_ids.difference(&declaration_ids).next() {
        return Err(DescriptorDeclarationError::Missing(Box::new(
            missing.clone(),
        )));
    }
    Ok(())
}

/// One stable declaration and its macro payload.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(try_from = "DescriptorWire")]
pub struct Descriptor {
    /// Stable identity resolved before serialization.
    id: StableItemId,
    /// Enabled cfg keys and their optional values.
    cfg: BTreeMap<String, Option<String>>,
    /// Every parser-keyed authored node, including the primary declaration.
    provenance: DescriptorProvenance,
    /// Declaration-specific data containing stable references only.
    #[serde(flatten)]
    payload: DescriptorPayload,
}

#[derive(Deserialize)]
#[serde(rename = "Descriptor", deny_unknown_fields)]
struct DescriptorWire {
    id: StableItemId,
    cfg: BTreeMap<String, Option<String>>,
    provenance: DescriptorProvenance,
    #[serde(flatten)]
    payload: DescriptorPayload,
}

impl TryFrom<DescriptorWire> for Descriptor {
    type Error = DescriptorError;

    fn try_from(wire: DescriptorWire) -> Result<Self, Self::Error> {
        Self::new(wire.id, wire.cfg, wire.provenance, wire.payload)
    }
}

/// A descriptor contract failure with what locates it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DescriptorFailure {
    /// The failure.
    pub error: DescriptorError,
    /// The innermost node with an exact authored range that encloses the failure, when a term
    /// walk failed.
    pub at: Option<ProvenanceKey>,
    /// The descriptor's provenance, which resolves `at`.
    pub provenance: DescriptorProvenance,
    /// The descriptor's identity.
    pub id: StableItemId,
}

/// A context-free descriptor contract failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DescriptorError {
    /// The stable identity and payload have different declaration kinds.
    WrongKind {
        /// Descriptor identity.
        id: Box<StableItemId>,
        /// Kind required by the payload.
        expected: ItemKind,
        /// Kind stored in the identity.
        actual: ItemKind,
    },
    /// Invalid grammar or structured-rule contract.
    Grammar(GrammarTransportError),
    /// Invalid configuration or state contract.
    State(StateTransportError),
}

impl fmt::Display for DescriptorError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongKind {
                id,
                expected,
                actual,
            } => write!(
                formatter,
                "descriptor reference {id} has kind {actual}, expected {expected}"
            ),
            Self::Grammar(error) => error.fmt(formatter),
            Self::State(error) => error.fmt(formatter),
        }
    }
}

impl Error for DescriptorError {}

impl Descriptor {
    /// Creates a descriptor with matching identity, payload, and provenance contracts.
    ///
    /// # Errors
    ///
    /// Rejects invalid grammar or state contracts and mismatched declaration kinds.
    pub fn new(
        id: StableItemId,
        cfg: BTreeMap<String, Option<String>>,
        provenance: DescriptorProvenance,
        payload: DescriptorPayload,
    ) -> Result<Self, DescriptorError> {
        Self::new_located(id, cfg, provenance, payload).map_err(|failure| failure.error)
    }

    /// As [`Self::new`], and a failure keeps the innermost node a term walk failed in and the
    /// provenance that locates it.
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    pub fn new_located(
        id: StableItemId,
        cfg: BTreeMap<String, Option<String>>,
        provenance: DescriptorProvenance,
        payload: DescriptorPayload,
    ) -> Result<Self, Box<DescriptorFailure>> {
        let descriptor = Self {
            id,
            cfg,
            provenance,
            payload,
        };
        let (validated, enclosing) = crate::failure_site::record(|| {
            descriptor
                .validate_grammar_contract()
                .map_err(DescriptorError::Grammar)?;
            descriptor
                .validate_state_contract()
                .map_err(DescriptorError::State)
        });
        if let Err(error) = validated {
            // The innermost enclosing node the author's text locates.
            let at = enclosing.into_iter().find(|key| {
                descriptor
                    .provenance
                    .origin_for(key)
                    .is_some_and(|origin| origin.exact_authored_range().is_some())
            });
            return Err(Box::new(DescriptorFailure {
                error,
                at,
                provenance: descriptor.provenance,
                id: descriptor.id,
            }));
        }
        let expected = descriptor.payload.item_kind();
        let actual = descriptor.id.item_kind();
        if actual != expected {
            return Err(Box::new(DescriptorFailure {
                error: DescriptorError::WrongKind {
                    id: Box::new(descriptor.id.clone()),
                    expected,
                    actual,
                },
                at: None,
                provenance: descriptor.provenance,
                id: descriptor.id,
            }));
        }
        Ok(descriptor)
    }

    /// Returns the stable declaration identity.
    #[must_use]
    pub const fn id(&self) -> &StableItemId {
        &self.id
    }

    /// Returns enabled configuration keys and their values.
    #[must_use]
    pub const fn cfg(&self) -> &BTreeMap<String, Option<String>> {
        &self.cfg
    }

    /// Returns parser-keyed authored provenance.
    #[must_use]
    pub const fn provenance(&self) -> &DescriptorProvenance {
        &self.provenance
    }

    /// Returns declaration-specific stable data.
    #[must_use]
    pub const fn payload(&self) -> &DescriptorPayload {
        &self.payload
    }

    /// Rebuilds the descriptor's set-like provenance and payload collections.
    ///
    /// # Panics
    ///
    /// Panics if this validated descriptor cannot be rebuilt.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn permute_sets(&self, seed: u64) -> Self {
        let payload = match &self.payload {
            DescriptorPayload::Sort(sort) => DescriptorPayload::Sort(sort.permute_sets(seed)),
            other => other.clone(),
        };
        Self::new(
            self.id.clone(),
            self.cfg.clone(),
            self.provenance.permute_sets(seed),
            payload,
        )
        .unwrap_or_else(|error| panic!("Descriptor seed {seed}: permuted rebuild failed: {error}"))
    }

    /// Returns this descriptor with `payload` in place of its own, where
    /// `payload` is its own payload with the value of a named constant
    /// substituted for each use of one. Each substituted node is keyed
    /// [`ProvenanceRole::InlinedConstant`], and `origins` gives one origin
    /// per such key. Those keys are outside the parser's canonical
    /// numbering, so the grammar and state contracts, which check that
    /// numbering, are not checked again; the substitution does not change
    /// the shape those contracts check.
    ///
    /// # Errors
    ///
    /// Returns [`DescriptorProvenanceError`] when an origin repeats a key.
    pub fn with_inlined_constants(
        &self,
        payload: DescriptorPayload,
        origins: Vec<DescriptorNodeOrigin>,
    ) -> Result<Self, DescriptorProvenanceError> {
        let mut all = self.provenance.origins().to_vec();
        all.extend(origins);
        Ok(Self {
            id: self.id.clone(),
            cfg: self.cfg.clone(),
            provenance: DescriptorProvenance::new(self.provenance.primary_key().clone(), all)?,
            payload,
        })
    }

    /// Returns this descriptor with `payload` in place of its own, where
    /// `payload` is the sentence its own payload means, in a notation that
    /// writes nodes the authored sentence leaves implicit (a field an update
    /// keeps, a field a pattern leaves out). `origins` gives one origin per
    /// such node, under a key of its own: an ordinal of its role past every
    /// key this descriptor holds, with the origin of the authored node the
    /// implicit one stands at. Those keys are outside the parser's canonical
    /// numbering, so the grammar and state contracts, which check that
    /// numbering, are not checked again.
    ///
    /// # Errors
    ///
    /// Returns [`DescriptorProvenanceError`] when an origin repeats a key.
    pub fn with_generated_nodes(
        &self,
        payload: DescriptorPayload,
        origins: Vec<DescriptorNodeOrigin>,
    ) -> Result<Self, DescriptorProvenanceError> {
        let mut all = self.provenance.origins().to_vec();
        all.extend(origins);
        Ok(Self {
            id: self.id.clone(),
            cfg: self.cfg.clone(),
            provenance: DescriptorProvenance::new(self.provenance.primary_key().clone(), all)?,
            payload,
        })
    }

    /// Returns this descriptor with `payload` in place of its own, where
    /// `payload` is its own payload with the alternatives at an equation's
    /// subject root moved into the one argument where they differ. The move
    /// adds no node, so every key `payload` holds is one of this descriptor's,
    /// and drops the arguments the alternatives repeat, so the parser's
    /// numbering, which the grammar and state contracts check, is not
    /// checked again.
    #[must_use]
    pub fn with_distributed_alternatives(&self, payload: DescriptorPayload) -> Self {
        Self {
            id: self.id.clone(),
            cfg: self.cfg.clone(),
            provenance: self.provenance.clone(),
            payload,
        }
    }

    /// Returns the primary declaration's authored-to-descriptor provenance.
    #[must_use]
    pub fn origin(&self) -> &OriginStack {
        self.provenance.primary_origin()
    }

    /// Validates typed grammar, structured-rule, constant, sort and
    /// constructor payloads, each closed over its anchors.
    ///
    /// # Errors
    ///
    /// Returns [`GrammarTransportError`] for invalid ownership, shape,
    /// references, or parser keys that are not this descriptor's anchors.
    pub(crate) fn validate_grammar_contract(&self) -> Result<(), GrammarTransportError> {
        let contains = |key: &ProvenanceKey| self.provenance.origin_for(key).is_some();
        let (keys, expected_primary) = match &self.payload {
            DescriptorPayload::Grammar(grammar) => {
                grammar.validate(self.id.item_kind(), contains)?;
                (grammar.wire_keys()?, grammar.expected_primary_key())
            }
            DescriptorPayload::StructuredRule(rule) => {
                rule.validate(self.id.item_kind(), contains)?;
                (
                    rule.wire_keys()?,
                    StructuredRuleDescriptor::expected_primary_key(),
                )
            }
            DescriptorPayload::Constant(constant) => (
                constant.wire_keys()?,
                crate::transport::constant::ConstantDescriptor::expected_primary_key(),
            ),
            DescriptorPayload::Sort(sort) => {
                (sort.wire_keys()?, ProvenanceRole::SortDeclaration.key(0))
            }
            // A constructor's primary node is its sort reference, which the
            // resolved payload names without its key.
            DescriptorPayload::Constructor(constructor) => (
                constructor.wire_keys()?,
                ProvenanceRole::ConstructorSort.key(0),
            ),
            DescriptorPayload::FixedConfiguration(_)
            | DescriptorPayload::Cell(_)
            | DescriptorPayload::ConfigurationRule(_)
            | DescriptorPayload::HeadRule(_)
            | DescriptorPayload::ContextAlias(_) => return Ok(()),
        };
        // The stable symbol is the collector's node, not the payload's.
        keys.close(
            self.provenance
                .origins()
                .iter()
                .map(|origin| &origin.key)
                .filter(|key| key.role() != ProvenanceRole::StableSymbol),
        )?;
        if self.provenance.primary_key() != &expected_primary {
            return Err(GrammarTransportError::MismatchedProvenance {
                expected: expected_primary,
                actual: self.provenance.primary_key().clone(),
            });
        }
        Ok(())
    }

    /// Validates fixed configurations, nominal cells, and
    /// simultaneous configuration rules against exact closed provenance.
    ///
    /// # Errors
    ///
    /// Returns [`StateTransportError`] for wrong ownership, invalid typed
    /// state, frame/binding errors, or missing/extra parser keys.
    pub(crate) fn validate_state_contract(&self) -> Result<(), StateTransportError> {
        let actual = self
            .provenance
            .origins()
            .iter()
            .map(|origin| origin.key.clone())
            .collect::<BTreeSet<_>>();
        match &self.payload {
            DescriptorPayload::FixedConfiguration(configuration) => configuration
                .validate_complete_provenance(&self.id, self.provenance.primary_key(), &actual),
            DescriptorPayload::Cell(declaration) => declaration.validate_complete_provenance(
                &self.id,
                self.provenance.primary_key(),
                &actual,
            ),
            DescriptorPayload::ConfigurationRule(rule) => rule.validate_complete_provenance(
                self.id.item_kind(),
                self.provenance.primary_key(),
                &actual,
            ),
            DescriptorPayload::HeadRule(rule) => {
                rule.validate(self.id.item_kind())?;
                rule.validate_complete_provenance(&actual)
            }
            DescriptorPayload::ContextAlias(alias) => alias.validate_complete_provenance(
                self.id.item_kind(),
                self.provenance.primary_key(),
                &actual,
            ),
            DescriptorPayload::Sort(_)
            | DescriptorPayload::Constructor(_)
            | DescriptorPayload::Grammar(_)
            | DescriptorPayload::StructuredRule(_)
            | DescriptorPayload::Constant(_) => Ok(()),
        }
    }
}

/// One exact parser-owned node origin in a stable descriptor.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DescriptorNodeOrigin {
    /// Shared-parser semantic role and AST-order ordinal.
    pub key: ProvenanceKey,
    /// Authored range followed by invocation and descriptor transformations.
    pub origin: OriginStack,
}

impl DescriptorNodeOrigin {
    /// Associates one parser key with its materialized origin stack.
    #[must_use]
    pub const fn new(key: ProvenanceKey, origin: OriginStack) -> Self {
        Self { key, origin }
    }
}

/// Complete stable provenance for one descriptor.
///
/// The table retains every range materialized from [`crate::HostProvenance`],
/// rather than discarding all but the declaration range. A configuration may
/// merge nodes from its struct attribute and its associated initializer
/// attribute even when they occur in different source files.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct DescriptorProvenance {
    primary_key: ProvenanceKey,
    origins: SortedByKey<DescriptorNodeOrigin>,
}

/// Borrowed serialization form of [`DescriptorProvenance`], field for field.
#[derive(Serialize)]
#[serde(rename = "DescriptorProvenance")]
struct DescriptorProvenanceRef<'a> {
    primary_key: &'a ProvenanceKey,
    origins: &'a [DescriptorNodeOrigin],
}

impl Serialize for DescriptorProvenance {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        // The scope lets a measuring writer attribute these bytes; it changes
        // nothing about the encoding.
        let _scope = crate::measure::ProvenanceScope::enter();
        DescriptorProvenanceRef {
            primary_key: &self.primary_key,
            origins: &self.origins,
        }
        .serialize(serializer)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DescriptorProvenanceWire {
    primary_key: ProvenanceKey,
    origins: Vec<DescriptorNodeOrigin>,
}

impl<'de> Deserialize<'de> for DescriptorProvenance {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let wire = DescriptorProvenanceWire::deserialize(deserializer)?;
        Self::new(wire.primary_key, wire.origins).map_err(serde::de::Error::custom)
    }
}

impl DescriptorProvenance {
    /// Creates a nonempty table with unique keys and one declared primary key.
    ///
    /// # Errors
    ///
    /// Returns [`DescriptorProvenanceError`] when the table is empty, repeats
    /// a parser key, does not contain `primary_key` exactly once, or holds an
    /// inserted frame: descriptor provenance records parser nodes, which
    /// exist before any pass inserts a node.
    pub fn new(
        primary_key: ProvenanceKey,
        origins: Vec<DescriptorNodeOrigin>,
    ) -> Result<Self, DescriptorProvenanceError> {
        if origins.is_empty() {
            return Err(DescriptorProvenanceError::Empty);
        }
        let mut keys = BTreeSet::new();
        for node in &origins {
            if !keys.insert(node.key.clone()) {
                return Err(DescriptorProvenanceError::DuplicateKey(node.key.clone()));
            }
            if node.origin.inserted().is_some() {
                return Err(DescriptorProvenanceError::InsertedFrame(node.key.clone()));
            }
        }
        if !keys.contains(&primary_key) {
            return Err(DescriptorProvenanceError::MissingPrimary(primary_key));
        }
        Ok(Self {
            primary_key,
            origins: SortedByKey::new(origins),
        })
    }

    /// Rebuilds the parser-owned origin set from a permuted input.
    ///
    /// # Panics
    ///
    /// Panics if this validated provenance cannot be rebuilt.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn permute_sets(&self, seed: u64) -> Self {
        let mut origins = self.origins.iter().cloned().collect::<Vec<_>>();
        crate::testing::permute(&mut origins, seed);
        Self::new(self.primary_key.clone(), origins).unwrap_or_else(|error| {
            panic!("DescriptorProvenance seed {seed}: permuted rebuild failed: {error}")
        })
    }

    /// The table without the origins of `keys`: nodes the payload no longer
    /// denotes, such as a reading the collector did not keep.
    ///
    /// # Errors
    ///
    /// Returns [`DescriptorProvenanceError`] when that leaves the table
    /// empty or without its primary key.
    pub fn without(
        &self,
        keys: &BTreeSet<ProvenanceKey>,
    ) -> Result<Self, DescriptorProvenanceError> {
        Self::new(
            self.primary_key.clone(),
            self.origins
                .iter()
                .filter(|node| !keys.contains(&node.key))
                .cloned()
                .collect(),
        )
    }

    /// Returns the parser key identifying the descriptor's declaration node.
    #[must_use]
    pub const fn primary_key(&self) -> &ProvenanceKey {
        &self.primary_key
    }

    /// Returns the primary declaration's origin stack.
    ///
    /// # Panics
    ///
    /// Panics only if this type's private validated primary-key invariant was
    /// violated by an internal implementation defect.
    #[must_use]
    pub fn primary_origin(&self) -> &OriginStack {
        self.origin_for(&self.primary_key)
            .expect("validated descriptor provenance contains its primary key")
    }

    /// Looks up one exact parser-owned node.
    #[must_use]
    pub fn origin_for(&self, key: &ProvenanceKey) -> Option<&OriginStack> {
        self.origins
            .iter()
            .find(|node| &node.key == key)
            .map(|node| &node.origin)
    }

    /// Returns parser-owned node origins. Their order has no semantic meaning.
    #[must_use]
    pub fn origins(&self) -> &[DescriptorNodeOrigin] {
        &self.origins
    }
}

/// Invalid descriptor-wide parser-keyed provenance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DescriptorProvenanceError {
    /// No parser node origin was retained.
    Empty,
    /// Two ranges claimed the same parser role and ordinal.
    DuplicateKey(ProvenanceKey),
    /// The selected primary key was absent from the table.
    MissingPrimary(ProvenanceKey),
    /// A parser node's origin held an inserted frame, which only a pass
    /// after the descriptor pushes.
    InsertedFrame(ProvenanceKey),
}

impl fmt::Display for DescriptorProvenanceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => formatter.write_str("descriptor provenance table must not be empty"),
            Self::DuplicateKey(key) => write!(
                formatter,
                "duplicate descriptor provenance key `{}#{}`",
                key.role(),
                key.ordinal()
            ),
            Self::MissingPrimary(key) => write!(
                formatter,
                "descriptor provenance lacks primary key `{}#{}`",
                key.role(),
                key.ordinal()
            ),
            Self::InsertedFrame(key) => write!(
                formatter,
                "descriptor provenance key `{}#{}` holds an inserted frame; parser nodes are authored",
                key.role(),
                key.ordinal()
            ),
        }
    }
}

impl Error for DescriptorProvenanceError {}

stage_shape! {
    /// Matching collector declaration payloads across reference stages.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    #[serde(
        tag = "descriptor_kind",
        content = "descriptor",
        rename_all = "snake_case",
        deny_unknown_fields
    )]
    #[serde(
        rename = "DescriptorPayload",
        bound(
            serialize = "
                S::Parents: Serialize,
                S::ConstructorSort: Serialize,
                S::ConstructorFieldSort: Serialize,
                S::Sort: Serialize,
                S::Application: Serialize,
                S::Nominal: Serialize,
                S::ContextAlias: Serialize,
                S::Configuration: Serialize,
                S::Cell: Serialize,
                S::CellDeclaration: Serialize,
                S::InitializerOwner: Serialize,
                S::HookFunction: Serialize,
                H: Serialize
            ",
            deserialize = "
                S::Parents: Deserialize<'de>,
                S::ConstructorSort: Deserialize<'de>,
                S::ConstructorFieldSort: Deserialize<'de>,
                S::Sort: Deserialize<'de>,
                S::Application: Deserialize<'de>,
                S::Nominal: Deserialize<'de>,
                S::ContextAlias: Deserialize<'de>,
                S::Configuration: Deserialize<'de>,
                S::Cell: Deserialize<'de>,
                S::CellDeclaration: Deserialize<'de>,
                S::InitializerOwner: Deserialize<'de>,
                S::HookFunction: Deserialize<'de>,
                H: Deserialize<'de>
            "
        )
    )]
    pub enum Payload<S: Stage, H => head => H2> {
        /// Open-sort declaration.
        Sort(value: SortPayload<S> => [nested]),
        /// Constructor declaration.
        Constructor(value: Constructor<S> => [nested]),
        /// Typed after-the-fact object-grammar sentence.
        Grammar(value: Box<StageGrammarDescriptor<S>> => [box nested]),
        /// Fully structured relational sentence using typed term references.
        StructuredRule(value: Box<StructuredRule<S>> => [box nested]),
        /// Complete fixed configuration and initializer.
        FixedConfiguration(value: Box<TransportFixedConfiguration<S>> => [box nested]),
        /// Nominal nested fixed-cell declaration.
        Cell(value: Box<StageCellDeclaration<S>> => [box with (crate::transport::configuration::map_declaration) S]),
        /// Simultaneous whole-configuration rule.
        ConfigurationRule(value: Box<ConfigurationRule<S>> => [box nested]),
        /// Computation-head rule before or after collector completion.
        HeadRule(value: Box<H> => [box via head]),
        /// One-sided reusable fixed-configuration context template.
        ContextAlias(value: Box<ContextAlias<S>> => [box nested]),
        /// Named constant: a declared sort and a ground value.
        Constant(value: Box<crate::transport::constant::ConstantPayload<S>> => [box nested]),
    }
}

/// Stable payload with a collector-completed head rule.
pub type DescriptorPayload = Payload<DescriptorStage, crate::DescriptorHeadRule>;

/// Sentence meaning supplied by a head-rule transport shape.
pub trait HeadRuleSentenceKind {
    /// Returns the head rule's sentence meaning.
    #[must_use]
    fn sentence_kind(&self) -> SentenceKind;
}

impl<S: crate::Stage> HeadRuleSentenceKind for crate::transport::head_rule::HeadRule<S> {
    fn sentence_kind(&self) -> SentenceKind {
        self.sentence_kind
    }
}

impl<S: crate::Stage> HeadRuleSentenceKind for crate::transport::head_rule::ResolvedHeadRule<S> {
    fn sentence_kind(&self) -> SentenceKind {
        self.sentence_kind
    }
}

impl<S: crate::Stage, H: HeadRuleSentenceKind> Payload<S, H> {
    /// Returns the stable declaration namespace required by this payload.
    #[must_use]
    pub fn item_kind(&self) -> ItemKind {
        match self {
            Self::Sort(_) => ItemKind::Sort,
            Self::Constructor(_) => ItemKind::Constructor,
            Self::Grammar(_) => ItemKind::Grammar,
            Self::StructuredRule(rule) => rule.sentence_kind.item_kind(),
            Self::FixedConfiguration(_) => ItemKind::Configuration,
            Self::Cell(_) => ItemKind::Cell,
            Self::ConfigurationRule(rule) => rule.sentence_kind.item_kind(),
            Self::HeadRule(rule) => rule.sentence_kind().item_kind(),
            Self::ContextAlias(_) => ItemKind::ContextAlias,
            Self::Constant(_) => ItemKind::Constant,
        }
    }
}

stage_shape! {
    /// Open-sort payload with direct parent references.
    #[derive(Clone, Debug, Default, Serialize, Deserialize)]
    #[serde(
        rename = "SortDescriptor",
        bound(
            serialize = "S::Parents: Serialize",
            deserialize = "S::Parents: Deserialize<'de>"
        )
    )]
    pub struct SortPayload<S: Stage> {
        /// Direct super-sort references in the stage's collection order.
        pub parents: S::Parents => [parents],
    }
}

/// Stable descriptor-stage form of [`SortPayload`].
pub type SortDescriptor = SortPayload<DescriptorStage>;

/// One direct parent of a resolved sort, with the key of the reference that
/// names it, `sort_parent`. A parent named twice, by two paths or by one
/// path written again, is two entries: each reference is a node of the
/// sort's descriptor, with its own key.
///
/// The derived order compares `sort` first, then `key`, so the field order
/// is part of the contract: a sort's parent set holds the references to one
/// sort together, its first reference (the lowest `sort_parent` ordinal)
/// first. Lowering relies on both to emit one subsort per parent sort,
/// located at its first reference.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DescriptorSortParent {
    /// Stable parent sort declaration.
    pub sort: StableItemId,
    /// Authored parent-path provenance.
    pub key: ProvenanceKey,
}

impl SortDescriptor {
    /// The keys of the resolved sort's nodes: its declaration, the
    /// descriptor's primary node, and each parent reference.
    pub(crate) fn wire_keys(&self) -> Result<WireKeys, KeyFailure> {
        let mut keys = WireKeys::default();
        keys.fixed(ProvenanceRole::SortDeclaration)?;
        for parent in &self.parents {
            keys.define(&parent.key, ProvenanceRole::SortParent)?;
        }
        Ok(keys)
    }
}

#[cfg(feature = "test-support")]
impl SortDescriptor {
    /// Rebuilds the direct parent-sort set from a permuted input.
    #[must_use]
    pub fn permute_sets(&self, seed: u64) -> Self {
        let mut parents = self.parents.iter().cloned().collect::<Vec<_>>();
        crate::testing::permute(&mut parents, seed);
        Self {
            parents: parents.into_iter().collect(),
        }
    }
}

stage_shape! {
    /// Constructor payload with result-sort and ordered field references.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    #[serde(
        rename = "ConstructorDescriptor",
        bound(
            serialize = "S::ConstructorSort: Serialize, S::ConstructorFieldSort: Serialize, S::Sort: Serialize",
            deserialize = "S::ConstructorSort: Deserialize<'de>, S::ConstructorFieldSort: Deserialize<'de>, S::Sort: Deserialize<'de>"
        )
    )]
    pub struct Constructor<S: Stage> {
        /// Sort directly containing the constructor.
        pub sort: S::ConstructorSort => [constructor_sort],
        /// Fields in authored constructor order.
        pub fields: Vec<ConstructorField<S>> => [vec nested],
        /// Sort parameters of a parametric production struct, in declaration
        /// order (KF-027); empty for every other constructor.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        pub parameters: Vec<S::Sort> => [vec sort],
        /// The element types of a function's typed collection result
        /// (`Int` of `-> k::Term<Set<Int>>`), which semantic analysis checks
        /// the function's equations and uses against; empty otherwise.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        pub arguments: Vec<ConstructorSortArgument<S>> => [vec nested],
    }
}

/// Stable descriptor-stage form of [`Constructor`].
pub type ConstructorDescriptor = Constructor<DescriptorStage>;

impl ConstructorDescriptor {
    /// The keys of the resolved constructor's nodes: its sort reference,
    /// the descriptor's primary node, its sort parameters, its fields'
    /// sorts, and the element types of the result and of the fields.
    pub(crate) fn wire_keys(&self) -> Result<WireKeys, KeyFailure> {
        let mut keys = WireKeys::default();
        keys.fixed(ProvenanceRole::ConstructorSort)?;
        collect_constructor_keys(self, &mut keys)?;
        Ok(keys)
    }
}

/// Defines the keys of a constructor's sort parameters, its fields' sorts,
/// and the element types of the result and of the fields: every node of its
/// payload but its own sort reference, at the host stage or resolved.
pub(crate) fn collect_constructor_keys<S>(
    constructor: &Constructor<S>,
    keys: &mut WireKeys,
) -> Result<(), KeyFailure>
where
    S: ValidationStage<ConstructorFieldSort = <S as Stage>::Sort>,
{
    for parameter in &constructor.parameters {
        keys.define(S::sort_key(parameter), ProvenanceRole::SortParameter)?;
    }
    collect_sort_argument_keys(
        &constructor.arguments,
        ProvenanceRole::ConstructorSortArgument,
        keys,
    )?;
    for field in &constructor.fields {
        keys.define(
            S::sort_key(&field.sort),
            ProvenanceRole::ConstructorFieldSort,
        )?;
        collect_sort_argument_keys(
            &field.arguments,
            ProvenanceRole::ConstructorFieldSortArgument,
            keys,
        )?;
    }
    Ok(())
}

/// Defines the keys of a constructor's element types, nested ones included.
fn collect_sort_argument_keys<S: ValidationStage>(
    arguments: &[ConstructorSortArgument<S>],
    role: ProvenanceRole,
    keys: &mut WireKeys,
) -> Result<(), KeyFailure> {
    for argument in arguments {
        keys.define(S::sort_key(&argument.sort), role)?;
        collect_sort_argument_keys(&argument.arguments, role, keys)?;
    }
    Ok(())
}

stage_shape! {
    /// One named constructor field.
    #[derive(Clone, Debug, Serialize, Deserialize)]
    #[serde(
        rename = "ConstructorFieldDescriptor",
        bound(
            serialize = "S::ConstructorFieldSort: Serialize, S::Sort: Serialize",
            deserialize = "S::ConstructorFieldSort: Deserialize<'de>, S::Sort: Deserialize<'de>"
        )
    )]
    pub struct ConstructorField<S: Stage> {
        /// Rust field name.
        pub name: String => [keep],
        /// Declared or builtin field sort, with the key of the authored
        /// field type that names it (`constructor_field_sort`).
        pub sort: S::ConstructorFieldSort => [constructor_field_sort],
        /// The element types of a typed collection field (`Int` of
        /// `Set<Int>`), which semantic analysis checks every argument at the
        /// field against; empty for every other field.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        pub arguments: Vec<ConstructorSortArgument<S>> => [vec nested],
    }
}

stage_shape! {
    /// One element type of a constructor field's or a function result's
    /// typed collection sort: a sort, or a collection type with its own
    /// element types (`Set<Int>` of `Map<Int, Set<Int>>`).
    #[derive(Clone, Debug, Serialize, Deserialize)]
    #[serde(
        rename = "ConstructorSortArgument",
        bound(serialize = "S::Sort: Serialize", deserialize = "S::Sort: Deserialize<'de>")
    )]
    pub struct ConstructorSortArgument<S: Stage> {
        /// The element type's sort.
        pub sort: S::Sort => [sort],
        /// The element types of a collection element type, in order.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        pub arguments: Vec<ConstructorSortArgument<S>> => [vec nested],
    }
}

/// Stable descriptor-stage form of [`ConstructorSortArgument`].
pub type ConstructorSortArgumentDescriptor = ConstructorSortArgument<DescriptorStage>;

/// Stable descriptor-stage form of [`ConstructorField`].
pub type ConstructorFieldDescriptor = ConstructorField<DescriptorStage>;

/// Explicit K sentence kind; rule ordering is never encoded here.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SentenceKind {
    /// Computational transition.
    Transition,
    /// Equational simplification or function meaning.
    Equation,
    /// A simplifier lemma imported by the simplification engine.
    Simplification,
    /// Reversible compile-time alias expansion.
    Alias,
    /// Reachability or logical claim.
    Claim,
    /// One-way compile-time desugar clause (K's `macro`).
    Desugar,
    /// Evaluation context (K's `context`, KF-021): where evaluation may
    /// happen; K turns it into a heat and a cool rule.
    Context,
}

impl SentenceKind {
    /// Returns the stable item namespace for this sentence kind.
    #[must_use]
    pub const fn item_kind(self) -> ItemKind {
        match self {
            Self::Transition => ItemKind::Rule,
            Self::Equation => ItemKind::Equation,
            Self::Simplification => ItemKind::Simplification,
            Self::Alias => ItemKind::Alias,
            Self::Claim => ItemKind::Claim,
            Self::Desugar => ItemKind::Desugar,
            Self::Context => ItemKind::Context,
        }
    }
}

/// Sentence meanings permitted for simultaneous configuration rewrites.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(try_from = "SentenceKind", into = "SentenceKind")]
pub enum ConfigurationSentenceKind {
    /// Computational transition.
    Transition,
    /// Equational meaning.
    Equation,
    /// Reachability claim.
    Claim,
    /// A `cells!` evaluation context (KF-021).
    Context,
}

impl ConfigurationSentenceKind {
    /// Returns the corresponding general sentence meaning.
    #[must_use]
    pub const fn sentence_kind(self) -> SentenceKind {
        match self {
            Self::Transition => SentenceKind::Transition,
            Self::Equation => SentenceKind::Equation,
            Self::Claim => SentenceKind::Claim,
            Self::Context => SentenceKind::Context,
        }
    }

    /// Returns the stable item namespace for this sentence meaning.
    #[must_use]
    pub const fn item_kind(self) -> ItemKind {
        match self {
            Self::Transition => ItemKind::Rule,
            Self::Equation => ItemKind::Equation,
            Self::Claim => ItemKind::Claim,
            Self::Context => ItemKind::Context,
        }
    }
}

impl TryFrom<SentenceKind> for ConfigurationSentenceKind {
    type Error = crate::transport::configuration::StateTransportError;
    fn try_from(value: SentenceKind) -> Result<Self, Self::Error> {
        use crate::transport::{configuration::StateTransportError, detail::StateTermReason};
        match value {
            SentenceKind::Transition => Ok(Self::Transition),
            SentenceKind::Equation => Ok(Self::Equation),
            SentenceKind::Claim => Ok(Self::Claim),
            SentenceKind::Context => Ok(Self::Context),
            SentenceKind::Alias | SentenceKind::Desugar => Err(StateTransportError::InvalidTerm(
                StateTermReason::ConfigurationStaticAlias,
            )),
            SentenceKind::Simplification => Err(StateTransportError::InvalidTerm(
                StateTermReason::ConfigurationSimplification,
            )),
        }
    }
}

impl From<ConfigurationSentenceKind> for SentenceKind {
    fn from(value: ConfigurationSentenceKind) -> Self {
        value.sentence_kind()
    }
}
