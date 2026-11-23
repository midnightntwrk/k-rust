//! The compiled stage: what [`crate::Semantics`] takes from the native frontend, in a form a caller can cache.
//!
//! Compiling Definition IR through k-rust is the slow part of loading a definition; everything after it (loading the KORE into the backend, building the program grammar and the printer) is cheap.
//! A [`CompiledStage`] holds exactly the frontend's outputs that [`crate::Semantics::from_stage`] reads, and [`CompiledStage::encode`] writes them as bytes that [`CompiledStage::decode`] reads back.
//! A [`SpecStage`] is the same for one author spec module's proof definition (KF-041), which `kprove --spec-module` compiles separately and [`crate::Semantics::load_spec_stage`] loads.
//! Both carry the definition's hook modules ([`HookModule`]), so every backend built from a stage evaluates the project hooks the modules compute; the encoding holds each module's bytes and checks them against its identity when it is read back.
//! The crate stays filesystem-free: where the bytes live, and what key they are stored under, is the caller's business (`krs` keys them by the Definition IR digest and the hook modules' identities, and a spec stage also by its module).

use std::collections::BTreeMap;

use k_rust::definition::json as definition_json;
use k_rust::kast::Sort as KastSort;
use k_rust::kore::ast::Pattern;
use k_rust::kore::parser::parse_pattern;
use k_rust::provenance::SourceTable;
use k_rust_hook_validate::Identity;
use krs_ir::measure::Timings;
use krs_ir_levels::DefinitionIr;
use krs_k_rust::{CompiledArtifacts, ConfigurationContext, NativeDefinition, SentenceProvenance};
use serde::{Deserialize, Serialize};

use crate::hooks::HookModule;
use crate::{ExecError, compile_definition, compile_spec_definition};

/// The format name of [`CompiledStage::encode`]'s bytes; a change to the encoding or to what the stage holds changes it.
/// Format 3 added the hook modules.
pub const STAGE_FORMAT: &str = "krs-exec-stage/3";

/// The format name of [`SpecStage::encode`]'s bytes; a change to the encoding or to what the stage holds changes it.
/// Format 2 added the hook modules.
pub const SPEC_STAGE_FORMAT: &str = "krs-exec-spec-stage/2";

/// The native frontend's outputs for one Definition IR, from which [`crate::Semantics::from_stage`] builds a [`crate::Semantics`].
#[derive(Clone, Debug)]
pub struct CompiledStage {
    pub(crate) definition_kore: String,
    pub(crate) syntax_definition_kore: String,
    pub(crate) macros_kore: String,
    pub(crate) provenance: SentenceProvenance,
    pub(crate) frontend_definition: NativeDefinition,
    /// Only for encoding: the frontend definition's origin receipts index it.
    pub(crate) source_table: SourceTable,
    pub(crate) configuration_variables: BTreeMap<String, KastSort>,
    /// Each defaulted input's default, by K name without `$`
    /// ([`CompiledArtifacts::input_defaults`]): the KORE value a configuration binds for the
    /// input when it is given none.
    pub(crate) input_defaults: BTreeMap<String, Pattern>,
    /// The modules that compute the definition's project hooks, one per namespace, in namespace
    /// order; empty for a definition without one.
    pub(crate) hook_modules: Vec<HookModule>,
}

impl CompiledStage {
    /// Compile Definition IR through the native frontend in the symbolic dialect, recording `native.*` spans.
    ///
    /// # Errors
    ///
    /// Returns [`ExecError::Compile`] when the native frontend rejects the definition.
    pub fn compile(definition: &DefinitionIr, timings: &mut Timings) -> Result<Self, ExecError> {
        Self::compile_with_hook_modules(definition, Vec::new(), timings)
    }

    /// [`Self::compile`] for a definition whose project hooks `hook_modules` compute, which the
    /// stage carries ([`Self::with_hook_modules`]).
    ///
    /// The KORE does not depend on `hook_modules`: the frontend admits the namespaces of the
    /// definition's own project hooks, so each is a hooked symbol `hook{}("NS.name")`, and the
    /// modules, which serve exactly those namespaces, only evaluate them.
    ///
    /// # Errors
    ///
    /// Returns [`ExecError::Compile`] when the native frontend rejects the definition.
    pub fn compile_with_hook_modules(
        definition: &DefinitionIr,
        hook_modules: Vec<HookModule>,
        timings: &mut Timings,
    ) -> Result<Self, ExecError> {
        let (artifacts, context) =
            compile_definition(definition, timings).map_err(ExecError::Compile)?;
        Ok(Self::from_compiled(artifacts, context).with_hook_modules(hook_modules))
    }

    /// The stage of a definition that [`crate::compile_definition`] compiled (or
    /// [`krs_k_rust::compile_definition_with_context_timed`] with the same options),
    /// for a caller that already holds the compiled artifacts.
    #[must_use]
    pub fn from_compiled(artifacts: CompiledArtifacts, context: ConfigurationContext) -> Self {
        let CompiledArtifacts {
            definition_kore,
            syntax_definition_kore,
            macros_kore,
            sentence_provenance,
            input_defaults,
            ..
        } = artifacts;
        Self {
            definition_kore,
            syntax_definition_kore,
            macros_kore,
            provenance: sentence_provenance,
            frontend_definition: context.frontend_definition,
            source_table: context.source_table,
            configuration_variables: context.configuration_variables,
            input_defaults,
            hook_modules: Vec::new(),
        }
    }

    /// The stage with `hook_modules` as the modules that compute the definition's project hooks,
    /// in place of those it carried: every backend built from it serves them
    /// ([`crate::Semantics::from_stage`]). They are kept in namespace order.
    #[must_use]
    pub fn with_hook_modules(mut self, mut hook_modules: Vec<HookModule>) -> Self {
        sort_modules(&mut hook_modules);
        self.hook_modules = hook_modules;
        self
    }

    /// The modules that compute the definition's project hooks, in namespace order.
    #[must_use]
    pub fn hook_modules(&self) -> &[HookModule] {
        &self.hook_modules
    }

    /// The compiled KORE definition text.
    #[must_use]
    pub fn definition_kore(&self) -> &str {
        &self.definition_kore
    }

    /// Encode the stage as [`STAGE_FORMAT`] bytes.
    ///
    /// The prepared frontend definition is written in k-rust's `KRUST-PROVENANCE` JSON, which keeps its origin receipts and term metadata.
    /// Returns `None` when the stage has no faithful encoding: the encoding is kept only when decoding it gives back an equal stage.
    /// A caller that gets `None` simply does not cache the stage.
    #[must_use]
    pub fn encode(&self) -> Option<Vec<u8>> {
        let frontend =
            definition_json::to_provenance_string(&self.frontend_definition, &self.source_table)
                .ok()?;
        let header = Header {
            format: STAGE_FORMAT.to_owned(),
            sections: [
                self.definition_kore.len(),
                self.syntax_definition_kore.len(),
                self.macros_kore.len(),
                frontend.len(),
            ],
            provenance: self.provenance.clone(),
            configuration_variables: self
                .configuration_variables
                .iter()
                .map(|(name, sort)| (name.clone(), WireSort::from(sort)))
                .collect(),
            input_defaults: self
                .input_defaults
                .iter()
                .map(|(name, pattern)| (name.clone(), pattern.to_string()))
                .collect(),
            hook_modules: wire_modules(&self.hook_modules),
        };
        let header = serde_json::to_vec(&header).ok()?;
        let mut bytes = Vec::with_capacity(
            8 + header.len()
                + self.definition_kore.len()
                + self.syntax_definition_kore.len()
                + self.macros_kore.len()
                + frontend.len()
                + modules_len(&self.hook_modules),
        );
        bytes.extend_from_slice(&(header.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&header);
        for section in [
            &self.definition_kore,
            &self.syntax_definition_kore,
            &self.macros_kore,
            &frontend,
        ] {
            bytes.extend_from_slice(section.as_bytes());
        }
        for module in &self.hook_modules {
            bytes.extend_from_slice(module.bytes());
        }
        Self::decode(&bytes)
            .is_some_and(|decoded| decoded.same_outputs(self))
            .then_some(bytes)
    }

    /// Whether `other` holds the same frontend outputs; the source table is an encoding aid whose internal layout a round trip need not keep.
    fn same_outputs(&self, other: &Self) -> bool {
        self.definition_kore == other.definition_kore
            && self.syntax_definition_kore == other.syntax_definition_kore
            && self.macros_kore == other.macros_kore
            && self.provenance == other.provenance
            && self.frontend_definition == other.frontend_definition
            && self.configuration_variables == other.configuration_variables
            && self.input_defaults == other.input_defaults
            && self.hook_modules == other.hook_modules
    }

    /// Decode [`STAGE_FORMAT`] bytes written by [`Self::encode`].
    ///
    /// Returns `None` for anything else: another format, a truncated or malformed document, or a frontend definition k-rust cannot read.
    #[must_use]
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let length = usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
        let body_start = 8usize.checked_add(length)?;
        let header: Header = serde_json::from_slice(bytes.get(8..body_start)?).ok()?;
        if header.format != STAGE_FORMAT {
            return None;
        }
        let mut rest = bytes.get(body_start..)?;
        let mut sections = Vec::with_capacity(header.sections.len());
        for length in header.sections {
            let section = rest.get(..length)?;
            sections.push(std::str::from_utf8(section).ok()?.to_owned());
            rest = &rest[length..];
        }
        let hook_modules = read_modules(header.hook_modules, rest)?;
        let [
            definition_kore,
            syntax_definition_kore,
            macros_kore,
            frontend,
        ] = <[String; 4]>::try_from(sections).ok()?;
        let frontend = definition_json::from_provenance_str(&frontend).ok()?;
        let input_defaults = header
            .input_defaults
            .into_iter()
            .map(|(name, pattern)| Some((name, parse_pattern(&pattern).ok()?)))
            .collect::<Option<_>>()?;
        Some(Self {
            definition_kore,
            syntax_definition_kore,
            macros_kore,
            provenance: header.provenance,
            frontend_definition: frontend.definition,
            source_table: frontend.source_table,
            configuration_variables: header
                .configuration_variables
                .into_iter()
                .map(|(name, sort)| (name, KastSort::from(sort)))
                .collect(),
            input_defaults,
            hook_modules,
        })
    }
}

/// One author spec module's compiled proof definition (KF-041): what the native frontend gives [`crate::Semantics::load_spec_stage`].
#[derive(Clone, Debug, PartialEq)]
pub struct SpecStage {
    pub(crate) module: String,
    pub(crate) definition_kore: String,
    pub(crate) provenance: SentenceProvenance,
    /// The modules that compute the definition's project hooks, as [`CompiledStage::hook_modules`].
    pub(crate) hook_modules: Vec<HookModule>,
}

impl SpecStage {
    /// Compile the proof definition of the author spec module `module` of `definition` through the native frontend, recording `native.*` spans.
    ///
    /// `module` should be one of [`crate::Semantics::spec_modules`]; [`crate::Semantics::load_spec_stage`] refuses any other.
    ///
    /// # Errors
    ///
    /// Returns [`ExecError::Compile`] when the native frontend rejects the proof definition.
    pub fn compile(
        definition: &DefinitionIr,
        module: &str,
        timings: &mut Timings,
    ) -> Result<Self, ExecError> {
        Self::compile_with_hook_modules(definition, module, Vec::new(), timings)
    }

    /// [`Self::compile`] for a definition whose project hooks `hook_modules` compute, which the
    /// stage carries ([`Self::with_hook_modules`]).
    ///
    /// # Errors
    ///
    /// Returns [`ExecError::Compile`] when the native frontend rejects the proof definition.
    pub fn compile_with_hook_modules(
        definition: &DefinitionIr,
        module: &str,
        hook_modules: Vec<HookModule>,
        timings: &mut Timings,
    ) -> Result<Self, ExecError> {
        let artifacts =
            compile_spec_definition(definition, module, timings).map_err(ExecError::Compile)?;
        Ok(Self {
            module: module.to_owned(),
            definition_kore: artifacts.definition_kore,
            provenance: artifacts.sentence_provenance,
            hook_modules: Vec::new(),
        }
        .with_hook_modules(hook_modules))
    }

    /// The stage with `hook_modules` in place of the modules it carried, as
    /// [`CompiledStage::with_hook_modules`]; [`crate::Semantics::load_spec_stage`] refuses a
    /// stage whose modules are not those of the definition's stage.
    #[must_use]
    pub fn with_hook_modules(mut self, mut hook_modules: Vec<HookModule>) -> Self {
        sort_modules(&mut hook_modules);
        self.hook_modules = hook_modules;
        self
    }

    /// The modules that compute the definition's project hooks, in namespace order.
    #[must_use]
    pub fn hook_modules(&self) -> &[HookModule] {
        &self.hook_modules
    }

    /// The spec module whose proof definition this is.
    #[must_use]
    pub fn module(&self) -> &str {
        &self.module
    }

    /// Encode the stage as [`SPEC_STAGE_FORMAT`] bytes; `None` when decoding them would not give back an equal stage.
    #[must_use]
    pub fn encode(&self) -> Option<Vec<u8>> {
        let header = serde_json::to_vec(&SpecHeader {
            format: SPEC_STAGE_FORMAT.to_owned(),
            module: self.module.clone(),
            definition_kore: self.definition_kore.len(),
            provenance: self.provenance.clone(),
            hook_modules: wire_modules(&self.hook_modules),
        })
        .ok()?;
        let mut bytes = Vec::with_capacity(
            8 + header.len() + self.definition_kore.len() + modules_len(&self.hook_modules),
        );
        bytes.extend_from_slice(&(header.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&header);
        bytes.extend_from_slice(self.definition_kore.as_bytes());
        for module in &self.hook_modules {
            bytes.extend_from_slice(module.bytes());
        }
        Self::decode(&bytes)
            .is_some_and(|decoded| decoded == *self)
            .then_some(bytes)
    }

    /// Decode [`SPEC_STAGE_FORMAT`] bytes written by [`Self::encode`]; `None` for anything else.
    #[must_use]
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let length = usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
        let body_start = 8usize.checked_add(length)?;
        let header: SpecHeader = serde_json::from_slice(bytes.get(8..body_start)?).ok()?;
        let body = bytes.get(body_start..)?;
        if header.format != SPEC_STAGE_FORMAT {
            return None;
        }
        let definition_kore = std::str::from_utf8(body.get(..header.definition_kore)?)
            .ok()?
            .to_owned();
        let hook_modules = read_modules(header.hook_modules, &body[header.definition_kore..])?;
        Some(Self {
            module: header.module,
            definition_kore,
            provenance: header.provenance,
            hook_modules,
        })
    }
}

/// Modules in namespace order (then by identity, for a total order), the order a stage keeps.
fn sort_modules(modules: &mut [HookModule]) {
    modules.sort_by(|left, right| {
        (left.namespace(), left.identity()).cmp(&(right.namespace(), right.identity()))
    });
}

/// What a stage's header records of each hook module, whose bytes follow the stage's text
/// sections in this order.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireModule {
    namespace: String,
    /// The identity: the SHA-256 of the bytes, which decoding checks.
    sha256: String,
    /// The byte length of the module.
    len: usize,
}

fn wire_modules(modules: &[HookModule]) -> Vec<WireModule> {
    modules
        .iter()
        .map(|module| WireModule {
            namespace: module.namespace().to_owned(),
            sha256: module.sha256(),
            len: module.bytes().len(),
        })
        .collect()
}

fn modules_len(modules: &[HookModule]) -> usize {
    modules.iter().map(|module| module.bytes().len()).sum()
}

/// The modules `wire` records, read from `rest`, which must hold exactly their bytes; `None`
/// when it does not, or when a module's bytes are not those its identity names.
fn read_modules(wire: Vec<WireModule>, mut rest: &[u8]) -> Option<Vec<HookModule>> {
    let mut modules = Vec::with_capacity(wire.len());
    for WireModule {
        namespace,
        sha256,
        len,
    } in wire
    {
        let bytes = rest.get(..len)?;
        rest = &rest[len..];
        let module = HookModule::new(namespace, bytes);
        if Identity::from_hex(&sha256) != Some(module.identity()) {
            return None;
        }
        modules.push(module);
    }
    rest.is_empty().then_some(modules)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SpecHeader {
    format: String,
    module: String,
    /// The byte length of the proof definition's `definition.kore`, which follows the header.
    definition_kore: usize,
    provenance: SentenceProvenance,
    /// The hook modules, whose bytes follow `definition.kore` in this order.
    hook_modules: Vec<WireModule>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    format: String,
    /// Byte lengths of `definition.kore`, `syntaxDefinition.kore`, `macros.kore`, and the frontend definition's KAST JSON, which follow the header in that order.
    sections: [usize; 4],
    provenance: SentenceProvenance,
    configuration_variables: BTreeMap<String, WireSort>,
    /// Each input's default as KORE text, by K name without `$`.
    input_defaults: BTreeMap<String, String>,
    /// The hook modules, whose bytes follow the four sections in this order.
    hook_modules: Vec<WireModule>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireSort {
    name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    parameters: Vec<WireSort>,
}

impl From<&KastSort> for WireSort {
    fn from(sort: &KastSort) -> Self {
        Self {
            name: sort.name.clone(),
            parameters: sort.parameters.iter().map(Self::from).collect(),
        }
    }
}

impl From<WireSort> for KastSort {
    fn from(sort: WireSort) -> Self {
        Self::with_parameters(
            sort.name,
            sort.parameters.into_iter().map(Self::from).collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use k_rust::definition::{Attributes, FlatModule};

    fn stage() -> CompiledStage {
        CompiledStage {
            definition_kore: "[] module MAIN endmodule []".to_owned(),
            syntax_definition_kore: "[] module MAIN-SYNTAX endmodule []".to_owned(),
            macros_kore: String::new(),
            provenance: SentenceProvenance::default(),
            frontend_definition: NativeDefinition {
                main_module: "MAIN".to_owned(),
                modules: vec![FlatModule {
                    name: "MAIN".to_owned(),
                    imports: Vec::new(),
                    local_sentences: Vec::new(),
                    attributes: Attributes::default(),
                }],
                attributes: Attributes::default(),
            },
            source_table: SourceTable::default(),
            configuration_variables: BTreeMap::from([
                ("PGM".to_owned(), KastSort::new("Pgm")),
                (
                    "ENV".to_owned(),
                    KastSort::with_parameters(
                        "Map",
                        vec![KastSort::new("Id"), KastSort::new("Int")],
                    ),
                ),
            ]),
            input_defaults: BTreeMap::from([(
                "REQUESTS".to_owned(),
                parse_pattern(r#"Lblboot{}(\dv{SortInt{}}("3"))"#).unwrap(),
            )]),
            hook_modules: Vec::new(),
        }
    }

    /// Two stand-ins for hook modules: the stage carries bytes, which only a load checks.
    fn modules() -> Vec<HookModule> {
        vec![
            HookModule::new("ZETA", b"\0asm\x01\0\0\0zeta".as_slice()),
            HookModule::new("ALPHA", b"\0asm\x01\0\0\0alpha".as_slice()),
        ]
    }

    #[test]
    fn a_stage_round_trips_through_its_encoding() {
        let stage = stage();
        let bytes = stage.encode().expect("the stage has a faithful encoding");
        let decoded = CompiledStage::decode(&bytes).expect("its own encoding decodes");
        assert!(decoded.same_outputs(&stage));
        // An input's default is an output a warm stage binds as a cold one does.
        assert_eq!(decoded.input_defaults, stage.input_defaults);
        let mut other = stage.clone();
        other.input_defaults.insert(
            "FLAG".to_owned(),
            parse_pattern(r#"\dv{SortBool{}}("true")"#).unwrap(),
        );
        assert!(!decoded.same_outputs(&other));
        assert_eq!(decoded.encode(), Some(bytes));
    }

    /// A stage's hook modules are outputs a warm stage carries as a cold one does: they round
    /// trip, in namespace order, and bytes that are not those an identity names are refused.
    #[test]
    fn a_stage_carries_its_hook_modules_through_its_encoding() {
        let stage = stage().with_hook_modules(modules());
        assert_eq!(
            stage
                .hook_modules()
                .iter()
                .map(HookModule::namespace)
                .collect::<Vec<_>>(),
            ["ALPHA", "ZETA"]
        );
        let bytes = stage.encode().expect("the stage has a faithful encoding");
        let decoded = CompiledStage::decode(&bytes).expect("its own encoding decodes");
        assert!(decoded.same_outputs(&stage));
        assert_eq!(decoded.hook_modules(), stage.hook_modules());
        assert!(!decoded.same_outputs(&self::stage()));
        assert_ne!(Some(bytes.clone()), self::stage().encode());

        // The last module's last byte, changed: its identity no longer names it.
        let mut tampered = bytes.clone();
        *tampered.last_mut().unwrap() ^= 1;
        assert!(CompiledStage::decode(&tampered).is_none());
        assert!(CompiledStage::decode(&bytes[..bytes.len() - 1]).is_none());

        let spec = SpecStage {
            module: "MAIN-LEMMAS".to_owned(),
            definition_kore: "[] module MAIN-LEMMAS endmodule []".to_owned(),
            provenance: SentenceProvenance::default(),
            hook_modules: Vec::new(),
        }
        .with_hook_modules(modules());
        let bytes = spec
            .encode()
            .expect("the spec stage has a faithful encoding");
        assert_eq!(SpecStage::decode(&bytes), Some(spec));
        let mut tampered = bytes.clone();
        *tampered.last_mut().unwrap() ^= 1;
        assert!(SpecStage::decode(&tampered).is_none());
    }

    #[test]
    fn a_spec_stage_round_trips_and_anything_else_is_refused() {
        let spec = SpecStage {
            module: "MAIN-LEMMAS".to_owned(),
            definition_kore: "[] module MAIN-LEMMAS endmodule []".to_owned(),
            provenance: SentenceProvenance::default(),
            hook_modules: Vec::new(),
        };
        let bytes = spec
            .encode()
            .expect("the spec stage has a faithful encoding");
        assert_eq!(SpecStage::decode(&bytes), Some(spec));
        assert!(SpecStage::decode(&bytes[..bytes.len() - 1]).is_none());
        let mut longer = bytes.clone();
        longer.push(b' ');
        assert!(SpecStage::decode(&longer).is_none());
        let text = String::from_utf8_lossy(&bytes).into_owned();
        let other_format = text.replacen(SPEC_STAGE_FORMAT, "krs-exec-spec-stage/1", 1);
        assert_ne!(other_format, text);
        assert!(SpecStage::decode(other_format.as_bytes()).is_none());
        // A main stage is not a spec stage, nor the other way round.
        assert!(SpecStage::decode(&stage().encode().unwrap()).is_none());
        assert!(CompiledStage::decode(&bytes).is_none());
    }

    #[test]
    fn anything_but_a_whole_stage_of_this_format_is_refused() {
        let bytes = stage().encode().unwrap();
        assert!(CompiledStage::decode(&bytes[..bytes.len() - 1]).is_none());
        let mut longer = bytes.clone();
        longer.push(b' ');
        assert!(CompiledStage::decode(&longer).is_none());
        assert!(CompiledStage::decode(&bytes[..4]).is_none());
        let text = String::from_utf8_lossy(&bytes).into_owned();
        let other_format = text.replacen(STAGE_FORMAT, "krs-exec-stage/2", 1);
        assert_ne!(other_format, text);
        assert!(CompiledStage::decode(other_format.as_bytes()).is_none());
    }
}
