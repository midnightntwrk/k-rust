//! Pin the serde-reflection registry for every serialized KRS contract shape: the descriptor
//! contracts in `krs-ir` and the Semantic and Definition IR in this crate, under the one
//! `SchemaVersion`. This crate is the only one that sees both, so the census reads both
//! source trees. The registry and unsupported samples are pinned in `tests/schema`; the
//! collector encoding is pinned by `krs-ir`'s `tests/collector_schema.rs`.
//! The samples file also lists every `ProvenanceRole` spelling, a closed catalog the registry
//! sees only as a string.
//! A change to a pinned schema file must advance `SchemaVersion::CURRENT` and `Krs.lock`
//! `[schemas] krs_ir`. A released version's file must never be overwritten.
//! After advancing a version, use `UPDATE_EXPECT=1` to create the absent versioned file.
//! An existing versioned file is compared byte for byte even when recording is enabled.
//!
//! Samples of types with private fields are built through their constructors.
//! A new `#[serde(default, skip_serializing_if = ...)]` field that a constructor leaves empty
//! does not appear in the sample JSON, so such a field is not caught here;
//! its author must add a `with_*` call to the type's sample.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use krs_ir::measure::*;
use krs_ir::wire::*;
use krs_ir::*;
use krs_ir_levels::*;
use krs_test_support::assert_versioned_pin;
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use serde_reflection::{Error, FormatHolder, Registry, Samples, Tracer, TracerConfig};
use syn::{Item, Meta, Token, punctuated::Punctuated};

mod schema_samples;

// Internally and adjacently tagged enums must remain outside reflection.
const UNSUPPORTED_TAGGED: &[&str] = &[
    "ApplicationRef",
    "CellAttribute",
    "CellContentFrame",
    "CellPost",
    "ConfigurationRoot",
    "DefinitionSentence",
    "DefinitionSortRef",
    "DefinitionTermKind",
    "DescriptorApplicationRef",
    "DescriptorConfigurationRoot",
    "DescriptorSubject",
    "DescriptorLiteral",
    "DescriptorPayload",
    "DescriptorProductionAttribute",
    "DescriptorProductionItem",
    "DescriptorProductionOwner",
    "DescriptorSortRef",
    "DescriptorTerm",
    "DescriptorTermArgument",
    "FixedCellContent",
    "FixedInitializerContent",
    "FormatFragment",
    "GrammarDescriptor",
    "GrammarProductionItemKind",
    "OriginFrame",
    "ProductionAttribute",
    "ProtocolCellContent",
    "ProtocolContextAliasBindingKind",
    "ProtocolHeadRuleExtra",
    "ProtocolHeadRuleListRest",
    "ProtocolHeadRuleResult",
    "ProtocolInitializerCellContent",
    "ProtocolInitializerStateTerm",
    "ProtocolMapBody",
    "ProtocolRuleBindingKind",
    "ProtocolRuleFrame",
    "ProtocolRuleMapBody",
    "ProtocolRuleStateTerm",
    "RustVisibility",
    "SemanticSortRef",
    "SemanticTermKind",
    "SmtFragment",
    "WireGrammarDescriptor",
    "WireProductionAttribute",
    "WireProductionItem",
    "WireProductionOwner",
    "WireTerm",
    "WireTermArgument",
    "IrMlKind",
    "ConfigurationClause",
    "Presence",
    "InstanceClause",
    "ProtocolInstanceRest",
    "ProtocolRecordRest",
];

// Flattened fields must remain outside reflection.
const UNSUPPORTED_FLATTENED: &[&str] = &[
    "DefinitionMlPredicate",
    "SemanticMlPredicate",
    "DefinitionTerm",
    "Descriptor",
    "GrammarProductionItem",
    "SemanticTerm",
];

// Untagged variants must remain outside reflection.
const UNSUPPORTED_UNTAGGED: &[&str] = &[
    "DefinitionRuleBody",
    "SemanticRuleBody",
    "DefinitionCondition",
    "SemanticCondition",
];

// Refined types reject the tracer's default values, so they must remain outside reflection.
const UNSUPPORTED_REFINED: &[&str] = &[
    "DescriptorPrecedenceChain",
    "DescriptorCellType",
    "Arguments",
    "AtLeastTwo",
    "ConfigurationSentenceKind",
    "IrRewrite",
    "TermMapOperation",
    "PackageCrateName",
];

// Validated deserializers that reach unsupported descendants must remain outside reflection.
const UNSUPPORTED_VALIDATED: &[&str] = &[
    "DefinitionIr",
    "DescriptorBundle",
    "DescriptorProvenance",
    "OriginStack",
    "SemanticTheory",
];

// Containers that reach an unsupported descendant must remain outside reflection.
const UNSUPPORTED_TRANSITIVE: &[&str] = &[
    "IrPredicateRewrite",
    "IrMatchRestriction",
    "IrRestriction",
    "IrRestrictionVariable",
    "IrUnboundVariables",
    "IrUnboundVariable",
    "IrEvaluationResult",
    "ConstructorDescriptor",
    "ConstructorFieldDescriptor",
    "ConstructorSortArgumentDescriptor",
    "ContextAliasSentence",
    "DefinitionClaim",
    "DefinitionFunctionContext",
    "DefinitionScopedBinder",
    "DefinitionEvaluationStep",
    "DefinitionModule",
    "DefinitionRuleCondition",
    "DefinitionRulePriority",
    "DefinitionSimplification",
    "DefinitionSimplificationPriority",
    "DefinitionVariable",
    "DescriptorApplicationReference",
    "DescriptorCellTermField",
    "DescriptorMapTermEntry",
    "DescriptorClaim",
    "DescriptorClaimBinder",
    "DescriptorEvaluationStep",
    "DescriptorConfigurationReference",
    "DescriptorConfigurationRule",
    "DescriptorContextAlias",
    "ConstantDescriptor",
    "DescriptorDeclaration",
    "DescriptorFixedConfiguration",
    "DescriptorFunctionContext",
    "DescriptorFormatFragment",
    "DescriptorHeadRule",
    "DescriptorNodeOrigin",
    "DescriptorProduction",
    "DescriptorRuleCondition",
    "DescriptorSmtFragment",
    "DescriptorSortReference",
    "FixedCell",
    "FixedCellClause",
    "FixedCellPattern",
    "FixedConfiguration",
    "FixedConfigurationPattern",
    "FixedConfigurationRewrite",
    "FixedConfigurationVariable",
    "FixedInitializerCell",
    "GeneratedOperation",
    "GroupAssociativitySentence",
    "LayoutSentence",
    "LexicalSentence",
    "NodeOrigin",
    "PrecedenceRelation",
    "ProductionContextAliasReference",
    "RawSentence",
    "ProductionFieldReference",
    "ProductionGroupIdentity",
    "ProductionResultSort",
    "ProductionSentence",
    "ProtocolCellField",
    "ProtocolContextAliasBinding",
    "ProtocolHeadRuleBracketAlternative",
    "ProtocolHeadRuleHead",
    "ProtocolHeadRuleList",
    "ProtocolInitializerCell",
    "ProtocolMap",
    "ProtocolRuleBinding",
    "ProtocolRuleCell",
    "ProtocolRuleCells",
    "ProtocolRuleKSequence",
    "ProtocolRuleMap",
    "RuleSentence",
    "SemanticClaim",
    "SemanticScopedBinder",
    "SemanticEvaluationStep",
    "SemanticContextAlias",
    "SemanticFunctionContext",
    "SemanticModule",
    "SemanticNondetGroup",
    "SemanticProduction",
    "SemanticRule",
    "SemanticRuleCondition",
    "SemanticRuleLabel",
    "SemanticRulePriority",
    "SemanticSimplification",
    "SemanticSimplificationPriority",
    "SemanticSort",
    "SemanticSubsort",
    "SemanticVariable",
    "StructuredRuleDescriptor",
    "SubsortSentence",
    "SyntaxSortSentence",
    "WireCellTermField",
    "WireMapTermEntry",
    "WireClaim",
    "WireConfigurationRule",
    "WireContextAlias",
    "WireConstant",
    "WireFixedConfiguration",
    "WireFunctionContext",
    "WireHeadRule",
    "WirePayload",
    "WireProduction",
    "WireRuleCondition",
    "WireStructuredRule",
    "OptionalCellClause",
    "InstanceChild",
    "InstancesClause",
    "ProtocolRuleInstance",
    "ProtocolRuleInstanceField",
    "ProtocolRuleInstances",
    "ProtocolRuleRecord",
];

const UNTRACEABLE: &[&[&str]] = &[
    UNSUPPORTED_TAGGED,
    UNSUPPORTED_FLATTENED,
    UNSUPPORTED_UNTAGGED,
    UNSUPPORTED_VALIDATED,
    UNSUPPORTED_REFINED,
    UNSUPPORTED_TRANSITIVE,
];

// String-validated types need a valid default string:
// provenance roles accept only catalog spellings, and digests accept only 64 hex digits.
// Each type is traced with whichever default it accepts, and the two registries are unified.
fn config() -> TracerConfig {
    TracerConfig::default()
        .is_human_readable(true)
        .default_string_value("sort_declaration".to_owned())
}

fn digest_config() -> TracerConfig {
    TracerConfig::default()
        .is_human_readable(true)
        .default_string_value(format!("a{}", "0".repeat(63)))
}

fn samples() -> Samples {
    let package = PackageId::new("ORG-EXAMPLE-SCHEMA", "schema", "0.1.0", "workspace").unwrap();
    let item = StableItemId::new(package.clone(), ["syntax"], "Value", ItemKind::Sort, "").unwrap();
    let file = SourceFileId::new(
        package.clone(),
        "src/lib.rs",
        Sha256Digest::new(format!("a{}", "0".repeat(63))).unwrap(),
    )
    .unwrap();
    let range = SourceRange::new(file.clone(), 0, 3).unwrap();
    let key = ProvenanceKey::new(ProvenanceRole::SortDeclaration, 0);
    let stack = OriginStack::authored(range.clone());
    let mut tracer = Tracer::new(config());
    let mut samples = Samples::new();
    tracer.trace_value(&mut samples, &package).unwrap();
    tracer.trace_value(&mut samples, &item).unwrap();
    tracer.trace_value(&mut samples, &file).unwrap();
    tracer.trace_value(&mut samples, &key).unwrap();
    tracer.trace_value(&mut samples, &range).unwrap();
    tracer
        .trace_value(&mut samples, &Position::new(1, 1).unwrap())
        .unwrap();
    tracer.trace_value(&mut samples, &stack).unwrap();
    tracer
        .trace_value(
            &mut samples,
            &Sha256Digest::new(format!("a{}", "0".repeat(63))).unwrap(),
        )
        .unwrap();
    tracer
        .trace_value(&mut samples, &ExplicitSymbol::new("Schema::Value").unwrap())
        .unwrap();
    tracer
        .trace_value(&mut samples, &CellColor::new("blue").unwrap())
        .unwrap();
    tracer
        .trace_value(&mut samples, &SourceMapKey::new("source-map").unwrap())
        .unwrap();
    tracer
        .trace_value(&mut samples, &ModuleId::new("MODULE").unwrap())
        .unwrap();
    tracer
        .trace_value(&mut samples, &SemanticId::new("semantic").unwrap())
        .unwrap();
    tracer
        .trace_value(&mut samples, &SymbolId::new("symbol").unwrap())
        .unwrap();
    tracer
        .trace_value(
            &mut samples,
            &DeclarationPath::new("krate", ["module", "Item"]).unwrap(),
        )
        .unwrap();
    tracer
        .trace_value(&mut samples, &LabelId::new("label").unwrap())
        .unwrap();
    tracer
        .trace_value(&mut samples, &SortParameterId::new("S"))
        .unwrap();
    tracer
        .trace_value(&mut samples, &ProductionFieldId::new("field").unwrap())
        .unwrap();
    tracer
        .trace_value(&mut samples, &ProductionGroupId::new("group").unwrap())
        .unwrap();
    Tracer::new(config())
        .trace_value(&mut samples, &DescriptorBundle::empty())
        .unwrap();
    samples
}

fn is_deserialize_path(path: &syn::Path) -> bool {
    let mut segments = path.segments.iter();
    match (segments.next(), segments.next(), segments.next()) {
        (Some(deserialize), None, None) => deserialize.ident == "Deserialize",
        (Some(serde), Some(deserialize), None) => {
            serde.ident == "serde" && deserialize.ident == "Deserialize"
        }
        _ => false,
    }
}

fn rust_sources(directory: &std::path::Path, sources: &mut Vec<syn::File>) {
    for entry in fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            rust_sources(&path, sources);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            sources.push(syn::parse_file(&fs::read_to_string(path).unwrap()).unwrap());
        }
    }
}

fn has_deserialize(meta: &Meta) -> bool {
    if meta.path().is_ident("derive") {
        let Meta::List(list) = meta else { return false };
        return list
            .parse_args_with(Punctuated::<syn::Path, Token![,]>::parse_terminated)
            .unwrap()
            .iter()
            .any(is_deserialize_path);
    }
    if meta.path().is_ident("cfg_attr") {
        let Meta::List(list) = meta else { return false };
        return list
            .parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            .unwrap()
            .iter()
            .any(has_deserialize);
    }
    false
}

// Types declared inside `macro_rules!` transcribers cannot be parsed as items,
// so their tokens are scanned for derive attributes and public declarations.
fn collect_macro_tokens(
    tokens: TokenStream,
    public: &mut BTreeSet<String>,
    derived: &mut BTreeSet<String>,
) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut derives_deserialize = false;
    for (index, token) in tokens.iter().enumerate() {
        match token {
            TokenTree::Punct(punct) if punct.as_char() == '#' => {
                if let Some(TokenTree::Group(group)) = tokens.get(index + 1)
                    && group.delimiter() == Delimiter::Bracket
                    && let Ok(meta) = syn::parse2::<Meta>(group.stream())
                    && has_deserialize(&meta)
                {
                    derives_deserialize = true;
                }
            }
            TokenTree::Ident(keyword) if keyword == "struct" || keyword == "enum" => {
                let previous = index
                    .checked_sub(1)
                    .and_then(|previous| tokens.get(previous));
                let public_item =
                    matches!(previous, Some(TokenTree::Ident(visibility)) if visibility == "pub");
                if let Some(TokenTree::Ident(name)) = tokens.get(index + 1)
                    && public_item
                {
                    public.insert(name.to_string());
                    if derives_deserialize {
                        derived.insert(name.to_string());
                    }
                }
                derives_deserialize = false;
            }
            TokenTree::Group(group) => {
                collect_macro_tokens(group.stream(), public, derived);
            }
            _ => {}
        }
    }
}

fn collect_items(
    items: &[Item],
    public: &mut BTreeSet<String>,
    derived: &mut BTreeSet<String>,
    implemented: &mut BTreeSet<String>,
    stage_derived: &mut BTreeSet<String>,
    shape_aliases: &mut BTreeMap<String, (String, bool)>,
) {
    for item in items {
        let declaration = match item {
            Item::Struct(item) => Some((&item.vis, &item.ident, &item.attrs)),
            Item::Enum(item) => Some((&item.vis, &item.ident, &item.attrs)),
            _ => None,
        };
        if let Some((syn::Visibility::Public(_), ident, attrs)) = declaration {
            let name = ident.to_string();
            public.insert(name.clone());
            if attrs.iter().any(|attr| has_deserialize(&attr.meta)) {
                derived.insert(name);
            }
        }
        match item {
            Item::Impl(item) => {
                if let Some((_, trait_path, _)) = &item.trait_
                    && is_deserialize_path(trait_path)
                    && let syn::Type::Path(self_type) = item.self_ty.as_ref()
                    && let Some(segment) = self_type.path.segments.last()
                {
                    implemented.insert(segment.ident.to_string());
                }
            }
            Item::Mod(item) => {
                if let Some((_, nested)) = &item.content {
                    collect_items(
                        nested,
                        public,
                        derived,
                        implemented,
                        stage_derived,
                        shape_aliases,
                    );
                }
            }
            Item::Type(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                if let Some(target) = shape_alias_target(item.ty.as_ref()) {
                    shape_aliases.insert(item.ident.to_string(), target);
                }
            }
            Item::Macro(item)
                if item.mac.path.is_ident("macro_rules")
                    || item
                        .mac
                        .path
                        .segments
                        .last()
                        .is_some_and(|segment| segment.ident == "protocol_shape") =>
            {
                collect_macro_tokens(item.mac.tokens.clone(), public, derived);
            }
            Item::Macro(item)
                if item
                    .mac
                    .path
                    .segments
                    .last()
                    .is_some_and(|segment| segment.ident == "stage_shape") =>
            {
                collect_macro_tokens(item.mac.tokens.clone(), public, stage_derived);
            }
            _ => {}
        }
    }
}

fn shape_alias_target(ty: &syn::Type) -> Option<(String, bool)> {
    let syn::Type::Path(target) = ty else {
        return None;
    };
    let segment = target.path.segments.last()?;
    let name = segment.ident.to_string();
    if name.starts_with("Ir") {
        return Some((name, true));
    }
    let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments else {
        return None;
    };
    let Some(syn::GenericArgument::Type(syn::Type::Path(stage))) = arguments.args.first() else {
        return None;
    };
    let serializable = match stage.path.segments.last()?.ident.to_string().as_str() {
        "WireStage" | "DescriptorStage" => true,
        "HostStage" => false,
        _ => return None,
    };
    Some((segment.ident.to_string(), serializable))
}

fn deserializable_names(sources: &[syn::File]) -> BTreeSet<String> {
    let mut public = BTreeSet::new();
    let mut derived = BTreeSet::new();
    let mut implemented = BTreeSet::new();
    let mut stage_derived = BTreeSet::new();
    let mut shape_aliases = BTreeMap::new();
    for source in sources {
        collect_items(
            &source.items,
            &mut public,
            &mut derived,
            &mut implemented,
            &mut stage_derived,
            &mut shape_aliases,
        );
    }
    derived.extend(implemented.intersection(&public).cloned());
    // Stage and IR shapes are classified through their serialized concrete aliases.
    // Host aliases carry Rust identities and must remain outside this census.
    let aliases: BTreeSet<_> = shape_aliases
        .iter()
        .filter(|(_, (target, serializable))| {
            *serializable
                && (stage_derived.contains(target)
                    || (target.starts_with("Ir") && derived.contains(target)))
        })
        .map(|(name, _)| name.clone())
        .collect();
    for (target, _) in shape_aliases.values() {
        stage_derived.remove(target);
        if target.starts_with("Ir") {
            derived.remove(target);
        }
    }
    derived.extend(stage_derived);
    derived.extend(aliases);
    derived
}

fn census() -> BTreeSet<String> {
    let mut sources = Vec::new();
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for directory in [manifest.join("../krs-ir/src"), manifest.join("src")] {
        rust_sources(&directory, &mut sources);
    }
    deserializable_names(&sources)
}

#[test]
fn serde_census_preserves_concrete_shape_aliases() {
    let source = syn::parse_file(
        r"
        stage_shape! {
            #[derive(serde::Deserialize)]
            pub struct Term<S: Stage> {
                pub sort: S::Sort => [sort],
            }
        }
        pub type WireTerm = Term<WireStage>;
        pub type HostTerm = Term<HostStage>;
        pub type DescriptorTerm = Term<DescriptorStage>;
        stage_shape! {
            #[derive(Deserialize)]
            pub enum Payload<S: Stage, H => head => H2> {
                Head(value: H => [via head]),
            }
        }
        pub type DescriptorPayload = Payload<DescriptorStage, DescriptorHeadRule>;
        pub type HostDescriptorPayload = Payload<HostStage, HostHeadRule>;
        #[derive(Deserialize)]
        pub struct ProtocolTerm<T> {
            pub value: T,
        }
        protocol_shape! {
            #[derive(Deserialize)]
            pub struct ProtocolField<T> {
                pub value: T => [map],
            }
        }
        mod semantic {
            #[derive(Deserialize)]
            pub struct Term<T> {
                pub value: T,
            }
        }
        ",
    )
    .unwrap();
    assert_eq!(
        deserializable_names(&[source]),
        BTreeSet::from([
            "WireTerm".to_owned(),
            "DescriptorTerm".to_owned(),
            "DescriptorPayload".to_owned(),
            "ProtocolTerm".to_owned(),
            "ProtocolField".to_owned(),
            "Term".to_owned(),
        ])
    );
}

#[test]
fn serde_census_preserves_concrete_ir_aliases() {
    let source = syn::parse_file(
        r"
        #[derive(Deserialize)]
        pub struct IrTerm<L: IrLevel> { pub sort: L::Sort }
        pub type SemanticTerm = IrTerm<SemanticLevel>;
        pub type DefinitionTerm = IrTerm<DefinitionLevel>;
        #[derive(Deserialize)]
        pub enum IrSortRef<D> { Declared(D) }
        pub type SemanticSortRef = IrSortRef<StableItemId>;
        pub type DefinitionSortRef = IrSortRef<SymbolId>;
        #[derive(Deserialize)]
        pub struct IrRulePriority { pub value: u32 }
        pub type SemanticRulePriority = crate::IrRulePriority;
        pub type DefinitionRulePriority = crate::IrRulePriority;
        ",
    )
    .unwrap();
    assert_eq!(
        deserializable_names(&[source]),
        BTreeSet::from([
            "SemanticTerm".to_owned(),
            "DefinitionTerm".to_owned(),
            "SemanticSortRef".to_owned(),
            "DefinitionSortRef".to_owned(),
            "SemanticRulePriority".to_owned(),
            "DefinitionRulePriority".to_owned(),
        ]),
    );
}

#[expect(
    clippy::too_many_lines,
    reason = "One registry builder traces and classifies the complete public IR schema."
)]
fn registry() -> Registry {
    let samples = samples();
    let mut tracer = Tracer::new(config());
    let mut digest_tracer = Tracer::new(digest_config());
    let mut classified = BTreeSet::new();
    let mut probed = BTreeSet::new();
    macro_rules! trace_values {
        ($name:ident : $ty:ty) => {{
            let mut probe = Tracer::new(config());
            let (_, values) = if probe.trace_type::<$ty>(&samples).is_ok() {
                tracer.trace_type::<$ty>(&samples).unwrap()
            } else {
                digest_tracer
                    .trace_type::<$ty>(&samples)
                    .unwrap_or_else(|error| {
                        panic!(
                            "{} unexpectedly failed reflection: {error:?}",
                            stringify!($name)
                        )
                    })
            };
            assert!(classified.insert(stringify!($name).to_owned()));
            values
        }};
    }
    // Every traced value of a rendered type is rendered; a decoded-only wire shape is not
    // serializable, so no artifact can contain it.
    macro_rules! trace {
        (decoded $name:ident : $ty:ty) => {
            trace_values!($name: $ty);
        };
        // A wire-stage shape has no equality, so its round trip is checked on its encoding,
        // decoded and encoded again.
        (wire $name:ident : $ty:ty) => {
            for value in &trace_values!($name: $ty) {
                let json = schema_samples::assert_renders(stringify!($name), value);
                let decoded: $ty = serde_json::from_value(json.clone()).unwrap();
                assert_eq!(
                    serde_json::to_value(decoded).unwrap(),
                    json,
                    "{} round trip",
                    stringify!($name)
                );
            }
        };
        ($name:ident : $ty:ty) => {
            for value in &trace_values!($name: $ty) {
                schema_samples::assert_renders(stringify!($name), value);
                schema_samples::assert_round_trips(stringify!($name), value);
            }
        };
    }
    trace!(BuiltinOperation: BuiltinOperation);
    trace!(BuiltinOperator: BuiltinOperator);
    trace!(ListNotation: ListNotation);
    trace!(CollectionMethod: CollectionMethod);
    trace!(BuiltinSort: BuiltinSort);
    trace!(SortedByKey: krs_ir::sorted::SortedByKey<ModuleId>);
    trace!(CellCollectionType: CellCollectionType);
    trace!(CellSortArgument: CellSortArgument<String>);
    trace!(CellColor: CellColor);
    trace!(CellMultiplicity: CellMultiplicity);
    trace!(CellClauseKind: CellClauseKind);
    trace!(CellStream: CellStream);
    trace!(CellWrapper: CellWrapper);
    trace!(ClaimModality: ClaimModality);
    trace!(EvaluationKind: EvaluationKind);
    trace!(CollectorMeasureDocument: CollectorMeasureDocument);
    trace!(CollectorPathProbe: CollectorPathProbe);
    trace!(CollectorWorkspaceDependencyCheck: CollectorWorkspaceDependencyCheck);
    trace!(CollectorReadSet: CollectorReadSet);
    trace!(CountersDocument: CountersDocument);
    trace!(DescriptorApplicationHeadClass: DescriptorApplicationHeadClass);
    trace!(SortTestKind: SortTestKind);
    trace!(DescriptorAssociativitySentence: DescriptorAssociativitySentence);
    trace!(DescriptorLexical: DescriptorLexical);
    trace!(DescriptorLayoutRegex: DescriptorLayoutRegex);
    trace!(DescriptorSpecModuleName: DescriptorSpecModuleName);
    trace!(DescriptorModuleImport: DescriptorModuleImport);
    trace!(DescriptorCellColor: DescriptorCellColor);
    trace!(DescriptorCellDeclarationReference: DescriptorCellDeclarationReference);
    trace!(DescriptorCellIdentity: DescriptorCellIdentity);
    trace!(DescriptorCellMultiplicity: DescriptorCellMultiplicity);
    trace!(DescriptorCellStream: DescriptorCellStream);
    trace!(DescriptorCellExit: DescriptorCellExit);
    trace!(DescriptorCellInitial: DescriptorCellInitial);
    trace!(DescriptorCellUnobservable: DescriptorCellUnobservable);
    trace!(DescriptorInitializerAbsent: DescriptorInitializerAbsent);
    trace!(InstanceOrdering: InstanceOrdering);
    trace!(InstanceDelimiter: InstanceDelimiter);
    trace!(DescriptorCellName: DescriptorCellName);
    trace!(DescriptorCellReference: DescriptorCellReference);
    trace!(decoded DescriptorCellTypeWire: krs_ir::transport::configuration::DescriptorCellTypeWire);
    {
        let mut probe = Tracer::new(
            TracerConfig::default()
                .is_human_readable(true)
                .default_string_value("Map".to_owned()),
        );
        let (_, values) = probe
            .trace_type::<DescriptorCellCollectionType>(&Samples::new())
            .unwrap();
        for value in &values {
            schema_samples::assert_renders("DescriptorCellCollectionType", value);
        }
        assert!(classified.insert("DescriptorCellCollectionType".to_owned()));
    }
    trace!(DescriptorColorEntry: DescriptorColorEntry);
    trace!(DescriptorContextAliasReference: DescriptorContextAliasReference);
    trace!(DescriptorSortParent: DescriptorSortParent);
    trace!(DescriptorFieldReference: DescriptorFieldReference);
    trace!(DescriptorGroupReference: DescriptorGroupReference);
    trace!(DescriptorKSequenceNotation: DescriptorKSequenceNotation);
    trace!(DescriptorLexicalPrecedence: DescriptorLexicalPrecedence);
    trace!(decoded DescriptorPrecedenceChainWire: krs_ir::transport::grammar::DescriptorPrecedenceChainWire);
    trace!(DescriptorRuleLabel: DescriptorRuleLabel);
    trace!(DescriptorRulePriority: DescriptorRulePriority);
    trace!(DescriptorNondetGroup: DescriptorNondetGroup);
    trace!(DescriptorSkippedOperand: DescriptorSkippedOperand);
    trace!(DescriptorSimplification: DescriptorSimplification);
    trace!(DescriptorEquationAttributes: DescriptorEquationAttributes);
    trace!(DescriptorMatchRestriction: DescriptorMatchRestriction);
    trace!(DescriptorRestriction: DescriptorRestriction);
    trace!(DescriptorRestrictionVariable: DescriptorRestrictionVariable);
    trace!(DescriptorUnboundVariables: DescriptorUnboundVariables);
    trace!(DescriptorUnboundVariable: DescriptorUnboundVariable);
    trace!(DescriptorSimplificationPriority: DescriptorSimplificationPriority);
    trace!(ExplicitSymbol: ExplicitSymbol);
    trace!(GroupAssociativity: GroupAssociativity);
    trace!(HookOperation: HookOperation);
    trace!(ItemKind: ItemKind);
    trace!(LabelId: LabelId);
    trace!(LabelIdentity: LabelIdentity);
    trace!(ListOperation: ListOperation);
    trace!(MlConnective: MlConnective);
    trace!(MapOperation: MapOperation);
    trace!(ModuleId: ModuleId);
    trace!(PackageId: PackageId);
    trace!(ProductionFieldId: ProductionFieldId);
    trace!(ProductionGroupId: ProductionGroupId);
    trace!(ProvenanceKey: ProvenanceKey);
    trace!(ProvenanceRole: ProvenanceRole);
    trace!(RangedOriginKind: RangedOriginKind);
    trace!(SchemaVersion: SchemaVersion);
    trace!(SemanticId: SemanticId);
    trace!(SentenceKind: SentenceKind);
    trace!(SetOperation: SetOperation);
    trace!(TokenOperation: TokenOperation);
    trace!(Sha256Digest: Sha256Digest);
    trace!(SortDescriptor: SortDescriptor);
    trace!(SourceFileId: SourceFileId);
    trace!(SourceMapKey: SourceMapKey);
    trace!(SourceRange: SourceRange);
    trace!(Position: Position);
    trace!(Span: Span);
    trace!(StableItemId: StableItemId);
    trace!(StrictnessKind: StrictnessKind);
    trace!(SortParameterId: SortParameterId);
    trace!(SymbolId: SymbolId);
    trace!(DeclarationPath: DeclarationPath);
    trace!(SymbolIdentity: SymbolIdentity);
    trace!(SymbolKind: SymbolKind);
    trace!(IntLiterals: IntLiterals);
    trace!(RawKProfile: RawKProfile);
    trace!(RawSentenceKind: RawSentenceKind);
    trace!(EndClass: krs_ir::EndClass);
    trace!(EndRole: krs_ir::EndRole);
    trace!(EndForm: krs_ir::EndForm);
    trace!(ModuleRole: ModuleRole);
    trace!(PackageSettings: PackageSettings);
    trace!(HooksSettings: HooksSettings);
    trace!(DescriptorHookReference: DescriptorHookReference);
    trace!(HookPackageName: HookPackageName);
    trace!(HookFunctionSignature: HookFunctionSignature);
    trace!(HookKind: HookKind);
    trace!(HookSort: HookSort);
    trace!(HookConstructorRequirement: HookConstructorRequirement);
    trace!(HookDefinedness: HookDefinedness);
    trace!(HookChosenClass: HookChosenClass);
    trace!(TimingsDocument: TimingsDocument);
    trace!(TransformationOriginKind: TransformationOriginKind);
    trace!(InsertedNode: InsertedNode);
    trace!(TypeSlot: TypeSlot);
    trace!(ItemSlot: ItemSlot);
    trace!(TargetSlot: TargetSlot);
    trace!(HookSlot: HookSlot);
    trace!(wire WireApplicationReference: WireApplicationReference);
    trace!(wire WireConfigurationReference: WireConfigurationReference);
    trace!(wire WireCellIdentity: WireCellIdentity);
    trace!(wire WireCellReference: WireCellReference);
    trace!(wire WireCellDeclarationReference: WireCellDeclarationReference);
    trace!(wire WireSortDescriptor: WireSortDescriptor);
    trace!(wire WireConstructorDescriptor: WireConstructorDescriptor);
    trace!(wire WireConstructorFieldDescriptor: WireConstructorFieldDescriptor);
    trace!(wire WireConstructorSortArgument: WireConstructorSortArgument);
    trace!(wire WireContextAliasReference: WireContextAliasReference);
    trace!(wire WireHookReference: WireHookReference);
    trace!(wire WireHeadRuleCellReference: WireHeadRuleCellReference);
    trace!(wire WireSortReference: WireSortReference);
    trace!(wire WireTypeReference: WireTypeReference);
    trace!(ProtocolCellDeclaration: ProtocolCellDeclaration<String>);
    trace!(ProtocolConfigurationVariable: ProtocolConfigurationVariable<String, String>);
    trace!(ProtocolInitializerTerm: ProtocolInitializerTerm<String>);
    trace!(ProtocolKSequenceItem: ProtocolKSequenceItem<String>);
    trace!(ProtocolKSequence: ProtocolKSequence<String>);
    trace!(ProtocolMapItem: ProtocolMapItem<String>);
    trace!(ProtocolSortArgument: ProtocolSortArgument<String>);
    trace!(ProtocolConfigurationInitializer: ProtocolConfigurationInitializer<String,String,String>);
    trace!(ProtocolHeadRuleBinding: ProtocolHeadRuleBinding<String>);
    trace!(HeadRuleClaim: HeadRuleClaim);
    trace!(PatternDecl: PatternDecl);
    trace!(PatternExpect: PatternExpect);
    trace!(HeadRuleComputationCell: HeadRuleComputationCell);
    trace!(DescriptorComputationCell: DescriptorComputationCell);
    trace!(ProtocolHeadRuleMapEntry: ProtocolHeadRuleMapEntry<String>);
    trace!(ProtocolHeadRuleSplice: ProtocolHeadRuleSplice<String>);
    trace!(ProtocolHeadRuleSpliceItem: ProtocolHeadRuleSpliceItem<String>);
    trace!(ProtocolTypedBinding: ProtocolTypedBinding<String>);
    trace!(ProtocolRuleKSequenceItem: ProtocolRuleKSequenceItem<String>);
    trace!(ProtocolRuleMapItem: ProtocolRuleMapItem<String>);
    let listed: BTreeSet<_> = UNTRACEABLE
        .iter()
        .flat_map(|group| group.iter().copied())
        .map(str::to_owned)
        .collect();
    assert_eq!(
        listed.len(),
        UNTRACEABLE.iter().map(|group| group.len()).sum::<usize>(),
        "duplicate untraceable type"
    );
    macro_rules! unsupported {
        ($name:ident : $ty:ty) => {{
            let mut probe = Tracer::new(config());
            let error = probe.trace_type::<$ty>(&samples).unwrap_err();
            assert!(
                matches!(error, Error::NotSupported(_)),
                "{} changed reflection status: {error:?}",
                stringify!($name)
            );
            assert!(classified.insert(stringify!($name).to_owned()));
            probed.insert(stringify!($name).to_owned());
        }};
    }
    macro_rules! refined {
        ($name:ident : $ty:ty) => {{
            let mut probe = Tracer::new(config());
            assert!(
                probe.trace_type::<$ty>(&samples).is_err(),
                "{} requires a valid sample",
                stringify!($name)
            );
            assert!(classified.insert(stringify!($name).to_owned()));
            probed.insert(stringify!($name).to_owned());
        }};
    }
    // A container whose trace first reaches a refined descendant fails with that type's rejection.
    macro_rules! reaches_refined {
        ($name:ident : $ty:ty) => {{
            let mut probe = Tracer::new(config());
            let error = probe.trace_type::<$ty>(&samples).unwrap_err();
            assert!(
                matches!(error, Error::Custom(_)),
                "{} changed reflection status: {error:?}",
                stringify!($name)
            );
            assert!(classified.insert(stringify!($name).to_owned()));
            probed.insert(stringify!($name).to_owned());
        }};
    }
    refined!(DescriptorPrecedenceChain: DescriptorPrecedenceChain);
    refined!(DescriptorCellType: DescriptorCellType);
    refined!(Arguments: Arguments<DescriptorStage>);
    refined!(AtLeastTwo: AtLeastTwo<String>);
    refined!(ConfigurationSentenceKind: ConfigurationSentenceKind);
    refined!(IrRewrite: IrRewrite<SemanticLevel>);
    refined!(TermMapOperation: TermMapOperation);
    refined!(PackageCrateName: PackageCrateName);
    unsupported!(CellAttribute: CellAttribute);
    unsupported!(CellContentFrame: CellContentFrame);
    unsupported!(ConfigurationRoot: ConfigurationRoot);
    unsupported!(ConstructorDescriptor: ConstructorDescriptor);
    unsupported!(ConstructorFieldDescriptor: ConstructorFieldDescriptor);
    unsupported!(ConstructorSortArgumentDescriptor: ConstructorSortArgumentDescriptor);
    unsupported!(ContextAliasSentence: ContextAliasSentence);
    unsupported!(DefinitionClaim: DefinitionClaim);
    unsupported!(DefinitionScopedBinder: DefinitionScopedBinder);
    unsupported!(DefinitionEvaluationStep: DefinitionEvaluationStep);
    unsupported!(IrEvaluationResult: IrEvaluationResult<SemanticLevel>);
    unsupported!(DefinitionIr: DefinitionIr);
    unsupported!(DefinitionModule: DefinitionModule);
    unsupported!(DefinitionRuleBody: DefinitionRuleBody);
    unsupported!(DefinitionCondition: DefinitionCondition);
    unsupported!(SemanticCondition: SemanticCondition);
    unsupported!(DefinitionMlPredicate: DefinitionMlPredicate);
    unsupported!(SemanticMlPredicate: SemanticMlPredicate);
    unsupported!(IrMlKind: IrMlKind<SemanticLevel>);
    unsupported!(IrPredicateRewrite: IrPredicateRewrite<SemanticLevel>);
    unsupported!(DefinitionRuleCondition: DefinitionRuleCondition);
    unsupported!(DefinitionRulePriority: DefinitionRulePriority);
    unsupported!(DefinitionSimplification: DefinitionSimplification);
    unsupported!(IrMatchRestriction: IrMatchRestriction);
    unsupported!(IrRestriction: IrRestriction);
    unsupported!(IrRestrictionVariable: IrRestrictionVariable);
    unsupported!(IrUnboundVariables: IrUnboundVariables);
    unsupported!(IrUnboundVariable: IrUnboundVariable);
    unsupported!(DefinitionSimplificationPriority: DefinitionSimplificationPriority);
    unsupported!(DefinitionSortRef: DefinitionSortRef);
    unsupported!(DefinitionTerm: DefinitionTerm);
    unsupported!(DefinitionTermKind: DefinitionTermKind);
    unsupported!(DefinitionVariable: DefinitionVariable);
    unsupported!(Descriptor: Descriptor);
    unsupported!(DescriptorApplicationRef: DescriptorApplicationRef);
    unsupported!(DescriptorApplicationReference: DescriptorApplicationReference);
    unsupported!(DescriptorBundle: DescriptorBundle);
    unsupported!(DescriptorCellTermField: DescriptorCellTermField);
    unsupported!(DescriptorMapTermEntry: DescriptorMapTermEntry);
    unsupported!(DescriptorClaim: DescriptorClaim);
    unsupported!(DescriptorConfigurationReference: DescriptorConfigurationReference);
    unsupported!(DescriptorSubject: DescriptorSubject);
    unsupported!(DescriptorClaimBinder: DescriptorClaimBinder);
    unsupported!(DescriptorEvaluationStep: DescriptorEvaluationStep);
    unsupported!(DescriptorConfigurationRoot: DescriptorConfigurationRoot);
    unsupported!(DescriptorConfigurationRule: DescriptorConfigurationRule);
    unsupported!(DescriptorContextAlias: DescriptorContextAlias);
    unsupported!(ConstantDescriptor: ConstantDescriptor);
    unsupported!(DescriptorFunctionContext: DescriptorFunctionContext);
    unsupported!(DefinitionFunctionContext: DefinitionFunctionContext);
    unsupported!(DescriptorDeclaration: DescriptorDeclaration);
    unsupported!(DescriptorFixedConfiguration: DescriptorFixedConfiguration);
    unsupported!(DescriptorFormatFragment: DescriptorFormatFragment);
    unsupported!(DescriptorHeadRule: DescriptorHeadRule);
    unsupported!(DescriptorLiteral: DescriptorLiteral);
    unsupported!(DescriptorNodeOrigin: DescriptorNodeOrigin);
    unsupported!(DescriptorPayload: DescriptorPayload);
    unsupported!(DescriptorProduction: DescriptorProduction);
    unsupported!(DescriptorProductionAttribute: DescriptorProductionAttribute);
    unsupported!(DescriptorProductionItem: DescriptorProductionItem);
    unsupported!(DescriptorProductionOwner: DescriptorProductionOwner);
    unsupported!(DescriptorProvenance: DescriptorProvenance);
    unsupported!(DescriptorRuleCondition: DescriptorRuleCondition);
    unsupported!(DescriptorSmtFragment: DescriptorSmtFragment);
    unsupported!(DescriptorSortRef: DescriptorSortRef);
    unsupported!(DescriptorSortReference: DescriptorSortReference);
    unsupported!(DescriptorTerm: DescriptorTerm);
    unsupported!(DescriptorTermArgument: DescriptorTermArgument);
    unsupported!(FormatFragment: FormatFragment);
    unsupported!(GrammarDescriptor: GrammarDescriptor);
    unsupported!(GroupAssociativitySentence: GroupAssociativitySentence);
    unsupported!(LayoutSentence: LayoutSentence);
    unsupported!(LexicalSentence: LexicalSentence);
    unsupported!(NodeOrigin: NodeOrigin);
    unsupported!(OriginFrame: OriginFrame);
    unsupported!(OriginStack: OriginStack);
    unsupported!(PrecedenceRelation: PrecedenceRelation);
    unsupported!(RawSentence: RawSentence);
    unsupported!(ProductionContextAliasReference: ProductionContextAliasReference);
    unsupported!(ProductionFieldReference: ProductionFieldReference);
    unsupported!(ProductionGroupIdentity: ProductionGroupIdentity);
    unsupported!(ProductionSentence: ProductionSentence);
    unsupported!(ProtocolRuleFrame: ProtocolRuleFrame);
    unsupported!(RuleSentence: RuleSentence);
    unsupported!(RustVisibility: RustVisibility);
    unsupported!(SemanticClaim: SemanticClaim);
    unsupported!(SemanticScopedBinder: SemanticScopedBinder);
    unsupported!(SemanticEvaluationStep: SemanticEvaluationStep);
    unsupported!(SemanticContextAlias: SemanticContextAlias);
    unsupported!(SemanticFunctionContext: SemanticFunctionContext);
    unsupported!(SemanticModule: SemanticModule);
    unsupported!(SemanticNondetGroup: SemanticNondetGroup);
    unsupported!(SemanticProduction: SemanticProduction);
    unsupported!(SemanticRule: SemanticRule);
    unsupported!(SemanticRuleBody: SemanticRuleBody);
    unsupported!(SemanticRuleCondition: SemanticRuleCondition);
    unsupported!(SemanticRuleLabel: SemanticRuleLabel);
    unsupported!(SemanticRulePriority: SemanticRulePriority);
    unsupported!(SemanticSimplification: SemanticSimplification);
    unsupported!(SemanticSimplificationPriority: SemanticSimplificationPriority);
    unsupported!(SemanticSort: SemanticSort);
    unsupported!(SemanticSortRef: SemanticSortRef);
    unsupported!(SemanticSubsort: SemanticSubsort);
    unsupported!(SemanticTerm: SemanticTerm);
    unsupported!(SemanticTermKind: SemanticTermKind);
    unsupported!(SemanticTheory: SemanticTheory);
    unsupported!(SemanticVariable: SemanticVariable);
    unsupported!(SmtFragment: SmtFragment);
    unsupported!(StructuredRuleDescriptor: StructuredRuleDescriptor);
    unsupported!(SubsortSentence: SubsortSentence);
    unsupported!(SyntaxSortSentence: SyntaxSortSentence);
    unsupported!(WireCellTermField: WireCellTermField);
    unsupported!(WireMapTermEntry: WireMapTermEntry);
    unsupported!(WireGrammarDescriptor: WireGrammarDescriptor);
    unsupported!(WireClaim: WireClaim);
    trace!(wire WireClaimBinder: WireClaimBinder);
    trace!(wire WireEvaluationStep: WireEvaluationStep);
    unsupported!(WireConfigurationRule: WireConfigurationRule);
    unsupported!(WireContextAlias: WireContextAlias);
    unsupported!(WireConstant: WireConstant);
    unsupported!(WireFunctionContext: WireFunctionContext);
    unsupported!(WireFixedConfiguration: WireFixedConfiguration);
    unsupported!(WireHeadRule: WireHeadRule);
    unsupported!(WirePayload: WirePayload);
    unsupported!(WireProduction: WireProduction);
    unsupported!(WireProductionAttribute: WireProductionAttribute);
    unsupported!(WireProductionItem: WireProductionItem);
    unsupported!(WireProductionOwner: WireProductionOwner);
    unsupported!(WireRuleCondition: WireRuleCondition);
    unsupported!(WireStructuredRule: WireStructuredRule);
    unsupported!(WireTerm: WireTerm);
    unsupported!(WireTermArgument: WireTermArgument);
    unsupported!(ApplicationRef: ApplicationRef<String, String>);
    unsupported!(GeneratedOperation: GeneratedOperation<SemanticSortRef>);
    unsupported!(GrammarProductionItem: GrammarProductionItem<String>);
    unsupported!(GrammarProductionItemKind: GrammarProductionItemKind<String>);
    unsupported!(ProductionResultSort: ProductionResultSort<String>);
    unsupported!(ProductionAttribute: ProductionAttribute<String, String>);
    unsupported!(FixedCell: FixedCell<String,String>);
    unsupported!(FixedCellContent: FixedCellContent<String,String>);
    unsupported!(FixedConfigurationVariable: FixedConfigurationVariable<String, String>);
    unsupported!(FixedInitializerCell: FixedInitializerCell<String,String>);
    unsupported!(FixedInitializerContent: FixedInitializerContent<String,String>);
    unsupported!(FixedConfiguration: FixedConfiguration<String,String,String>);
    unsupported!(CellPost: CellPost<String>);
    unsupported!(FixedCellClause: FixedCellClause<String,String>);
    unsupported!(FixedCellPattern: FixedCellPattern<String,String>);
    unsupported!(FixedConfigurationPattern: FixedConfigurationPattern<String,String>);
    unsupported!(FixedConfigurationRewrite: FixedConfigurationRewrite<String,String>);
    unsupported!(ConfigurationClause: ConfigurationClause<String,String>);
    unsupported!(Presence: Presence<String>);
    unsupported!(OptionalCellClause: OptionalCellClause<String,String>);
    unsupported!(InstanceChild: InstanceChild<String,String>);
    unsupported!(InstanceClause: InstanceClause<String,String>);
    unsupported!(InstancesClause: InstancesClause<String,String>);
    unsupported!(ProtocolInstanceRest: ProtocolInstanceRest);
    unsupported!(ProtocolRuleInstance: ProtocolRuleInstance<String>);
    unsupported!(ProtocolRuleInstanceField: ProtocolRuleInstanceField<String>);
    unsupported!(ProtocolRuleInstances: ProtocolRuleInstances<String>);
    unsupported!(ProtocolRecordRest: ProtocolRecordRest);
    unsupported!(ProtocolRuleRecord: ProtocolRuleRecord<String>);
    unsupported!(ProtocolCellContent: ProtocolCellContent<String,String>);
    reaches_refined!(ProtocolCellField: ProtocolCellField<String,String,String>);
    unsupported!(ProtocolMapBody: ProtocolMapBody<String>);
    unsupported!(ProtocolMap: ProtocolMap<String>);
    unsupported!(ProtocolInitializerStateTerm: ProtocolInitializerStateTerm<String>);
    unsupported!(ProtocolInitializerCellContent: ProtocolInitializerCellContent<String,String,String>);
    unsupported!(ProtocolInitializerCell: ProtocolInitializerCell<String,String,String>);
    unsupported!(ProtocolHeadRuleResult: ProtocolHeadRuleResult<String>);
    unsupported!(ProtocolHeadRuleBracketAlternative: ProtocolHeadRuleBracketAlternative<String,String,String>);
    unsupported!(ProtocolHeadRuleHead: ProtocolHeadRuleHead<String>);
    unsupported!(ProtocolHeadRuleList: ProtocolHeadRuleList<String>);
    unsupported!(ProtocolHeadRuleListRest: ProtocolHeadRuleListRest<String>);
    unsupported!(ProtocolHeadRuleExtra: ProtocolHeadRuleExtra<String,String>);
    unsupported!(ProtocolRuleBindingKind: ProtocolRuleBindingKind<String>);
    unsupported!(ProtocolRuleBinding: ProtocolRuleBinding<String>);
    unsupported!(ProtocolRuleKSequence: ProtocolRuleKSequence<String>);
    unsupported!(ProtocolRuleMapBody: ProtocolRuleMapBody<String>);
    unsupported!(ProtocolRuleMap: ProtocolRuleMap<String>);
    unsupported!(ProtocolRuleStateTerm: ProtocolRuleStateTerm<String>);
    unsupported!(ProtocolRuleCell: ProtocolRuleCell<String,String>);
    unsupported!(ProtocolRuleCells: ProtocolRuleCells<String,String>);
    unsupported!(ProtocolContextAliasBindingKind: ProtocolContextAliasBindingKind<String>);
    unsupported!(ProtocolContextAliasBinding: ProtocolContextAliasBinding<String>);
    unsupported!(DefinitionSentence: DefinitionSentence);
    assert_eq!(
        probed, listed,
        "the untraceable lists must name exactly the probed types"
    );
    assert_eq!(
        classified,
        census(),
        "every public Deserialize type must be traced or listed as unsupported"
    );
    let mut registry = tracer.registry().unwrap();
    for (name, format) in digest_tracer.registry().unwrap() {
        if let Some(existing) = registry.get_mut(&name) {
            existing.unify(format).unwrap();
        } else {
            registry.insert(name, format);
        }
    }
    registry
}

#[test]
fn krs_ir_schema_shape_is_pinned() {
    let actual = format!("{}\n", serde_json::to_string_pretty(&registry()).unwrap());
    assert_versioned_pin(
        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests")),
        &format!("schema/krs_ir-{}.json", SchemaVersion::CURRENT.0),
        "SchemaVersion::CURRENT and Krs.lock [schemas] krs_ir",
        &actual,
    );
}

/// A command that discards the JSON artifacts judges a definition by its K
/// emission alone, which is sound only if rendering cannot fail where emission
/// succeeds. `serde_json` fails only on a map key that is not a string or a
/// serializer that fails, so every sample of every schema type, traced (one
/// value per variant) or untraced (the samples corpus, the IR roots among
/// them), is rendered with the canonical encoder. This catches a failure that
/// follows from a sampled shape, such as a non-string key in a non-empty map
/// sample or a flatten of a non-map; it cannot catch a serializer that fails
/// only for values no sample holds, which the custom impls exclude by
/// delegating to derived shapes.
#[test]
fn every_schema_sample_renders_as_canonical_json() {
    registry();
    let corpus = schema_samples::corpus();
    for root in ["DescriptorBundle", "SemanticTheory", "DefinitionIr"] {
        assert!(corpus.contains_key(root), "{root} has samples");
    }
}

/// The shell shapes `ProtocolMap`, `ProtocolRuleKSequence` and
/// `ProtocolRuleMap`, the terms, constants and readable clauses reach
/// tagged enums, which the registry cannot trace, so their key fields'
/// optionality is checked against their samples.
#[test]
fn untraced_key_fields_are_required() {
    schema_samples::assert_required_key_fields();
}

#[test]
fn unsupported_samples_are_pinned() {
    let mut corpus = schema_samples::corpus();
    let listed: BTreeSet<_> = UNTRACEABLE
        .iter()
        .flat_map(|group| group.iter().copied())
        .collect();
    assert_eq!(corpus.keys().copied().collect::<BTreeSet<_>>(), listed);
    // The registry sees `ProvenanceRole` only as a string, so its closed catalog is pinned here.
    corpus.insert(
        "ProvenanceRole",
        ProvenanceRole::ALL
            .iter()
            .map(|role| serde_json::to_value(role).unwrap())
            .collect(),
    );
    let actual = format!("{}\n", serde_json::to_string_pretty(&corpus).unwrap());
    assert_versioned_pin(
        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests")),
        &format!("schema/krs_ir-{}.samples.json", SchemaVersion::CURRENT.0),
        "SchemaVersion::CURRENT and Krs.lock [schemas] krs_ir",
        &actual,
    );
}
