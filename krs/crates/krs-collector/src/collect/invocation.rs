//! Reparsing of shared authored KRS invocations and comparison with host payloads.

use krs_syntax::KrsSyntax;
use std::collections::BTreeMap;

use krs_ir::{HostDescriptorPayload, ProvenanceKey, RustVisibility, StableItemId};
use krs_syntax::surface::{
    AttributeMacro, FunctionMacro, Invocation, InvocationKind, InvocationNode, item_owners,
    path_text,
};
use krs_syntax::{
    ConfigurationDeclaration, ConstructorDeclaration, EnumConstructorDeclaration,
    InitializerFunction, ProductionAttribute, ProductionItem, ProvenanceAnchor, ProvenanceRole,
    RuleDescriptor, RuleItem, RuleSentence, SortDeclaration, SortsEntry, StateClaimItem,
    StateContextAliasItem, StateRuleItem, SubsortDeclaration, TokenDeclaration,
    parse_seqstrict_attribute, parse_strict_attribute,
};
use proc_macro2::TokenStream;
use syn::ext::IdentExt;
use syn::spanned::Spanned;
use syn::{Attribute, ImplItem, Item, Meta, TraitItem};

use super::provenance::{Coordinates, token_coordinates};
use crate::facade::AttributeResolver;
use crate::{CollectionError, CollectionErrorKind};

#[derive(Clone, Debug)]
pub(super) struct ParsedInvocation {
    pub(super) primary: ProvenanceKey,
    pub(super) item_name: String,
    pub(super) anchors: BTreeMap<ProvenanceKey, Coordinates>,
    payload: ParsedInvocationPayload,
    pub(super) visibility: RustVisibility,
    pub(super) explicit_symbol: Option<krs_ir::ExplicitSymbol>,
    /// A `cells!` sentence's authored fields, which the entry-admission table judges once the
    /// cells' kinds are collected ([`super::cell_entries`]).
    pub(super) cells: Option<super::cell_entries::ParsedCells<Coordinates>>,
    /// A `raw_k!` text's first character in the file, when its literal's content is its value
    /// byte for byte ([`raw_text_start`]).
    pub(super) raw_text_start: Option<krs_ir::Position>,
}

#[derive(Clone, Debug)]
enum ParsedInvocationPayload {
    Declaration,
    Rule {
        bindings: Vec<String>,
    },
    HeadRule {
        bindings: Vec<String>,
        lhs: String,
        result_kind: String,
        extras: Vec<(String, String)>,
    },
    Configuration,
}

pub(super) fn collect_invocations(
    syntax: &syn::File,
    invocations: &[Invocation<'_>],
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    if let Some(error) = invocations.iter().find_map(facade_attribute_on_macro) {
        return Err(error);
    }
    collect_module_items(&syntax.items, &item_owners(invocations), resolver, output)
}

/// Rejects a facade attribute on an item, impl-item, or trait-item macro,
/// which rustc expands in place of the macro.
fn facade_attribute_on_macro(invocation: &Invocation<'_>) -> Option<CollectionError> {
    let InvocationKind::Attribute(attribute) = &invocation.kind else {
        return None;
    };
    if !matches!(
        invocation.node,
        InvocationNode::Item(Item::Macro(_))
            | InvocationNode::ImplItem(ImplItem::Macro(_))
            | InvocationNode::TraitItem(TraitItem::Macro(_))
    ) {
        return None;
    }
    let attribute = &attribute.attributes[attribute.facade_index];
    Some(
        CollectionError::new(
            CollectionErrorKind::FacadeAttributeOnMacro,
            format!(
                "facade attribute `{}` annotates a macro; rustc expands a facade attribute before the macro it annotates, so KRS attributes apply only to the items they name",
                path_text(attribute.path()),
            ),
        )
        .with_span(attribute.span()),
    )
}

/// Walks module items in source order for per-item reparsing and checks.
/// Which item macros invoke KRS and their entries must come from the shared discovery list.
fn collect_module_items(
    items: &[Item],
    invocations: &BTreeMap<*const Item, &Invocation<'_>>,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let resolver = &resolver.scoped(items);
    for item in items {
        if let Item::Trait(syn::ItemTrait { attrs, .. })
        | Item::Struct(syn::ItemStruct { attrs, .. })
        | Item::Enum(syn::ItemEnum { attrs, .. })
        | Item::Fn(syn::ItemFn { attrs, .. })
        | Item::Impl(syn::ItemImpl { attrs, .. })
        | Item::Type(syn::ItemType { attrs, .. })
        | Item::Const(syn::ItemConst { attrs, .. }) = item
        {
            resolver.check(attrs)?;
        }
        let invocation = invocations.get(&std::ptr::from_ref(item));
        match item {
            Item::Trait(item) => collect_trait_invocations(item, resolver, output)?,
            Item::Struct(item) => collect_struct_invocations(item, resolver, output)?,
            Item::Enum(item) if invocation.is_some() => {
                collect_enum_invocations(item, resolver, output)?;
            }
            Item::Fn(item_fn) => {
                let shorthand = krs_syntax::ShorthandItem::from_item(item)
                    .map(|shorthand| collect_function_shorthand(&shorthand, resolver, output))
                    .transpose()?
                    .unwrap_or(false);
                if !shorthand {
                    collect_fn_invocations(item_fn, resolver, output)?;
                }
            }
            Item::Verbatim(_) => {
                if let Some(shorthand) = krs_syntax::ShorthandItem::from_item(item) {
                    resolver.check(&shorthand.attrs)?;
                    collect_function_shorthand(&shorthand, resolver, output)?;
                }
            }
            Item::Impl(item) => collect_impl_invocations(item, resolver, output)?,
            Item::Type(item) => collect_type_invocations(item, resolver, output)?,
            Item::Const(item) => collect_const_invocations(item, resolver, output)?,
            Item::Macro(item) => {
                if let Some(invocation) = invocation
                    && let InvocationKind::Function { entry, .. } = &invocation.kind
                {
                    collect_macro_invocations(item, *entry, output)?;
                }
            }
            Item::Mod(module) => {
                collect_spec_module_invocation(module, resolver, output)?;
                if let Some((_, nested)) = &module.content {
                    collect_module_items(nested, invocations, resolver, output)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Reparses a `#[k::spec_module]` on an inline `mod` (KF-041).
fn collect_spec_module_invocation(
    module: &syn::ItemMod,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    for attribute in module
        .attrs
        .iter()
        .filter(|attribute| resolver.invokes(attribute, AttributeMacro::SpecModule))
    {
        let parsed = krs_syntax::SpecModuleAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let item = krs_syntax::SpecModuleItem::from_item(module.clone()).map_err(source_syntax)?;
        let anchors = item.descriptor_provenance(&parsed).map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::SpecModuleDeclaration,
            module.ident.to_string(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?);
    }
    Ok(())
}

fn collect_trait_invocations(
    item_trait: &syn::ItemTrait,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let (sort_visibility, sort_symbol) = declaration_metadata(
        resolver,
        &item_trait.vis,
        &item_trait.attrs,
        AttributeMacro::Sort,
    )?;
    for attribute in item_trait
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Sort))
    {
        let sort_attribute = krs_syntax::SortAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let declaration = SortDeclaration::from_item(item_trait.clone()).map_err(source_syntax)?;
        let alias = sort_attribute
            .checked_alias(&item_trait.ident)
            .map_err(source_syntax)?;
        if sort_attribute.parents().len() != declaration.parents().len() {
            return Err(CollectionError::new(
                CollectionErrorKind::SourceSyntax,
                "a reference sort must materialize one semantic parent path for each Rust marker supertrait",
            )
            .with_span(attribute.span()));
        }
        let anchors = sort_attribute
            .descriptor_provenance(&item_trait.ident, sort_symbol.as_ref())
            .map_err(source_syntax)?;
        output.push(with_declaration_metadata(
            parsed_invocation(
                ProvenanceRole::SortDeclaration,
                alias.to_string(),
                anchors,
                ParsedInvocationPayload::Declaration,
            )?,
            sort_visibility.clone(),
            sort_symbol.as_ref(),
        ));
    }
    collect_trait_brackets(item_trait, resolver, output)?;
    Ok(())
}

fn collect_trait_brackets(
    item_trait: &syn::ItemTrait,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    for attribute in item_trait
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Bracket))
    {
        let bracket = krs_syntax::BracketAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let sort_attribute = item_trait
            .attrs
            .iter()
            .find(|candidate| resolver.invokes(candidate, AttributeMacro::Sort))
            .map(|candidate| {
                krs_syntax::SortAttribute::parse_tokens(attribute_tokens(candidate)?)
                    .map_err(source_syntax)
            })
            .transpose()?;
        let semantic_name = sort_attribute.as_ref().map_or_else(
            || item_trait.ident.to_string(),
            |parsed| {
                parsed
                    .alias()
                    .map_or_else(|| item_trait.ident.to_string(), ToString::to_string)
            },
        );
        let anchors = bracket
            .sort_descriptor(sort_attribute.as_ref(), &item_trait.ident)
            .map_err(source_syntax)?
            .anchors()
            .to_vec();
        output.push(parsed_invocation(
            ProvenanceRole::BracketDeclaration,
            semantic_name,
            anchors,
            ParsedInvocationPayload::Declaration,
        )?);
    }
    Ok(())
}

fn collect_struct_invocations(
    item_struct: &syn::ItemStruct,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let (constructor_visibility, constructor_symbol) = declaration_metadata(
        resolver,
        &item_struct.vis,
        &item_struct.attrs,
        AttributeMacro::Constructor,
    )?;
    for attribute in item_struct
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Function))
    {
        let mut parsed = krs_syntax::FunctionAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let declaration =
            ConstructorDeclaration::from_item(item_struct.clone()).map_err(source_syntax)?;
        parsed
            .complete_default_syntax(&declaration)
            .map_err(source_syntax)?;
        let helpers = production_helpers(&item_struct.attrs, resolver)?;
        push_function_invocations(
            &parsed,
            item_struct,
            &declaration,
            &constructor_visibility,
            constructor_symbol.as_ref(),
            &helpers,
            output,
        )?;
    }
    collect_struct_constructors(
        item_struct,
        resolver,
        output,
        &constructor_visibility,
        constructor_symbol.as_ref(),
    )?;
    collect_struct_remaining(item_struct, resolver, output)?;
    Ok(())
}

/// Reparses `#[k::function(..)]` on a `fn` (or a bodiless `fn` that syn
/// keeps verbatim): the struct and the equation the shared parser lowers it
/// to, with the macro's authored spans.
fn collect_function_shorthand(
    item: &krs_syntax::ShorthandItem,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<bool, CollectionError> {
    let Some(index) = item
        .attrs
        .iter()
        .position(|attribute| resolver.invokes(attribute, AttributeMacro::Function))
    else {
        return Ok(false);
    };
    let tokens = attribute_tokens(&item.attrs[index])?;
    let mut remaining = item.clone();
    remaining.attrs.remove(index);
    let shorthand =
        krs_syntax::FunctionShorthand::lower(tokens, remaining).map_err(source_syntax)?;
    let structure = shorthand.structure();
    let (visibility, symbol) = declaration_metadata(
        resolver,
        &structure.vis,
        &structure.attrs,
        AttributeMacro::Constructor,
    )?;
    let declaration =
        ConstructorDeclaration::from_item(structure.clone()).map_err(source_syntax)?;
    let helpers = production_helpers(&structure.attrs, resolver)?;
    push_function_invocations(
        shorthand.attribute(),
        structure,
        &declaration,
        &visibility,
        symbol.as_ref(),
        &helpers,
        output,
    )?;
    for equation in shorthand.equations() {
        let attribute = krs_syntax::EquationAttribute::parse_tokens(equation.equation_keys())
            .map_err(source_syntax)?;
        let rule = equation.rule().map_err(source_syntax)?;
        push_rule_equation_invocation(&rule, equation.item(), &attribute, output)?;
    }
    Ok(true)
}

/// The production and grammar invocations of one function struct, whose
/// descriptors combine the same pieces as a constructor's: the explicit
/// symbol and the static-marker and strictness helpers (the macro refuses a
/// symbol or a static marker on a function before it keys them).
fn push_function_invocations(
    parsed: &krs_syntax::FunctionAttribute,
    item_struct: &syn::ItemStruct,
    declaration: &ConstructorDeclaration,
    constructor_visibility: &RustVisibility,
    symbol: Option<&krs_syntax::SymbolAttribute>,
    helpers: &ProductionHelpers,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    parsed
        .production()
        .validate_declaration(declaration)
        .map_err(source_syntax)?;
    let pieces = ProductionItem {
        attribute: ProductionAttribute::Function(parsed),
        declaration,
        symbol,
        static_markers: &helpers.static_markers,
        strictness: &helpers.strictness,
    };
    let anchors = pieces.constructor_provenance().map_err(source_syntax)?;
    let grammar_anchors = pieces
        .grammar_descriptor()
        .map_err(source_syntax)?
        .anchors()
        .to_vec();
    reserved_item_name(&item_struct.ident)?;
    output.push(with_visibility(
        parsed_invocation(
            ProvenanceRole::ConstructorSort,
            item_struct.ident.to_string(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?,
        constructor_visibility.clone(),
    ));
    output.push(with_visibility(
        parsed_invocation(
            ProvenanceRole::ConstructorDeclaration,
            item_struct.ident.to_string(),
            grammar_anchors,
            ParsedInvocationPayload::Declaration,
        )?,
        constructor_visibility.clone(),
    ));
    Ok(())
}

fn collect_struct_constructors(
    item_struct: &syn::ItemStruct,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
    constructor_visibility: &RustVisibility,
    constructor_symbol: Option<&krs_syntax::SymbolAttribute>,
) -> Result<(), CollectionError> {
    for attribute in item_struct
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Constructor))
    {
        let parsed = krs_syntax::ConstructorAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let declaration =
            ConstructorDeclaration::from_item(item_struct.clone()).map_err(source_syntax)?;
        let helpers = production_helpers(&item_struct.attrs, resolver)?;
        let pieces = ProductionItem {
            attribute: ProductionAttribute::Constructor(&parsed),
            declaration: &declaration,
            symbol: constructor_symbol,
            static_markers: &helpers.static_markers,
            strictness: &helpers.strictness,
        };
        let anchors = pieces.constructor_provenance().map_err(source_syntax)?;
        let grammar_anchors = pieces
            .grammar_descriptor()
            .map_err(source_syntax)?
            .anchors()
            .to_vec();
        reserved_item_name(&item_struct.ident)?;
        output.push(with_declaration_metadata(
            parsed_invocation(
                ProvenanceRole::ConstructorSort,
                item_struct.ident.to_string(),
                anchors,
                ParsedInvocationPayload::Declaration,
            )?,
            constructor_visibility.clone(),
            constructor_symbol,
        ));
        output.push(with_declaration_metadata(
            parsed_invocation(
                ProvenanceRole::ConstructorDeclaration,
                item_struct.ident.to_string(),
                grammar_anchors,
                ParsedInvocationPayload::Declaration,
            )?,
            constructor_visibility.clone(),
            constructor_symbol,
        ));
        if let Some(helper) = item_struct
            .attrs
            .iter()
            .find(|candidate| resolver.invokes(candidate, AttributeMacro::End))
        {
            let end = krs_syntax::EndAttribute::parse_helper(helper).map_err(source_syntax)?;
            let mut constructor = item_struct.clone();
            constructor.attrs.retain(|candidate| {
                !resolver.invokes(candidate, AttributeMacro::End)
                    && !resolver.invokes(candidate, AttributeMacro::Constructor)
            });
            let lowered = krs_syntax::EndDeclaration::lower_struct(
                &end,
                &constructor,
                &parsed.sort,
                &generated_facade(attribute),
            )
            .map_err(source_syntax)?;
            push_end_invocations(&lowered, resolver, output)?;
        }
    }
    Ok(())
}

/// The invocations of a declared end (`#[k::end(..)]`), lowered by the shared parser: each
/// function's, as a function struct's, then each equation's.
fn push_end_invocations(
    declaration: &krs_syntax::EndDeclaration,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    for function in declaration.functions() {
        let structure = function.structure();
        let (visibility, symbol) = declaration_metadata(
            resolver,
            &structure.vis,
            &structure.attrs,
            AttributeMacro::Constructor,
        )?;
        let constructor =
            ConstructorDeclaration::from_item(structure.clone()).map_err(source_syntax)?;
        let helpers = production_helpers(&structure.attrs, resolver)?;
        push_function_invocations(
            function.attribute(),
            structure,
            &constructor,
            &visibility,
            symbol.as_ref(),
            &helpers,
            output,
        )?;
    }
    for equation in declaration.equations() {
        let attribute =
            krs_syntax::EquationAttribute::parse_tokens(equation.keys()).map_err(source_syntax)?;
        push_equation_invocation(equation.item(), &attribute, output)?;
    }
    Ok(())
}

/// The path generated code names the facade by where the authored attribute `attribute`
/// names it `<alias>::<entry>`: `::<alias>`, which is what rustc's expansion writes.
fn generated_facade(attribute: &Attribute) -> syn::Path {
    let alias = attribute
        .path()
        .segments
        .first()
        .map(|segment| segment.ident.clone());
    syn::parse_quote!(::#alias)
}

/// The helper attributes of a production struct that its descriptors key
/// beside the struct: the `#[k::alias]` and `#[k::desugar]` markers (KF-028),
/// each with the name of its helper, then the `#[k::strict]` and
/// `#[k::seqstrict]` strategies.
struct ProductionHelpers {
    static_markers: Vec<(krs_syntax::StaticProductionAttribute, syn::Ident)>,
    strictness: Vec<krs_syntax::StrictnessAttribute>,
}

fn production_helpers(
    attributes: &[Attribute],
    resolver: &AttributeResolver<'_>,
) -> Result<ProductionHelpers, CollectionError> {
    let mut static_markers = Vec::new();
    for (helper, mode) in attributes
        .iter()
        .filter_map(|attribute| static_mode(resolver, attribute).map(|mode| (attribute, mode)))
    {
        let marker =
            krs_syntax::StaticProductionAttribute::parse_marker(mode, attribute_tokens(helper)?)
                .map_err(source_syntax)?;
        let name = &helper
            .path()
            .segments
            .last()
            .expect("named attributes have a final path segment")
            .ident;
        static_markers.push((marker, name.clone()));
    }
    let mut strictness = Vec::new();
    for helper in attributes
        .iter()
        .filter(|attribute| resolver.invokes(attribute, AttributeMacro::Strict))
    {
        strictness.push(parse_strict_attribute(attribute_tokens(helper)?).map_err(source_syntax)?);
    }
    for helper in attributes
        .iter()
        .filter(|attribute| resolver.invokes(attribute, AttributeMacro::Seqstrict))
    {
        strictness
            .push(parse_seqstrict_attribute(attribute_tokens(helper)?).map_err(source_syntax)?);
    }
    Ok(ProductionHelpers {
        static_markers,
        strictness,
    })
}

/// Parses every `#[k::token]` attribute of one carrier, in source order; the
/// first expands them all as one stack.
fn token_stack(
    attributes: &[syn::Attribute],
    resolver: &AttributeResolver<'_>,
) -> Result<Option<krs_syntax::TokenStack>, CollectionError> {
    let parsed = attributes
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Token))
        .map(|attribute| {
            krs_syntax::TokenAttribute::parse_tokens(attribute_tokens(attribute)?)
                .map_err(source_syntax)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if parsed.is_empty() {
        return Ok(None);
    }
    krs_syntax::TokenStack::new(parsed)
        .map(Some)
        .map_err(source_syntax)
}

/// Records the token productions of one carrier. They take the carrier's
/// Rust visibility: a non-`pub` struct or alias makes them K `private`.
fn push_token_invocation(
    token: &TokenDeclaration,
    stack: &krs_syntax::TokenStack,
    visibility: &syn::Visibility,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let anchors = stack.descriptor_provenance(token).map_err(source_syntax)?;
    output.push(with_visibility(
        parsed_invocation(
            ProvenanceRole::TokenDeclaration,
            token.name().to_string(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?,
        rust_visibility(visibility)?,
    ));
    Ok(())
}

/// A type alias carrying `#[k::token]` adds token productions to the sort it
/// names; it declares no sort of its own.
fn collect_type_invocations(
    item_type: &syn::ItemType,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    if let Some(stack) = token_stack(&item_type.attrs, resolver)? {
        let token = TokenDeclaration::from_alias(item_type.clone()).map_err(source_syntax)?;
        push_token_invocation(&token, &stack, &item_type.vis, output)?;
    }
    Ok(())
}

/// Reparses a `#[k::constant]` on a `const` item.
fn collect_const_invocations(
    item_const: &syn::ItemConst,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    if item_const
        .attrs
        .iter()
        .any(|attribute| resolver.invokes(attribute, AttributeMacro::Constant))
    {
        let constant =
            krs_syntax::ConstantItem::from_item(item_const.clone()).map_err(source_syntax)?;
        let invocation = parsed_invocation(
            ProvenanceRole::ConstantDeclaration,
            item_const.ident.to_string(),
            constant.provenance().map_err(source_syntax)?,
            ParsedInvocationPayload::Declaration,
        )?;
        output.push(with_visibility(
            invocation,
            rust_visibility(&item_const.vis)?,
        ));
    }
    Ok(())
}

fn collect_struct_remaining(
    item_struct: &syn::ItemStruct,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    if let Some(stack) = token_stack(&item_struct.attrs, resolver)? {
        let token = TokenDeclaration::from_item(item_struct.clone()).map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::SortDeclaration,
            item_struct.ident.to_string(),
            token.sort_provenance().map_err(source_syntax)?,
            ParsedInvocationPayload::Declaration,
        )?);
        push_token_invocation(&token, &stack, &item_struct.vis, output)?;
    }
    for attribute in item_struct
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Configuration))
    {
        let parsed = krs_syntax::ConfigurationAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let declaration =
            ConfigurationDeclaration::from_item(item_struct.clone()).map_err(source_syntax)?;
        let anchors = declaration
            .descriptor_provenance(&parsed)
            .map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::ConfigurationDeclaration,
            item_struct.ident.to_string(),
            anchors,
            ParsedInvocationPayload::Configuration,
        )?);
    }
    for _attribute in item_struct
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Cell))
    {
        let declaration =
            ConfigurationDeclaration::from_item(item_struct.clone()).map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::ConfigurationDeclaration,
            item_struct.ident.to_string(),
            declaration.provenance().map_err(source_syntax)?,
            ParsedInvocationPayload::Declaration,
        )?);
    }
    Ok(())
}

fn collect_enum_invocations(
    item_enum: &syn::ItemEnum,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    if let Some(invoking) = item_enum
        .attrs
        .iter()
        .find(|attribute| resolver.invokes(attribute, AttributeMacro::SyntaxList))
    {
        return collect_syntax_list_invocations(item_enum, invoking, resolver, output);
    }
    let Some(invoking) = item_enum
        .attrs
        .iter()
        .find(|attribute| resolver.invokes(attribute, AttributeMacro::Constructors))
    else {
        return Ok(());
    };
    let attribute = krs_syntax::ConstructorsAttribute::parse_tokens(attribute_tokens(invoking)?)
        .map_err(source_syntax)?;
    let mut reparsed = item_enum.clone();
    reparsed
        .attrs
        .retain(|attribute| !resolver.invokes(attribute, AttributeMacro::Constructors));
    let declaration =
        EnumConstructorDeclaration::from_parts(&attribute, reparsed).map_err(source_syntax)?;
    let variant_visibility = rust_visibility(&item_enum.vis)?;
    for variant in declaration.variants() {
        let anchors = declaration
            .variant_provenance(variant)
            .map_err(source_syntax)?;
        let constructor_anchors = variant.constructor_provenance().map_err(source_syntax)?;
        reserved_item_name(variant.name())?;
        output.push(with_declaration_metadata(
            parsed_invocation(
                ProvenanceRole::ConstructorSort,
                variant.name().to_string(),
                constructor_anchors,
                ParsedInvocationPayload::Declaration,
            )?,
            variant_visibility.clone(),
            variant.explicit_symbol(),
        ));
        output.push(with_declaration_metadata(
            parsed_invocation(
                ProvenanceRole::ConstructorDeclaration,
                variant.name().to_string(),
                anchors,
                ParsedInvocationPayload::Declaration,
            )?,
            variant_visibility.clone(),
            variant.explicit_symbol(),
        ));
    }
    if let Some(anchors) = declaration.precedence_provenance().map_err(source_syntax)? {
        output.push(parsed_invocation(
            ProvenanceRole::PrecedenceDeclaration,
            String::new(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?);
    }
    if let Some(anchors) = declaration
        .associativity_provenance()
        .map_err(source_syntax)?
    {
        output.push(parsed_invocation(
            ProvenanceRole::AssociativityDeclaration,
            String::new(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?);
    }
    // The ends its variants declare follow the family, as in the macro's expansion.
    for end in declaration
        .ends(&generated_facade(invoking))
        .map_err(source_syntax)?
    {
        push_end_invocations(&end, resolver, output)?;
    }
    Ok(())
}

/// A `#[k::syntax_list]` enum declares its closed sort and its two variant
/// productions (KF-020).
fn collect_syntax_list_invocations(
    item_enum: &syn::ItemEnum,
    invoking: &syn::Attribute,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let attribute = krs_syntax::SyntaxListAttribute::parse_tokens(attribute_tokens(invoking)?)
        .map_err(source_syntax)?;
    let mut reparsed = item_enum.clone();
    reparsed
        .attrs
        .retain(|attribute| !resolver.invokes(attribute, AttributeMacro::SyntaxList));
    let declaration = krs_syntax::SyntaxListDeclaration::from_parts(&attribute, reparsed)
        .map_err(source_syntax)?;
    output.push(parsed_invocation(
        ProvenanceRole::SortDeclaration,
        declaration.name().to_string(),
        declaration.sort_provenance().map_err(source_syntax)?,
        ParsedInvocationPayload::Declaration,
    )?);
    let visibility = rust_visibility(&item_enum.vis)?;
    // Each variant declares its constructor, whose anchors are the nodes its
    // payload denotes, and its production, whose anchors are the variant's.
    for (name, constructor, production) in [
        (
            declaration.cons().name(),
            declaration
                .cons_constructor_provenance()
                .map_err(source_syntax)?,
            declaration.cons_provenance().map_err(source_syntax)?,
        ),
        (
            declaration.terminator().name(),
            declaration
                .terminator_constructor_provenance()
                .map_err(source_syntax)?,
            declaration.terminator_provenance().map_err(source_syntax)?,
        ),
    ] {
        for (role, anchors) in [
            (ProvenanceRole::ConstructorSort, constructor),
            (ProvenanceRole::ConstructorDeclaration, production),
        ] {
            output.push(with_visibility(
                parsed_invocation(
                    role,
                    name.to_string(),
                    anchors,
                    ParsedInvocationPayload::Declaration,
                )?,
                visibility.clone(),
            ));
        }
    }
    Ok(())
}

fn collect_fn_invocations(
    item_fn: &syn::ItemFn,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    // `#[k::end(..)]` on a `fn` declares the items the shared parser lowers it to, which read
    // the fn's remaining attributes.
    if let Some(index) = item_fn
        .attrs
        .iter()
        .position(|attribute| resolver.invokes(attribute, AttributeMacro::End))
    {
        let invoking = &item_fn.attrs[index];
        let mut remaining = item_fn.clone();
        remaining.attrs.remove(index);
        let lowered = krs_syntax::EndDeclaration::lower_fn(
            attribute_tokens(invoking)?,
            remaining,
            &generated_facade(invoking),
        )
        .map_err(source_syntax)?;
        return push_end_invocations(&lowered, resolver, output);
    }
    for attribute in item_fn
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Claim))
    {
        let parsed = krs_syntax::ClaimAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let claim = StateClaimItem::from_item(item_fn.clone()).map_err(source_syntax)?;
        let anchors = claim
            .descriptor_provenance(&parsed)
            .map_err(source_syntax)?;
        let mut invocation = parsed_invocation(
            ProvenanceRole::ClaimDeclaration,
            item_fn.sig.ident.unraw().to_string(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?;
        // A claim's entries are judged as a rule's, and what its parser left until then after.
        invocation.cells = super::cell_entries::ParsedCells::of_rule(claim.rule());
        if invocation.cells.is_none() {
            super::cell_entries::refused_without_admission(claim.rule())?;
        }
        output.push(invocation);
    }
    for attribute in item_fn
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::ContextAlias))
    {
        let parsed = krs_syntax::ContextAliasAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        let alias = StateContextAliasItem::from_item(item_fn.clone(), parsed.here())
            .map_err(source_syntax)?;
        let anchors = alias
            .descriptor_provenance(&parsed)
            .map_err(source_syntax)?;
        let mut invocation = parsed_invocation(
            ProvenanceRole::ContextAliasDeclaration,
            item_fn.sig.ident.unraw().to_string(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?;
        invocation.cells = super::cell_entries::ParsedCells::of_pattern(
            alias.pattern(),
            alias
                .bindings()
                .iter()
                .map(|binding| binding.name().to_string()),
        );
        output.push(invocation);
    }
    for attribute in item_fn
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Simplification))
    {
        let parsed =
            krs_syntax::SimplificationAttribute::parse_tokens(attribute_tokens(attribute)?)
                .map_err(source_syntax)?;
        let rule = RuleItem::from_item(item_fn.clone()).map_err(source_syntax)?;
        let bindings = rule
            .parameter()
            .pattern
            .bindings()
            .iter()
            .map(|binding| binding.unraw().to_string())
            .collect();
        let descriptor = RuleDescriptor::new(&rule, RuleSentence::Simplification(&parsed))
            .map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::RuleDeclaration,
            item_fn.sig.ident.unraw().to_string(),
            descriptor.anchors().to_vec(),
            ParsedInvocationPayload::Rule { bindings },
        )?);
    }
    collect_fn_rules(item_fn, resolver, output)?;
    collect_fn_contexts(item_fn, resolver, output)?;
    Ok(())
}

/// The static mode an `#[k::alias]` or `#[k::desugar]` attribute names (KF-028).
fn static_mode(
    resolver: &AttributeResolver<'_>,
    attribute: &Attribute,
) -> Option<krs_syntax::StaticMode> {
    if resolver.invokes(attribute, AttributeMacro::Alias) {
        Some(krs_syntax::StaticMode::Alias)
    } else if resolver.invokes(attribute, AttributeMacro::Desugar) {
        Some(krs_syntax::StaticMode::Desugar)
    } else {
        None
    }
}

/// Checks the payload of an alias or desugar clause marker; a desugar
/// clause's payload may list `unbound_variables` (KF-046).
fn parse_static_clause(
    mode: krs_syntax::StaticMode,
    attribute: &Attribute,
) -> Result<krs_syntax::DesugarAttribute, CollectionError> {
    let tokens = attribute_tokens(attribute)?;
    match mode {
        krs_syntax::StaticMode::Alias => krs_syntax::AliasAttribute::parse_tokens(tokens)
            .map(|_| krs_syntax::DesugarAttribute::default())
            .map_err(source_syntax),
        krs_syntax::StaticMode::Desugar => {
            krs_syntax::DesugarAttribute::parse_tokens(tokens).map_err(source_syntax)
        }
    }
}

fn collect_fn_rules(
    item_fn: &syn::ItemFn,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    for attribute in item_fn
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Equation))
    {
        let equation = krs_syntax::EquationAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        for priority in item_fn
            .attrs
            .iter()
            .filter(|attribute| resolver.invokes(attribute, AttributeMacro::Priority))
        {
            krs_syntax::PriorityAttribute::parse_on(
                &attribute_tokens(priority)?,
                Some(krs_syntax::Marker::Equation),
            )
            .map_err(source_syntax)?;
        }
        push_equation_invocation(item_fn, &equation, output)?;
    }
    for (attribute, mode) in item_fn
        .attrs
        .iter()
        .filter_map(|attribute| static_mode(resolver, attribute).map(|mode| (attribute, mode)))
    {
        let desugar = parse_static_clause(mode, attribute)?;
        let rule = RuleItem::from_desugar_item(item_fn.clone(), &desugar).map_err(source_syntax)?;
        let bindings = rule
            .parameter()
            .pattern
            .bindings()
            .iter()
            .map(|binding| binding.unraw().to_string())
            .collect();
        let sentence = match mode {
            krs_syntax::StaticMode::Alias => RuleSentence::Alias,
            krs_syntax::StaticMode::Desugar => RuleSentence::Desugar(&desugar),
        };
        let descriptor = RuleDescriptor::new(&rule, sentence).map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::RuleDeclaration,
            item_fn.sig.ident.unraw().to_string(),
            descriptor.anchors().to_vec(),
            ParsedInvocationPayload::Rule { bindings },
        )?);
    }
    for attribute in item_fn
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Rule))
    {
        let rule_attribute = krs_syntax::RuleAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        if let Ok(rule) = StateRuleItem::from_item(item_fn.clone()) {
            let descriptor =
                RuleDescriptor::state(&rule, RuleSentence::Transition(&rule_attribute))
                    .map_err(source_syntax)?;
            let mut invocation = parsed_invocation(
                ProvenanceRole::RuleDeclaration,
                item_fn.sig.ident.unraw().to_string(),
                descriptor.anchors().to_vec(),
                ParsedInvocationPayload::Declaration,
            )?;
            invocation.cells = super::cell_entries::ParsedCells::of_rule(&rule);
            // A rule whose entries the table does not read meets its parser's later refusals now.
            if invocation.cells.is_none() {
                super::cell_entries::refused_without_admission(&rule)?;
            }
            output.push(invocation);
            continue;
        }
        let rule = RuleItem::from_item(item_fn.clone()).map_err(source_syntax)?;
        let bindings = rule
            .parameter()
            .pattern
            .bindings()
            .iter()
            .map(|binding| binding.unraw().to_string())
            .collect();
        let descriptor = RuleDescriptor::new(&rule, RuleSentence::Transition(&rule_attribute))
            .map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::RuleDeclaration,
            item_fn.sig.ident.unraw().to_string(),
            descriptor.anchors().to_vec(),
            ParsedInvocationPayload::Rule { bindings },
        )?);
    }
    Ok(())
}

/// A context (KF-021) is expanded as a rule whose keys carry the context
/// roles.
fn collect_fn_contexts(
    item_fn: &syn::ItemFn,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    for attribute in item_fn
        .attrs
        .iter()
        .filter(|attr| resolver.invokes(attr, AttributeMacro::Context))
    {
        let context = krs_syntax::ContextAttribute::parse_tokens(attribute_tokens(attribute)?)
            .map_err(source_syntax)?;
        if let Ok(rule) = StateRuleItem::from_context_item(item_fn.clone()) {
            let descriptor = RuleDescriptor::state(&rule, RuleSentence::Context(&context))
                .map_err(source_syntax)?;
            let mut invocation = parsed_invocation(
                ProvenanceRole::RuleDeclaration,
                item_fn.sig.ident.unraw().to_string(),
                descriptor.anchors().to_vec(),
                ParsedInvocationPayload::Declaration,
            )?;
            invocation.cells = super::cell_entries::ParsedCells::of_rule(&rule);
            // A rule whose entries the table does not read meets its parser's later refusals now.
            if invocation.cells.is_none() {
                super::cell_entries::refused_without_admission(&rule)?;
            }
            output.push(invocation);
            continue;
        }
        let rule = RuleItem::from_context_item(item_fn.clone()).map_err(source_syntax)?;
        let bindings = rule
            .parameter()
            .pattern
            .bindings()
            .iter()
            .map(|binding| binding.unraw().to_string())
            .collect();
        let descriptor =
            RuleDescriptor::new(&rule, RuleSentence::Context(&context)).map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::RuleDeclaration,
            item_fn.sig.ident.unraw().to_string(),
            descriptor.anchors().to_vec(),
            ParsedInvocationPayload::Rule { bindings },
        )?);
    }
    Ok(())
}

fn collect_impl_invocations(
    item_impl: &syn::ItemImpl,
    resolver: &AttributeResolver<'_>,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    for attribute in item_impl
        .attrs
        .iter()
        .filter(|attribute| resolver.invokes(attribute, AttributeMacro::Subsort))
    {
        let mut reparsed_item = item_impl.clone();
        reparsed_item
            .attrs
            .retain(|candidate| !resolver.invokes(candidate, AttributeMacro::Subsort));
        let declaration = SubsortDeclaration::from_item(reparsed_item).map_err(source_syntax)?;
        let tokens = attribute_tokens(attribute)?;
        if tokens.is_empty() {
            return Err(source_syntax(declaration.unaliased_error()));
        }
        let reference =
            krs_syntax::SubsortAttribute::parse_tokens(tokens).map_err(source_syntax)?;
        let anchors = declaration.provenance(&reference).map_err(source_syntax)?;
        output.push(parsed_invocation(
            ProvenanceRole::SubsortDeclaration,
            String::new(),
            anchors,
            ParsedInvocationPayload::Declaration,
        )?);
    }
    for implementation_item in &item_impl.items {
        let ImplItem::Fn(method) = implementation_item else {
            continue;
        };
        resolver.check(&method.attrs)?;
        for attribute in method
            .attrs
            .iter()
            .filter(|attribute| resolver.invokes(attribute, AttributeMacro::Init))
        {
            krs_syntax::InitAttribute::parse_tokens(attribute_tokens(attribute)?)
                .map_err(source_syntax)?;
            let mut method = method.clone();
            method
                .attrs
                .retain(|attribute| !resolver.invokes(attribute, AttributeMacro::Init));
            let initializer = InitializerFunction::from_item(method).map_err(source_syntax)?;
            let mut invocation = parsed_invocation(
                ProvenanceRole::InitializerDeclaration,
                initializer.item().sig.ident.to_string(),
                initializer.provenance().map_err(source_syntax)?,
                ParsedInvocationPayload::Declaration,
            )?;
            invocation.cells = super::cell_entries::ParsedCells::of_initializer(&initializer);
            output.push(invocation);
        }
    }
    Ok(())
}

fn collect_macro_invocations(
    item_macro: &syn::ItemMacro,
    entry: FunctionMacro,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    match entry {
        FunctionMacro::Rules => {
            let block = krs_syntax::RuleBlock::parse_tokens(item_macro.mac.tokens.clone())
                .map_err(source_syntax)?;
            collect_rule_block(&block, ProvenanceRole::RuleDeclaration, output)?;
        }
        FunctionMacro::Claims => {
            let block = krs_syntax::ClaimBlock::parse_tokens(item_macro.mac.tokens.clone())
                .map_err(source_syntax)?;
            collect_rule_block(block.block(), ProvenanceRole::ClaimDeclaration, output)?;
        }
        FunctionMacro::Patterns => {
            let block = krs_syntax::PatternBlock::parse_tokens(item_macro.mac.tokens.clone())
                .map_err(source_syntax)?;
            collect_rule_block(block.block(), ProvenanceRole::ClaimDeclaration, output)?;
        }
        FunctionMacro::Equations => {
            let table = krs_syntax::EquationTable::parse_tokens(item_macro.mac.tokens.clone())
                .map_err(source_syntax)?;
            for row in table.rows() {
                let bindings = row
                    .rule()
                    .parameter()
                    .pattern
                    .bindings()
                    .iter()
                    .map(|binding| binding.unraw().to_string())
                    .collect();
                let descriptor = row.descriptor().map_err(source_syntax)?;
                // A row is named by its label's identifier without `r#`, as the macro names
                // the equation, so `r#match: ..` is the row `match`.
                output.push(parsed_invocation(
                    ProvenanceRole::RuleDeclaration,
                    row.label().unraw().to_string(),
                    descriptor.anchors().to_vec(),
                    ParsedInvocationPayload::Rule { bindings },
                )?);
            }
        }
        FunctionMacro::Sorts | FunctionMacro::FrameworkSorts => {
            collect_sorts_macro(item_macro, output)?;
        }
        FunctionMacro::Precedence => {
            let declaration =
                krs_syntax::PrecedenceDeclaration::parse_tokens(item_macro.mac.tokens.clone())
                    .map_err(source_syntax)?;
            output.push(parsed_invocation(
                ProvenanceRole::PrecedenceDeclaration,
                String::new(),
                declaration.provenance().map_err(source_syntax)?,
                ParsedInvocationPayload::Declaration,
            )?);
        }
        FunctionMacro::Associativity => {
            let declaration =
                krs_syntax::AssociativityDeclaration::parse_tokens(item_macro.mac.tokens.clone())
                    .map_err(source_syntax)?;
            output.push(parsed_invocation(
                ProvenanceRole::AssociativityDeclaration,
                String::new(),
                declaration.provenance().map_err(source_syntax)?,
                ParsedInvocationPayload::Declaration,
            )?);
        }
        FunctionMacro::Lexical => {
            let declaration =
                krs_syntax::LexicalDeclaration::parse_tokens(item_macro.mac.tokens.clone())
                    .map_err(source_syntax)?;
            output.push(parsed_invocation(
                ProvenanceRole::LexicalDeclaration,
                String::new(),
                declaration.provenance().map_err(source_syntax)?,
                ParsedInvocationPayload::Declaration,
            )?);
        }
        FunctionMacro::Layout => {
            let declaration =
                krs_syntax::LayoutDeclaration::parse_tokens(item_macro.mac.tokens.clone())
                    .map_err(source_syntax)?;
            output.push(parsed_invocation(
                ProvenanceRole::LayoutRegex,
                String::new(),
                declaration.provenance().map_err(source_syntax)?,
                ParsedInvocationPayload::Declaration,
            )?);
        }
        FunctionMacro::RawK => {
            let raw = krs_syntax::RawKItem::parse_tokens(item_macro.mac.tokens.clone())
                .map_err(source_syntax)?;
            let mut invocation = parsed_invocation(
                ProvenanceRole::RawKDeclaration,
                String::new(),
                raw.provenance().map_err(source_syntax)?,
                ParsedInvocationPayload::Declaration,
            )?;
            invocation.raw_text_start = raw_text_start(raw.literal());
            output.push(invocation);
        }
        _ => {}
    }
    Ok(())
}

/// The first character of a `raw_k!` text in its file: the literal's value with its leading
/// whitespace trimmed, as the text is ([`krs_syntax::RawKItem::text`]). It is known only when the
/// literal's content as written (between its quotes and a raw string's hashes) is its value byte
/// for byte, with no escape, line continuation or suffix; then every line and column of the text
/// is the file's. `None` otherwise.
fn raw_text_start(literal: &syn::LitStr) -> Option<krs_ir::Position> {
    if !literal.suffix().is_empty() {
        return None;
    }
    let spelling = literal.token().to_string();
    let (prefix, suffix) = match spelling.strip_prefix('r') {
        Some(rest) => {
            let hashes = rest.len() - rest.trim_start_matches('#').len();
            (hashes + 2, hashes + 1)
        }
        None => (1, 1),
    };
    let value = literal.value();
    if spelling.get(prefix..spelling.len().checked_sub(suffix)?)? != value {
        return None;
    }
    let start = literal.span().start();
    let mut line = u32::try_from(start.line).ok()?;
    // The prefix (`"`, `r#"`, ..) is ASCII, one column per byte.
    let mut column = u32::try_from(start.column + 1 + prefix).ok()?;
    for character in value[..value.len() - value.trim_start().len()].chars() {
        if character == '\n' {
            line += 1;
            column = 1;
        } else {
            column += 1;
        }
    }
    krs_ir::Position::new(line, column).ok()
}

/// Records the clauses of a readable rule or claim block, whose descriptors'
/// primary anchor has the role `declaration`.
fn collect_rule_block(
    block: &krs_syntax::RuleBlock,
    declaration: ProvenanceRole,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    for clause in block.clauses() {
        let rule = clause.rule();
        // The macro names a binding or cell by its identifier without `r#`,
        // as Rust does, so `r#type` and `type` are one name.
        let bindings = clause
            .bindings()
            .iter()
            .map(|binding| binding.unraw().to_string())
            .collect();
        // The descriptor lists the map reads first, then the writes and
        // rewrites in clause order.
        let (mut extras, writes): (Vec<_>, Vec<_>) = clause
            .extras()
            .iter()
            .map(|extra| match extra {
                krs_syntax::RuleExtra::HaveMap { cell, .. } => {
                    ("have".to_owned(), cell.unraw().to_string())
                }
                krs_syntax::RuleExtra::UpdateMap { cell, .. } => {
                    ("update".to_owned(), cell.unraw().to_string())
                }
                krs_syntax::RuleExtra::RewriteCell { cell, .. } => {
                    ("rewrite".to_owned(), cell.unraw().to_string())
                }
                krs_syntax::RuleExtra::RewriteState { cell, .. } => {
                    ("state".to_owned(), cell.unraw().to_string())
                }
                krs_syntax::RuleExtra::RewriteList { cell, .. } => {
                    ("list".to_owned(), cell.unraw().to_string())
                }
            })
            .partition(|(kind, _)| kind == "have");
        extras.extend(writes);
        let anchors = clause.descriptor_provenance().map_err(source_syntax)?;
        let form = if clause.pattern().is_some() {
            krs_syntax::cell_entry::EntryForm::Pattern
        } else if declaration == ProvenanceRole::ClaimDeclaration {
            krs_syntax::cell_entry::EntryForm::Claim
        } else {
            krs_syntax::cell_entry::EntryForm::Readable
        };
        let cells = super::cell_entries::ParsedCells::of_readable(clause, form);
        let mut invocation = parsed_invocation(
            declaration,
            rule.item()
                .sig
                .ident
                .to_string()
                .trim_start_matches("r#")
                .to_owned(),
            anchors,
            ParsedInvocationPayload::HeadRule {
                bindings,
                lhs: rule.parameter().pattern.spelling(),
                result_kind: match clause.head_result() {
                    None => "none",
                    Some(krs_syntax::RuleHeadResult::Replace(_)) => "replace",
                    Some(krs_syntax::RuleHeadResult::Splice { .. }) => "splice",
                    Some(krs_syntax::RuleHeadResult::Erase(_)) => "erase",
                }
                .to_owned(),
                extras,
            },
        )?;
        invocation.cells = cells;
        output.push(invocation);
    }
    Ok(())
}

fn collect_sorts_macro(
    item_macro: &syn::ItemMacro,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let declaration = krs_syntax::SortsDeclaration::parse_tokens(item_macro.mac.tokens.clone())
        .map_err(source_syntax)?;
    for entry in declaration.entries() {
        match entry {
            SortsEntry::Sort(sort) => {
                output.push(with_visibility(
                    parsed_invocation(
                        ProvenanceRole::SortDeclaration,
                        sort.name().to_string(),
                        sort.provenance().map_err(source_syntax)?,
                        ParsedInvocationPayload::Declaration,
                    )?,
                    RustVisibility::Public,
                ));
                for (_, descriptor) in sort.bracket_descriptors() {
                    output.push(parsed_invocation(
                        ProvenanceRole::BracketDeclaration,
                        sort.name().to_string(),
                        descriptor.anchors().to_vec(),
                        ParsedInvocationPayload::Declaration,
                    )?);
                }
            }
            SortsEntry::Membership(membership) => {
                for (_, anchors) in membership.member_descriptors() {
                    output.push(parsed_invocation(
                        ProvenanceRole::SubsortDeclaration,
                        String::new(),
                        anchors.to_vec(),
                        ParsedInvocationPayload::Declaration,
                    )?);
                }
            }
        }
    }
    Ok(())
}

fn with_visibility(
    mut invocation: ParsedInvocation,
    visibility: RustVisibility,
) -> ParsedInvocation {
    invocation.visibility = visibility;
    invocation
}

/// The prefix of the names KRS generates, compared in ASCII lowercase: the namespace the lesson
/// policy reserves too (`krs::policy::reserved-name`).
const GENERATED_NAME_PREFIX: &str = "__krs";

/// Whether `name` is in the namespace of the names KRS generates ([`GENERATED_NAME_PREFIX`]).
fn is_generated_name(name: &str) -> bool {
    name.to_ascii_lowercase().starts_with(GENERATED_NAME_PREFIX)
}

/// The refusal of an authored item named `name` in the namespace of the names KRS generates.
fn reserved_name_error(name: &str) -> CollectionError {
    CollectionError::new(
        CollectionErrorKind::ReservedName,
        format!(
            "the item `{name}` is named in the namespace `{GENERATED_NAME_PREFIX}..`, which is reserved for the names KRS generates; give the item another name"
        ),
    )
}

/// The refusal, at the identifier, of a constructor named in the namespace of the names KRS
/// generates, whose descriptor anchors only its attribute ([`parsed_invocation`] refuses every
/// other item at its primary anchor).
fn reserved_item_name(ident: &syn::Ident) -> Result<(), CollectionError> {
    let name = syn::ext::IdentExt::unraw(ident).to_string();
    if is_generated_name(&name) {
        return Err(reserved_name_error(&name).with_span(ident.span()));
    }
    Ok(())
}

fn parsed_invocation(
    primary_role: ProvenanceRole,
    item_name: String,
    anchors: Vec<ProvenanceAnchor>,
    payload: ParsedInvocationPayload,
) -> Result<ParsedInvocation, CollectionError> {
    let primary = primary_role.key(0);
    // An item is named by its identifier, as the macro names it: a raw identifier's `r#` is no
    // part of the name (`r#Wrap` is `Wrap`).
    let item_name = if let Some(identifier) = item_name.strip_prefix("r#") {
        identifier.to_owned()
    } else {
        item_name
    };
    // KRS names the items it generates `__krs..` (`__krs_grammar_..`, `__KrsEnumVariant_..`, the
    // generated production `__krs_generated_semantic_production`), and reads a name there as one
    // it generated: an authored item named so would be taken for KRS's own.
    if is_generated_name(&item_name) {
        let mut error = reserved_name_error(&item_name);
        if let Some(anchor) = anchors.iter().find(|anchor| anchor.key() == primary) {
            error = error.with_input_range(
                krs_ir::ByteRange::new(
                    anchor.range().first().byte_range().start,
                    anchor.range().last().byte_range().end,
                )
                .expect("ordered semantic token range"),
            );
        }
        return Err(error);
    }
    let parsed = parsed_anchor_map(anchors)?;
    Ok(ParsedInvocation {
        primary,
        item_name,
        anchors: parsed,
        payload,
        visibility: RustVisibility::Inherited,
        explicit_symbol: None,
        cells: None,
        raw_text_start: None,
    })
}

fn parsed_anchor_map(
    anchors: Vec<ProvenanceAnchor>,
) -> Result<BTreeMap<ProvenanceKey, Coordinates>, CollectionError> {
    let mut parsed = BTreeMap::new();
    for anchor in anchors {
        let key = anchor.key();
        let coordinates = token_coordinates(anchor.range())?;
        if parsed.insert(key.clone(), coordinates).is_some() {
            return Err(CollectionError::new(
                CollectionErrorKind::SourceSyntax,
                format!(
                    "shared parser repeated provenance key `{}`#{}",
                    key.role().as_str(),
                    key.ordinal()
                ),
            )
            .with_input_range(
                krs_ir::ByteRange::new(
                    anchor.range().first().byte_range().start,
                    anchor.range().last().byte_range().end,
                )
                .expect("ordered semantic token range"),
            ));
        }
    }
    Ok(parsed)
}

pub(super) fn validate_reparsed_payload(
    payload: &HostDescriptorPayload,
    invocation: &ParsedInvocation,
    id: &StableItemId,
) -> Result<(), CollectionError> {
    match (payload, &invocation.payload) {
        (
            HostDescriptorPayload::Sort(_)
            | HostDescriptorPayload::Constructor(_)
            | HostDescriptorPayload::Grammar(_)
            | HostDescriptorPayload::Cell(_)
            | HostDescriptorPayload::ConfigurationRule(_)
            | HostDescriptorPayload::ContextAlias(_)
            | HostDescriptorPayload::Constant(_),
            ParsedInvocationPayload::Declaration,
        ) => Ok(()),
        (HostDescriptorPayload::FixedConfiguration(_), ParsedInvocationPayload::Configuration) => {
            Ok(())
        }
        (
            HostDescriptorPayload::HeadRule(rule),
            ParsedInvocationPayload::HeadRule {
                bindings,
                lhs,
                result_kind,
                extras,
            },
        ) => {
            let host_bindings = rule
                .bindings
                .iter()
                .map(|binding| binding.name.clone())
                .collect::<Vec<_>>();
            let host_extras = rule
                .extras
                .iter()
                .map(|extra| match extra {
                    krs_ir::ProtocolHeadRuleExtra::HaveMap { cell, .. } => {
                        ("have".to_owned(), cell.name.clone())
                    }
                    krs_ir::ProtocolHeadRuleExtra::UpdateMap { cell, .. } => {
                        ("update".to_owned(), cell.name.clone())
                    }
                    krs_ir::ProtocolHeadRuleExtra::RewriteCell { cell, .. } => {
                        ("rewrite".to_owned(), cell.name.clone())
                    }
                    krs_ir::ProtocolHeadRuleExtra::RewriteState { cell, .. } => {
                        ("state".to_owned(), cell.name.clone())
                    }
                    krs_ir::ProtocolHeadRuleExtra::RewriteList { cell, .. } => {
                        ("list".to_owned(), cell.name.clone())
                    }
                })
                .collect::<Vec<_>>();
            let host_rhs = match rule.head.as_ref().and_then(|head| head.result.as_ref()) {
                None => "none",
                Some(krs_ir::ProtocolHeadRuleResult::Replace(_)) => "replace",
                Some(krs_ir::ProtocolHeadRuleResult::Splice(_)) => "splice",
                Some(krs_ir::ProtocolHeadRuleResult::Erase) => "erase",
            };
            if host_bindings != *bindings
                || host_extras != *extras
                || host_rhs != result_kind
                || lhs.trim().is_empty()
            {
                return Err(provenance_mismatch(id, "head-anchored rule structure"));
            }
            Ok(())
        }
        (
            HostDescriptorPayload::StructuredRule(rule),
            ParsedInvocationPayload::Rule { bindings, .. },
        ) if rule.bindings == *bindings => Ok(()),
        (HostDescriptorPayload::StructuredRule(_), ParsedInvocationPayload::Rule { .. }) => {
            Err(provenance_mismatch(id, "authored structured-rule bindings"))
        }
        _ => Err(CollectionError::new(
            CollectionErrorKind::ProvenanceMismatch,
            format!("reparsed source for `{id}` has a different KRS declaration kind"),
        )),
    }
}

fn provenance_mismatch(id: &StableItemId, field: &str) -> CollectionError {
    CollectionError::new(
        CollectionErrorKind::ProvenanceMismatch,
        format!("macro and shared parser disagree about {field} for `{id}`"),
    )
}

fn attribute_tokens(attribute: &Attribute) -> Result<TokenStream, CollectionError> {
    match &attribute.meta {
        Meta::Path(_) => Ok(TokenStream::new()),
        Meta::List(list) => Ok(list.tokens.clone()),
        Meta::NameValue(_) => Err(CollectionError::new(
            CollectionErrorKind::SourceSyntax,
            format!(
                "KRS attribute `{}` must use path or list syntax",
                path_text(attribute.path())
            ),
        )
        .with_span(attribute.span())),
    }
}

/// Returns the exact authored visibility of one declaration. Enum variants and
/// function structs carry the visibility of their item: it decides whether
/// their production is program syntax.
fn rust_visibility(visibility: &syn::Visibility) -> Result<RustVisibility, CollectionError> {
    Ok(match visibility {
        syn::Visibility::Inherited => RustVisibility::Inherited,
        syn::Visibility::Public(_) => RustVisibility::Public,
        syn::Visibility::Restricted(restricted) => {
            let path = path_text(&restricted.path);
            RustVisibility::restricted(path, restricted.in_token.is_some()).map_err(|error| {
                CollectionError::new(
                    CollectionErrorKind::SourceSyntax,
                    format!("invalid Rust declaration visibility: {error}"),
                )
                .with_span(restricted.span())
            })?
        }
    })
}

pub(super) fn declaration_metadata(
    resolver: &AttributeResolver<'_>,
    visibility: &syn::Visibility,
    attributes: &[Attribute],
    target: AttributeMacro,
) -> Result<(RustVisibility, Option<krs_syntax::SymbolAttribute>), CollectionError> {
    let visibility = rust_visibility(visibility)?;
    let symbols = attributes
        .iter()
        .enumerate()
        .filter(|(_, attribute)| resolver.invokes(attribute, AttributeMacro::Symbol))
        .collect::<Vec<_>>();
    let target_name = target.name();
    let symbol_spelling = symbols.first().map_or_else(
        || "#[k::symbol]".to_owned(),
        |(_, attribute)| format!("#[{}]", path_text(attribute.path())),
    );
    let target_spelling = symbols
        .first()
        .and_then(|(_, attribute)| attribute.path().segments.first())
        .map_or_else(
            || format!("#[k::{target_name}]"),
            |alias| format!("#[{}::{target_name}]", alias.ident),
        );
    let symbol = match symbols.as_slice() {
        [] => None,
        [(symbol_index, symbol)] => {
            let targets = attributes
                .iter()
                .enumerate()
                .filter(|(_, attribute)| resolver.invokes(attribute, target))
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            let [target_index] = targets.as_slice() else {
                return Err(CollectionError::new(
                    CollectionErrorKind::SourceSyntax,
                    format!(
                        "{symbol_spelling} requires exactly one {target_spelling} target on its declaration"
                    ),
                )
                .with_span(symbol.span()));
            };
            if symbol_index.checked_add(1) != Some(*target_index) {
                return Err(CollectionError::new(
                    CollectionErrorKind::SourceSyntax,
                    format!(
                        "{symbol_spelling} must immediately precede {target_spelling} so attribute order is unambiguous"
                    ),
                )
                .with_span(symbol.span()));
            }
            Some(
                krs_syntax::SymbolAttribute::parse_tokens(attribute_tokens(symbol)?)
                    .map_err(source_syntax)?,
            )
        }
        _ => {
            return Err(CollectionError::new(
                CollectionErrorKind::SourceSyntax,
                format!("a declaration may carry only one {symbol_spelling} attribute"),
            )
            .with_span(symbols[1].1.span()));
        }
    };
    Ok((visibility, symbol))
}

fn with_declaration_metadata(
    mut invocation: ParsedInvocation,
    visibility: RustVisibility,
    symbol: Option<&krs_syntax::SymbolAttribute>,
) -> ParsedInvocation {
    invocation.visibility = visibility;
    invocation.explicit_symbol = symbol.map(|symbol| symbol.value().clone());
    invocation
}

fn source_syntax(error: krs_syntax::SyntaxError) -> CollectionError {
    source_syntax_at(error, 0)
}

#[expect(
    clippy::needless_pass_by_value,
    reason = "Parser error conversion consumes the error at map_err call sites."
)]
pub(super) fn source_syntax_at(
    error: krs_syntax::SyntaxError,
    byte_offset: usize,
) -> CollectionError {
    let range = error.source_range().and_then(|range| {
        Some((
            byte_offset.checked_add(range.start())?,
            byte_offset.checked_add(range.end())?,
        ))
    });
    let detail = range.map_or_else(
        || format!("shared KRS source parser rejected authored source: {error}"),
        |(start, end)| {
            format!(
                "shared KRS source parser rejected authored source at bytes {start}..{end}: {error}"
            )
        },
    );
    let diagnostic = krs_diagnostic::ToDiagnostic::to_diagnostic(&error);
    let range = match diagnostic.primary.location {
        krs_diagnostic::Location::Range(range) => Some(range),
        krs_diagnostic::Location::Span(span) => krs_diagnostic::span_byte_range(span),
        _ => None,
    }
    .and_then(|range| {
        krs_ir::ByteRange::new(
            byte_offset.checked_add(range.start())?,
            byte_offset.checked_add(range.end())?,
        )
        .ok()
    });
    let error = CollectionError::new(CollectionErrorKind::SourceSyntax, detail);
    match range {
        Some(range) => error.with_input_range(range),
        None => error,
    }
}

/// The invocation of one equation fn, authored or synthesized from authored
/// tokens.
fn push_equation_invocation(
    item_fn: &syn::ItemFn,
    equation: &krs_syntax::EquationAttribute,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let rule = RuleItem::from_equation_item(item_fn.clone()).map_err(source_syntax)?;
    push_rule_equation_invocation(&rule, item_fn, equation, output)
}

fn push_rule_equation_invocation(
    rule: &RuleItem,
    item_fn: &syn::ItemFn,
    equation: &krs_syntax::EquationAttribute,
    output: &mut Vec<ParsedInvocation>,
) -> Result<(), CollectionError> {
    let bindings: Vec<String> = rule
        .parameter()
        .pattern
        .bindings()
        .iter()
        .map(|binding| binding.unraw().to_string())
        .collect();
    let descriptor =
        RuleDescriptor::new(rule, RuleSentence::Equation(equation)).map_err(source_syntax)?;
    let cells = rule.function_context().and_then(|context| {
        super::cell_entries::ParsedCells::of_pattern(context.pattern(), bindings.clone())
    });
    let mut invocation = parsed_invocation(
        ProvenanceRole::RuleDeclaration,
        item_fn.sig.ident.unraw().to_string(),
        descriptor.anchors().to_vec(),
        ParsedInvocationPayload::Rule { bindings },
    )?;
    invocation.cells = cells;
    output.push(invocation);
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::facade::FacadeAliases;

    /// A `raw_k!` text's first character in the file, `(line, column)`, of the one literal in
    /// `source`.
    fn text_start(source: &str) -> Option<(u32, u32)> {
        let syntax = syn::parse_file(source).unwrap();
        let Item::Macro(item) = &syntax.items[0] else {
            panic!("a macro item")
        };
        let literal = syn::parse2::<syn::LitStr>(item.mac.tokens.clone()).unwrap();
        raw_text_start(&literal).map(|start| (start.line(), start.scalar_column()))
    }

    /// The text's first character is known when the literal's content is its value byte for
    /// byte: past the quotes and a raw string's hashes, and past leading whitespace the text is
    /// trimmed of, across lines; an escape or a line continuation leaves it unknown.
    #[test]
    fn a_raw_text_starts_where_its_trimmed_value_does_in_the_file() {
        assert_eq!(
            text_start("k::raw_k!(r#\"rule <k> a => b </k>\"#);"),
            Some((1, 14))
        );
        assert_eq!(
            text_start("k::raw_k!(\"rule <k> a => b </k>\");"),
            Some((1, 12))
        );
        assert_eq!(
            text_start("k::raw_k!(r##\"\n    rule <k> a => b </k>\n\"##);"),
            Some((2, 5))
        );
        assert_eq!(
            text_start("k::raw_k!(\"rule <k> \\\"a\\\" => b </k>\");"),
            None
        );
        assert_eq!(
            text_start("k::raw_k!(\"rule <k> a \\\n    => b </k>\");"),
            None
        );
    }

    #[test]
    fn call_site_syntax_errors_remain_unlocated_at_every_offset() {
        for offset in [0, 20] {
            let error = krs_syntax::SyntaxError::new(
                krs_syntax::SyntaxErrorKind::InvalidTermType,
                proc_macro2::Span::call_site(),
            );
            let file = krs_ir::SourceFileId::new(
                krs_ir::PackageId::new("TEST", "test", "0.1.0", "workspace").unwrap(),
                "src/lib.rs",
                krs_ir::Sha256Digest::new("11".repeat(32)).unwrap(),
            )
            .unwrap();
            let collected = source_syntax_at(error, offset).with_source_file(&file);
            assert!(collected.source_range().is_none());
            assert!(matches!(
                krs_diagnostic::ToDiagnostic::to_diagnostic(&collected)
                    .primary
                    .location,
                krs_diagnostic::Location::None
            ));
        }
    }

    #[test]
    fn syntax_locations_use_span_fallback_and_offset_trivia_ranges() {
        let item = syn::parse_str::<syn::ItemTrait>("pub trait Expr {}").unwrap();
        let error = krs_syntax::SyntaxError::new(
            krs_syntax::SyntaxErrorKind::InvalidTermType,
            item.ident.span(),
        );
        let detail = format!("shared KRS source parser rejected authored source: {error}");
        let file = krs_ir::SourceFileId::new(
            krs_ir::PackageId::new("TEST", "test", "0.1.0", "workspace").unwrap(),
            "src/lib.rs",
            krs_ir::Sha256Digest::new("11".repeat(32)).unwrap(),
        )
        .unwrap();
        let collected = source_syntax_at(error.clone(), 0).with_source_file(&file);
        assert_eq!(collected.detail(), detail);
        assert_eq!(
            (
                collected.source_range().unwrap().start_byte,
                collected.source_range().unwrap().end_byte
            ),
            (10, 14)
        );
        let error = error.with_source_range(krs_ir::ByteRange::new(3, 8).unwrap());
        let collected = source_syntax_at(error, 20).with_source_file(&file);
        assert_eq!(
            (
                collected.source_range().unwrap().start_byte,
                collected.source_range().unwrap().end_byte
            ),
            (23, 28)
        );
        assert!(collected.detail().contains("bytes 23..28"));
    }

    #[test]
    fn facade_attributes_on_macros_have_located_collection_diagnostics() {
        use krs_diagnostic::{Location, ToDiagnostic, codes};

        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let resolver = AttributeResolver::new(&facade, "src/lib.rs");
        let file = krs_ir::SourceFileId::new(
            krs_ir::PackageId::new("TEST", "test", "0.1.0", "workspace").unwrap(),
            "src/lib.rs",
            krs_ir::Sha256Digest::new("11".repeat(32)).unwrap(),
        )
        .unwrap();
        for (body, attribute) in [
            ("#[k::sort] k::sorts! { A; }", "#[k::sort]"),
            (
                "mod nested { use super::k; #[k::sort] k::sorts! { A; } }",
                "#[k::sort]",
            ),
            ("impl S { #[k::sort] k::anonymous!(); }", "#[k::sort]"),
            ("trait T { #[k::sort] k::anonymous!(); }", "#[k::sort]"),
            ("#[k::unknown] k::sorts! {}", "#[k::unknown]"),
            ("#[derive(Clone)] #[k::sort] k::sorts! {}", "#[k::sort]"),
            ("#[k::sort] other! {}", "#[k::sort]"),
        ] {
            let source = format!("use crate as k;\n{body}\n");
            let syntax = syn::parse_file(&source).unwrap();
            let discovered = krs_syntax::surface::invocations(&syntax, &facade.scope());
            let error = collect_invocations(&syntax, &discovered, &resolver, &mut Vec::new())
                .unwrap_err()
                .with_source_file(&file);
            assert_eq!(
                error.kind(),
                CollectionErrorKind::FacadeAttributeOnMacro,
                "{body}"
            );
            let diagnostic = error.to_diagnostic();
            assert_eq!(diagnostic.code, codes::collect::FACADE_ATTRIBUTE_ON_MACRO);
            assert_eq!(
                diagnostic.code.as_str(),
                "krs::collect::facade-attribute-on-macro"
            );
            let Location::Source(range) = diagnostic.primary.location else {
                panic!("missing attribute location: {body}")
            };
            let start = source.find(attribute).unwrap();
            assert_eq!(range.file, file);
            assert_eq!(
                (range.start_byte, range.end_byte),
                (
                    u32::try_from(start).unwrap(),
                    u32::try_from(start + attribute.len()).unwrap()
                )
            );
            assert!(error.detail().contains(&attribute[2..attribute.len() - 1]));
            assert!(
                error
                    .detail()
                    .contains("rustc expands a facade attribute before the macro it annotates")
            );
            assert!(
                error
                    .detail()
                    .contains("KRS attributes apply only to the items they name")
            );
        }
    }

    #[test]
    fn non_facade_attributes_preserve_item_macro_collection() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let resolver = AttributeResolver::new(&facade, "src/lib.rs");
        for attribute in ["#[doc = \"x\"]", "#[cfg(test)]"] {
            let source = format!("use crate as k;\n{attribute} k::sorts! {{ A; }}");
            let syntax = syn::parse_file(&source).unwrap();
            let discovered = krs_syntax::surface::invocations(&syntax, &facade.scope());
            let mut collected = Vec::new();
            collect_invocations(&syntax, &discovered, &resolver, &mut collected).unwrap();
            assert_eq!(collected.len(), 1);
            assert_eq!(collected[0].item_name, "A");
        }
    }

    /// A struct with two strictness helpers, which the macro refuses with
    /// `duplicate-strictness`, reaches the reparse when `cfg` removes it
    /// before the macro runs. Each helper is keyed as a sentence of its own,
    /// so the second repeats the first's keys: the grammar descriptor's
    /// keying refuses it at the second helper, in every build.
    #[test]
    fn a_second_strictness_helper_is_a_located_repeated_key() {
        use krs_diagnostic::{Location, ToDiagnostic};

        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let resolver = AttributeResolver::new(&facade, "src/lib.rs");
        let file = krs_ir::SourceFileId::new(
            krs_ir::PackageId::new("TEST", "test", "0.1.0", "workspace").unwrap(),
            "src/lib.rs",
            krs_ir::Sha256Digest::new("11".repeat(32)).unwrap(),
        )
        .unwrap();
        for (cfg, second) in [
            (
                "",
                "#[k::seqstrict(sequence = [lhs, rhs], result = KResult)]",
            ),
            (
                "#[cfg(any())]",
                "#[k::seqstrict(sequence = [lhs, rhs], result = KResult)]",
            ),
            ("", "#[k::strict(sequence = [rhs], result = KResult)]"),
            (
                "#[cfg(any())]",
                "#[k::strict(sequence = [rhs], result = KResult)]",
            ),
        ] {
            let source = format!(
                "use crate as k;\n{cfg}\n#[k::constructor(sort = Expr, syntax = \"{{lhs}} * {{rhs}}\")]\n#[k::strict(sequence = [lhs], result = KResult)]\n{second}\npub struct Mul {{ pub lhs: Term<Expr>, pub rhs: Term<Expr> }}\n"
            );
            let syntax = syn::parse_file(&source).unwrap();
            let discovered = krs_syntax::surface::invocations(&syntax, &facade.scope());
            let error = collect_invocations(&syntax, &discovered, &resolver, &mut Vec::new())
                .unwrap_err()
                .with_source_file(&file);
            assert_eq!(error.kind(), CollectionErrorKind::SourceSyntax, "{source}");
            assert!(
                error
                    .detail()
                    .contains("shared parser repeated provenance key"),
                "{}",
                error.detail()
            );
            let Location::Source(range) = error.to_diagnostic().primary.location else {
                panic!("missing location: {source}")
            };
            let helper = source.rfind(second).unwrap();
            assert!(
                usize::try_from(range.start_byte).unwrap() >= helper
                    && usize::try_from(range.end_byte).unwrap() <= helper + second.len(),
                "{source}: {}..{}",
                range.start_byte,
                range.end_byte
            );
        }
    }

    /// The reparse composes a function struct's descriptors from the pieces
    /// the macro composes them from, its strictness helper included:
    /// `krs-expand`'s `a_function_struct_keys_its_strictness_helper_and_refuses_a_symbol`
    /// pins the macro's anchors of the same struct. A symbol, which the
    /// macro refuses on a function struct with `symbol-attribute-order`, is
    /// refused here with a located syntax error, not a provenance mismatch.
    #[test]
    fn a_function_struct_keys_its_strictness_helper_as_the_macro_does() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let resolver = AttributeResolver::new(&facade, "src/lib.rs");
        let file = krs_ir::SourceFileId::new(
            krs_ir::PackageId::new("TEST", "test", "0.1.0", "workspace").unwrap(),
            "src/lib.rs",
            krs_ir::Sha256Digest::new("11".repeat(32)).unwrap(),
        )
        .unwrap();
        let source = "use crate as k;\n#[k::function(total, sort = Int, syntax = \"f({value})\")]\n#[k::strict(sequence = [value], result = KResult)]\npub struct F {\n    pub value: Term<Int>,\n}\n";
        let syntax = syn::parse_file(source).unwrap();
        let discovered = krs_syntax::surface::invocations(&syntax, &facade.scope());
        let mut collected = Vec::new();
        collect_invocations(&syntax, &discovered, &resolver, &mut collected).unwrap();
        let grammar = collected
            .iter()
            .find(|invocation| invocation.primary.role() == ProvenanceRole::ConstructorDeclaration)
            .unwrap();
        assert_eq!(grammar.anchors.len(), 15);
        let coordinates = |line, start, end_line, end| {
            format!(
                "Coordinates {{ start_line: {line}, start_column: {start}, end_line: {end_line}, end_column: {end} }}"
            )
        };
        for (role, (line, start, end_line, end)) in [
            (ProvenanceRole::FunctionDeclaration, (4, 12, 4, 13)),
            (ProvenanceRole::FunctionTotal, (2, 15, 2, 20)),
            (ProvenanceRole::StrictnessDeclaration, (3, 13, 3, 49)),
            (ProvenanceRole::StrictnessFieldReference, (3, 25, 3, 30)),
            (ProvenanceRole::StrictnessResultSort, (3, 42, 3, 49)),
        ] {
            assert_eq!(
                format!("{:?}", grammar.anchors[&role.key(0)]),
                coordinates(line, start, end_line, end),
                "{role:?}"
            );
        }

        for source in [
            "use crate as k;\n#[k::symbol(\"api::F\")]\n#[k::function(total, sort = Int, syntax = \"f({value})\")]\npub struct F {\n    pub value: Term<Int>,\n}\n",
            "use crate as k;\n#[k::function(total, sort = Int, syntax = \"f({value})\")]\n#[k::symbol(\"api::F\")]\npub struct F {\n    pub value: Term<Int>,\n}\n",
        ] {
            let syntax = syn::parse_file(source).unwrap();
            let discovered = krs_syntax::surface::invocations(&syntax, &facade.scope());
            let error = collect_invocations(&syntax, &discovered, &resolver, &mut Vec::new())
                .unwrap_err()
                .with_source_file(&file);
            assert_eq!(error.kind(), CollectionErrorKind::SourceSyntax, "{source}");
            let symbol = source.find("#[k::symbol").unwrap();
            let range = error.source_range().expect("the refusal is located");
            assert_eq!(
                usize::try_from(range.start_byte).unwrap(),
                symbol,
                "{source}: {}",
                error.detail()
            );
        }
    }

    #[test]
    fn framework_catalogue_entry_collects_the_two_readable_sorts() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let resolver = AttributeResolver::new(&facade, "src/lib.rs");
        let source: syn::File = syn::parse_quote! {
            use krs_macros::__framework_sorts;
            crate::__framework_sorts! {
                KItem;
                KResult: KItem;
            }
        };
        let mut invocations = Vec::new();
        let discovered = krs_syntax::surface::invocations(&source, &facade.scope());
        collect_invocations(&source, &discovered, &resolver, &mut invocations).unwrap();
        assert_eq!(
            invocations
                .iter()
                .map(|invocation| (
                    invocation.primary.role().as_str(),
                    invocation.item_name.as_str()
                ))
                .collect::<Vec<_>>(),
            [
                ("sort_declaration", "KItem"),
                ("sort_declaration", "KResult")
            ],
        );
    }

    #[test]
    fn plain_impl_initializers_follow_inline_module_source_order() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let resolver = AttributeResolver::new(&facade, "src/lib.rs");
        let source = syn::parse_file(
            r"crate::sorts! { Before; }
mod nested {
    use crate as local;
    impl State {
        #[local::init]
        fn init(pgm: Pgm) -> Self { Self { k: local::k![pgm] } }
    }
    local::sorts! { Inside; }
}
crate::sorts! { After; }
",
        )
        .unwrap();
        let discovered = krs_syntax::surface::invocations(&source, &facade.scope());
        let mut invocations = Vec::new();
        collect_invocations(&source, &discovered, &resolver, &mut invocations).unwrap();
        assert_eq!(
            invocations
                .iter()
                .map(|invocation| (
                    invocation.primary.role().as_str(),
                    invocation.item_name.as_str()
                ))
                .collect::<Vec<_>>(),
            [
                ("sort_declaration", "Before"),
                ("initializer_declaration", "init"),
                ("sort_declaration", "Inside"),
                ("sort_declaration", "After"),
            ],
        );
    }

    #[test]
    fn declaration_checks_precede_later_selected_invocation_errors() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../krs/Cargo.toml");
        let facade = FacadeAliases::from_manifest(&manifest).unwrap();
        let resolver = AttributeResolver::new(&facade, "src/lib.rs");
        let source = syn::parse_file(
            r"#[other::sort]
trait Plain {}
crate::rules! { invalid }
",
        )
        .unwrap();
        let discovered = krs_syntax::surface::invocations(&source, &facade.scope());
        let error =
            collect_invocations(&source, &discovered, &resolver, &mut Vec::new()).unwrap_err();
        assert_eq!(error.kind(), CollectionErrorKind::UnresolvedAttribute);
        assert!(error.detail().contains("other::sort"));
    }
}
