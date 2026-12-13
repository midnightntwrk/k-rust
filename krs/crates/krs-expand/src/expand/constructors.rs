//! Single productions: `#[k::symbol]`, `#[k::constructor]`, `#[k::function]`, `#[k::token]`, and the orphan strictness helpers.

use crate::ExpandError;
use krs_diagnostic::codes::expand;
use krs_ir::wire::{
    WireConstructorDescriptor, WireConstructorFieldDescriptor, WireGrammarDescriptor, WirePayload,
    WireProduction, WireProductionAttribute, WireProductionItem, WireProductionOwner,
    WireSortReference, WireTypeReference,
};
use krs_syntax::KrsSyntax;
use krs_syntax::surface::{AttributeMacro, helper_entry, last_segment_entry};
use krs_syntax::{
    ProvenanceRole, StrictnessAttribute, SyntaxTemplateItem, TokenRange, parse_seqstrict_attribute,
    parse_strict_attribute,
};
use proc_macro2::{Span, TokenStream};
use quote::{ToTokens, format_ident, quote};
use syn::spanned::Spanned;
use syn::{Attribute, Ident, Item, ItemStruct, Meta, Path, parse_quote};

use super::factory::{DescriptorFactory, FactoryPayload};
use super::ledger::KeyLedger;
use super::nonce::expansion_nonce;
use super::productions::strictness_key_function;
use super::terms::{SortArgumentSink, WireSlots, production_sort_arguments, wire_sort_reference};
use super::tokens::{
    call_site_cfg_attributes, call_site_ident, helper_tokens, sort_type_tokens, spelling,
};
use crate::environment::MacroEnvironment;
use crate::provenance::host_provenance;

pub(crate) fn symbol(attributes: TokenStream, item: TokenStream) -> crate::Result<TokenStream> {
    let symbol = krs_syntax::SymbolAttribute::parse_tokens(attributes)?;
    let mut item: Item = syn::parse2(item)?;
    let (attrs, span) = match &mut item {
        Item::Trait(item) => (&mut item.attrs, item.ident.span()),
        Item::Struct(item) => (&mut item.attrs, item.ident.span()),
        _ => {
            return Err(ExpandError::new(
                expand::UNSUPPORTED_SYMBOL_ITEM,
                item.span(),
                "#[k::symbol] currently supports sort traits and constructor structs",
            ));
        }
    };
    if attrs
        .iter()
        .any(|attribute| last_segment_entry(attribute.path()) == Some(AttributeMacro::Symbol))
    {
        return Err(ExpandError::new(
            expand::DUPLICATE_SYMBOL,
            span,
            "duplicate #[k::symbol] attribute",
        ));
    }
    let targets = attrs
        .iter()
        .enumerate()
        .filter(|(_, attribute)| {
            matches!(
                last_segment_entry(attribute.path()),
                Some(AttributeMacro::Sort | AttributeMacro::Constructor)
            )
        })
        .map(|(index, _)| index)
        .collect::<Vec<_>>();
    let [target] = targets.as_slice() else {
        return Err(ExpandError::new(
            expand::SYMBOL_ATTRIBUTE_ORDER,
            span,
            "#[k::symbol] must immediately precede exactly one #[k::sort] or #[k::constructor] declaration",
        ));
    };
    let literal = symbol.literal();
    attrs.insert(
        *target + 1,
        parse_quote!(#[__krs_explicit_symbol(#literal)]),
    );
    Ok(item.into_token_stream())
}

pub(crate) fn constructor(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: TokenStream,
) -> crate::Result<TokenStream> {
    let attribute = krs_syntax::ConstructorAttribute::parse_tokens(attributes)?;
    constructor_like(env, attribute, None, item, None)
}

pub(crate) fn function(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: TokenStream,
) -> crate::Result<TokenStream> {
    if syn::parse2::<ItemStruct>(item.clone()).is_err()
        && let Ok(shorthand) = syn::parse2::<krs_syntax::ShorthandItem>(item.clone())
    {
        return function_shorthand(env, attributes, shorthand);
    }
    let mut function = krs_syntax::FunctionAttribute::parse_tokens(attributes)?;
    if let Ok(declaration) = krs_syntax::ConstructorDeclaration::parse_tokens(item.clone()) {
        function.complete_default_syntax(&declaration)?;
    }
    function_production(env, &function, item)
}

/// `#[k::end(..)]` on a `fn`: the functions and equations the shared parser lowers the end
/// to, each expanded as an authored function or equation is. On any other item the attribute
/// declares nothing: a constructor takes it as a helper, after its own attribute.
pub(crate) fn end(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: TokenStream,
) -> crate::Result<TokenStream> {
    let function = match krs_syntax::parse_fn_item(item.clone()) {
        Ok(function) => function,
        Err(error) => {
            krs_syntax::EndAttribute::parse_tokens(attributes)?;
            return Err(match syn::parse2::<syn::Item>(item) {
                Ok(syn::Item::Fn(_)) | Err(_) => error.into(),
                Ok(syn::Item::Struct(_)) => ExpandError::at_invocation(
                    expand::ORPHAN_HELPER,
                    "`#[k::end]` on a struct is a constructor helper; place `#[k::constructor(...)]` before it".to_owned(),
                ),
                Ok(other) => krs_syntax::end_placement_error(
                    match other {
                        syn::Item::Enum(_) => "an enum: write it on each variant that heads an end, inside the `#[k::constructors]` enum",
                        syn::Item::Impl(_) => "an `impl`",
                        syn::Item::Trait(_) => "a trait",
                        syn::Item::Mod(_) => "a module",
                        syn::Item::Const(_) | syn::Item::Static(_) => "a constant",
                        _ => "this item",
                    },
                    Span::call_site(),
                )
                .into(),
            });
        }
    };
    let facade = env.facade_path()?;
    let declaration = krs_syntax::EndDeclaration::lower_fn(attributes, function, &facade)?;
    expand_end(env, &declaration)
}

/// The expansion of a lowered end: each function's production, then each equation.
pub(super) fn expand_end(
    env: &dyn MacroEnvironment,
    declaration: &krs_syntax::EndDeclaration,
) -> crate::Result<TokenStream> {
    let mut output = TokenStream::new();
    for function in declaration.functions() {
        output.extend(function_production(
            env,
            function.attribute(),
            function.structure().to_token_stream(),
        )?);
    }
    for equation in declaration.equations() {
        output.extend(super::rules::equation(
            env,
            equation.keys(),
            equation.item().to_token_stream(),
        )?);
    }
    Ok(output)
}

/// Takes the struct's `#[k::end(..)]` helper: the end the constructor declares.
fn take_end_helper(
    attributes: &mut Vec<Attribute>,
) -> crate::Result<Option<krs_syntax::EndAttribute>> {
    let mut end = None;
    let mut retained = Vec::with_capacity(attributes.len());
    for attribute in std::mem::take(attributes) {
        if helper_entry(attribute.path()) == Some(AttributeMacro::End) {
            let parsed = krs_syntax::EndAttribute::parse_helper(&attribute)?;
            if end.replace(parsed).is_some() {
                return Err(krs_syntax::end_placement_error(
                    "a constructor that already declares one: a constructor declares one end",
                    attribute.span(),
                )
                .into());
            }
        } else {
            retained.push(attribute);
        }
    }
    *attributes = retained;
    Ok(end)
}

/// The end a `#[k::constructor]` struct declares with its `#[k::end(..)]` helper, expanded.
fn constructor_end(
    env: &dyn MacroEnvironment,
    end: &krs_syntax::EndAttribute,
    attribute: &krs_syntax::ConstructorAttribute,
    item: &ItemStruct,
) -> crate::Result<TokenStream> {
    let lowered =
        krs_syntax::EndDeclaration::lower_struct(end, item, &attribute.sort, &env.facade_path()?)?;
    expand_end(env, &lowered)
}

/// `#[k::function(..)]` on a `fn`: the function struct, and with a body its
/// equations (one per branch of an `if` or `match` body), lowered by the
/// shared parser so that the collector's reparse sees the same authored
/// tokens.
fn function_shorthand(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: krs_syntax::ShorthandItem,
) -> crate::Result<TokenStream> {
    let shorthand = krs_syntax::FunctionShorthand::lower(attributes, item)?;
    let production = function_production(
        env,
        shorthand.attribute(),
        shorthand.structure().to_token_stream(),
    )?;
    let equations = shorthand
        .equations()
        .iter()
        .map(|equation| super::rules::equation_item(env, equation))
        .collect::<crate::Result<Vec<_>>>()?;
    Ok(quote! {
        #production
        #(#equations)*
    })
}

fn function_production(
    env: &dyn MacroEnvironment,
    function: &krs_syntax::FunctionAttribute,
    item: TokenStream,
) -> crate::Result<TokenStream> {
    let hook = function
        .hook()
        .map(|hook| match hook {
            krs_syntax::FunctionHook::Catalog(path) => path_hook(path),
            krs_syntax::FunctionHook::Quoted(literal) => quoted_hook(literal, &item),
        })
        .transpose()?;
    check_smt_fields(function, &item)?;
    constructor_like(
        env,
        function.production().clone(),
        Some(function),
        item,
        hook,
    )
}

/// Checks `smt_hook` placeholders against the struct's fields.
fn check_smt_fields(
    function: &krs_syntax::FunctionAttribute,
    item: &TokenStream,
) -> crate::Result<()> {
    if let Some(krs_syntax::FunctionSmt::Hook(_)) = function.smt() {
        let fields = syn::parse2::<ItemStruct>(item.clone())
            .map(|item| {
                item.fields
                    .into_iter()
                    .filter_map(|field| field.ident)
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        function.validate_smt_fields(&fields)?;
    }
    Ok(())
}

/// The wire attribute of a function's `underspecified` key.
fn underspecified_wire(
    ledger: &KeyLedger<'_>,
    function: &krs_syntax::FunctionAttribute,
) -> crate::Result<Option<WireProductionAttribute>> {
    function
        .underspecified()
        .map(|reason| -> crate::Result<_> {
            Ok(WireProductionAttribute::Underspecified {
                key: ledger.define(function.underspecified_key())?,
                reason: reason.value(),
            })
        })
        .transpose()
}

/// The wire attribute of a function's `assumed` key.
fn assumed_wire(
    ledger: &KeyLedger<'_>,
    function: &krs_syntax::FunctionAttribute,
) -> crate::Result<Option<WireProductionAttribute>> {
    function
        .assumed()
        .map(|reason| -> crate::Result<_> {
            Ok(WireProductionAttribute::Assumed {
                key: ledger.define(function.assumed_key())?,
                reason: reason.value(),
            })
        })
        .transpose()
}

/// The wire attribute that marks a function as one of a declared end's (`#[k::end(..)]`).
fn end_wire(
    ledger: &KeyLedger<'_>,
    function: &krs_syntax::FunctionAttribute,
) -> crate::Result<Option<WireProductionAttribute>> {
    function
        .end()
        .map(|end| -> crate::Result<_> {
            Ok(WireProductionAttribute::End {
                key: ledger.define(function.end_key())?,
                class: end.class,
                role: end.role,
                form: end.form,
                item: end.item.clone(),
            })
        })
        .transpose()
}

/// The wire attribute of a function's `skipped_operand` key.
fn skipped_operand_wire(
    ledger: &KeyLedger<'_>,
    function: &krs_syntax::FunctionAttribute,
) -> crate::Result<Option<WireProductionAttribute>> {
    function
        .skipped_operand()
        .map(|reason| -> crate::Result<_> {
            Ok(WireProductionAttribute::SkippedOperand {
                key: ledger.define(function.skipped_operand_key())?,
                reason: reason.value(),
            })
        })
        .transpose()
}

/// The wire attribute of a function's SMT key, whose placeholders
/// [`check_smt_fields`] checked.
fn smt_wire(
    ledger: &KeyLedger<'_>,
    function: &krs_syntax::FunctionAttribute,
) -> crate::Result<Option<WireProductionAttribute>> {
    let Some(smt) = function.smt() else {
        return Ok(None);
    };
    let attribute = match smt {
        krs_syntax::FunctionSmt::Smtlib(literal) => WireProductionAttribute::Smtlib {
            key: ledger.define(function.smtlib_key())?,
            symbol: literal.value(),
        },
        krs_syntax::FunctionSmt::Hook(template) => {
            let fragments = template
                .fragments()
                .iter()
                .enumerate()
                .map(|(index, fragment)| -> crate::Result<_> {
                    Ok(match fragment {
                        krs_syntax::SmtTemplateFragment::Text(text) => {
                            krs_ir::DescriptorSmtFragment {
                                key: None,
                                fragment: krs_ir::SmtFragment::Text(text.clone()),
                            }
                        }
                        krs_syntax::SmtTemplateFragment::Field(name) => {
                            let key = ledger.define(template.placeholder_key(index))?;
                            krs_ir::DescriptorSmtFragment {
                                key: Some(key),
                                fragment: krs_ir::SmtFragment::Field(
                                    krs_ir::ProductionFieldId::new(name.clone())
                                        .expect("a checked placeholder is a Rust identifier"),
                                ),
                            }
                        }
                    })
                })
                .collect::<crate::Result<_>>()?;
            WireProductionAttribute::SmtHook {
                key: ledger.define(template.hook_key())?,
                template: fragments,
            }
        }
    };
    Ok(Some(attribute))
}

/// The resolved `hook` value of a function production.
#[derive(Clone, Debug)]
pub(super) enum ExpandedHook {
    /// A typed catalog path.
    Catalog(krs_ir::HookOperation),
    /// A quoted K hook name from the pinned registry.
    Raw { namespace: String, name: String },
    /// A path to a hooks crate's `#[k::hook_fn]` function, which rustc resolves through the
    /// factory's hook slot.
    Project(Path),
}

/// Whether `path` names the typed hook catalog: exactly two segments, the first a catalog
/// module (`krypto`).
///
/// The catalog's paths are matched as text, since no `krypto` item need be in scope; every other
/// path is a Rust path to a hooks crate's function, which rustc resolves. So `krypto::x` is
/// always the catalog (an unknown `x` is refused, listing the catalog), and a hooks crate or a
/// module named `krypto` cannot be reached by a two-segment path.
fn is_catalog_path(path: &Path) -> bool {
    matches!(
        path.segments.iter().collect::<Vec<_>>().as_slice(),
        [module, _] if krs_ir::HookOperation::ALL
            .iter()
            .any(|operation| module.ident == operation.spec().rust_module)
    )
}

/// The `hook = path` of a function production: the typed catalog for a two-segment `krypto::`
/// path ([`is_catalog_path`]), otherwise a hooks crate's function.
fn path_hook(path: &Path) -> crate::Result<ExpandedHook> {
    if is_catalog_path(path) {
        catalog_hook(path).map(ExpandedHook::Catalog)
    } else {
        Ok(ExpandedHook::Project(path.clone()))
    }
}

/// The path as written, for diagnostics: its segments joined by `::`, with any leading `::`
/// and generic arguments as written.
fn path_spelling(path: &Path) -> String {
    let segments = path
        .segments
        .iter()
        .map(|segment| {
            let arguments = &segment.arguments;
            if arguments.is_none() {
                segment.ident.to_string()
            } else {
                format!("{}{}", segment.ident, quote!(#arguments))
            }
        })
        .collect::<Vec<_>>()
        .join("::");
    if path.leading_colon.is_some() {
        format!("::{segments}")
    } else {
        segments
    }
}

fn catalog_hook(path: &Path) -> crate::Result<krs_ir::HookOperation> {
    let segments = path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>();
    krs_ir::HookOperation::ALL
        .into_iter()
        .find(|operation| {
            let spec = operation.spec();
            matches!(segments.as_slice(), [module, name] if module == spec.rust_module && name == spec.rust_name)
        })
        .ok_or_else(|| {
            let expected = krs_ir::HookOperation::ALL.map(|operation| {
                let spec = operation.spec();
                format!("`{}::{}`", spec.rust_module, spec.rust_name)
            });
            let (last, preceding) = expected
                .split_last()
                .expect("the hook catalog contains operations");
            ExpandError::new(
                expand::UNKNOWN_HOOK,
                path.span(),
                format!(
                    "unknown KRS hook; expected {}, or {last}",
                    preceding.join(", ")
                ),
            )
        })
}

/// Splits a quoted hook into `NAMESPACE` and `name`: an uppercase namespace
/// (`[A-Z][A-Z0-9_]*`), one `.`, and a name of ASCII letters, digits and `_`.
pub(crate) fn split_quoted_hook(value: &str) -> Option<(&str, &str)> {
    let (namespace, name) = value.split_once('.')?;
    let namespace_ok = namespace.starts_with(|ch: char| ch.is_ascii_uppercase())
        && namespace
            .bytes()
            .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'_');
    let name_ok = !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_');
    (namespace_ok && name_ok).then_some((namespace, name))
}

/// Checks a quoted hook against the pinned registry. Whether the package may
/// use it (`allow-raw-k`, `profile`) is decided after collection, where the
/// package metadata and `krs --profile` are known.
fn quoted_hook(literal: &syn::LitStr, item: &TokenStream) -> crate::Result<ExpandedHook> {
    let value = literal.value();
    let Some((namespace, name)) = split_quoted_hook(&value) else {
        return Err(ExpandError::new(
            expand::INVALID_HOOK_STRING,
            literal.span(),
            format!(
                "invalid hook string `{value}`; expected NAMESPACE.name, such as \"KRYPTO.keccak256\""
            ),
        ));
    };
    if let Some(operation) = krs_ir::hook_registry::catalogued_hook(&value) {
        let spec = operation.spec();
        return Err(ExpandError::new(
            expand::CATALOGUED_RAW_HOOK,
            literal.span(),
            format!(
                "`{value}` is in the typed hook catalog; use hook = {}::{}",
                spec.rust_module, spec.rust_name
            ),
        ));
    }
    let Some(registered) = krs_ir::hook_registry::registered_hook(&value) else {
        return Err(ExpandError::new(
            expand::UNKNOWN_HOOK_NAME,
            literal.span(),
            format!("`{value}` is not a hook of the pinned K and k-rust; check its spelling"),
        ));
    };
    if let Some(arity) = registered.crypto_arity {
        let fields = syn::parse2::<ItemStruct>(item.clone())
            .map(|item| item.fields.len())
            .unwrap_or_default();
        if fields != usize::from(arity) {
            return Err(ExpandError::new(
                expand::RAW_HOOK_ARITY,
                literal.span(),
                format!(
                    "`{value}` takes {arity} argument{}, but the production has {fields} field{}",
                    if arity == 1 { "" } else { "s" },
                    if fields == 1 { "" } else { "s" },
                ),
            ));
        }
    }
    Ok(ExpandedHook::Raw {
        namespace: namespace.to_owned(),
        name: name.to_owned(),
    })
}

#[expect(
    clippy::needless_pass_by_value,
    clippy::too_many_lines,
    reason = "Constructor metadata and fields are expanded in one pass; the entry point owns the parsed attribute."
)]
fn constructor_like(
    env: &dyn MacroEnvironment,
    attribute: krs_syntax::ConstructorAttribute,
    function: Option<&krs_syntax::FunctionAttribute>,
    item: TokenStream,
    hook: Option<ExpandedHook>,
) -> crate::Result<TokenStream> {
    let functional = function.is_some();
    let total = function.is_some_and(krs_syntax::FunctionAttribute::is_total);
    let mut raw_item: ItemStruct = syn::parse2(item)?;
    reject_unexpanded_symbol(&raw_item.attrs)?;
    let explicit_symbol = take_explicit_symbol_helper(&mut raw_item.attrs)?;
    let strictness = take_strictness_helpers(&mut raw_item.attrs)?;
    let static_marker = take_static_helper(&mut raw_item.attrs)?;
    let end = take_end_helper(&mut raw_item.attrs)?;
    if let Some(end) = &end
        && (functional || static_marker.is_some())
    {
        return Err(krs_syntax::end_placement_error(
            if functional {
                "a function, which is evaluated away and so heads no state"
            } else {
                "an `alias` or `desugar` production, which is expanded before anything runs and so heads no state"
            },
            end.word().span(),
        )
        .into());
    }
    if functional && let Some((marker, _)) = &static_marker {
        return Err(ExpandError::new(
            expand::FUNCTION_ALIAS_CONFLICT,
            raw_item.ident.span(),
            match marker.mode() {
                krs_syntax::StaticMode::Alias => {
                    "a function production cannot also be a static alias"
                }
                krs_syntax::StaticMode::Desugar => {
                    "a function production cannot also be a desugar: K expands a desugar before anything runs, while a function is evaluated as rules run"
                }
            },
        ));
    }
    let declaration = krs_syntax::ConstructorDeclaration::parse_tokens(raw_item.to_token_stream())?;
    attribute.validate_declaration(&declaration)?;
    super::productions::check_placement_visibility(
        attribute.placement().zip(attribute.placement_key()),
        &raw_item.vis,
    )?;
    if let Some(strictness) = &strictness {
        strictness.validate_fields(
            declaration
                .fields()
                .iter()
                .map(krs_syntax::ConstructorField::name),
        )?;
    }
    let facade = env.facade_path()?;
    let pieces = krs_syntax::ProductionItem {
        attribute: match function {
            Some(function) => krs_syntax::ProductionAttribute::Function(function),
            None => krs_syntax::ProductionAttribute::Constructor(&attribute),
        },
        declaration: &declaration,
        symbol: explicit_symbol.as_ref(),
        static_markers: static_marker.as_slice(),
        strictness: strictness.as_slice(),
    };
    // Element types reach only the constructor descriptor, not the grammar.
    let declaration_anchors = pieces.constructor_provenance()?;
    let fallback = krs_syntax::TokenRange::for_tokens(declaration.item())?;
    let provenance = host_provenance(env, &facade, fallback, &declaration_anchors);
    // The constructor descriptor's own key is its sort's.
    let ledger = KeyLedger::new(&declaration_anchors, &[ProvenanceRole::StableSymbol]);
    if !attribute.avoid
        && attribute
            .full_provenance()?
            .iter()
            .any(|anchor| anchor.role() == ProvenanceRole::ConstructorAvoid)
    {
        return Err(ExpandError::new(
            expand::INVALID_AVOID_METADATA,
            declaration.name().span(),
            "`avoid = false` is not metadata; omit the argument instead",
        ));
    }
    let grammar = pieces.grammar_descriptor()?;
    let grammar_provenance = host_provenance(env, &facade, fallback, grammar.anchors());
    let nonce = expansion_nonce(env, "constructor", declaration.name(), fallback);
    let factory = format_ident!(
        "__krs_constructor_descriptor_{nonce:016x}",
        span = Span::call_site()
    );
    let declared_key = format_ident!(
        "__krs_constructor_type_{nonce:016x}",
        span = Span::call_site()
    );
    let sort_key = format_ident!(
        "__krs_constructor_sort_{nonce:016x}",
        span = Span::call_site()
    );
    let item = &parametric_item(declaration.item());
    let cfg = call_site_cfg_attributes(&item.attrs)?;
    let name = declaration.name().to_string();
    let declared = call_site_ident(declaration.name())?;
    let authored_sort = &attribute.sort;
    let generated_sort = &attribute.sort;
    // A K sort parameter (KF-027) has no `TypeId` in a free function, so each
    // one is a generated marker type whose key the collector joins back to
    // the parameter's name.
    let parameter_markers = declaration
        .sort_parameters()
        .iter()
        .enumerate()
        .map(|(index, _)| {
            (
                format_ident!(
                    "__KrsSortParameter_{nonce:016x}_{index}",
                    span = Span::call_site()
                ),
                format_ident!(
                    "__krs_sort_parameter_{nonce:016x}_{index}",
                    span = Span::call_site()
                ),
            )
        })
        .collect::<Vec<_>>();
    let result_parameter = declaration
        .sort_parameter_index(&attribute.sort)
        .map(|index| parameter_markers[index].0.clone());
    let authored_sort_type = quote!(#authored_sort);
    let generated_sort_type = quote!(#generated_sort);
    let sort_spelling = spelling(&attribute.sort);
    let mut slots = WireSlots::new(&facade);
    let sort_reference = WireSortReference {
        key: ledger.define(attribute.sort_key())?,
        target: WireTypeReference {
            slot: slots.type_slot(quote!(#facade::HostTypeKey(#sort_key))),
            authored_path: sort_spelling,
        },
    };
    let mut field_key_functions = Vec::new();
    let mut field_types = Vec::new();
    let mut fields = Vec::new();
    let mut field_arguments = Vec::new();
    for (index, field) in declaration.fields().iter().enumerate() {
        let key = format_ident!(
            "__krs_constructor_field_{nonce:016x}_{index}",
            span = Span::call_site()
        );
        let generated = if let Some(parameter) = field.parameter() {
            let marker = &parameter_markers[parameter].0;
            quote!(#marker)
        } else {
            let generated = field.term_sort().sort();
            sort_type_tokens(&facade, generated, field.term_sort().is_dynamic())
        };
        let spelling = field.term_sort().sort_token_text();
        let field_name = field.name().to_string();
        field_types.push(generated.clone());
        field_key_functions.push(quote! {
            #(#cfg)*
            #[doc(hidden)]
            fn #key() -> ::core::any::TypeId {
                ::core::any::TypeId::of::<#generated>()
            }
        });
        fields.push(WireConstructorFieldDescriptor {
            name: field_name,
            sort: WireSortReference {
                key: ledger.define(field.sort_key())?,
                target: WireTypeReference {
                    slot: slots.type_slot(quote!(#facade::HostTypeKey(#key))),
                    authored_path: spelling,
                },
            },
            arguments: Vec::new(),
        });
        field_arguments.push(field.term_sort().arguments());
    }
    // Each field's element types, their helpers numbered in preorder across
    // the fields, and the result's, numbered on their own.
    let mut sink = SortArgumentSink {
        facade: &facade,
        prefix: format!("__krs_constructor_field_argument_{nonce:016x}"),
        cfg: &cfg,
        helpers: &mut field_key_functions,
        slots: &mut slots,
        ledger: &ledger,
        ordinal: 0,
    };
    for (field, arguments) in fields.iter_mut().zip(field_arguments) {
        field.arguments = production_sort_arguments(arguments, &mut sink)?;
    }
    sink.prefix = format!("__krs_constructor_sort_argument_{nonce:016x}");
    sink.ordinal = 0;
    let result_arguments = production_sort_arguments(&attribute.sort_arguments, &mut sink)?;
    let parameters = parameter_wire_references(
        (&facade, &ledger),
        &declaration,
        &parameter_markers,
        &mut slots,
    )?;
    let wire = WirePayload::Constructor(WireConstructorDescriptor {
        sort: sort_reference,
        fields,
        parameters,
        arguments: result_arguments,
    });
    let wire = serde_json::to_string(&wire).expect("constructor wire is serializable");
    let slot_tokens = slots.tokens();

    let generic_parameters = declaration.sort_parameters();
    // A one-segment head resolves through a witness pattern that names the
    // head as written, whose sort parameters rustc must infer from this impl
    // alone. Every instantiation names the one declaration, so the impl is
    // for the canonical one (`parametric_item`'s defaults), which a head
    // with or without a turbofish both resolve to; the term's instance
    // travels in its own wire.
    let canonical_arguments = generic_parameters
        .iter()
        .map(|_| quote!(dyn ::core::any::Any));
    let rule_application = quote! {
        #(#cfg)*
        impl<const __KRS_SELECTOR: u64>
            #facade::__KrsRuleApplication<__KRS_SELECTOR>
            for #declared<#(#canonical_arguments),*>
        {
            fn __krs_rule_application(authored_path: &str) -> #facade::HostApplicationTarget {
                #facade::HostApplicationTarget::Nominal(#facade::HostTypeReference {
                    key: #facade::HostTypeKey(#declared_key),
                    authored_path: authored_path.to_owned(),
                })
            }
        }
    };
    // The seam a `k::equations!` header resolves: the function's result
    // sort, and its argument types for each row's arity check.
    let function_seam = (functional && generic_parameters.is_empty()).then(|| {
        quote! {
            #(#cfg)*
            impl #facade::__KrsFunction for #declared {
                type Result = #generated_sort_type;
                type Arguments = (#(#field_types,)*);
            }
        }
    });
    let grammar_ledger = KeyLedger::new(grammar.anchors(), &[ProvenanceRole::StableSymbol]);
    let grammar = constructor_grammar(
        (&facade, &grammar_ledger),
        (&attribute, function, &grammar),
        &declaration,
        strictness.as_ref(),
        &declared_key,
        &sort_key,
        &parameter_markers,
        nonce,
        &cfg,
        &grammar_provenance,
        "",
        functional,
        total,
        [
            function.is_some_and(|function| function.memo().is_some()),
            function.is_some_and(|function| function.fresh_generator().is_some()),
        ],
        hook.as_ref(),
        static_marker.as_ref().map(|(marker, _)| marker),
    )?;
    ledger.finish()?;

    let factory_tokens = DescriptorFactory {
        facade: &facade,
        factory: &factory,
        name: quote!(#name),
        item_kind: quote!(#facade::ItemKind::Constructor),
        disambiguator: quote!(""),
        identity_label: "Cargo and Rust macro context form a valid host identity",
        declared_type: quote! {
            ::core::option::Option::Some(
                #facade::HostDeclarationIdentity::Nominal(
                    #facade::HostTypeKey(#declared_key),
                ),
            )
        },
        payload: FactoryPayload::wire(wire, slot_tokens),
        cfg: quote!(::core::default::Default::default()),
        attributes: quote!(#(#cfg)*),
        provenance: quote!(#provenance),
        prelude: TokenStream::new(),
    }
    .render();

    let sort_check = if result_parameter.is_some() {
        TokenStream::new()
    } else {
        quote! {
            #(#cfg)*
            const _: ::core::marker::PhantomData<#authored_sort_type> =
                ::core::marker::PhantomData;
        }
    };
    let generated_sort_type =
        result_parameter.map_or(generated_sort_type, |marker| quote!(#marker));
    let parameter_items = parameter_markers.iter().map(|(marker, key)| {
        quote! {
            #(#cfg)*
            #[doc(hidden)]
            #[allow(non_camel_case_types)]
            enum #marker {}

            #(#cfg)*
            #[doc(hidden)]
            fn #key() -> ::core::any::TypeId {
                ::core::any::TypeId::of::<#marker>()
            }
        }
    });

    let end_items = end
        .as_ref()
        .map(|end| constructor_end(env, end, &attribute, &raw_item))
        .transpose()?;

    Ok(quote! {
        #[allow(dead_code)]
        #item

        #sort_check

        #(#parameter_items)*

        #(#cfg)*
        #[doc(hidden)]
        fn #declared_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#declared>()
        }

        #(#cfg)*
        #[doc(hidden)]
        fn #sort_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#generated_sort_type>()
        }

        #(#field_key_functions)*

        #rule_application

        #function_seam

        #factory_tokens

        #grammar

        #end_items
    })
}

/// The declared struct as rustc sees it. Each K sort parameter gets the
/// default `dyn ::core::any::Any`, so `TypeId::of::<Choose>()` names the one
/// canonical instantiation that keys the declaration and every application,
/// with or without a turbofish (KF-027). Authors cannot write a default.
fn parametric_item(item: &ItemStruct) -> ItemStruct {
    let mut item = item.clone();
    for parameter in &mut item.generics.params {
        if let syn::GenericParam::Type(parameter) = parameter {
            parameter.eq_token = Some(syn::Token![=](Span::call_site()));
            parameter.default = Some(syn::parse_quote!(dyn ::core::any::Any));
        }
    }
    item
}

/// One sort reference per K sort parameter of `declaration`, keyed as the
/// parameter is, whose slot is the parameter's marker type (KF-027).
fn parameter_wire_references(
    (facade, ledger): (&Path, &KeyLedger<'_>),
    declaration: &krs_syntax::ConstructorDeclaration,
    markers: &[(Ident, Ident)],
    slots: &mut WireSlots,
) -> crate::Result<Vec<WireSortReference>> {
    declaration
        .sort_parameters()
        .iter()
        .zip(markers)
        .enumerate()
        .map(|(index, (parameter, (_, key)))| {
            Ok(wire_sort_reference(
                slots,
                facade,
                ledger.define(declaration.parameter_key(index))?,
                key,
                &parameter.to_string(),
            ))
        })
        .collect()
}

pub(super) fn reject_unexpanded_symbol(attributes: &[Attribute]) -> crate::Result<()> {
    if let Some(attribute) = attributes
        .iter()
        .find(|attribute| last_segment_entry(attribute.path()) == Some(AttributeMacro::Symbol))
    {
        return Err(ExpandError::new(
            expand::SYMBOL_ATTRIBUTE_ORDER,
            attribute.span(),
            "#[k::symbol] must appear before the symbol-bearing KRS declaration attribute",
        ));
    }
    Ok(())
}

pub(super) fn take_explicit_symbol_helper(
    attributes: &mut Vec<Attribute>,
) -> crate::Result<Option<krs_syntax::SymbolAttribute>> {
    let mut symbol = None;
    let mut retained = Vec::with_capacity(attributes.len());
    for attribute in std::mem::take(attributes) {
        if attribute.path().is_ident("__krs_explicit_symbol") {
            let parsed = krs_syntax::SymbolAttribute::parse_tokens(helper_tokens(
                &attribute,
                "__krs_explicit_symbol",
            )?)?;
            if symbol.replace(parsed).is_some() {
                return Err(ExpandError::new(
                    expand::DUPLICATE_SYMBOL,
                    attribute.span(),
                    "duplicate explicit stable-symbol helper",
                ));
            }
        } else {
            retained.push(attribute);
        }
    }
    *attributes = retained;
    Ok(symbol)
}

fn take_strictness_helpers(
    attributes: &mut Vec<Attribute>,
) -> crate::Result<Option<StrictnessAttribute>> {
    let mut strictness = None;
    let mut retained = Vec::with_capacity(attributes.len());
    for attribute in std::mem::take(attributes) {
        let parsed = match helper_entry(attribute.path()) {
            Some(entry @ AttributeMacro::Strict) => Some(parse_strict_attribute(helper_tokens(
                &attribute,
                entry.name(),
            )?)?),
            Some(entry @ AttributeMacro::Seqstrict) => Some(parse_seqstrict_attribute(
                helper_tokens(&attribute, entry.name())?,
            )?),
            _ => None,
        };
        if let Some(parsed) = parsed {
            if strictness.is_some() {
                return Err(ExpandError::new(
                    expand::DUPLICATE_STRICTNESS,
                    attribute.span(),
                    "a constructor may declare only one `strict` or `seqstrict` strategy",
                ));
            }
            strictness = Some(parsed);
        } else {
            retained.push(attribute);
        }
    }
    *attributes = retained;
    Ok(strictness)
}

/// Takes the struct's `#[k::alias]` or `#[k::desugar]` production marker
/// (KF-028), with the name of its helper, which anchors it.
fn take_static_helper(
    attributes: &mut Vec<Attribute>,
) -> crate::Result<Option<(krs_syntax::StaticProductionAttribute, Ident)>> {
    let mut found: Option<(krs_syntax::StaticProductionAttribute, Ident)> = None;
    let mut retained = Vec::with_capacity(attributes.len());
    for attribute in std::mem::take(attributes) {
        let mode = match helper_entry(attribute.path()) {
            Some(AttributeMacro::Alias) => krs_syntax::StaticMode::Alias,
            Some(AttributeMacro::Desugar) => krs_syntax::StaticMode::Desugar,
            _ => {
                retained.push(attribute);
                continue;
            }
        };
        let tokens = match &attribute.meta {
            Meta::Path(_) => TokenStream::new(),
            Meta::List(list) => list.tokens.clone(),
            Meta::NameValue(_) => {
                return Err(ExpandError::new(
                    expand::ALIAS_MARKER_FORM,
                    attribute.span(),
                    format!("`{}` must use marker syntax", mode.name()),
                ));
            }
        };
        let marker = krs_syntax::StaticProductionAttribute::parse_marker(mode, tokens)?;
        let name = attribute
            .path()
            .segments
            .last()
            .expect("helper attributes have a final path segment");
        if let Some((previous, _)) = &found {
            return Err(ExpandError::new(
                expand::DUPLICATE_ALIAS,
                name.ident.span(),
                if previous.mode() == mode {
                    format!("a constructor may declare `{}` only once", mode.name())
                } else {
                    "a production is an alias or a desugar, not both: `alias` also prints backwards, `desugar` only expands".to_owned()
                },
            ));
        }
        found = Some((marker, name.ident.clone()));
    }
    *attributes = retained;
    Ok(found)
}

pub(crate) fn orphan_strictness(
    entry: AttributeMacro,
    attributes: TokenStream,
    _item: TokenStream,
) -> crate::Result<TokenStream> {
    let name = entry.name();
    match entry {
        AttributeMacro::Strict => {
            parse_strict_attribute(attributes)?;
        }
        AttributeMacro::Seqstrict => {
            parse_seqstrict_attribute(attributes)?;
        }
        _ => unreachable!(),
    }
    // The misplaced helper is the invocation itself.
    Err(ExpandError::at_invocation(
        expand::ORPHAN_HELPER,
        format!("`#[k::{name}]` is a constructor helper; place `#[k::constructor(...)]` before it"),
    ))
}

/// Removes the `#[k::token]` attributes stacked below the expanding one and
/// returns them in source order; rustc would otherwise expand each again.
fn take_stacked_token_attributes(
    attributes: &mut Vec<Attribute>,
) -> crate::Result<Vec<krs_syntax::TokenAttribute>> {
    let mut stacked = Vec::new();
    let mut retained = Vec::with_capacity(attributes.len());
    for attribute in std::mem::take(attributes) {
        if helper_entry(attribute.path()) == Some(AttributeMacro::Token) {
            stacked.push(krs_syntax::TokenAttribute::parse_tokens(helper_tokens(
                &attribute, "token",
            )?)?);
        } else {
            retained.push(attribute);
        }
    }
    *attributes = retained;
    Ok(stacked)
}

/// Rejects a token-struct field that names anything but std's `String`, such
/// as the K marker `k::builtin::string::String`, with the lint's own message.
fn token_field_check(item: &ItemStruct, cfg: &[Attribute]) -> TokenStream {
    let syn::Fields::Unnamed(fields) = &item.fields else {
        return TokenStream::new();
    };
    let Some(field) = fields.unnamed.first() else {
        return TokenStream::new();
    };
    let ty = &field.ty;
    quote! {
        #(#cfg)*
        const _: () = {
            #[diagnostic::on_unimplemented(
                message = "this field resolves to the K String marker; token carriers use std's String: import `k::builtin::string` as a module, not `string::String`",
                label = "a token struct's field is std's `String`, which stores nothing at runtime"
            )]
            trait KrsTokenCarrierField {}
            impl KrsTokenCarrierField for ::std::string::String {}
            const fn krs_token_carrier_field<T: KrsTokenCarrierField + ?Sized>() {}
            krs_token_carrier_field::<#ty>();
        };
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "Token metadata and carrier items are emitted together."
)]
pub(crate) fn token(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: TokenStream,
) -> crate::Result<TokenStream> {
    let first = krs_syntax::TokenAttribute::parse_tokens(attributes)?;
    let mut item: Item = syn::parse2(item)?;
    let stacked = match &mut item {
        Item::Struct(item) => take_stacked_token_attributes(&mut item.attrs)?,
        Item::Type(item) => take_stacked_token_attributes(&mut item.attrs)?,
        _ => Vec::new(),
    };
    let declaration = krs_syntax::TokenDeclaration::parse_tokens(item.to_token_stream())?;
    let mut all = vec![first];
    all.extend(stacked);
    let stack = krs_syntax::TokenStack::new(all)?;
    let facade = env.facade_path()?;
    let fallback = TokenRange::for_tokens(&item)?;
    let nonce = expansion_nonce(env, "token", declaration.name(), fallback);
    let key_fn = format_ident!("__krs_token_type_{nonce:016x}");
    let sort_factory = format_ident!("__krs_token_sort_descriptor_{nonce:016x}");
    let grammar_factory = format_ident!("__krs_token_grammar_descriptor_{nonce:016x}");
    let cfg = call_site_cfg_attributes(declaration.attributes())?;
    let name = declaration.name().to_string();
    let declared = call_site_ident(declaration.name())?;

    let grammar_anchors = stack.descriptor_provenance(&declaration)?;
    let grammar_provenance = host_provenance(env, &facade, fallback, &grammar_anchors);
    let ledger = KeyLedger::new(&grammar_anchors, &[]);
    let grammar_name = format!("__krs_grammar_token_{name}");
    let mut slots = WireSlots::new(&facade);
    // The carrier's name: the sort and the owner of every production.
    let token_reference = wire_sort_reference(
        &mut slots,
        &facade,
        ledger.define(declaration.name_key())?,
        &key_fn,
        &name,
    );
    let productions = stack
        .attributes()
        .iter()
        .map(|attribute| -> crate::Result<_> {
            // The content keys the production, its one item and its
            // `token` attribute.
            let key = ledger.define(attribute.content_key())?;
            let item = match attribute.content() {
                krs_syntax::TokenContent::Regex(literal) => WireProductionItem::RegexTerminal {
                    key: key.clone(),
                    precede_regex: None,
                    regex: literal.value(),
                    follow_regex: None,
                },
                krs_syntax::TokenContent::Terminal(literal) => WireProductionItem::Terminal {
                    key: key.clone(),
                    text: literal.value(),
                },
            };
            let lexical_precedence = attribute
                .lexical_precedence()
                .map(|value| -> crate::Result<_> {
                    Ok(krs_ir::DescriptorLexicalPrecedence {
                        key: ledger.define(attribute.precedence_key())?,
                        value,
                    })
                })
                .transpose()?;
            Ok(WireProduction {
                parameters: Vec::new(),
                key: key.clone(),
                template_key: None,
                owner: WireProductionOwner::TokenSort {
                    sort: token_reference.clone(),
                },
                result_sort: token_reference.clone(),
                items: vec![item],
                attributes: vec![WireProductionAttribute::Token {
                    key,
                    lexical_precedence,
                }],
            })
        })
        .collect::<crate::Result<_>>()?;
    let wire = WirePayload::Grammar(Box::new(WireGrammarDescriptor::Tokens { productions }));
    ledger.finish()?;
    let wire = serde_json::to_string(&wire).expect("KRS wire values serialize");
    let slot_tokens = slots.tokens();

    let grammar_factory_tokens = DescriptorFactory {
        facade: &facade,
        factory: &grammar_factory,
        name: quote!(#grammar_name),
        item_kind: quote!(#facade::ItemKind::Grammar),
        disambiguator: quote!("token"),
        identity_label: "Cargo and Rust macro context form a valid token-grammar identity",
        declared_type: quote!(::core::option::Option::None),
        payload: FactoryPayload::wire(wire, slot_tokens),
        cfg: quote!(::core::default::Default::default()),
        attributes: quote!(#(#cfg)*),
        provenance: quote!(#grammar_provenance),
        prelude: TokenStream::new(),
    }
    .render();

    // A struct declares a new closed token sort; a type alias adds token
    // productions to the sort it names and declares nothing else.
    let (sort_factory_tokens, field_check) = match declaration.carrier() {
        krs_syntax::TokenCarrier::Struct(item_struct) => {
            let sort_anchors = declaration.sort_provenance()?;
            let sort_provenance = host_provenance(env, &facade, fallback, &sort_anchors);
            // A token sort's descriptor is its declaration and has no parent.
            KeyLedger::new(&sort_anchors, &[ProvenanceRole::SortDeclaration]).finish()?;
            let sort_wire =
                serde_json::to_string(&WirePayload::Sort(krs_ir::wire::WireSortDescriptor {
                    parents: Vec::new(),
                }))
                .expect("KRS wire values serialize");
            let factory = DescriptorFactory {
                facade: &facade,
                factory: &sort_factory,
                name: quote!(#name),
                item_kind: quote!(#facade::ItemKind::Sort),
                disambiguator: quote!(""),
                identity_label: "Cargo and Rust macro context form a valid token-sort identity",
                declared_type: quote! {
                    ::core::option::Option::Some(
                        #facade::HostDeclarationIdentity::Nominal(#facade::HostTypeKey(#key_fn)),
                    )
                },
                payload: FactoryPayload::wire(sort_wire, quote!(#facade::__KrsSlots::default())),
                cfg: quote!(::core::default::Default::default()),
                attributes: quote!(#(#cfg)*),
                provenance: quote!(#sort_provenance),
                prelude: TokenStream::new(),
            }
            .render();
            (factory, token_field_check(item_struct, &cfg))
        }
        krs_syntax::TokenCarrier::Alias(_) => (TokenStream::new(), TokenStream::new()),
    };

    Ok(quote! {
        #[allow(dead_code)]
        #item

        #(#cfg)*
        #[doc(hidden)]
        fn #key_fn() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#declared>()
        }

        #field_check

        #sort_factory_tokens

        #grammar_factory_tokens
    })
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "Grammar lowering retains all declaration context in one expansion."
)]
fn constructor_grammar(
    (facade, ledger): (&Path, &KeyLedger<'_>),
    (attribute, function, descriptor): (
        &krs_syntax::ConstructorAttribute,
        Option<&krs_syntax::FunctionAttribute>,
        &krs_syntax::ProductionDescriptor,
    ),
    declaration: &krs_syntax::ConstructorDeclaration,
    strictness: Option<&StrictnessAttribute>,
    declared_key: &Ident,
    sort_key: &Ident,
    parameter_markers: &[(Ident, Ident)],
    nonce: u64,
    cfg: &[Attribute],
    provenance: &TokenStream,
    disambiguator: &str,
    functional: bool,
    total: bool,
    [memo, fresh_generator]: [bool; 2],
    hook: Option<&ExpandedHook>,
    static_marker: Option<&krs_syntax::StaticProductionAttribute>,
) -> crate::Result<TokenStream> {
    let name = declaration.name().to_string();
    let grammar_name = format!("__krs_grammar_{name}");
    let factory = format_ident!("__krs_constructor_grammar_{nonce:016x}");
    let result_sort_spelling = spelling(&attribute.sort);
    let mut slots = WireSlots::new(facade);
    let result_sort = wire_sort_reference(
        &mut slots,
        facade,
        ledger.define(attribute.sort_key())?,
        sort_key,
        &result_sort_spelling,
    );
    let template_key = attribute
        .syntax_template()
        .map(|_| ledger.define(attribute.keys().syntax()))
        .transpose()?;
    let items = constructor_production_wire_items(
        (facade, ledger),
        attribute.syntax_template(),
        (declaration.name(), declaration.name_key()),
        declaration.fields(),
        nonce,
        &mut slots,
    )?;
    let strict_key_function = strictness_key_function(
        strictness,
        None,
        declaration
            .fields()
            .iter()
            .map(krs_syntax::ConstructorField::name),
        nonce,
        cfg,
    )?;
    let overload = attribute
        .overload()
        .map(|target| {
            super::productions::overload_wire(
                (facade, ledger),
                target,
                attribute.keys().overload(),
                &format_ident!("__krs_overload_target_{nonce:016x}"),
                cfg,
                &mut slots,
            )
        })
        .transpose()?;
    let overload_tokens = overload
        .as_ref()
        .map(|overload| overload.tokens.clone())
        .unwrap_or_default();
    let mut attributes = super::productions::constructor_metadata_wire(
        ledger,
        attribute.keys(),
        (
            attribute.group.as_ref().map(syn::LitStr::value),
            attribute.keys().group(),
        ),
        attribute.avoid,
        attribute.prefer(),
        attribute.placement(),
        overload.map(|overload| overload.attribute),
        &super::productions::ColorMetadata {
            color: attribute.color(),
            colors: attribute.colors(),
        },
        attribute.structured_format(),
    )?;
    attributes.splice(
        0..0,
        super::productions::production_documentation_wire(ledger, declaration.documentation())?,
    );
    if functional {
        // A total function's `function` is its name, which the descriptor
        // keys; a partial one's is its `partial` marker.
        let read = if total {
            descriptor.function_declaration_key()
        } else {
            function.and_then(krs_syntax::FunctionAttribute::totality_key)
        };
        attributes.insert(
            0,
            WireProductionAttribute::Function {
                key: ledger.define(read)?,
            },
        );
        if total {
            attributes.insert(
                1,
                WireProductionAttribute::Total {
                    key: ledger
                        .define(function.and_then(krs_syntax::FunctionAttribute::totality_key))?,
                },
            );
        }
    }
    if let Some(hook) = hook {
        let key = ledger.define(function.and_then(krs_syntax::FunctionAttribute::hook_key))?;
        attributes.insert(
            if total { 2 } else { 1 },
            match hook {
                ExpandedHook::Catalog(operation) => WireProductionAttribute::Hook {
                    key,
                    operation: *operation,
                },
                ExpandedHook::Raw { namespace, name } => WireProductionAttribute::RawHook {
                    key,
                    namespace: namespace.clone(),
                    name: name.clone(),
                },
                ExpandedHook::Project(path) => WireProductionAttribute::ProjectHook {
                    function: krs_ir::wire::WireHookReference {
                        key,
                        slot: slots.hook_slot(path),
                        authored_path: path_spelling(path),
                    },
                },
            },
        );
    }
    // K's memo hint follows the function and totality markers.
    if memo {
        attributes.insert(
            if total { 2 } else { 1 },
            WireProductionAttribute::Memo {
                key: ledger.define(function.and_then(krs_syntax::FunctionAttribute::memo_key))?,
            },
        );
    }
    // `freshGenerator` follows them and the memo hint (KF-022).
    if fresh_generator {
        attributes.insert(
            1 + usize::from(total) + usize::from(memo),
            WireProductionAttribute::FreshGenerator {
                key: ledger.define(
                    function.and_then(krs_syntax::FunctionAttribute::fresh_generator_key),
                )?,
            },
        );
    }
    // `smtlib` or `smt-hook` follows them and the hook (KF-044), as in KEVM's
    // `[function, total, hook(..), smtlib(..)]`.
    if let Some(smt) = function
        .map(|function| smt_wire(ledger, function))
        .transpose()?
        .flatten()
    {
        attributes.insert(
            1 + usize::from(total)
                + usize::from(memo)
                + usize::from(fresh_generator)
                + usize::from(hook.is_some()),
            smt,
        );
    }
    // `underspecified` is no K attribute; the Definition IR keeps it for the reports and sidecars.
    if let Some(underspecified) = function
        .map(|function| underspecified_wire(ledger, function))
        .transpose()?
        .flatten()
    {
        attributes.push(underspecified);
    }
    // `skipped_operand` is KRS-only too.
    if let Some(skipped_operand) = function
        .map(|function| skipped_operand_wire(ledger, function))
        .transpose()?
        .flatten()
    {
        attributes.push(skipped_operand);
    }
    // `assumed` is no K attribute; the Definition IR keeps it for the reports.
    if let Some(assumed) = function
        .map(|function| assumed_wire(ledger, function))
        .transpose()?
        .flatten()
    {
        attributes.push(assumed);
    }
    // The mark of a declared end's function follows them.
    if let Some(end) = function
        .map(|function| end_wire(ledger, function))
        .transpose()?
        .flatten()
    {
        attributes.push(end);
    }
    if let Some(marker) = static_marker {
        attributes.insert(
            0,
            super::productions::static_mode_wire(
                ledger,
                marker,
                descriptor.marker_name_keys().first(),
            )?,
        );
    }
    if let Some(strict_attribute) =
        super::productions::strictness_wire((facade, ledger), strictness, nonce, &mut slots)?
    {
        attributes.push(strict_attribute);
    }
    let owner_slot = slots.nominal_target_slot(&quote!(#facade::HostTypeKey(#declared_key)));
    let wire = WirePayload::Grammar(Box::new(WireGrammarDescriptor::Production(
        WireProduction {
            key: ledger.define(declaration.name_key())?,
            template_key,
            // The production's owner is the struct it declares.
            owner: WireProductionOwner::Constructor {
                constructor: krs_ir::wire::WireApplicationReference {
                    key: ledger.refer(declaration.name_key())?,
                    target: owner_slot,
                    authored_path: name,
                },
            },
            result_sort,
            items,
            attributes,
            parameters: parameter_wire_references(
                (facade, ledger),
                declaration,
                parameter_markers,
                &mut slots,
            )?,
        },
    )));
    ledger.finish()?;
    let wire = serde_json::to_string(&wire).expect("KRS wire values serialize");
    let slot_tokens = slots.tokens();

    let factory_tokens = DescriptorFactory {
        facade,
        factory: &factory,
        name: quote!(#grammar_name),
        item_kind: quote!(#facade::ItemKind::Grammar),
        disambiguator: quote!(#disambiguator),
        identity_label: "Cargo and Rust macro context form a valid grammar identity",
        declared_type: quote!(::core::option::Option::None),
        payload: FactoryPayload::wire(wire, slot_tokens),
        cfg: quote!(::core::default::Default::default()),
        attributes: quote!(#(#cfg)*),
        provenance: quote!(#provenance),
        prelude: TokenStream::new(),
    }
    .render();

    Ok(quote! {
        #strict_key_function
        #overload_tokens

        #factory_tokens
    })
}

fn constructor_production_wire_items(
    (facade, ledger): (&Path, &KeyLedger<'_>),
    template: Option<&krs_syntax::SyntaxTemplate>,
    (name, declaration_key): (&Ident, Option<&krs_ir::ProvenanceKey>),
    fields: &[krs_syntax::ConstructorField],
    nonce: u64,
    slots: &mut WireSlots,
) -> crate::Result<Vec<WireProductionItem>> {
    let mut items = Vec::new();
    if let Some(template) = template {
        for (item_index, item) in template.items().iter().enumerate() {
            let key = ledger.define(template.item_key(item_index))?;
            match item {
                SyntaxTemplateItem::Terminal(text) => items.push(WireProductionItem::Terminal {
                    key,
                    text: text.to_owned(),
                }),
                SyntaxTemplateItem::Field(field_name) => {
                    let declaration_index = fields
                        .iter()
                        .position(|field| field.name() == field_name)
                        .ok_or_else(|| {
                            ExpandError::new(
                                expand::MISSING_CHECKED_FIELD,
                                name.span(),
                                "checked template field disappeared",
                            )
                        })?;
                    let sort_key =
                        format_ident!("__krs_constructor_field_{nonce:016x}_{declaration_index}");
                    let sort_spelling = fields[declaration_index].term_sort().sort_token_text();
                    // The field's sort and declaration, which the template
                    // names.
                    let field = &fields[declaration_index];
                    let sort = wire_sort_reference(
                        slots,
                        facade,
                        ledger.define(field.sort_key())?,
                        &sort_key,
                        &sort_spelling,
                    );
                    items.push(WireProductionItem::NonTerminal {
                        key,
                        field_key: ledger.define(template.value_reference_key(item_index))?,
                        declaration_key: Some(ledger.define(field.name_key())?),
                        field: krs_ir::ProductionFieldId::new(field_name.clone())
                            .expect("Rust field identifiers are valid production fields"),
                        sort: Box::new(sort),
                    });
                }
            }
        }
    } else {
        // Without a template the production reads as the struct's name,
        // which declares it: the terminal names the key the production
        // defines.
        let key = ledger.refer(declaration_key)?;
        items.push(WireProductionItem::Terminal {
            key,
            text: name.to_string(),
        });
        for (index, field) in fields.iter().enumerate() {
            // The field's name keys its item, its field and its declaration.
            let key = ledger.define(field.name_key())?;
            let sort_key = format_ident!("__krs_constructor_field_{nonce:016x}_{index}");
            let sort_spelling = field.term_sort().sort_token_text();
            items.push(WireProductionItem::NonTerminal {
                key: key.clone(),
                field_key: key.clone(),
                declaration_key: Some(key),
                field: krs_ir::ProductionFieldId::new(field.name().to_string())
                    .expect("Rust field identifiers are valid production fields"),
                sort: Box::new(wire_sort_reference(
                    slots,
                    facade,
                    ledger.define(field.sort_key())?,
                    &sort_key,
                    &sort_spelling,
                )),
            });
        }
    }
    Ok(items)
}

#[cfg(test)]
mod hook_path_tests {
    use super::{ExpandedHook, is_catalog_path, path_hook, path_spelling};
    use krs_diagnostic::codes::expand;
    use syn::Path;

    fn path(text: &str) -> Path {
        syn::parse_str(text).unwrap()
    }

    #[test]
    fn a_two_segment_krypto_path_is_the_catalog_and_every_other_path_a_project_hook() {
        assert!(is_catalog_path(&path("krypto::keccak256_raw")));
        assert!(is_catalog_path(&path("krypto::sha256_hex")));
        for project in [
            "my_hooks::f",
            "f",
            "krypto",
            "krypto::nested::f",
            "crate::krypto::f",
            "my_hooks::krypto::f",
            "kryptos::f",
        ] {
            assert!(!is_catalog_path(&path(project)), "{project}");
            assert!(
                matches!(path_hook(&path(project)), Ok(ExpandedHook::Project(_))),
                "{project}"
            );
        }
        assert!(matches!(
            path_hook(&path("krypto::keccak256_raw")),
            Ok(ExpandedHook::Catalog(
                krs_ir::HookOperation::KryptoKeccak256Raw
            ))
        ));
        // An unknown catalog name stays the catalog's error; it never falls through to a
        // project path.
        let error = path_hook(&path("krypto::sha256_hex")).unwrap_err();
        assert!(
            error
                .diagnostics()
                .all(|diagnostic| diagnostic.code == expand::UNKNOWN_HOOK)
        );
    }

    #[test]
    fn a_project_hook_path_is_spelled_as_written() {
        assert_eq!(path_spelling(&path("my_hooks::f")), "my_hooks::f");
        assert_eq!(
            path_spelling(&path("::my_hooks::inner::f")),
            "::my_hooks::inner::f"
        );
        assert_eq!(path_spelling(&path("f")), "f");
    }
}
