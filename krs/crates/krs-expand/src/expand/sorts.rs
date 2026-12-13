//! Sort declarations: `#[k::sort]`, `sorts!`, the facade's framework sort block, `#[k::bracket]`, and `#[k::subsort]`.

use crate::ExpandError;
use krs_diagnostic::codes::expand;
use krs_syntax::KrsSyntax;
use std::collections::{BTreeMap, BTreeSet};

use super::factory::{DescriptorFactory, FactoryPayload};
use super::ledger::KeyLedger;
use super::terms::{WireSlots, wire_sort_reference};
use krs_ir::lower_hex;
use krs_ir::wire::{
    WireGrammarDescriptor, WirePayload, WireSortDescriptor, WireSortReference, WireTypeReference,
};
use krs_syntax::surface::{AttributeMacro, helper_entry};
use krs_syntax::{ProvenanceAnchor, SyntaxTemplateItem, TokenRange};
use proc_macro2::{Span, TokenStream};
use quote::{ToTokens, format_ident, quote};
use syn::ext::IdentExt;
use syn::spanned::Spanned;
use syn::{Attribute, Ident, ItemTrait, Path, parse_quote};

use super::constructors::{reject_unexpanded_symbol, take_explicit_symbol_helper};
use super::nonce::expansion_nonce;
use super::tokens::{call_site_cfg_attributes, call_site_ident, helper_tokens, spelling};
use crate::environment::MacroEnvironment;
use crate::provenance::host_provenance;

#[expect(
    clippy::too_many_lines,
    reason = "The sort's descriptor, its brackets' grammar and its marker items are emitted together."
)]
pub(crate) fn sort(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: TokenStream,
) -> crate::Result<TokenStream> {
    let attribute = krs_syntax::SortAttribute::parse_tokens(attributes)?;
    let mut item: ItemTrait = syn::parse2(item)?;
    reject_unexpanded_symbol(&item.attrs)?;
    let explicit_symbol = take_explicit_symbol_helper(&mut item.attrs)?;
    let brackets = take_bracket_helpers(&mut item.attrs)?;
    let declaration = krs_syntax::SortDeclaration::parse_tokens(item.to_token_stream())?;
    let alias = attribute.checked_alias(&declaration.item().ident)?;
    let facade = env.facade_path()?;
    if attribute.parents().len() != declaration.parents().len() {
        return Err(ExpandError::new(
            expand::SORT_PARENT_MISMATCH,
            declaration.item().ident.span(),
            "a reference sort must materialize one semantic parent path for each Rust marker supertrait",
        ));
    }
    let anchors =
        attribute.descriptor_provenance(&declaration.item().ident, explicit_symbol.as_ref())?;
    let fallback = krs_syntax::TokenRange::for_tokens(declaration.item())?;
    let provenance = host_provenance(env, &facade, fallback, &anchors);
    let ledger = KeyLedger::new(&anchors, &SORT_FIXED_KEYS);
    let nonce = expansion_nonce(env, "sort", &declaration.item().ident, fallback);
    let factory = format_ident!(
        "__krs_sort_descriptor_{nonce:016x}",
        span = Span::call_site()
    );
    let declared_key = format_ident!("__krs_sort_type_{nonce:016x}", span = Span::call_site());
    let item = declaration.item();
    let name = alias.to_string();
    let declared_type = call_site_ident(alias)?;
    let cfg = call_site_cfg_attributes(&item.attrs)?;

    let mut key_functions = Vec::new();
    let mut parents = Vec::new();
    let mut slots = WireSlots::new(&facade);
    let semantic_parents = attribute.parents();
    for (index, parent) in semantic_parents.iter().enumerate() {
        let parent_key = ledger.define(attribute.parent_keys().get(index))?;
        let key = format_ident!(
            "__krs_sort_parent_{nonce:016x}_{index}",
            span = Span::call_site()
        );
        let parent_type = parent;
        let spelling = spelling(parent);
        key_functions.push(quote! {
            #(#cfg)*
            #[doc(hidden)]
            fn #key() -> ::core::any::TypeId {
                ::core::any::TypeId::of::<#parent_type>()
            }
        });
        parents.push(WireSortReference {
            key: parent_key,
            target: WireTypeReference {
                slot: slots.type_slot(quote!(#facade::HostTypeKey(#key))),
                authored_path: spelling,
            },
        });
    }

    let mut grammar = Vec::new();
    for (index, bracket) in brackets.iter().enumerate() {
        grammar.push(expand_bracket_grammar(
            env,
            &facade,
            &name,
            &bracket.sort_descriptor(Some(&attribute), &declaration.item().ident)?,
            bracket,
            nonce,
            index,
            &cfg,
        )?);
    }
    ledger.finish()?;
    let wire = serde_json::to_string(&WirePayload::Sort(WireSortDescriptor { parents }))
        .expect("KRS wire values serialize");
    let slot_tokens = slots.tokens();

    let factory_tokens = DescriptorFactory {
        facade: &facade,
        factory: &factory,
        name: quote!(#name),
        item_kind: quote!(#facade::ItemKind::Sort),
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

    Ok(quote! {
        #[allow(dead_code)]
        #item

        #(#cfg)*
        #[doc(hidden)]
        fn #declared_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#declared_type>()
        }

        #(#key_functions)*

        #factory_tokens

        #(#grammar)*
    })
}

/// The keys a sort descriptor names by itself: the sort's declaration,
/// which is the descriptor, and an explicit `#[k::symbol]`, which the
/// collector reads from its own parse.
const SORT_FIXED_KEYS: [krs_syntax::ProvenanceRole; 2] = [
    krs_syntax::ProvenanceRole::SortDeclaration,
    krs_syntax::ProvenanceRole::StableSymbol,
];

/// Expands the readable sort block into marker/alias pairs and semantic edges.
///
/// A direct member also receives every local ancestor marker required by the
/// generated Rust supertrait graph. The pair set is deduplicated so diamonds
/// produce exactly one Rust impl for their shared ancestor; only the authored
/// direct edge is registered as an object-language subsort descriptor.
pub(crate) fn sorts(env: &dyn MacroEnvironment, input: TokenStream) -> crate::Result<TokenStream> {
    let declaration = krs_syntax::SortsDeclaration::parse_tokens(input)?;
    let facade = env.facade_path()?;
    let local_parents = declaration
        .entries()
        .iter()
        .filter_map(|entry| match entry {
            krs_syntax::SortsEntry::Sort(sort) => {
                Some((sort.name().unraw().to_string(), sort.parents().to_vec()))
            }
            krs_syntax::SortsEntry::Membership(_) => None,
        })
        .collect::<BTreeMap<_, _>>();
    let mut output = Vec::new();
    let mut rust_memberships = Vec::new();
    let mut emitted_rust_memberships = BTreeSet::new();
    let mut readable_memberships = BTreeMap::new();
    for entry in declaration.entries() {
        match entry {
            krs_syntax::SortsEntry::Sort(sort) => {
                output.push(expand_readable_sort(env, &facade, sort, Registration::Inventory)?.0);
            }
            krs_syntax::SortsEntry::Membership(membership) => {
                for (index, (member, anchors)) in membership.member_descriptors().enumerate() {
                    let identity = ReadableMembershipIdentity::new(membership.supersort(), member);
                    if let Some(first_span) =
                        readable_memberships.insert(identity.item_name.clone(), member.span())
                    {
                        let mut error = ExpandError::new(
                            expand::DUPLICATE_MEMBERSHIP_RELATION,
                            member.span(),
                            format!(
                                "duplicate readable membership relation `{}`",
                                identity.relation
                            ),
                        );
                        error.combine(ExpandError::new(
                            expand::DUPLICATE_MEMBERSHIP_RELATION,
                            first_span,
                            "first declared here",
                        ));
                        return Err(error);
                    }
                    let mut supersorts = vec![membership.supersort().clone()];
                    push_local_sort_ancestors(
                        membership.supersort(),
                        &local_parents,
                        &mut BTreeSet::new(),
                        &mut supersorts,
                    );
                    for supersort in supersorts {
                        let marker = readable_sort_marker_path(&facade, &supersort)?;
                        let marker_key = spelling(&marker);
                        let member_key = spelling(member);
                        if emitted_rust_memberships.insert((marker_key, member_key)) {
                            rust_memberships.push(quote!(impl #marker for #member {}));
                        }
                    }
                    output.push(expand_readable_membership(
                        env, &facade, membership, index, anchors, &identity,
                    )?);
                }
            }
        }
    }
    Ok(quote!(#(#output)* #(#rust_memberships)*))
}

/// Expands the facade's own framework sort block and lists its factories.
///
/// Each sort expands as in [`sorts`], except that its descriptor factory is not
/// registered: the crate-private `FRAMEWORK_FACTORIES` table is the only list
/// of the framework factories, which both facade entry points always run.
pub(crate) fn framework_sorts(
    env: &dyn MacroEnvironment,
    input: TokenStream,
) -> crate::Result<TokenStream> {
    let declaration = krs_syntax::SortsDeclaration::parse_tokens(input)?;
    let facade = env.facade_path()?;
    let mut output = Vec::new();
    let mut factories = Vec::new();
    for entry in declaration.entries() {
        let sort = match entry {
            krs_syntax::SortsEntry::Sort(sort) if sort.brackets().is_empty() => sort,
            krs_syntax::SortsEntry::Sort(sort) => {
                return Err(ExpandError::new(
                    expand::FRAMEWORK_SORT_ENTRY,
                    sort.name().span(),
                    "a framework sort has no bracket",
                ));
            }
            krs_syntax::SortsEntry::Membership(membership) => {
                return Err(ExpandError::new(
                    expand::FRAMEWORK_SORT_ENTRY,
                    membership.supersort().span(),
                    "the framework sort block declares only sorts",
                ));
            }
        };
        let (tokens, factory) =
            expand_readable_sort(env, &facade, sort, Registration::FrameworkTable)?;
        output.push(tokens);
        factories.push(factory);
    }
    Ok(quote! {
        #(#output)*

        #[doc(hidden)]
        pub(crate) const FRAMEWORK_FACTORIES: &[fn() -> ::core::result::Result<#facade::HostDescriptor, #facade::HostProvenanceError>] =
            &[#(#factories),*];
    })
}

/// How a readable sort's descriptor factory reaches the collector.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Registration {
    /// Registered through `__register_host_descriptor!`.
    Inventory,
    /// Listed only by the facade's `FRAMEWORK_FACTORIES` table.
    FrameworkTable,
}

fn push_local_sort_ancestors(
    sort: &Path,
    local_parents: &BTreeMap<String, Vec<Path>>,
    visited: &mut BTreeSet<String>,
    output: &mut Vec<Path>,
) {
    let Some(name) = local_sort_name(sort) else {
        return;
    };
    if !visited.insert(name.clone()) {
        return;
    }
    let Some(parents) = local_parents.get(&name) else {
        return;
    };
    for parent in parents {
        if local_sort_name(parent).is_some_and(|parent| local_parents.contains_key(&parent)) {
            output.push(parent.clone());
            push_local_sort_ancestors(parent, local_parents, visited, output);
        }
    }
}

/// The local sort a one-segment path names, by its identifier (`r#Stmt` is `Stmt`).
fn local_sort_name(path: &Path) -> Option<String> {
    (path.leading_colon.is_none() && path.segments.len() == 1)
        .then(|| path.segments[0].ident.unraw().to_string())
}

fn is_framework_sort_path(path: &Path) -> bool {
    path.segments
        .last()
        .is_some_and(|segment| matches!(segment.ident.to_string().as_str(), "KItem" | "KResult"))
}

/// Expands one readable sort and returns its tokens and descriptor factory.
fn expand_readable_sort(
    env: &dyn MacroEnvironment,
    facade: &Path,
    declaration: &krs_syntax::SortsSort,
    registration: Registration,
) -> crate::Result<(TokenStream, Ident)> {
    let anchors = declaration.provenance()?;
    let fallback = anchors
        .first()
        .map(ProvenanceAnchor::range)
        .ok_or_else(|| {
            ExpandError::new(
                expand::EMPTY_SORT_DECLARATION,
                declaration.name().span(),
                "empty sort declaration",
            )
        })?;
    let provenance = host_provenance(env, facade, fallback, &anchors);
    let ledger = KeyLedger::new(&anchors, &SORT_FIXED_KEYS);
    let nonce = expansion_nonce(env, "readable_sort", declaration.name(), fallback);
    let factory = format_ident!("__krs_sort_descriptor_{nonce:016x}");
    let declared_key = format_ident!("__krs_sort_type_{nonce:016x}");
    // The sort's identifier: a raw `r#Stmt` is the sort `Stmt`.
    let name = declaration.name().unraw().to_string();
    // Preserve the declaration token so references resolved through the
    // generated alias navigate back to the readable `Sort;` declaration.
    let alias = declaration.name();
    let marker = format_ident!("{}Sort", declaration.name(), span = Span::call_site());
    let parent_markers = declaration
        .parents()
        .iter()
        .map(|parent| readable_sort_marker_path(facade, parent))
        .collect::<Result<Vec<_>, _>>()?;
    let marker_trait = readable_sort_marker(&name, &marker, &parent_markers);

    let mut parent_functions = Vec::new();
    let mut parents = Vec::new();
    let mut slots = WireSlots::new(facade);
    for (index, parent) in declaration.parents().iter().enumerate() {
        let parent_key = ledger.define(declaration.parent_keys().get(index))?;
        let key = format_ident!("__krs_sort_parent_{nonce:016x}_{index}");
        // This hidden reference gives language tooling a real use of the
        // authored parent path while retaining its input span.
        let path = parent;
        let authored = spelling(parent);
        parent_functions.push(quote! {
            #[doc(hidden)]
            fn #key() -> ::core::any::TypeId {
                ::core::any::TypeId::of::<#path>()
            }
        });
        parents.push(WireSortReference {
            key: parent_key,
            target: WireTypeReference {
                slot: slots.type_slot(quote!(#facade::HostTypeKey(#key))),
                authored_path: authored,
            },
        });
    }

    let mut brackets = Vec::new();
    for (index, (bracket, descriptor)) in declaration.bracket_descriptors().enumerate() {
        brackets.push(expand_bracket_grammar_parts(
            env,
            facade,
            &name,
            &declared_key,
            bracket,
            descriptor,
            nonce,
            index,
            &[],
        )?);
    }

    ledger.finish()?;
    let wire = serde_json::to_string(&WirePayload::Sort(WireSortDescriptor { parents }))
        .expect("KRS wire values serialize");
    let slot_tokens = slots.tokens();

    let descriptor_factory = DescriptorFactory {
        facade,
        factory: &factory,
        name: quote!(#name),
        item_kind: quote!(#facade::ItemKind::Sort),
        disambiguator: quote!(""),
        identity_label: "Cargo and Rust macro context form a valid host identity",
        declared_type: quote! {
            ::core::option::Option::Some(
                #facade::HostDeclarationIdentity::Nominal(#facade::HostTypeKey(#declared_key)),
            )
        },
        payload: FactoryPayload::wire(wire, slot_tokens),
        cfg: quote!(::core::default::Default::default()),
        attributes: TokenStream::new(),
        provenance: quote!(#provenance),
        prelude: TokenStream::new(),
    };
    let factory_tokens = match registration {
        Registration::Inventory => descriptor_factory.render(),
        Registration::FrameworkTable => descriptor_factory.render_unregistered(),
    };

    let tokens = quote! {
        #marker_trait
        #[doc = concat!("Symbolic term type generated for the `", #name, "` K sort.")]
        #[allow(dead_code)]
        pub type #alias = #facade::Term<dyn #marker>;

        #[doc(hidden)]
        fn #declared_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#alias>()
        }

        #(#parent_functions)*

        #factory_tokens
        #(#brackets)*
    };
    Ok((tokens, factory))
}

fn expand_readable_membership(
    env: &dyn MacroEnvironment,
    facade: &Path,
    declaration: &krs_syntax::SortsMembership,
    index: usize,
    anchors: &[ProvenanceAnchor],
    identity: &ReadableMembershipIdentity,
) -> crate::Result<TokenStream> {
    let member = &declaration.members()[index];
    let fallback = anchors[0].range();
    let provenance = host_provenance(env, facade, fallback, anchors);
    let ledger = KeyLedger::new(anchors, &[]);
    let rust_key = &identity.rust_key;
    let super_key = format_ident!("__krs_subsort_super_{rust_key}", span = Span::call_site());
    let sub_key = format_ident!("__krs_subsort_sub_{rust_key}", span = Span::call_site());
    let factory = format_ident!(
        "__krs_subsort_descriptor_{rust_key}",
        span = Span::call_site()
    );
    let grammar_name = &identity.item_name;
    // Keep these descriptor-only references attached to the authored
    // membership paths. rust-analyzer can then map definition, hover, and
    // rename requests through the proc-macro expansion; reparsing them with
    // call-site spans severs that mapping. The emitted Rust meaning is
    // unchanged because both paths already parsed successfully above.
    let supersort_alias = declaration.supersort();
    let member_path = member;
    let super_spelling = spelling(declaration.supersort());
    let sub_spelling = spelling(member);
    let mut slots = WireSlots::new(facade);
    // Each member is a descriptor of its own, whose keys are the first of
    // their roles.
    let supersort = wire_sort_reference(
        &mut slots,
        facade,
        ledger.define(declaration.supersort_key())?,
        &super_key,
        &super_spelling,
    );
    let subsort = wire_sort_reference(
        &mut slots,
        facade,
        ledger.define(declaration.member_sub_sort_key(index))?,
        &sub_key,
        &sub_spelling,
    );
    let wire = WirePayload::Grammar(Box::new(WireGrammarDescriptor::Subsort {
        key: ledger.define(declaration.member_key(index))?,
        subsort,
        supersort,
    }));
    ledger.finish()?;
    let wire = serde_json::to_string(&wire).expect("KRS wire values serialize");
    let slot_tokens = slots.tokens();
    let factory_tokens = DescriptorFactory {
        facade,
        factory: &factory,
        name: quote!(#grammar_name),
        item_kind: quote!(#facade::ItemKind::Grammar),
        disambiguator: quote!("subsort"),
        identity_label: "Cargo and Rust macro context form a valid subsort identity",
        declared_type: quote!(::core::option::Option::None),
        payload: FactoryPayload::wire(wire, slot_tokens),
        cfg: quote!(::core::default::Default::default()),
        attributes: TokenStream::new(),
        provenance: quote!(#provenance),
        prelude: TokenStream::new(),
    }
    .render();

    Ok(quote! {
        #[doc(hidden)]
        fn #super_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#supersort_alias>()
        }

        #[doc(hidden)]
        fn #sub_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#member_path>()
        }

        #factory_tokens
    })
}

struct ReadableMembershipIdentity {
    item_name: String,
    relation: String,
    rust_key: String,
}

impl ReadableMembershipIdentity {
    fn new(supersort: &Path, member: &Path) -> Self {
        let member = canonical_readable_path(member);
        let supersort = canonical_readable_path(supersort);
        let relation = format!("{member} -> {supersort}");
        let item_name = format!("__krs_grammar_subsort(member={member};supersort={supersort})");
        let rust_key = rust_identifier_key(&item_name);
        Self {
            item_name,
            relation,
            rust_key,
        }
    }
}

fn canonical_readable_path(path: &Path) -> String {
    let root = if path.leading_colon.is_some() {
        "absolute"
    } else {
        "relative"
    };
    let segments = path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>()
        .join(".");
    format!("{root}:{segments}")
}

fn rust_identifier_key(value: &str) -> String {
    lower_hex(value.as_bytes())
}

/// A readable sort's marker trait. A Rust bound on the marker is a membership
/// KRS states only where a `k::sorts!` line or a subsort impl says so: one a
/// type lacks is the author's missing line.
fn readable_sort_marker(name: &str, marker: &Ident, parent_markers: &[Path]) -> TokenStream {
    let membership = sort_membership_attribute(
        &format!("the K sort `{name}`"),
        &format!(
            "a `k::sorts!` membership line (`impl {name} for T;`) places a type below the sort it names and that sort's parents in the same block; a sort another block or the framework declares takes a line of its own"
        ),
    );
    quote! {
        #[doc = concat!("Membership marker generated for the `", #name, "` K sort.")]
        #membership
        #[allow(dead_code)]
        pub trait #marker: #(#parent_markers)+* {}
    }
}

/// The KRS-coded diagnostic of a generated sort marker: rustc reports it where
/// a type stands that no membership places below the marker's sort.
pub(super) fn sort_membership_attribute(sort: &str, note: &str) -> TokenStream {
    let message = format!(
        "[{}] `{{Self}}` is not a member of {sort}",
        expand::SORT_MEMBERSHIP
    );
    let label = format!("`{{Self}}` is not declared below {sort}");
    quote! {
        #[diagnostic::on_unimplemented(message = #message, label = #label, note = #note)]
    }
}

fn readable_sort_marker_path(facade: &Path, path: &Path) -> crate::Result<Path> {
    if is_framework_sort_path(path) {
        let name = path
            .segments
            .last()
            .expect("a framework sort path is nonempty")
            .ident
            .clone();
        let marker = format_ident!("{name}Sort", span = Span::call_site());
        return Ok(parse_quote!(#facade::#marker));
    }
    let mut marker = path.clone();
    let Some(last) = marker.segments.last_mut() else {
        return Err(ExpandError::new(
            expand::EMPTY_SORT_PATH,
            path.span(),
            "sort path must not be empty",
        ));
    };
    last.ident = format_ident!("{}Sort", last.ident, span = Span::call_site());
    Ok(marker)
}

fn take_bracket_helpers(
    attributes: &mut Vec<Attribute>,
) -> crate::Result<Vec<krs_syntax::BracketAttribute>> {
    let mut brackets = Vec::new();
    let mut retained = Vec::with_capacity(attributes.len());
    for attribute in std::mem::take(attributes) {
        if helper_entry(attribute.path()) == Some(AttributeMacro::Bracket) {
            brackets.push(krs_syntax::BracketAttribute::parse_tokens(helper_tokens(
                &attribute,
                AttributeMacro::Bracket.name(),
            )?)?);
        } else {
            retained.push(attribute);
        }
    }
    *attributes = retained;
    Ok(brackets)
}

pub(crate) fn bracket(attributes: TokenStream, _item: TokenStream) -> crate::Result<TokenStream> {
    krs_syntax::BracketAttribute::parse_tokens(attributes)?;
    // The misplaced helper is the invocation itself.
    Err(ExpandError::at_invocation(
        expand::ORPHAN_HELPER,
        "`#[k::bracket]` is a sort helper; place `#[k::sort]` before it",
    ))
}

pub(crate) fn subsort(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: TokenStream,
) -> crate::Result<TokenStream> {
    let declaration = krs_syntax::SubsortDeclaration::parse_tokens(item)?;
    if attributes.is_empty() {
        return Err(declaration.unaliased_error().into());
    }
    let reference = krs_syntax::SubsortAttribute::parse_tokens(attributes)?;
    let facade = env.facade_path()?;
    let fallback = TokenRange::for_tokens(declaration.item())?;
    let anchors = declaration.provenance(&reference)?;
    let provenance = host_provenance(env, &facade, fallback, &anchors);
    let ledger = KeyLedger::new(&anchors, &[]);
    let identity = ReadableMembershipIdentity::new(reference.sort(), declaration.sub_sort());
    let super_key = format_ident!("__krs_subsort_super_{}", identity.rust_key);
    let sub_key = format_ident!("__krs_subsort_sub_{}", identity.rust_key);
    let factory = format_ident!("__krs_subsort_descriptor_{}", identity.rust_key);
    let grammar_name = identity.item_name;
    let semantic_super = reference.sort();
    let super_path = semantic_super;
    let sub_path = declaration.sub_sort();
    let super_spelling = spelling(semantic_super);
    let sub_spelling = spelling(declaration.sub_sort());
    let item = declaration.item();
    let cfg = call_site_cfg_attributes(&item.attrs)?;
    let mut slots = WireSlots::new(&facade);
    let supersort = wire_sort_reference(
        &mut slots,
        &facade,
        ledger.define(reference.sort_key())?,
        &super_key,
        &super_spelling,
    );
    let subsort = wire_sort_reference(
        &mut slots,
        &facade,
        ledger.define(declaration.sub_sort_key())?,
        &sub_key,
        &sub_spelling,
    );
    let wire = WirePayload::Grammar(Box::new(WireGrammarDescriptor::Subsort {
        key: ledger.define(declaration.key())?,
        subsort,
        supersort,
    }));
    ledger.finish()?;
    let wire = serde_json::to_string(&wire).expect("KRS wire values serialize");
    let slot_tokens = slots.tokens();

    let factory_tokens = DescriptorFactory {
        facade: &facade,
        factory: &factory,
        name: quote!(#grammar_name),
        item_kind: quote!(#facade::ItemKind::Grammar),
        disambiguator: quote!("subsort"),
        identity_label: "Cargo and Rust macro context form a valid subsort identity",
        declared_type: quote!(::core::option::Option::None),
        payload: FactoryPayload::wire(wire, slot_tokens),
        cfg: quote!(::core::default::Default::default()),
        attributes: quote!(#(#cfg)*),
        provenance: quote!(#provenance),
        prelude: TokenStream::new(),
    }
    .render();

    Ok(quote! {
        #[allow(dead_code)]
        #item

        #(#cfg)*
        #[doc(hidden)]
        fn #super_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#super_path>()
        }

        #(#cfg)*
        #[doc(hidden)]
        fn #sub_key() -> ::core::any::TypeId {
            ::core::any::TypeId::of::<#sub_path>()
        }

        #factory_tokens
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "Bracket lowering passes the complete declaration context explicitly."
)]
fn expand_bracket_grammar(
    env: &dyn MacroEnvironment,
    facade: &Path,
    semantic_sort_name: &str,
    descriptor: &krs_syntax::BracketDescriptor,
    bracket: &krs_syntax::BracketAttribute,
    nonce: u64,
    index: usize,
    cfg: &[Attribute],
) -> crate::Result<TokenStream> {
    let sort_key = format_ident!("__krs_sort_type_{nonce:016x}");
    expand_bracket_grammar_parts(
        env,
        facade,
        semantic_sort_name,
        &sort_key,
        bracket,
        descriptor,
        nonce,
        index,
        cfg,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "Bracket lowering passes the complete declaration context explicitly."
)]
fn expand_bracket_grammar_parts(
    env: &dyn MacroEnvironment,
    facade: &Path,
    sort_name: &str,
    sort_key: &Ident,
    bracket: &krs_syntax::BracketAttribute,
    descriptor: &krs_syntax::BracketDescriptor,
    nonce: u64,
    index: usize,
    cfg: &[Attribute],
) -> crate::Result<TokenStream> {
    let anchors = descriptor.anchors();
    let fallback = anchors
        .first()
        .map(ProvenanceAnchor::range)
        .ok_or_else(|| {
            ExpandError::new(
                expand::EMPTY_BRACKET,
                bracket.template().literal().span(),
                "empty bracket",
            )
        })?;
    let provenance = host_provenance(env, facade, fallback, anchors);
    let ledger = KeyLedger::new(anchors, &[]);
    let factory = format_ident!("__krs_bracket_descriptor_{nonce:016x}_{index}");
    let grammar_name = format!("__krs_grammar_bracket_{sort_name}_{index}");
    let mut slots = WireSlots::new(facade);
    // The bracketed sort's name, whose key the descriptor holds; the owner,
    // the result and the value all name it.
    let sort_reference = wire_sort_reference(
        &mut slots,
        facade,
        ledger.define(Some(descriptor.sort_key()))?,
        sort_key,
        sort_name,
    );
    let mut items = Vec::new();
    for (item_index, item) in bracket.template().items().iter().enumerate() {
        let key = ledger.define(bracket.item_key(item_index))?;
        match item {
            SyntaxTemplateItem::Terminal(text) => {
                items.push(krs_ir::wire::WireProductionItem::Terminal {
                    key,
                    text: text.to_owned(),
                });
            }
            SyntaxTemplateItem::Field(_) => {
                let field_key = ledger.define(bracket.value_reference_key(item_index))?;
                items.push(krs_ir::wire::WireProductionItem::NonTerminal {
                    key,
                    field_key,
                    declaration_key: None,
                    field: krs_ir::ProductionFieldId::new("value")
                        .expect("the bracket value field is valid"),
                    sort: Box::new(sort_reference.clone()),
                });
            }
        }
    }
    let disambiguator = format!("bracket:{index}");
    let wire = WirePayload::Grammar(Box::new(WireGrammarDescriptor::Production(
        krs_ir::wire::WireProduction {
            parameters: Vec::new(),
            key: ledger.define(bracket.key())?,
            template_key: None,
            owner: krs_ir::wire::WireProductionOwner::BracketSort {
                sort: sort_reference.clone(),
            },
            result_sort: sort_reference,
            items,
            // The declaration again, as the production's attribute.
            attributes: vec![krs_ir::wire::WireProductionAttribute::Bracket {
                key: ledger.refer(bracket.key())?,
            }],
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
        identity_label: "Cargo and Rust macro context form a valid bracket identity",
        declared_type: quote!(::core::option::Option::None),
        payload: FactoryPayload::wire(wire, slot_tokens),
        cfg: quote!(::core::default::Default::default()),
        attributes: quote!(#(#cfg)*),
        provenance: quote!(#provenance),
        prelude: TokenStream::new(),
    }
    .render();

    Ok(quote! {
        #factory_tokens
    })
}

#[cfg(test)]
mod tests {
    use super::ReadableMembershipIdentity;
    use krs_syntax::KrsSyntax;

    fn membership_identity_bytes(source: &str) -> Vec<Vec<u8>> {
        let declaration = krs_syntax::SortsDeclaration::parse_source(source).unwrap();
        let mut identities = Vec::new();
        for entry in declaration.entries() {
            let krs_syntax::SortsEntry::Membership(membership) = entry else {
                continue;
            };
            for member in membership.members() {
                identities.push(
                    ReadableMembershipIdentity::new(membership.supersort(), member)
                        .item_name
                        .into_bytes(),
                );
            }
        }
        identities.sort();
        identities
    }

    #[test]
    fn readable_membership_identity_ignores_layout_and_unrelated_order() {
        let baseline = membership_identity_bytes(
            r"
                Target;
                Alpha;
                impl Target for domain::First, domain::Second;
                Tail;
                impl external::Target for ::rooted::Member;
            ",
        );
        let reformatted_and_reordered = membership_identity_bytes(
            r"
                Tail ;

                impl external::Target
                    for ::rooted::Member;
                Alpha;
                Target;
                impl Target for domain::Second,
                    domain::First;
            ",
        );

        assert_eq!(baseline, reformatted_and_reordered);
        let mut expected = vec![
            b"__krs_grammar_subsort(member=absolute:rooted.Member;supersort=relative:external.Target)"
                .to_vec(),
            b"__krs_grammar_subsort(member=relative:domain.First;supersort=relative:Target)"
                .to_vec(),
            b"__krs_grammar_subsort(member=relative:domain.Second;supersort=relative:Target)"
                .to_vec(),
        ];
        expected.sort();
        assert_eq!(baseline, expected);
    }

    #[test]
    fn readable_membership_identity_retains_full_paths_without_helper_collisions() {
        let first_member: syn::Path = syn::parse_str("alpha::Member").unwrap();
        let first_sort: syn::Path = syn::parse_str("alpha::Target").unwrap();
        let second_member: syn::Path = syn::parse_str("beta::Member").unwrap();
        let second_sort: syn::Path = syn::parse_str("beta::Target").unwrap();
        let first = ReadableMembershipIdentity::new(&first_sort, &first_member);
        let second = ReadableMembershipIdentity::new(&second_sort, &second_member);
        let crossed = ReadableMembershipIdentity::new(&first_sort, &second_member);

        assert_eq!(
            first.item_name,
            "__krs_grammar_subsort(member=relative:alpha.Member;supersort=relative:alpha.Target)"
        );
        assert_ne!(first.item_name, second.item_name);
        assert_ne!(first.item_name, crossed.item_name);
        assert_ne!(first.rust_key, second.rust_key);
        assert_ne!(first.rust_key, crossed.rust_key);
        assert!(
            [first.rust_key, second.rust_key, crossed.rust_key]
                .iter()
                .all(|key| key.bytes().all(|byte| byte.is_ascii_hexdigit()))
        );
    }
}
