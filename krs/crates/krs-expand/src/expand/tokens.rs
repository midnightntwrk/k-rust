//! Token helpers shared by every entry point.

use crate::ExpandError;
use krs_diagnostic::codes::expand;
use krs_syntax::TermLiteral;
use proc_macro2::{Group, Span, TokenStream, TokenTree};
use quote::{ToTokens, format_ident, quote};
use syn::ext::IdentExt;
use syn::parse::Parser;
use syn::spanned::Spanned;
use syn::{Attribute, Ident, MacroDelimiter, Meta, Path};

pub(super) fn wire_literal(literal: &TermLiteral) -> krs_ir::DescriptorLiteral {
    match literal {
        TermLiteral::Integer(value) => {
            krs_ir::DescriptorLiteral::Int(value.base10_digits().to_owned())
        }
        TermLiteral::Boolean(value) => krs_ir::DescriptorLiteral::Bool(value.value),
        TermLiteral::String(value) => krs_ir::DescriptorLiteral::String(value.value()),
        TermLiteral::Float(value) => krs_ir::DescriptorLiteral::Float(value.token().to_owned()),
    }
}

/// The Rust type whose `TypeId` identifies a sort written as `Term<path>`:
/// the path itself (a sort alias, builtin, or closed sort), or, for a
/// marker `Term<dyn PSort>`, that whole type, which is the identity of the
/// sort's alias (B2).
pub(super) fn sort_type_tokens(facade: &Path, path: &Path, dynamic: bool) -> TokenStream {
    if dynamic {
        quote!(#facade::Term<dyn #path>)
    } else {
        quote!(#path)
    }
}

pub(super) fn is_bound_ident_path(path: &Path, bindings: &[Ident]) -> bool {
    path.leading_colon.is_none()
        && path.segments.len() == 1
        && path.segments.first().is_some_and(|segment| {
            bindings
                .iter()
                .any(|binding| binding == &segment.ident.to_string())
        })
}

pub(super) fn enum_variant_parts(path: &Path) -> Option<(Path, Ident)> {
    if path.segments.len() < 2 {
        return None;
    }
    let owner_segment = path.segments.iter().nth_back(1)?;
    if !owner_segment
        .ident
        .to_string()
        .chars()
        .next()
        .is_some_and(char::is_uppercase)
    {
        return None;
    }
    let variant = path.segments.last()?.ident.clone();
    let mut owner = path.clone();
    owner.segments.pop();
    if owner.segments.trailing_punct() {
        owner.segments.pop_punct();
    }
    Some((owner, variant))
}

pub(super) fn variant_marker_function(variant: &Ident) -> Ident {
    format_ident!("__krs_variant_type_id_{}", variant)
}

pub(super) fn helper_tokens(attribute: &Attribute, name: &str) -> crate::Result<TokenStream> {
    let Meta::List(list) = &attribute.meta else {
        return Err(ExpandError::new(
            expand::HELPER_PAYLOAD_FORM,
            attribute.span(),
            format!("`{name}` requires a parenthesized payload"),
        ));
    };
    Ok(list.tokens.clone())
}

/// `tokens` with every token, delimiters included, at `span`: a generated
/// expression that stands for an authored one is reported where the author
/// wrote it, whichever of its tokens rustc's diagnostic covers.
pub(super) fn respanned(tokens: impl ToTokens, span: Span) -> TokenStream {
    tokens
        .into_token_stream()
        .into_iter()
        .map(|mut token| {
            if let TokenTree::Group(group) = &token {
                let mut rebuilt = Group::new(group.delimiter(), respanned(group.stream(), span));
                rebuilt.set_span(span);
                token = TokenTree::Group(rebuilt);
            } else {
                token.set_span(span);
            }
            token
        })
        .collect()
}

pub(super) fn spelling(tokens: &impl ToTokens) -> String {
    tokens.to_token_stream().to_string()
}

pub(super) fn call_site_ident(ident: &Ident) -> crate::Result<Ident> {
    syn::parse_str(&ident.to_string()).map_err(ExpandError::from)
}

pub(super) fn is_cfg_attribute(attribute: &Attribute) -> bool {
    attribute
        .path()
        .get_ident()
        .is_some_and(|ident| ident.unraw() == "cfg")
}

pub(super) fn call_site_cfg_attributes(attributes: &[Attribute]) -> crate::Result<Vec<Attribute>> {
    let mut parsed = Vec::new();
    for attribute in attributes
        .iter()
        .filter(|attribute| is_cfg_attribute(attribute))
    {
        match &attribute.meta {
            Meta::List(list)
                if matches!(list.delimiter, MacroDelimiter::Paren(_))
                    && !list.tokens.is_empty() => {}
            _ => {
                return Err(ExpandError::new(
                    expand::CFG_REPRODUCTION,
                    attribute.span(),
                    "`#[cfg(...)]` requires a parenthesized condition",
                ));
            }
        }
        let mut attributes =
            Attribute::parse_outer.parse_str(&attribute.to_token_stream().to_string())?;
        if attributes.len() != 1 {
            return Err(ExpandError::new(
                expand::CFG_REPRODUCTION,
                attribute.span(),
                "KRS could not reproduce this cfg attribute",
            ));
        }
        parsed.push(attributes.remove(0));
    }
    Ok(parsed)
}
