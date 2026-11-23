//! `krs_syntax::surface::{AttributeMacro, FunctionMacro}` stay equal to the entry points
//! of this crate, and each entry point only dispatches to its own variant.

use krs_syntax::surface::{AttributeMacro, FunctionMacro};
use quote::ToTokens;

/// `(name, body tokens)` of one entry-point function.
type Entry = (String, String);

/// Every `#[proc_macro_attribute]` and every `#[proc_macro]` function of
/// `krs-macros`, in source order.
fn krs_macros_entries() -> (Vec<Entry>, Vec<Entry>) {
    let file =
        syn::parse_file(include_str!("../src/lib.rs")).expect("krs-macros/src/lib.rs parses");
    let mut attributes = Vec::new();
    let mut functions = Vec::new();
    for item in file.items {
        let syn::Item::Fn(function) = item else {
            continue;
        };
        let entry = (
            function.sig.ident.to_string(),
            function.block.to_token_stream().to_string(),
        );
        // `#[k::hook_fn]` is a hooks crate's attribute, not a KRS declaration: no surface
        // variant, and its own entry (`the_hook_fn_entry_point_dispatches_to_krs_expand`).
        if function.sig.ident == "hook_fn" {
            continue;
        }
        for attribute in &function.attrs {
            if attribute.path().is_ident("proc_macro_attribute") {
                attributes.push(entry.clone());
            } else if attribute.path().is_ident("proc_macro") {
                functions.push(entry.clone());
            }
        }
    }
    (attributes, functions)
}

#[test]
fn entry_enums_equal_the_krs_macros_entry_points() {
    let (attributes, functions) = krs_macros_entries();
    let names = |entries: &[Entry]| {
        entries
            .iter()
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        names(&attributes),
        AttributeMacro::ALL
            .iter()
            .map(|entry| entry.name())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        names(&functions),
        FunctionMacro::ALL
            .iter()
            .map(|entry| entry.name())
            .collect::<Vec<_>>()
    );
}

#[test]
fn every_krs_macros_entry_point_dispatches_to_its_own_variant() {
    let (attributes, functions) = krs_macros_entries();
    for (name, body) in attributes {
        let entry = AttributeMacro::from_name(&name).expect("an attribute entry point");
        assert_eq!(
            body,
            format!("{{ attribute_macro (AttributeMacro :: {entry:?} , attributes , item) }}"),
            "`{name}` must only dispatch to krs-expand"
        );
    }
    for (name, body) in functions {
        let entry = FunctionMacro::from_name(&name).expect("a function-like entry point");
        assert_eq!(
            body,
            format!("{{ function_macro (FunctionMacro :: {entry:?} , input) }}"),
            "`{name}` must only dispatch to krs-expand"
        );
    }
}

#[test]
fn the_hook_fn_entry_point_dispatches_to_krs_expand() {
    let file =
        syn::parse_file(include_str!("../src/lib.rs")).expect("krs-macros/src/lib.rs parses");
    let body = file
        .items
        .iter()
        .find_map(|item| match item {
            syn::Item::Fn(function)
                if function.sig.ident == "hook_fn"
                    && function
                        .attrs
                        .iter()
                        .any(|attribute| attribute.path().is_ident("proc_macro_attribute")) =>
            {
                Some(function.block.to_token_stream().to_string())
            }
            _ => None,
        })
        .expect("krs-macros has a `hook_fn` attribute entry point");
    assert!(
        body.starts_with("{ finish (krs_expand :: hook_fn :: expand (& ProcMacroEnvironment ,"),
        "`hook_fn` must only dispatch to krs-expand: {body}"
    );
}
