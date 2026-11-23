//! `#[k::hook_fn]`: a hooks crate's function as a hook entry.
//!
//! A hooks crate is no semantics crate: the collector never reparses it, and it depends on the
//! `krs-hooks` facade, not on `krs`. So this attribute is no [`AttributeMacro`] variant
//! (`krs_syntax::surface`) and [`expand`] is its only entry.
//!
//! For `#[k::hook_fn] pub fn f(..) -> R` the expansion is:
//! - the function, unchanged;
//! - a braced marker struct `f`, which lives in the type namespace only, so it coexists with the
//!   function and a `use` of the path brings both;
//! - `f::__krs_hook_signature()`, the entry's signature derived from the Rust types, which both
//!   builds read, so the descriptor and the module's manifest cannot disagree;
//! - through `krs_hooks::__private::select!`, which evaluates the `krs_hook_module` cfg inside
//!   krs-hooks (so a hooks crate needs no `check-cfg`): natively, `impl krs_hooks::HookFn for f`,
//!   the descriptor a production's hook slot reads; under `--cfg krs_hook_module`,
//!   `impl krs_hooks::module::HookModuleFn for f`, the entry and evaluator that the wrapper krs
//!   generates over the crate assembles into the module's one provider.
//!
//! The signature is read from the types as written; the krs-hooks crate documentation gives the
//! table. A type rustc resolves to something else than its spelling suggests fails the module
//! build, where the adapter converts the readings into the declared types.
//!
//! [`AttributeMacro`]: krs_syntax::surface::AttributeMacro

use krs_diagnostic::codes;
use proc_macro2::{Span, TokenStream};
use quote::{ToTokens, format_ident, quote};
use syn::ext::IdentExt;
use syn::{
    FnArg, GenericArgument, ItemFn, Path, PathArguments, ReturnType, Type, TypePath, Visibility,
};

use crate::{ExpandError, MacroEnvironment, Result};

/// Expands one `#[k::hook_fn]` invocation: `attributes` are the tokens inside the attribute's
/// delimiters and `item` the annotated item, as rustc passes them.
///
/// # Errors
///
/// Every reason the item is no hook function, each at its span, with the item itself as the
/// stand-in, so the refusal is the only error rustc reports.
pub fn expand(
    env: &dyn MacroEnvironment,
    attributes: TokenStream,
    item: TokenStream,
) -> Result<TokenStream> {
    let function = match syn::parse2::<ItemFn>(item.clone()) {
        Ok(function) => function,
        Err(error) => {
            return Err(refusal(
                error.span(),
                "`#[k::hook_fn]` applies to a `pub fn` of a hooks crate",
            )
            .with_stand_in(item));
        }
    };
    let signature = match HookFunction::read(attributes, &function) {
        Ok(signature) => signature,
        Err(error) => return Err(error.with_stand_in(item)),
    };
    let facade = env.hooks_facade_path()?;
    Ok(signature.emit(&facade, &function, &item))
}

fn refusal(span: Span, message: impl std::fmt::Display) -> ExpandError {
    ExpandError::new(codes::expand::HOOK_FN_SIGNATURE, span, message)
}

fn refusal_at(tokens: impl ToTokens, message: impl std::fmt::Display) -> ExpandError {
    ExpandError::new_spanned(codes::expand::HOOK_FN_SIGNATURE, tokens, message)
}

/// A builtin domain sort a hook value has.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Sort {
    Int,
    Bool,
    Bytes,
    String,
}

/// The kind of a parameter or of the result, as `krs_hooks::Kind` states it.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Model {
    Sort(Sort),
    List(Box<Model>),
}

/// How the result type gives the outcome.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Form {
    /// `-> T`: defined on every argument.
    Defined,
    /// `-> Option<T>`: partial, `None` is `\bottom` in every model.
    Partial,
    /// `-> HookOutcome<T>`: partial, and may carry every chosen class.
    Chosen,
}

/// Where a type stands, which decides whether a borrowed type is accepted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Position {
    Parameter,
    Result,
}

/// A function the attribute accepts: its entry's name, parameter kinds and result.
#[derive(Debug)]
struct HookFunction {
    name: String,
    parameters: Vec<Model>,
    result: Model,
    form: Form,
}

const PARAMETER_TYPES: &str = "a parameter is `BigInt`, `bool`, `Vec<u8>`, `String`, `&BigInt`, `&[u8]`, `&str`, or a `Vec` of them";
const RESULT_TYPES: &str = "a result is `T`, `Option<T>` or `HookOutcome<T>`, for `T` one of `BigInt`, `bool`, `Vec<u8>`, `String`, or a `Vec` of them";

impl HookFunction {
    /// The hook function `function` is, or every reason it is none.
    fn read(attributes: TokenStream, function: &ItemFn) -> Result<Self> {
        let mut errors = Vec::new();
        if !attributes.is_empty() {
            errors.push(refusal_at(
                attributes,
                "`#[k::hook_fn]` takes no arguments: the entry's name is the function's",
            ));
        }
        qualifier_refusals(function, &mut errors);
        let signature = &function.sig;
        let name = signature.ident.unraw().to_string();
        if signature.ident.to_string().starts_with("r#") {
            errors.push(refusal_at(
                &signature.ident,
                "a hook function's name is its entry's name, which a raw identifier cannot be",
            ));
        } else if !name.is_ascii() {
            errors.push(refusal_at(
                &signature.ident,
                "a hook function's name is its entry's name, which is ASCII",
            ));
        }
        let mut parameters = Vec::new();
        for input in &signature.inputs {
            match input {
                FnArg::Receiver(receiver) => errors.push(refusal_at(
                    receiver,
                    "a hook function cannot take `self`: it is a free function of its arguments",
                )),
                FnArg::Typed(typed) => match model(&typed.ty, Position::Parameter) {
                    Ok(model) => parameters.push(model),
                    Err(error) => errors.push(error),
                },
            }
        }
        let result = match &signature.output {
            ReturnType::Default => Err(refusal_at(
                signature,
                format!("a hook function returns its application's value: {RESULT_TYPES}"),
            )),
            ReturnType::Type(_, ty) => result(ty),
        };
        let result = result.map_err(|error| errors.push(error)).ok();
        let mut errors = errors.into_iter();
        if let Some(mut error) = errors.next() {
            for another in errors {
                error.combine(another);
            }
            return Err(error);
        }
        let (result, form) = result.expect("a result without a refusal is read");
        Ok(Self {
            name,
            parameters,
            result,
            form,
        })
    }

    /// The expansion: the function, its marker and the marker's implementations.
    fn emit(&self, facade: &Path, function: &ItemFn, item: &TokenStream) -> TokenStream {
        let marker = &function.sig.ident;
        let vis = &function.vis;
        let cfgs = function
            .attrs
            .iter()
            .filter(|attribute| attribute.path().is_ident("cfg"))
            .collect::<Vec<_>>();
        let name = &self.name;
        let marker_doc = format!(
            "The hook entry of the function `{name}`, which a production's `hook = ..` names."
        );
        let parameters = self.parameters.iter().map(|model| kind(facade, model));
        let result = kind(facade, &self.result);
        let definedness = match self.form {
            Form::Defined => quote!(#facade::Definedness::OnEveryArgument),
            Form::Partial | Form::Chosen => quote!(#facade::Definedness::Partial),
        };
        let chosen_classes = match self.form {
            Form::Defined | Form::Partial => quote!(::std::vec::Vec::new()),
            Form::Chosen => quote!(::std::vec![#facade::ChosenClass::OutsideDomain]),
        };
        let native = quote! {
            impl #facade::HookFn for #marker {
                fn entry() -> #facade::HookEntry {
                    #facade::HookEntry {
                        name: #name,
                        signature: Self::__krs_hook_signature(),
                        package: #facade::HookPackage {
                            name: ::core::env!("CARGO_PKG_NAME"),
                            version: ::core::env!("CARGO_PKG_VERSION"),
                            manifest_dir: ::core::env!("CARGO_MANIFEST_DIR"),
                        },
                        rust_path: ::core::concat!(::core::module_path!(), "::", #name),
                    }
                }
            }
        };
        let module = self.module(facade, marker);
        quote! {
            #item

            #(#cfgs)*
            #[doc = #marker_doc]
            #[allow(non_camel_case_types)]
            #vis struct #marker {
                __krs_private: (),
            }

            #(#cfgs)*
            impl #marker {
                /// The entry's signature, from the function's Rust types.
                #[doc(hidden)]
                #[must_use]
                pub fn __krs_hook_signature() -> #facade::HookSignature {
                    #facade::HookSignature {
                        requirements: ::std::vec::Vec::new(),
                        parameters: ::std::vec![#(#parameters),*],
                        result: #result,
                        definedness: #definedness,
                        chosen_classes: #chosen_classes,
                    }
                }
            }

            #(#cfgs)*
            #facade::__private::select! {
                native { #native }
                module { #module }
            }
        }
    }

    /// `impl HookModuleFn for marker`: the evaluator reads each argument at its parameter's
    /// type, calls the function and gives its result as an outcome.
    fn module(&self, facade: &Path, marker: &syn::Ident) -> TokenStream {
        let name = &self.name;
        let arity = self.parameters.len();
        let readings = format_ident!("__krs_readings");
        let arguments = (0..arity)
            .map(|index| format_ident!("__krs_argument_{index}"))
            .collect::<Vec<_>>();
        let reads = arguments
            .iter()
            .enumerate()
            .map(|(index, argument)| quote!(#facade::module::read(#name, #index, #argument)?));
        let call = quote!(#marker(#(#reads),*));
        let outcome = match self.form {
            Form::Defined => quote!(#facade::module::defined(#call)),
            Form::Partial => quote!(#facade::module::partial(#call)),
            Form::Chosen => quote!(#facade::module::chosen(#name, #arity, #call)),
        };
        let hooks = quote!(#facade::module::k_rust_hooks);
        quote! {
            impl #facade::module::HookModuleFn for #marker {
                const NAME: &'static str = #name;

                fn signature() -> #facade::HookSignature {
                    Self::__krs_hook_signature()
                }

                fn evaluate(
                    #readings: &[#hooks::Reading],
                    _: &mut dyn #hooks::StopPoll,
                ) -> ::core::result::Result<#hooks::Outcome, #hooks::Stopped> {
                    ::core::result::Result::Ok(#facade::module::evaluate(|| {
                        let [#(#arguments),*] = #readings else {
                            return ::core::result::Result::Err(#facade::module::arity(
                                #name,
                                #arity,
                                #readings.len(),
                            ));
                        };
                        ::core::result::Result::Ok(#outcome)
                    }))
                }
            }
        }
    }
}

/// Every refusal of `function`'s visibility and qualifiers: a hook function is a plain `pub fn`
/// without generics.
fn qualifier_refusals(function: &ItemFn, errors: &mut Vec<ExpandError>) {
    let signature = &function.sig;
    match &function.vis {
        Visibility::Public(_) => {}
        Visibility::Inherited => errors.push(refusal_at(
            &function.sig.ident,
            "a hook function must be `pub`: the module built over its crate names it by its path",
        )),
        restricted @ Visibility::Restricted(_) => errors.push(refusal_at(
            restricted,
            "a hook function must be `pub`, not restricted: the module built over its crate names it by its path",
        )),
    }
    if let Some(asyncness) = &signature.asyncness {
        errors.push(refusal_at(
            asyncness,
            "a hook function cannot be `async`: an evaluation is one synchronous call",
        ));
    }
    if let Some(unsafety) = &signature.unsafety {
        errors.push(refusal_at(
            unsafety,
            "a hook function cannot be `unsafe`: the host calls it on any arguments of its signature",
        ));
    }
    if let Some(abi) = &signature.abi {
        errors.push(refusal_at(
            abi,
            "a hook function cannot declare an ABI: the module's exports are the glue's",
        ));
    }
    if !signature.generics.params.is_empty() {
        errors.push(refusal_at(
            &signature.generics,
            "a hook function cannot be generic: its signature is one entry's",
        ));
    }
    if let Some(clause) = &signature.generics.where_clause {
        errors.push(refusal_at(
            clause,
            "a hook function cannot have a `where` clause: its signature is one entry's",
        ));
    }
    if let Some(variadic) = &signature.variadic {
        errors.push(refusal_at(
            variadic,
            "a hook function cannot be variadic: its arity is its entry's",
        ));
    }
}

/// `krs_hooks::Kind` of `model`.
fn kind(facade: &Path, model: &Model) -> TokenStream {
    match model {
        Model::Sort(sort) => {
            let sort = match sort {
                Sort::Int => quote!(Int),
                Sort::Bool => quote!(Bool),
                Sort::Bytes => quote!(Bytes),
                Sort::String => quote!(String),
            };
            quote!(#facade::Kind::Sort(#facade::BuiltinSort::#sort))
        }
        Model::List(element) => {
            let element = kind(facade, element);
            quote!(#facade::Kind::List(::std::boxed::Box::new(#element)))
        }
    }
}

/// The result's kind and form.
fn result(ty: &Type) -> Result<(Model, Form)> {
    let ty = ungrouped(ty);
    if let Type::Path(path) = ty
        && let Some((ident, argument)) = single_argument(path)
    {
        if ident == "Option" {
            return Ok((model(argument, Position::Result)?, Form::Partial));
        }
        if ident == "HookOutcome" {
            return Ok((model(argument, Position::Result)?, Form::Chosen));
        }
    }
    Ok((model(ty, Position::Result)?, Form::Defined))
}

/// The kind of a parameter or result type, read as written.
fn model(ty: &Type, position: Position) -> Result<Model> {
    let ty = ungrouped(ty);
    let unsupported = |hint: &str| {
        let types = match position {
            Position::Parameter => PARAMETER_TYPES,
            Position::Result => RESULT_TYPES,
        };
        refusal_at(
            ty,
            format!("`#[k::hook_fn]` cannot read this type: {types}{hint}"),
        )
    };
    match ty {
        Type::Reference(reference) => {
            if position == Position::Result {
                return Err(unsupported(
                    "; a result is owned, since the host takes the value",
                ));
            }
            if reference.mutability.is_some() {
                return Err(unsupported("; an argument is read, never written"));
            }
            if let Some(lifetime) = &reference.lifetime
                && lifetime.ident != "_"
            {
                return Err(unsupported(
                    "; a named lifetime makes the function generic, so elide it",
                ));
            }
            match ungrouped(&reference.elem) {
                Type::Slice(slice) if is_ident(&slice.elem, "u8") => Ok(Model::Sort(Sort::Bytes)),
                Type::Path(path) if bare(path).is_some_and(|ident| ident == "str") => {
                    Ok(Model::Sort(Sort::String))
                }
                Type::Path(path) if bare(path).is_some_and(|ident| ident == "BigInt") => {
                    Ok(Model::Sort(Sort::Int))
                }
                _ => Err(unsupported("")),
            }
        }
        Type::Path(path) => {
            if let Some(ident) = bare(path) {
                return match ident.to_string().as_str() {
                    "bool" => Ok(Model::Sort(Sort::Bool)),
                    "String" => Ok(Model::Sort(Sort::String)),
                    "BigInt" => Ok(Model::Sort(Sort::Int)),
                    "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32"
                    | "i64" | "i128" | "isize" | "BigUint" => {
                        Err(unsupported("; K's `Int` is unbounded, so it is `BigInt`"))
                    }
                    _ => Err(unsupported("")),
                };
            }
            match single_argument(path) {
                Some((ident, element)) if ident == "Vec" => {
                    if is_ident(element, "u8") {
                        Ok(Model::Sort(Sort::Bytes))
                    } else {
                        Ok(Model::List(Box::new(model(element, position)?)))
                    }
                }
                Some((ident, _)) if ident == "Option" || ident == "HookOutcome" => Err(
                    unsupported(&format!("; `{ident}` is the outermost type of a result")),
                ),
                _ => Err(unsupported("")),
            }
        }
        _ => Err(unsupported("")),
    }
}

/// `ty` without the invisible groups a `macro_rules!` fragment wraps it in.
fn ungrouped(ty: &Type) -> &Type {
    match ty {
        Type::Group(group) => ungrouped(&group.elem),
        Type::Paren(paren) => ungrouped(&paren.elem),
        other => other,
    }
}

/// The last segment's identifier of a path type without generic arguments.
fn bare(path: &TypePath) -> Option<&syn::Ident> {
    if path.qself.is_some() {
        return None;
    }
    let last = path.path.segments.last()?;
    matches!(last.arguments, PathArguments::None).then_some(&last.ident)
}

fn is_ident(ty: &Type, name: &str) -> bool {
    matches!(ungrouped(ty), Type::Path(path) if bare(path).is_some_and(|ident| ident == name))
}

/// The last segment's identifier and its one type argument (`Vec<T>`, `Option<T>`).
fn single_argument(path: &TypePath) -> Option<(&syn::Ident, &Type)> {
    if path.qself.is_some() {
        return None;
    }
    let last = path.path.segments.last()?;
    let PathArguments::AngleBracketed(arguments) = &last.arguments else {
        return None;
    };
    let mut arguments = arguments.args.iter();
    match (arguments.next(), arguments.next()) {
        (Some(GenericArgument::Type(ty)), None) => Some((&last.ident, ty)),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
