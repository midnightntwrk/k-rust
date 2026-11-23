use proc_macro2::TokenStream;

use super::expand;
use crate::environment::FixedEnvironment;

/// The expansion's tokens without whitespace, or the refusals' messages.
fn expansion(item: &str) -> Result<String, Vec<String>> {
    let environment = FixedEnvironment::new("src/lib.rs", "::k");
    let item: TokenStream = item.parse().expect("the item lexes");
    expand(&environment, TokenStream::new(), item)
        .map(|tokens| {
            syn::parse2::<syn::File>(tokens.clone()).expect("the expansion parses as items");
            compact(&tokens.to_string())
        })
        .map_err(|error| {
            error
                .diagnostics()
                .map(|diagnostic| diagnostic.message.clone())
                .collect()
        })
}

fn compact(text: &str) -> String {
    text.split_whitespace().collect()
}

/// Whether the compacted `output` holds `needle`, whitespace aside.
fn holds(output: &str, needle: &str) -> bool {
    output.contains(&compact(needle))
}

fn refusals(item: &str) -> Vec<String> {
    expansion(item).expect_err("the item is refused")
}

#[test]
fn a_hook_function_states_its_signature_once_for_both_builds() {
    let output = expansion(
        "/// Doc.\n#[cfg(feature = \"x\")]\npub fn concat(left: &[u8], right: Vec<u8>, items: Vec<&str>) -> Option<Vec<Vec<num_bigint::BigInt>>> { None }",
    )
    .expect("the function is a hook function");
    // The function is unchanged, and the marker, the signature and the selection carry its cfg.
    assert!(holds(
        &output,
        "pub fn concat(left: &[u8], right: Vec<u8>, items: Vec<&str>)"
    ));
    assert_eq!(
        output.matches(&compact("#[cfg(feature = \"x\")]")).count(),
        4,
        "{output}"
    );
    assert!(holds(&output, "pub struct concat { __krs_private: (), }"));
    for kind in [
        "::k::Kind::Sort(::k::BuiltinSort::Bytes)",
        "::k::Kind::List(::std::boxed::Box::new(::k::Kind::Sort(::k::BuiltinSort::String)))",
        "result: ::k::Kind::List(::std::boxed::Box::new(::k::Kind::List(::std::boxed::Box::new(::k::Kind::Sort(::k::BuiltinSort::Int)))))",
        "definedness: ::k::Definedness::Partial",
        "::k::__private::select! { native {",
    ] {
        assert!(holds(&output, kind), "{kind} in {output}");
    }
    // Natively the descriptor; in a module the evaluator, of the same signature.
    assert!(holds(&output, "impl ::k::HookFn for concat"));
    assert!(holds(
        &output,
        "::core::concat!(::core::module_path!(), \"::\", \"concat\")"
    ));
    assert!(holds(&output, "impl ::k::module::HookModuleFn for concat"));
    assert_eq!(
        output
            .matches(&compact("Self::__krs_hook_signature()"))
            .count(),
        2
    );
    assert!(holds(&output, "::k::module::partial(concat("));
    assert!(holds(
        &output,
        "let [__krs_argument_0, __krs_argument_1, __krs_argument_2] = __krs_readings else"
    ));
}

#[test]
fn the_result_type_gives_the_definedness_and_the_classes() {
    let defined = expansion("pub fn f(x: bool) -> bool { x }").unwrap();
    assert!(holds(
        &defined,
        "definedness: ::k::Definedness::OnEveryArgument"
    ));
    assert!(holds(&defined, "chosen_classes: ::std::vec::Vec::new()"));
    assert!(holds(&defined, "::k::module::defined(f("));
    let chosen = expansion("pub fn f(x: &BigInt) -> k::HookOutcome<BigInt> { todo!() }").unwrap();
    assert!(holds(&chosen, "definedness: ::k::Definedness::Partial"));
    assert!(holds(
        &chosen,
        "chosen_classes: ::std::vec![::k::ChosenClass::OutsideDomain]"
    ));
    assert!(holds(&chosen, "::k::module::chosen(\"f\", 1usize, f("));
}

#[test]
fn what_is_no_hook_function_is_refused_with_each_reason() {
    let refused = refusals("fn f<T>(self, x: u64) -> &[u8] where T: Copy { todo!() }");
    let expected = [
        "a hook function must be `pub`",
        "a hook function cannot be generic",
        "a hook function cannot have a `where` clause",
        "a hook function cannot take `self`",
        "K's `Int` is unbounded, so it is `BigInt`",
        "a result is owned",
    ];
    assert_eq!(refused.len(), expected.len(), "{refused:?}");
    for (message, expected) in refused.iter().zip(expected) {
        assert!(message.contains(expected), "{message} lacks {expected}");
    }
    for (item, expected) in [
        ("pub async fn f() -> bool { true }", "cannot be `async`"),
        ("pub unsafe fn f() -> bool { true }", "cannot be `unsafe`"),
        (
            "pub extern \"C\" fn f() -> bool { true }",
            "cannot declare an ABI",
        ),
        ("pub(crate) fn f() -> bool { true }", "not restricted"),
        ("pub fn f() {}", "returns its application's value"),
        (
            "pub fn f(x: Option<bool>) -> bool { true }",
            "outermost type of a result",
        ),
        (
            "pub fn f(x: &mut Vec<u8>) -> bool { true }",
            "never written",
        ),
        (
            "pub fn f(x: Bytes) -> bool { true }",
            "cannot read this type",
        ),
        (
            "pub fn f() -> Vec<Option<bool>> { vec![] }",
            "outermost type of a result",
        ),
        ("pub fn r#match() -> bool { true }", "raw identifier"),
        ("pub struct S;", "applies to a `pub fn`"),
    ] {
        let refused = refusals(item);
        assert!(
            refused.len() == 1 && refused[0].contains(expected),
            "{item}: {refused:?}"
        );
    }
}

#[test]
fn the_attribute_takes_no_arguments() {
    let environment = FixedEnvironment::new("src/lib.rs", "::k");
    let error = expand(
        &environment,
        "name = \"g\"".parse().unwrap(),
        "pub fn f() -> bool { true }".parse().unwrap(),
    )
    .expect_err("arguments are refused");
    let messages = error
        .diagnostics()
        .map(|diagnostic| diagnostic.message.clone())
        .collect::<Vec<_>>();
    assert!(messages.len() == 1 && messages[0].contains("takes no arguments"));
    // The function stands in, so the refusal is the only error rustc reports.
    assert!(error.stand_in().to_string().contains("pub fn f"));
}
