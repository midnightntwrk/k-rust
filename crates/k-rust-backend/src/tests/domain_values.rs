//! The construction routes of domain values: each builds the canonical text of the element it
//! denotes, with the kind its sort's hook gives in the loaded definition, and builds no text that
//! names no element of its sort.

use crate::builtin::Undefinedness;
use indoc::indoc;
use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

use crate::{
    builtin::{
        BuiltinError, BuiltinResult, UnsupportedHookReason, evaluate, evaluate_declared,
        evaluate_in_definition,
    },
    definition::BackendDefinition,
    evaluation::{EvaluationMode, with_evaluation},
    open_point::{NamedReadings, OpenPoint, ParameterReading, ReadingMode, ReadingScope},
    term::{Sort, Term, TermKind},
};

/// String-to-token functions at a sort hooked `INT.Int` under its own name, at machine-integer
/// sorts, at a token sort, at a renamed `BYTES.Bytes` sort and at a sort named `SortMInt`
/// without the hook, each `total` and partial; and builtin hooks declared at sorts whose hook
/// differs from the builtin's.
const DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
        hooked-sort SortMyInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        hooked-sort SortMyFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
        hooked-sort SortMyBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
        hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
        sort Sort8{} []
        sort Sort33554432{} []
        sort SortId{} [hasDomainValues{}()]
        sort SortText{} [hasDomainValues{}()]
        hooked-symbol LblString2MyInt{}(SortString{}) : SortMyInt{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2MyIntPartial{}(SortString{}) : SortMyInt{}
            [function{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2Word{}(SortString{}) : SortMInt{Sort8{}}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2Wide{}(SortString{}) : SortMInt{Sort33554432{}}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2WidePartial{}(SortString{}) : SortMInt{Sort33554432{}}
            [function{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2Id{}(SortString{}) : SortId{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2MyBytes{}(SortString{}) : SortMyBytes{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol LblInt2MyFloat{}(SortInt{}, SortInt{}, SortInt{}) : SortMyFloat{}
            [function{}(), total{}(), hook{}("FLOAT.int2float")]
        hooked-symbol LblconcatText{}(SortString{}, SortString{}) : SortText{}
            [function{}(), total{}(), hook{}("STRING.concat")]
    endmodule []
"#};

/// A sort named `SortMInt` declared without the `MINT.MInt` hook: a token sort.
const UNHOOKED_MINT_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        sort SortMInt{S} [hasDomainValues{}()]
        sort Sort8{} []
        hooked-symbol LblString2W{}(SortString{}) : SortMInt{Sort8{}}
            [function{}(), total{}(), hook{}("STRING.string2token")]
    endmodule []
"#};

/// K's `KVar` (`substitution.md`): a sort hooked `KVAR.KVar` with `String2KVar`, `total` as
/// `KVAR-COMMON` declares it, and a partial twin.
const KVAR_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
        hooked-symbol LblString2KVar{}(SortString{}) : SortKVar{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2KVarPartial{}(SortString{}) : SortKVar{}
            [function{}(), hook{}("STRING.string2token")]
    endmodule []
"#};

fn load(source: &str) -> BackendDefinition {
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn term(definition: &BackendDefinition, pattern: &str) -> Term {
    definition
        .internalize_term(&parse_pattern(pattern).expect("pattern should parse"), &[])
        .unwrap_or_else(|error| panic!("{pattern}: {error}"))
}

/// The hook evaluation of the application `pattern` in `definition`.
fn evaluated(definition: &BackendDefinition, pattern: &str) -> BuiltinResult {
    evaluate_in_definition(&term(definition, pattern), definition)
        .expect("evaluation should not stop")
        .unwrap_or_else(|error| panic!("{pattern}: {error:?}"))
}

/// That `pattern`'s application, a `String2Token` of a text that names no element of its sort, is
/// at the open point string-to-token-no-element (kk:t529-string2token-hooked-sort): outside a
/// run's reading scope, in `Proof` and in an execution alike, it is left unevaluated naming the
/// point, taking no reading, defined exactly where its symbol is declared `total` (`defined`).
/// (Moved: a partial declaration was class `outside-domain` here, whose `\bottom` an execution
/// took.)
fn assert_at_string_to_token_point(definition: &BackendDefinition, pattern: &str, defined: bool) {
    for result in [
        evaluated(definition, pattern),
        with_evaluation(EvaluationMode::Execution, || evaluated(definition, pattern)),
    ] {
        assert!(
            matches!(
                &result,
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    defined: was,
                    point: Some(point),
                    ..
                }) if *was == defined && *point == OpenPoint::STRING_TO_TOKEN_NO_ELEMENT
            ),
            "{pattern}: {result:?}"
        );
    }
}

fn string_to(symbol: &str, text: &str) -> String {
    format!(r#"{symbol}{{}}(\dv{{SortString{{}}}}("{text}"))"#)
}

fn value_text(result: &BuiltinResult) -> String {
    let BuiltinResult::Value(value) = result else {
        panic!("not a value: {result:?}");
    };
    let TermKind::DomainValue { value, .. } = value.kind() else {
        panic!("not a domain value: {value:?}");
    };
    value.as_utf8().unwrap().to_owned()
}

/// `STRING.string2token` reads its text by the kind its result sort's hook gives: `"07"` at a
/// sort hooked `INT.Int` is the integer 7, `"-1p8"` at `MInt{8}` is the residue `255p8`, and a
/// token sort keeps the text.
#[test]
fn string_to_token_reads_its_text_by_the_hook_of_its_result_sort() {
    let definition = load(DEFINITION);
    let my_int = evaluated(&definition, &string_to("LblString2MyInt", "07"));
    assert_eq!(
        my_int,
        BuiltinResult::Value(term(&definition, r#"\dv{SortMyInt{}}("7")"#))
    );
    assert_eq!(value_text(&my_int), "7");
    assert_eq!(
        value_text(&evaluated(
            &definition,
            &string_to("LblString2Word", "-1p8")
        )),
        "255p8"
    );
    for text in ["x", "_42", "07"] {
        assert_eq!(
            value_text(&evaluated(&definition, &string_to("LblString2Id", text))),
            text
        );
    }
}

/// A text that names no element of the result sort has no value the definition names: it is the
/// open point string-to-token-no-element, where a `total` declaration's application is defined
/// and a partial one's of unknown definedness.
#[test]
fn string_to_token_of_a_text_that_names_no_element_has_no_value() {
    let definition = load(DEFINITION);
    for (symbol, text) in [
        ("LblString2MyInt", "abc"),
        ("LblString2Word", "1p16"),
        ("LblString2Word", "abc"),
        ("LblString2MyBytes", "\\u0101"),
    ] {
        assert_at_string_to_token_point(&definition, &string_to(symbol, text), true);
    }
    assert_at_string_to_token_point(
        &definition,
        &string_to("LblString2MyIntPartial", "abc"),
        false,
    );
}

/// string-to-token-no-element (kk:t529-string2token-hooked-sort, default `unnamed-element`):
/// `String2MyInt("abc")` at a sort hooked `INT.Int`, declared `total`, is one integer no
/// sentence names. A default-mode execution takes the default, records it, and leaves the
/// application unevaluated as defined; a strict one stops at the application, taking no
/// reading, unless granted the default, when it reads as the default-mode run. A partial declaration's application is at the point too, and under the default it
/// is left unevaluated with its definedness unknown: the reading rests on `total`. `"07"` names
/// the integer 7 and reads no point in either mode.
#[test]
fn string_to_token_of_no_element_takes_unnamed_element_or_stops_strict() {
    let definition = load(DEFINITION);
    let point = OpenPoint::STRING_TO_TOKEN_NO_ELEMENT;
    let in_mode = |mode: ReadingMode, pattern: &str| {
        let scope = ReadingScope::enter(mode);
        let result = with_evaluation(EvaluationMode::Execution, || {
            evaluate_in_definition(&term(&definition, pattern), &definition)
                .expect("evaluation should not stop")
        });
        (result, scope.readings())
    };
    for (symbol, defined) in [("LblString2MyInt", true), ("LblString2MyIntPartial", false)] {
        let pattern = string_to(symbol, "abc");
        let (default, readings) = in_mode(ReadingMode::Default, &pattern);
        assert!(
            matches!(
                &default,
                Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    defined: was,
                    point: Some(at),
                    ..
                })) if *was == defined && *at == point
            ),
            "{pattern}: default: {default:?}"
        );
        assert_eq!(
            readings,
            vec![ParameterReading::of(point, "unnamed-element")],
            "{pattern}: default"
        );
        let (strict, readings) = in_mode(ReadingMode::Strict, &pattern);
        let application = term(&definition, &pattern);
        assert!(
            matches!(
                &strict,
                Err(BuiltinError::OpenPoint { points: at, term }) if *at == point && *term == application
            ),
            "{pattern}: strict: {strict:?}"
        );
        assert!(readings.is_empty(), "{pattern}: strict: {readings:?}");
        // A strict run granted the default takes it there and goes on, as a default-mode run.
        let granted = {
            let named =
                NamedReadings::from_ids(&["kk:t529-string2token-hooked-sort#unnamed-element"])
                    .expect("the default is a reading krust's code takes");
            let scope = ReadingScope::enter_named(ReadingMode::Strict, named);
            let result = with_evaluation(EvaluationMode::Execution, || {
                evaluate_in_definition(&term(&definition, &pattern), &definition)
                    .expect("evaluation should not stop")
            });
            (result, scope.readings())
        };
        assert_eq!(
            granted,
            (
                default,
                vec![ParameterReading::of(point, "unnamed-element")]
            ),
            "{pattern}: granted"
        );
    }
    let seven = term(&definition, r#"\dv{SortMyInt{}}("7")"#);
    for mode in [ReadingMode::Default, ReadingMode::Strict] {
        let (result, readings) = in_mode(mode, &string_to("LblString2MyInt", "07"));
        assert_eq!(result, Ok(BuiltinResult::Value(seven.clone())), "{mode:?}");
        assert!(readings.is_empty(), "{mode:?}: {readings:?}");
    }
}

/// KVar is a sort of identifiers (kk:t742-kvar-sort (2)-(3)): its elements are the texts of
/// `r"[A-Za-z\\_][A-Za-z0-9\\_]*"`, and it has no other. So `String2KVar` of an identifier is the
/// KVar of that text in every mode, reading nothing (`"x1"`, `"_"`, and `"_3"`, which
/// `freshKVar(3)` gives by its rule `String2KVar("_" +String Int2String(3))`), while a text that
/// is no identifier names no KVar: `"1x"`, `""`, `"x-y"`, `"é"` and `"_-1"`, which `freshKVar(-1)`
/// gives. There it is string-to-token-no-element (kk:t529-string2token-hooked-sort), as at Int: a
/// default-mode run takes `unnamed-element` and records it, leaving the `total` declaration's
/// application defined and the partial one's of unknown definedness; a strict run stops at the
/// application, taking no reading; a strict run granted the default reads as the default-mode
/// run. (Moved: krust took each such text as the KVar token of that text, reading nothing.)
#[test]
fn string_to_kvar_of_a_text_that_is_no_identifier_is_string_to_token_no_element() {
    let definition = load(KVAR_DEFINITION);
    let point = OpenPoint::STRING_TO_TOKEN_NO_ELEMENT;
    let in_scope = |scope: ReadingScope, pattern: &str| {
        let result = with_evaluation(EvaluationMode::Execution, || {
            evaluate_in_definition(&term(&definition, pattern), &definition)
                .expect("evaluation should not stop")
        });
        (result, scope.readings())
    };
    for text in ["x1", "_", "_3", "X_y9"] {
        let named = term(&definition, &format!(r#"\dv{{SortKVar{{}}}}("{text}")"#));
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings) = in_scope(
                ReadingScope::enter(mode),
                &string_to("LblString2KVar", text),
            );
            assert_eq!(
                result,
                Ok(BuiltinResult::Value(named.clone())),
                "{text}: {mode:?}"
            );
            assert!(readings.is_empty(), "{text}: {mode:?}: {readings:?}");
        }
    }
    for text in ["1x", "", "x-y", "\\u00e9", "_-1"] {
        for (symbol, defined) in [("LblString2KVar", true), ("LblString2KVarPartial", false)] {
            let pattern = string_to(symbol, text);
            assert_at_string_to_token_point(&definition, &pattern, defined);
            let (default, readings) = in_scope(ReadingScope::enter(ReadingMode::Default), &pattern);
            assert!(
                matches!(
                    &default,
                    Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined: was,
                        point: Some(at),
                        ..
                    })) if *was == defined && *at == point
                ),
                "{pattern}: default: {default:?}"
            );
            assert_eq!(
                readings,
                vec![ParameterReading::of(point, "unnamed-element")],
                "{pattern}: default"
            );
            let (strict, readings) = in_scope(ReadingScope::enter(ReadingMode::Strict), &pattern);
            let application = term(&definition, &pattern);
            assert!(
                matches!(
                    &strict,
                    Err(BuiltinError::OpenPoint { points: at, term }) if *at == point && *term == application
                ),
                "{pattern}: strict: {strict:?}"
            );
            assert!(readings.is_empty(), "{pattern}: strict: {readings:?}");
            let named =
                NamedReadings::from_ids(&["kk:t529-string2token-hooked-sort#unnamed-element"])
                    .expect("the default is a reading krust's code takes");
            let granted = in_scope(
                ReadingScope::enter_named(ReadingMode::Strict, named),
                &pattern,
            );
            assert_eq!(
                granted,
                (
                    default,
                    vec![ParameterReading::of(point, "unnamed-element")]
                ),
                "{pattern}: granted"
            );
        }
    }
}

/// A text beyond a bound of k-rust names an element that k-rust declines to compute: it is the
/// resource refusal whatever the declaration's totality, never undefined.
#[test]
fn string_to_token_beyond_a_bound_is_too_large_whatever_its_totality() {
    let definition = load(DEFINITION);
    for symbol in ["LblString2Wide", "LblString2WidePartial"] {
        let result = evaluated(&definition, &string_to(symbol, "-1p33554432"));
        assert!(
            matches!(
                result,
                BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { .. })
            ),
            "{symbol}: {result:?}"
        );
    }
}

/// Without a definition the result sort has no kind, so no token is built.
#[test]
fn string_to_token_without_a_definition_is_not_applicable() {
    let definition = load(DEFINITION);
    let application = term(&definition, &string_to("LblString2Id", "x"));
    assert_eq!(
        evaluate(&application).unwrap().unwrap(),
        BuiltinResult::NotApplicable
    );
}

/// A sort named `SortMInt{S}` without the `MINT.MInt` hook is a hookless sort with a sort
/// argument, outside kk:t440-hookless-token-dv's scope: the written text says nothing of what its
/// domain values denote, so no route builds one. The literal `256p8` is refused where it is
/// internalized, and `String2W("256p8")` builds no value at run time. Contrast: at a hookless
/// sort without sort arguments both routes build one term of that text.
#[test]
fn an_unhooked_sort_named_sort_mint_builds_no_value_on_any_route() {
    let definition = load(UNHOOKED_MINT_DEFINITION);
    assert!(matches!(
        definition.internalize_term(
            &parse_pattern(r#"\dv{SortMInt{Sort8{}}}("256p8")"#).unwrap(),
            &[]
        ),
        Err(crate::definition::DefinitionError::HooklessParametricDomainValue { .. })
    ));
    assert_eq!(
        evaluated(&definition, &string_to("LblString2W", "256p8")),
        BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented)
    );

    let unparameterized = load(UNHOOKED_UNPARAMETERIZED_DEFINITION);
    let loaded = term(&unparameterized, r#"\dv{SortW{}}("256p8")"#);
    let BuiltinResult::Value(built) =
        evaluated(&unparameterized, &string_to("LblString2W", "256p8"))
    else {
        panic!("String2W(\"256p8\") is not a value at a hookless sort without sort arguments");
    };
    assert_eq!(built, loaded);
    assert_eq!(value_text(&BuiltinResult::Value(built)), "256p8");
}

/// The contrast of [`UNHOOKED_MINT_DEFINITION`]: a hookless sort without sort arguments.
const UNHOOKED_UNPARAMETERIZED_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        sort SortW{} [hasDomainValues{}()]
        hooked-symbol LblString2W{}(SortString{}) : SortW{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
    endmodule []
"#};

/// A sort hooked `BYTES.Bytes` under another name holds its payload in the encoding of its KORE
/// name, UTF-8 code points, on every route: a loaded literal and a `string2token` value with a
/// byte above `0x7F` are one term. A code point above U+00FF names no byte and is refused at
/// load.
#[test]
fn a_renamed_bytes_sort_has_one_payload_per_value_on_every_route() {
    let definition = load(DEFINITION);
    let loaded = term(&definition, r#"\dv{SortMyBytes{}}("\xe9")"#);
    let BuiltinResult::Value(built) =
        evaluated(&definition, &string_to("LblString2MyBytes", "\\xe9"))
    else {
        panic!("String2MyBytes(\"\\xe9\") is not a value");
    };
    assert_eq!(built, loaded);
    let refused = definition
        .internalize_term(
            &parse_pattern(r#"\dv{SortMyBytes{}}("\u0101")"#).unwrap(),
            &[],
        )
        .expect_err("a code point above U+00FF names no byte");
    assert!(
        refused.to_string().starts_with("Invalid domain value"),
        "{refused}"
    );
}

/// A builtin hook's value is a value of its builtin's domain: declared at a sort whose hook gives
/// another kind (a token sort for `STRING`'s results), the application is not evaluated. The
/// contrast: at a sort hooked `FLOAT.Float` under another name, the sort is the Float domain
/// (kk:t405-hook-attribute D), so the value is an element of it and stands there, at the
/// declared sort (kk:t207-hook-result-sort (1)).
#[test]
fn a_builtin_value_at_a_sort_of_another_kind_is_not_applicable() {
    let definition = load(DEFINITION);
    assert_eq!(
        evaluated(
            &definition,
            r#"LblconcatText{}(\dv{SortString{}}("a"), \dv{SortString{}}("b"))"#
        ),
        BuiltinResult::NotApplicable
    );
    let BuiltinResult::Value(value) = evaluated(
        &definition,
        r#"LblInt2MyFloat{}(\dv{SortInt{}}("3"), \dv{SortInt{}}("53"), \dv{SortInt{}}("11"))"#,
    ) else {
        panic!("Int2MyFloat(3, 53, 11) is not a value");
    };
    assert_eq!(
        value,
        term(
            &definition,
            r#"\dv{SortMyFloat{}}("3.0000000000000000e+00p53x11")"#
        )
    );
}

/// Internalization and the library constructor read a text by the hook of its sort: `+07` at a
/// sort hooked `INT.Int` is `7` on both, and a text that names no element, or a sort without
/// domain values, is refused by both.
#[test]
fn internalization_and_the_library_constructor_read_a_text_by_the_hook_of_its_sort() {
    let definition = load(DEFINITION);
    let loaded = term(&definition, r#"\dv{SortMyInt{}}("+07")"#);
    assert_eq!(value_text(&BuiltinResult::Value(loaded.clone())), "7");
    let my_int = Sort::simple("SortMyInt");
    assert_eq!(definition.domain_value(my_int, "+07"), Ok(loaded));
    assert_eq!(
        definition
            .domain_value(my_int, "-1p8")
            .map(|term| value_text(&BuiltinResult::Value(term)))
            .map_err(|error| error.to_string()),
        Err(r#"Invalid domain value "-1p8" for sort SortMyInt{}"#.to_owned())
    );
    let word = Sort::application("SortMInt", vec![Sort::simple("Sort8")]);
    assert_eq!(
        definition
            .domain_value(word, "-1p8")
            .map(|term| value_text(&BuiltinResult::Value(term))),
        Ok("255p8".to_owned())
    );
    assert!(
        definition.domain_value(Sort::simple("Sort8"), "1").is_err(),
        "Sort8 has no domain values"
    );
}

/// A builtin hook's value at its builtin's sort is built in that builtin's canonical text: the
/// sum of two integers is the term the literal `03` loads as.
#[test]
fn an_integer_hook_result_is_the_canonical_integer() {
    let definition = load(indoc! {r#"
        []
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-symbol LblplusInt{}(SortInt{}, SortInt{}) : SortInt{}
                [function{}(), total{}(), hook{}("INT.add")]
        endmodule []
    "#});
    assert_eq!(
        evaluated(
            &definition,
            r#"LblplusInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))"#
        ),
        BuiltinResult::Value(term(&definition, r#"\dv{SortInt{}}("03")"#))
    );
}

/// Renaming a bound `KVar` token builds the fresh token at the token's own sort with the kind the
/// definition gives it: the renamed binder is the token the definition loads with that text. The
/// name is k-rust's choice (class `fresh-name`), which only an execution takes; outside one the
/// substitution is withheld as a defined value.
#[test]
fn a_renamed_kvar_token_is_a_token_of_its_own_sort() {
    let definition = load(indoc! {r#"
        []
        module MAIN
            hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
            sort SortExp{} []
            symbol inj{From, To}(From) : To [sortInjection{}()]
            symbol lambda{}(SortKVar{}, SortExp{}) : SortExp{} [constructor{}(), binder{}()]
            hooked-symbol substOne{}(SortExp{}, SortExp{}, SortKVar{}) : SortExp{}
                [function{}(), total{}(), hook{}("SUBSTITUTION.substOne")]
            axiom{R}
                \exists{R}(
                    Val:SortExp{},
                    \equals{SortExp{}, R}(
                        Val:SortExp{},
                        inj{SortKVar{}, SortExp{}}(From:SortKVar{})
                    )
                )
                [subsort{SortKVar{}, SortExp{}}()]
        endmodule []
    "#});
    let variable =
        |name: &str| format!(r#"inj{{SortKVar{{}}, SortExp{{}}}}(\dv{{SortKVar{{}}}}("{name}"))"#);
    let application = format!(
        r#"substOne{{}}(lambda{{}}(\dv{{SortKVar{{}}}}("y"), {}), {}, \dv{{SortKVar{{}}}}("x"))"#,
        variable("x"),
        variable("y"),
    );
    let expected = format!(
        r#"lambda{{}}(\dv{{SortKVar{{}}}}("y0"), {})"#,
        variable("y")
    );
    // The value is `variable-last`'s of substitution-variable-position
    // (kk:t476-substitution-capture-aware), which a default-mode run takes: `x` is free in the
    // body.
    {
        let _run = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        assert_eq!(
            with_evaluation(EvaluationMode::Execution, || evaluated(
                &definition,
                &application
            )),
            BuiltinResult::Value(term(&definition, &expected))
        );
    }
    assert!(matches!(
        evaluated(&definition, &application),
        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { defined: true, .. })
    ));
}

/// At a sort named `SortBytes` whose payload is one byte per code point, a code point above
/// U+00FF names no byte of the `Bytes` kind, so a partial `String2Token` there is at the open
/// point string-to-token-no-element (of unknown definedness: moved, it was an `outside-domain`
/// `\bottom` in an execution); at
/// such a sort declared without the hook, a token sort, the text names a token that the payload
/// encoding cannot hold, and the application is not decided, never undefined.
#[test]
fn a_code_point_beyond_a_byte_at_sort_bytes_is_undefined_only_for_the_bytes_kind() {
    let source = |declaration: &str| {
        format!(
            r#"[]
            module MAIN
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                {declaration}
                hooked-symbol LblString2Bytes{{}}(SortString{{}}) : SortBytes{{}}
                    [function{{}}(), hook{{}}("STRING.string2token")]
            endmodule []"#
        )
    };
    let application = string_to("LblString2Bytes", "\\u0101");
    assert_at_string_to_token_point(
        &load(&source(
            r#"hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]"#,
        )),
        &application,
        false,
    );
    assert_eq!(
        evaluated(
            &load(&source("sort SortBytes{} [hasDomainValues{}()]")),
            &application
        ),
        BuiltinResult::NotApplicable
    );
}

/// A `\dv` of `SortBytes` holding a code point above U+00FF is KORE, read wide
/// (`KoreString::wide`); at the sort hooked `BYTES.Bytes` it names no byte array, so it is
/// refused at load as an invalid domain value (kk:t405-hook-attribute reason (12), "The \dv"),
/// as a text that is no literal is at Int. A payload of code points each at most U+00FF still
/// loads as its bytes; at a `SortBytes` declared without the hook the wide text is a token.
#[test]
fn a_bytes_domain_value_above_a_byte_is_refused_only_by_the_bytes_kind() {
    let source = |declaration: &str| format!("[]\nmodule MAIN\n    {declaration}\nendmodule []");
    let hooked = load(&source(
        r#"hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]"#,
    ));
    for text in [r#""ā""#, r#""a\U0001f600""#] {
        let error = load_error(&hooked, &format!(r"\dv{{SortBytes{{}}}}({text})"));
        assert!(error.starts_with("Invalid domain value"), "{text}: {error}");
    }
    let loaded = term(&hooked, r#"\dv{SortBytes{}}("a\xe9ÿ")"#);
    assert_eq!(loaded, Term::bytes(vec![b'a', 0xe9, 0xff]));

    let unhooked = load(&source("sort SortBytes{} [hasDomainValues{}()]"));
    let token = term(&unhooked, r#"\dv{SortBytes{}}("ā")"#);
    let TermKind::DomainValue { value, .. } = token.kind() else {
        panic!("{token:?} is no domain value");
    };
    assert!(value.is_wide());
}

/// A machine-integer result sort whose width argument is a sort variable has a width that is
/// not known yet, so `String2Token` there is not decided; a closed sort hooked `MINT.MInt` that
/// names no width has no literal, so a partial declaration there is at the open point
/// string-to-token-no-element, of unknown definedness in every mode (moved: it was an
/// `outside-domain` `\bottom` in an execution).
#[test]
fn string_to_token_at_a_machine_integer_sort_of_unknown_width_is_not_decided() {
    let definition = load(indoc! {r#"
        []
        module MAIN
            hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            hooked-sort SortMInt{S} [hook{}("MINT.MInt"), hasDomainValues{}()]
            sort SortFoo{} []
            hooked-symbol LblString2W{S}(SortString{}) : SortMInt{S}
                [function{}(), hook{}("STRING.string2token")]
        endmodule []
    "#});
    let application = |width: Sort| {
        Term::application(
            definition.symbols()["LblString2W"].clone(),
            vec![width],
            vec![Term::string("1p8")],
        )
    };
    let outcome = |term: &Term| {
        evaluate_in_definition(term, &definition)
            .expect("evaluation should not stop")
            .expect("evaluation should not fail")
    };
    assert_eq!(
        outcome(&application(Sort::variable("S"))),
        BuiltinResult::NotApplicable
    );
    for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
        let result = with_evaluation(mode, || outcome(&application(Sort::simple("SortFoo"))));
        assert!(
            matches!(
                &result,
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    defined: false,
                    point: Some(point),
                    ..
                }) if *point == OpenPoint::STRING_TO_TOKEN_NO_ELEMENT
            ),
            "{mode:?}: {result:?}"
        );
    }
}

/// A KORE string pattern is a value of `SortString`, built with the kind the definition gives
/// that sort as a `\dv` of it is: at a `SortString` hooked `STRING.String` `"07"` is the string
/// `07`, and at one with no hook it is a text of a sort with no hook, marked as such. A
/// `SortString` hooked `INT.Int` gives the pattern no third kind: the load refuses the
/// definition (`DefinitionError::BuiltinNameWithOtherHook`), since the string readers would take
/// its values for strings by the sort's name.
#[test]
fn a_string_pattern_is_built_with_the_kind_of_sort_string() {
    let declared = |declaration: &str| {
        let source = format!("[] module MAIN {declaration} endmodule []");
        BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN")
    };
    for hooked in [true, false] {
        let definition = declared(if hooked {
            r#"hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]"#
        } else {
            "sort SortString{} [hasDomainValues{}()]"
        })
        .expect("definition should internalize");
        let pattern = term(&definition, r#""07""#);
        assert_eq!(value_text(&BuiltinResult::Value(pattern.clone())), "07");
        assert_eq!(
            pattern.holds_hookless_literal(),
            !hooked,
            "hooked: {hooked}"
        );
    }
    assert_eq!(
        declared(r#"hooked-sort SortString{} [hook{}("INT.Int"), hasDomainValues{}()]"#)
            .expect_err("SortString hooked INT.Int is refused"),
        crate::definition::DefinitionError::BuiltinNameWithOtherHook {
            sort: "SortString".to_owned(),
            hook: "INT.Int".to_owned(),
        }
    );
}

/// A definition whose `SortFloat` and a user sort `SortMyFloat` are hooked `FLOAT.Float`, with
/// `String2Token` functions into both (`total` and partial) and the Float addition, also declared
/// with its result at a token sort `SortFloatTok`.
const FLOAT_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
        hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
        hooked-sort SortMyFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
        sort SortFloatTok{} [hasDomainValues{}()]
        hooked-symbol LblString2Float{}(SortString{}) : SortFloat{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2FloatPartial{}(SortString{}) : SortFloat{}
            [function{}(), hook{}("STRING.string2token")]
        hooked-symbol LblString2MyFloat{}(SortString{}) : SortMyFloat{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol Lbl'Unds'plusFloat'Unds'{}(SortFloat{}, SortFloat{}) : SortFloat{}
            [function{}(), total{}(), hook{}("FLOAT.add")]
        hooked-symbol Lbl'Unds'plusFloatTok'Unds'{}(SortFloat{}, SortFloat{}) : SortFloatTok{}
            [function{}(), total{}(), hook{}("FLOAT.add")]
        hooked-symbol Lbl'UndsEqlsEqls'Float'Unds'{}(SortFloat{}, SortFloat{}) : SortBool{}
            [function{}(), total{}(), hook{}("FLOAT.eq")]
    endmodule []
"#};

/// The same declarations with `SortFloat` declared without its hook: a token sort.
const UNHOOKED_FLOAT_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
        sort SortFloat{} [hasDomainValues{}()]
        hooked-symbol LblString2Float{}(SortString{}) : SortFloat{}
            [function{}(), total{}(), hook{}("STRING.string2token")]
        hooked-symbol Lbl'Unds'plusFloat'Unds'{}(SortFloat{}, SortFloat{}) : SortFloat{}
            [function{}(), total{}(), hook{}("FLOAT.add")]
        hooked-symbol Lbl'UndsEqlsEqls'Float'Unds'{}(SortFloat{}, SortFloat{}) : SortBool{}
            [function{}(), total{}(), hook{}("FLOAT.eq")]
    endmodule []
"#};

fn float_text(definition: &BackendDefinition, sort: &str, text: &str) -> String {
    value_text(&BuiltinResult::Value(term(
        definition,
        &format!(r#"\dv{{{sort}{{}}}}("{text}")"#),
    )))
}

/// Internalization reads a Float literal by the hook of its sort, at `SortFloat` and at a user
/// sort hooked `FLOAT.Float`: every spelling of one value is the canonical text of that value,
/// in binary64 and in a format the hooks do not compute, and so is the library constructor's.
#[test]
fn float_literals_load_as_the_canonical_text_of_their_value() {
    let definition = load(FLOAT_DEFINITION);
    for sort in ["SortFloat", "SortMyFloat"] {
        for text in [
            "2.0",
            "0.2e1",
            "2.0d",
            "2.0p53x11",
            "2.0p053x011",
            "2.00000000000000001",
        ] {
            assert_eq!(
                float_text(&definition, sort, text),
                "2.0000000000000000e+00p53x11",
                "{sort} {text}"
            );
        }
        for text in ["1.0p11x5", "1.0001p11x5"] {
            assert_eq!(
                float_text(&definition, sort, text),
                "1e0p11x5",
                "{sort} {text}"
            );
        }
        assert_eq!(float_text(&definition, sort, "NaNd"), "NaNp53x11");
        assert_ne!(
            float_text(&definition, sort, "0.0"),
            float_text(&definition, sort, "-0.0")
        );
        assert_ne!(
            float_text(&definition, sort, "0.5"),
            float_text(&definition, sort, "0.5f")
        );
    }
    assert_eq!(
        term(&definition, r#"\dv{SortFloat{}}("1.00")"#),
        term(&definition, r#"\dv{SortFloat{}}("1.0")"#)
    );
    assert_eq!(
        definition.domain_value(Sort::simple("SortFloat"), "0.2e1"),
        Ok(term(&definition, r#"\dv{SortFloat{}}("2.0")"#))
    );
}

/// A sort named `SortFloat` declared without the `FLOAT.Float` hook is a token sort: its texts
/// `1.0` and `1.00` are two values, loaded as written.
#[test]
fn an_unhooked_sort_named_sort_float_keeps_its_tokens_text() {
    let definition = load(UNHOOKED_FLOAT_DEFINITION);
    assert_eq!(float_text(&definition, "SortFloat", "1.00"), "1.00");
    assert_ne!(
        term(&definition, r#"\dv{SortFloat{}}("1.00")"#),
        term(&definition, r#"\dv{SortFloat{}}("1.0")"#)
    );
}

fn load_error(definition: &BackendDefinition, pattern: &str) -> String {
    definition
        .internalize_term(&parse_pattern(pattern).unwrap(), &[])
        .map(|term| format!("loaded {term:?}"))
        .unwrap_or_else(|error| error.to_string())
}

/// A Float text that names no element (outside FLOAT-SYNTAX, or a format field of 0) is an
/// invalid domain value; one that names a value k-rust does not build (a format field of 1, a
/// canonical text beyond the bound) is the resource refusal.
#[test]
fn float_literals_that_name_no_element_or_exceed_a_bound_are_refused_at_load() {
    let definition = load(FLOAT_DEFINITION);
    for text in ["inf", "1.0p0x11", "-.5"] {
        let error = load_error(&definition, &format!(r#"\dv{{SortFloat{{}}}}("{text}")"#));
        assert!(error.starts_with("Invalid domain value"), "{text}: {error}");
    }
    for text in [
        "1.0p1x8",
        "1.0p8x1",
        "0.1p99999999999x8",
        "1e-1000000p53x32",
    ] {
        let error = load_error(&definition, &format!(r#"\dv{{SortMyFloat{{}}}}("{text}")"#));
        assert!(
            error.starts_with("Domain value") && error.contains("resource bound"),
            "{text}: {error}"
        );
    }
}

/// `STRING.string2token` into a sort hooked `FLOAT.Float` builds the canonical text of the value
/// its text names, the term the literal loads as.
#[test]
fn string_to_float_builds_the_canonical_text_of_its_value() {
    let definition = load(FLOAT_DEFINITION);
    assert_eq!(
        evaluated(&definition, &string_to("LblString2Float", "0.2e1")),
        BuiltinResult::Value(term(&definition, r#"\dv{SortFloat{}}("2.0")"#))
    );
    assert_eq!(
        value_text(&evaluated(
            &definition,
            &string_to("LblString2MyFloat", "1.0001p11x5")
        )),
        "1e0p11x5"
    );
}

/// A text that names no Float has no value the definition names (the open point
/// string-to-token-no-element); one that names a value beyond a size bound of the build is the
/// resource refusal whatever the declaration's totality, never undefined. A format with a field of
/// 1 is no size bound: the backend does not compute it at any size, so the text is an argument out
/// of range, again whatever the totality.
#[test]
fn string_to_float_beyond_a_bound_is_too_large_whatever_its_totality() {
    let definition = load(FLOAT_DEFINITION);
    assert_at_string_to_token_point(&definition, &string_to("LblString2Float", "inf"), true);
    assert_at_string_to_token_point(
        &definition,
        &string_to("LblString2FloatPartial", "1.0p0x11"),
        false,
    );
    for symbol in ["LblString2Float", "LblString2FloatPartial"] {
        let result = evaluated(&definition, &string_to(symbol, "0.1p99999999999x8"));
        assert!(
            matches!(
                result,
                BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { .. })
            ),
            "{symbol}(0.1p99999999999x8): {result:?}"
        );
        for text in ["1.0p1x8", "1.0p8x1"] {
            let result = evaluated(&definition, &string_to(symbol, text));
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange { .. })
                ),
                "{symbol}({text}): {result:?}"
            );
        }
    }
}

/// A Float hook's value is checked against the kind the definition gives its sort: at a
/// `SortFloat` hooked `FLOAT.Float` the sum is the canonical value the literal `2.0` loads as;
/// declared with its result at a token sort, the same sum of the same Float arguments is no value
/// of that sort, and the application is not evaluated (`NotApplicable`). At an unhooked
/// `SortFloat` the arguments are refused before any result is built: they are of a sort without
/// the hook's kind, so the hook's description states nothing there (`ArgumentSortUnhooked`).
#[test]
fn a_float_hook_result_is_checked_against_the_kind_of_its_sort() {
    let sum = r#"Lbl'Unds'plusFloat'Unds'{}(\dv{SortFloat{}}("1.0"), \dv{SortFloat{}}("1.00"))"#;
    let definition = load(FLOAT_DEFINITION);
    assert_eq!(
        evaluated(&definition, sum),
        BuiltinResult::Value(term(&definition, r#"\dv{SortFloat{}}("2.0")"#))
    );
    assert_eq!(
        evaluated(
            &definition,
            r#"Lbl'Unds'plusFloatTok'Unds'{}(\dv{SortFloat{}}("1.0"), \dv{SortFloat{}}("1.00"))"#
        ),
        BuiltinResult::NotApplicable
    );
    assert_eq!(
        evaluated(&load(UNHOOKED_FLOAT_DEFINITION), sum),
        BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentSortUnhooked {
            sort: "SortFloat{}".to_owned(),
        })
    );
}

/// The Float hooks read only Float values: at a `SortFloat` hooked `FLOAT.Float`, `1.0 ==Float
/// 1.00` is `true`; at an unhooked `SortFloat`, whose tokens `1.0` and `1.00` are two values of a
/// token sort, the comparison is not evaluated, although its result is a Boolean: its arguments
/// are of a sort without the hook's kind (`ArgumentSortUnhooked`, naming `SortFloat{}`).
#[test]
fn float_hooks_read_no_token_of_an_unhooked_sort_float() {
    let equal =
        r#"Lbl'UndsEqlsEqls'Float'Unds'{}(\dv{SortFloat{}}("1.0"), \dv{SortFloat{}}("1.00"))"#;
    let definition = load(FLOAT_DEFINITION);
    assert_eq!(
        evaluated(&definition, equal),
        BuiltinResult::Value(term(&definition, r#"\dv{SortBool{}}("true")"#))
    );
    assert_eq!(
        evaluated(&load(UNHOOKED_FLOAT_DEFINITION), equal),
        BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentSortUnhooked {
            sort: "SortFloat{}".to_owned(),
        })
    );
}

/// The declaration of a sort named after a builtin: with the builtin's hook when `hooked`,
/// otherwise as a token sort.
fn builtin_named_sort(sort: &str, hook: &str, hooked: bool) -> String {
    if hooked {
        format!(r#"hooked-sort {sort} [hook{{}}("{hook}"), hasDomainValues{{}}()]"#)
    } else {
        format!("sort {sort} [hasDomainValues{{}}()]")
    }
}

/// `MINT`, `BYTES`, `KRYPTO` and `FLOAT` hooks whose results are `Int`, `Bool` or `String`
/// values, over the sorts `SortMInt{S}`, `SortBytes` and `SortFloat`, declared with their
/// builtins' hooks when `hooked` and as token sorts otherwise.
fn scalar_definition(hooked: bool) -> String {
    indoc::formatdoc!(
        r#"
            []
            module MAIN
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                {mint}
                {bytes}
                {float}
                sort Sort8{{}} []
                hooked-symbol eqW{{}}(SortMInt{{Sort8{{}}}}, SortMInt{{Sort8{{}}}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("MINT.eq")]
                hooked-symbol ultW{{}}(SortMInt{{Sort8{{}}}}, SortMInt{{Sort8{{}}}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("MINT.ult")]
                hooked-symbol uW{{}}(SortMInt{{Sort8{{}}}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("MINT.uvalue")]
                hooked-symbol sW{{}}(SortMInt{{Sort8{{}}}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("MINT.svalue")]
                hooked-symbol widthW{{}}(SortMInt{{Sort8{{}}}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("MINT.bitwidth")]
                hooked-symbol lenB{{}}(SortBytes{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BYTES.length")]
                hooked-symbol getB{{}}(SortBytes{{}}, SortInt{{}}) : SortInt{{}}
                    [function{{}}(), hook{{}}("BYTES.get")]
                hooked-symbol b2s{{}}(SortBytes{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BYTES.bytes2string")]
                hooked-symbol keccak{{}}(SortBytes{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("KRYPTO.keccak256")]
                hooked-symbol tok2s{{}}(SortBytes{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.token2string")]
                hooked-symbol eqF{{}}(SortFloat{{}}, SortFloat{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("FLOAT.eq")]
            endmodule []
        "#,
        mint = builtin_named_sort("SortMInt{S}", "MINT.MInt", hooked),
        bytes = builtin_named_sort("SortBytes{}", "BYTES.Bytes", hooked),
        float = builtin_named_sort("SortFloat{}", "FLOAT.Float", hooked),
    )
}

/// `STRING`, `BYTES` and `IO` hooks reading `SortString`, declared with the `STRING.String` hook
/// when `hooked` and as a token sort otherwise.
fn string_definition(hooked: bool) -> String {
    indoc::formatdoc!(
        r#"
            []
            module MAIN
                {string}
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortBytes{{}} [hook{{}}("BYTES.Bytes"), hasDomainValues{{}}()]
                sort SortK{{}} []
                hooked-symbol lenS{{}}(SortString{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.length")]
                hooked-symbol eqS{{}}(SortString{{}}, SortString{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.eq")]
                hooked-symbol s2i{{}}(SortString{{}}) : SortInt{{}}
                    [function{{}}(), hook{{}}("STRING.string2int")]
                hooked-symbol s2b{{}}(SortString{{}}) : SortBytes{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BYTES.string2bytes")]
                hooked-symbol logS{{}}(SortString{{}}) : SortK{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.logString")]
            endmodule []
        "#,
        string = builtin_named_sort("SortString{}", "STRING.String", hooked),
    )
}

/// A hook reads no Float and no machine integer from a token sort that only shares the name of
/// `SortFloat` or `SortMInt{W}`, whatever its result sort. At `SortMInt{Sort8{}}` hooked
/// `MINT.MInt` the literals `01p8` and `1p8` are one element, so `==MInt` holds of them;
/// unhooked, `SortMInt{S}` is a hookless sort with a sort argument, outside
/// kk:t440-hookless-token-dv's scope, so no text is read as a value of it: the literals are
/// refused where they are internalized, and `widthW` is not evaluated on a variable of it either:
/// the variable is of a sort without the hook's kind, which the hook's description states nothing
/// at (`ArgumentSortUnhooked`, naming `SortMInt{Sort8{}}`). `1.0` and `1.00` at an unhooked
/// `SortFloat` are two tokens, which `==Float` is not evaluated on, for the same cause.
#[test]
fn mint_and_float_hooks_read_no_token_of_a_sort_named_after_their_builtin() {
    let (hooked, unhooked) = (
        load(&scalar_definition(true)),
        load(&scalar_definition(false)),
    );
    // `widthW` over a variable reads its sort's width by the sort's name, mint-kore-width's
    // `by-name` (kk:t800-mint-kore-width (5)), which a default-mode scope takes.
    let _default = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
    let refused = |pattern: &str| {
        matches!(
            unhooked.internalize_term(&parse_pattern(pattern).expect("pattern should parse"), &[]),
            Err(crate::definition::DefinitionError::HooklessParametricDomainValue { .. })
        )
    };
    // `None`: a literal the unhooked definition refuses where it is internalized; `Some(sort)`:
    // an application the entry refuses for its argument of the unhooked `sort`.
    for (pattern, unhooked_argument) in [
        (
            r#"eqW{}(\dv{SortMInt{Sort8{}}}("01p8"), \dv{SortMInt{Sort8{}}}("1p8"))"#,
            None,
        ),
        (
            r#"ultW{}(\dv{SortMInt{Sort8{}}}("01p8"), \dv{SortMInt{Sort8{}}}("2p8"))"#,
            None,
        ),
        (r#"uW{}(\dv{SortMInt{Sort8{}}}("01p8"))"#, None),
        (r#"sW{}(\dv{SortMInt{Sort8{}}}("255p8"))"#, None),
        (r#"widthW{}(\dv{SortMInt{Sort8{}}}("1p8"))"#, None),
        (
            "widthW{}(VarX:SortMInt{Sort8{}})",
            Some("SortMInt{Sort8{}}"),
        ),
        (
            r#"eqF{}(\dv{SortFloat{}}("1.0"), \dv{SortFloat{}}("1.00"))"#,
            Some("SortFloat{}"),
        ),
    ] {
        let at_hooked = evaluated(&hooked, pattern);
        assert!(
            matches!(at_hooked, BuiltinResult::Value(_)),
            "{pattern} at the hooked sort: {at_hooked:?}"
        );
        match unhooked_argument {
            None => assert!(refused(pattern), "{pattern} at the token sort"),
            Some(sort) => assert_eq!(
                evaluated(&unhooked, pattern),
                BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentSortUnhooked {
                    sort: sort.to_owned(),
                }),
                "{pattern} at the token sort"
            ),
        }
    }

    // The contradiction a reading by the sort's name gives: at the hooked sort `01p8` and `1p8`
    // are one term and `==MInt` holds; at the unhooked sort neither is a term at all.
    assert_eq!(
        term(&hooked, r#"\dv{SortMInt{Sort8{}}}("01p8")"#),
        term(&hooked, r#"\dv{SortMInt{Sort8{}}}("1p8")"#)
    );
    assert_eq!(
        evaluated(
            &hooked,
            r#"eqW{}(\dv{SortMInt{Sort8{}}}("01p8"), \dv{SortMInt{Sort8{}}}("1p8"))"#
        ),
        BuiltinResult::Value(term(&hooked, r#"\dv{SortBool{}}("true")"#))
    );
    assert!(refused(r#"\dv{SortMInt{Sort8{}}}("01p8")"#));
    assert!(refused(r#"\dv{SortMInt{Sort8{}}}("1p8")"#));
}

/// The `STRING`, `BYTES`, `KRYPTO` and `IO` hooks read a value of `SortString` or `SortBytes`
/// only where the definition declares the sort with its hook (kk:t405-hook-attribute D, and
/// [ruling.kore] (2): a hook states its value at arguments of the sorts it names). At a sort of
/// that name with domain values and no hook, the same applications are not evaluated, and the
/// outcome names that sort as the argument's without the hook's kind (`ArgumentSortUnhooked`);
/// the definitions differ only in the hook. `STRING.token2string` reads the token's text at the
/// sort with no hook (kk:t527-token2string) and states nothing at the hooked one (t527 (4)).
///
/// The hooks are evaluated in a default-mode execution, which takes every value an evaluator
/// gives and the decided readings, so the comparison reads the value each sort gives:
/// `Bytes2String` and `String2Bytes` are the settled kk:t461-bytes-string-char-map's latin1, and
/// a hex `Keccak256` (AM-2) is determined.
#[test]
fn string_and_bytes_hooks_read_their_sorts_by_hook_only() {
    let _default = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
    with_evaluation(
        EvaluationMode::Execution,
        string_and_bytes_hooks_read_their_sorts_by_hook_only_in_an_execution,
    );
}

fn string_and_bytes_hooks_read_their_sorts_by_hook_only_in_an_execution() {
    for (definition, unhooked_sort, patterns) in [
        (
            scalar_definition as fn(bool) -> String,
            "SortBytes{}",
            vec![
                r#"lenB{}(\dv{SortBytes{}}("abc"))"#,
                r#"getB{}(\dv{SortBytes{}}("abc"), \dv{SortInt{}}("0"))"#,
                r#"b2s{}(\dv{SortBytes{}}("abc"))"#,
                r#"keccak{}(\dv{SortBytes{}}("abc"))"#,
                r#"tok2s{}(\dv{SortBytes{}}("abc"))"#,
            ],
        ),
        (
            string_definition,
            "SortString{}",
            vec![
                r#"lenS{}(\dv{SortString{}}("abc"))"#,
                r#"eqS{}(\dv{SortString{}}("abc"), \dv{SortString{}}("abc"))"#,
                r#"s2i{}(\dv{SortString{}}("12"))"#,
                r#"s2b{}(\dv{SortString{}}("abc"))"#,
                r#"logS{}(\dv{SortString{}}("abc"))"#,
            ],
        ),
    ] {
        let (hooked, unhooked) = (load(&definition(true)), load(&definition(false)));
        for pattern in patterns {
            let at_hooked = evaluated(&hooked, pattern);
            if pattern.starts_with("tok2s") {
                // Moved: `tok2s` gave the token's text at both sorts, one value. It is the
                // String of the token's text only at the sort with no hook
                // (kk:t527-token2string (2), (3)); at the sort with the hook t527 (4) states
                // nothing, so the declared-total application is the one value no sentence names,
                // left unevaluated and defined, its text not read.
                assert!(
                    matches!(
                        at_hooked,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            defined: true,
                            point: None,
                            ..
                        })
                    ),
                    "{pattern} at the hooked sort: {at_hooked:?}"
                );
                assert_eq!(
                    evaluated(&unhooked, pattern),
                    BuiltinResult::Value(term(&unhooked, r#"\dv{SortString{}}("abc")"#)),
                    "{pattern} at the token sort"
                );
                continue;
            }
            assert!(
                matches!(
                    at_hooked,
                    BuiltinResult::Value(_) | BuiltinResult::Effect(_)
                ),
                "{pattern} at the hooked sort: {at_hooked:?}"
            );
            assert_eq!(
                evaluated(&unhooked, pattern),
                BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentSortUnhooked {
                    sort: unhooked_sort.to_owned(),
                }),
                "{pattern} at the token sort"
            );
        }
    }
}

/// `INT.add` at its natural sorts, at a token sort and at a sort hooked `INT.Int` under another
/// name, `FLOAT.sign`, `STRING.token2string` of a token, and a partial `STRING.string2int`.
const DECLARED_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
        hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
        hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
        hooked-sort SortMyInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        sort SortTok{} [hasDomainValues{}()]
        sort SortId{} [hasDomainValues{}()]
        hooked-symbol LbladdInt{}(SortInt{}, SortInt{}) : SortInt{}
            [function{}(), total{}(), hook{}("INT.add")]
        hooked-symbol LbladdTok{}(SortInt{}, SortInt{}) : SortTok{}
            [function{}(), total{}(), hook{}("INT.add")]
        hooked-symbol LbladdMyInt{}(SortMyInt{}, SortMyInt{}) : SortMyInt{}
            [function{}(), total{}(), hook{}("INT.add")]
        hooked-symbol LblsignFloat{}(SortFloat{}) : SortBool{}
            [function{}(), total{}(), hook{}("FLOAT.sign")]
        hooked-symbol LblId2String{}(SortId{}) : SortString{}
            [function{}(), total{}(), hook{}("STRING.token2string")]
        hooked-symbol LblString2Int{}(SortString{}) : SortInt{}
            [function{}(), hook{}("STRING.string2int")]
    endmodule []
"#};

/// `evaluate_declared` over a loaded definition's own declarations is the evaluation entry for
/// the hooks those declarations decide: in both evaluation modes it gives every application below
/// the outcome the entry gives it in the definition. The applications reach each outcome: a
/// value, no value of the declared sort, an argument of a sort without the hook's kind (the
/// unhooked `SortMInt{S}` and `SortFloat`), a value only an execution chooses, a value the
/// definition does not determine, `\bottom`, and a value beyond a bound.
#[test]
fn evaluate_declared_agrees_with_the_entry() {
    let int = |text: &str| format!(r#"\dv{{SortInt{{}}}}("{text}")"#);
    let float = |text: &str| format!(r#"\dv{{SortFloat{{}}}}("{text}")"#);
    let unhooked_scalars = scalar_definition(false);
    let cases = [
        (
            DEFINITION,
            vec![
                string_to("LblString2MyInt", "07"),
                string_to("LblString2MyInt", "abc"),
                string_to("LblString2MyIntPartial", "abc"),
                string_to("LblString2Word", "-1p8"),
                string_to("LblString2Id", "_42"),
                string_to("LblString2Wide", "-1p33554432"),
                format!(
                    "LblInt2MyFloat{{}}({}, {}, {})",
                    int("3"),
                    int("53"),
                    int("11")
                ),
                r#"LblconcatText{}(\dv{SortString{}}("a"), \dv{SortString{}}("b"))"#.to_owned(),
            ],
        ),
        (
            FLOAT_DEFINITION,
            vec![
                format!(
                    r"Lbl'Unds'plusFloat'Unds'{{}}({}, {})",
                    float("1.0"),
                    float("1.00")
                ),
                format!(
                    r"Lbl'Unds'plusFloat'Unds'{{}}({}, {})",
                    float("1.0f"),
                    float("1.0")
                ),
            ],
        ),
        (
            unhooked_scalars.as_str(),
            // A literal of the unhooked `SortMInt{S}` is refused where it is internalized
            // (`mint_and_float_hooks_read_no_token_of_a_sort_named_after_their_builtin`), so
            // only an application to a variable reaches the entry here.
            vec!["widthW{}(VarX:SortMInt{Sort8{}})".to_owned()],
        ),
        (
            UNHOOKED_FLOAT_DEFINITION,
            vec![format!(
                r"Lbl'Unds'plusFloat'Unds'{{}}({}, {})",
                float("1.0"),
                float("1.00")
            )],
        ),
        (
            DECLARED_DEFINITION,
            vec![
                format!("LbladdInt{{}}({}, {})", int("1"), int("2")),
                format!("LbladdTok{{}}({}, {})", int("1"), int("2")),
                r#"LbladdMyInt{}(\dv{SortMyInt{}}("1"), \dv{SortMyInt{}}("2"))"#.to_owned(),
                format!("LblsignFloat{{}}({})", float("NaN")),
                format!("LblsignFloat{{}}({})", float("-1.0")),
                r#"LblId2String{}(\dv{SortId{}}("x"))"#.to_owned(),
                // An `outside-domain` `\bottom`, which only an execution takes. (Moved here from
                // a partial `String2MyInt("abc")`, now the open point string-to-token-no-element,
                // whose outcome is not determined in either mode.)
                r#"LblString2Int{}(\dv{SortString{}}("x"))"#.to_owned(),
            ],
        ),
    ];
    let mut outcomes = std::collections::BTreeSet::new();
    for (source, patterns) in cases {
        let definition = load(source);
        for pattern in patterns {
            let application = term(&definition, &pattern);
            let TermKind::Application {
                symbol, arguments, ..
            } = application.kind()
            else {
                panic!("{pattern} is no application");
            };
            let hook = symbol.attributes.hook.as_deref().unwrap();
            let total = symbol.attributes.is_total_function();
            for mode in [EvaluationMode::Proof, EvaluationMode::Execution] {
                let entry =
                    with_evaluation(mode, || evaluate_in_definition(&application, &definition))
                        .unwrap()
                        .unwrap();
                let declared = evaluate_declared(
                    hook,
                    arguments,
                    &application.sort(),
                    total,
                    &definition,
                    mode,
                    None,
                )
                .unwrap()
                .unwrap();
                assert_eq!(declared, entry, "{pattern} in {mode:?}");
                outcomes.insert(match (mode, &declared) {
                    (_, BuiltinResult::Value(_)) => "value",
                    (_, BuiltinResult::NotApplicable) => "no value of the sort",
                    (
                        _,
                        BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentSortUnhooked {
                            ..
                        }),
                    ) => "an argument of a sort without the hook's kind",
                    (
                        EvaluationMode::Proof,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            defined: true,
                            ..
                        }),
                    ) if hook.starts_with("FLOAT.") => "chosen only in an execution",
                    (_, BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })) => {
                        "not determined"
                    }
                    (_, BuiltinResult::Bottom(Undefinedness::Stated)) => "undefined",
                    (
                        EvaluationMode::Execution,
                        BuiltinResult::Bottom(Undefinedness::Undescribed),
                    ) => "undefined only in an execution",
                    (
                        _,
                        BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
                            ..
                        }),
                    ) => "beyond a bound",
                    (_, other) => panic!("{pattern}: {other:?}"),
                });
            }
        }
    }
    assert_eq!(outcomes.len(), 7, "{outcomes:?}");

    // A hook whose evaluator reads more of a loaded definition than its declarations (here
    // `KEQUAL`, which reads the sort graph) is not evaluated over the declarations alone.
    let definition = load(DECLARED_DEFINITION);
    assert_eq!(
        evaluate_declared(
            "KEQUAL.eq",
            &[Term::int(1), Term::int(1)],
            &Sort::builtin(k_rust_kore::names::BuiltinSort::Bool),
            true,
            &definition,
            EvaluationMode::Proof,
            None,
        ),
        Ok(Ok(BuiltinResult::NotApplicable))
    );
}

/// A caller's bound on the results it uses refuses a larger result before it is built, and the
/// evaluation entry, which has none, still computes it: `2 ^Int (2^20)` and a `replaceAll` of
/// 2^17 + 1 bytes are too large for a bound of 2^20 bits and computed by the entry.
#[test]
fn a_result_bound_refuses_a_larger_result_before_it_is_built() {
    let definition = load(DECLARED_DEFINITION);
    let bound = Some(1 << 20);
    let declared = |hook: &str, arguments: &[Term], sort: k_rust_kore::names::BuiltinSort| {
        evaluate_declared(
            hook,
            arguments,
            &Sort::builtin(sort),
            false,
            &definition,
            EvaluationMode::Proof,
            bound,
        )
        .unwrap()
        .unwrap()
    };
    let too_large = |result: &BuiltinResult| {
        matches!(
            result,
            BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { .. })
        )
    };
    let power = [Term::int(2), Term::int(1 << 20)];
    assert!(too_large(&declared(
        "INT.pow",
        &power,
        k_rust_kore::names::BuiltinSort::Int
    )));
    let small = declared(
        "INT.pow",
        &[Term::int(2), Term::int(10)],
        k_rust_kore::names::BuiltinSort::Int,
    );
    assert_eq!(small, BuiltinResult::Value(Term::int(1024)));
    let haystack = Term::string("a".repeat(1 << 9));
    let replaced = |replacement: usize| {
        declared(
            "STRING.replaceAll",
            &[
                haystack.clone(),
                Term::string("a"),
                Term::string("a".repeat(replacement)),
            ],
            k_rust_kore::names::BuiltinSort::String,
        )
    };
    assert!(matches!(replaced(1 << 8), BuiltinResult::Value(_)));
    assert!(too_large(&replaced((1 << 8) + 1)));
    // `^%Int` is refused when its work exceeds a sixteenth of the bound squared: a 1,024-bit
    // exponent with a 65,536-bit modulus is 2^42 bit operations, above 2^36, and a 15-bit one is
    // below it.
    let powmod = |exponent: u32| {
        [
            Term::int(3),
            Term::int((num_bigint::BigInt::from(1) << exponent) - 1),
            Term::int((num_bigint::BigInt::from(1) << 65_535u32) + 1),
        ]
    };
    assert_eq!(
        declared(
            "INT.powmod",
            &powmod(1024),
            k_rust_kore::names::BuiltinSort::Int
        ),
        BuiltinResult::NotApplicable
    );
    assert!(matches!(
        declared(
            "INT.powmod",
            &powmod(15),
            k_rust_kore::names::BuiltinSort::Int
        ),
        BuiltinResult::Value(_)
    ));
    // Without a bound, as in the evaluation entry, both results are computed.
    let unbounded = evaluate_declared(
        "INT.pow",
        &power,
        &Sort::builtin(k_rust_kore::names::BuiltinSort::Int),
        false,
        &definition,
        EvaluationMode::Proof,
        None,
    )
    .unwrap()
    .unwrap();
    assert!(
        matches!(unbounded, BuiltinResult::Value(_)),
        "{unbounded:?}"
    );
}

/// The Int domain under the name `SortN` and the Bool domain under `SortB`, with no `SortInt`
/// or `SortBool` declared: INT, BOOL and RANGEMAP hooks at those sorts, and a token sort `SortT`
/// beside them.
const HOOKED_INT_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        sort SortKItem{} []
        sort SortRange{} []
        sort SortT{} [hasDomainValues{}()]
        hooked-sort SortN{} [hook{}("INT.Int")]
        hooked-sort SortB{} [hook{}("BOOL.Bool")]
        hooked-sort SortR{} [concat{}(Lblrcat{}()), element{}(Lblelem{}()), hook{}("RANGEMAP.RangeMap"), unit{}(Lblrunit{}())]
        symbol inj{From, To}(From) : To [sortInjection{}()]
        symbol LblRangeMap'Coln'Range{}(SortKItem{}, SortKItem{}) : SortRange{}
            [constructor{}(), functional{}(), injective{}(), symbol'Kywd'{}("RangeMap:Range")]
        hooked-symbol LblplusN{}(SortN{}, SortN{}) : SortN{}
            [function{}(), functional{}(), total{}(), hook{}("INT.add")]
        hooked-symbol LblplusT{}(SortT{}, SortT{}) : SortN{}
            [function{}(), functional{}(), total{}(), hook{}("INT.add")]
        hooked-symbol LbllessN{}(SortN{}, SortN{}) : SortB{}
            [function{}(), functional{}(), total{}(), hook{}("INT.lt")]
        hooked-symbol LblandB{}(SortB{}, SortB{}) : SortB{}
            [function{}(), functional{}(), total{}(), hook{}("BOOL.and")]
        hooked-symbol LblpowN{}(SortN{}, SortN{}) : SortN{} [function{}(), hook{}("INT.pow")]
        hooked-symbol LbliteN{}(SortB{}, SortN{}, SortN{}) : SortN{}
            [function{}(), functional{}(), total{}(), hook{}("KEQUAL.ite")]
        hooked-symbol Lblrcat{}(SortR{}, SortR{}) : SortR{} [function{}(), hook{}("RANGEMAP.concat")]
        hooked-symbol Lblelem{}(SortRange{}, SortKItem{}) : SortR{} [function{}(), hook{}("RANGEMAP.elementRng")]
        hooked-symbol Lblrunit{}() : SortR{} [function{}(), functional{}(), hook{}("RANGEMAP.unit"), total{}()]
        hooked-symbol Lblink{}(SortKItem{}, SortR{}) : SortB{}
            [function{}(), functional{}(), hook{}("RANGEMAP.in_keys"), total{}()]
        hooked-symbol Lbllod{}(SortR{}, SortKItem{}, SortKItem{}) : SortKItem{}
            [function{}(), functional{}(), hook{}("RANGEMAP.lookupOrDefault"), total{}()]
        hooked-symbol Lblrsize{}(SortR{}) : SortN{}
            [function{}(), functional{}(), hook{}("RANGEMAP.size"), total{}()]
        axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, inj{SortN{}, SortKItem{}} (From:SortN{}))) [subsort{SortN{}, SortKItem{}}()]
    endmodule []
"#};

/// `n` as a `KItem`: the injection of `\dv{SortN{}}("n")`.
fn n_item(n: i64) -> String {
    format!(r#"inj{{SortN{{}}, SortKItem{{}}}}(\dv{{SortN{{}}}}("{n}"))"#)
}

/// The range map `[low, high) r|-> value`, its bounds and value at `SortN` as `KItem`s.
fn n_range(low: i64, high: i64, value: i64) -> String {
    format!(
        "Lblelem{{}}(LblRangeMap'Coln'Range{{}}({}, {}), {})",
        n_item(low),
        n_item(high),
        n_item(value)
    )
}

/// A domain value of a sort the definition hooks `INT.Int` under another name is that integer
/// (kk:t405-hook-attribute D): `INT.add` at `(SortN, SortN) : SortN` reads `1` and `2` and writes
/// their sum at its declared result sort, `\dv{SortN{}}("3")`, the term the literal `03` loads
/// as. The contrast: `SortT`, a token sort, has no Int domain, so the same hook at `SortT`
/// arguments reads nothing and is not evaluated.
#[test]
fn an_int_at_a_sort_hooked_int_is_read_and_its_sum_written_there() {
    let definition = load(HOOKED_INT_DEFINITION);
    assert_eq!(
        evaluated(
            &definition,
            r#"LblplusN{}(\dv{SortN{}}("1"), \dv{SortN{}}("2"))"#
        ),
        BuiltinResult::Value(term(&definition, r#"\dv{SortN{}}("03")"#))
    );
    assert_eq!(
        evaluated(
            &definition,
            r#"LblplusT{}(\dv{SortT{}}("1"), \dv{SortT{}}("2"))"#
        ),
        BuiltinResult::NotApplicable
    );
}

/// Two sorts hooked with each builtin domain under names that are not the builtin's
/// (`SortN`, `SortM` hooked `INT.Int`; `SortY`, `SortY2` hooked `BYTES.Bytes`), `SortBytes`
/// hooked `BYTES.Bytes`, two token sorts, and `KEQUAL.ite` from each argument sort to another
/// result sort of the same domain. The condition's sort is hooked `BOOL.Bool` as `SortC`.
const SECOND_RENAMED_SORT_DEFINITION: &str = indoc! {r#"
    []
    module MAIN
        sort SortT{} [hasDomainValues{}()]
        sort SortT2{} [hasDomainValues{}()]
        hooked-sort SortC{} [hook{}("BOOL.Bool")]
        hooked-sort SortN{} [hook{}("INT.Int")]
        hooked-sort SortM{} [hook{}("INT.Int")]
        hooked-sort SortY{} [hook{}("BYTES.Bytes")]
        hooked-sort SortY2{} [hook{}("BYTES.Bytes")]
        hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
        hooked-symbol LbliteNM{}(SortC{}, SortN{}, SortN{}) : SortM{}
            [function{}(), functional{}(), total{}(), hook{}("KEQUAL.ite")]
        hooked-symbol LbliteYY2{}(SortC{}, SortY{}, SortY{}) : SortY2{}
            [function{}(), functional{}(), total{}(), hook{}("KEQUAL.ite")]
        hooked-symbol LbliteYBytes{}(SortC{}, SortY{}, SortY{}) : SortBytes{}
            [function{}(), functional{}(), total{}(), hook{}("KEQUAL.ite")]
        hooked-symbol LbliteBytesY{}(SortC{}, SortBytes{}, SortBytes{}) : SortY{}
            [function{}(), functional{}(), total{}(), hook{}("KEQUAL.ite")]
        hooked-symbol LbliteTT2{}(SortC{}, SortT{}, SortT{}) : SortT2{}
            [function{}(), functional{}(), total{}(), hook{}("KEQUAL.ite")]
    endmodule []
"#};

/// A value a hook passes through from an argument keeps the argument's sort; where that is a
/// sort hooked with a builtin domain under another name and the declared result sort is a second
/// such sort of the same domain, the value is the element the first sort's hook gives it, an
/// element of the declared sort, and is written there (kk:t405-hook-attribute D): `ite` from
/// `SortN` to `SortM` gives `\dv{SortM{}}("3")`, the term the literal `03` loads as. A byte
/// string keeps its octets across the payload encodings of the sorts' names: `\xe9` at `SortY`
/// (two bytes of UTF-8) is `\xe9` at `SortY2` and at `SortBytes` (one byte), and back. The
/// condition reads as a Boolean at `SortC`, hooked `BOOL.Bool`. A token's text denotes an element
/// of its own sort only, so `ite` from `SortT` to `SortT2` has no value there.
#[test]
fn a_value_at_a_renamed_sort_is_placed_at_a_second_renamed_sort_of_its_domain() {
    let definition = load(SECOND_RENAMED_SORT_DEFINITION);
    let condition = r#"\dv{SortC{}}("true")"#;
    let ite = |symbol: &str, sort: &str, then: &str, otherwise: &str| {
        format!(
            r#"{symbol}{{}}({condition}, \dv{{{sort}{{}}}}("{then}"), \dv{{{sort}{{}}}}("{otherwise}"))"#
        )
    };
    for (pattern, value) in [
        (ite("LbliteNM", "SortN", "3", "4"), r#"\dv{SortM{}}("03")"#),
        (
            ite("LbliteYY2", "SortY", r"\xe9a", ""),
            r#"\dv{SortY2{}}("\xe9a")"#,
        ),
        (
            ite("LbliteYBytes", "SortY", r"\xe9a", ""),
            r#"\dv{SortBytes{}}("\xe9a")"#,
        ),
        (
            ite("LbliteBytesY", "SortBytes", r"\xe9a", ""),
            r#"\dv{SortY{}}("\xe9a")"#,
        ),
    ] {
        assert_eq!(
            evaluated(&definition, &pattern),
            BuiltinResult::Value(term(&definition, value)),
            "{pattern}"
        );
    }
    assert_eq!(
        evaluated(&definition, &ite("LbliteTT2", "SortT", "a", "b")),
        BuiltinResult::NotApplicable
    );
}

/// `INT.lt` at `(SortN, SortN) : SortB` compares the integers its arguments denote and writes
/// the Boolean at `SortB`, hooked `BOOL.Bool`; `BOOL.and` reads its arguments at `SortB` as
/// Booleans.
#[test]
fn a_comparison_at_a_sort_hooked_int_is_a_boolean_of_the_sort_hooked_bool() {
    let definition = load(HOOKED_INT_DEFINITION);
    for (left, right, less) in [
        ("1", "2", "true"),
        ("2", "1", "false"),
        ("-3", "-3", "false"),
    ] {
        let pattern =
            format!(r#"LbllessN{{}}(\dv{{SortN{{}}}}("{left}"), \dv{{SortN{{}}}}("{right}"))"#);
        assert_eq!(
            evaluated(&definition, &pattern),
            BuiltinResult::Value(term(&definition, &format!(r#"\dv{{SortB{{}}}}("{less}")"#))),
            "{left} < {right}"
        );
    }
    assert_eq!(
        evaluated(
            &definition,
            r#"LblandB{}(\dv{SortB{}}("true"), \dv{SortB{}}("false"))"#
        ),
        BuiltinResult::Value(term(&definition, r#"\dv{SortB{}}("false")"#))
    );
}

/// The RANGEMAP hooks read a range's bounds and a key as the integers they denote at `SortN`:
/// `[0, 5) r|-> 9` binds the keys 0 to 4, so `in_keys` holds at 0 and 4 and not at 5 or -1,
/// `lookupOrDefault` gives the bound value at 3 and the default at 5, and `size` of two pairs
/// apart, whose count is an Int, writes it at its declared result sort `SortN`.
#[test]
fn a_range_map_with_bounds_at_a_sort_hooked_int_is_read() {
    let definition = load(HOOKED_INT_DEFINITION);
    let map = n_range(0, 5, 9);
    for (key, bound) in [(0, "true"), (4, "true"), (5, "false"), (-1, "false")] {
        assert_eq!(
            evaluated(&definition, &format!("Lblink{{}}({}, {map})", n_item(key))),
            BuiltinResult::Value(term(
                &definition,
                &format!(r#"\dv{{SortB{{}}}}("{bound}")"#)
            )),
            "{key} in_keys"
        );
    }
    for (key, value) in [(3, 9), (5, 7)] {
        assert_eq!(
            evaluated(
                &definition,
                &format!("Lbllod{{}}({map}, {}, {})", n_item(key), n_item(7))
            ),
            BuiltinResult::Value(term(&definition, &n_item(value))),
            "lookupOrDefault at {key}"
        );
    }
    let two = format!("Lblrcat{{}}({map}, {})", n_range(7, 8, 1));
    assert_eq!(
        evaluated(&definition, &format!("Lblrsize{{}}({two})")),
        BuiltinResult::Value(term(&definition, r#"\dv{SortN{}}("2")"#))
    );
}

/// [`HOOKED_INT_DEFINITION`] with a second symbol declared with `sortInjection{}()`, `inj2`, of
/// the prelude's shape, which no other sentence names: the definitions differ in that alone.
fn two_sort_injections_definition() -> String {
    let inj = "symbol inj{From, To}(From) : To [sortInjection{}()]";
    assert!(HOOKED_INT_DEFINITION.contains(inj));
    HOOKED_INT_DEFINITION.replacen(
        inj,
        &format!("{inj}\n        symbol inj2{{From, To}}(From) : To [sortInjection{{}}()]"),
        1,
    )
}

/// Where the definition declares two symbols with `sortInjection{}()`, which of them K's account
/// of subsorts is about, the one whose image of an Int the RANGEMAP hooks read as that Int, is
/// unstated (kk:t841-several-sort-injections [ruling] (4)), and the point has no reading
/// ([ruling.kore] (2)). So a bound or a key written `inj{SortN{}, SortKItem{}}(n)` is no Int the
/// hooks read: `[0, 5) r|-> 9` is left unevaluated (not a standing range map), and `in_keys`,
/// `lookupOrDefault` and `size` over it are too, each a value the definition leaves open at no
/// registry row, its definedness unknown. The contrast is the same patterns in
/// [`HOOKED_INT_DEFINITION`], which declares `inj` alone: the map stands, `in_keys` holds at 0,
/// and `size` is 1.
#[test]
fn a_range_map_is_not_read_through_one_of_several_sort_injections() {
    let map = n_range(0, 5, 9);
    let key = format!("Lblink{{}}({}, {map})", n_item(0));
    let lookup = format!("Lbllod{{}}({map}, {}, {})", n_item(3), n_item(7));
    let size = format!("Lblrsize{{}}({map})");
    let single = load(HOOKED_INT_DEFINITION);
    assert!(!single.sort_graph().several_sort_injections());
    assert_eq!(evaluated(&single, &map), BuiltinResult::Stands);
    assert_eq!(
        evaluated(&single, &key),
        BuiltinResult::Value(term(&single, r#"\dv{SortB{}}("true")"#))
    );
    assert_eq!(
        evaluated(&single, &lookup),
        BuiltinResult::Value(term(&single, &n_item(9)))
    );
    assert_eq!(
        evaluated(&single, &size),
        BuiltinResult::Value(term(&single, r#"\dv{SortN{}}("1")"#))
    );
    let several = load(&two_sort_injections_definition());
    assert!(several.sort_graph().several_sort_injections());
    for pattern in [&map, &key, &lookup, &size] {
        assert!(
            matches!(
                evaluated(&several, pattern),
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    defined: false,
                    defined_at_defined_arguments: false,
                    point: None,
                    at_a_silence: true,
                    ..
                })
            ),
            "{pattern}"
        );
    }
}

/// `size` of `[0, 2) r|-> 9` and `[2, 5) r|-> 9`, two contiguous ranges of one value, rests on
/// rangemap-contiguous-split-writing: its decided default `merged` counts the one fused range.
/// The count is written at `SortN`, and the other reading's count (2) is not built: in this
/// definition, which declares no `SortInt`, a `\dv{SortInt{}}` the hook built would be a value of
/// no sort the definition gives the Int kind, and the evaluation entry would refuse the
/// application for it.
#[test]
fn a_fused_range_maps_size_at_a_sort_hooked_int_is_the_merged_count() {
    let definition = load(HOOKED_INT_DEFINITION);
    let _default = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
    let fused = format!("Lblrcat{{}}({}, {})", n_range(0, 2, 9), n_range(2, 5, 9));
    let result = with_evaluation(EvaluationMode::Execution, || {
        evaluated(&definition, &format!("Lblrsize{{}}({fused})"))
    });
    assert_eq!(
        result,
        BuiltinResult::Value(term(&definition, r#"\dv{SortN{}}("1")"#))
    );
}

/// `INT.pow` computes at `SortN`, hooked `INT.Int`, as at `SortInt`, and its answer at a negative
/// exponent rests on int-pow-negative there too: the point is found wherever the hook reads its
/// arguments (`builtin::power_point`, `BackendDefinition::has_domain`). Its literals are read as
/// the evaluation reads them, in the definition's sorts: `X ^ -1` is at the point with the
/// readings of an unknown base, `1 ^ X` with the one reading of a unit base, and `X ^ 2`, whose
/// exponent is a non-negative integer, at none.
#[test]
fn a_power_at_a_sort_hooked_int_under_another_name_is_at_its_open_point() {
    use crate::open_point::{OpenPoint, chosen_reading};
    let definition = load(HOOKED_INT_DEFINITION);
    let point = OpenPoint::INT_POW_NEGATIVE;
    let power =
        |pattern: &str| crate::builtin::power_point(&definition, &term(&definition, pattern));
    let mut unknown_base = vec![chosen_reading(point, true), chosen_reading(point, false)];
    unknown_base.dedup();
    assert_eq!(
        power(r#"LblpowN{}(X:SortN{}, \dv{SortN{}}("-1"))"#),
        Some((point, unknown_base))
    );
    assert_eq!(
        power(r#"LblpowN{}(\dv{SortN{}}("1"), X:SortN{})"#),
        Some((point, vec![chosen_reading(point, true)]))
    );
    assert_eq!(power(r#"LblpowN{}(X:SortN{}, \dv{SortN{}}("2"))"#), None);
}

/// The hook `KEQUAL.ite` reads its condition at `SortB`, hooked `BOOL.Bool`, as a Boolean, so a
/// literal condition there selects one operand, and the definedness of the one it discards is
/// what is deferred (`deferred::deferred_positions`, through `deferred::bool_literal`): the
/// `else` operand under `true`, the `then` operand under `false`. A symbolic condition decides
/// nothing, and both operands stay deferred.
#[test]
fn a_literal_condition_at_a_sort_hooked_bool_under_another_name_selects_its_operand() {
    let definition = load(HOOKED_INT_DEFINITION);
    for (condition, deferred) in [
        (r#"\dv{SortB{}}("true")"#, vec![2]),
        (r#"\dv{SortB{}}("false")"#, vec![1]),
        ("C:SortB{}", vec![1, 2]),
    ] {
        let conditional = term(
            &definition,
            &format!("LbliteN{{}}({condition}, X:SortN{{}}, Y:SortN{{}})"),
        );
        assert_eq!(
            crate::deferred::deferred_positions(&definition, &conditional),
            deferred,
            "{condition}"
        );
    }
}
