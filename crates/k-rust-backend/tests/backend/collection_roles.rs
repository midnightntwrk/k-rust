//! A collection sort's unit, element and concatenation symbols have the signature of their role.
//!
//! A collection sort `C` (`hook(LIST.List)`, `hook(SET.Set)`, `hook(MAP.Map)`) names its unit,
//! element and concatenation symbols, and every application of one of them is built as a value
//! of `C`. Each symbol's declaration also fixes the sort of its applications, so a definition in
//! which the two disagree gives a role application two sorts and is refused at load: the symbol
//! has no sort parameters, its result sort is `C`, the unit takes no argument, the element one
//! (two for a map), the concatenation two of sort `C`, and its hook, if any, is the role's own.
//! A named symbol need not carry a hook to load, but then it plays no role: a symbol plays a
//! role only by the role's hook (kk:t794-collection-sort-keys).

use k_rust_backend::{
    builtin::CollectionRole,
    definition::{BackendDefinition, DefinitionError},
    term::TermKind,
};
use k_rust_kore::kore::parser::parse_definition;

use crate::support::internal_term;

/// A list sort whose role symbols have their roles' signatures and carry no hook.
const WELL_SORTED: &str = r#"[]
module MAIN
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortKItem{} []
  sort SortFoo{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  hooked-sort SortLI{}
    [hook{}("LIST.List"), unit{}(dotLI{}()), element{}(liItem{}()), concat{}(liConcat{}())]
  symbol dotLI{}() : SortLI{} [function{}(), total{}()]
  symbol liItem{}(SortInt{}) : SortLI{} [function{}(), total{}()]
  symbol liConcat{}(SortLI{}, SortLI{}) : SortLI{} [function{}(), total{}()]
endmodule []"#;

const UNIT: &str = "symbol dotLI{}() : SortLI{} [function{}(), total{}()]";
const ELEMENT: &str = "symbol liItem{}(SortInt{}) : SortLI{} [function{}(), total{}()]";
const CONCAT: &str = "symbol liConcat{}(SortLI{}, SortLI{}) : SortLI{} [function{}(), total{}()]";

fn internalize(source: &str) -> Result<BackendDefinition, DefinitionError> {
    let syntax = parse_definition(source).expect("the definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN")
}

/// `WELL_SORTED` with the declaration `original` replaced by `replacement`.
fn with(original: &str, replacement: &str) -> String {
    assert!(WELL_SORTED.contains(original), "{original}");
    WELL_SORTED.replace(original, replacement)
}

/// The fields of the role misfit loading `source` gives: sort, role, symbol and reason.
fn role_misfit(source: &str) -> (String, String, String, String) {
    match internalize(source) {
        Err(DefinitionError::CollectionRoleMisfit {
            sort,
            role,
            symbol,
            position: _,
            reason,
        }) => (sort, role, symbol, reason),
        Ok(_) => panic!("the definition loaded"),
        Err(error) => panic!("the definition was refused for another reason: {error}"),
    }
}

/// The handoff's shape: the list's element symbol builds a `Foo`, and the function `g` reaches
/// it through an equation, so no axiom writes `mkFoo` as an application argument.
#[test]
fn element_symbol_of_another_result_sort_is_refused() {
    let source = WELL_SORTED
        .replace("element{}(liItem{}())", "element{}(mkFoo{}())")
        .replace(
            ELEMENT,
            r#"symbol mkFoo{}(SortInt{}) : SortFoo{} [constructor{}(), functional{}()]
  symbol g{}(SortInt{}) : SortFoo{} [function{}(), total{}()]
  axiom{R} \implies{R}(
      \and{R}(\top{R}(), \and{R}(\in{SortInt{}, R}(X0:SortInt{}, VarX:SortInt{}), \top{R}())),
      \equals{SortFoo{}, R}(
        g{}(X0:SortInt{}),
        \and{SortFoo{}}(mkFoo{}(VarX:SortInt{}), \top{SortFoo{}}())
      )
    ) []"#,
        );
    let (sort, role, symbol, reason) = role_misfit(&source);
    assert_eq!(
        (sort.as_str(), role.as_str(), symbol.as_str()),
        ("SortLI", "element", "mkFoo")
    );
    assert!(
        reason.contains("SortFoo") && reason.contains("SortLI"),
        "{reason}"
    );
}

#[test]
fn unit_symbol_with_an_argument_is_refused() {
    let source = with(
        UNIT,
        "symbol dotLI{}(SortInt{}) : SortLI{} [function{}(), total{}()]",
    );
    let (sort, role, symbol, reason) = role_misfit(&source);
    assert_eq!(
        (sort.as_str(), role.as_str(), symbol.as_str()),
        ("SortLI", "unit", "dotLI")
    );
    assert!(reason.contains("takes 1 argument"), "{reason}");
}

#[test]
fn concat_with_a_non_collection_operand_is_refused() {
    let source = with(
        CONCAT,
        "symbol liConcat{}(SortLI{}, SortInt{}) : SortLI{} [function{}(), total{}()]",
    );
    let (sort, role, symbol, reason) = role_misfit(&source);
    assert_eq!(
        (sort.as_str(), role.as_str(), symbol.as_str()),
        ("SortLI", "concat", "liConcat")
    );
    assert!(
        reason.contains("argument 2") && reason.contains("SortInt"),
        "{reason}"
    );
}

#[test]
fn concat_of_another_result_sort_is_refused() {
    let source = with(
        CONCAT,
        "symbol liConcat{}(SortLI{}, SortLI{}) : SortKItem{} [function{}(), total{}()]",
    );
    let (sort, role, symbol, reason) = role_misfit(&source);
    assert_eq!(
        (sort.as_str(), role.as_str(), symbol.as_str()),
        ("SortLI", "concat", "liConcat")
    );
    assert!(reason.contains("result sort SortKItem"), "{reason}");
}

#[test]
fn role_symbol_with_sort_parameters_is_refused() {
    let source = with(
        ELEMENT,
        "symbol liItem{S}(SortInt{}) : SortLI{} [function{}(), total{}()]",
    );
    let (sort, role, symbol, reason) = role_misfit(&source);
    assert_eq!(
        (sort.as_str(), role.as_str(), symbol.as_str()),
        ("SortLI", "element", "liItem")
    );
    assert!(reason.contains("sort parameter"), "{reason}");
}

/// `SET.union` states a coherent theory (idempotent union), but not the one k-rust builds for a
/// set's concatenation, so the hook contradicts the role.
#[test]
fn set_concat_hooked_union_is_refused() {
    let source = WELL_SORTED
        .replace(r#"hook{}("LIST.List")"#, r#"hook{}("SET.Set")"#)
        .replace(
            CONCAT,
            r#"hooked-symbol liConcat{}(SortLI{}, SortLI{}) : SortLI{}
    [function{}(), total{}(), hook{}("SET.union")]"#,
        );
    let (sort, role, symbol, reason) = role_misfit(&source);
    assert_eq!(
        (sort.as_str(), role.as_str(), symbol.as_str()),
        ("SortLI", "concat", "liConcat")
    );
    assert!(
        reason.contains("SET.union") && reason.contains("SET.concat"),
        "{reason}"
    );
}

/// The sort's keys state no sentence of their own (kk:t794-collection-sort-keys): a symbol they
/// name that carries no hook loads as a plain symbol, and its application builds no list. With
/// no symbol at the sort hooked with a role's hook, every role is unwritten, the unit first.
#[test]
fn hookless_named_roles_load_as_plain_symbols() {
    let definition = internalize(WELL_SORTED).expect("well-sorted hookless roles should load");
    let item = internal_term(&definition, r#"liItem{}(\dv{SortInt{}}("1"))"#);
    assert!(
        matches!(item.kind(), TermKind::Application { .. }),
        "{:?}",
        item.kind()
    );
    let unwritten = definition.unwritten_collection_roles();
    let [collection] = unwritten.as_slice() else {
        panic!("{unwritten:?}");
    };
    assert_eq!(&*collection.sort, "SortLI");
    assert_eq!(collection.role, CollectionRole::Unit);
    assert_eq!(&*collection.symbol, "dotLI");
    assert!(collection.builders.is_empty(), "{collection:?}");
}

/// Beside the named, unhooked symbols, symbols at the sort hooked with each role's hook play the
/// roles: they build the list and write it, the named ones stay plain, and no role is unwritten.
#[test]
fn the_symbols_hooked_with_the_roles_play_them_whatever_the_keys_name() {
    let source = with(
        CONCAT,
        &format!(
            "{CONCAT}\n  {}\n  {}\n  {}",
            r#"hooked-symbol hUnit{}() : SortLI{} [function{}(), total{}(), hook{}("LIST.unit")]"#,
            r#"hooked-symbol hItem{}(SortInt{}) : SortLI{} [function{}(), total{}(), hook{}("LIST.element")]"#,
            r#"hooked-symbol hConcat{}(SortLI{}, SortLI{}) : SortLI{} [function{}(), total{}(), hook{}("LIST.concat")]"#,
        ),
    );
    let definition = internalize(&source).expect("the definition should load");
    let hooked = internal_term(&definition, r#"hItem{}(\dv{SortInt{}}("1"))"#);
    assert!(
        matches!(hooked.kind(), TermKind::List { .. }),
        "{:?}",
        hooked.kind()
    );
    let named = internal_term(&definition, r#"liItem{}(\dv{SortInt{}}("1"))"#);
    assert!(
        matches!(named.kind(), TermKind::Application { .. }),
        "{:?}",
        named.kind()
    );
    let unwritten = definition.unwritten_collection_roles();
    assert!(unwritten.is_empty(), "{unwritten:?}");
}

/// With only the element hooked `LIST.element`, the unit is unwritten, and the hooked element
/// is the one builder of the sort's values.
#[test]
fn a_role_no_symbol_is_hooked_with_is_unwritten() {
    let source = with(
        ELEMENT,
        r#"hooked-symbol liItem{}(SortInt{}) : SortLI{} [function{}(), total{}(), hook{}("LIST.element")]"#,
    );
    let definition = internalize(&source).expect("the definition should load");
    let unwritten = definition.unwritten_collection_roles();
    let [collection] = unwritten.as_slice() else {
        panic!("{unwritten:?}");
    };
    assert_eq!(collection.role, CollectionRole::Unit);
    let builders: Vec<&str> = collection.builders.iter().map(|name| &**name).collect();
    assert_eq!(builders, ["liItem"]);
}

/// A role symbol declared `constructor` has the hooked collection sort as its result sort,
/// which no constructor may have; the combination never loads, whichever check refuses it.
#[test]
fn a_constructor_role_symbol_is_refused() {
    let source = with(
        UNIT,
        "symbol dotLI{}() : SortLI{} [constructor{}(), functional{}()]",
    );
    let result = internalize(&source);
    assert!(
        matches!(
            result,
            Err(DefinitionError::Verification(_) | DefinitionError::CollectionRoleMisfit { .. })
        ),
        "a constructor unit symbol must be refused as a constructor of a hooked sort or as a \
         role misfit: {:?}",
        result.err()
    );
}

/// The refusal names the role symbol where its declaration was written, not where another
/// declaration of the collection was.
#[test]
fn the_refusal_carries_the_role_symbols_written_position() {
    const SOURCE: &str = "org'Stop'kframework'Stop'attributes'Stop'Source{}";
    const LOCATION: &str = "org'Stop'kframework'Stop'attributes'Stop'Location{}";
    let located = |line: u32| {
        format!(r#"{SOURCE}("Source(/p/role.k)"), {LOCATION}("Location({line},18,{line},40)")"#)
    };
    let source = with(
        UNIT,
        &format!(
            "symbol dotLI{{}}(SortInt{{}}) : SortLI{{}} [function{{}}(), total{{}}(), {}]",
            located(6)
        ),
    )
    .replace(
        ELEMENT,
        &format!(
            "symbol liItem{{}}(SortInt{{}}) : SortLI{{}} [function{{}}(), total{{}}(), {}]",
            located(7)
        ),
    );
    match internalize(&source) {
        Err(DefinitionError::CollectionRoleMisfit {
            symbol, position, ..
        }) => {
            assert_eq!(symbol, "dotLI");
            assert_eq!(position.as_deref(), Some("/p/role.k:6:18"));
        }
        Ok(_) => panic!("the definition loaded"),
        Err(error) => panic!("the definition was refused for another reason: {error}"),
    }
}

/// `WELL_SORTED` with each role symbol hooked with its role's hook, and the sort's keys `keys`.
fn hooked_roles(keys: &str) -> String {
    WELL_SORTED
        .replace(
            "unit{}(dotLI{}()), element{}(liItem{}()), concat{}(liConcat{}())",
            keys,
        )
        .replace(
            UNIT,
            r#"hooked-symbol dotLI{}() : SortLI{} [function{}(), total{}(), hook{}("LIST.unit")]"#,
        )
        .replace(
            ELEMENT,
            r#"hooked-symbol liItem{}(SortInt{}) : SortLI{} [function{}(), total{}(), hook{}("LIST.element")]"#,
        )
        .replace(
            CONCAT,
            r#"hooked-symbol liConcat{}(SortLI{}, SortLI{}) : SortLI{} [function{}(), total{}(), hook{}("LIST.concat")]"#,
        )
}

/// A list sort whose declaration names its element and concatenation and carries no `unit{}()`
/// key is a valid text, and the key states no sentence (kk:t794-collection-sort-keys): it loads,
/// its unit the symbol at the sort hooked `LIST.unit`, which builds the empty list, as with the
/// key written: the text means what it means with the key, so the sort is not reported. The
/// same sort with the key written loads alike; the two texts differ in the key alone.
#[test]
fn a_collection_sort_without_a_unit_key_loads_its_unit_by_the_hook() {
    for keys in [
        "element{}(liItem{}()), concat{}(liConcat{}())",
        "unit{}(dotLI{}()), element{}(liItem{}()), concat{}(liConcat{}())",
    ] {
        let loaded = internalize(&hooked_roles(keys)).expect("the list sort should load");
        let unit = internal_term(&loaded, "dotLI{}()");
        assert!(
            matches!(unit.kind(), TermKind::List { .. }),
            "{keys}: {:?}",
            unit.kind()
        );
        assert!(
            loaded.collection_sorts_without_a_unit().is_empty(),
            "{keys}"
        );
        assert!(loaded.unwritten_collection_roles().is_empty(), "{keys}");
    }
}

/// Without the key, and with no symbol at the sort hooked `LIST.unit` or with two, the sort has
/// no one symbol to build its unit with. The text is still valid, so it loads, the sort with no
/// collection, and is reported with the hook and the symbols so hooked, for a host to answer:
/// `dotLI{}()` then builds no list. The causes: the first text differs from the one of
/// [`a_collection_sort_without_a_unit_key_loads_its_unit_by_the_hook`] in the unit symbol's hook
/// alone, the second in a second symbol hooked `LIST.unit` alone.
#[test]
fn a_collection_sort_without_a_unit_key_or_one_hooked_unit_loads_and_is_reported() {
    let without_key = hooked_roles("element{}(liItem{}()), concat{}(liConcat{}())");
    let hooked_unit =
        r#"hooked-symbol dotLI{}() : SortLI{} [function{}(), total{}(), hook{}("LIST.unit")]"#;
    let none_hooked = without_key.replace(hooked_unit, UNIT);
    let two_hooked = without_key.replace(
        hooked_unit,
        &format!(
            "{hooked_unit}\n  hooked-symbol dotLI2{{}}() : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}(\"LIST.unit\")]"
        ),
    );
    for (source, hooked) in [
        (none_hooked, &[][..]),
        (two_hooked, &["dotLI", "dotLI2"][..]),
    ] {
        let loaded = internalize(&source).expect("a valid text should load");
        let reported = loaded.collection_sorts_without_a_unit();
        assert_eq!(
            reported
                .iter()
                .map(|(sort, unresolved)| (
                    &**sort,
                    unresolved.hook.as_str(),
                    unresolved
                        .hooked
                        .iter()
                        .map(|name| &**name)
                        .collect::<Vec<_>>()
                ))
                .collect::<Vec<_>>(),
            [("SortLI", "LIST.unit", hooked.to_vec())]
        );
        let unit = internal_term(&loaded, "dotLI{}()");
        assert!(
            !matches!(unit.kind(), TermKind::List { .. }),
            "{:?}",
            unit.kind()
        );
    }
}
