//! kore-syntax.md's validity conditions, read from the written text (`kore::validity`).

use k_rust_kore::kore::parser::parse_definition;
use k_rust_kore::kore::validity::{Condition, first_violation, violations};

fn first(text: &str) -> Option<(Condition, String, Option<usize>)> {
    let definition = parse_definition(text).unwrap();
    first_violation(&definition)
        .map(|violation| (violation.condition, violation.module, violation.sentence))
}

/// kk:t412-ill-sorted-application's text: `f(c())` where `f` asks for `SortA` and `c()` is of
/// `SortC`, in its one axiom (sentence 6 of the module). It names no theory.
#[test]
fn t412s_text_breaks_pattern_condition_1b_at_its_axiom() {
    let text = include_str!(
        "../../../krs/semantics/kore/texts/t412-ill-sorted-application/t412-ill-sorted-application.kore"
    );
    let definition = parse_definition(text).unwrap();
    let violation = first_violation(&definition).expect("t412's text is invalid");
    assert_eq!(violation.condition, Condition::ArgumentSort);
    assert_eq!(
        violation.condition.entry(),
        "kk:t412-ill-sorted-application"
    );
    assert_eq!(violation.sentence, Some(6), "{violation:?}");
    assert!(violation.message.contains("Lblf"), "{violation:?}");
}

/// kk:t413-inj-no-subsort-pair's text applies `inj{SortA, SortB}` with no subsort pair: a valid
/// text, which the validity conditions must not refuse.
#[test]
fn t413s_text_is_valid() {
    let text = include_str!(
        "../../../krs/semantics/kore/texts/t413-inj-no-subsort-pair/t413-inj-no-subsort-pair.kore"
    );
    assert_eq!(violations(&parse_definition(text).unwrap()), []);
}

/// Each ill-sorted variant, as the backend's load also refuses it: an argument of another sort
/// (1b), another number of arguments (1b), another number of sort arguments (1a), a sort in a
/// pattern at another number of arguments (pattern 2), and a connective's operand of another
/// sort (4). (A sort at another number of arguments in a declaration's signature is definition
/// 2b's, kk:t416, as n25-sort-arity is.)
#[test]
fn each_ill_sorted_variant_is_refused_with_its_condition() {
    let cases = [
        (
            include_str!("fixtures/validity/ctor.kore"),
            Condition::ArgumentSort,
        ),
        (
            include_str!("fixtures/validity/ctor-arity.kore"),
            Condition::ArgumentCount,
        ),
        (
            include_str!("fixtures/validity/ctor-params.kore"),
            Condition::SortArgumentCount,
        ),
        (
            include_str!("fixtures/validity/ctor-sortparam.kore"),
            Condition::SortArity,
        ),
        (
            include_str!("fixtures/validity/ctor-connective.kore"),
            Condition::OperandSort,
        ),
    ];
    for (text, condition) in cases {
        let found = first(text).expect("invalid");
        assert_eq!(found.0, condition, "{text}");
    }
}

/// Every module is checked in its own scope: B applies `a`, which A declares, without importing
/// A, so `a` is undeclared there, though C, which imports A, applies it validly. A text whose
/// selected module is valid is invalid all the same.
#[test]
fn every_module_is_checked_in_its_own_scope() {
    let definition = parse_definition(include_str!("fixtures/validity/scopes.kore")).unwrap();
    let found = violations(&definition);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].condition, Condition::UndeclaredHead);
    assert_eq!(
        (found[0].module.as_str(), found[0].sentence),
        ("B", Some(2))
    );
    assert_eq!(found[0].condition.entry(), "kk:t417-undeclared-use");
}

/// A name declared twice (definition condition 3) is kk:t414-duplicate-declaration's, at the
/// second declaration.
#[test]
fn a_name_declared_twice_is_refused_at_its_second_declaration() {
    let found = first(include_str!("fixtures/validity/duplicate.kore")).expect("invalid");
    assert_eq!(
        found,
        (Condition::IdenticalDuplicate, "D".to_owned(), Some(2))
    );
    assert_eq!(
        Condition::IdenticalDuplicate.entry(),
        "kk:t414-duplicate-declaration"
    );
    assert!(Condition::IdenticalDuplicate.definite());
}

/// One name for a symbol and an alias (definition condition 3) has no meaning: both are applied
/// by the one application production, so an application of the name applies neither in
/// particular. One name for a sort and a symbol or alias keeps a definite theory, sorts and
/// symbols being separate sets of the signature (kk:t414-duplicate-declaration, (3)). A sort
/// declared first does not hide the symbol and alias pair after it.
#[test]
fn a_symbol_and_an_alias_of_one_name_have_no_meaning() {
    let text = |declarations: &str| {
        format!(
            "[]\nmodule M\n  sort SortS{{}} []\n  symbol Lblb{{}}() : SortS{{}} []\n{declarations}endmodule []\n"
        )
    };
    let symbol = "  symbol Lbla{}() : SortS{} []\n";
    let alias = "  alias Lbla{}() : SortS{} where Lbla{}() := Lblb{}() []\n";
    let sort = "  sort Lbla{} []\n";
    for declarations in [format!("{symbol}{alias}"), format!("{alias}{symbol}")] {
        let (condition, ..) = first(&text(&declarations)).expect("invalid");
        assert_eq!(condition, Condition::NameSharedBySymbolAndAlias);
        assert_eq!(condition.entry(), "kk:t414-duplicate-declaration");
        assert!(!condition.definite());
    }
    for declarations in [format!("{sort}{symbol}"), format!("{alias}{sort}")] {
        let (condition, ..) = first(&text(&declarations)).expect("invalid");
        assert_eq!(condition, Condition::NameSharedAcrossCategories);
        assert!(condition.definite());
    }
    let found: Vec<Condition> =
        violations(&parse_definition(&text(&format!("{sort}{symbol}{alias}"))).unwrap())
            .into_iter()
            .map(|violation| violation.condition)
            .collect();
    assert!(
        found.contains(&Condition::NameSharedBySymbolAndAlias),
        "{found:?}"
    );
}

/// Two declarations of one name are the same declaration when they declare the same: the same
/// number of sort parameters, the same argument and result sorts and, for an alias, the same two
/// sides, up to the names of the sort parameters and of the alias's variables, whatever their
/// attributes (kk:t414-duplicate-declaration (3)). The order of the parameters is part of it.
#[test]
fn the_same_declaration_is_the_same_up_to_its_parameter_names_and_attributes() {
    let condition = |first: &str, second: &str| {
        let text = format!(
            "[]\nmodule M\n  sort SortA{{}} []\n  sort SortB{{}} []\n{first}\n{second}\nendmodule []\n"
        );
        first_violation(&parse_definition(&text).unwrap())
            .expect("a name is declared twice")
            .condition
    };
    let same = [
        // Attributes only.
        (
            "  symbol Lblf{}(SortA{}) : SortB{} [functional{}()]",
            "  symbol Lblf{}(SortA{}) : SortB{} []",
        ),
        // Parameter names only.
        (
            "  symbol Lblg{S, T}(S) : T []",
            "  symbol Lblg{X, Y}(X) : Y []",
        ),
        ("  sort SortC{S} []", "  sort SortC{T} [unit{}()]"),
        // Hooked or not: the signature is the same.
        (
            "  hooked-symbol Lblf{}(SortA{}) : SortB{} [hook{}(\"X.f\")]",
            "  symbol Lblf{}(SortA{}) : SortB{} []",
        ),
        // An alias whose parameters and variables are named otherwise.
        (
            "  alias Lblh{S}(S) : S where Lblh{S}(V:S) := \\and{S}(V:S, V:S) []",
            "  alias Lblh{T}(T) : T where Lblh{T}(W:T) := \\and{T}(W:T, W:T) [x{}()]",
        ),
        // An inner binder that reuses the left side's name shadows it in its body only, so
        // renaming the left side's X to Y reaches only the X it binds.
        (
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\exists{SortA{}}(X:SortA{}, X:SortA{})) []",
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(Y:SortA{}) := \\and{SortA{}}(Y:SortA{}, \\exists{SortA{}}(X:SortA{}, X:SortA{})) []",
        ),
        // Inner binders named otherwise.
        (
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\exists{SortA{}}(Z:SortA{}, Z:SortA{})) []",
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\exists{SortA{}}(W:SortA{}, W:SortA{})) []",
        ),
        // A \mu or \nu binder renames as \exists does, and a set variable it binds leaves an
        // element variable of the same name and sort to the left side.
        (
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\mu{}(@X:SortA{}, @X:SortA{})) []",
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\mu{}(@Y:SortA{}, @Y:SortA{})) []",
        ),
        (
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\nu{}(@Z:SortA{}, @Z:SortA{})) []",
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\nu{}(@W:SortA{}, @W:SortA{})) []",
        ),
    ];
    for (first, second) in same {
        let found = condition(first, second);
        assert_eq!(found, Condition::IdenticalDuplicate, "{first} / {second}");
        assert!(found.definite());
    }
    let differing = [
        // The parameters permuted: f{S, T}(S) : T and f{T, S}(S) : T.
        (
            "  symbol Lblg{S, T}(S) : T []",
            "  symbol Lblg{T, S}(S) : T []",
        ),
        (
            "  symbol Lblf{}(SortA{}) : SortB{} []",
            "  symbol Lblf{}(SortB{}) : SortB{} []",
        ),
        (
            "  alias Lblh{S}(S) : S where Lblh{S}(V:S) := \\and{S}(V:S, V:S) []",
            "  alias Lblh{S}(S) : S where Lblh{S}(V:S) := \\or{S}(V:S, V:S) []",
        ),
        // An element variable and a set variable are not renamings of each other.
        (
            "  alias Lblk{S}(S) : S where Lblk{S}(X:S) := X:S []",
            "  alias Lblk{S}(S) : S where Lblk{S}(@X:S) := @X:S []",
        ),
        // The inner binder's body names the left side's variable in one and its own in the other.
        (
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\exists{SortA{}}(Z:SortA{}, X:SortA{})) []",
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\exists{SortA{}}(X:SortA{}, X:SortA{})) []",
        ),
        // Binders of different sorts are not renamings of each other.
        (
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\exists{SortA{}}(Z:SortA{}, \\top{SortA{}}())) []",
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\exists{SortA{}}(Z:SortB{}, \\top{SortA{}}())) []",
        ),
        // A set variable binder does not bind an element variable of its name and sort: the
        // body names the left side's X in one and the bound @X in the other.
        (
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\mu{}(@X:SortA{}, X:SortA{})) []",
            "  alias Lblf{}(SortA{}) : SortA{} where Lblf{}(X:SortA{}) := \\and{SortA{}}(X:SortA{}, \\mu{}(@X:SortA{}, @X:SortA{})) []",
        ),
    ];
    for (first, second) in differing {
        let found = condition(first, second);
        assert_eq!(found, Condition::DifferingDuplicate, "{first} / {second}");
        assert!(!found.definite());
    }
}

/// The walk keeps its own stack: a pattern far deeper than the thread's stack would allow a
/// recursive walk is checked, and its one violation, at the bottom, is found.
#[test]
fn a_deep_pattern_is_checked_on_the_callers_stack() {
    let depth = 200_000;
    let pattern = format!(
        "{}c{{}}(){}",
        "\\not{SortA{}}(".repeat(depth),
        ")".repeat(depth)
    );
    let text = format!(
        "[] module M sort SortA{{}} [] sort SortC{{}} [] symbol c{{}}() : SortC{{}} [] axiom{{}} {pattern} [] endmodule []"
    );
    let definition = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || parse_definition(&text).unwrap())
        .unwrap()
        .join()
        .unwrap();
    let found = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let found = first_violation(&definition);
            std::mem::forget(definition);
            found
        })
        .unwrap()
        .join()
        .unwrap()
        .expect("invalid");
    assert_eq!(found.condition, Condition::OperandSort);
}

/// KRS's malformed texts, each refused naming the entry the family rules it under
/// (krs/semantics/kore/README.md's table of malformed texts).
#[test]
fn each_malformed_text_names_its_entry() {
    let malformed = [
        ("n20-arity", "kk:t412-ill-sorted-application"),
        ("n20-arity-count", "kk:t412-ill-sorted-application"),
        ("n20-arity-sorts", "kk:t412-ill-sorted-application"),
        ("n21-connective-operand", "kk:t412-ill-sorted-application"),
        ("n22-ill-unimported", "kk:t412-ill-sorted-application"),
        ("n23-dup-symbol", "kk:t414-duplicate-declaration"),
        ("n23-dup-sort", "kk:t414-duplicate-declaration"),
        ("n23-name-shared", "kk:t414-duplicate-declaration"),
        ("n23-dup-unimported", "kk:t414-duplicate-declaration"),
        ("n23-dup-module", "kk:t414-duplicate-declaration"),
        ("n24-import-undefined", "kk:t415-import-order"),
        ("n24-import-after-sentence", "kk:t415-import-order"),
        ("n25-sort-undeclared", "kk:t416-undeclared-in-scope"),
        ("n25-hooked-out-of-scope", "kk:t416-undeclared-in-scope"),
        ("n25-sort-arity", "kk:t416-undeclared-in-scope"),
        ("n26-sortvar-repeated", "kk:t414-duplicate-declaration"),
        ("n27-param-repeated", "kk:t414-duplicate-declaration"),
        ("n28-sortvar-unlisted", "kk:t418-variable-binding"),
        ("n29-binder-sort", "kk:t418-variable-binding"),
        ("n30-sort-arity", "kk:t412-ill-sorted-application"),
        ("n31-symbol-out-of-scope", "kk:t417-undeclared-use"),
        ("n31-sort-undeclared", "kk:t417-undeclared-use"),
        ("n32-alias-lhs-repeated", "kk:t419-alias-sentence"),
        ("n32-alias-lhs-sorts", "kk:t419-alias-sentence"),
        ("n32-alias-result-sort", "kk:t419-alias-sentence"),
        ("n32-alias-free-variable", "kk:t419-alias-sentence"),
    ];
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore");
    let mut mismatches = Vec::new();
    for (name, entry) in malformed {
        let path = root.join(format!("malformed/{name}/{name}.kore"));
        let text = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{name}: {error}"));
        let definition = parse_definition(&text).unwrap_or_else(|error| panic!("{name}: {error}"));
        match first_violation(&definition) {
            Some(violation) if violation.condition.entry() == entry => {}
            found => mismatches.push(format!("{name}: expected {entry}, found {found:?}")),
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

/// The family's own texts, kk:t414 to kk:t419: each is refused naming its entry.
#[test]
fn each_family_text_names_its_own_entry() {
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../krs/semantics/kore/texts");
    for id in [
        "t414-duplicate-declaration",
        "t415-import-order",
        "t416-undeclared-in-scope",
        "t417-undeclared-use",
        "t418-variable-binding",
        "t419-alias-sentence",
    ] {
        let text = std::fs::read_to_string(root.join(format!("{id}/{id}.kore"))).unwrap();
        let violation = first_violation(&parse_definition(&text).unwrap())
            .unwrap_or_else(|| panic!("{id} is invalid"));
        assert_eq!(
            violation.condition.entry(),
            format!("kk:{id}"),
            "{id}: {violation:?}"
        );
    }
}

/// The first violation is chosen by the rank of its entry, not the order of the text: a text
/// whose axiom is ill-sorted (kk:t412) and whose last sentence declares a sort twice (kk:t414)
/// is refused for the duplicate.
#[test]
fn the_first_violation_is_chosen_by_entry_rank() {
    let text = "[] module M sort SortA{} [] sort SortB{} [] symbol a{}() : SortA{} [] symbol f{}(SortB{}) : SortB{} [] axiom{} f{}(a{}()) [] sort SortA{} [] endmodule []";
    let violation = first_violation(&parse_definition(text).unwrap()).unwrap();
    assert_eq!(violation.condition.entry(), "kk:t414-duplicate-declaration");
}

/// The declarations of kk:t691-assoc-chain's measurement: sorts S and U, constants a : S and
/// u : U, a nullary p : S, and the binary cat(S, S) : S.
const ASSOC_SIGNATURE: &str = "sort S{} [] sort U{} [] symbol a{}() : S{} [] symbol u{}() : U{} [] symbol p{}() : S{} [] symbol cat{}(S{}, S{}) : S{} []";

/// An associative application with no operand parses, as the grammar admits it
/// (`kore-syntax.md`:168-169, 212-213), and validity refuses it: the fold of no operand stands
/// for no pattern (kk:t691-assoc-chain (1)(f)), at a binary head and at a nullary one alike, in a
/// definition's axiom and in a pattern read against a module.
#[test]
fn an_associative_application_with_no_operand_parses_and_is_no_pattern() {
    for (form, head) in [
        ("left", "cat"),
        ("right", "cat"),
        ("left", "p"),
        ("right", "p"),
    ] {
        let pattern = format!("\\{form}-assoc{{}}({head}{{}}())");
        let text = format!(
            "[] module M {ASSOC_SIGNATURE} axiom{{}} \\equals{{S{{}}, S{{}}}}({pattern}, a{{}}()) [] endmodule []"
        );
        let definition = parse_definition(&text).expect("no operand parses");
        let violation = first_violation(&definition).expect("no operand is no pattern");
        assert_eq!(
            violation.condition,
            Condition::AssociativeNoOperand,
            "{pattern}"
        );
        assert_eq!(violation.condition.entry(), "kk:t691-assoc-chain");
        assert_eq!(violation.sentence, Some(6), "{violation:?}");
        assert!(
            violation
                .message
                .contains("an associative application with no operands is no pattern (kk:t691-assoc-chain (1)(f))"),
            "{violation:?}"
        );
        assert!(violation.message.contains(head), "{violation:?}");
        assert_eq!(
            violations(&definition).len(),
            1,
            "{pattern}: no other condition is read of a fold that is not there"
        );

        let read = k_rust_kore::kore::validity::read_pattern(
            &parse_definition(&format!("[] module M {ASSOC_SIGNATURE} endmodule []")).unwrap(),
            "M",
            &k_rust_kore::kore::parser::parse_pattern(&pattern).expect("no operand parses"),
        )
        .unwrap();
        assert_eq!(read.sort, None, "{pattern}");
        assert_eq!(
            read.violation.map(|violation| violation.condition),
            Some(Condition::AssociativeNoOperand),
            "{pattern}"
        );
    }
}

/// One operand or more is unchanged: one stands for the operand itself, of its own sort, which
/// need not be the head's (kk:t691-assoc-chain (1)(e)); two or more for the chain, whose every
/// application meets condition 1b ((1)(a), (b), (2)).
#[test]
fn an_associative_application_with_operands_reads_as_its_chain() {
    let definition =
        parse_definition(&format!("[] module M {ASSOC_SIGNATURE} endmodule []")).unwrap();
    for (pattern, sort) in [
        (r"\left-assoc{}(cat{}(a{}()))", "S"),
        (r"\right-assoc{}(cat{}(u{}()))", "U"),
        (r"\left-assoc{}(cat{}(a{}(), a{}()))", "S"),
        (r"\right-assoc{}(cat{}(a{}(), a{}(), a{}()))", "S"),
    ] {
        let read = k_rust_kore::kore::validity::read_pattern(
            &definition,
            "M",
            &k_rust_kore::kore::parser::parse_pattern(pattern).unwrap(),
        )
        .unwrap();
        assert_eq!(read.violation, None, "{pattern}");
        assert_eq!(
            read.sort,
            Some(k_rust_kore::kore::ast::Sort::Application {
                name: sort.to_owned(),
                arguments: Vec::new()
            }),
            "{pattern}"
        );
    }
}
