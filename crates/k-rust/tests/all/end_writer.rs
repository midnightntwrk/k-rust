//! The writing convention of a conditioned end (`krs/semantics/kore/SCHEMA.md` 2.3, "The writing
//! convention", W1 to W3), as a `final` search writes its finals (`k_rust_backend::end_writer`):
//! the finals of each run, in the normal form of a conditioned end, are the end the convention
//! writes, in its normal form. The catalogue's t423 and the controls c13 and c24 are read from
//! the catalogue; the others are small hand-written texts.

use std::fs;
use std::path::{Path, PathBuf};

use k_rust::{
    backend::{
        Backend, BackendOptions, KoreSearchResponse, ReadingModeArg, SearchRequest, SearchTypeArg,
    },
    k_rust_backend::{
        definition::{BackendDefinition, DefinitionError},
        rule::{AxiomError, NextNotEntailed},
        session::BackendSession,
    },
    kore::{
        ast::{Pattern, Sort},
        canonical::CollectionLaws,
        end_form::normalize_end,
        parser::{parse_definition, parse_pattern},
        printer::Printer,
    },
};

const MAX_DEPTH: u64 = 20;

#[path = "../support/kore_root.rs"]
mod kore_root;

fn catalogue() -> PathBuf {
    kore_root::kore_root()
}

/// The finals of a default-mode `final` search of `start` in `module` of `text`, below the depth
/// bound (a state cut at the bound is no final), in the normal form of a conditioned end, beside
/// `written`'s normal form.
fn ends(text: &str, module: &str, start: &str, written: &[&str]) -> (Vec<String>, Vec<String>) {
    let definition = parse_definition(text).expect("the text parses");
    let laws = CollectionLaws::of(&definition);
    let loaded = BackendDefinition::internalize(&definition, module).expect("the text loads");
    let mut backend = Backend::from_session(
        BackendSession::with_definition(loaded),
        BackendOptions::DEFAULT,
        None,
    )
    .expect("a backend");
    let start = parse_pattern(start).expect("the start parses");
    let request = SearchRequest {
        search_type: SearchTypeArg::Final,
        max_depth: Some(MAX_DEPTH),
        max_breadth: Some(100),
        reading_mode: ReadingModeArg::Default,
        ..SearchRequest::new(start.clone())
    };
    let response: KoreSearchResponse = backend.search_kore(request).expect("the search runs");
    let finals: Vec<Pattern> = response
        .states
        .iter()
        .filter(|state| state.depth < MAX_DEPTH)
        .map(|state| state.state.clone())
        .collect();
    let written: Vec<Pattern> = written
        .iter()
        .map(|pattern| parse_pattern(pattern).expect("the written end parses"))
        .collect();
    let sort = sort_of(&written[0]);
    let print = |patterns: Vec<Pattern>| -> Vec<String> {
        let mut printed: Vec<String> = patterns
            .iter()
            .map(|pattern| Printer::compact().print_pattern(pattern))
            .collect();
        printed.sort();
        printed
    };
    (
        print(
            normalize_end(&sort, &finals, &start, &laws).expect("krust's finals are the start's"),
        ),
        print(
            normalize_end(&sort, &written, &start, &laws)
                .expect("the written finals are the start's"),
        ),
    )
}

fn sort_of(pattern: &Pattern) -> Sort {
    match pattern {
        Pattern::And { sort, .. } => sort.clone(),
        Pattern::Application { .. } => Sort::Application {
            name: "SortS".into(),
            arguments: Vec::new(),
        },
        other => panic!("no written final of this form here: {other:?}"),
    }
}

fn file(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The written finals of a control's `end.toml` that a default-mode run ends in, and its module:
/// its one `[[end]]` block's finals, or, where that end is open on a registry-decided point (the
/// end of a run that takes no reading), the finals of its `[default_end]`, the end under the
/// registry's defaults, which a default-mode run takes.
fn control(name: &str) -> (String, String, String, Vec<String>) {
    let directory = catalogue().join("native/controls").join(name);
    let end: toml::Table = file(&directory.join("end.toml")).parse().unwrap();
    let module = end["module"].as_str().unwrap().to_owned();
    let block = &end["end"].as_array().unwrap()[0];
    let written = block
        .get("finals")
        .or_else(|| {
            end.get("default_end")
                .and_then(|default| default.get("finals"))
        })
        .unwrap_or_else(|| panic!("{name}: no finals a default-mode run ends in"));
    let finals = written
        .as_array()
        .unwrap()
        .iter()
        .map(|final_| final_.as_str().unwrap().to_owned())
        .collect();
    (
        file(&directory.join(format!("{name}.kore"))),
        module,
        file(&directory.join("start.kore")),
        finals,
    )
}

/// W1, the controls c13 and c24: the state a residual function application, the rule's left side
/// `d` a constant it may or may not be. The match is not taken on the residual's instances outside
/// `d`, so the final is the residual cut by `d`, `\and(f(c), \not(d))`, not by the stronger
/// `\not(\equals(d, f(c)))`; its definedness is not written.
#[test]
fn an_untaken_match_cuts_the_state_by_the_left_side() {
    for name in ["c13-t13-uncovered", "c24-self-equation"] {
        let (text, module, start, finals) = control(name);
        let finals = finals.iter().map(String::as_str).collect::<Vec<_>>();
        let (krust, written) = ends(&text, &module, &start, &finals);
        assert_eq!(krust, written, "{name}");
    }
}

/// W1 and W2, t423: the start b beside the one rule a => c, the theory deciding neither that a and
/// b denote one element nor that they denote two. The untaken match leaves b cut by a; the taken
/// one gives c under `\ceil(\and(a, b))`, that the start meets a, never `\equals(a, b)`. c's own
/// step meets a again, which the stated apartness of a and c refutes, so c's final carries no
/// cut by a: the ruled end of entry.toml.
#[test]
fn a_taken_match_holds_where_the_start_meets_the_left_side() {
    let directory = catalogue().join("texts/t423-unstated-fact-conditional-end");
    let text = file(&directory.join("t423-unstated-fact-conditional-end.kore"));
    let start = file(&directory.join("start.kore"));
    let (krust, written) = ends(
        &text,
        "T423-UNSTATED-FACT-CONDITIONAL-END",
        &start,
        &[
            r"\and{SortS{}}(Lblb{}(), \not{SortS{}}(Lbla{}()))",
            r"\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lbla{}(), Lblb{}())))",
        ],
    );
    assert_eq!(krust, written);
}

/// t421: the axiom `\implies(a, \next(b))` beside the rewrite axiom a => b, a and b stated to
/// denote one element each and to share none. The `\implies` axiom is no rule; it states what
/// a => b states, which gives a its one step, so the theory has the models it has without it,
/// and the run from a ends in b alone: the ruled end of entry.toml.
#[test]
fn a_next_axiom_a_rewrite_axiom_states_adds_no_step() {
    let directory = catalogue().join("texts/t421-next-control");
    let text = file(&directory.join("t421-next-control.kore"));
    let start = file(&directory.join("start.kore"));
    let (krust, written) = ends(&text, "T421-NEXT-CONTROL", &start, &[r"Lblb{}()"]);
    assert_eq!(krust, written);
}

/// t421's control and a variant: a next axiom no rewrite axiom states for every element of its
/// left side may leave the theory with fewer models, or none, so the load refuses it. Without
/// the rewrite axiom the closure denies a every successor; beside a rewrite axiom of a smaller
/// number at the sort, a => b's guard may cut a.
const NEXT_CONTROL: &str = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} []
  symbol Lblb{}() : SortS{} []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblb{}())) []
  axiom{} \implies{SortS{}} (Lbla{}(), \next{SortS{}} (Lblb{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblb{}())) []
";

#[test]
fn a_next_axiom_no_rewrite_axiom_states_is_refused() {
    let competitor = r#"
  axiom{} \rewrites{SortS{}} (Lbla{}(), Lblb{}()) []
  axiom{} \rewrites{SortS{}} (Lbla{}(), Lbla{}()) [priority{}("10")]
"#;
    for (rules, why) in [
        ("", NextNotEntailed::NoRewriteAxiom),
        (competitor, NextNotEntailed::Competitor),
    ] {
        let text = format!("{NEXT_CONTROL}{rules}endmodule []\n");
        let definition = parse_definition(&text).expect("the text parses");
        let refusal = BackendDefinition::internalize(&definition, "M")
            .expect_err("the load refuses the next axiom");
        assert!(
            matches!(
                refusal,
                DefinitionError::Axiom(AxiomError::NextNotEntailed(found)) if found == why
            ),
            "{why:?}: {refusal}"
        );
    }
}

/// W1 and W2 where the left side has a variable: the untaken match cuts the state by every
/// instance of the left side, its variable bound by `\exists` inside the `\not`; the taken match
/// holds where the start meets the left side under the match's binding.
const PAIR: &str = r"
[]
module M
  sort SortS{} []
  symbol Lbla{}() : SortS{} [functional{}()]
  symbol Lblb{}() : SortS{} [functional{}()]
  symbol Lblc{}() : SortS{} [constructor{}()]
  symbol Lblg{}(SortS{}, SortS{}) : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblg{}(X:SortS{}, Lbla{}()), \top{SortS{}}()), Lblc{}()) []
endmodule []
";

#[test]
fn an_untaken_match_binds_the_variables_of_the_left_side() {
    let (krust, written) = ends(
        PAIR,
        "M",
        r"Lblg{}(Lblb{}(), Lblb{}())",
        &[
            r"\and{SortS{}}(Lblg{}(Lblb{}(), Lblb{}()), \not{SortS{}}(\exists{SortS{}}(X:SortS{}, Lblg{}(X:SortS{}, Lbla{}()))))",
            r"\and{SortS{}}(Lblc{}(), \ceil{SortS{}, SortS{}}(\and{SortS{}}(Lblg{}(Lblb{}(), Lbla{}()), Lblg{}(Lblb{}(), Lblb{}()))))",
        ],
    );
    assert_eq!(krust, written);
}

/// W3: a `requires` the theory leaves undecided is written as the axiom's own predicate,
/// instantiated, at the end's sort, and its `\not`.
const GUARDED: &str = r#"
[]
module M
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  sort SortS{} []
  symbol Lblf{}(SortBool{}) : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblf{}(B:SortBool{}), \equals{SortBool{}, SortS{}}(B:SortBool{}, \dv{SortBool{}}("true"))), Lblb{}()) []
endmodule []
"#;

/// W3 where the guard is an application: a hooked comparison of a symbolic integer.
const COMPARED: &str = r#"
[]
module M
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortS{} []
  hooked-symbol Lblltint{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("INT.lt")]
  symbol Lblf{}(SortInt{}) : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}} (\and{SortS{}} (Lblf{}(N:SortInt{}), \equals{SortBool{}, SortS{}}(Lblltint{}(N:SortInt{}, \dv{SortInt{}}("5")), \dv{SortBool{}}("true"))), Lblb{}()) []
endmodule []
"#;

#[test]
fn an_undecided_application_guard_is_the_axioms_own_predicate() {
    let (krust, written) = ends(
        COMPARED,
        "M",
        r"Lblf{}(X:SortInt{})",
        &[
            r#"\and{SortS{}}(Lblf{}(X:SortInt{}), \not{SortS{}}(\equals{SortBool{}, SortS{}}(Lblltint{}(X:SortInt{}, \dv{SortInt{}}("5")), \dv{SortBool{}}("true"))))"#,
            r#"\and{SortS{}}(Lblb{}(), \equals{SortBool{}, SortS{}}(Lblltint{}(X:SortInt{}, \dv{SortInt{}}("5")), \dv{SortBool{}}("true")))"#,
        ],
    );
    assert_eq!(krust, written);
}

#[test]
fn an_undecided_guard_is_the_axioms_own_predicate() {
    let (krust, written) = ends(
        GUARDED,
        "M",
        r"Lblf{}(X:SortBool{})",
        &[
            r#"\and{SortS{}}(Lblf{}(X:SortBool{}), \not{SortS{}}(\equals{SortBool{}, SortS{}}(X:SortBool{}, \dv{SortBool{}}("true"))))"#,
            r#"\and{SortS{}}(Lblb{}(), \equals{SortBool{}, SortS{}}(X:SortBool{}, \dv{SortBool{}}("true")))"#,
        ],
    );
    assert_eq!(krust, written);
}
