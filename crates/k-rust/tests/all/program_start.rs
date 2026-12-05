//! The start of a run of a kompiled KORE text at a `pgm.kore` (`kompile::program_start`): the
//! constructor pattern the initializers' equations give at the map binding `$PGM` to the
//! program, with the projections the `$PGM` initializer's equation applies above the program
//! reduced by their own equations (kk:t439-kompiled-start [ruling.kore] (2)-(5)), and the text
//! read as written (an import after another sentence is refused, kk:t415-import-order).
//!
//! The first definition is c131's text as K 7.1.337's kompile writes it for the haskell backend;
//! its configuration is `<t> <k> $PGM:S </k> <xs> .. </xs> </t>`. The committed text is in a
//! canonical form, which orders a module's sentences as a multiset and so writes imports after
//! other sentences: the tests that build its start read the same sentences with each module's
//! imports first ([`imports_first`]). The other definitions are written in KORE here
//! ([`TEMPLATE`]), so each case's cause is one written sentence or program.

use k_rust::{
    backend::{
        Backend, BackendError, BackendErrorKind, BackendOptions, ExecuteRequest,
        SearchPatternRequest, SearchRequest, deserialize_request,
    },
    kompile::{ContentReading, ProgramStartError, program_start},
    kore::{
        ast::{Definition, Pattern, Sentence},
        parser::{parse_definition, parse_pattern},
        query::attribute,
        validity::{Condition, violations},
    },
};
use serde_json::{Value, json};

const CASE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../krs/semantics/kore/cases/c131-set-overlap-library-and-cell"
);

/// c131's kompiled text as committed.
fn committed() -> Definition {
    let text = std::fs::read_to_string(format!("{CASE}/definition.kompile-7.1.337-haskell.kore"))
        .expect("the case's kompiled text is committed");
    parse_definition(&text).expect("the kompiled text parses")
}

/// The same sentences with each module's imports before its other sentences, each part in its
/// written order: a valid text (kk:t415-import-order).
fn imports_first(mut definition: Definition) -> Definition {
    for module in &mut definition.modules {
        let (mut imports, others): (Vec<_>, Vec<_>) = std::mem::take(&mut module.sentences)
            .into_iter()
            .partition(|sentence| matches!(sentence, Sentence::Import { .. }));
        imports.extend(others);
        module.sentences = imports;
    }
    definition
}

fn definition() -> Definition {
    imports_first(committed())
}

fn program() -> String {
    std::fs::read_to_string(format!("{CASE}/pgm.kore")).expect("the case's pgm.kore is committed")
}

fn pattern(text: &str) -> Pattern {
    parse_pattern(text).expect("the pattern parses")
}

/// The arguments of `pattern`, an application of `symbol`.
fn arguments<'p>(pattern: &'p Pattern, symbol: &str) -> &'p [Pattern] {
    match pattern {
        Pattern::Application {
            symbol: head,
            arguments,
        } if head.name == symbol => arguments,
        other => panic!("expected an application of {symbol}, found {other:?}"),
    }
}

/// The content of `<generatedCounter>` that the text's own equation of `initGeneratedCounterCell`
/// states: the argument of the cell its right side applies.
fn stated_counter(definition: &Definition) -> Pattern {
    let mut stated = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::Axiom { pattern, .. } => Some(&**pattern),
            _ => None,
        })
        .filter_map(|axiom| {
            let Pattern::Implies { right, .. } = axiom else {
                return None;
            };
            let Pattern::Equals { left, right, .. } = &**right else {
                return None;
            };
            let Pattern::Application { symbol, .. } = &**left else {
                return None;
            };
            (symbol.name == "LblinitGeneratedCounterCell").then_some(&**right)
        });
    let right = stated
        .next()
        .expect("the text states the counter's initializer");
    assert!(stated.next().is_none(), "one equation states it");
    let cell = match right {
        Pattern::And { arguments, .. } => &arguments[0],
        other => other,
    };
    let [content] = arguments(cell, "Lbl'-LT-'generatedCounter'-GT-'") else {
        panic!("the counter cell has one argument");
    };
    content.clone()
}

/// c131's start at its `pgm.kore`: `<generatedTop>(<t>(<k>(kseq(inj{S,KItem}(P), dotk)), <xs>),
/// <generatedCounter>(C))`, `C` the content `initGeneratedCounterCell`'s equation states, and the
/// one reading taken, kk:t439-kompiled-start's `initializer-value` at the counter, named as the
/// registry names it.
#[test]
fn the_start_holds_the_program_in_k_and_the_stated_counter() {
    let definition = definition();
    let start = program_start(&definition, "CASE", &program()).expect("the start is built");
    let top = arguments(&start.pattern, "Lbl'-LT-'generatedTop'-GT-'");
    let [t, counter] = top else {
        panic!("the top cell holds <t> and the counter: {top:?}");
    };
    let [k, _xs] = arguments(t, "Lbl'-LT-'t'-GT-'") else {
        panic!("<t> holds <k> and <xs>");
    };
    assert_eq!(
        arguments(k, "Lbl'-LT-'k'-GT-'"),
        [pattern(&format!(
            "kseq{{}}(inj{{SortS{{}}, SortKItem{{}}}}({}), dotk{{}}())",
            program().trim()
        ))]
    );
    assert_eq!(
        arguments(counter, "Lbl'-LT-'generatedCounter'-GT-'"),
        [stated_counter(&definition)]
    );
    assert_eq!(
        start.content_readings,
        [ContentReading {
            path: vec![1, 0],
            symbols: vec![
                "Lbl'-LT-'generatedTop'-GT-'".to_owned(),
                "Lbl'-LT-'generatedCounter'-GT-'".to_owned(),
            ],
            parameter: "start-counter",
            reading: "initializer-value",
        }]
    );
}

/// c131's kompiled text declares each sort projection `project:S` with no `projection`
/// attribute, so a projection is known by its declaration and its one equation, not by an
/// attribute (`kompile::program_start`, step 2).
#[test]
fn the_kompiled_text_carries_no_projection_attribute() {
    let definition = committed();
    let projections: Vec<_> = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } if symbol.name.starts_with("Lblproject'Coln'") => Some(attributes),
            _ => None,
        })
        .collect();
    assert!(!projections.is_empty(), "the text declares projections");
    for attributes in projections {
        assert!(attribute(attributes, "projection").is_none());
        assert!(attribute(attributes, "function").is_some());
    }
}

/// c131's sentences with each module's imports first, but CASE's first import moved after its
/// other sentences: refused as `import-order`, naming CASE and the import, the module
/// `validity` reports the same condition in, and the entry kk:t415-import-order. The contrast,
/// the same sentences with the imports first, gives the start
/// (`the_start_holds_the_program_in_k_and_the_stated_counter`).
#[test]
fn an_import_after_another_sentence_is_refused() {
    let mut definition = definition();
    let case = definition
        .modules
        .iter_mut()
        .find(|module| module.name == "CASE")
        .expect("c131 declares CASE");
    let import = case.sentences.remove(0);
    let Sentence::Import {
        module: imported, ..
    } = &import
    else {
        panic!("CASE's first sentence is an import once imports are first");
    };
    let imported = imported.clone();
    case.sentences.push(import);
    let reported: Vec<_> = violations(&definition)
        .into_iter()
        .filter(|violation| violation.condition == Condition::ImportAfterDeclaration)
        .map(|violation| violation.module)
        .collect();
    assert_eq!(reported, ["CASE"]);
    let refused = program_start(&definition, "CASE", &program()).unwrap_err();
    assert_eq!(refused.cause(), "import-order", "{refused}");
    let ProgramStartError::ImportOrder { module, import } = &refused else {
        panic!("{refused:?}");
    };
    assert_eq!(
        (module.as_str(), import.as_str()),
        ("CASE", imported.as_str())
    );
    assert!(
        refused.to_string().contains("kk:t415-import-order"),
        "{refused}"
    );
}

/// The same text without its `topCellInitializer` attribute names no symbol whose equations
/// give the start: the start is refused for that cause, and the application is not returned in
/// its place. The contrast is `the_start_holds_the_program_in_k_and_the_stated_counter`.
#[test]
fn a_text_naming_no_top_cell_initializer_is_refused() {
    let mut definition = definition();
    let written = definition.attributes.0.len();
    definition.attributes.0.retain(|attribute| {
        !matches!(attribute, Pattern::Application { symbol, .. }
            if symbol.name == "topCellInitializer")
    });
    assert_eq!(definition.attributes.0.len(), written - 1);
    let refused = program_start(&definition, "CASE", &program()).unwrap_err();
    assert_eq!(refused.cause(), "no-top-cell-initializer", "{refused}");
    assert!(matches!(refused, ProgramStartError::Refused(_)));
}

/// A program text that is no pattern is refused as such, before the definition is read.
#[test]
fn a_program_text_that_is_no_pattern_is_refused() {
    let refused = program_start(&definition(), "CASE", "Lblgo{}(").unwrap_err();
    assert_eq!(refused.cause(), "program-text", "{refused}");
}

/// A top cell `<generatedTop>(<t>(<k>, <mode>))` whose `<k>` initializer applies `project:S` to
/// the lookup of `$PGM`, as a kompiled text writes `<k> $PGM:S </k>`. `sel` is a look-alike:
/// declared and stated as `project:S` is (a unary function with no hook, one equation of the
/// projection form). `MODE_BODY` stands for the content of `<mode>`; `IMPORT_FIRST` and
/// `IMPORT_LAST` for MAIN's import of BASE, before and after its other sentences.
const TEMPLATE: &str = r#"[topCellInitializer{}(LblinitGeneratedTopCell{}())]
module BASE
  sort SortKItem{} []
endmodule []
module MAIN
  IMPORT_FIRST
  sort SortKConfigVar{} [hasDomainValues{}(), token{}()]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortS{} []
  sort SortK{} []
  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{})))
      [subsort{SortInt{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{}, inj{SortS{}, SortKItem{}}(From:SortS{})))
      [subsort{SortS{}, SortKItem{}}()]
  axiom{R} \exists{R}(Value:SortKItem{},
      \equals{SortKItem{}, R}(Value:SortKItem{},
        inj{SortKConfigVar{}, SortKItem{}}(From:SortKConfigVar{})))
      [subsort{SortKConfigVar{}, SortKItem{}}()]
  hooked-sort SortMap{}
    [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()),
     concat{}(Lbl'Unds'Map'Unds'{}())]
  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{}
    [function{}(), total{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{}
    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
  hooked-symbol LblMap'Coln'lookup{}(SortMap{}, SortKItem{}) : SortKItem{}
    [function{}(), hook{}("MAP.lookup")]

  symbol Lblc{}() : SortS{} [constructor{}()]
  symbol Lblwrap{}(SortS{}) : SortS{} [constructor{}()]
  symbol dotk{}() : SortK{} [constructor{}()]
  symbol Lblproject'Coln'S{}(SortKItem{}) : SortS{} [function{}()]
  symbol Lblsel{}(SortKItem{}) : SortS{} [function{}()]
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortKItem{}, R}(X0:SortKItem{}, inj{SortS{}, SortKItem{}}(V:SortS{})), \top{R}())),
    \equals{SortS{}, R}(Lblproject'Coln'S{}(X0:SortKItem{}), \and{SortS{}}(V:SortS{}, \top{SortS{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortKItem{}, R}(X0:SortKItem{}, inj{SortS{}, SortKItem{}}(V:SortS{})), \top{R}())),
    \equals{SortS{}, R}(Lblsel{}(X0:SortKItem{}), \and{SortS{}}(V:SortS{}, \top{SortS{}}()))) []

  sort SortKCell{} []
  sort SortModeCell{} []
  sort SortTCell{} []
  sort SortGeneratedTopCell{} []
  symbol Lbl'-LT-'k'-GT-'{}(SortS{}) : SortKCell{} [constructor{}()]
  symbol Lbl'-LT-'mode'-GT-'{}(SortKItem{}) : SortModeCell{} [constructor{}()]
  symbol Lbl'-LT-'t'-GT-'{}(SortKCell{}, SortModeCell{}) : SortTCell{} [constructor{}()]
  symbol Lbl'-LT-'generatedTop'-GT-'{}(SortTCell{}) : SortGeneratedTopCell{} [constructor{}()]
  symbol LblinitGeneratedTopCell{}(SortMap{}) : SortGeneratedTopCell{} [function{}()]
  symbol LblinitTCell{}(SortMap{}) : SortTCell{} [function{}()]
  symbol LblinitKCell{}(SortMap{}) : SortKCell{} [function{}()]
  symbol LblinitModeCell{}(SortMap{}) : SortModeCell{} [function{}()]

  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortGeneratedTopCell{}, R}(LblinitGeneratedTopCell{}(X0:SortMap{}),
      \and{SortGeneratedTopCell{}}(Lbl'-LT-'generatedTop'-GT-'{}(LblinitTCell{}(VarInit:SortMap{})),
        \top{SortGeneratedTopCell{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortTCell{}, R}(LblinitTCell{}(X0:SortMap{}),
      \and{SortTCell{}}(Lbl'-LT-'t'-GT-'{}(LblinitKCell{}(VarInit:SortMap{}),
        LblinitModeCell{}(VarInit:SortMap{})), \top{SortTCell{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortKCell{}, R}(LblinitKCell{}(X0:SortMap{}),
      \and{SortKCell{}}(Lbl'-LT-'k'-GT-'{}(Lblproject'Coln'S{}(LblMap'Coln'lookup{}(VarInit:SortMap{},
        inj{SortKConfigVar{}, SortKItem{}}(\dv{SortKConfigVar{}}("$PGM"))))), \top{SortKCell{}}()))) []
  axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortMap{}, R}(X0:SortMap{}, VarInit:SortMap{}), \top{R}())),
    \equals{SortModeCell{}, R}(LblinitModeCell{}(X0:SortMap{}),
      \and{SortModeCell{}}(Lbl'-LT-'mode'-GT-'{}(MODE_BODY), \top{SortModeCell{}}()))) []
  IMPORT_LAST
endmodule []
"#;

/// `<mode>`'s content when the initializer writes it without a configuration variable: an
/// application of the look-alike `sel` at an instance of its form.
const STATIC_MODE: &str =
    r"inj{SortS{}, SortKItem{}}(Lblsel{}(inj{SortS{}, SortKItem{}}(Lblc{}())))";
const IMPORT: &str = "import BASE []";

fn written(mode_body: &str, import_first: bool) -> Definition {
    let (first, last) = if import_first {
        (IMPORT, "")
    } else {
        ("", IMPORT)
    };
    let source = TEMPLATE
        .replace("MODE_BODY", mode_body)
        .replace("IMPORT_FIRST", first)
        .replace("IMPORT_LAST", last);
    parse_definition(&source).expect("the definition parses")
}

/// A program of sort `S` holding the look-alike `sel` applied at an instance of its form.
const LOOK_ALIKE_PROGRAM: &str = r"Lblwrap{}(Lblsel{}(inj{SortS{}, SortKItem{}}(Lblc{}())))";

/// `<k>`'s projection is reduced, so `<k>` holds the program, while `sel`, declared and stated
/// as the projection is, stays applied both inside the program and in `<mode>`, which the
/// initializers write without `$PGM`: only the position the `<k>` initializer's own equation
/// applies the projection at, above `$PGM`'s value, is reduced.
#[test]
fn only_the_projection_above_the_program_is_reduced() {
    let start = program_start(&written(STATIC_MODE, true), "MAIN", LOOK_ALIKE_PROGRAM)
        .expect("the start is built");
    assert_eq!(
        start.pattern,
        pattern(&format!(
            "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'t'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}({LOOK_ALIKE_PROGRAM}), \
             Lbl'-LT-'mode'-GT-'{{}}({STATIC_MODE})))"
        ))
    );
}

/// MAIN's import of BASE after its other sentences: refused as `import-order` before the text is
/// loaded, naming MAIN and BASE. The contrast, the import first, gives the start
/// (`only_the_projection_above_the_program_is_reduced`).
#[test]
fn a_written_import_after_a_sentence_is_refused() {
    let refused =
        program_start(&written(STATIC_MODE, false), "MAIN", LOOK_ALIKE_PROGRAM).unwrap_err();
    assert_eq!(refused.cause(), "import-order", "{refused}");
    let ProgramStartError::ImportOrder { module, import } = &refused else {
        panic!("{refused:?}");
    };
    assert_eq!((module.as_str(), import.as_str()), ("MAIN", "BASE"));
}

/// A program of sort `Int`: `$PGM`'s value `inj{Int,KItem}(P)` is no instance of the form
/// `project:S`'s equation states it at, so the start is refused as `unreduced`, naming it.
#[test]
fn a_projection_outside_its_form_is_refused() {
    let refused = program_start(
        &written(STATIC_MODE, true),
        "MAIN",
        r#"\dv{SortInt{}}("1")"#,
    )
    .unwrap_err();
    assert_eq!(refused.cause(), "unreduced", "{refused}");
    let ProgramStartError::Unreduced { symbol } = &refused else {
        panic!("{refused:?}");
    };
    assert_eq!(symbol, "Lblproject'Coln'S");
}

/// `<mode>`'s initializer looks `$MODE` up, which the program alone does not bind: refused as
/// `missing`, naming `$MODE` (kk:t265-config-variable-input).
#[test]
fn a_variable_other_than_pgm_is_missing() {
    let lookup_mode = r#"LblMap'Coln'lookup{}(VarInit:SortMap{}, inj{SortKConfigVar{}, SortKItem{}}(\dv{SortKConfigVar{}}("$MODE")))"#;
    let refused =
        program_start(&written(lookup_mode, true), "MAIN", LOOK_ALIKE_PROGRAM).unwrap_err();
    assert_eq!(refused.cause(), "missing", "{refused}");
    let ProgramStartError::Missing { names } = &refused else {
        panic!("{refused:?}");
    };
    assert_eq!(names, &["$MODE"]);
}

/// A backend over c131's text (imports first, as the start is built from) and the request JSON
/// fields of a run of its start at its `pgm.kore`: the state, and, where `with_readings`, the
/// start's readings exactly as `program_start` gives them, passed as `startReadings`.
fn start_request(with_readings: bool) -> (Backend, Value) {
    let definition = definition();
    let start = program_start(&definition, "CASE", &program()).expect("the start is built");
    let backend = Backend::from_definition(definition, "CASE", BackendOptions::default())
        .expect("the backend loads c131");
    let mut request = json!({
        "state": k_rust::kore::json::to_value(&start.pattern).unwrap(),
        "maxDepth": 200,
    });
    if with_readings {
        let readings: Vec<_> = start
            .content_readings
            .iter()
            .map(|content| json!({"parameter": content.parameter, "reading": content.reading}))
            .collect();
        assert!(!readings.is_empty(), "c131's start rests on a reading");
        request["startReadings"] = Value::Array(readings);
    }
    (backend, request)
}

/// `request` with `field` set to `value`.
fn with(mut request: Value, field: &str, value: Value) -> Value {
    request[field] = value;
    request
}

const START_COUNTER: (&str, &str) = ("start-counter", "initializer-value");

/// Whether the JSON list `readings` (absent: empty) holds start-counter's `initializer-value`.
fn names_start_counter(readings: &Value) -> bool {
    readings.as_array().is_some_and(|readings| {
        readings.iter().any(|reading| {
            (reading["parameter"].as_str(), reading["reading"].as_str())
                == (Some(START_COUNTER.0), Some(START_COUNTER.1))
        })
    })
}

fn execute(backend: &mut Backend, request: &Value) -> Result<Value, BackendError> {
    let request: ExecuteRequest =
        deserialize_request(&request.to_string()).expect("the request parses");
    Ok(serde_json::from_str(&backend.execute_json(request)?).unwrap())
}

fn search(backend: &mut Backend, request: &Value) -> Result<Value, BackendError> {
    let request: SearchRequest =
        deserialize_request(&request.to_string()).expect("the request parses");
    Ok(serde_json::from_str(&backend.search_json(request)?).unwrap())
}

fn search_pattern(backend: &mut Backend, request: &Value) -> Result<Value, BackendError> {
    let request: SearchPatternRequest =
        deserialize_request(&request.to_string()).expect("the request parses");
    Ok(serde_json::from_str(&backend.search_pattern_json(request)?).unwrap())
}

fn search_pattern_paths(backend: &mut Backend, request: &Value) -> Result<Value, BackendError> {
    let request: SearchPatternRequest =
        deserialize_request(&request.to_string()).expect("the request parses");
    Ok(serde_json::from_str(&backend.search_pattern_paths_json(request)?).unwrap())
}

/// The pairs `startReadings` refuses before a run, each with the name its refusal names: a
/// parameter that is no registry row, and a reading that is no reading of its row.
fn bad_pairs() -> [(Value, &'static str); 2] {
    [
        (
            json!({"parameter": "no-such-row", "reading": "initializer-value"}),
            "no-such-row",
        ),
        (
            json!({"parameter": "start-counter", "reading": "no-such-reading"}),
            "no-such-reading",
        ),
    ]
}

fn assert_refused(refused: Result<Value, BackendError>, named: &str) {
    let refused = refused.expect_err("the pair is refused");
    assert_eq!(
        refused.kind(),
        Some(BackendErrorKind::InvalidReadings),
        "{refused}"
    );
    assert!(refused.to_string().contains(named), "{refused}");
}

/// An execution of c131's start that passes the start's readings (`startReadings`) takes
/// start-counter's reading at the start as krun does: a default-mode run records
/// `initializer-value` on every leaf, and a strict run stops every initial state at the start,
/// at `open(start-counter)`, before any step. Without the field the state is the caller's own,
/// whose content krust took no reading of, and no leaf names start-counter. A pair naming no
/// reading of a registry parameter is refused before the run, and a pair with another field is
/// no pair.
#[test]
fn an_execution_passed_its_starts_readings_records_start_counter() {
    let (mut backend, passed) = start_request(true);
    let default = execute(&mut backend, &passed).unwrap();
    let leaves = default["leaves"].as_array().expect("leaves");
    assert!(!leaves.is_empty());
    for leaf in leaves {
        assert!(names_start_counter(&leaf["readings"]), "{leaf}");
    }

    let strict = execute(&mut backend, &with(passed, "readingMode", "strict".into())).unwrap();
    let leaves = strict["leaves"].as_array().expect("leaves");
    assert!(!leaves.is_empty());
    for leaf in leaves {
        assert_eq!(leaf["depth"], 0, "{leaf}");
        assert_eq!(leaf["reason"], "indeterminate", "{leaf}");
        assert_eq!(leaf["cause"]["parameter"], START_COUNTER.0, "{leaf}");
        assert!(!names_start_counter(&leaf["readings"]), "{leaf}");
    }

    let (mut backend, own) = start_request(false);
    let unpassed = execute(&mut backend, &own).unwrap();
    let leaves = unpassed["leaves"].as_array().expect("leaves");
    assert!(!leaves.is_empty());
    for leaf in leaves {
        assert!(!names_start_counter(&leaf["readings"]), "{leaf}");
    }

    for (pair, named) in bad_pairs() {
        let bad = with(own.clone(), "startReadings", json!([pair]));
        assert_refused(execute(&mut backend, &bad), named);
    }
    let malformed = with(
        own,
        "startReadings",
        json!([{"parameter": "start-counter", "reading": "initializer-value", "at": [1, 0]}]),
    );
    assert!(deserialize_request::<ExecuteRequest>(&malformed.to_string()).is_err());
}

/// Every pair a request can name, each reading of each registry row krust runs, in either mode:
/// a row whose policy this build has no rule for, which no run can ask, is refused before the
/// run; every other pair answers the run (it may stop at the start, or take the reading and
/// step) and never panics, also where its row's choice does not take the reading.
#[test]
fn every_start_reading_is_refused_or_answers_in_either_mode() {
    let (mut backend, own) = start_request(false);
    let own = with(own, "maxDepth", 0.into());
    for row in k_rust::k_rust_backend::open_point::PARAMETERS {
        for reading in row.readings {
            for mode in ["default", "strict"] {
                let request = with(
                    with(own.clone(), "readingMode", mode.into()),
                    "startReadings",
                    json!([{"parameter": row.name, "reading": reading}]),
                );
                if !row.choice_known() {
                    assert_refused(execute(&mut backend, &request), row.name);
                    continue;
                }
                let answer = execute(&mut backend, &request)
                    .unwrap_or_else(|error| panic!("{} {reading} {mode}: {error}", row.name));
                assert!(
                    !answer["leaves"].as_array().expect("leaves").is_empty(),
                    "{} {reading} {mode}",
                    row.name
                );
            }
        }
    }
}

/// A search of c131's start that passes the start's readings records start-counter as an
/// execution does: in default mode on every state and in the search's own `readings`, and in
/// strict mode the start is an `indeterminate` entry at `open(start-counter)`. Without the field
/// nothing names start-counter; a bad pair is refused.
#[test]
fn a_search_passed_its_starts_readings_records_start_counter() {
    let (mut backend, passed) = start_request(true);
    let default = search(&mut backend, &passed).unwrap();
    assert!(names_start_counter(&default["readings"]), "{default}");
    let states = default["states"].as_array().expect("states");
    assert!(!states.is_empty());
    for state in states {
        assert!(names_start_counter(&state["readings"]), "{state}");
    }

    let strict = search(&mut backend, &with(passed, "readingMode", "strict".into())).unwrap();
    assert!(
        strict["states"].as_array().is_none_or(Vec::is_empty),
        "{strict}"
    );
    let incomplete = strict["incomplete"].as_array().expect("incomplete");
    assert!(
        incomplete
            .iter()
            .any(|entry| entry["reason"]["parameter"] == START_COUNTER.0),
        "{strict}"
    );

    let (mut backend, own) = start_request(false);
    let unpassed = search(&mut backend, &own).unwrap();
    assert!(!names_start_counter(&unpassed["readings"]), "{unpassed}");
    let states = unpassed["states"].as_array().expect("states");
    assert!(!states.is_empty());
    for state in states {
        assert!(!names_start_counter(&state["readings"]), "{state}");
    }

    for (pair, named) in bad_pairs() {
        let bad = with(own.clone(), "startReadings", json!([pair]));
        assert_refused(search(&mut backend, &bad), named);
    }
}

/// `request`, a run of c131's start, as a pattern search of every state reached within two
/// steps (`all`) against a variable of the top sort, so the start itself matches unless it
/// stops: what is found is what the start's readings allow.
fn pattern_request(request: Value) -> Value {
    let target = k_rust::kore::json::to_value(&pattern("Top:SortGeneratedTopCell{}")).unwrap();
    with(
        with(with(request, "pattern", target), "searchType", "all".into()),
        "maxDepth",
        2.into(),
    )
}

/// A pattern search, by its state-set and path forms, of c131's start takes the readings its
/// request passes as a search does. Passing the start's readings (`startReadings`): in default
/// mode the search's `readings` and every match's reported path (`state` or `witness`) name
/// start-counter; in strict mode the start is an `indeterminate` entry at `open(start-counter)`
/// and matches nothing, though it would match the target, unless the request grants the reading
/// by name (`readings`), when the start is taken under the grant and matches with it recorded.
/// Without the field the state is the caller's own and nothing names start-counter. A bad pair,
/// and a named reading that names no reading, is refused before the search.
#[test]
fn a_pattern_search_passed_its_starts_readings_records_start_counter() {
    type Route = fn(&mut Backend, &Value) -> Result<Value, BackendError>;
    let routes: [(Route, &str); 2] = [(search_pattern, "state"), (search_pattern_paths, "witness")];
    for (route, path) in routes {
        let (mut backend, passed) = start_request(true);
        let passed = pattern_request(passed);
        let default = route(&mut backend, &passed).unwrap();
        assert!(names_start_counter(&default["readings"]), "{default}");
        let matches = default["matches"].as_array().expect("matches");
        assert!(!matches.is_empty(), "{default}");
        for found in matches {
            assert!(names_start_counter(&found[path]["readings"]), "{found}");
        }

        let strict = with(passed, "readingMode", "strict".into());
        let stopped = route(&mut backend, &strict).unwrap();
        assert!(
            stopped["matches"].as_array().is_none_or(Vec::is_empty),
            "{stopped}"
        );
        let incomplete = stopped["incomplete"].as_array().expect("incomplete");
        assert!(
            incomplete
                .iter()
                .any(|entry| entry["reason"]["parameter"] == START_COUNTER.0),
            "{stopped}"
        );

        let granted = with(
            strict,
            "readings",
            json!(["kk:t439-kompiled-start#initializer-value"]),
        );
        let granted = route(&mut backend, &granted).unwrap();
        let matches = granted["matches"].as_array().expect("matches");
        assert!(!matches.is_empty(), "{granted}");
        for found in matches {
            assert!(names_start_counter(&found[path]["readings"]), "{found}");
        }

        let (mut backend, own) = start_request(false);
        let own = pattern_request(own);
        let unpassed = route(&mut backend, &own).unwrap();
        assert!(!names_start_counter(&unpassed["readings"]), "{unpassed}");
        let matches = unpassed["matches"].as_array().expect("matches");
        assert!(!matches.is_empty(), "{unpassed}");
        for found in matches {
            assert!(!names_start_counter(&found[path]["readings"]), "{found}");
        }

        for (pair, named) in bad_pairs() {
            let bad = with(own.clone(), "startReadings", json!([pair]));
            assert_refused(route(&mut backend, &bad), named);
        }
        let unnamed = with(
            own.clone(),
            "readings",
            json!(["kk:no-such-entry#no-reading"]),
        );
        assert_refused(route(&mut backend, &unnamed), "no-such-entry");
        let malformed = with(
            own,
            "startReadings",
            json!([{"parameter": "start-counter", "reading": "initializer-value", "at": [1, 0]}]),
        );
        assert!(deserialize_request::<SearchPatternRequest>(&malformed.to_string()).is_err());
    }
}

/// A program of sort `K`: refused as `program-sort`, naming the sort.
#[test]
fn a_program_of_sort_k_is_refused() {
    let refused = program_start(&written(STATIC_MODE, true), "MAIN", "dotk{}()").unwrap_err();
    assert_eq!(refused.cause(), "program-sort", "{refused}");
    let ProgramStartError::ProgramSort { sort } = &refused else {
        panic!("{refused:?}");
    };
    assert_eq!(sort.to_string(), "SortK{}");
}

/// FACADEWATCH (k-rust-a8's ruling (B) of 2026-12-05, the minimal form): the start is the
/// initializers' equations unfolded, a simplification over the theory, so the whole text answers
/// first. [`TEMPLATE`] with a sort `Z` whose `constructor{}()` `\or` lists `pair`'s diagonal
/// alone, an axiom the load sets aside and no reader reads, refuses the start as `text`, naming
/// the form; the listing of `pair`'s whole image builds it as without the sort.
#[test]
fn a_text_with_a_sentence_no_reader_reads_builds_no_start() {
    let with_z = |generator: &str| {
        let sentences = format!(
            "sort SortZ{{}} []\n  \
             symbol Lblzv{{}}() : SortZ{{}} [constructor{{}}()]\n  \
             symbol Lblzp{{}}(SortZ{{}}, SortZ{{}}) : SortZ{{}} [constructor{{}}()]\n  \
             axiom{{}} \\or{{SortZ{{}}}} (Lblzv{{}}(), {generator}, \\bottom{{SortZ{{}}}}()) \
             [constructor{{}}()]"
        );
        let source = TEMPLATE
            .replace("MODE_BODY", STATIC_MODE)
            .replace("IMPORT_FIRST", IMPORT)
            .replace("IMPORT_LAST", &sentences);
        parse_definition(&source).expect("the definition parses")
    };
    let diagonal = with_z(r"\exists{SortZ{}} (X:SortZ{}, Lblzp{}(X:SortZ{}, X:SortZ{}))");
    let refused = program_start(&diagonal, "MAIN", LOOK_ALIKE_PROGRAM).unwrap_err();
    assert_eq!(refused.cause(), "text", "{refused}");
    let message = refused.to_string();
    assert!(
        message.contains(k_rust::direct_answer::tickets::UNREAD_CONSTRUCTOR_AXIOM)
            && message.ends_with("(constructor-axiom-unread)"),
        "{message}"
    );
    let listing = with_z(
        r"\exists{SortZ{}} (X:SortZ{}, \exists{SortZ{}} (Y:SortZ{}, Lblzp{}(X:SortZ{}, Y:SortZ{})))",
    );
    let built = program_start(&listing, "MAIN", LOOK_ALIKE_PROGRAM).expect("the start is built");
    let without = program_start(&written(STATIC_MODE, true), "MAIN", LOOK_ALIKE_PROGRAM)
        .expect("the start is built");
    assert_eq!(built, without);
}
