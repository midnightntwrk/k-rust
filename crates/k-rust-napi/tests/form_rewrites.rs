//! The JSON behind `wrapRewriteSides` and `addHasDomainValues` (`src/form_rewrites.rs`), compiled
//! here on its own: the crate's library links against Node's symbols and has no test harness.
//! Every KORE text is read back through k-rust-kore's parser and compared as a definition.

#[path = "../src/form_rewrites.rs"]
mod form_rewrites;

use k_rust::kore::{
    ast::{Definition, Pattern, Sentence, Sort, Symbol},
    parser::parse_definition,
    query::attribute,
};
use serde_json::{Value, json};

/// A native control with a requires clause in a rule's left side and hooked sorts.
const CONTROL: &str = include_str!(
    "../../../krs/semantics/kore/native/controls/c707-req-true-applies/c707-req-true-applies.kore"
);

/// A native control kept unmarked on purpose (KK-KSHAPE's `KEPT_BY_HAND` in
/// `krs/semantics/kore/native/tools/kshape.ts`): hooked sorts, a rule, a hooked `function{}()`
/// symbol, and two symbols that are neither function nor constructor and carry no mark, so
/// marking has declarations to mark and others it must leave alone. A K-shaped control such as
/// `CONTROL` has every constructor marked, and marking finds nothing there.
const UNMARKED_CONTROL: &str = include_str!(
    "../../../krs/semantics/kore/native/controls/c205-strslice-t171-substr-empty/c205-strslice-t171-substr-empty.kore"
);

fn call(rewrite: fn(&str) -> Result<String, String>, text: &str) -> Value {
    serde_json::from_str(&rewrite(text).unwrap_or_else(|error| panic!("{error}"))).unwrap()
}

fn text_of(result: &Value) -> &str {
    result["text"].as_str().unwrap()
}

fn read(text: &str) -> Definition {
    parse_definition(text).unwrap_or_else(|error| panic!("{error}"))
}

fn places(result: &Value) -> Vec<(String, usize)> {
    result["applied"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            (
                entry["module"].as_str().unwrap().to_owned(),
                usize::try_from(entry["sentence"].as_u64().unwrap()).unwrap(),
            )
        })
        .collect()
}

fn and_top(sort: &Sort, inner: &Pattern) -> Pattern {
    Pattern::And {
        sort: sort.clone(),
        arguments: vec![Pattern::Top { sort: sort.clone() }, inner.clone()],
    }
}

#[test]
fn the_json_reports_each_rewrite_and_each_sort() {
    let text = "[]\nmodule M\n  hooked-sort SortInt{} [hook{}(\"INT.Int\")]\n  sort S{} []\n  \
                symbol a{}() : S{} []\n  axiom {} \\rewrites{S{}}(a{}(), \
                \\and{S{}}(\\top{S{}}(), a{}())) []\nendmodule []\n";
    let wrapped = call(form_rewrites::wrap_rewrite_sides, text);
    assert_eq!(
        wrapped["applied"],
        json!([{
            "module": "M", "sentence": 3, "rewrite": 0, "sort": "S{}",
            "left": "wrapped", "right": "already-wrapped",
        }])
    );
    let added = call(form_rewrites::add_has_domain_values, text);
    assert_eq!(
        added["applied"],
        json!([{ "module": "M", "sentence": 0, "sort": "SortInt" }])
    );
    assert_eq!(
        text_of(&added),
        text.replace(
            "[hook{}(\"INT.Int\")]",
            "[hook{}(\"INT.Int\"), hasDomainValues{}()]"
        )
    );
}

#[test]
fn a_refusal_names_the_axiom() {
    let text = "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} []\n  axiom {} \
                \\or{S{}}(\\rewrites{S{}}(a{}(), a{}()), a{}()) []\nendmodule []\n";
    let error = form_rewrites::wrap_rewrite_sides(text).expect_err("refused");
    assert!(
        error.starts_with("sentence 2 of module \"M\" is refused:"),
        "{error}"
    );
}

/// Both rewrites over a real control: the result parses, the sentences listed changed exactly as
/// reported, and every other sentence is the control's.
#[test]
fn over_a_native_control_only_the_listed_sentences_change() {
    let original = read(CONTROL);
    let wrapped = call(form_rewrites::wrap_rewrite_sides, CONTROL);
    let added = call(form_rewrites::add_has_domain_values, text_of(&wrapped));
    let result = read(text_of(&added));

    let wrapped_places = places(&wrapped);
    let added_places = places(&added);
    assert!(!wrapped_places.is_empty() && !added_places.is_empty());
    let lefts: Vec<&str> = wrapped["applied"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            assert_eq!(
                entry["right"], "wrapped",
                "a control's right side is not yet wrapped"
            );
            entry["left"].as_str().unwrap()
        })
        .collect();
    // c707's r1 holds its requires clause after its pattern; r2 holds none.
    assert_eq!(lefts, ["requires-moved-first", "wrapped"]);

    let has_domain_values = Pattern::Application {
        symbol: Symbol {
            name: "hasDomainValues".to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments: Vec::new(),
    };
    assert_eq!(original.modules.len(), result.modules.len());
    for (before_module, after_module) in original.modules.iter().zip(&result.modules) {
        assert_eq!(before_module.name, after_module.name);
        assert_eq!(before_module.sentences.len(), after_module.sentences.len());
        for (index, (before, after)) in before_module
            .sentences
            .iter()
            .zip(&after_module.sentences)
            .enumerate()
        {
            let place = (before_module.name.clone(), index);
            if wrapped_places.contains(&place) {
                let (
                    Sentence::Axiom {
                        pattern: before_pattern,
                        attributes: before_attributes,
                        ..
                    },
                    Sentence::Axiom {
                        pattern: after_pattern,
                        attributes: after_attributes,
                        ..
                    },
                ) = (before, after)
                else {
                    panic!("sentence {index} of {} is no axiom", before_module.name);
                };
                let Pattern::Rewrites { sort, left, right } = &**before_pattern else {
                    panic!("the control's rule is not one rewrite");
                };
                let rewrite = wrapped_places.iter().position(|p| *p == place).unwrap();
                let expected_left = match lefts[rewrite] {
                    "wrapped" => and_top(sort, left),
                    _ => {
                        let Pattern::And { sort, arguments } = &**left else {
                            panic!("a requires side is no conjunction");
                        };
                        Pattern::And {
                            sort: sort.clone(),
                            arguments: vec![arguments[1].clone(), arguments[0].clone()],
                        }
                    }
                };
                let expected = Pattern::Rewrites {
                    sort: sort.clone(),
                    left: Box::new(expected_left),
                    right: Box::new(and_top(sort, right)),
                };
                assert_eq!(**after_pattern, expected);
                assert_eq!(before_attributes, after_attributes);
            } else if added_places.contains(&place) {
                let (
                    Sentence::SortDeclaration {
                        attributes: before_attributes,
                        ..
                    },
                    Sentence::SortDeclaration {
                        attributes: after_attributes,
                        ..
                    },
                ) = (before, after)
                else {
                    panic!("sentence {index} of {} is no sort", before_module.name);
                };
                assert!(attribute(before_attributes, "hook").is_some());
                let mut expected = before_attributes.clone();
                expected.0.push(has_domain_values.clone());
                assert_eq!(*after_attributes, expected);
            } else {
                assert_eq!(before, after, "sentence {index} of {}", before_module.name);
                if let Sentence::SortDeclaration { attributes, .. } = after {
                    assert!(
                        attribute(attributes, "hook").is_none()
                            || attribute(attributes, "hasDomainValues").is_some()
                    );
                }
            }
        }
    }
}

#[test]
fn the_free_constructor_json_names_its_hypothesis_on_each_mark_and_only_where_one_is_taken() {
    let text = "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} []\n  symbol f{}(S{}) : S{} \
                [function{}()]\n  symbol inj{A, B}(A) : B [sortInjection{}()]\nendmodule []\n";
    let marked = call(form_rewrites::mark_free_constructors, text);
    let hypothesis = "every-non-function-symbol-is-a-free-constructor";
    assert_eq!(marked["hypothesis"], hypothesis);
    assert_eq!(
        marked["applied"],
        json!([{
            "module": "M",
            "sentence": 1,
            "symbol": "a",
            "marks": ["constructor", "functional", "injective"],
            "hypothesis": hypothesis,
        }])
    );
    assert_eq!(
        marked["left"],
        json!([{
            "module": "M",
            "sentence": 3,
            "symbol": "inj",
            "mark": "sortInjection",
            "reason": "symbol inj carries sortInjection, which shows its applications are \
                       evaluated, so it is no free constructor",
        }])
    );
    assert_eq!(
        text_of(&marked),
        text.replace(
            "a{}() : S{} []",
            "a{}() : S{} [constructor{}(), functional{}(), injective{}()]"
        )
    );
    let again = call(form_rewrites::mark_free_constructors, text_of(&marked));
    assert_eq!(again["hypothesis"], Value::Null);
    assert_eq!(again["applied"], json!([]));
    assert_eq!(text_of(&again), text_of(&marked));
}

/// All three rewrites over a real, unmarked control: only the symbol declarations reported marked
/// differ from the meaning-preserving rewrites' text, each by those of `constructor{}()`,
/// `functional{}()` and `injective{}()` it lacked, in that order, at the end of its list, as its
/// entry's `marks` reports; a symbol declaration left unmarked (the hooked function) is unchanged.
#[test]
fn over_a_native_control_marking_changes_only_the_listed_declarations() {
    let wrapped = call(form_rewrites::wrap_rewrite_sides, UNMARKED_CONTROL);
    let added = call(form_rewrites::add_has_domain_values, text_of(&wrapped));
    let marked = call(form_rewrites::mark_free_constructors, text_of(&added));
    let before = read(text_of(&added));
    let after = read(text_of(&marked));
    let marked_places = places(&marked);
    assert!(!marked_places.is_empty());
    let symbol_declarations = before
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter(|sentence| matches!(sentence, Sentence::SymbolDeclaration { .. }))
        .count();
    assert!(
        marked_places.len() < symbol_declarations,
        "some symbol declaration is left unmarked"
    );
    let reported_marks: Vec<Vec<&str>> = marked["applied"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            entry["marks"]
                .as_array()
                .unwrap()
                .iter()
                .map(|mark| mark.as_str().unwrap())
                .collect()
        })
        .collect();
    for (before_module, after_module) in before.modules.iter().zip(&after.modules) {
        for (index, (was, now)) in before_module
            .sentences
            .iter()
            .zip(&after_module.sentences)
            .enumerate()
        {
            let Some(place) = marked_places
                .iter()
                .position(|place| *place == (before_module.name.clone(), index))
            else {
                assert_eq!(was, now, "sentence {index} of {}", before_module.name);
                continue;
            };
            let (
                Sentence::SymbolDeclaration {
                    attributes: was_attributes,
                    ..
                },
                Sentence::SymbolDeclaration {
                    attributes: now_attributes,
                    ..
                },
            ) = (was, now)
            else {
                panic!("sentence {index} of {} is no symbol", before_module.name);
            };
            assert!(attribute(was_attributes, "function").is_none());
            assert!(attribute(was_attributes, "constructor").is_none());
            let lacking: Vec<&str> = ["constructor", "functional", "injective"]
                .into_iter()
                .filter(|name| attribute(was_attributes, name).is_none())
                .collect();
            assert_eq!(reported_marks[place], lacking, "sentence {index}");
            let mut expected = was_attributes.clone();
            expected
                .0
                .extend(lacking.iter().map(|name| Pattern::Application {
                    symbol: Symbol {
                        name: (*name).to_owned(),
                        sort_parameters: Vec::new(),
                    },
                    arguments: Vec::new(),
                }));
            assert_eq!(*now_attributes, expected);
        }
    }
}

/// Every native control, after the two meaning-preserving rewrites, is marked or refused only
/// because an axiom equates a symbol it would mark: no control carries an unmarked symbol whose
/// marks the classification does not know. The counts are printed for the record, not pinned.
#[test]
fn every_native_control_is_classified_and_refused_only_where_an_axiom_equates_a_symbol() {
    let controls = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls");
    let mut ids: Vec<_> = std::fs::read_dir(&controls)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|dir| dir.join("kore-k.toml").is_file())
        .collect();
    ids.sort();
    let (mut changed, mut unchanged, mut symbols, mut with_left) = (0, 0, 0, 0);
    let mut refused = Vec::new();
    let mut left_at_hooked = Vec::new();
    for dir in &ids {
        let id = dir.file_name().unwrap().to_string_lossy().into_owned();
        let case: toml::Value =
            toml::from_str(&std::fs::read_to_string(dir.join("kore-k.toml")).unwrap()).unwrap();
        let text = match &case["inputs"]["DEF"] {
            toml::Value::String(text) => text.clone(),
            other => std::fs::read_to_string(dir.join(other["$file"].as_str().unwrap())).unwrap(),
        };
        let wrapped = call(form_rewrites::wrap_rewrite_sides, &text);
        let added = call(form_rewrites::add_has_domain_values, text_of(&wrapped));
        match form_rewrites::mark_free_constructors(text_of(&added)) {
            Ok(json) => {
                let result: Value = serde_json::from_str(&json).unwrap();
                let marked = result["applied"].as_array().unwrap().len();
                assert_eq!(result["hypothesis"].is_null(), marked == 0, "{id}");
                if marked == 0 {
                    unchanged += 1;
                } else {
                    changed += 1;
                    symbols += marked;
                }
                let left = result["left"].as_array().unwrap();
                if !left.is_empty() {
                    with_left += 1;
                }
                let at_hooked: Vec<&str> = left
                    .iter()
                    .filter(|entry| entry["mark"] == "result-sort-hook")
                    .map(|entry| entry["symbol"].as_str().unwrap())
                    .collect();
                if !at_hooked.is_empty() {
                    left_at_hooked.push(format!("{id} {at_hooked:?}"));
                }
            }
            Err(error) => {
                assert!(
                    error.contains("it equates applications of"),
                    "{id}: {error}"
                );
                refused.push(id);
            }
        }
    }
    eprintln!(
        "{} controls: {changed} changed ({symbols} symbols marked), {unchanged} unchanged, {} \
         refused {refused:?}, {with_left} with symbols left, {} with a symbol left at a hooked \
         sort {left_at_hooked:?}",
        ids.len(),
        refused.len(),
        left_at_hooked.len()
    );
}

/// The DEF text of the native control `id`, after the two meaning-preserving rewrites.
fn control_after_meaning_rewrites(id: &str) -> String {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls")
        .join(id);
    let case: toml::Value =
        toml::from_str(&std::fs::read_to_string(dir.join("kore-k.toml")).unwrap()).unwrap();
    let text = match &case["inputs"]["DEF"] {
        toml::Value::String(text) => text.clone(),
        other => std::fs::read_to_string(dir.join(other["$file"].as_str().unwrap())).unwrap(),
    };
    let wrapped = call(form_rewrites::wrap_rewrite_sides, &text);
    let added = call(form_rewrites::add_has_domain_values, text_of(&wrapped));
    text_of(&added).to_owned()
}

/// The controls that declare the constants z and w with no attribute at YL, a sort hooked
/// LIST.List: both are left (`result-sort-hook`, the reason naming each), while the bare constant
/// q at the hookless S, and the cell symbols, are marked, so the hook is what leaves z and w.
#[test]
fn the_bare_constants_at_a_list_hooked_sort_are_left_in_each_control_that_declares_them() {
    for (id, extra) in [
        ("c2774-listcell-t446-list-nojunk-dropped", &[][..]),
        ("c3570-condnfnarrow-cell-nojunk-apart-splits", &[][..]),
        ("c3571-condnfnarrow-nojunk-no-base-nomodel", &[][..]),
        (
            "c3573-condnfnarrow2-nojunk-three-apart-nomodel",
            &["Lbla", "Lblb", "Lblc"][..],
        ),
    ] {
        let result = call(
            form_rewrites::mark_free_constructors,
            &control_after_meaning_rewrites(id),
        );
        let left: Vec<(&str, &str)> = result["left"]
            .as_array()
            .unwrap()
            .iter()
            .map(|left| {
                (
                    left["symbol"].as_str().unwrap(),
                    left["mark"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(
            left,
            [
                ("inj", "sortInjection"),
                ("Lblz", "result-sort-hook"),
                ("Lblw", "result-sort-hook"),
            ],
            "{id}"
        );
        for entry in &result["left"].as_array().unwrap()[1..] {
            let symbol = entry["symbol"].as_str().unwrap();
            let reason = entry["reason"].as_str().unwrap();
            assert!(
                reason.starts_with(&format!(
                    "symbol {symbol} is marked neither function nor constructor and its result \
                     sort SortYL{{}} carries hook{{}}(\"LIST.List\")"
                )),
                "{id}: {reason}"
            );
        }
        let applied: Vec<&str> = result["applied"]
            .as_array()
            .unwrap()
            .iter()
            .map(|marked| marked["symbol"].as_str().unwrap())
            .collect();
        let mut expected = vec!["Lbly", "Lblys", "Lblq"];
        expected.extend_from_slice(extra);
        assert_eq!(applied, expected, "{id}");
    }
}

/// c246 declares the constant z with `functional{}()` at N, a sort hooked INT.Int, and marks
/// every other symbol itself (r and k constructors, the LIST symbols hooked functions). z is left
/// (`result-sort-hook`, the reason naming N and its hook): the hook fixes N's elements, the
/// integers, and `functional{}()` states only that z denotes one of them, not that z generates a
/// new one. So nothing is marked, the text is the input's, and no hypothesis is taken. The
/// contrast, the same `functional{}()` constant at a hookless sort, which is marked, is in
/// k-rust-kore's `a_symbol_at_a_hooked_sort_is_left_whatever_its_attributes_and_at_a_hookless_sort_is_marked`.
#[test]
fn the_functional_constant_at_an_int_hooked_sort_in_c246_is_left_and_nothing_is_marked() {
    let input = control_after_meaning_rewrites("c246-collslice-list-index-arg");
    let result = call(form_rewrites::mark_free_constructors, &input);
    let left: Vec<(&str, &str)> = result["left"]
        .as_array()
        .unwrap()
        .iter()
        .map(|left| {
            (
                left["symbol"].as_str().unwrap(),
                left["mark"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(left, [("Lblz", "result-sort-hook")]);
    let reason = result["left"][0]["reason"].as_str().unwrap();
    assert!(
        reason.starts_with(
            "symbol Lblz is marked neither function nor constructor and its result sort SortN{} \
             carries hook{}(\"INT.Int\"), which fixes the sort's elements"
        ),
        "{reason}"
    );
    assert_eq!(result["applied"], json!([]));
    assert!(result["hypothesis"].is_null());
    assert_eq!(text_of(&result), input);
}

/// The text written states each mark and axiom added, so the run takes no hypothesis beyond the
/// t397 default reading, recorded in `readings`; here no symbol is left, so `readings` is `[]`.
/// The contrast, a `functional{}()` constant at a hooked sort, takes that reading by its id.
#[test]
fn the_kompile_shape_json_lists_each_mark_and_axiom_and_takes_only_the_readings_it_records() {
    let text = "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} []\n  symbol f{}(S{}) : S{} \
                [function{}()]\nendmodule []\n";
    let shaped = call(form_rewrites::kompile_shape, text);
    assert!(shaped.get("hypothesis").is_none());
    let entry = |sentence: usize, symbol: Value, added: &str| {
        json!({ "module": "M", "sentence": sentence, "symbol": symbol, "other": null,
                "sort": "S{}", "added": added })
    };
    assert_eq!(
        shaped["applied"],
        json!([
            entry(1, json!("a"), "constructor-mark"),
            entry(1, json!("a"), "functional-mark"),
            entry(1, json!("a"), "injective-mark"),
            entry(3, json!("a"), "functional-axiom"),
            entry(4, Value::Null, "no-junk-axiom"),
        ])
    );
    assert_eq!(shaped["skipped"], json!([]));
    assert_eq!(shaped["contradictions"], json!([]));
    // No symbol is left, so no reading of an attribute is taken.
    assert_eq!(shaped["readings"], json!([]));
    let written = read(text_of(&shaped));
    let expected = read(
        "[]\nmodule M\n  sort S{} []\n  symbol a{}() : S{} [constructor{}(), functional{}(), \
         injective{}()]\n  symbol f{}(S{}) : S{} [function{}()]\n  axiom{R} \\exists{R}(Val:S{}, \
         \\equals{S{}, R}(Val:S{}, a{}())) [functional{}()]\n  axiom{} \\or{S{}}(a{}(), \
         \\bottom{S{}}()) [constructor{}()]\nendmodule []\n",
    );
    assert_eq!(written, expected);
    let again = call(form_rewrites::kompile_shape, text_of(&shaped));
    assert_eq!(again["applied"], json!([]));
    assert_eq!(again["contradictions"], json!([]));
    assert_eq!(text_of(&again), text_of(&shaped));

    let hooked = "[]\nmodule M\n  hooked-sort I{} [hook{}(\"INT.Int\")]\n  symbol z{}() : I{} \
                  [functional{}()]\nendmodule []\n";
    let left = call(form_rewrites::kompile_shape, hooked);
    assert_eq!(left["left"][0]["symbol"], json!("z"));
    assert_eq!(left["applied"][0]["added"], json!("functional-axiom"));
    assert_eq!(
        left["readings"],
        json!(["kk:t397-functional-attribute-alone#functional-axiom"])
    );
}

/// An anywhere symbol overloaded by a constructor of its own sort (the c380-ovl-covered-lower
/// shape): the overload equation and the no-confusion axiom deny each other, listed under
/// `contradictions` on both runs, while the second run's `applied` is empty.
#[test]
fn the_kompile_shape_json_lists_an_overload_contradicting_a_no_confusion_on_every_run() {
    let text = "[]\nmodule M\n  sort SortE{} []\n  sort SortV{} []\n  \
                symbol inj{From, To}(From) : To [sortInjection{}()]\n  \
                symbol Lblv{}() : SortV{} []\n  \
                symbol LblsumEE{}(SortE{}, SortE{}) : SortE{} [anywhere{}(), functional{}(), \
                injective{}()]\n  \
                symbol LblsumEI{}(SortE{}, SortV{}) : SortE{} [constructor{}(), functional{}(), \
                injective{}()]\n  \
                axiom{R} \\exists{R}(Val:SortE{}, \\equals{SortE{}, R}(Val:SortE{}, \
                inj{SortV{}, SortE{}}(From:SortV{}))) [subsort{SortV{}, SortE{}}()]\n  \
                axiom{R} \\equals{SortE{}, R}(LblsumEE{}(K0:SortE{}, inj{SortV{}, SortE{}}(K1:SortV{})), \
                LblsumEI{}(K0:SortE{}, K1:SortV{})) [symbol-overload{}(LblsumEE{}(), LblsumEI{}())]\n\
                endmodule []\n";
    let expected = json!([{ "module": "M", "sentence": 7, "symbol": "LblsumEE",
                            "other": "LblsumEI", "sort": "SortE{}",
                            "kind": "overload-vs-no-confusion" }]);
    let shaped = call(form_rewrites::kompile_shape, text);
    assert_eq!(shaped["contradictions"], expected);
    let again = call(form_rewrites::kompile_shape, text_of(&shaped));
    assert_eq!(again["applied"], json!([]));
    assert_eq!(again["contradictions"], expected);
}

/// c2251 declares a..e with no attribute at a sort hooked BOOL.Bool: the conversion leaves all
/// five (`result-sort-hook`, the reason naming the sort's hook) and writes no mark or axiom over
/// any of them, so no no-confusion axiom sets them apart; whether they are apart is what the
/// control leaves to its own sentences. The hookless contrast is k-rust-kore's
/// `kompile_shape_leaves_the_symbols_at_a_hooked_sort_and_shapes_them_at_a_hookless_one`.
#[test]
fn the_kompile_shape_of_c2251_leaves_its_constants_at_the_bool_hooked_sort() {
    let input = control_after_meaning_rewrites("c2251-finfollow-apart-cycle-bool");
    let shaped = call(form_rewrites::kompile_shape, &input);
    let left: Vec<(&str, &str)> = shaped["left"]
        .as_array()
        .unwrap()
        .iter()
        .map(|left| {
            (
                left["symbol"].as_str().unwrap(),
                left["mark"].as_str().unwrap(),
            )
        })
        .collect();
    let constants = ["Lbla", "Lblb", "Lblc", "Lbld", "Lble"];
    assert_eq!(
        left,
        constants.map(|symbol| (symbol, "result-sort-hook")),
        "{shaped}"
    );
    for entry in shaped["left"].as_array().unwrap() {
        let reason = entry["reason"].as_str().unwrap();
        assert!(reason.contains("carries hook{}(\"BOOL.Bool\")"), "{reason}");
    }
    for entry in shaped["applied"].as_array().unwrap() {
        for name in ["symbol", "other"] {
            let symbol = entry[name].as_str().unwrap_or("");
            assert!(!constants.contains(&symbol), "{entry}");
        }
    }
}

/// A census, not a policy: every native control after the two meaning-preserving rewrites,
/// converted. Every refusal has a known reason, and every control converted converts to itself a
/// second time, and leaves at a hooked sort exactly the symbols `markFreeConstructors` leaves
/// there, and besides them only anywhere symbols, which `markFreeConstructors` leaves for their
/// own `anywhere` mark. Counts, and the controls where the refusals differ from where `markFreeConstructors`
/// refuses or leaves a symbol for a mark of evaluation, are printed for the record, not pinned.
#[test]
fn every_native_control_is_shaped_to_a_fixed_point_or_refused_for_a_known_reason() {
    let controls = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls");
    let mut ids: Vec<_> = std::fs::read_dir(&controls)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|dir| dir.join("kore-k.toml").is_file())
        .collect();
    ids.sort();
    let (mut shaped, mut unchanged) = (0, 0);
    let mut added: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut skipped: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut refused: std::collections::BTreeMap<&str, Vec<String>> =
        std::collections::BTreeMap::new();
    let mut mismatched = Vec::new();
    let mut total_functions = Vec::new();
    let mut contradicting = Vec::new();
    let mut anywhere_left = Vec::new();
    // Each addition naming a symbol left at a hooked sort, by control: its functional axiom, its
    // own `functional{}()` read (or that axiom's attribute), and nothing else.
    let mut left_functional = Vec::new();
    for dir in &ids {
        let id = dir.file_name().unwrap().to_string_lossy().into_owned();
        let case: toml::Value =
            toml::from_str(&std::fs::read_to_string(dir.join("kore-k.toml")).unwrap()).unwrap();
        let text = match &case["inputs"]["DEF"] {
            toml::Value::String(text) => text.clone(),
            other => std::fs::read_to_string(dir.join(other["$file"].as_str().unwrap())).unwrap(),
        };
        let wrapped = call(form_rewrites::wrap_rewrite_sides, &text);
        let rewritten = call(form_rewrites::add_has_domain_values, text_of(&wrapped));
        let input = text_of(&rewritten);
        // A symbol left at a hooked sort is left by both alike (asserted below), so it is no
        // stop of markFreeConstructors' that the conversion could differ from.
        let (free_stops, free_left_at_hooked, free_left_anywhere) =
            match form_rewrites::mark_free_constructors(input) {
                Ok(json) => {
                    let result: Value = serde_json::from_str(&json).unwrap();
                    let (at_hooked, other): (Vec<Value>, Vec<Value>) = result["left"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .cloned()
                        .partition(|entry| entry["mark"] == "result-sort-hook");
                    let anywhere: Vec<String> = other
                        .iter()
                        .filter(|entry| entry["mark"] == "anywhere")
                        .map(|entry| entry["symbol"].as_str().unwrap().to_owned())
                        .collect();
                    (!other.is_empty(), Some(at_hooked), anywhere)
                }
                Err(_) => (true, None, Vec::new()),
            };
        match form_rewrites::kompile_shape(input) {
            Ok(json) => {
                let result: Value = serde_json::from_str(&json).unwrap();
                // The conversion also leaves an anywhere symbol at a hooked sort, which step 0c
                // leaves for its own `anywhere` mark.
                let (anywhere_at_hooked, other_left): (Vec<Value>, Vec<Value>) = result["left"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .cloned()
                    .partition(|entry| {
                        entry["mark"] == "result-sort-hook"
                            && entry["reason"]
                                .as_str()
                                .unwrap()
                                .starts_with("anywhere symbol ")
                    });
                if let Some(at_hooked) = &free_left_at_hooked {
                    assert_eq!(&json!(other_left), &json!(at_hooked), "{id}");
                    for entry in &anywhere_at_hooked {
                        assert!(
                            free_left_anywhere
                                .iter()
                                .any(|symbol| entry["symbol"] == symbol.as_str()),
                            "{id}: {entry}"
                        );
                    }
                }
                for entry in &anywhere_at_hooked {
                    anywhere_left.push(format!("{id} {}", entry["symbol"]));
                }
                let applied = result["applied"].as_array().unwrap();
                if applied.is_empty() {
                    unchanged += 1;
                } else {
                    shaped += 1;
                }
                let left = result["left"].as_array().unwrap();
                let is_left = |name: &Value| left.iter().any(|entry| entry["symbol"] == *name);
                let naming_left: Vec<&Value> = applied
                    .iter()
                    .filter(|entry| is_left(&entry["symbol"]) || is_left(&entry["other"]))
                    .collect();
                for entry in &naming_left {
                    let added = entry["added"].as_str().unwrap();
                    assert!(
                        entry["other"].is_null()
                            && ["functional-axiom", "functional-attribute"].contains(&added),
                        "{id}: {entry}"
                    );
                    left_functional.push(format!("{id} {} {added}", entry["symbol"]));
                }
                let readings = if naming_left.is_empty() {
                    json!([])
                } else {
                    json!(["kk:t397-functional-attribute-alone#functional-axiom"])
                };
                assert_eq!(result["readings"], readings, "{id}");
                for entry in applied {
                    *added
                        .entry(entry["added"].as_str().unwrap().to_owned())
                        .or_default() += 1;
                }
                // The total functions given a mark or an axiom, by control.
                let written = read(text_of(&result));
                let functions: Vec<&str> = written.modules[0]
                    .sentences
                    .iter()
                    .filter_map(|sentence| match sentence {
                        Sentence::SymbolDeclaration {
                            symbol, attributes, ..
                        } if attribute(attributes, "function").is_some() => {
                            Some(symbol.name.as_str())
                        }
                        _ => None,
                    })
                    .collect();
                if applied
                    .iter()
                    .any(|entry| functions.contains(&entry["symbol"].as_str().unwrap_or("")))
                {
                    total_functions.push(id.clone());
                }
                for entry in result["skipped"].as_array().unwrap() {
                    *skipped
                        .entry(entry["reason"].as_str().unwrap().to_owned())
                        .or_default() += 1;
                }
                for entry in result["contradictions"].as_array().unwrap() {
                    contradicting.push(format!(
                        "{id} ({} {} vs {} at {}, sentence {})",
                        entry["kind"].as_str().unwrap(),
                        entry["symbol"].as_str().unwrap(),
                        entry["other"].as_str().unwrap(),
                        entry["sort"].as_str().unwrap(),
                        entry["sentence"],
                    ));
                }
                let again = call(form_rewrites::kompile_shape, text_of(&result));
                assert_eq!(again["applied"], json!([]), "{id}");
                assert_eq!(again["readings"], json!([]), "{id}");
                assert_eq!(again["contradictions"], result["contradictions"], "{id}");
                assert_eq!(text_of(&again), text_of(&result), "{id}");
                if free_stops {
                    mismatched.push(format!("{id} (shaped)"));
                }
            }
            Err(error) => {
                // The arms test phrases in turn; the later reasons' phrases come first, as an
                // earlier reason's phrase may occur in them.
                let reason = if error.contains("carries anywhere but") {
                    "anywhere-declaration"
                } else if error.contains("not the overload equation kompile writes") {
                    "overload-form"
                } else if error.contains("equates the symbol's applications with other patterns") {
                    "law-on-constructor"
                } else if error.contains("whose law axioms kompile writes for a function of one")
                    || error.contains("which kompile writes on a constructor of one")
                {
                    "law-form"
                } else if error.contains("it equates applications of") {
                    "equated-constructor"
                } else if error.contains("shows its applications evaluated") {
                    "evaluated-class"
                } else if error.contains("does not know") {
                    "unknown-attribute"
                } else if error.contains("sort parameters") {
                    "parametric"
                } else if error.contains("modules, not one") {
                    "module-count"
                } else if error.contains("carries sortInjection but") {
                    "injection-declaration"
                } else if error.contains("outside the subsort relation") {
                    "injection-outside-relation"
                } else if error.contains("cycle through") {
                    "subsort-cycle"
                } else if error.contains("not the subsort axiom")
                    || error.contains("does not declare the sort injection")
                    || error.contains("does not name two")
                {
                    "subsort-form"
                } else if error.contains("overloading symbol") {
                    "overloaded-constructor"
                } else {
                    panic!("{id}: {error}")
                };
                refused.entry(reason).or_default().push(id.clone());
                if !free_stops {
                    mismatched.push(format!("{id} (refused: {error})"));
                }
            }
        }
    }
    let counts: Vec<String> = refused
        .iter()
        .map(|(reason, ids)| format!("{reason} {}", ids.len()))
        .collect();
    eprintln!(
        "{} controls: {shaped} shaped, {unchanged} unchanged, {} refused ({}); added {added:?}; \
         no-junk skipped {skipped:?}; refused {refused:?}; total functions shaped in \
         {total_functions:?}; contradictions in {contradicting:?}; anywhere symbols left at a \
         hooked sort {anywhere_left:?}; functional axioms of symbols left \
         {left_functional:?}; differing from markFreeConstructors' stops {mismatched:?}",
        ids.len(),
        refused.values().map(Vec::len).sum::<usize>(),
        counts.join(", ")
    );
    assert!(shaped > 0);
}

/// The native control the LLVM wrap was found on: hooked Float sorts, hand-written fact axioms.
const C320: &str = include_str!(
    "../../../krs/semantics/kore/native/controls/c320-floatslice-values/c320-floatslice-values.kore"
);

#[test]
fn the_k_prelude_opens_c320_and_its_own_sentences_follow_unchanged() {
    let added = call(form_rewrites::add_k_prelude, C320);
    assert_eq!(
        added["applied"],
        json!([
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 0, "kind": "sort", "name": "SortK" },
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 1, "kind": "sort", "name": "SortKItem" },
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 2, "kind": "symbol", "name": "inj" },
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 3, "kind": "axiom", "name": null },
        ])
    );
    let before = read(C320);
    let after = read(text_of(&added));
    assert_eq!(after.modules.len(), 1);
    assert_eq!(
        after.modules[0].sentences[4..],
        before.modules[0].sentences[..]
    );
    let prelude = k_rust::llvm_wrap::k_prelude_sentences();
    assert_eq!(after.modules[0].sentences[..4], prelude[..]);
    // A second run writes nothing: the text now holds each prelude sentence, as the prelude has it.
    let again = call(form_rewrites::add_k_prelude, text_of(&added));
    assert_eq!(text_of(&again), text_of(&added));
    assert_eq!(
        again["applied"],
        json!([
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 0, "kind": "reused", "name": "SortK" },
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 1, "kind": "reused", "name": "SortKItem" },
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 2, "kind": "reused", "name": "inj" },
            { "module": "C320-FLOATSLICE-VALUES", "sentence": 3, "kind": "reused", "name": null },
        ])
    );
}

/// The identities' JSON over a native control: each entry names its identity and statement, and
/// the text reads back as the input with the listed change.
#[test]
fn the_identity_json_names_each_identity_applied() {
    let c705 = include_str!(
        "../../../krs/semantics/kore/native/controls/c705-lhs-top-step/c705-lhs-top-step.kore"
    );
    let named = call(form_rewrites::name_left_side_tops, c705);
    let applied = named["applied"].as_array().unwrap();
    assert_eq!(applied.len(), 1);
    assert_eq!(applied[0]["identity"], "top-argument-fresh-variable");
    assert_eq!(applied[0]["sort"], "SortExp{}");
    assert_eq!(applied[0]["name"], "VarTop0:SortExp{}");
    assert!(applied[0]["statement"].as_str().unwrap().contains("fresh"));
    let before = read(c705);
    let after = read(text_of(&named));
    let index = usize::try_from(applied[0]["sentence"].as_u64().unwrap()).unwrap();
    for (position, (old, new)) in before.modules[0]
        .sentences
        .iter()
        .zip(&after.modules[0].sentences)
        .enumerate()
    {
        assert_eq!(old == new, position != index, "sentence {position}");
    }
    let c95 = include_str!(
        "../../../krs/semantics/kore/native/controls/c95-alias-validity-undecided/c95-alias-validity-undecided.kore"
    );
    let dropped: Value =
        serde_json::from_str(&form_rewrites::drop_unapplied_aliases(c95, &["Lbla{}()"]).unwrap())
            .unwrap();
    assert_eq!(dropped["applied"][0]["identity"], "unapplied-alias-dropped");
    assert_eq!(dropped["applied"][0]["name"], "fix");
    let before = read(c95);
    let after = read(text_of(&dropped));
    assert_eq!(
        after.modules[0].sentences.len() + 1,
        before.modules[0].sentences.len()
    );
    assert!(form_rewrites::drop_unapplied_aliases(c95, &["Lbla{}("]).is_err());
}

/// A text rewrite of the binding: a definition's text to its JSON result, or the refusal.
type Rewrite = fn(&str) -> Result<String, String>;

/// Every native control through the four identity rewrites: which controls each touches. The
/// identities keep meaning wherever they apply; this pins where they apply, so that a control the
/// LLVM wrap newly changes is seen. Each control's text reads back (the rewrites check it).
#[test]
fn the_identities_touch_only_the_controls_they_were_admitted_for() {
    let controls = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../krs/semantics/kore/native/controls");
    let mut ids: Vec<_> = std::fs::read_dir(&controls)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|dir| dir.join("kore-k.toml").is_file())
        .collect();
    ids.sort();
    let mut touched: Vec<(String, String)> = Vec::new();
    for dir in &ids {
        let id = dir.file_name().unwrap().to_string_lossy().into_owned();
        let case: toml::Value =
            toml::from_str(&std::fs::read_to_string(dir.join("kore-k.toml")).unwrap()).unwrap();
        let text = match &case["inputs"]["DEF"] {
            toml::Value::String(text) => text.clone(),
            other => std::fs::read_to_string(dir.join(other["$file"].as_str().unwrap())).unwrap(),
        };
        let rewrites: [(&str, Rewrite); 3] = [
            ("tops", form_rewrites::name_left_side_tops),
            ("terminate", form_rewrites::terminate_equation_arguments),
            ("bind", form_rewrites::bind_membership_variables),
        ];
        for (name, rewrite) in rewrites {
            let result = call(rewrite, &text);
            if !result["applied"].as_array().unwrap().is_empty() {
                touched.push((id.clone(), name.to_owned()));
            } else {
                assert_eq!(text_of(&result), text, "{id} {name}");
            }
        }
        let dropped: Value =
            serde_json::from_str(&form_rewrites::drop_unapplied_aliases(&text, &[]).unwrap())
                .unwrap();
        if !dropped["applied"].as_array().unwrap().is_empty() {
            touched.push((id.clone(), "drop".to_owned()));
        }
    }
    let touched: Vec<(&str, &str)> = touched
        .iter()
        .map(|(id, name)| (id.as_str(), name.as_str()))
        .collect();
    eprintln!("{touched:?}");
    assert_eq!(touched, TOUCHED);
}

/// The six admitted cases (a8, 2026-11-29), and c18, whose premise names the membership variable:
/// the identity holds there too, and c18 stays outside the backend's fragment by its non-Bool
/// premise.
///
/// Admitted 2026-12-01, each at a site of its identity's form, where the identity holds for
/// every pattern: c2200's equation for k ends its argument conjunction with a bare `\in`
/// (`terminate`, `\and{R}(φ, \top{R}()) = φ`); c1339's and c2206's equation f(X0) = j(X0) and
/// c4050's and c4051's owise equation f(X0) = g(X0) have the argument conjunct `\in(X0, P)` with
/// `X0` free in the right operand (`bind`, `X ∈ P` exactly where `X ∈ P ∩ {X}`).
const TOUCHED: [(&str, &str); 12] = [
    ("c10-t211-owise-premise", "terminate"),
    ("c1339-worseev-t493-equated-and-form", "bind"),
    ("c18-undefined-premise", "bind"),
    ("c2200-fnargs-string-total", "terminate"),
    ("c2206-worseev-t12-default-nomodel-beside-ticket", "bind"),
    ("c24-self-equation", "bind"),
    ("c4050-audit2-t214-owise-unvalued", "bind"),
    ("c4051-audit2-t214-owise-both-read", "bind"),
    ("c705-lhs-top-step", "tops"),
    ("c706-lhs-top-and-apart", "tops"),
    ("c840-selfcyc-self-application-final", "bind"),
    ("c95-alias-validity-undecided", "drop"),
];
