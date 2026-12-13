//! `kink-flow coverage`'s syntax family at depth 1: a production of an authored sort is reached
//! when a fired instance of a sentence touched it, as the left-hand side's inspected
//! production, as the head of an operand the sentence reads, or as the right-hand side's built
//! production; a production only carried in a state, or bound and never read, is not, and an
//! unreached one is a target naming the rules that inspect it. Of an axiom with several
//! alternatives, what the alternative a fired instance took inspects is reached, not what the
//! others inspect.
//!
//! The fixtures are written here: every program ends by itself within a few steps, and the
//! manifest's `[budget] time_ms` is far above what such a run takes (R4-WALLCLOCK), so no result
//! depends on a clock.

use kink_flow::{
    cli::{EXIT_YES, coverage},
    coverage::CoverageOptions,
};
use serde_json::{Value, json};
use std::{fs, path::Path};

const SYN_K: &str = r#"module SYN-SYNTAX
  imports INT-SYNTAX
  syntax Val ::= num(Int) [symbol(num)]
  syntax Flag ::= "none" [symbol(none)] | flag() [symbol(flag)]
  syntax Note ::= note(Int) [symbol(note)]
  syntax Instr ::= push(Val) [symbol(push)] | mark() [symbol(mark)] | pop() [symbol(pop)]
  syntax Pgm ::= Instr | Instr ";" Pgm [symbol(seq)]
endmodule

module SYN
  imports SYN-SYNTAX
  imports INT
  configuration <k> $PGM:Pgm </k> <acc> .K </acc> <flag> none </flag> <log> note(0) </log>
  rule [seq]: <k> I:Instr ; P:Pgm => I ~> P ... </k>
  rule [push]: <k> push(V) => .K ... </k> <acc> _ => V </acc>
  rule [mark]: <k> mark() => .K ... </k> <flag> _ => flag() </flag>
  rule [pop]: <k> pop() => .K ... </k> <acc> _ => .K </acc>
endmodule
"#;

/// A rule whose left-hand side is a disjunction: k-rust loads one rule per disjunct, under one
/// id.
const ALT_K: &str = r#"module ALT-SYNTAX
  syntax Instr ::= alpha() [symbol(alpha)] | beta() [symbol(beta)]
  syntax Pgm ::= Instr | Instr ";" Pgm [symbol(seq)]
endmodule

module ALT
  imports ALT-SYNTAX
  configuration <k> $PGM:Pgm </k>
  rule [seq]: <k> I:Instr ; P:Pgm => I ~> P ... </k>
  rule [either]: <k> (alpha() #Or beta()) => .K ... </k>
endmodule
"#;

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-syntax-{}", std::process::id()))
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// The coverage document of the fixture with `programs`, each `(id, text)`.
fn document(name: &str, programs: &[(&str, &str)]) -> Value {
    document_of(name, ("syn.k", SYN_K, "SYN"), programs)
}

/// The coverage document of the specification `(file, text, main module)`, whose syntax module
/// is the main module's name with `-SYNTAX`, with `programs`, each `(id, text)`.
fn document_of(
    name: &str,
    (file, text, main): (&str, &str, &str),
    programs: &[(&str, &str)],
) -> Value {
    let dir = scratch(name);
    fs::write(dir.join(file), text).unwrap();
    // R4-WALLCLOCK: every run ends by itself within a few steps, far below this bound.
    let mut manifest = format!(
        "[spec]\nentry = \"{file}\"\nmain_module = \"{main}\"\nsyntax_module = \
         \"{main}-SYNTAX\"\n\n[budget]\ntime_ms = 600000\n"
    );
    for (id, text) in programs {
        manifest.push_str(&format!(
            "\n[[program]]\nid = \"{id}\"\ntext = \"{text}\"\n"
        ));
    }
    fs::write(dir.join("FLOW.toml"), manifest).unwrap();
    let (mut document, status) = coverage(&dir.join("FLOW.toml"), &CoverageOptions::default());
    assert_eq!(status, EXIT_YES, "{document:#}");
    kink_flow::coverage::derive(&mut document, &kink_flow::cli::KinkFlowSpelling);
    document
}

/// The syntax item of the production whose symbol is `symbol`.
fn production<'d>(document: &'d Value, symbol: &str) -> &'d Value {
    document["families"]["syntax"]["items"]
        .as_array()
        .unwrap_or_else(|| panic!("no syntax items: {document:#}"))
        .iter()
        .find(|item| item["symbol"] == symbol)
        .unwrap_or_else(|| panic!("no production {symbol}: {document:#}"))
}

/// `(inspected_by, operand_of, built_by)` of a syntax item.
fn touches(item: &Value) -> (Value, Value, Value) {
    (
        item["inspected_by"].clone(),
        item["operand_of"].clone(),
        item["built_by"].clone(),
    )
}

mod kink_tier {
    use super::*;

    /// One program, `push(num(1)) ; mark()`, touches each production one way or several:
    /// - `push` is inspected by the rule `push`, and is the head of the operand `I` of `seq`;
    /// - `num` is inspected and built by no rule, and is reached only as the head of the operand
    ///   `V` that `push` takes (through its injection into `K`) and puts in `<acc>`;
    /// - `flag` is reached only as what `mark` builds;
    /// - `none` is in `<flag>` until `mark` overwrites it (`<flag> _ => flag() </flag>`): `mark`
    ///   binds it and never reads it, so the step carried it and dropped it, and `none` is
    ///   unreached, with a target, though no rule inspects or builds it;
    /// - `note` sits in the `<log>` cell from the initial state to the end: every rule carries the
    ///   cell in a variable whose head is the cell's own, so `note` is unreached, and no rule
    ///   inspects or builds it;
    /// - `pop` is unreached, and its target names the rule that inspects it.
    ///
    /// The universe is the constructors of the sorts the specification declares, with no function,
    /// cell or library production.
    #[test]
    #[ignore = "kink"]
    fn a_production_is_reached_where_a_fired_instance_touched_it() {
        let document = document("touched", &[("p", "push(num(1)) ; mark()")]);
        let program = || json!(["p"]);
        let none = || json!([]);
        assert_eq!(
            touches(production(&document, "Lblpush")),
            (program(), program(), none()),
            "{document:#}"
        );
        assert_eq!(
            touches(production(&document, "Lblnum")),
            (none(), program(), none())
        );
        assert_eq!(
            touches(production(&document, "Lblflag")),
            (none(), none(), program())
        );
        for symbol in ["Lblpush", "Lblnum", "Lblflag", "Lblmark", "Lblseq"] {
            let item = production(&document, symbol);
            assert_eq!(item["status"], "reached", "{symbol}: {item:#}");
            assert_eq!(item["covered"], true, "{symbol}");
            assert_eq!(item["reached_by"], program(), "{symbol}");
        }
        let none_item = production(&document, "Lblnone");
        assert_eq!(none_item["status"], "unreached", "{none_item:#}");
        assert_eq!(touches(none_item), (none(), none(), none()));
        assert_eq!(none_item["inspecting_rules"], none());
        assert_eq!(none_item["building_rules"], none());
        let note = production(&document, "Lblnote");
        assert_eq!(note["status"], "unreached", "{note:#}");
        assert_eq!(touches(note), (none(), none(), none()));
        assert_eq!(note["inspecting_rules"], none());
        assert_eq!(note["building_rules"], none());
        let pop = production(&document, "Lblpop");
        assert_eq!(pop["status"], "unreached", "{pop:#}");
        assert_eq!(pop["inspecting_rules"], json!(["rule:SYN.pop"]));
        assert_eq!(pop["sort"], "Instr");
        let symbols = document["families"]["syntax"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["symbol"].as_str().unwrap().to_owned())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            symbols,
            [
                "Lblflag", "Lblmark", "Lblnone", "Lblnote", "Lblnum", "Lblpop", "Lblpush", "Lblseq"
            ]
            .map(str::to_owned)
            .into_iter()
            .collect()
        );
        let syntax = &document["families"]["syntax"];
        assert_eq!(syntax["obligations"], 8, "{syntax:#}");
        assert_eq!(syntax["covered"], 5);
        assert_eq!(
            syntax["counts"]["productions"],
            json!({"obligations": 8, "covered": 5, "waived": 0})
        );
        assert_eq!(
            syntax["counts"]["field_values"],
            json!({"obligations": 0, "covered": 0, "waived": 0})
        );
        // An unreached production is a target, in item order, naming the rules that inspect it.
        let targets = document["targets"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|target| target["family"] == "syntax")
            .collect::<Vec<_>>();
        let pop_id = pop["id"].as_str().unwrap();
        let note_id = note["id"].as_str().unwrap();
        let none_id = none_item["id"].as_str().unwrap();
        assert_eq!(
            targets
                .iter()
                .map(|target| target["item"].as_str().unwrap())
                .collect::<Vec<_>>(),
            [none_id, note_id, pop_id],
            "{document:#}"
        );
        assert_eq!(targets[0]["rules"], none());
        let none_text = targets[0]["text"].as_str().unwrap();
        assert!(
            none_text.contains("only a step that takes it as an operand reaches it"),
            "{none_text}"
        );
        let pop_target = targets[2];
        assert_eq!(pop_target["rules"], json!(["rule:SYN.pop"]));
        let text = pop_target["text"].as_str().unwrap();
        assert!(text.contains("rule:SYN.pop inspect it"), "{text}");
        assert_eq!(document["summary"]["per_family"]["syntax"]["open"], 3);
        // The verdicts rendering lists the open productions.
        let verdicts = kink_flow::verdicts::verdicts(&document).unwrap();
        assert!(
            verdicts.contains(&format!(
                "[coverage.syntax]\nopen = [\n  \"{none_id}\",\n  \"{note_id}\",\n  \"{pop_id}\",\n]\n"
            )),
            "{verdicts}"
        );
    }

    /// A program that touches nothing new reaches nothing new: adding `push(num(2))` beside the
    /// first program leaves every status and the open list as they were, and the second program is
    /// listed where it touched.
    #[test]
    #[ignore = "kink"]
    fn a_program_that_touches_nothing_new_moves_no_status() {
        let one = document("one", &[("p", "push(num(1)) ; mark()")]);
        let two = document(
            "two",
            &[("p", "push(num(1)) ; mark()"), ("q", "push(num(2))")],
        );
        let statuses = |document: &Value| {
            document["families"]["syntax"]["items"]
                .as_array()
                .unwrap()
                .iter()
                .map(|item| (item["id"].clone(), item["status"].clone()))
                .collect::<Vec<_>>()
        };
        assert_eq!(statuses(&one), statuses(&two));
        assert_eq!(
            production(&two, "Lblnum")["operand_of"],
            json!(["p", "q"]),
            "{two:#}"
        );
    }

    /// `either`'s left-hand side is `alpha() #Or beta()`, loaded as one rule per disjunct under
    /// one id. A program that runs `alpha()` fires the disjunct that inspects `alpha`: `alpha` is
    /// reached, inspected by `either`, and `beta`, which only the other disjunct inspects, is
    /// unreached, its target naming `either`, though the sentence `either` fired.
    #[test]
    #[ignore = "kink"]
    fn only_the_alternative_a_fired_instance_took_is_reached() {
        let document = document_of("alternative", ("alt.k", ALT_K, "ALT"), &[("l", "alpha()")]);
        let rules = document["families"]["rules"]["items"].as_array().unwrap();
        let either = rules
            .iter()
            .find(|rule| rule["id"] == "rule:ALT.either")
            .unwrap_or_else(|| panic!("no rule either: {document:#}"));
        assert_eq!(either["status"], "fired", "{either:#}");
        let alpha = production(&document, "Lblalpha");
        assert_eq!(alpha["status"], "reached", "{alpha:#}");
        assert_eq!(alpha["inspected_by"], json!(["l"]));
        let beta = production(&document, "Lblbeta");
        assert_eq!(beta["status"], "unreached", "{beta:#}");
        assert_eq!(touches(beta), (json!([]), json!([]), json!([])));
        assert_eq!(beta["inspecting_rules"], json!(["rule:ALT.either"]));
    }

    /// A front end's selection names each binder once. One binder under one axiom name with two
    /// caps is refused by the manifest (`syntax.binders`); under the axiom's label and its
    /// `UNIQUE_ID` (read from a run that selected it by label, whose record names the binder by
    /// its `UNIQUE_ID`) the specification is refused when the definition is loaded (stage
    /// `syntax`, reason `binder-selected-twice`), before any program runs.
    #[test]
    #[ignore = "kink"]
    fn a_binder_selected_twice_is_refused_before_any_run() {
        use kink_flow::manifest::{FlowManifest, SyntaxSelection};
        use std::collections::BTreeSet;
        let dir = scratch("twice");
        fs::write(dir.join("syn.k"), SYN_K).unwrap();
        fs::write(
            dir.join("FLOW.toml"),
            "[spec]\nentry = \"syn.k\"\nmain_module = \"SYN\"\nsyntax_module = \
             \"SYN-SYNTAX\"\n\n[budget]\ntime_ms = 600000\n\n[[program]]\nid = \"p\"\ntext = \
             \"push(num(1))\"\n",
        )
        .unwrap();
        let selection = |binders: &[(&str, usize)]| SyntaxSelection {
            sorts: ["Val", "Flag", "Note", "Instr", "Pgm"]
                .map(str::to_owned)
                .into_iter()
                .collect(),
            binders: binders
                .iter()
                .map(|(axiom, cap)| ((*axiom).to_owned(), "VarV".to_owned(), *cap))
                .collect::<BTreeSet<_>>(),
            ..SyntaxSelection::default()
        };
        let manifest = || FlowManifest::read(&dir.join("FLOW.toml")).unwrap();
        let refused = manifest()
            .with_syntax(selection(&[("SYN.push", 4), ("SYN.push", 8)]))
            .expect_err("one binder with two caps is refused");
        assert_eq!(refused.key, "syntax.binders", "{refused:?}");
        let by_label = manifest()
            .with_syntax(selection(&[("SYN.push", 4)]))
            .expect("one selection of a binder is accepted");
        let (document, _) = kink_flow::coverage::coverage(&by_label, &CoverageOptions::default());
        let binders = document["families"]["syntax"]["binders"]
            .as_array()
            .unwrap_or_else(|| panic!("no binders: {document:#}"));
        assert_eq!(binders.len(), 1, "{document:#}");
        let unique_id = binders[0]["axiom"].as_str().unwrap().to_owned();
        assert_ne!(unique_id, "SYN.push");
        let twice = manifest()
            .with_syntax(selection(&[("SYN.push", 4), (&unique_id, 4)]))
            .expect("the manifest cannot tell a label from a UNIQUE_ID");
        let (document, _) = kink_flow::coverage::coverage(&twice, &CoverageOptions::default());
        assert_eq!(document["spec"]["stage"], "syntax", "{document:#}");
        assert_eq!(document["spec"]["reason"], "binder-selected-twice");
        assert_eq!(document["programs"], json!([]));
    }
}

/// Tier-1 `parser_productions` tracks authored grammar productions (constructors, nested user-list
/// cons and empty terminators such as `A<B<>>`, `[token]` productions, and pre-expansion `[macro]`
/// productions) used in each accepted parse with `reached_by` program ids, while keeping rule-level
/// `families.syntax` reachability intact, excluding sorts unreachable from text start sorts,
/// persisting through the baseline result cache, supporting waivers and `kink.lock`, and leaving
/// `parser_productions` null unless enabled via `[coverage] parser_productions = true` or
/// `--parser-productions`.
#[test]
fn parser_productions_tracks_nested_ast_tokens_macros_and_lock_separately_from_rule_syntax() {
    use kink_flow::cli::{EXIT_YES, FrontEnd};
    use kink_flow::coverage::{CoverageOptions, Tier, command};
    use kink_flow::manifest::FlowManifest;

    let parser_k = r#"module PARSE-HELPER
  syntax Type ::= "secret" [private, symbol(secret)]
endmodule

module PARSE-SYNTAX
  imports PARSE-HELPER
  syntax TypeName ::= r"[A-Z][a-zA-Z0-9]*" [token]
  syntax Type ::= TypeName
                | TypeName "<" TypeArgs ">" [symbol(generic)]
                | "alias0" [macro, symbol(alias0)]
                | "unused()" [symbol(unused)]
  syntax TypeArgs ::= List{Type, ","} [symbol(typeArgsCons), terminator-symbol(typeArgsNil)]
  syntax UnusedSort ::= "dead" [symbol(dead)]
endmodule

module PARSE
  imports PARSE-SYNTAX
  configuration <k> $PGM:Type </k> <out> .K </out>
  rule alias0 => #token("A", "TypeName")<.TypeArgs>
  rule [preserve]: <k> T:Type => .K </k> <out> _ => T </out>
endmodule
"#;
    let dir = scratch("parser-productions");
    fs::write(dir.join("parse.k"), parser_k).unwrap();

    // 1. Default manifest (parser_productions omitted): families.parser_productions is null;
    //    `--parser-productions` CLI override computes it and leaves the lock unwritten.
    let base_flow = "\
[spec]
entry = \"parse.k\"
main_module = \"PARSE\"
syntax_module = \"PARSE-SYNTAX\"

[budget]
time_ms = 600000

[[program]]
id = \"nested-empty\"
text = \"A<B<>>\"

[[program]]
id = \"macro-sugar\"
text = \"alias0\"

[[program]]
id = \"rejected-unused-sort\"
text = \"not_dead\"
start_sort = \"UnusedSort\"
expect = { rejected = \"parse\" }
";
    let flow_path = dir.join("FLOW.toml");
    let lock_path = dir.join("kink.lock");
    fs::write(&flow_path, base_flow).unwrap();

    let manifest = FlowManifest::read(&flow_path).unwrap();
    let (off_doc, ok) = command(
        &manifest,
        &CoverageOptions {
            tier: Tier::One,
            ..CoverageOptions::default()
        },
        &FrontEnd::default(),
    );
    assert!(ok, "{off_doc:#}");
    assert!(off_doc["families"]["parser_productions"].is_null());
    assert!(
        off_doc["summary"]["per_family"]
            .get("parser_productions")
            .is_none()
    );

    // `--parser-productions` computes the family on demand without writing the lock.
    let (cli_on, ok) = command(
        &manifest,
        &CoverageOptions {
            tier: Tier::Two,
            parser_productions: true,
            lock: Some(lock_path.clone()),
            ..CoverageOptions::default()
        },
        &FrontEnd::default(),
    );
    assert!(ok, "{cli_on:#}");
    assert!(cli_on["families"]["parser_productions"].is_object());
    assert_eq!(cli_on["lock"]["status"], "not-written");
    assert_eq!(cli_on["lock"]["reason"], "parser-productions");
    assert!(!lock_path.exists());

    // `--parser-productions --locked` is refused by the CLI parser.
    let parse_err = kink_flow::cli::FlowCommand::parse(
        "coverage",
        kink_flow::cli::CommandFiles::default(),
        &[
            "--parser-productions".to_owned(),
            "--lock".to_owned(),
            lock_path.display().to_string(),
            "--locked".to_owned(),
        ],
    )
    .expect_err("--parser-productions --locked should be refused");
    assert!(parse_err.contains("--parser-productions"), "{parse_err}");

    // 2. Manifest opt-in (`[coverage] parser_productions = true`): full Tier-1 family, lockable,
    //    waivable, and verified on both cold and cached baseline runs.
    let enabled_flow = format!("[coverage]\nparser_productions = true\n\n{base_flow}");
    fs::write(&flow_path, &enabled_flow).unwrap();
    let manifest = FlowManifest::read(&flow_path).unwrap();
    let (doc, ok) = command(
        &manifest,
        &CoverageOptions {
            tier: Tier::One,
            ..CoverageOptions::default()
        },
        &FrontEnd::default(),
    );
    assert!(ok, "{doc:#}");

    // Rule-level `families.syntax` stays intact: `preserve` only sees outer head `generic` as an
    // operand; nested `typeArgsNil` (from `A<B<>>`) and `typeArgsCons` stay `unreached` in
    // `families.syntax`!
    let syntax_nil = doc["families"]["syntax"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["production"] == "typeArgsNil")
        .unwrap_or_else(|| panic!("missing typeArgsNil in syntax: {doc:#}"));
    assert_eq!(syntax_nil["status"], "unreached", "{syntax_nil:#}");
    assert_eq!(syntax_nil["reached_by"], json!([]));

    // Meanwhile, `families.parser_productions` sees `generic`, `typeArgsCons`, `typeArgsNil`,
    // authored `[token]` (`TypeName:token`), and pre-expansion `[macro]` (`alias0`), while
    // `unused` is unreached and unreachable `UnusedSort::dead` is excluded from the universe!
    let pp_items = doc["families"]["parser_productions"]["items"]
        .as_array()
        .unwrap();
    let find_pp = |id: &str| {
        pp_items
            .iter()
            .find(|item| item["id"] == id)
            .unwrap_or_else(|| panic!("missing {id} in parser_productions: {pp_items:#?}"))
    };
    assert!(
        pp_items.iter().all(|item| item["production"] != "dead"),
        "unreachable UnusedSort::dead (only named by rejected program) should not enter parser_productions: {pp_items:#?}"
    );
    assert!(
        pp_items.iter().all(|item| item["production"] != "secret"),
        "private imported production secret should not enter parser_productions: {pp_items:#?}"
    );
    assert_eq!(find_pp("parser:generic")["status"], "reached");
    assert_eq!(
        find_pp("parser:generic")["reached_by"],
        json!(["nested-empty"])
    );
    assert_eq!(find_pp("parser:typeArgsCons")["status"], "reached");
    assert_eq!(
        find_pp("parser:typeArgsCons")["reached_by"],
        json!(["nested-empty"])
    );
    assert_eq!(find_pp("parser:typeArgsNil")["status"], "reached");
    assert_eq!(
        find_pp("parser:typeArgsNil")["reached_by"],
        json!(["nested-empty"])
    );
    assert_eq!(find_pp("parser:TypeName:token")["status"], "reached");
    assert_eq!(find_pp("parser:TypeName:token")["kind"], "token");
    assert_eq!(
        find_pp("parser:TypeName:token")["reached_by"],
        json!(["nested-empty"])
    );
    assert_eq!(find_pp("parser:alias0")["status"], "reached");
    assert_eq!(
        find_pp("parser:alias0")["reached_by"],
        json!(["macro-sugar"])
    );
    assert_eq!(find_pp("parser:unused")["status"], "unreached");
    assert_eq!(find_pp("parser:unused")["reached_by"], json!([]));

    let pp_targets = doc["targets"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|target| target["family"] == "parser_productions")
        .collect::<Vec<_>>();
    assert_eq!(pp_targets.len(), 1, "{pp_targets:#?}");
    assert_eq!(pp_targets[0]["item"], "parser:unused");
    assert!(pp_targets[0]["fuzz"].is_null());

    // Cached second run produces identical `parser_productions` (persisted in result schema v31).
    let (cached_doc, ok) = command(
        &manifest,
        &CoverageOptions {
            tier: Tier::Two,
            lock: Some(lock_path.clone()),
            ..CoverageOptions::default()
        },
        &FrontEnd::default(),
    );
    assert!(ok, "{cached_doc:#}");
    assert_eq!(
        cached_doc["families"]["parser_productions"],
        doc["families"]["parser_productions"]
    );
    assert_eq!(cached_doc["lock"]["status"], "created");
    let lock_text = fs::read_to_string(&lock_path).unwrap();
    assert!(
        lock_text.contains("parser_productions = true\n"),
        "{lock_text}"
    );
    assert!(
        lock_text.contains("[coverage.parser_productions]\nopen = [\n  \"parser:unused\",\n]\n"),
        "{lock_text}"
    );

    // `--locked` confirms the lock is current; waiving `parser:unused` updates open/waived cleanly.
    let (locked_doc, status) = kink_flow::cli::coverage(
        &flow_path,
        &CoverageOptions {
            tier: Tier::Two,
            lock: Some(lock_path.clone()),
            locked: true,
            ..CoverageOptions::default()
        },
    );
    assert_eq!(status, EXIT_YES, "{locked_doc:#}");
    assert_eq!(locked_doc["lock"]["status"], "unchanged");

    let waived_flow = format!(
        "{enabled_flow}\n[[waiver]]\ncheck = \"obligation\"\nitem = \"parser:unused\"\n\
         cites = [\"parser:generic\"]\nreason = \"reserved syntax\"\n"
    );
    fs::write(&flow_path, &waived_flow).unwrap();
    let waived_manifest = FlowManifest::read(&flow_path).unwrap();
    let (waived_doc, ok) = command(
        &waived_manifest,
        &CoverageOptions {
            tier: Tier::One,
            ..CoverageOptions::default()
        },
        &FrontEnd::default(),
    );
    assert!(ok, "{waived_doc:#}");
    assert_eq!(
        waived_doc["summary"]["per_family"]["parser_productions"],
        json!({"obligations": 6, "covered": 5, "waived": 1, "open": 0})
    );
}

/// `[coverage] delegate_modules` excludes a delegated K module's rules, strictness heating items,
/// and syntax productions while letting fired delegated rules credit own-module productions,
/// persists `delegate_modules` in `kink.lock`, and rejects invalid delegation configs fail-closed.
#[test]
fn delegate_modules_excludes_delegated_module_obligations_and_persists_in_lock() {
    use kink_flow::{FlowManifest, FrontEnd, coverage::{DELEGATED_DEPENDENCY, Tier, command}};

    const LAYERED_K: &str = r#"module BASE-SYNTAX
  imports INT-SYNTAX
  syntax Val ::= num(Int) [symbol(num)]
  syntax Expr ::= Val
                | push(Val) [symbol(push)]
                | dead() [symbol(dead)]
                | strictOp(Expr) [symbol(strictOp), strict]
  syntax KResult ::= Val
endmodule

module BASE
  imports BASE-SYNTAX
  imports INT
  configuration <k> $PGM:Expr </k> <acc> .K </acc>
  rule [base-push]: <k> push(V:Val) => .K ... </k> <acc> _ => V </acc>
  rule [base-dead]: <k> dead() => .K ... </k>
  rule [base-strict]: <k> strictOp(V:Val) => V ... </k>
endmodule

module EXT-SYNTAX
  imports BASE-SYNTAX
  syntax Val ::= extVal(Int) [symbol(extVal)]
               | extOperand(Int) [symbol(extOperand)]
  syntax Expr ::= extCmd(Int) [symbol(extCmd)]
endmodule

module EXT
  imports EXT-SYNTAX
  imports BASE
  rule [ext-cmd]: <k> extCmd(N:Int) => push(extVal(N)) ... </k>
endmodule
"#;

    // Fail-closed validation: `delegate_packages` is rejected on raw K flows, and empty /
    // duplicate entries in `delegate_modules` are rejected at decode.
    for (snippet, expected_key) in [
        ("delegate_packages = [\"base\"]", "coverage.delegate_packages"),
        ("delegate_modules = [\"\"]", "coverage.delegate_modules"),
        ("delegate_modules = [\"BASE\", \"BASE\"]", "coverage.delegate_modules"),
    ] {
        let bad = format!(
            "[spec]\nentry = \"layered.k\"\nmain_module = \"EXT\"\n\n[coverage]\n{snippet}\n\n\
             [[program]]\nid = \"p\"\ntext = \"extCmd(1)\"\n"
        );
        let err = FlowManifest::decode(&bad, Path::new("corpus"))
            .expect_err(&format!("expected refusal for {snippet}"));
        assert_eq!(err.key, expected_key, "{err}");
    }

    let dir = scratch("delegate-modules");
    fs::write(dir.join("layered.k"), LAYERED_K).unwrap();
    let flow_path = dir.join("FLOW.toml");
    let lock_path = dir.join("kink.lock");
    fs::write(
        &flow_path,
        "[spec]\nentry = \"layered.k\"\nmain_module = \"EXT\"\nsyntax_module = \"EXT-SYNTAX\"\n\n\
         [budget]\ntime_ms = 600000\n\n\
         [coverage]\ndelegate_modules = [\"BASE\", \"BASE-SYNTAX\"]\n\n\
         [[program]]\nid = \"cmd\"\ntext = \"extCmd(7)\"\n\n\
         [[program]]\nid = \"via-base\"\ntext = \"push(extOperand(3))\"\n",
    )
    .unwrap();

    let manifest = FlowManifest::read(&flow_path).unwrap();
    let (doc, ok) = command(
        &manifest,
        &CoverageOptions {
            tier: Tier::Two,
            lock: Some(lock_path.clone()),
            ..CoverageOptions::default()
        },
        &FrontEnd::default(),
    );
    assert!(ok, "{doc:#}");
    assert_eq!(
        doc["settings"]["delegate_modules"],
        json!(["BASE", "BASE-SYNTAX"])
    );

    // Rules: only `EXT.ext-cmd` is an obligation (fired); all `BASE` rules and `strictOp` heating
    // items have status `delegated-dependency` and do not create open obligations.
    let rules = doc["families"]["rules"]["items"].as_array().unwrap();
    assert_eq!(doc["families"]["rules"]["obligations"], 1, "{doc:#}");
    assert_eq!(doc["families"]["rules"]["covered"], 1, "{doc:#}");
    assert_eq!(
        doc["families"]["rules"]["counts"]["delegated_dependency"], 4,
        "expected 3 BASE rules + 1 strictOp heating item delegated: {rules:#?}"
    );
    for item in rules {
        if item["module"] == "BASE" || item["module"] == "BASE-SYNTAX" {
            assert_eq!(item["status"], DELEGATED_DEPENDENCY, "{item:#}");
            assert_eq!(item["obligation"], false, "{item:#}");
            assert!(item["reason"].is_string(), "{item:#}");
        } else {
            assert_eq!(item["status"], "fired", "{item:#}");
        }
    }

    // Syntax: `BASE-SYNTAX` productions are omitted; `EXT-SYNTAX` productions stay in scope, and
    // `extOperand` (only ever touched by delegated `base-push`) IS credited as `reached`.
    let syntax_items = doc["families"]["syntax"]["items"].as_array().unwrap();
    let syntax_ids: Vec<&str> = syntax_items
        .iter()
        .map(|item| item["id"].as_str().unwrap())
        .collect();
    assert_eq!(
        syntax_ids,
        vec!["syntax:extVal", "syntax:extOperand", "syntax:extCmd"],
        "{syntax_items:#?}"
    );
    for item in syntax_items {
        assert_eq!(item["status"], "reached", "{item:#}");
    }
    assert_eq!(doc["summary"]["open"], 0, "{doc:#}");

    // `kink.lock` persists `delegate_modules` under `[coverage.settings]`.
    let lock_text = fs::read_to_string(&lock_path).unwrap();
    assert!(
        lock_text.contains("delegate_modules = [\n  \"BASE\",\n  \"BASE-SYNTAX\",\n]\n"),
        "{lock_text}"
    );

    // `--output summary-json` omits all covered and `delegated-dependency` items cleanly.
    let mut summary_doc = doc.clone();
    kink_flow::coverage::compact(&mut summary_doc);
    assert!(
        summary_doc["families"]["rules"]["items"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(summary_doc["families"]["rules"]["omitted_items"], 5);
    assert!(
        summary_doc["families"]["syntax"]["items"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(summary_doc["families"]["syntax"]["omitted_items"], 3);
    assert!(summary_doc["programs"].as_array().unwrap().is_empty());
    assert_eq!(
        summary_doc["programs_summary"],
        json!({"total": 2, "comparable": 2, "omitted": 2})
    );
}
