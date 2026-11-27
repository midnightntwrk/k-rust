//! The K9 answer-interface fixtures (kink/testdata/answers-k9/README.md): what kink reads in the
//! native kore.k's committed `/6` answers, written as the bytes a Lean leg targets.
//!
//! Each case of `cases.toml` names a program of krs/semantics/kore/native/FLOW.toml. Its answer
//! record is found through kink.lock's `answer` row (the record files are named by a digest of
//! their key, so every kore.k change renames them) and read by kink's production readers only:
//! the protocol (`read_answer`), the K flow's own vocabulary (`read_answer`, `read_refusal_of`,
//! `judge_answer_refusals`), the cell reader (`EndMatcher::read_cell`) and the reason reader
//! (`KEnds::reason_reading`, `EndMatcher::read_reason`). The answer cell's content must be
//! exactly `kseq(inj{SortAnswer, SortKItem}(t), dotk)`; from its Answer term `t` it derives:
//! - the answer value in k-rust's one canonical form (`k_rust::canonical_term::TermCanonicalizer`,
//!   the function behind the binding's `canonicalTerm`), from one canonicalization of `t`:
//!   `cell_text`, the canonical KAST term printed by k-rust's KAST printer (the comparison key,
//!   the bytes of `canonicalTerm`'s `text`), and `cell_kore`, the canonical KORE pattern printed
//!   by k-rust-kore's compact printer;
//! - for a rejected answer, the declared end and `reason_kore` (the reason's normal form, its
//!   collections ordered, printed alike), and kink's canonical refused document;
//! - `answer`: the answer in SCHEMA 2.3's end vocabulary, each final as object KORE (its yield
//!   through kore.k's program grammar, parsed and printed by k-rust-kore), which the $PGM encoding
//!   of the yield must give back.
//!
//! It also checks that the canonical pattern is `t` with only its collections ordered, each case
//! against its case document's expected cell (the ruled end), the key in both directions (one
//! Set written in several orders and padded with its unit has one key; across the cases, equal
//! keys, equal patterns and kink's match agree), and, for the cases marked `run`, the key against
//! the answer cell of a run of kore.k on k-rust's backend.
//!
//! The goldens are pinned to the kore.k key `kompiled.toml` names `current`. Under
//! `KINK_K9_RECUT=1` the same test writes them instead of comparing ([`RECUT`]); nothing else
//! writes them.

mod kink_tier {
    use k_rust::canonical_term::TermCanonicalizer;
    use k_rust::kast::{
        Label, Term,
        convert::{Converter, sort_hooks},
        parser::parse_sort,
        printer::Printer as KastPrinter,
    };
    use k_rust::kompile::{
        encode_kore_label,
        initial_configuration::{ConfigurationAssembler, ProgramGrammar},
    };
    use k_rust::kore::{
        ast::{Definition, Pattern, Sentence, Sort as KoreSort, Symbol},
        canonical::{CollectionLaws, order_collections},
        parser::{parse_definition, parse_pattern},
        printer::Printer as KorePrinter,
        query::attribute_string,
    };
    use kink_flow::compare::{AnswerRefusals, Asked, EXHAUSTED, StatedEnd, read_answer};
    use kink_flow::declared_ends::KEnds;
    use kink_flow::expect::ends::{self, EndMatcher, EndPattern, Matched, cell_content};
    use kink_flow::own_vocabulary::OwnVocabulary;
    use kink_flow::pattern::LoweredPattern;
    use kink_flow::results::BaselineRunner;
    use kink_flow::{FlowManifest, ImplementationSection, RefusalJudged, Vocabulary, admit_spec};
    use krs_unparse::{Mode, Options, Unparser};
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet, HashMap};
    use std::path::{Path, PathBuf};
    use std::time::Instant;

    /// The one command that cuts the goldens again, from whatever kore.k is current.
    const RECUT: &str = "KINK_K9_RECUT=1 KRUST_GATE_Z3=system with-z3-static-5.3.3 cargo test \
                         -p kink-flow --test answers_k9 -- --ignored";
    const RECUT_VAR: &str = "KINK_K9_RECUT";
    const FORMAT: &str = "kink-k9-answer/1";
    const CUT_FORMAT: &str = "kink-k9-cut/1";
    /// The case whose Set of two ids is written again in other orders and padded with the Set's
    /// unit, to show that one Set has one key however it is written.
    const PERMUTED: &str = "open-two";

    fn fixtures() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testdata/answers-k9")
    }

    fn recut() -> bool {
        std::env::var_os(RECUT_VAR).is_some_and(|value| value == "1")
    }

    fn read_toml(path: &Path) -> toml::Table {
        let text = std::fs::read_to_string(path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        text.parse()
            .unwrap_or_else(|error| panic!("{} is not TOML: {error}", path.display()))
    }

    fn string<'t>(table: &'t toml::Table, key: &str, at: &str) -> &'t str {
        table
            .get(key)
            .and_then(toml::Value::as_str)
            .unwrap_or_else(|| panic!("{at}: `{key}` is not a string"))
    }

    /// One `[[case]]` of `cases.toml`.
    struct Case {
        name: String,
        program: String,
        constructor: String,
        run: bool,
    }

    /// `cases.toml`.
    struct Cases {
        flow: PathBuf,
        kompiled: PathBuf,
        implementation: String,
        view: String,
        cell: String,
        ends: BTreeMap<String, String>,
        cases: Vec<Case>,
        protocol_cases: Vec<(String, Value)>,
    }

    fn cases() -> Cases {
        let dir = fixtures();
        let table = read_toml(&dir.join("cases.toml"));
        let at = "cases.toml";
        let ends = table
            .get("ends")
            .and_then(toml::Value::as_table)
            .expect("cases.toml: `ends` is a table")
            .iter()
            .map(|(end, constructor)| {
                (
                    end.clone(),
                    constructor
                        .as_str()
                        .expect("cases.toml: an `ends` value is a constructor name")
                        .to_owned(),
                )
            })
            .collect();
        let cases = table
            .get("case")
            .and_then(toml::Value::as_array)
            .expect("cases.toml: `case` is an array of tables")
            .iter()
            .map(|case| {
                let case = case.as_table().expect("cases.toml: a case is a table");
                Case {
                    name: string(case, "name", at).to_owned(),
                    program: string(case, "program", at).to_owned(),
                    constructor: string(case, "constructor", at).to_owned(),
                    run: case
                        .get("run")
                        .is_some_and(|run| run.as_bool() == Some(true)),
                }
            })
            .collect::<Vec<_>>();
        let protocol_cases: Vec<(String, Value)> = table
            .get("protocol_case")
            .and_then(toml::Value::as_array)
            .map(|cases| {
                cases
                    .iter()
                    .map(|case| {
                        let case = case.as_table().expect("cases.toml: a case is a table");
                        let answer = case
                            .get("answer")
                            .expect("cases.toml: a protocol case states its `answer`");
                        (
                            string(case, "name", at).to_owned(),
                            serde_json::to_value(answer).expect("a TOML value is JSON"),
                        )
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut names = cases
            .iter()
            .map(|case| case.name.as_str())
            .chain(protocol_cases.iter().map(|(name, _)| name.as_str()))
            .collect::<Vec<_>>();
        names.sort_unstable();
        assert!(
            names.windows(2).all(|pair| pair[0] != pair[1]),
            "cases.toml names a case twice"
        );
        Cases {
            flow: dir.join(string(&table, "flow", at)),
            kompiled: dir.join(string(&table, "kompiled", at)),
            implementation: string(&table, "implementation", at).to_owned(),
            view: string(&table, "view", at).to_owned(),
            cell: string(&table, "cell", at).to_owned(),
            ends,
            cases,
            protocol_cases,
        }
    }

    /// The kore.k key `kompiled.toml` names `current`, after checking the premise that names it:
    /// its kore-k row's `file_sha256` are the digests of the committed files it lists, so the key
    /// identifies the kore.k the records and the lock were made from.
    fn current_key(kompiled: &Path) -> String {
        let table = read_toml(kompiled);
        let current = string(&table, "current", "kompiled.toml").to_owned();
        let row = table
            .get("entry")
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(toml::Value::as_table)
            .find(|row| {
                row.get("id").and_then(toml::Value::as_str) == Some("kore-k")
                    && row.get("key").and_then(toml::Value::as_str) == Some(current.as_str())
            })
            .unwrap_or_else(|| panic!("kompiled.toml has no kore-k row of key {current}"));
        let files = row["files"].as_array().expect("a row lists its files");
        let digests = row["file_sha256"]
            .as_array()
            .expect("a row lists its files' digests");
        assert_eq!(files.len(), digests.len(), "kompiled.toml row {current}");
        let dir = kompiled.parent().expect("kompiled.toml has a directory");
        for (file, digest) in files.iter().zip(digests) {
            let file = file.as_str().expect("a file name");
            let bytes = std::fs::read(dir.join(file))
                .unwrap_or_else(|error| panic!("cannot read {file}: {error}"));
            assert_eq!(
                kink_patch::sha256(&bytes).to_string(),
                digest.as_str().expect("a digest"),
                "kompiled.toml's current row {current} does not describe the committed {file}: \
                 the key names no kore.k on this tree (KRS updates kompiled.toml)"
            );
        }
        current
    }

    /// The `answer` row of `program` in kink.lock: its request, the build's identity and its
    /// verdict (judged by [`lock_verdict`] once the flow's ends are admitted).
    fn lock_row(lock: &toml::Table, cases: &Cases, program: &str) -> (String, String, String) {
        let row = lock
            .get("compare")
            .and_then(|compare| compare.get("verdict"))
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(toml::Value::as_table)
            .find(|row| {
                row.get("implementation").and_then(toml::Value::as_str)
                    == Some(cases.implementation.as_str())
                    && row.get("program").and_then(toml::Value::as_str) == Some(program)
                    && row.get("view").and_then(toml::Value::as_str) == Some(cases.view.as_str())
            })
            .unwrap_or_else(|| {
                panic!(
                    "kink.lock has no [[compare.verdict]] of `{}` on `{program}` under `{}`",
                    cases.implementation, cases.view
                )
            });
        (
            string(row, "request_sha256", program).to_owned(),
            string(row, "identity_sha256", program).to_owned(),
            string(row, "verdict", program).to_owned(),
        )
    }

    /// The lock's verdict on `case` must say its record holds the definition's end. On a compared
    /// end that is `equal`. On an end the flow declares incomplete nothing is compared: both sides
    /// ending there is `agree-incomplete`, whatever their tickets (kink-flow's README, "Incomplete
    /// ends"), and `equal` is never written. The record's end and ticket are then held to the case
    /// document's ruled cell below, like every rejected case's, so the ticket is still pinned.
    fn lock_verdict(cases: &Cases, kends: &KEnds, case: &Case, verdict: &str) {
        let incomplete = cases
            .ends
            .iter()
            .any(|(end, constructor)| *constructor == case.constructor && kends.incomplete(end));
        let expected = if incomplete {
            "agree-incomplete"
        } else {
            "equal"
        };
        assert_eq!(
            verdict, expected,
            "kink.lock: the record of `{}` does not hold the definition's end, so it is no \
             fixture of kore.k's answer",
            case.program
        );
    }

    /// The record of (request, identity) in the flow's answers directory: its file name and its
    /// document (JSON plumbing; the answer's bytes are read by the protocol reader).
    fn record(answers: &Path, request: &str, identity: &str) -> (String, Value) {
        let mut found = Vec::new();
        for entry in std::fs::read_dir(answers).expect("the answers directory is readable") {
            let path = entry.expect("a directory entry").path();
            if path.extension().is_none_or(|extension| extension != "json") {
                continue;
            }
            let document: Value =
                serde_json::from_slice(&std::fs::read(&path).expect("a record is readable"))
                    .unwrap_or_else(|error| panic!("{} is not JSON: {error}", path.display()));
            if document["request_sha256"] == request && document["identity_sha256"] == identity {
                let name = path
                    .file_name()
                    .and_then(|name| name.to_str())
                    .expect("a record's name")
                    .to_owned();
                found.push((name, document));
            }
        }
        assert_eq!(
            found.len(),
            1,
            "answers/ holds {} records of request {request} and identity {identity}",
            found.len()
        );
        found.pop().expect("one record")
    }

    /// What the test reads kore.k's patterns with: kink's readers over the admitted
    /// specification, and k-rust's canonical form, printers and encoders over its compile.
    struct Readers<'s> {
        matcher: EndMatcher,
        laws: CollectionLaws,
        canonicalizer: TermCanonicalizer,
        /// The hook of each symbol of the compiled definition that has one.
        symbol_hooks: HashMap<String, String>,
        sort_hooks: HashMap<String, String>,
        unparser: Unparser,
        grammar: ProgramGrammar,
        main_module: String,
        syntax_module: String,
        variables: &'s BTreeMap<String, k_rust::kast::Sort>,
        cell: String,
    }

    /// An answer value in k-rust's one canonical form, from one canonicalization: the KORE
    /// pattern and the KAST term `TermCanonicalizer::canonical` returns, and their prints.
    #[derive(Clone)]
    struct Canonical {
        pattern: Pattern,
        term: Term,
        /// `cell_text`: the term by k-rust's KAST printer, the bytes of `canonicalTerm`'s `text`.
        text: String,
        /// `cell_kore`: the pattern by k-rust-kore's compact printer.
        kore: String,
    }

    impl Readers<'_> {
        /// `term` in kink's normal form with every collection in k-rust-kore's one form: what
        /// kink's match compares a cell's content as.
        fn normal_ordered(&mut self, term: &Pattern) -> Pattern {
            let mut normal = self
                .matcher
                .normal_form(term)
                .unwrap_or_else(|why| panic!("no normal form: {why}"));
            order_collections(&mut normal, &self.laws);
            normal
        }

        /// The one term of the cell's content in `body`, a configuration or a pattern of one.
        fn content<'p>(&self, body: &'p Pattern, what: &str) -> &'p Pattern {
            match cell_content(body, &self.cell) {
                Some([one]) => one,
                Some(terms) => panic!("{what}: <{}> holds {} terms", self.cell, terms.len()),
                None => panic!("{what}: no one <{}>", self.cell),
            }
        }

        fn read_cell(&mut self, text: &str, what: &str) -> LoweredPattern {
            let cell = self.cell.clone();
            self.matcher
                .read_cell(&cell, text)
                .unwrap_or_else(|why| panic!("{what}: does not read as <{cell}>: {why}"))
        }

        /// `term`, a KAST term of the main module, in k-rust's one canonical form.
        fn canonical_kast(&self, term: &Term, what: &str) -> Canonical {
            let (pattern, term) = self
                .canonicalizer
                .canonical(self.grammar.resolved(), &self.main_module, term)
                .unwrap_or_else(|error| panic!("{what}: no canonical form: {error}"));
            let text = KastPrinter::new()
                .try_print_term(&term)
                .unwrap_or_else(|error| panic!("{what}: the KAST printer refuses it: {error:?}"));
            Canonical {
                kore: print(&pattern),
                pattern,
                term,
                text,
            }
        }

        /// `answer`, an Answer term as KORE, in k-rust's one canonical form: its KAST term
        /// (`Converter`, which writes no injection) canonicalized.
        fn canonical(&self, answer: &Pattern, what: &str) -> Canonical {
            let term = Converter::new(&self.sort_hooks)
                .convert(answer)
                .unwrap_or_else(|error| panic!("{what}: no KAST conversion: {error}"));
            self.canonical_kast(&term, what)
        }

        /// The canonical answer of a cell reading ([`EndMatcher::read_cell`]), whose content
        /// must be exactly `kseq(inj{SortAnswer, SortKItem}(t), dotk)` ([`answer_term`]).
        /// Checked: the canonical pattern is `t` with only its collections ordered, and kink's
        /// normal form of the whole content, its collections ordered, is that cell around the
        /// same pattern (so what kink's match compares is what the key states).
        fn answer_of(&mut self, reading: &LoweredPattern, what: &str) -> Canonical {
            let content = self.content(&reading.target, what).clone();
            let answer = answer_term(&content, what);
            let canonical = self.canonical(answer, what);
            let mut ordered = answer.clone();
            order_collections(&mut ordered, &self.laws);
            assert!(
                ordered == canonical.pattern,
                "{what}: TermCanonicalizer's pattern is not the cell's Answer term with its \
                 collections ordered: {} against {}",
                canonical.kore,
                print(&ordered)
            );
            let normal = self.normal_ordered(&content);
            assert!(
                *answer_term(&normal, &format!("{what}: normal form")) == canonical.pattern,
                "{what}: kink's normal form of the cell holds another answer than the canonical \
                 one: {} against {}",
                print(&normal),
                canonical.kore
            );
            canonical
        }

        /// `pattern` as K text by k-rust's KAST printer, through its KAST conversion.
        fn kast_text(&self, pattern: &Pattern, what: &str) -> String {
            let term = Converter::new(&self.sort_hooks)
                .convert(pattern)
                .unwrap_or_else(|error| panic!("{what}: no KAST conversion: {error}"));
            KastPrinter::new()
                .try_print_term(&term)
                .unwrap_or_else(|error| panic!("{what}: the KAST printer refuses it: {error:?}"))
        }

        /// A final of a done answer as object KORE: the term's yield through kore.k's program
        /// grammar, read by k-rust-kore. The $PGM encoding of that yield at KorePattern must be
        /// the term, injected at the same sort (round trip (b)).
        fn final_kore(&self, element: &Pattern, what: &str) -> String {
            let (sort, term) = injection(element)
                .unwrap_or_else(|| panic!("{what}: a done element is no injection: {element}"));
            let printed = self.unparser.print_kore(term, &Options::new(Mode::Program));
            assert!(
                printed.warnings.is_empty(),
                "{what}: kore.k's program grammar does not print the final without warnings \
                 ({:?}): the yield of a KorePattern term is missing from k-rust",
                printed.warnings
            );
            let object = parse_pattern(&printed.text).unwrap_or_else(|error| {
                panic!("{what}: the final's yield is no KORE pattern: {error}")
            });
            let mut assembler = ConfigurationAssembler::new(
                &self.grammar,
                self.main_module.clone(),
                self.syntax_module.clone(),
                self.variables,
            );
            let encoded = assembler
                .program_kore(
                    &parse_sort("KorePattern").expect("a sort"),
                    &printed.text,
                    "k9-final",
                )
                .unwrap_or_else(|error| panic!("{what}: the yield does not encode: {error}"));
            let (encoded_sort, encoded_term) = injection(&encoded)
                .unwrap_or_else(|| panic!("{what}: the $PGM encoding is no injection: {encoded}"));
            assert_eq!(
                encoded_sort, sort,
                "{what}: the $PGM encoding injects from another sort"
            );
            assert!(
                encoded_term == term,
                "{what}: the $PGM encoding of the final's yield is another term"
            );
            KorePrinter::compact().print_pattern(&object)
        }

        /// The operands of a SET of kore.k's signature, `pattern` in k-rust-kore's one form.
        fn set_elements<'p>(&self, pattern: &'p Pattern, out: &mut Vec<&'p Pattern>) {
            let Pattern::Application { symbol, arguments } = pattern else {
                panic!("not a SET: {pattern}");
            };
            match (
                self.symbol_hooks.get(&symbol.name).map(String::as_str),
                arguments.as_slice(),
            ) {
                (Some("SET.unit"), []) => {}
                (Some("SET.element"), [element]) => out.push(element),
                (Some("SET.concat"), [left, right]) => {
                    self.set_elements(left, out);
                    self.set_elements(right, out);
                }
                _ => panic!("not a SET: {pattern}"),
            }
        }

        /// The KAST term of the one symbol of the compiled definition hooked `hook`, a constant.
        fn hooked_constant(&self, hook: &str) -> Term {
            let mut names = self
                .symbol_hooks
                .iter()
                .filter(|(_, hooked)| hooked.as_str() == hook)
                .map(|(name, _)| name.clone())
                .collect::<Vec<_>>();
            assert_eq!(
                names.len(),
                1,
                "the compiled definition has {} symbols hooked {hook}: {names:?}",
                names.len()
            );
            let constant = Pattern::Application {
                symbol: Symbol {
                    name: names.pop().expect("one symbol"),
                    sort_parameters: Vec::new(),
                },
                arguments: Vec::new(),
            };
            Converter::new(&self.sort_hooks)
                .convert(&constant)
                .unwrap_or_else(|error| panic!("{hook}: no KAST conversion: {error}"))
        }
    }

    /// `inj{From, To}(term)` as (From, term).
    fn injection(pattern: &Pattern) -> Option<(&KoreSort, &Pattern)> {
        match pattern {
            Pattern::Application { symbol, arguments }
                if symbol.name == "inj" && symbol.sort_parameters.len() == 2 =>
            {
                match arguments.as_slice() {
                    [term] => Some((&symbol.sort_parameters[0], term)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn sort(name: &str) -> KoreSort {
        KoreSort::Application {
            name: name.to_owned(),
            arguments: Vec::new(),
        }
    }

    /// The Answer term `t` of a cell content that is exactly
    /// `kseq{}(inj{SortAnswer{}, SortKItem{}}(t), dotk{}())`: a K sequence of one item, that item
    /// an Answer injected into KItem. Anything else fails, naming `what`. This is what licenses
    /// taking the answer value out of the cell: the cell then states `t` and nothing else.
    fn answer_term<'p>(content: &'p Pattern, what: &str) -> &'p Pattern {
        let one = match content {
            Pattern::Application { symbol, arguments }
                if symbol.name == "kseq" && symbol.sort_parameters.is_empty() =>
            {
                match arguments.as_slice() {
                    [
                        Pattern::Application {
                            symbol: inj,
                            arguments: injected,
                        },
                        Pattern::Application {
                            symbol: dotk,
                            arguments: rest,
                        },
                    ] if inj.name == "inj"
                        && inj.sort_parameters == [sort("SortAnswer"), sort("SortKItem")]
                        && dotk.name == "dotk"
                        && dotk.sort_parameters.is_empty()
                        && rest.is_empty() =>
                    {
                        match injected.as_slice() {
                            [answer] => Some(answer),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        one.unwrap_or_else(|| {
            panic!(
                "{what}: the answer cell's content is not exactly \
                 kseq(inj{{SortAnswer, SortKItem}}(t), dotk): {content}"
            )
        })
    }

    /// The arguments of `answer`, an Answer term, checked to apply `constructor`.
    fn answer_arguments<'p>(answer: &'p Pattern, constructor: &str, what: &str) -> &'p [Pattern] {
        let label = encode_kore_label(&Label::new(constructor)).name;
        match answer {
            Pattern::Application { symbol, arguments } if symbol.name == label => arguments,
            _ => panic!("{what}: the answer is no `{constructor}` (`{label}`): {answer}"),
        }
    }

    /// The value of a String domain value, possibly injected.
    fn string_value(pattern: &Pattern, what: &str) -> String {
        let value = injection(pattern).map_or(pattern, |(_, term)| term);
        match value {
            Pattern::DomainValue { sort: at, value } if *at == sort("SortString") => value
                .as_utf8()
                .unwrap_or_else(|error| panic!("{what}: a String that is no UTF-8: {error}"))
                .to_owned(),
            _ => panic!("{what}: no String value: {value}"),
        }
    }

    fn print(pattern: &Pattern) -> String {
        KorePrinter::compact().print_pattern(pattern)
    }

    /// What one record case reads to.
    struct Read {
        /// The reading the distinctness table matches: the record's cell, or for a rejected
        /// record its case document's.
        reading: LoweredPattern,
        /// The canonical answer of `reading`.
        answer: Canonical,
        /// For a rejected record: its `refused` as written, its canonical document, and its
        /// declared end and reason's normal form.
        refusal: Option<(Value, Value, String, Pattern)>,
        golden: Value,
    }

    fn admitted_implementation<'m>(
        manifest: &'m FlowManifest,
        name: &str,
    ) -> &'m ImplementationSection {
        manifest
            .implementations
            .iter()
            .find(|implementation| implementation.name == name)
            .unwrap_or_else(|| panic!("FLOW.toml declares no implementation `{name}`"))
    }

    #[test]
    #[ignore = "kink"]
    fn k9_fixtures_are_kinks_reading_of_the_committed_answers() {
        let started = Instant::now();
        let cases = cases();
        let dir = fixtures();
        let writing = recut();
        // Fail, never skip: a test of no case, of no answer outside the records, or of no run
        // would pass on nothing.
        assert!(!cases.cases.is_empty(), "cases.toml names no [[case]]");
        assert!(
            !cases.protocol_cases.is_empty(),
            "cases.toml names no [[protocol_case]]"
        );
        assert!(
            cases.cases.iter().any(|case| case.run),
            "cases.toml marks no case `run`"
        );
        assert!(
            cases.cases.iter().any(|case| case.name == PERMUTED),
            "cases.toml has no case `{PERMUTED}`, whose Set the key is checked on"
        );
        // The key first: a moved kore.k fails here, before any admission.
        let key = current_key(&cases.kompiled);
        let cut_path = dir.join("cut.json");
        let pinned: Option<Value> = (!writing).then(|| {
            serde_json::from_slice(&std::fs::read(&cut_path).unwrap_or_else(|error| {
                panic!(
                    "cannot read {}: {error}; cut it with `{RECUT}`",
                    cut_path.display()
                )
            }))
            .expect("cut.json is JSON")
        });
        if let Some(pinned) = &pinned {
            assert_eq!(
                pinned["kore_k_key"].as_str(),
                Some(key.as_str()),
                "the K9 fixtures were cut at kore.k key {} but kompiled.toml's current key is \
                 {key}: recut them with `{RECUT}` and review the goldens' diff",
                pinned["kore_k_key"]
            );
            // cut.json and cases.toml name one set of record cases, and the directory holds
            // exactly the goldens of cases.toml's cases.
            let pinned_cases = pinned["records"]
                .as_object()
                .expect("cut.json's `records` is an object")
                .keys()
                .map(String::as_str)
                .collect::<BTreeSet<_>>();
            let named = cases
                .cases
                .iter()
                .map(|case| case.name.as_str())
                .collect::<BTreeSet<_>>();
            assert!(
                pinned_cases == named,
                "cut.json was cut for the cases {pinned_cases:?} but cases.toml names {named:?}: \
                 recut with `{RECUT}`"
            );
            let mut on_disk = std::fs::read_dir(&dir)
                .expect("the fixture directory is readable")
                .map(|entry| {
                    entry
                        .expect("a directory entry")
                        .file_name()
                        .into_string()
                        .expect("a UTF-8 file name")
                })
                .filter(|name| name.ends_with(".json") && name != "cut.json")
                .collect::<Vec<_>>();
            on_disk.sort_unstable();
            let mut expected = named
                .iter()
                .copied()
                .chain(cases.protocol_cases.iter().map(|(name, _)| name.as_str()))
                .map(|name| format!("{name}.json"))
                .collect::<Vec<_>>();
            expected.sort_unstable();
            assert_eq!(
                on_disk, expected,
                "the fixture directory's goldens are not cases.toml's cases"
            );
        }

        // The records and their identity, through the lock (TOML and JSON plumbing).
        let native = cases.flow.parent().expect("FLOW.toml has a directory");
        let lock = read_toml(&native.join("kink.lock"));
        let mut records = BTreeMap::new();
        let mut verdicts = Vec::new();
        let mut identity = None::<String>;
        for case in &cases.cases {
            let (request, row_identity, verdict) = lock_row(&lock, &cases, &case.program);
            verdicts.push((case, verdict));
            match &identity {
                None => identity = Some(row_identity.clone()),
                Some(identity) => assert_eq!(
                    identity, &row_identity,
                    "kink.lock's rows name two builds of `{}`",
                    cases.implementation
                ),
            }
            let (name, document) = record(&native.join("answers"), &request, &row_identity);
            records.insert(case.name.clone(), (name, document));
        }
        let identity = identity.expect("cases.toml names a case");
        if let Some(pinned) = &pinned {
            assert_eq!(
                pinned["identity_sha256"].as_str(),
                Some(identity.as_str()),
                "the K9 fixtures were cut from the records of build {} but kink.lock names \
                 build {identity}: recut them with `{RECUT}`",
                pinned["identity_sha256"]
            );
            for (case, (name, _)) in &records {
                assert_eq!(
                    pinned["records"][case].as_str(),
                    Some(name.as_str()),
                    "case `{case}` was cut from another record: recut with `{RECUT}`"
                );
            }
        }

        // Admission, as `compare` admits the flow.
        let manifest = FlowManifest::read(&cases.flow).expect("FLOW.toml reads");
        let (admission, admitted) = admit_spec(&manifest);
        let (spec, mut inputs) =
            admitted.unwrap_or_else(|| panic!("FLOW.toml's spec is refused: {admission:?}"));
        let implementation = admitted_implementation(&manifest, &cases.implementation);
        let own = OwnVocabulary::new(&manifest);
        own.admitted(&spec);
        let kends: &KEnds = spec.ends.as_deref().expect("FLOW.toml declares ends");
        for (case, verdict) in &verdicts {
            lock_verdict(&cases, kends, case, verdict);
        }
        let artifacts = spec.compiled.artifacts();
        let definition: Definition =
            parse_definition(&artifacts.definition_kore).expect("definition.kore is KORE");
        let mut symbol_hooks = HashMap::new();
        let mut sorts = Vec::new();
        for sentence in definition
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
        {
            match sentence {
                Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } => {
                    if let Some(hook) = attribute_string(attributes, "hook") {
                        symbol_hooks.insert(symbol.name.clone(), hook.to_owned());
                    }
                }
                Sentence::SortDeclaration {
                    name, attributes, ..
                } => {
                    if let Some(hook) = attribute_string(attributes, "hook") {
                        sorts.push((name.as_str(), hook));
                    }
                }
                _ => {}
            }
        }
        let mut readers = Readers {
            matcher: EndMatcher::new(&spec, &manifest.spec.main_module, manifest.budget)
                .expect("the matcher builds"),
            laws: CollectionLaws::of(&definition),
            canonicalizer: TermCanonicalizer::of(&definition),
            symbol_hooks,
            sort_hooks: sort_hooks(sorts),
            unparser: Unparser::from_kore(
                &artifacts.syntax_definition_kore,
                &artifacts.macros_kore,
            )
            .expect("the compile's syntax definition reads")
            .with_program_grammar(spec.compiled.definition()),
            grammar: ProgramGrammar::new(spec.compiled.definition())
                .expect("the program grammar builds"),
            main_module: manifest.spec.main_module.clone(),
            syntax_module: manifest
                .spec
                .syntax_module
                .clone()
                .unwrap_or_else(|| manifest.spec.main_module.clone()),
            variables: &artifacts.configuration_variables,
            cell: cases.cell.clone(),
        };
        let admitted_at = started.elapsed();

        let asked = Asked {
            observe: false,
            end_view: true,
        };
        let mut read = BTreeMap::<String, Read>::new();
        for case in &cases.cases {
            let what = case.name.as_str();
            let (_, document) = &records[&case.name];
            let bytes = document["answer"]
                .as_str()
                .unwrap_or_else(|| panic!("{what}: the record's answer is no string"));
            let stated = read_answer(bytes.as_bytes(), asked)
                .unwrap_or_else(|failure| panic!("{what}: the protocol refuses it: {failure:?}"));
            let program = manifest
                .programs
                .iter()
                .find(|program| program.id == case.program)
                .unwrap_or_else(|| panic!("{what}: FLOW.toml has no program `{}`", case.program));
            // The ruled end: the case document's expected cell, read as an answer's is.
            let expectation = program
                .expect
                .as_ref()
                .unwrap_or_else(|| panic!("{what}: the case document states no `expect`"));
            let expectation = ends::read(expectation, "expect")
                .unwrap_or_else(|refusal| panic!("{what}: {refusal:?}"));
            let ruled_text = match expectation.patterns.as_slice() {
                [EndPattern::Cells(cells)] if cells.len() == 1 => {
                    cells.get(&cases.cell).unwrap_or_else(|| {
                        panic!("{what}: the expectation states no <{}>", cases.cell)
                    })
                }
                _ => panic!("{what}: the expectation is no one cell table"),
            };
            let ruled_reading = readers.read_cell(ruled_text, &format!("{what}: expected cell"));
            let ruled = readers.answer_of(&ruled_reading, &format!("{what}: expected cell"));

            let mut golden = json!({
                "format": FORMAT,
                "protocol": kink_flow::compare::PROTOCOL,
                "case": case.name,
                "program": case.program,
                "end": stated.word(),
            });
            let (reading, answer, refusal) = match &stated.end {
                StatedEnd::Ended(_) => {
                    let cells = stated
                        .cells
                        .as_ref()
                        .unwrap_or_else(|| panic!("{what}: a final answer states no cells"));
                    own.read_answer(implementation, cells)
                        .unwrap_or_else(|why| panic!("{what}: {why}"));
                    let text = cells[&cases.cell]
                        .as_str()
                        .unwrap_or_else(|| panic!("{what}: the cell is no K text"));
                    let reading = readers.read_cell(text, what);
                    let answer = readers.answer_of(&reading, what);
                    // The ruled end: one canonical answer (open-two: two K texts whose Set
                    // operands are in opposite orders).
                    assert!(
                        answer.pattern == ruled.pattern && answer.text == ruled.text,
                        "{what}: the record's answer is not the case document's: {} against {}",
                        answer.text,
                        ruled.text
                    );
                    golden["refused"] = Value::Null;
                    (reading, answer, None)
                }
                StatedEnd::Rejected { refused, .. } => {
                    let written = refused
                        .clone()
                        .unwrap_or_else(|| panic!("{what}: the rejection names no refused end"));
                    let canonical = own
                        .read_refusal_of(implementation, &written)
                        .unwrap_or_else(|why| panic!("{what}: {why}"));
                    let end = written["end"].as_str().expect("a refused end").to_owned();
                    let text = written["reason"]
                        .as_str()
                        .unwrap_or_else(|| panic!("{what}: the rejection states no reason"));
                    let reason_reading = kends
                        .reason_reading(&end, text)
                        .unwrap_or_else(|| panic!("{what}: `{end}` has no reason function"));
                    let reason = readers
                        .matcher
                        .read_reason(&reason_reading)
                        .unwrap_or_else(|why| panic!("{what}: the reason does not read: {why}"));
                    let mut ordered = reason.clone();
                    order_collections(&mut ordered, &readers.laws);
                    // The envelope against the ruled end: the end names the constructor the
                    // case document's cell applies, and the reason is its argument.
                    let constructor = cases.ends.get(&end).unwrap_or_else(|| {
                        panic!("{what}: cases.toml maps no constructor to `{end}`")
                    });
                    assert_eq!(constructor, &case.constructor, "{what}: the declared end");
                    let arguments = answer_arguments(&ruled.pattern, constructor, what);
                    assert!(
                        matches!(arguments, [argument] if *argument == ordered),
                        "{what}: the case document's reason is not the record's ({})",
                        print(&ordered)
                    );
                    // Round trip (a) for the reason.
                    let reason_k = readers.kast_text(&ordered, what);
                    let again = kends
                        .reason_reading(&end, &reason_k)
                        .expect("the same end has its reason function");
                    let again = readers
                        .matcher
                        .read_reason(&again)
                        .unwrap_or_else(|why| panic!("{what}: reason_k does not read: {why}"));
                    assert!(again == reason, "{what}: reason_k reads to another reason");
                    golden["refused"] = json!({
                        "end": end,
                        "reason_kore": print(&ordered),
                        "reason_k": reason_k,
                        "canonical": canonical,
                    });
                    (
                        ruled_reading,
                        ruled.clone(),
                        Some((written, canonical, end, ordered)),
                    )
                }
                other => panic!("{what}: the record ends {other:?}"),
            };

            // The decoded view, in SCHEMA 2.3's vocabulary.
            let arguments = answer_arguments(&answer.pattern, &case.constructor, what);
            let view = match (case.constructor.as_str(), arguments) {
                ("done", [set]) => {
                    let mut elements = Vec::new();
                    readers.set_elements(set, &mut elements);
                    let finals = elements
                        .iter()
                        .map(|element| readers.final_kore(element, what))
                        .collect::<Vec<_>>();
                    json!({ "finals": finals })
                }
                ("open", [set]) => {
                    let mut elements = Vec::new();
                    readers.set_elements(set, &mut elements);
                    let ids = elements
                        .iter()
                        .map(|element| string_value(element, what))
                        .collect::<Vec<_>>();
                    json!({ "open": ids })
                }
                (constructor @ ("nomodel" | "refused" | "unsupported"), [value]) => {
                    json!({ constructor: string_value(value, what) })
                }
                (constructor, arguments) => panic!(
                    "{what}: no view of `{constructor}` of {} arguments",
                    arguments.len()
                ),
            };
            golden["answer"] = view;

            // The K cell's print, the whole content in kink's normal form converted to KAST, is
            // cell_text's bytes (it was the golden's `cell_k`, now redundant).
            let whole = readers.content(&reading.target, what).clone();
            let whole = readers.normal_ordered(&whole);
            assert_eq!(
                readers.kast_text(&whole, what),
                answer.text,
                "{what}: the K print of the answer cell is not cell_text"
            );
            // Round trip (a): cell_text, read as the answer cell's content, gives back the same
            // canonical answer, and kink's match finds it one with the reading in both orders.
            let again = readers.read_cell(&answer.text, &format!("{what}: cell_text"));
            let again_answer = readers.answer_of(&again, &format!("{what}: cell_text"));
            assert!(
                again_answer.pattern == answer.pattern && again_answer.text == answer.text,
                "{what}: cell_text reads to another answer: {}",
                again_answer.text
            );
            for (left, right) in [(&reading, &again), (&again, &reading)] {
                assert_eq!(
                    readers.matcher.match_reading(left, right, &cases.cell),
                    Matched::Hit,
                    "{what}: cell_text and the record's reading are not one by kink's match"
                );
            }
            golden["cell_text"] = json!(answer.text);
            golden["cell_kore"] = json!(answer.kore);
            read.insert(
                case.name.clone(),
                Read {
                    reading,
                    answer,
                    refusal,
                    golden,
                },
            );
        }
        let read_at = started.elapsed();

        // The key in one direction: one Set written in several ways has one key. PERMUTED's Set
        // of two ids, taken apart from its canonical KAST term, is built again as KAST terms in
        // both orders and padded with the Set's unit; each must canonicalize to PERMUTED's
        // canonical pattern and cell_text.
        let permuted = &read
            .get(PERMUTED)
            .unwrap_or_else(|| panic!("no case `{PERMUTED}` was read"))
            .answer;
        let (open, concat, first, second) = match &permuted.term {
            Term::Apply { label, arguments } => match arguments.as_slice() {
                [
                    Term::Apply {
                        label: concat,
                        arguments: items,
                    },
                ] => match items.as_slice() {
                    [first, second] => (label, concat, first, second),
                    _ => panic!("{PERMUTED}: its Set is no two items: {}", permuted.text),
                },
                _ => panic!(
                    "{PERMUTED}: its answer applies no one Set: {}",
                    permuted.text
                ),
            },
            _ => panic!(
                "{PERMUTED}: its answer is no application: {}",
                permuted.text
            ),
        };
        let unit = readers.hooked_constant("SET.unit");
        let apply = |label: &Label, arguments: Vec<Term>| Term::Apply {
            label: label.clone(),
            arguments,
        };
        let pair = |left: &Term, right: &Term| apply(concat, vec![left.clone(), right.clone()]);
        let written = [
            apply(open, vec![pair(first, second)]),
            apply(open, vec![pair(second, first)]),
            apply(open, vec![pair(&unit, &pair(second, first))]),
            apply(open, vec![pair(&pair(first, &unit), second)]),
            apply(open, vec![pair(&pair(&unit, second), &pair(first, &unit))]),
        ];
        for (index, left) in written.iter().enumerate() {
            for right in &written[index + 1..] {
                assert!(
                    left != right,
                    "{PERMUTED}: two of the written Sets are one term, so the check is vacuous"
                );
            }
        }
        for (index, term) in written.iter().enumerate() {
            let canonical = readers.canonical_kast(term, &format!("{PERMUTED}: writing {index}"));
            assert!(
                canonical.pattern == permuted.pattern,
                "{PERMUTED}: writing {index} has another canonical pattern: {}",
                canonical.kore
            );
            assert_eq!(
                canonical.text, permuted.text,
                "{PERMUTED}: writing {index} has another cell_text"
            );
        }

        // The key in both directions across the cases: cell_text equal exactly where the
        // canonical pattern is equal, exactly where kink's match is a hit.
        let names = read.keys().cloned().collect::<Vec<_>>();
        for left in &names {
            for right in &names {
                let (l, r) = (&read[left].answer, &read[right].answer);
                let same_pattern = l.pattern == r.pattern;
                assert_eq!(
                    l.text == r.text,
                    same_pattern,
                    "`{left}` against `{right}`: cell_text and the canonical pattern disagree"
                );
                let expected = if same_pattern {
                    Matched::Hit
                } else {
                    Matched::No
                };
                let matched = readers.matcher.match_reading(
                    &read[left].reading,
                    &read[right].reading,
                    &cases.cell,
                );
                assert_eq!(
                    matched, expected,
                    "the readings of `{left}` against `{right}`"
                );
            }
        }
        // The rejected records pairwise: they agree exactly where (end, reason) is one.
        let rejected = names
            .iter()
            .filter(|name| read[*name].refusal.is_some())
            .collect::<Vec<_>>();
        for left in &rejected {
            for right in &rejected {
                let (l, r) = (
                    read[*left].refusal.as_ref().expect("rejected"),
                    read[*right].refusal.as_ref().expect("rejected"),
                );
                let judged = own
                    .judge_answer_refusals(&AnswerRefusals {
                        implementations: [implementation, implementation],
                        written: [&l.0, &r.0],
                        canonical: [&l.1, &r.1],
                    })
                    .unwrap_or_else(|why| panic!("`{left}` against `{right}`: {why}"));
                let one = l.2 == r.2 && l.3 == r.3;
                assert!(
                    matches!(
                        (&judged, one),
                        (RefusalJudged::Agree, true) | (RefusalJudged::Different(_), false)
                    ),
                    "the refusals of `{left}` and `{right}`: {judged:?}"
                );
            }
        }
        let matched_at = started.elapsed();

        // Checked against a run: kore.k on the program on k-rust's backend. Its answer cell
        // must hold exactly one Answer term, whose canonical form is the golden's byte for byte.
        let runner = BaselineRunner::new(&spec, &manifest).expect("the baseline runner builds");
        let mut session = inputs.session(&spec);
        for case in cases.cases.iter().filter(|case| case.run) {
            let what = case.name.as_str();
            let program = manifest
                .programs
                .iter()
                .find(|program| program.id == case.program)
                .expect("the program is the flow's");
            let test = session
                .admit(program)
                .outcome
                .unwrap_or_else(|refusal| panic!("{what}: the program is refused: {refusal:?}"));
            let result = runner.run(test);
            let terms = result
                .final_terms()
                .unwrap_or_else(|| panic!("{what}: the run states no end"));
            let [end] = terms.as_slice() else {
                panic!("{what}: the run has {} ends", terms.len());
            };
            let end = parse_pattern(end).expect("an end is KORE");
            let ran_what = format!("{what}: the run");
            let answer = answer_term(readers.content(&end, &ran_what), &ran_what);
            // The run's Answer term as the run states it, its collections ordered and nothing
            // else done: a leg that compares its own run's answer with the golden applies no
            // normal form of kink's.
            let mut ordered = answer.clone();
            order_collections(&mut ordered, &readers.laws);
            let golden_answer = &read[&case.name].answer;
            assert!(
                ordered == golden_answer.pattern,
                "{what}: the run's Answer term, its collections ordered, is not the canonical \
                 pattern: {}",
                print(&ordered)
            );
            let ran = readers.canonical(answer, &ran_what);
            let golden = &mut read.get_mut(&case.name).expect("read").golden;
            assert_eq!(
                ran.text,
                golden["cell_text"].as_str().expect("cell_text"),
                "{what}: the run's answer is not cell_text byte for byte"
            );
            assert_eq!(
                ran.kore,
                golden["cell_kore"].as_str().expect("cell_kore"),
                "{what}: the run's answer is not cell_kore byte for byte"
            );
            golden["checked_against_run"] = json!(true);
        }
        let ran_at = started.elapsed();

        // The protocol cases.
        let mut goldens = read
            .into_iter()
            .map(|(name, read)| (name, read.golden))
            .collect::<BTreeMap<_, _>>();
        for (name, answer) in &cases.protocol_cases {
            let bytes = serde_json::to_vec(answer).expect("JSON");
            let failure =
                read_answer(&bytes, asked).expect_err("a protocol case is no answer to compare");
            assert_eq!(failure.kind, EXHAUSTED, "{name}");
            assert_eq!(
                failure.status(),
                kink_flow::cli::EXIT_UNANSWERED,
                "{name}: an exhausted run is unanswered"
            );
            goldens.insert(
                name.clone(),
                json!({
                    "format": FORMAT,
                    "protocol": kink_flow::compare::PROTOCOL,
                    "case": name,
                    "end": answer["end"],
                    "failure": {"kind": failure.kind, "detail": failure.detail},
                    "status": "unanswered",
                    "answer": null,
                }),
            );
        }

        // The goldens: written under the recut, else compared byte for byte.
        let cut = json!({
            "format": CUT_FORMAT,
            "recut": RECUT,
            "kore_k_key": key,
            "identity_sha256": identity,
            "records": records
                .iter()
                .map(|(case, (name, _))| (case.clone(), json!(name)))
                .collect::<serde_json::Map<_, _>>(),
        });
        let files = goldens
            .iter()
            .map(|(name, golden)| (format!("{name}.json"), golden))
            .chain([("cut.json".to_owned(), &cut)]);
        let mut stale = Vec::new();
        for (file, value) in files {
            let bytes = format!(
                "{}\n",
                serde_json::to_string_pretty(value).expect("a golden is JSON")
            );
            let path = dir.join(&file);
            if writing {
                std::fs::write(&path, bytes)
                    .unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
            } else if std::fs::read_to_string(&path).ok().as_deref() != Some(bytes.as_str()) {
                stale.push(file);
            }
        }
        assert!(
            stale.is_empty(),
            "the K9 goldens {stale:?} differ from kink's reading of the committed answers at \
             kore.k key {key}: if the change is intended, recut them with `{RECUT}` and review \
             the diff"
        );
        eprintln!(
            "k9: admitted in {:.1?}, read {} cases by {:.1?}, matched by {:.1?}, ran by {:.1?}",
            admitted_at,
            cases.cases.len(),
            read_at,
            matched_at,
            ran_at
        );
    }
}
