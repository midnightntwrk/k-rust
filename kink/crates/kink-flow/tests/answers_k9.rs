//! The K9 answer-interface fixtures (kink/testdata/answers-k9/README.md): what kink reads in the
//! native kore.k's committed `/5` answers, written as the bytes a Lean leg targets.
//!
//! Each case of `cases.toml` names a program of krs/semantics/kore/native/FLOW.toml. Its answer
//! record is found through kink.lock's `answer` row (the record files are named by a digest of
//! their key, so every kore.k change renames them) and read by kink's production readers only:
//! the protocol (`read_answer`), the K flow's own vocabulary (`read_answer`, `read_refusal_of`,
//! `judge_answer_refusals`), the cell reader (`EndMatcher::read_cell`) and the reason reader
//! (`KEnds::reason_reading`, `EndMatcher::read_reason`). From each reading it derives:
//! - `cell_kore`: the answer cell's content in its normal form (`EndMatcher::normal_form`), every
//!   collection of kore.k's signature in k-rust-kore's one form (`canonical::order_collections`
//!   under `CollectionLaws::of` the compiled definition), printed by k-rust-kore's compact
//!   printer;
//! - `cell_k`: `cell_kore` converted to KAST and printed by k-rust's KAST printer, which must read
//!   back to the same content;
//! - for a rejected answer, the declared end and `reason_kore` (the reason's normal form, printed
//!   alike), and kink's canonical refused document;
//! - `answer`: the answer in SCHEMA 2.3's end vocabulary, each final as object KORE (its yield
//!   through kore.k's program grammar, parsed and printed by k-rust-kore), which the $PGM encoding
//!   of the yield must give back.
//!
//! It also checks each case against its case document's expected cell (the ruled end), the
//! readings pairwise (kink's match agrees with `cell_kore` equality), and, for the cases marked
//! `run`, `cell_kore` against the answer cell of a run of kore.k on k-rust's backend.
//!
//! The goldens are pinned to the kore.k key `kompiled.toml` names `current`. Under
//! `KINK_K9_RECUT=1` the same test writes them instead of comparing ([`RECUT`]); nothing else
//! writes them.

mod kink_tier {
    use k_rust::kast::{
        Label,
        convert::{Converter, sort_hooks},
        parser::parse_sort,
        printer::Printer as KastPrinter,
    };
    use k_rust::kompile::{
        encode_kore_label,
        initial_configuration::{ConfigurationAssembler, ProgramGrammar},
    };
    use k_rust::kore::{
        ast::{Definition, Pattern, Sentence, Sort as KoreSort},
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
    use std::collections::{BTreeMap, HashMap};
    use std::path::{Path, PathBuf};
    use std::time::Instant;

    /// The one command that cuts the goldens again, from whatever kore.k is current.
    const RECUT: &str = "KINK_K9_RECUT=1 KRUST_GATE_Z3=system with-z3-static-5.3.3 cargo test \
                         -p kink-flow --test answers_k9 -- --ignored";
    const RECUT_VAR: &str = "KINK_K9_RECUT";
    const FORMAT: &str = "kink-k9-answer/1";
    const CUT_FORMAT: &str = "kink-k9-cut/1";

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

    /// The `answer` row of `program` in kink.lock: its request and the build's identity.
    fn lock_row(lock: &toml::Table, cases: &Cases, program: &str) -> (String, String) {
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
        assert_eq!(
            string(row, "verdict", program),
            "equal",
            "kink.lock: the record of `{program}` is not equal to the definition's end, so it is \
             no fixture of kore.k's answer"
        );
        (
            string(row, "request_sha256", program).to_owned(),
            string(row, "identity_sha256", program).to_owned(),
        )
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
    /// specification, and k-rust's printers and encoders over its compile.
    struct Readers<'s> {
        matcher: EndMatcher,
        laws: CollectionLaws,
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

    impl Readers<'_> {
        /// `term` in its normal form with every collection in k-rust-kore's one form.
        fn canonical(&mut self, term: &Pattern) -> Pattern {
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

        /// The canonical content of a cell reading ([`EndMatcher::read_cell`]).
        fn cell_of(&mut self, reading: &LoweredPattern, what: &str) -> Pattern {
            let content = self.content(&reading.target, what).clone();
            self.canonical(&content)
        }

        fn read_cell(&mut self, text: &str, what: &str) -> LoweredPattern {
            let cell = self.cell.clone();
            self.matcher
                .read_cell(&cell, text)
                .unwrap_or_else(|why| panic!("{what}: does not read as <{cell}>: {why}"))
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

    /// The Answer term of a cell content `kseq(inj{SortAnswer, SortKItem}(answer), dotk)`, and
    /// the constructor it applies, checked to be `constructor`; its arguments.
    fn answer_arguments<'p>(content: &'p Pattern, constructor: &str, what: &str) -> &'p [Pattern] {
        let item = match content {
            Pattern::Application { symbol, arguments } if symbol.name == "kseq" => {
                match arguments.as_slice() {
                    [item, Pattern::Application { symbol, arguments }]
                        if symbol.name == "dotk" && arguments.is_empty() =>
                    {
                        item
                    }
                    _ => panic!("{what}: the content is no one-item K sequence: {content}"),
                }
            }
            _ => panic!("{what}: the content is no K sequence: {content}"),
        };
        let (_, answer) =
            injection(item).unwrap_or_else(|| panic!("{what}: the item is no injection: {item}"));
        let label = encode_kore_label(&Label::new(constructor)).name;
        match answer {
            Pattern::Application { symbol, arguments } if symbol.name == label => arguments,
            _ => panic!("{what}: the answer is no `{constructor}` (`{label}`): {answer}"),
        }
    }

    /// The value of a String domain value, possibly injected.
    fn string_value(pattern: &Pattern, what: &str) -> String {
        let value = injection(pattern).map_or(pattern, |(_, term)| term);
        let string_sort = KoreSort::Application {
            name: "SortString".to_owned(),
            arguments: Vec::new(),
        };
        match value {
            Pattern::DomainValue { sort, value } if *sort == string_sort => value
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
        cell: Pattern,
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
        }

        // The records and their identity, through the lock (TOML and JSON plumbing).
        let native = cases.flow.parent().expect("FLOW.toml has a directory");
        let lock = read_toml(&native.join("kink.lock"));
        let mut records = BTreeMap::new();
        let mut identity = None::<String>;
        for case in &cases.cases {
            let (request, row_identity) = lock_row(&lock, &cases, &case.program);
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
            let ruled = readers.cell_of(&ruled_reading, what);

            let mut golden = json!({
                "format": FORMAT,
                "protocol": kink_flow::compare::PROTOCOL,
                "case": case.name,
                "program": case.program,
                "end": stated.word(),
            });
            let (reading, cell, refusal) = match &stated.end {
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
                    let cell = readers.cell_of(&reading, what);
                    // The ruled end: one canonical content (open-two: two K texts whose Set
                    // operands are in opposite orders).
                    assert!(
                        cell == ruled,
                        "{what}: the record's cell is not the case document's: {} against {}",
                        print(&cell),
                        print(&ruled)
                    );
                    golden["refused"] = Value::Null;
                    (reading, cell, None)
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
                    let arguments = answer_arguments(&ruled, constructor, what);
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
            let arguments = answer_arguments(&cell, &case.constructor, what);
            let answer = match (case.constructor.as_str(), arguments) {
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
            golden["answer"] = answer;

            // Round trip (a): cell_kore through the reference leg's printer reads back to it.
            let cell_k = readers.kast_text(&cell, what);
            let again = readers.read_cell(&cell_k, &format!("{what}: cell_k"));
            let again_cell = readers.cell_of(&again, what);
            assert!(
                again_cell == cell,
                "{what}: cell_k reads to another content"
            );
            golden["cell_kore"] = json!(print(&cell));
            golden["cell_k"] = json!(cell_k);
            for (left, right) in [(&reading, &again), (&again, &reading)] {
                assert_eq!(
                    readers.matcher.match_reading(left, right, &cases.cell),
                    Matched::Hit,
                    "{what}: cell_k and the record's reading are not one by kink's match"
                );
            }
            read.insert(
                case.name.clone(),
                Read {
                    reading,
                    cell,
                    refusal,
                    golden,
                },
            );
        }
        let read_at = started.elapsed();

        // Distinctness: kink's match of two readings agrees with cell_kore equality.
        let names = read.keys().cloned().collect::<Vec<_>>();
        for left in &names {
            for right in &names {
                let expected = if read[left].cell == read[right].cell {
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

        // Checked against a run: kore.k on the program on k-rust's backend, its answer cell
        // canonicalized as the record's is.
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
            let content = readers.content(&end, what).clone();
            // The run's cell as the run states it, its collections ordered and nothing else
            // done: a leg that compares its own run's cell with cell_kore applies no normal form
            // of kink's.
            let mut ordered = content.clone();
            order_collections(&mut ordered, &readers.laws);
            assert!(
                ordered == read[&case.name].cell,
                "{what}: the run's answer cell, its collections ordered, is not cell_kore: {}",
                print(&ordered)
            );
            let ran = readers.canonical(&content);
            let golden = &mut read.get_mut(&case.name).expect("read").golden;
            assert_eq!(
                print(&ran),
                golden["cell_kore"].as_str().expect("cell_kore"),
                "{what}: the run's answer cell is not cell_kore byte for byte"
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
