//! fz26 KINK-BASELINE-FINDINGS: kink-native's data facts (`data`), each definition's full
//! critical-pair check as kink reads it, on the route kink runs it on.
//!
//! - r4-empty (`testdata/flow/findings/r4-empty`, `f(_) => a` beside `f(_) => bb` over a sort
//!   with no element) has one undecided finding, so no end is data; naming it makes every end the
//!   terminal-value walk admits data again, the finding marked assumed. r3-plainq's pair
//!   (`q(_) => a` beside `q(_) => bb`) is genuine, so its name is refused (`decided`) and nothing
//!   becomes data (KINK-FINDING-NAMES: a premise known to be false is refused).
//! - A name that names no finding, or a decided one, is refused; a decided finding is never
//!   assumed.
//! - The mutant comparison reads only the findings outside the checked heads, and every finding
//!   when the gate read no head (an `IndexedAt` row is read for every set of heads).
//! - The names of a precondition row and of an equation finding are pinned (k-rust-fuzz pins the
//!   same literals).

use crate::support;

use std::collections::BTreeSet;

use k_rust::kompile::CompileOptions;
use k_rust::kore::parser::parse_definition;
use k_rust_backend::definition::BackendDefinition;
use kink_native::NativeValidator;
use kink_native::consistency::loaded_definition;
use kink_native::data::{DataEnds, DataFacts, FindingVerdict, data_ends};

/// The name of `kbf/listrow.k`'s precondition row (k-rust-fuzz's `tests/kink_names.rs` pins it
/// too): an unlabelled rule, so `id:` and its `UNIQUE_ID`.
const LISTROW_ROW: &str = "precondition:id:bc25e9f808a4bf8adb532e95bbf5555a7d75a50fc54d950b294ff9975cfeb9dd#506f6d3f46a3f384519a0a16f1f8522c";

fn on_a_big_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}

/// A compiled flow fixture's `spec.k`, loaded as kink runs it.
fn flow_definition(flow: &str, main_module: &str) -> std::sync::Arc<BackendDefinition> {
    let path = support::dir().join(format!("../flow/findings/{flow}/spec.k"));
    let compiled = NativeValidator::bind(
        support::load_path(&path, main_module),
        CompileOptions::default(),
    )
    .compile_baseline()
    .unwrap();
    loaded_definition(&compiled).unwrap()
}

/// The facts of a compiled flow fixture's `spec.k`, loaded as kink runs it.
fn flow_facts(flow: &str, main_module: &str, names: &[String]) -> DataFacts {
    DataFacts::of(&flow_definition(flow, main_module), names)
}

fn counter_facts() -> DataFacts {
    let compiled = NativeValidator::bind(support::load("counter.k"), CompileOptions::default())
        .compile_baseline()
        .unwrap();
    DataFacts::of(&loaded_definition(&compiled).unwrap(), &[])
}

#[test]
fn a_finding_leaves_no_end_data_until_it_is_named() {
    on_a_big_stack(|| {
        let strict = flow_facts("r4-empty", "R4", &[]);
        assert_eq!(data_ends(&strict), DataEnds::None);
        let [finding] = strict.unnamed().try_into().unwrap();
        let name = finding.name.clone().expect("named");
        assert!(name.starts_with("root:id:"), "{name}");
        assert_eq!(finding.verdict, FindingVerdict::Undecided);
        assert!(!finding.assumed);
        assert!(strict.refused_names().is_empty());

        let named = flow_facts("r4-empty", "R4", std::slice::from_ref(&name));
        assert!(matches!(data_ends(&named), DataEnds::Admitted(_)));
        assert!(named.unnamed().is_empty());
        let [assumed] = named.findings().try_into().unwrap();
        assert!(assumed.assumed);
        assert_eq!(assumed.identity, finding.identity);
        assert!(named.refused_names().is_empty());
        assert_eq!(named.value()["assume_joined"], serde_json::json!([name]));

        assert!(matches!(data_ends(&counter_facts()), DataEnds::Admitted(_)));
    });
}

/// KINK-FINDING-NAMES (Q5): a genuine pair has a ground input with two normal forms, so a premise
/// that it joins is known to be false: its name is refused (`decided`) and the finding stays.
#[test]
fn a_genuine_finding_is_never_assumed_and_its_name_is_refused() {
    on_a_big_stack(|| {
        let strict = flow_facts("r3-plainq", "PQ", &[]);
        let [finding] = strict.unnamed().try_into().unwrap();
        assert_eq!(finding.verdict, FindingVerdict::Genuine);
        let name = finding.name.clone().expect("named");
        let named = flow_facts("r3-plainq", "PQ", std::slice::from_ref(&name));
        assert_eq!(data_ends(&named), DataEnds::None);
        assert!(named.unnamed().contains(&finding));
        let [refusal] = named.refused_names().try_into().unwrap();
        assert_eq!(refusal.reason, "decided", "{refusal:?}");
        assert!(refusal.detail.contains("genuine"), "{refusal:?}");
    });
}

#[test]
fn a_name_that_names_no_finding_is_refused() {
    on_a_big_stack(|| {
        let facts = flow_facts(
            "r4-empty",
            "R4",
            &["root:x,y#00000000000000000000000000000000".to_owned()],
        );
        let [refusal] = facts.refused_names().try_into().unwrap();
        assert_eq!(refusal.reason, "no-finding", "{refusal:?}");
        assert!(refusal.detail.contains("names no finding"), "{refusal:?}");
        assert_eq!(data_ends(&facts), DataEnds::None);
    });
}

/// INT8 follow-ups (review N4)'s hand-written KORE: an equation whose right-hand side leaves `Y`
/// unbound is a decided finding, which no name assumes and whose name is refused.
#[test]
fn a_decided_finding_is_never_assumed_and_its_name_is_refused() {
    fn fixture() -> &'static str {
        kink_patch::repo::repo_text(
            "crates/k-rust-backend/tests/fixtures/overloaded-list-owise.kore",
        )
    }
    let (head, tail) = fixture().rsplit_once("endmodule").expect("one module");
    let source = format!(
        r#"{head}
    symbol any{{}}(SortExps{{}}) : SortVal{{}} [function{{}}()]
    axiom{{R}} \implies{{R}}(
        \and{{R}}(\top{{R}}(),
            \and{{R}}(\in{{SortExps{{}}, R}}(X0:SortExps{{}}, Es:SortExps{{}}), \top{{R}}())),
        \equals{{SortVal{{}}, R}}(any{{}}(X0:SortExps{{}}), \and{{SortVal{{}}}}(Y:SortVal{{}}, \top{{SortVal{{}}}}())))
        [label{{}}("any-unbound")]
endmodule{tail}"#
    );
    let definition = BackendDefinition::internalize(
        &parse_definition(&source).unwrap(),
        "OVERLOADED-LIST-OWISE",
    )
    .unwrap();
    let strict = DataFacts::of(&definition, &[]);
    let decided = strict
        .unnamed()
        .into_iter()
        .find(|finding| finding.verdict == FindingVerdict::Decided)
        .expect("a decided finding");
    let name = decided.name.clone().expect("named");
    // k-rust-fuzz `findings.rs` reads the same name.
    assert!(name.starts_with("equation:any-unbound#"), "{name}");
    let named = DataFacts::of(&definition, std::slice::from_ref(&name));
    assert!(
        named.unnamed().contains(&decided),
        "a decided finding is never assumed"
    );
    let refusals = named.refused_names();
    assert!(
        refusals.iter().any(|refusal| refusal.name == name
            && refusal.reason == "decided"
            && refusal.detail.contains("decided finding")),
        "{refusals:?}"
    );
}

/// The mutant comparison: findings inside the checked heads are the consistency gate's; only
/// those outside are compared, by identity and name.
#[test]
fn only_the_findings_outside_the_checked_heads_are_compared() {
    on_a_big_stack(|| {
        let plainq = flow_facts("r3-plainq", "PQ", &[]);
        let clean = counter_facts();
        let none = BTreeSet::new();
        assert!(!plainq.differs_outside(&plainq, Some(&none)));
        assert!(plainq.differs_outside(&clean, Some(&none)));
        assert!(clean.differs_outside(&plainq, Some(&none)));
        // Every head checked: every finding is the gate's.
        assert!(!plainq.differs_outside(&clean, None));
        // `q` checked: its pair is inside.
        let q = flow_definition("r3-plainq", "PQ")
            .symbols()
            .keys()
            .filter(|name| name.starts_with("Lblq"))
            .map(ToString::to_string)
            .collect::<BTreeSet<_>>();
        assert_eq!(q.len(), 1, "{q:?}");
        assert!(!plainq.differs_outside(&clean, Some(&q)));
        // Assuming a finding does not hide it from the comparison.
        let empty = flow_facts("r4-empty", "R4", &[]);
        let name = empty.unnamed()[0].name.clone().expect("named");
        let named = flow_facts("r4-empty", "R4", &[name]);
        assert!(named.unnamed().is_empty());
        assert!(!named.differs_outside(&empty, Some(&none)));
        assert!(named.differs_outside(&clean, Some(&none)));
    });
}

/// fz26 KINK-OVERLOAD-VALUE: the walk admits an application of an overload data head only with
/// the definition's own facts (`data_ends`, `ObservationDecider::judging_data`), only where
/// k-rust's `is_data` holds on it (instance-normal: no overload equation of the definition
/// applies), and, for leaves of another definition, only where it is data there too. FZ-OVERLIST's
/// `ov` (`testdata/k/overload/ov.k`): `1, .Ids` at sort `Exps` holds an `Int`, which no overload
/// equation lowers to `Ids`, so it is a normal form; `a, .Ids` at sort `Exps` is lowered to an
/// `Ids` list by an overload equation, so it is not.
#[test]
fn an_overload_application_is_data_only_where_it_is_instance_normal() {
    use k_rust::kore::ast::{Pattern, Sort, Symbol};
    use k_rust_backend::term::Sort as InternalSort;
    use kink_native::feasibility::TestInitialState;
    use kink_native::step_events::ObservationDecider;
    on_a_big_stack(|| {
        let compiled = NativeValidator::bind(
            support::load_path(&support::dir().join("overload/ov.k"), "OV"),
            CompileOptions::default(),
        )
        .compile_baseline()
        .unwrap();
        let definition = loaded_definition(&compiled).unwrap();
        let facts = DataFacts::of(&definition, &[]);
        let ends = data_ends(&facts);
        assert!(matches!(ends, DataEnds::Admitted(_)), "{facts:?}");
        let sort = |name: &str| Sort::Application {
            name: name.to_owned(),
            arguments: Vec::new(),
        };
        let symbol = |result: &str, arity: usize, data_head: bool| {
            definition
                .symbols()
                .values()
                .find(|symbol| {
                    symbol.result_sort == InternalSort::simple(result)
                        && symbol.argument_sorts.len() == arity
                        && symbol.name.starts_with("Lbl")
                        && ends.overload_head(&symbol.name) == data_head
                        && (arity == 2 || symbol.name.contains("List"))
                })
                .unwrap_or_else(|| panic!("a symbol of {result}/{arity}"))
                .name
                .to_string()
        };
        let cons = symbol("SortExps", 2, true);
        let unit = symbol("SortIds", 0, false);
        let app = |name: &str, arguments| Pattern::Application {
            symbol: Symbol {
                name: name.to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments,
        };
        let inj = |from: &str, to: &str, argument| Pattern::Application {
            symbol: Symbol {
                name: "inj".to_owned(),
                sort_parameters: vec![sort(from), sort(to)],
            },
            arguments: vec![argument],
        };
        let dv = |of: &str, value: &str| Pattern::DomainValue {
            sort: sort(of),
            value: value.into(),
        };
        let list = |element: Pattern| {
            app(
                &cons,
                vec![element, inj("SortIds", "SortExps", app(&unit, Vec::new()))],
            )
        };
        let int = list(inj("SortInt", "SortExp", dv("SortInt", "1")));
        let id = list(inj("SortId", "SortExp", dv("SortId", "a")));
        let solver = k_rust_backend::smt::NoSolver;
        let decider = |judging: bool| {
            let decider =
                ObservationDecider::new(&definition, &solver, TestInitialState::of_test(&int));
            if judging {
                decider.judging_data(ends, ends)
            } else {
                decider
            }
        };
        assert!(ends.overload_application_is_data(&definition, &int));
        assert!(decider(true).definition_independent(&int));
        assert_eq!(decider(true).terminal_value(&int), Some(int.clone()));
        // Without the definition's facts, or with a finding left, no overload application.
        assert!(!decider(false).definition_independent(&int));
        assert!(!DataEnds::None.overload_head(&cons));
        // Not instance-normal: an overload equation lowers it.
        assert!(!ends.overload_application_is_data(&definition, &id));
        assert!(!decider(true).definition_independent(&id));
        // Nested in a free constructor, judged once at the outermost overload application.
        assert!(decider(true).definition_independent(&inj("SortExps", "SortKItem", int.clone())));
        // A leaf of another definition (counter.k lacks the symbols): not data there.
        let counter = loaded_definition(
            &NativeValidator::bind(support::load("counter.k"), CompileOptions::default())
                .compile_baseline()
                .unwrap(),
        )
        .unwrap();
        let counter_facts = DataFacts::of(&counter, &[]);
        let leaves = ObservationDecider::for_leaves_of(
            &definition,
            &counter,
            &solver,
            TestInitialState::of_test(&int),
        );
        assert!(
            !leaves
                .judging_data(ends, data_ends(&counter_facts))
                .definition_independent(&int)
        );
    });
}

/// fz26 KRUST-ANYWHERE-HEAD (review M7, the reverse r2-anyw shape): in `anyw-anywhere.k` the
/// production `c(Int)` heads the plain rule `c(1) => d [anywhere]`, so the compiler declares it
/// `anywhere, function, value-production`. It is a data head now (no overload equation is
/// needed), and the walk admits an application of it exactly where k-rust's `is_data` holds:
/// `c(2)`, which the rule does not match, is a normal form in every context and a value; `c(1)`,
/// which the rule rewrites to `d`, is not data, so the two definitions of the r2-anyw pair never
/// compare `c(1)` with `d`.
#[test]
fn a_plain_anywhere_head_is_a_data_head_and_admits_only_irreducible_applications() {
    use k_rust::kore::ast::{Pattern, Sort, Symbol};
    use kink_native::feasibility::TestInitialState;
    use kink_native::step_events::ObservationDecider;
    on_a_big_stack(|| {
        let compiled = NativeValidator::bind(
            support::load_path(&support::dir().join("overload/anyw-anywhere.k"), "AW"),
            CompileOptions::default(),
        )
        .compile_baseline()
        .unwrap();
        let definition = loaded_definition(&compiled).unwrap();
        let facts = DataFacts::of(&definition, &[]);
        let ends = data_ends(&facts);
        let DataEnds::Admitted(heads) = ends else {
            panic!("{facts:?}");
        };
        let c = "Lblc'LParUndsRParUnds'AW-SYNTAX'Unds'Foo'Unds'Int";
        assert_eq!(
            heads.names().map(ToString::to_string).collect::<Vec<_>>(),
            [c]
        );
        let application = |value: &str| Pattern::Application {
            symbol: Symbol {
                name: c.to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments: vec![Pattern::DomainValue {
                sort: Sort::Application {
                    name: "SortInt".to_owned(),
                    arguments: Vec::new(),
                },
                value: value.into(),
            }],
        };
        let solver = k_rust_backend::smt::NoSolver;
        let decider = |term: &Pattern| {
            ObservationDecider::new(&definition, &solver, TestInitialState::of_test(term))
                .judging_data(ends, ends)
        };
        let irreducible = application("2");
        assert!(ends.overload_application_is_data(&definition, &irreducible));
        assert!(decider(&irreducible).definition_independent(&irreducible));
        let reducible = application("1");
        assert!(!ends.overload_application_is_data(&definition, &reducible));
        assert!(!decider(&reducible).definition_independent(&reducible));
    });
}

/// fz26 KINK-OVERLOAD-VALUE consumes k-rust's data judgement rather than re-implementing it, so
/// the passages its soundness rests on are pinned by digest (kink-flow's query, and kink-native's
/// bridge on an undefined step's pre-step configuration, read the existence predicate,
/// `definedness`'s `ground_defined`, which is pinned here too; for the bridge, true completes the
/// leaf and false leaves it unknown):
/// - `data_term`'s module documentation from "The class" through "Two definitions" (what a data
///   term is, why two differ in each definition's initial model under A1+ and A2, and that ends
///   compared across two definitions must be data in both, each judged by its own);
/// - `data_heads` (a finding leaves no head), the selection of the data heads
///   (`data_head_names`, `canonical_overload_equation`), `is_data_walk` (no data without a
///   confluent check) and the walk `is_data` makes (`built_from_data`);
/// - the instance-normal scan `built_from_data` calls on an overload application
///   (`instance_normal.rs`: its module documentation, `instance_normal` and `excluded`), whose
///   equations are rooted at the application's head and read only its own subterm, which is why
///   judging once at the outermost overload application is `is_data` on the whole end (review N1).
///
/// A k-rust change that moves any of them fails here, and kink's reading (kink-native
/// `data::data_ends`, the TV-01 walk) is checked against it again before re-pinning.
///
/// fz26 int9: the module documentation was re-pinned after FZ-EMPTYJOIN-WITNESS, which reads
/// the definition in `M+` under A1+ (witness equations, fresh constants) where it read `M_NF`
/// under A1. Data terms are still free of the constants and normal forms, and two different data
/// terms still differ in the initial model, so `data_ends` and the walk are unchanged; kink's
/// own docs quote `M+` and A1+ since KINK-WITNESS. `data_heads` was re-pinned after KINK-WITNESS,
/// which also copies the check's adopted witnesses into `DataHeads`; the heads and findings it
/// returns are unchanged.
///
/// fz26 INT9-FIX-DOCS (review CHKB-1): "Two definitions" now says that two different data terms
/// differ in each definition's initial model by the argument above under A1+ and A2, where it
/// said A1 and A2; the argument it points to already read `M+` under A1+, so the sentence names
/// the premise that argument needs. Only the module documentation is re-pinned (`doc`).
///
/// fz26 KRUST-ANYWHERE-HEAD: the head selection is `data_head_names` (H1-H3 of the module
/// documentation): an `anywhere` production that is not a declared function, declared total or
/// `value-production`, with no hook, lemma or ceil equation at its index, rooting executable
/// equations whose overload ones are canonical. "The class" states why an instance-normal
/// application of such a head over data is a normal form in every context (an `anywhere`
/// equation reads only the term it matches) and an element (H2), and that data implies
/// existence in `M+`; A2 names the predicate lemmas outside the scan; "Two definitions" names
/// the `X:Id[N]` and `Id < Val` mutants; "Assumed pairs" says "data heads". `data_heads` changes
/// only by the selection's name. `canonical_overload_equation`, `is_data_walk`,
/// `built_from_data` and the instance-normal scan are byte-identical. kink's walk is unchanged:
/// it reads the heads through `DataEnds::overload_head` and judges each outermost application
/// with `is_data`, which now admits SIMPLE's `a[4]`, hence `TERMINAL_VALUE_VERSION` v2.
/// `ground_defined` is new: the existence predicate kink-flow's query reads on a matched state.
///
/// fz26 KRUST-ANYWHERE-HEAD fix round (review D1, SD1, M-f, M-h): `ground_defined` runs its walk
/// in `Proof` mode (a function of the term and the definition), and the pin now also covers what
/// it delegates to, the walk and its node (`ceil_term`, `ceil_term_walk`, `ceil_term_node`), the
/// ceil-equation step (`apply_ceil_equation`, `ceil_theory_condition`, the new
/// `value_production_ceil_equations`: a conditional, undecided or unusable ceil equation offered
/// at a `value-production` application keeps its `\ceil` owed, one whose `requires` is decided
/// true gives its condition), the discharge (`irreducible_application_is_defined`,
/// `is_value_production`), `only_top` and the witness `application_owes_nothing`. The module
/// documentation (`doc`) says that k-rust's apartness test does not separate two applications of
/// an equation head even of one shape, so data implies existence only in `M+`.
/// Literal-row recovery adds `LiteralCandidate` beside `Undecided` in the two ceil
/// consumers. Both retain the same unknown branch; neither applies a recovered literal
/// candidate. Removing those two alternatives recovers the previous pinned bytes exactly.
/// POST-01 renames that branch from `RecoveredLiteral` to `LiteralCandidate`: eligibility is
/// checked lazily only by term-equation application. The ceil consumers still take the same
/// unknown branch, and their only changed bytes are the variant name.
///
/// KINK-FINDING-NAMES: `data_heads` also computes each finding's name (k-rust-backend
/// `data_term::names::finding_name`) beside the findings, and builds one `DataHeads` whether or
/// not there is a finding; the heads it selects (none while a finding is left, else
/// `data_head_names`) and the findings are unchanged. Only `data_heads` is re-pinned.
///
/// kink27 R1-TRUST (main `d3e259fe1`): `apply_ceil_equation` changed. 6058eb6bb made it
/// `pub(crate)` (the SMT domain reading, `smt/functional.rs` `domain_plan`, calls it), and four
/// later commits put four source-checked observation domains before the ceil equations (the
/// selector of 68e362935, the map lookup of c6cf8ffcb, the product field of fdb3ac1a5, the list
/// prefix of 0ce3c27e8); every other pinned passage is byte-identical. What kink reads from the
/// walk is one-sided: `ground_defined` true makes a matched state a hit (kink-flow `pattern`),
/// false makes it `unknown`, never `no`; and the answer is a function of the term and the
/// definition. Both still hold. The map lookup and list routes return a `Term` condition (key
/// membership, a length bound), never `\top`, so they only owe; their contracts decline where a
/// source ceil or value row is offered at the head, where the old step would have read it. The
/// selector route returns `\bot` where the input is decided off the image, which only owes, and
/// owes nothing where the input is an instance `E[v]` of the compiler's exact image-domain
/// equation `\ceil(project:S(X)) = \exists V. X = E[V]` (witness `V := v`, `v` a subterm the walk
/// checks), which is what that unconditional ceil equation states and which the catalog accepts
/// only with its forward and inverse equations and no competing row. The product route owes
/// nothing for a field `f(p)` of a sort whose complete no-junk axiom has one constructor `c`
/// (`sole_constructor_heads`, no equation head building the sort) when `f`'s one row is the
/// unconditional `f(c(X1, ..., Xn)) = Xi`: every element `p` is some `c(a1, ..., an)`, so `f(p)` is
/// `ai`, which exists; the walk still owes `p`'s own definedness. Each new `\top` thus rests on the
/// definition's equations and compiler-derived axioms, or on a lemma the `simplification` row of
/// `TRUSTED_CLAIMS` withdraws when its support is touched (a field row may be a lemma); none reads
/// a solver, a budget or the run, and each catalog is built once from the loaded definition. So
/// kink's reading is unchanged: some states move from `unknown` to `hit`, through k-rust's revision
/// in kink's identity, and no kink identity constant moves. The entry functions of the four
/// routes, and the selector and product catalogs where their `\top` is decided, are pinned too.
///
/// R1-TRUST fix round 1 (review should-fix 1 and 3): `ground_defined`'s documentation now names
/// every route by which the walk discharges a partial application (the observation catalog's
/// four shapes, of which the map and list ones only owe a `Bool` condition; an unconditional
/// ceil equation; the `value-production` marker) and its closing list adds a ceil equation's
/// discharge, a projection on its image and a one-constructor field. Only that comment moved,
/// not the code: the documentation now says what the walk above already does, so `ground_defined`
/// is re-pinned. `application_owes_nothing`'s documentation was corrected alike; its pin starts at
/// the signature, so its digest does not move. The pin also covers the helpers the argument above
/// rests on, each of which can make a route answer `\top` wrongly without moving a pinned entry
/// point. `sole_constructor_heads` offers a sort only when its no-junk domain has one head;
/// `FiniteConstructorDomain::complete` mints that domain only when no equation head can build the
/// sort and every free-constructor instance that can is listed, scanning the symbols
/// `FixedRootSymbols::of` indexes (`fixed_root_symbols_of`: every free constructor and equation
/// head but `inj`); `collect_finite_sort_constructors` reads the no-junk axiom and drops it when
/// an alternative has no constructor head (a `\top` of domain values included) or none is
/// `\bottom`; `constructor_head` makes an injection alternative a head of its own, so a sort with a
/// subsort is never a one-constructor sort. `Field::input_of` is the head, sort-argument and
/// exact input-sort check that confines `field_is_defined` to an input of the product sort (a
/// supersort input may be another constructor's value). `observation::plain` gives both catalogs
/// rows with no `ensures`, no existential and no concreteness restriction, so each row holds of
/// every instance. `embedding_shape` confines the image `E` to licensed injections and
/// free-constructor `kseq(_, dotk)` spines, on which matching decides an instance by structure
/// alone; `Selector::project` rebuilds the projection `selector_domain` compares the term with,
/// at the selector's input sort.
///
/// kink27 INT1 (re-read on the combined tree): R1-PINS added three comment lines to
/// `Selector::checked` naming the compiler's matching criterion; its code is unchanged, so it is
/// re-pinned. R1-SIMPLE made `ceil_theory_condition` pass over a usable instance whose bindings
/// hold an effect (`deferred::holds_impure_application`). Passing over an instance only removes
/// a route by which the walk discharges a `\ceil`: the function then returns a later usable
/// instance's condition (each instance of an unconditional ceil equation is an equality of the
/// definition), or `None`, after which `ceil_term_node` either keeps the obligation owed or asks
/// `value_production_ceil_equations`, a route pinned above. No route gains a `\top` it did not
/// have, so `ground_defined` stays one-sided and it is re-pinned.
///
/// GAP K2 (kink27's gap round, ticket K2; re-pinned at integration C, which K2's own checks did
/// not run): `range` past the end of its list is class `outside-domain` (`\bottom` in some models,
/// a list in others), so `observation::lists::domain` no longer states `size(L) >= k` as the
/// whole domain of `range(L, k, 0)`: it states `size(L) >= k OR \ceil(range(L, k, 0))`, the
/// second member the deferred atom (`Predicate::Defined`), which is never re-walked.
/// Where `size(L) >= k` holds the domain is that predicate, as before; elsewhere it is no longer
/// refuted. The change removes a route to `no` and adds no route to `\top`, so `ground_defined`
/// stays one-sided; the element-index branch (`L[I]`, determined `\bottom` past the end) is
/// unchanged. `list_domain` is re-pinned; the rest is byte-identical.
///
/// GAP K3 (kink27's gap round, ticket K3, with its fix round 1): an equation or a source row
/// holding a literal whose element the definition leaves open (`k_rust_backend::literal`) is read
/// by none of these routes, as each would decide a match, an image or a condition on k-rust's
/// element. `value_production_ceil_equations` returns `None` at such a ceil equation (the
/// `\ceil` stays owed, as at an undecided matching); `ceil_theory_condition` passes over one (a
/// later usable instance's condition, or none); `excluded` never excludes such an equation, so a
/// term it is offered is not instance-normal; `observation::plain` refuses such a row, so the
/// selector, product and map catalogs admit fewer rows. Each change removes a route to `\top`, an
/// exclusion or a catalog contract and adds none: `ground_defined` and `instance_normal` stay
/// one-sided (some states move from `hit` to `unknown`, none to `no`), and the answers are still
/// functions of the term and the definition. The four pins are re-pinned; the rest is
/// byte-identical.
///
/// NT-38-1 (k-rust 50f00554b; re-pinned at kink27 R6-PINS, main had been red on this pin since):
/// `excluded` also passes over an equation that gives the subject back
/// (`gives_subject_back`): equation matching matches its left-hand side to the subject itself by
/// a substitution under which its right-hand side is the subject, it ensures nothing, and its
/// left-hand side holds no collection (`holds_collection`). Without collections the matching is
/// syntactic, so an instance `σ(t)` of the subject is matched only by `σ` after that
/// substitution, and the equation's instance there is `σ(t) = σ(t)`, which states nothing of the
/// term (the evaluator already ends a lineage at such a step and takes the term as its value);
/// not reading `requires` only drops instances where it does not apply. So `instance_normal`
/// still answers yes only of a term every instance of which is a normal form: it stays
/// one-sided, and a term such an equation used to keep unreduced is now instance-normal (more
/// ends are data, none fewer). `instance_normal_doc` and `excluded` are re-pinned and the two new
/// helpers are pinned; the rest is byte-identical.
///
/// Short-circuit readings (k-rust aaf320ee8; re-pinned later, as that commit's own checks did not
/// run this test): `ceil_term_node` now binds the obligations `deferred_operand_obligations`
/// states for a deferred operand to `stated` and, when they hold `\bottom`
/// (`Predicate::False`), calls `path_facts::note_short_circuit_reading` before extending
/// `before` with them as it did. That call only records a fact of the run, when a recording is
/// open; it returns nothing, and the walk reads no recorded fact. The walk's value is unchanged:
/// the same obligations in the same order, the same early returns, and no route to `\top` or to
/// `no` added or removed. So `ground_defined` stays one-sided and kink's reading is unchanged.
/// `ceil_term_node` is re-pinned; the rest is byte-identical.
///
/// Lean retirement (the k-rust commit that deletes `lean/`): `ground_defined`'s
/// documentation no longer names the Lean theorem `ceilFree_sound`; it names the meaning of the
/// `ceil_free` attribute that term.rs states. Only that comment moved, not the code: the walk still
/// skips exactly the subterms whose stored `ceil_free` holds, so `ground_defined` stays one-sided
/// and is re-pinned. That shortcut now rests on k-rust's property test of it
/// (`tests::definedness`) and on its debug-build check (`definedness::check_ceil_free`), not on a
/// proof; kink-flow's README says so among the trusted claims. The rest is byte-identical.
///
/// Solver-only observation members (the k-rust commit after which observation readings and their
/// solver-only helpers exist only where a solver query or a test builds them; re-pinned when it
/// landed, as its own checks did not run this test): the `Field` that `Products::field` builds
/// stores its column only in builds with Z3 or tests (`#[cfg(any(feature = "z3", test))]`), since
/// only `Products::field_value` and `Products::reconstruction`, which exist under the same
/// condition for the solver's queries, read it. The function's returned key and column, every
/// condition under which it returns `None`, and the head, sorts, input and output of the `Field`
/// are the same in every build, and no function this test pins reads a `Field`'s column. So the
/// product catalog admits the same rows and kink's reading is unchanged. `products_field` is
/// re-pinned; the rest is byte-identical.
///
/// Open points as KCore's parameters (k-rust e0a8e72bb for the first two functions, a590b5213
/// for the code of the other two, whose comments f25c44a5d then reworded, as `git log -L` of
/// each function from f5738b8e2 shows; re-pinned later, as their own checks did not run this
/// test):
/// `ground_defined` and `application_owes_nothing` now run
/// their walks inside `open_point::reading_free`, a withholding scope (strict, answering no
/// `open`) whatever scope the caller is in, so every parameter the walk meets answers
/// `Withhold`. `value_production_ceil_equations` and `ceil_theory_condition` now ask
/// `literal::withheld(open_literals)`, true unless the scope reads the parameter
/// `mint-literal-out-of-range` (a default-mode run), in place of the open-literal check by
/// unique id; under the walk's own scope it is always true, so the first still returns `None`
/// at such an equation and the second still passes over one. Every other route that meets a
/// withheld answer inside the walk makes its attempt undecided, passes over the equation, or
/// gives up the deferred step (`simplify`, `deferred`, `literal::answer_where`), and none
/// discharges a `\ceil` there. Before, a strict run's scope answered such a point `open`, an
/// error that the walk also answers false; a default-mode scope could read it, a `\top` the
/// walk no longer has. So no route to `\top` is added and the walks stay one-sided; under the
/// withholding scope the walks run in, whatever mode kink's runs read in (default since
/// KDEFRUN), their answers are the ones they were. The four pins are
/// re-pinned; the rest is byte-identical.
///
/// Contradicted ceil equations (k-rust `72a908b0b`, ticket `krust-ceil-claim-contradicted`):
/// `ceil_theory_condition`'s body moved, unchanged but for two lines, into the new
/// `ceil_theory_instance`, which also returns the ceil equation whose instance gave the condition
/// (`let written = rule;` before the instances are taken, and `Arc::clone(written)` beside the
/// same filtered predicates); `ceil_theory_condition` is now that function with the equation
/// dropped. The clone observes and decides nothing, so the condition, and every route of the walk
/// through it, is the one it was. The new consumers of `ceil_theory_instance`
/// (`ceil_equations_stating_defined`, which simplify's lineage calls to record a contradicted
/// ceil equation) are no part of the judgement and are not pinned: they find records, which the
/// run-level exclusion reads. `ceil_theory_condition` is re-pinned and `ceil_theory_instance`
/// pinned; the rest is byte-identical.
///
/// The hooks' silent points (k-rust G9, ticket `krust-hook-silent-points`, `65cab67b7` and
/// `fc2d163b6`; re-pinned on the co-land head, which G9's own checks did not run):
/// `int-pow-negative`, `int-powmod-negative` and `list-off-range` are open points read in the
/// reading mode. `apply_ceil_equation` asks one new route after the list one,
/// `power_domain_in_every_reading`: at `^Int` or `^%Int` whose ceil equations are k-rust's own
/// AM-12 ones alone (known by their embedded `domains.md` source), it owes `E >=Int 0` (and `C`
/// not 0 for `^%Int`), or the deferred atom `Predicate::Defined` of the application, which the
/// walk never expands again. `value_production_ceil_equations` returns `None` at, and
/// `ceil_theory_instance` passes over, a ceil equation `builtin::ceil_equation_may_state`
/// refuses: k-rust's own ceil equation of a power at an exponent that may be negative, outside a
/// default-mode scope, so under the walk's withholding scope (`reading_free`) every such one.
/// `list_domain`'s element-index branch (`L[i]`) now owes the length bound or the same deferred
/// atom, as GAP K2 made the `range(L, k, 0)` branch owe; both branches now read the bound from
/// `length_bound`. Each change owes a `Term` condition or passes over an equation, and none
/// answers `\top`: `E >= 0` (and `C` not 0) and `size(L) >= i + 1` are the definedness every
/// reading of the point gives, and the atom is decided only by the predicate simplifier, outside
/// the walk. Before, the AM-12 equation stated `E >= 0` as the whole domain, and `L[i]` owed the
/// bound alone, so past them the walk refuted the application on the reading `no-value`; now it
/// leaves it owed. So the change removes routes to `no` and adds none to `\top`; under the fixed
/// scope kink's walks run in, each answer is still a function of the term and the definition,
/// and `ground_defined` stays one-sided. The four are re-pinned, and the helpers whose condition
/// a wrong `\top` could come from are pinned: `power_region`, whose `stated` is the owed
/// condition (that entry is dropped, probed instead, see the last paragraph),
/// `power_domain_in_every_reading`, and `length_bound`. The rest is byte-identical.
///
/// Set definedness at hook-at-declared-sort (k-rust `7108c2a01e`, ticket
/// `krust-set-nilpotence-silent-strict`; re-pinned on its land head, which the lane's own checks
/// did not run): in `ceil_term_node`'s set arm, where the walk would state the disequalities of
/// the set's elements and their absences from its rest (`after` not empty) at a sort whose
/// repeated element is the open point hook-at-declared-sort (any `SET.Set` sort but the
/// library's Set), and `repeat_reading_stated` does not take the reading `hook-carries`, the
/// walk now pushes the set's own `\ceil` onto `before` and returns no atoms, in place of
/// returning those atoms. `repeat_reading_stated` takes `hook-carries` only in a default-mode
/// scope (an Explore scope that assigned it did too, until registry-cut stage 2 removed that mode), so under the walk's withholding scope
/// (`reading_free`) it never does. The change owes an opaque `\ceil` where it owed atoms: no
/// route to `\top` is added, and where the atoms would have been decided true the set is now
/// still owed. At the library's Set, and where `after` is empty, the walk is unchanged. So
/// `ground_defined` stays one-sided; it answers yes at fewer sets of other `SET.Set` sorts.
/// `ceil_term_node` is re-pinned, and `repeat_reading_stated` is pinned: kink's reading of the
/// set arm rests on it answering false under `reading_free`, and a change there could restore
/// the atoms without moving `ceil_term_node`. The rest is byte-identical.
///
/// Plain symbols (k-rust KPLAIN, branch `krust-plain-symbols`; re-pinned on its merge head,
/// which the lane's own checks did not run): `SymbolAttributes::symbol_type` is private, and
/// `application_owes_nothing`, `ceil_term_node`, `data_head_names`, `built_from_data`,
/// `power_region` and `selector_checked` read it through the accessors that name each property
/// (`exactly_one_value`, `owes_definedness`, `is_computed`, `is_total_function`,
/// `is_partial_function`, `is_constructed`) and `head_role`'s new `HeadRole::Plain`, which
/// `built_from_data` answers as not data. On the old types (Constructor, Total, Partial) each
/// accessor gives the old comparison's answer. The change is in `symbol_attributes`, which
/// reclassifies five classes of symbol: (A) `total` alone, without `function`, was Total and is
/// Plain; (B) `anywhere` without `function` or `total` was Partial and is Plain (an equation
/// head still); (C) `anywhere` with `total`, without `function`, was Total and is Plain; (D) a
/// symbol with no attribute, or with `injective` alone, was refused at load and loads as Plain;
/// (E) `total` with `macro` or `alias`, without `function`, was Total and is Partial. A Plain
/// symbol has exactly one value only where a written sentence states it (form F1,
/// `\exists V. V = f(X1, ..., Xn)`), so B and C widen only on a written sentence: B with F1 now
/// owes nothing in `application_owes_nothing` and `ceil_term_node` and passes H2 in
/// `data_head_names`, which is what F1 states; C is admitted by `selector_checked` only beside
/// the compiler's written domain, forward and inverse equations, on which that route's `\top`
/// rests. Each such sentence holds in every model of the definition. The stated facts are
/// computed per loaded definition, so a mutant that deletes the F1 sentence loses the widening
/// on its own side. Everything else is the same or fewer defined, free or data: A and C without
/// F1 owe a definedness they did not owe, D (no definition with one loaded before) is defined
/// only with F1, E owes more, B without F1 owes what it owed, and `power_region`'s candidates
/// differ only among symbols that carry the `INT.ge` hook and SMT `>=`, which denote one
/// relation. So `ground_defined` and the data heads stay one-sided. The six are re-pinned, and
/// the term.rs accessors, `head_role` and `symbol_attributes` are pinned, so that the
/// reclassification cannot drift unseen behind spans that only call them. The rest is
/// byte-identical.
///
/// Converted (pins are no evidence, owner, 2026-11-28: a digest of k-rust text is a change
/// trigger, not evidence, and a function-body digest is dropped in favour of a probe of what kink
/// derives from the function): the `symbol_attributes` entry is dropped. It turned red at k-rust's
/// `cell-below-its-collection` change (branch `krust-blocked-cell-collection`, `09870c3330`),
/// which changed only the comment above its returned declaration (the new
/// `cell_collection_instance` field is set by `attach_cell_collections`, not decided from the
/// declaration). What kink reads of the function is the class it gives each declaration, through
/// the accessors and `head_role`: that is probed by
/// [`the_symbol_classes_kink_reads_are_decided_by_the_declaration`], on one symbol of each class
/// the KPLAIN entry above lists (the three typed classes, A to E, and F1's widening of a plain
/// symbol). Every other entry is unchanged.
///
/// Plain `anywhere` heads are never rigid (branch `krust-plain-never-rigid`): a plain symbol
/// with `anywhere` keeps `HeadRole::EquationHead`, but `anywhere{}()` adds no sentence
/// (`kk:t490`), so no attribute states that two of its normal forms are different values.
/// H1 of `data_head_names` asks the new `SymbolAttributes::has_rigid_normal_forms` (an equation
/// head that is not plain) instead of the bare role, and the module doc says why: `doc`
/// 38e7dbfd → 43c66c62, `data_head_names` 382cbcd0 → 14d95c66. The data heads lose exactly the
/// plain `anywhere` heads, which were data only by reading their irreducible applications as
/// values apart from the others, so the data heads stay one-sided (fewer, never more).
/// `has_rigid_normal_forms` is pinned (beside `head_role` then; that entry is dropped, see the
/// last paragraph), so that the predicate cannot drift unseen behind the span that calls it. Since no instance-normal token is minted at a plain
/// head, the discharge (`irreducible_application_is_defined`) lost its route at a plain
/// `value-production` head; `kk:t491`'s row keeps the marker's defined claim without its free
/// one, so the discharge now reads, at an equation head, the new
/// `BackendDefinition::irreducible_on_every_instance` (`instance_normal.rs`): the same scan as
/// an equation-head token (the index admitted, instance-normal arguments, every candidate
/// equation excluded), answered also at a plain head and minting no token; `instance_normal`
/// still answers elsewhere, and the certificate as before. So `ground_defined` regains a `\top`
/// route at a plain `value-production` head, the one it had before plain heads stopped being
/// rigid and that `kk:t491` states; the scan's answer is still a function of the term and the
/// definition and holds in every model of the definition with the row's reading, and at a rigid
/// head it is the token's. `irreducible_application_is_defined` is re-pinned (75ecf13c →
/// 088a5481) and `irreducible_on_every_instance` is pinned; the rest is byte-identical.
///
/// Strict mode withholds `anywhere-production-value` (branch `krust-plain-t491-recorded`,
/// orchestrator ruling Q1 (b) of 2026-11-27): at a head whose definedness no written sentence
/// states (`owes_definedness`, the predicate `BackendDefinition::load_readings` reads), the
/// discharge's `true` is the reading `kk:t491-anywhere-production-value#is-value`, and
/// `irreducible_application_is_defined` now asks `open_point::rests_on_load_reading` for it as a
/// last conjunct. Outside every scope and in a withholding scope, where kink's judgements run
/// (`ground_defined` and `application_owes_nothing` under `reading_free`), and in a default-mode
/// run, it answers true as before, so kink's answers are unchanged; only a strict
/// run's scope can turn the answer to `false` (a stop; an Explore scope's need or gap did too, until
/// registry-cut stage 2 removed that mode), which is fewer defined,
/// never more. `irreducible_application_is_defined` is re-pinned (088a5481 → 95e3daee); the rest
/// is byte-identical.
///
/// Pins are no evidence (standing decision, owner, 2026-11-28: a digest of k-rust text is a
/// change trigger, never evidence, and is never bumped; when a pin moves, its meaning is
/// re-derived and the digest is replaced by a probe through krust of the behaviour kink relies
/// on). The `head_role` entry (41af9f4c) moved at kk:t493 (k-rust `aa96e98d04`, unique-output):
/// a declared function's `injective{}()` states exactly one value per application and licenses
/// no decomposition, so `HeadRole::Function` lost its `injective` field. Re-derived: what kink
/// reads of the role is whether a head is a free constructor (`free_constructor`, hence
/// `is_free_constructor`, and coverage's `may_follow`) and whether it is decomposed on its
/// declaration (`decomposes_freely`, before `BackendRelations`' unifier); both are probed by
/// [`a_function_declared_injective_is_no_constructor_head`], and the entry is dropped. The
/// `symbol_attributes` entry (53889b77) is dropped with it: it is probed by
/// `the_symbol_classes_kink_reads_are_decided_by_the_declaration` (row 4, branch
/// `kink-row4-pins`, reaching this branch through main), and this branch drops the entry to
/// match. The `has_rigid_normal_forms` entry (70f454fe) is dropped too: what kink relies on
/// of it, that a plain `anywhere` head is never rigid (kk:t490), so that the data heads lose
/// exactly those heads, is probed in `the_symbol_classes_kink_reads_are_decided_by_the_declaration`.
/// Every other entry is unchanged.
///
/// Re-pin for the functional-axiom rulings (a8, 2026-11-28; k-rust `f30c3e0c1d`, `f93a7abf73`,
/// `3beb0e2716`): a symbol whose one value rests on `functional{}()` alone states no one value in
/// its attributes (`exactly_one_value`, `at_most_one_value`), and each passage that concludes
/// one (`data_heads`, `data_head_names`, `ground_defined`, `ceil_term_node`, `apply_ceil_equation`,
/// `value_production_ceil_equations`, `ceil_theory_instance`, `irreducible_application_is_defined`,
/// `power_region`, `repeat_reading_stated`) asks the scope-aware accessor, which reads
/// kk:t397's `functional-axiom`: a default-mode scope, kink's runs' and its deciders'
/// (`execution::under_decided_readings`), takes the decided reading and records it, and outside
/// a scope the passage withholds. So what kink's data judgement concludes is concluded under the
/// decided readings its verdicts hold under, and is no stronger outside a scope; the declaration
/// classes are re-probed in `the_symbol_classes_kink_reads_are_decided_by_the_declaration`.
///
/// Converted (pins are no evidence, the standing decision above): the `power_region` entry
/// (086689d7) moved at kk:t405-hook-attribute D (branch `krust-int-at-hooked-sort`): the
/// region's literals are built at the operand's own sort (`domain_value(sort, "0")`, `"1"`,
/// `"-1"`) in place of `Term::int`, and where the comparison's result sort is the Booleans under
/// another name than `SortBool`, `E >= 0` is stated as the equation with that sort's `true` in
/// place of `Predicate::Term`. Re-derived: what kink relies on of `power_region` is its `stated`,
/// the condition `power_domain_in_every_reading` owes beside the deferred atom (`stated OR
/// Defined(term)`) where the walk meets a power at a negative exponent whose ceil equations are
/// k-rust's own: that it is what every reading gives, `E >= 0` (and `C` not 0 for `^%Int`) at the
/// integers of the operands' sort, so that it holds nowhere the power has no value, and that the
/// walk's answer there is not `\top`. At `SortInt` the literals are the `Term::int` ones and the
/// comparison's sort is `SortBool`, so the region is the one it was; at a sort hooked `INT.Int`
/// under another name the literals now stand at that sort (before, `\dv{SortInt{}}("0")` beside
/// a `SortN` exponent was a term of another sort). The new `None`s are reached at no sort
/// `power_point` admits: it requires every operand's sort to be the integers by its hook
/// (`has_domain`), and such a sort takes `0`, `1` and `-1` whether or not it carries
/// `hasDomainValues` (`validate_domain_value` keys on the hook), while `true` is asked only at a
/// sort `has_domain` gives the Booleans. Only `stated` is probed here: `open`, `picked` and the
/// unit-base literals are read on the symbolic routes (the predicate simplifier's `\ceil` and
/// `open_region`), which this judgement does not take. Both cases are probed by
/// [`a_power_off_its_domain_is_never_shown_to_exist`] through `ceil_term`, `ground_defined` and
/// `ground_defined_in_scope` under the decided readings, and the entry is dropped.
/// `power_domain_in_every_reading` and `length_bound` stay pinned; every other entry is
/// unchanged.
///
/// The re-pin for frontend readings (2026-11-30; k-rust `5a37d91563`, re-pinned by e1 in
/// `a586357c51`, re-derived here as the standing decision above directs): `excluded`
/// (`instance_normal`), `value_production_ceil_equations`, `ceil_theory_instance` and
/// `observation plain` each gain one guard for an axiom that lists a reading of its K text
/// (`RuleAttributes::frontend_readings`, kk:t440's `hookless-token-beyond-regex`), treated as an
/// axiom holding an open literal already is. Re-derived: each guard only removes a conclusion,
/// so no end becomes data that was not. `excluded` never excludes such an axiom, so it still
/// blocks instance-normality; `value_production_ceil_equations` answers `None` (opaque) and
/// `ceil_theory_instance` skips its instance, so the definedness obligation stays (in a
/// default-mode scope the two take the reading and record it instead); `observation plain`
/// keeps the axiom out of its catalogs, so `canonical_role_domains` and the selector forward
/// check decline and fields and inverses lose only positive facts. A definition with no such
/// axiom is judged as before. The four digests are change triggers, replaced, not evidence.
///
/// Re-pin for ONEVALUE (2026-12-01; k-rust branch `krust-one-value` `5ce35d24df`, a8's ruling: a
/// written F1 axiom gives one value per instance, kk:t296 and kk:t454 (3), kk:t397 asked lazily;
/// re-derived here as the standing decision above directs). What changed: the class table of
/// `exactly_one_value` moved into `exactly_one_value_stated(stated)`, where a partial function
/// answers `stated` (it answered `false`) and a total one `stated || !functional_axiom_alone`
/// (it answered `!functional_axiom_alone`); constructors and plain symbols answer as before. The
/// bare form passes `StatedSymbolFacts::one_value` (F1 written at every instance, which the
/// reader now also takes at a sort-parametric symbol applied at pairwise different sort
/// variables of the axiom), and the new `exactly_one_value_at(sort_arguments)` passes
/// `StatedSymbolFacts::one_value_at`, which also counts F1 written at an instance that gives
/// these sort arguments with some sort for each of the axiom's variables (`instance_of`,
/// one-sided: a sort variable of the application is a sort not known, covered only by a
/// variable of the axiom). `application_owes_nothing` (79de5eeb -> f55e3058) and
/// `ceil_term_node` (113be859 -> 2de73d3f) now ask `owes_definedness_at(sort_arguments)`, the
/// negation of that, in place of `owes_definedness()`; the rest of each body is byte-identical.
/// Re-derived: F1, `\exists V. V = f(X1, ..., Xn)`, is an axiom of the loaded definition, and an
/// axiom holds at every instance of its own sort variables, so in every model of the definition
/// each application of `f` at an instance the axiom covers has exactly one value, at any
/// arguments. The walk's new `\top` there is that sentence, true in every model, so
/// `ground_defined` stays one-sided; where no F1 covers the instance, every answer is the one it
/// was. Every change widens, each on a written sentence, and none narrows: (a) a `function`
/// without `total` whose F1 is written (kk:t296) is now a total function that owes nothing;
/// (b) a sort-parametric symbol with F1 at its axiom's own variables now has one value at every
/// instance, in the bare form too, so kink's plain withhold (`plain.rs`) and the bridge's
/// negated-position and partial-equality checks (`bridge.rs`) also admit it, on the same
/// sentence; (c) F1 at a narrower instance reaches only the instance form: the walk,
/// `application_owes_nothing`, and `ceil_free` and `Term::defined`, which ask the same
/// `owes_definedness_at` in lockstep. The bare form still answers no there, so the plain withhold
/// and the bridge refuse what they refused. Kink's data facts, definedness premises and terminal
/// values (`ground_defined`, kink-flow's `pattern.rs`) read the same walk, so each new decision
/// is one the definition states. Mutant consistency: the stated facts are read per loaded
/// definition. In a kink-compiled text an F1 is kompile's: `functional_axiom` for a production
/// whose claims are functional (k-rust `module_to_kore/axioms.rs`; a `total` or `functional`
/// function, and constructors such as `fresh`, the `premise.rs` union passage says), and the
/// subsort axiom, F1 of `inj` at each declared subsort pair (`subsort_axiom`, per subsort
/// production, not per rule). So a mutant that removes `total` or `functional` (kink-patch's claim
/// removal) loses its sentence, and the widening, on its own side; `inj` and constructors have one
/// value by their class whatever the sentences, so their F1s decide nothing. In a kompiled text
/// (a) does not arise, since kompile writes no F1 for a production without those claims. Read
/// from k-rust's text, not probed: (b) and (c) then decide nothing that the attributes did not
/// already decide, except a sort-parametric `functional` function whose one value rested on
/// kk:t397's `functional-axiom` and is now stated by its emitted F1 (the same answer on fewer
/// readings); no such symbol is in `listrow.k`, where only `inj` carries a newly read F1.
/// Finding names: the name digest (`data_term/names/digest.rs`) hashes a symbol's written
/// instance F1s under the tag `I` only where they add a fact (ONEVALUE-4, k-rust `a0bc9e1384`:
/// `SymbolAttributes::one_value_without_instance_sentences`), so `inj`'s subsort F1s, a
/// function+total symbol's and an every-instance F1 are left out and no name moves:
/// [`LISTROW_ROW`] is unchanged, and a mutant that adds or drops a subsort keeps every `inj`
/// finding's name. No other light test of this file or of `exclusion.rs`, nor any kink tier test
/// of `exclusion.rs`, moved on the merge head, and the class probe's earlier twelve rows answer as
/// before. Pins: the
/// `exactly_one_value` entry (0afe7409, now a delegation) is dropped, and so is the unmoved
/// `owes_definedness` (4c5f1ced, `!self.exactly_one_value()`), by one rule: a digest of a body
/// that only delegates protects nothing, and the answers of both delegations and of their
/// instance forms (`exactly_one_value_at`, `owes_definedness_at`) are probed, per class in
/// [`the_symbol_classes_kink_reads_are_decided_by_the_declaration`] (with the new
/// `clsPartialStated` row and its control `clsPartialFn`) and per instance, through
/// `application_owes_nothing` and `ground_defined`, in
/// [`a_written_one_value_sentence_gives_one_value_at_its_instances`]. Where the meaning lives is
/// pinned as a change trigger: `exactly_one_value_stated` (the class table), and
/// `StatedSymbolFacts::one_value_at` and term.rs `instance_of` (the instance match), where a wrong
/// `true` would be a wrong `\top`. Every other entry is unchanged.
/// Re-recorded 2026-12-04 at main e5dca19dca, judged by meaning: `ground_defined`'s window grew
/// by the reporting functions EXISTHIST added inside the same `impl` (`equation_gives_a_value`,
/// `equation_value_not_shown`, `ground_evaluation`), and by DEFERDEF's existence check
/// (`deferred_atoms_walked`, `literals_apart`: a deferred atom read as the `\ceil` it means, and a
/// disequality of two different ground literals discharged); `apply_ceil_equation` gives, at a hook whose
/// host domain row states its domain exactly (HOOKDOMAIN, `builtin::host_hook_domain`), that
/// condition in place of an opaque `\ceil`, the same definedness made exact; `ceil_theory_instance`
/// matches through `equation_instances_counting` (EXISTLEAST's spine counts); `selector_checked`
/// counts only the rows conditioned on the selector's own definedness (EXISTLEAST-2). The probes of
/// these answers in this file (the class probe, the instance probes) answer as before.
/// Re-recorded again 2026-12-04 at main 0aace56c07: `ground_defined`'s window by FNEQ (a function
/// equation of the text is an axiom to the existence walk, not withheld); `apply_ceil_equation` by
/// HOOKDOMAIN-2 item 4, which moves its exact-row branch into `exact_hook_domain` unchanged (the
/// simplifier reads a known `\ceil` at that row as the same condition); `selector_checked` by
/// CAPB1B (a row at the inverse's index conditioned on the selector's definedness that is not an
/// instance of the inverse declines the selector). The probes answer as before.
/// Then, over main 0403632c97: `ground_defined` again by TRACE8 (`equation_walk`, the same walk
/// reporting what it applied) and DEFERDEF-2 step 2 (the existence check no longer skips a non-library
/// set, since `ceil_term_node` now states its definedness: its element symbol's written one-value,
/// else hook-carries or one opaque `\ceil`), `ceil_term_node` by that same step, `products_of` and
/// `products_field` by CAPB23 (each field reads only the rows at its own instantiation; only
/// declines were removed). The probes answer as before.
/// Then `ground_defined` by FNEQ-2 (a8c970f25a): an owed obligation over a function application
/// splits over that function's equations where the split is exhaustive, each case owing what its
/// equation's right side owes. The probes answer as before.
/// Then by FNEQ-2B and 2D (dc4396ec6e, fc162e3128): a split with no `owise` is covered by hooked
/// guards or by one-deep constructor cases, resting on a written no-junk axiom where there is one
/// and on kk:t396 otherwise. The probes answer as before.
/// Then, over main a893bed552: `ceil_theory_instance` by CEILCLAIM-2/3/4 (a hooked ceil claim's
/// instance is admitted only where the hook's `HOST_HOOK_DOMAINS` row states its domain exactly),
/// `ground_defined` by HOOKLAW66, DEFERDEF-6..10 and SHORTCIRC (a discarded operand's ground map or
/// set decided by its row). The probes answer as before.
/// Then, over main 17961c358b: `ceil_theory_instance`, `apply_ceil_equation` and
/// `value_production_ceil_equations` by CEILCLAIM-5/6 (a claim instance's admission and the walk's
/// own kk:t397 ask are asked in the run's mode) and EXECGATE/EXECGATE-2 (hooked ceil claims applied
/// only where a host-domain row decides them; the pad rows of kk:t181); `ground_defined` and
/// `ceil_term_node` by DEFERDEF-11 (a cell Set or Map collection's element stated by its hook),
/// CLAIMREADERS and CEILIMPLIED (a carried `\ceil` implies its application subterms'); and
/// `repeat_reading_stated`, now `pub(crate)` (its anchor follows), read by DEFERDEF-11's deferred
/// path. Every one asks a reading only where a ruling (kk:t181, t397, t405) says the definition does
/// not decide; none answers `true` where it asked. The probes answer as before.
/// Then, over main 586f754726: `ground_defined` and `ceil_term_node` by EXECGATE-3 (a claim
/// instance at execution withheld rather than stopped; a withheld claim's record labelled),
/// COLLKIND-2/3 (Map, Set and List collections at sorts K's text does not hook ask hook-carries;
/// MAP.concat and SET.concat rows read at cell collection sorts), ISOLATE and ISOLATE-2 (a
/// discarded split attempt's claims dropped; an owed answer lists no claim instances) and FNEQ-D
/// (two lists of known length unified element by element, no reading). Each decides from a row or
/// a written sentence, or asks a reading the rulings name (kk:t207, t217, t405); none answers
/// `true` where it asked. The probes answer as before.
/// Then, over main 18ef68042f: `ground_defined`, `value_production_ceil_equations`,
/// `ceil_theory_instance` and `power_domain_in_every_reading`, by MAINFIX (a8 Q-M3: a
/// `simplification` ceil claim at an unhooked head is withheld and set aside before its literals
/// are read at every ceil site, kk:t217), CLAIMVAL (such a claim is used again where its head's
/// equations prove it, recording t710), POWERGROUND (a ground power states no region; the
/// evaluator answers it at its point) and HOOKROWS (stated domains for STRING.chr/ord/base2string
/// and BYTES.get/update/substr). Each decides from the written axioms, the host rows and the
/// claims it proves, and none answers `true` where it asked. The probes answer as before, the
/// power probe re-pinned to the ground power's own `\ceil` (`a_power_off_its_domain_is_never_shown_to_exist`).
/// Then, over main e74b80614a: `selector_checked`, by MAINFIX-5 (a8 Q-M5): a projection's domain
/// contract declines a withheld ceil claim, so a selector's definedness no longer rests on one;
/// it decides from the projection's own equations and the host rows. The probes answer as before.
/// Then, over main cf9db8eb49: `ceil_theory_instance`, by CONDAXTICKET-2 (`2c3776141a`): its
/// selection's inline closure (no `requires`, no unbound right-side variable, a predicate right
/// side) is replaced by `may_state_defined`, which now reads the same three clauses in the same
/// order through `ceil_equation_unread`. The same ceil equations are offered; no meaning moves.
/// Then, over main 13f45dfbbe: `ground_defined`, by ENSURESNC-2 (`26c3cfc682`), whose only change
/// in the pinned span (the `impl BackendDefinition` block from `ground_defined` on) is
/// `ground_total_refutations`, which kink does not call: its body moved into
/// `total_refutations_in_scope(term, false)`, run inside `reading_free` as before (now around the
/// fact collection rather than inside it, which reads no reading), and its filter still drops the
/// answer at any fact but a ground contradicted claim (a parameter reading, which the withholding
/// scope never takes, among them); the new `total_refutations_by_default` beside it is a default-mode
/// run's, which kink does not call either. `ground_defined`, `ground_defined_in_scope` and the walk
/// are byte-identical, so kink concludes the same; re-pinned.
/// Then, over main 9cb1479e4d: `ground_defined`, by AUDIT396 (`33b518aaa1`), whose change in the
/// pinned span is `sort_constructors`: a sort one of whose `constructor{}()` symbols has sort
/// variables (`q{S}(S) : E`, or a sort-variable result) now gives no constructor list, so
/// `constructors_cover` reads no cover by one case per constructor there, and an equation the
/// walk relied on that cover for stays owed. The change removes a route to `true` (the generator
/// set without `q` left `q{SortInt{}}(0)` uncovered, a wrong value) and adds none, so
/// `ground_defined` stays one-sided and kink concludes less, never more; re-pinned.
/// Then, over main 821a462039: `ground_defined`, by MEMGEN (`7405ace9f0`) and MEMGEN-2
/// (`28ee695aa0`), whose change in the pinned span is `sort_constructors` again: after a sort's
/// constructors it lists its overload members that carry neither `function{}()` nor a hook
/// (generators of t396's no junk), and a sort-parametric one makes it `None`. The list only
/// grows or becomes `None`, so a cover by one case per generator needs as many cases or more:
/// a route to `true` is removed where a member was uncovered, none is added, and kink concludes
/// less, never more. And `collect_finite_sort_constructors`, by NOJUNKFORM-2 (`65cc1b7ba8`): a
/// sort's finite constructor domain is now read from a no-junk listing in every spelling
/// (`rule::no_junk_listing`: with or without `constructor{}()` or a `\bottom` operand, one
/// alternative included), where only the attributed spelling with `\bottom` and two
/// alternatives was read. Each such listing is a written axiom of the definition, holding in
/// every model, and an `\or` with a diagonal or a fixed argument is still no listing and gives
/// no domain; so the domains kink's walk now reads more often are premises of the text, and a
/// conclusion resting on one is sound. Both re-pinned.
/// Then, over 5ea9f4b728: `ceil_term_walk`, which now runs in `StopPhase::Definedness` (a
/// diagnostic phase tag) and skips a node it has already walked (by `Term::node_address`).
/// `ceil_term_node`'s predicates and children are a function of the node, the definition and
/// the walk's `at_ceil_free` alone, so a repeated node adds only predicates its first visit
/// added, which `deduplicate` (first occurrence kept) removed anyway: the first visits keep their
/// order, and the walk's result is the same list. The path facts a repeated visit noted again
/// are equal to ones already stamped. kink concludes the same; re-pinned.
#[test]
fn the_data_judgement_kink_reads_is_pinned() {
    const DATA_TERM: &str = include_str!("../../../../../crates/k-rust-backend/src/data_term.rs");
    const INSTANCE_NORMAL: &str =
        include_str!("../../../../../crates/k-rust-backend/src/instance_normal.rs");
    const DEFINEDNESS: &str =
        include_str!("../../../../../crates/k-rust-backend/src/definedness.rs");
    const DEFINITION: &str = include_str!("../../../../../crates/k-rust-backend/src/definition.rs");
    const OBSERVATION: &str =
        include_str!("../../../../../crates/k-rust-backend/src/observation.rs");
    const PRODUCTS: &str =
        include_str!("../../../../../crates/k-rust-backend/src/observation/products.rs");
    const MAPS: &str = include_str!("../../../../../crates/k-rust-backend/src/observation/maps.rs");
    const LISTS: &str =
        include_str!("../../../../../crates/k-rust-backend/src/observation/lists.rs");
    const TERM: &str = include_str!("../../../../../crates/k-rust-backend/src/term.rs");
    let between = |source: &'static str, from: &str, to: &str| {
        let start = source.find(from).unwrap_or_else(|| panic!("no {from:?}"));
        let end = source[start..]
            .find(to)
            .unwrap_or_else(|| panic!("no {to:?}"))
            + start;
        &source[start..end]
    };
    let function = |name: &str| between(DATA_TERM, &format!("\nfn {name}("), "\n}\n");
    let method = |source, prefix: &str, name: &str| {
        between(source, &format!("\n    {prefix}fn {name}("), "\n    }\n")
    };
    let pinned = [
        (
            between(
                DATA_TERM,
                "//! # The class",
                "//! # Findings: genuine or undecided",
            ),
            "doc",
        ),
        (method(DATA_TERM, "pub ", "data_heads"), "data_heads"),
        (method(DATA_TERM, "", "data_head_names"), "data_head_names"),
        (
            function("canonical_overload_equation"),
            "canonical_overload_equation",
        ),
        (method(DATA_TERM, "", "is_data_walk"), "is_data_walk"),
        (method(DATA_TERM, "", "built_from_data"), "built_from_data"),
        (
            between(INSTANCE_NORMAL, "//! Instance normality", "\nmod token;"),
            "instance_normal_doc",
        ),
        (
            method(INSTANCE_NORMAL, "pub(crate) ", "instance_normal"),
            "instance_normal",
        ),
        (method(INSTANCE_NORMAL, "", "excluded"), "excluded"),
        (
            method(INSTANCE_NORMAL, "", "gives_subject_back"),
            "gives_subject_back",
        ),
        (
            between(INSTANCE_NORMAL, "\nfn holds_collection(", "\n}\n"),
            "holds_collection",
        ),
        (
            between(
                DEFINEDNESS,
                "impl BackendDefinition {\n    /// Whether the term `term` is shown to exist",
                "\n/// Whether the definedness walk ([`ceil_term`]) owes nothing",
            ),
            "ground_defined",
        ),
        (between(DEFINEDNESS, "\nfn only_top(", "\n}\n"), "only_top"),
        (
            between(DEFINEDNESS, "\npub fn application_owes_nothing(", "\n}\n"),
            "application_owes_nothing",
        ),
        (
            between(DEFINEDNESS, "\npub fn ceil_term(", "\n}\n"),
            "ceil_term",
        ),
        (
            between(DEFINEDNESS, "\nfn ceil_term_walk(", "\n}\n"),
            "ceil_term_walk",
        ),
        (
            between(DEFINEDNESS, "\nfn ceil_term_node<'a>(", "\n}\n"),
            "ceil_term_node",
        ),
        (
            between(DEFINEDNESS, "\npub(crate) fn apply_ceil_equation(", "\n}\n"),
            "apply_ceil_equation",
        ),
        (
            between(
                DEFINEDNESS,
                "\nfn value_production_ceil_equations(",
                "\n}\n",
            ),
            "value_production_ceil_equations",
        ),
        (
            between(DEFINEDNESS, "\nfn ceil_theory_condition(", "\n}\n"),
            "ceil_theory_condition",
        ),
        (
            between(DEFINEDNESS, "\nfn ceil_theory_instance(", "\n}\n"),
            "ceil_theory_instance",
        ),
        (
            method(
                DEFINITION,
                "pub(crate) ",
                "irreducible_application_is_defined",
            ),
            "irreducible_application_is_defined",
        ),
        (
            method(DEFINITION, "pub(crate) ", "is_value_production"),
            "is_value_production",
        ),
        (
            between(OBSERVATION, "\npub(crate) fn selector_domain(", "\n}\n"),
            "selector_domain",
        ),
        (method(OBSERVATION, "", "checked"), "selector_checked"),
        (
            between(MAPS, "\npub(crate) fn lookup_domain(", "\n}\n"),
            "map_lookup_domain",
        ),
        (
            between(PRODUCTS, "\npub(crate) fn field_domain(", "\n}\n"),
            "field_domain",
        ),
        (
            method(PRODUCTS, "pub(crate) ", "field_is_defined"),
            "field_is_defined",
        ),
        (method(PRODUCTS, "", "of"), "products_of"),
        (method(PRODUCTS, "", "field"), "products_field"),
        (
            between(LISTS, "\npub(crate) fn domain(", "\n}\n"),
            "list_domain",
        ),
        (
            method(DEFINITION, "pub(crate) ", "sole_constructor_heads"),
            "sole_constructor_heads",
        ),
        (
            method(DEFINITION, "", "complete"),
            "finite_constructor_domain_complete",
        ),
        (
            between(
                DEFINITION,
                "\n    fn of(definition: &'a BackendDefinition)",
                "\n    }\n",
            ),
            "fixed_root_symbols_of",
        ),
        (
            between(
                DEFINITION,
                "\nfn collect_finite_sort_constructors(",
                "\n}\n",
            ),
            "collect_finite_sort_constructors",
        ),
        (
            between(DEFINITION, "\npub(crate) fn constructor_head(", "\n}\n"),
            "constructor_head",
        ),
        (
            between(PRODUCTS, "\n    fn input_of<'a>(", "\n    }\n"),
            "field_input_of",
        ),
        (
            between(OBSERVATION, "\nfn plain(", "\n}\n"),
            "observation_plain",
        ),
        (
            between(OBSERVATION, "\nfn embedding_shape(", "\n}\n"),
            "embedding_shape",
        ),
        (
            method(OBSERVATION, "pub(crate) ", "project"),
            "selector_project",
        ),
        (
            between(
                DEFINEDNESS,
                "\npub(crate) fn power_domain_in_every_reading(",
                "\n}\n",
            ),
            "power_domain_in_every_reading",
        ),
        (
            between(LISTS, "\nfn length_bound(", "\n}\n"),
            "length_bound",
        ),
        (
            between(
                DEFINEDNESS,
                "\npub(crate) fn repeat_reading_stated(",
                "\n}\n",
            ),
            "repeat_reading_stated",
        ),
        (
            method(TERM, "", "exactly_one_value_stated"),
            "exactly_one_value_stated",
        ),
        (method(TERM, "pub ", "one_value_at"), "one_value_at"),
        (
            between(TERM, "\nfn instance_of(", "\n}\n"),
            "term_instance_of",
        ),
        (
            method(TERM, "pub ", "at_most_one_value"),
            "at_most_one_value",
        ),
        (method(TERM, "pub ", "is_computed"), "is_computed"),
        (
            method(TERM, "pub ", "is_total_function"),
            "is_total_function",
        ),
        (
            method(TERM, "pub ", "is_partial_function"),
            "is_partial_function",
        ),
        (method(TERM, "pub ", "is_constructed"), "is_constructed"),
        (method(TERM, "pub ", "is_plain"), "is_plain"),
    ]
    .map(|(text, name)| (name, kink_patch::sha256(text.as_bytes()).to_string()));
    assert_eq!(
        pinned,
        [
            (
                "doc",
                "43c66c62cd9cfaf429d733e60fdea46bd5654f1d419252cb2b6495be27ec14d7"
            ),
            (
                "data_heads",
                "6af6231c3322b4ff59779c61dc6cbc598ad1430f26d9e94e5cad0140c0fe77f7"
            ),
            (
                "data_head_names",
                "8087edca85065f90c243e6f0bf52fe2533fe407cf4938fa8da2e66661c26c08e"
            ),
            (
                "canonical_overload_equation",
                "faf42a39040681e158cf3f4f5d623040faa00fee5dc3ebd245ae4a31f4fe35eb"
            ),
            (
                "is_data_walk",
                "2c32c7ce5a5c35763062ea2bd2a0cc6a154af224430ea26c34983945ffd85862"
            ),
            (
                "built_from_data",
                "75c7ebf2fa6e73060c26f8344b59679f2c818572d9bc336b5a33330f45ef86f1"
            ),
            (
                "instance_normal_doc",
                "c42f9fd4e8466861e15eaa8623b575565049c2345acf6b1017ef9a9c2ff764f4"
            ),
            (
                "instance_normal",
                "b1a96645c05d2e8ba7f9b464e149867b37cfe18ae4c331cc721f1875a69cd2ce"
            ),
            // AGREE-PRUNE: `excluded` now calls `coverage::note_tie_matched` when
            // `gives_subject_back` excludes a self-returning equation or when `may_unify` /
            // `matching_refutes` notes a `PathFact` or answers an `open_point`, which only
            // records read-only telemetry into the active coverage sink and never changes
            // exclusion or data judgements: the pin is re-recorded.
            (
                "excluded",
                "4fdf5a43b3e4e544eebee376ca8248bbd54a0f431a6265f54e88b89804af8f18"
            ),
            (
                "gives_subject_back",
                "75af386728c30593264c08124f9974298e3ac4f64bf45682f525c12781ee30ec"
            ),
            (
                "holds_collection",
                "b07ac88df47aa8fb0ac64dbc394fc0fc5b66fa1705c1b8a25d076a214a465e8a"
            ),
            // AGREE-PRUNE: `ground_defined` (which spans `equation_cases_covered`),
            // `application_owes_nothing`, `ceil_term_walk`, `ceil_term_node`,
            // `apply_ceil_equation`, `value_production_ceil_equations`, and
            // `irreducible_application_is_defined` now call `Term::ceil_free()` (rather than
            // `.attributes().ceil_free()`), `Symbol::note_definedness_trusted()`, and
            // `coverage::note_tie_matched()`, which only record read-only telemetry into the
            // active coverage sink and never change any definedness or data judgement: the pins
            // are re-recorded.
            (
                "ground_defined",
                "0ec2432bd014f1de207a93fdf671adc17f4fab8377da439b8fc39ef1251d002d"
            ),
            (
                "only_top",
                "7acf84fe451a1e62b92093f730ec0e2a64cfd8d37019be51e85e0f7e34612a11"
            ),
            (
                "application_owes_nothing",
                "2ea17685a6cc120323f98d29959962ca1146c9183723a272ec61268351448e3b"
            ),
            (
                "ceil_term",
                "09a4f2bf5ddbc14b2bd0e4a7c1e34870913d6ddee30bbf637d4d392b740ab1f9"
            ),
            (
                "ceil_term_walk",
                "963f6331269a2a11ad9e32dd5d92c56631295eaf30d633eb29ce4f1e09a5d23b"
            ),
            // ACNOMODEL-2 (529a569e04): a Map or Set key pair not shown apart, one key applying an
            // unhooked symbol with an algebraic law, now stops the walk (DeferredOutcome::
            // algebraic_pair) where it stated the pair's disequality, which holds in no model of
            // the law (kk:t35, kk:t36; KCore c5162). A stop discharges nothing, so kink's walk
            // concludes less, never more: the pin is re-recorded.
            // GROUNDPERF (c7c7850c33): the span's only change is `KeyGroups::new` taking the sort
            // graph, so it can set apart the text-separated keys; no pair of two different such
            // keys is asked, because `elements_are_apart` separates them reading nothing in every
            // scope. Each skipped pair would have given exactly that, so the walk states the same
            // disequalities and stops at the same pairs: kink concludes the same; re-recorded.
            // Q36 (57aca72d9a): a ground rest-free map or set of `GROUPED_KEYS` keys or more takes
            // its key pairs from `pair_cache`, whose miss is the same `KeyGroups` loop and whose
            // hit, keyed by the definition's identity and the answer scope, asks the logged points
            // again and serves only on equal answers; a rest-free map's pairs were already all its
            // walk returned. The same disequalities and stops: kink concludes the same;
            // re-recorded.
            (
                "ceil_term_node",
                "03b1f8fd8d1966f189c3d536cfd2d1b8ae4fc716f04f9e4e7552ec0554c49626"
            ),
            (
                "apply_ceil_equation",
                "f90e67d50adbefe8b83c9af7b8967482e1930e2daf77d29c23c3880702f28d97"
            ),
            (
                "value_production_ceil_equations",
                "a923f8456c0a3746289aef727a7497f01151f89649cc11d31bf09f3c53e0bf50"
            ),
            (
                "ceil_theory_condition",
                "ebf90c0dcad6dcaafeb3dc360eb0c61e20fa1d3daffbde08aacf00ee19ac834d"
            ),
            (
                "ceil_theory_instance",
                "9c6cc73e077a5aad9a0f447ed0f993bdb6d868f026c845a14fb2012627b5ba9d"
            ),
            (
                "irreducible_application_is_defined",
                "486c80e162fcf7aee4bdceda65dd41abfd9b2a84a9917f5b10bbbbf5377ed772"
            ),
            (
                "is_value_production",
                "b35a7fdec3a4e3f90cf62576ee1d6bfb8c88caa34e4959a933a123cb9cc3eb0d"
            ),
            (
                "selector_domain",
                "2d64355a28e2020a6a2b3ece5928a3bf09da2fc2a5dda29a99e1941babedb3bb"
            ),
            // AGREE-PRUNE: `Selectors::checked` now also stores the three proving axiom ids
            // (`axiom_ids`) on `Selector` for read-only coverage telemetry; it changes no
            // selector, definedness, or data judgement: the pin is re-recorded.
            (
                "selector_checked",
                "a32b646c413a03bf4ad581aac96ab7b987c163a342a9c91a297bb02a75885ffc"
            ),
            (
                "map_lookup_domain",
                "97b2c11b6ccd85bfeb0be4c137fdbf26458cfa2468150e252902d220cc20b921"
            ),
            (
                "field_domain",
                "fd84dbb05b2014f541e23ef36a25be358481ae08abd85d00d4769ffe8f9d456b"
            ),
            (
                "field_is_defined",
                "e29266cc06b0ac4694a4cb1338d31c9adeaa8da6faaeab7d445dde620187a7f8"
            ),
            (
                "products_of",
                "75ca5bfbd5e0f14667acc68c0e78c0dcd7342b9c6dacb7967230c801ea06ba5a"
            ),
            (
                "products_field",
                "93ec70bd11d831a2d8f772fa38cf8fb31d958d16c4ce6462988767ce6dd19bca"
            ),
            (
                "list_domain",
                "f5fdd9d84c648314fb257d9441f1386b315463f774ad2fa815d84798b91a47ab"
            ),
            (
                "sole_constructor_heads",
                "df99e78fc10f1664d2d2aef8bf09b98d0fc2b1bb7381f1071eeb91ce51dc3b5d"
            ),
            (
                "finite_constructor_domain_complete",
                "16c005c08d73bfcba0d63526b993dd4923411e39ccc9bf4e23c0073502be6e4c"
            ),
            (
                "fixed_root_symbols_of",
                "906f6ca7104f9b7d1d511984cd84730fc73fb14788412d4b10e60897150982b6"
            ),
            (
                "collect_finite_sort_constructors",
                "9728386d3827903369ac72b35e1f87862b7cbcbf9d2106bd078659f0f9e5409b"
            ),
            (
                "constructor_head",
                "8bf727a4992d0d20e3221ae2d8e19a501f5dcb5f8b379f58a3b9b13b41e44e74"
            ),
            (
                "field_input_of",
                "f2028e7029d6cc0c461a01c0308aa8c1b9f667e9663448f5e80e277141b4a2f4"
            ),
            (
                "observation_plain",
                "e6e64b675b05ebbd8c784e31b6983ade41b72eaf31a9f34ded373491cdbeacd2"
            ),
            (
                "embedding_shape",
                "5ad18b840e7a3b74f7b17ffda4f2a2d54ef0380411f48bb98383276c853be64e"
            ),
            (
                "selector_project",
                "ad07776891cb165c9efae9b7db8225efe1ddf806812487d367010a39b5cca88a"
            ),
            (
                "power_domain_in_every_reading",
                "8be3cd04104b23a00d1795691cc7359058013691e53a6ff15f66791b1331cea8"
            ),
            (
                "length_bound",
                "5b6536339e77a24ca227ad728a6cd97ec349ea69dd9c6d3628c932611c14a8a9"
            ),
            (
                "repeat_reading_stated",
                "d29d8853e4b5637956efa5548e8d263c0388bd8e8ba080031e06a975fb68c203"
            ),
            (
                "exactly_one_value_stated",
                "889ef443864d073ce1c22d9ecf7b11fc67c176d36b9ee578040fa09bf104d803"
            ),
            (
                "one_value_at",
                "53ecd509854e6f9b9d925546f66bb2cca0f937ba5991b14b5312564b45f411b3"
            ),
            (
                "term_instance_of",
                "92783fc4e00dd02ae0e3b399193e98bc23312b941f76a360ebea731b2309e427"
            ),
            (
                "at_most_one_value",
                "8bab75aefa27d20d010bb184da84aeb72f9ef612ab945cabbe23ad7e24598094"
            ),
            (
                "is_computed",
                "fdcf6eeebb05689290597d902e990ac5404e082de9d94c2b63aabbedeb8383f0"
            ),
            (
                "is_total_function",
                "4aa4b6a66acf17e63fdee5db95134a09de3fa062f43c40beb4cff72be93c0421"
            ),
            (
                "is_partial_function",
                "ab9aab8f9c522e7b859253ea3aa18824466ef8828fa3b43dda5f31c8a0c9a8b8"
            ),
            (
                "is_constructed",
                "bfd376e3fd38aa469fde7d03475f4195e341e7ef0b4a652619096c62d6f0c747"
            ),
            (
                "is_plain",
                "c4254c372ee76589d048a1829f800341e9a27464f2951749e52be09d8eb5775e"
            ),
        ]
        .map(|(name, digest)| (name, digest.to_owned()))
    );
}

/// What kink reads of `head_role` (k-rust-backend `SymbolAttributes::head_role`), probed on
/// hand-written declarations. kink-native reads the role in three places: `free_constructor`
/// (and so the public `feasibility::is_free_constructor`), coverage's `may_follow`, which
/// separates two applications only at free heads, and `decomposes_freely`, which admits a pair
/// to `BackendRelations`' unifier only where every head that is decomposed on its declaration is
/// a free constructor; the data judgement reads it through `built_from_data`.
///
/// At a `function` written without `anywhere{}()` no registry row reaches a declared
/// `injective{}()` (kk:t493's scope, ruling a8, 2026-11-28; kk:t801 is undecided), and krust
/// reads nothing from it, so it licenses no decomposition: `f(X) = f(Y)` does not give `X = Y`,
/// and `f(z)` and `f(s(z))` may be one value. (Where kk:t493's row reaches the attribute,
/// `relate` concludes nothing through it either: [`relate_concludes_nothing_through_the_injectivity_reading`].)
/// A `constructor`
/// declaration is what states K's free term algebra: its applications are equal exactly at
/// equal arguments, and apart from those of every other constructor.
///
/// So a `function` with `injective`, total (`total` or `functional`) or partial, is
/// `HeadRole::Function`, no free constructor, and `relate` leaves both of its pairs undecided
/// (the unifier keeps its equation as a constraint); a `constructor` with `functional` and
/// `injective`, of the same signature and over the same arguments, is `FreeConstructor`, free,
/// and its pairs are decomposed: `c(X)` against `c(Y)` is equal exactly if `X = Y`, and
/// `c(z)` against `c(s(z))` is a clash. The control rules out the other routes to
/// `Indeterminate` (the sorts, the variables, the stack), and `f(X)` against itself is `Equal`
/// for every head, which `relate` answers only after admitting both sides, so each head's
/// applications reach the unifier and the difference is the head's.
#[test]
fn a_function_declared_injective_is_no_constructor_head() {
    use k_rust_backend::smt::NoSolver;
    use k_rust_backend::term::HeadRole;
    use kink_native::feasibility::{BackendRelations, TestInitialState, is_free_constructor};
    use kink_pattern::{
        ExecutionStop, PathInput, PathStop, RelationDecider, RelationDecision, TermRelation,
    };
    const FIXTURE: &str = r"[]
        module MAIN
            sort SortNat{} []
            sort SortState{} []
            symbol Lblz{}() : SortNat{} [constructor{}(), functional{}()]
            symbol Lbls{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
            symbol Lblpair{}(SortNat{}, SortNat{}) : SortState{} [constructor{}(), functional{}(), injective{}()]
            symbol Lblcons{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
            symbol Lbltotal{}(SortNat{}) : SortNat{} [function{}(), total{}(), injective{}()]
            symbol Lblfunctional{}(SortNat{}) : SortNat{} [function{}(), functional{}(), injective{}()]
            symbol Lblpartial{}(SortNat{}) : SortNat{} [function{}(), injective{}()]
        endmodule []";
    let definition =
        BackendDefinition::internalize(&parse_definition(FIXTURE).unwrap(), "MAIN").unwrap();
    let nat = |name: &str| support::var(name, "SortNat");
    let z = || support::app("Lblz", vec![]);
    let s = |value| support::app("Lbls", vec![value]);
    let state = support::app("Lblpair", vec![nat("X"), nat("Y")]);
    let relations =
        BackendRelations::shared(&definition, &NoSolver, TestInitialState::of_test(&state));
    let path = PathInput {
        test_id: "t".into(),
        path_ordinal: 0,
        path_key: None,
        complete: false,
        stop: PathStop::Terminal,
        execution_stop: ExecutionStop::DepthLimit,
        execution_terminal: None,
        events: Vec::new(),
        path_predicate: k_rust::kore::ast::Pattern::Top {
            sort: k_rust::kompile::initial_configuration::kore_sort("SortState"),
        },
        equivalences: Vec::new(),
        inequalities: Vec::new(),
    };
    let relate = |name: &str| {
        let head = |argument| support::app(name, vec![argument]);
        [
            relations.relate(&path, &[], &head(nat("X")), &head(nat("X"))),
            relations.relate(&path, &[], &head(nat("X")), &head(nat("Y"))),
            relations.relate(&path, &[], &head(z()), &head(s(z()))),
        ]
    };
    for name in ["Lbltotal", "Lblfunctional", "Lblpartial"] {
        let attributes = &definition
            .symbols()
            .get(name)
            .unwrap_or_else(|| panic!("{name} is declared"))
            .attributes;
        assert!(
            matches!(attributes.head_role(), HeadRole::Function { .. }),
            "{name}: {:?}",
            attributes.head_role()
        );
        assert!(!attributes.is_constructed(), "{name}");
        // `functional{}()` alone states no one value (k-rust `f30c3e0c1d`): only `Lbltotal`'s
        // declaration does.
        assert_eq!(
            attributes.is_partial_function(),
            name != "Lbltotal",
            "{name}: partial"
        );
        assert!(!is_free_constructor(&definition, name), "{name}");
        assert_eq!(
            relate(name),
            [
                RelationDecision::Equal,
                RelationDecision::Indeterminate,
                RelationDecision::Indeterminate,
            ],
            "{name}: admitted, but no decomposition and no clash on `injective`"
        );
    }
    let constructor = &definition.symbols().get("Lblcons").unwrap().attributes;
    assert_eq!(constructor.head_role(), HeadRole::FreeConstructor);
    assert!(is_free_constructor(&definition, "Lblcons"));
    assert_eq!(
        relate("Lblcons"),
        [
            RelationDecision::Equal,
            RelationDecision::EqualIf(vec![TermRelation {
                left: nat("X"),
                right: nat("Y"),
            }]),
            RelationDecision::Unequal,
        ],
        "a free constructor is decomposed on its declaration"
    );
}

/// `BackendRelations` concludes nothing through kk:t493's `injectivity-unless-equated` (ruling
/// a8, 2026-11-29: relate records the reading where it decomposes, or does not decompose).
///
/// `Lblinj` is in the row's scope (a function written with `anywhere{}()`), heads no equation and
/// is total, so k-rust's unifier decomposes `inj(s̄) = inj(t̄)` into `s̄ = t̄` and asks the reading
/// (`unification.rs`, `injective_decomposition`); `decomposes_freely` admits the head, which it
/// leaves to k-rust as it leaves every function head. kink decides a relation with the baseline's
/// definition between terms of two definitions, and whether an equation heads a symbol is a fact
/// of one definition: a mutant can head `inj` with an equation, and observation admission compares
/// only free-constructor status (kink-campaign `observation_refusal`). The reading is also no
/// leaf's, so a verdict resting on it would hold under a reading it does not list (kink
/// `trust.md`, "What every verdict holds under"). So a decision whose work took the reading is
/// the one taking no reading: `inj(X)` against `inj(Y)` adds no `X = Y`, and `inj(z)` against
/// `inj(s(z))` is no clash (`Indeterminate`; `feasible`: `Unknown`); but a clash beside an
/// injective pair, `pair(inj(X), z)` against `pair(inj(Y), s(z))`, is still `Unequal`
/// (`Unsat`), in either argument order, as it was before krust read the attribute.
///
/// The control: on the same definition a free constructor's pairs still decide (`Lblcons`), so
/// the withholding is the step's, not the definition's (its load records no reading of the row).
#[test]
fn relate_concludes_nothing_through_the_injectivity_reading() {
    use k_rust_backend::smt::NoSolver;
    use kink_native::feasibility::{BackendRelations, TestInitialState};
    use kink_pattern::{
        ExecutionStop, Feasibility, PathInput, PathStop, RelationDecider, RelationDecision,
        TermRelation,
    };
    const FIXTURE: &str = r"[]
        module MAIN
            sort SortNat{} []
            sort SortState{} []
            symbol Lblz{}() : SortNat{} [constructor{}(), functional{}()]
            symbol Lbls{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
            symbol Lblpair{}(SortNat{}, SortNat{}) : SortState{} [constructor{}(), functional{}(), injective{}()]
            symbol Lblcons{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
            symbol Lblinj{}(SortNat{}) : SortNat{} [function{}(), total{}(), anywhere{}(), injective{}()]
        endmodule []";
    let definition =
        BackendDefinition::internalize(&parse_definition(FIXTURE).unwrap(), "MAIN").unwrap();
    assert!(
        definition.load_readings().is_empty(),
        "{:?}",
        definition.load_readings()
    );
    let nat = |name: &str| support::var(name, "SortNat");
    let z = || support::app("Lblz", vec![]);
    let s = |value| support::app("Lbls", vec![value]);
    let state = support::app("Lblpair", vec![nat("X"), nat("Y")]);
    let relations =
        BackendRelations::shared(&definition, &NoSolver, TestInitialState::of_test(&state));
    let path = PathInput {
        test_id: "t".into(),
        path_ordinal: 0,
        path_key: None,
        complete: false,
        stop: PathStop::Terminal,
        execution_stop: ExecutionStop::DepthLimit,
        execution_terminal: None,
        events: Vec::new(),
        path_predicate: k_rust::kore::ast::Pattern::Top {
            sort: k_rust::kompile::initial_configuration::kore_sort("SortState"),
        },
        equivalences: Vec::new(),
        inequalities: Vec::new(),
    };
    let relate = |name: &str| {
        let head = |argument| support::app(name, vec![argument]);
        [
            relations.relate(&path, &[], &head(nat("X")), &head(nat("X"))),
            relations.relate(&path, &[], &head(nat("X")), &head(nat("Y"))),
            relations.relate(&path, &[], &head(z()), &head(s(z()))),
        ]
    };
    let assume = |name: &str| {
        let head = |argument| support::app(name, vec![argument]);
        relations.feasible(
            &path,
            &[TermRelation {
                left: head(z()),
                right: head(s(z())),
            }],
        )
    };
    assert_eq!(
        relate("Lblinj"),
        [
            RelationDecision::Equal,
            RelationDecision::Indeterminate,
            RelationDecision::Indeterminate,
        ],
        "no decomposition and no clash through the injectivity reading"
    );
    assert_eq!(assume("Lblinj"), Feasibility::Unknown);
    // A pair whose clash needs no injectivity, beside an injective pair the unifier meets first.
    let inj = |argument| support::app("Lblinj", vec![argument]);
    let pair = |left, right| support::app("Lblpair", vec![left, right]);
    let mixed = [
        relations.relate(
            &path,
            &[],
            &pair(inj(nat("X")), z()),
            &pair(inj(nat("Y")), s(z())),
        ),
        relations.relate(
            &path,
            &[],
            &pair(z(), inj(nat("X"))),
            &pair(s(z()), inj(nat("Y"))),
        ),
    ];
    let mixed_feasible = relations.feasible(
        &path,
        &[TermRelation {
            left: pair(inj(nat("X")), z()),
            right: pair(inj(nat("Y")), s(z())),
        }],
    );
    // The decision is the one taking no reading, so the clash is proved in either order.
    assert_eq!(
        mixed,
        [RelationDecision::Unequal, RelationDecision::Unequal]
    );
    assert_eq!(mixed_feasible, Feasibility::Unsat);
    assert_eq!(
        relate("Lblcons"),
        [
            RelationDecision::Equal,
            RelationDecision::EqualIf(vec![TermRelation {
                left: nat("X"),
                right: nat("Y"),
            }]),
            RelationDecision::Unequal,
        ],
        "the control: a free constructor still decides"
    );
    assert_eq!(assume("Lblcons"), Feasibility::Unsat);
}

/// What kink's data judgement reads of a symbol's declaration (k-rust-backend
/// `symbol_attributes`, read by `application_owes_nothing`, `ceil_term_node`, `data_head_names`,
/// `built_from_data`, `power_region` and `selector_checked` through the accessors and
/// `head_role`), probed on one hand-written declaration of each class: the typed classes
/// (constructor; `function` with `total`; `functional`; `function` alone), the KPLAIN classes A to
/// E of [`the_data_judgement_kink_reads_is_pinned`] (A `total` alone, B `anywhere` alone, C
/// `anywhere` with `total`, D no attribute or `injective` alone, all plain; E `total` with
/// `macro`, partial), and F1's widening (a written `\exists V. V = f(X)` gives a plain symbol
/// exactly one value, and nothing else). The soundness kink's walks rest on is in these answers:
/// a symbol owes no definedness only where a declaration or a written sentence states exactly
/// one value, and a plain symbol is never read as free.
///
/// ONEVALUE (k-rust `krust-one-value` `5ce35d24df`; kk:t296, a8's ruling): F1 gives exactly one
/// value whatever the attributes, so `function` alone with a written F1 (`clsPartialStated`) is
/// read as a total function and owes no definedness, as `clsBareStated` and
/// `clsAnywhereStated` do; the sentence is in the theory, so that holds in every model of the
/// definition. Its control is `clsPartialFn`, the same declaration without the sentence, which
/// still owes. The instances of a sort-parametric symbol are probed in
/// [`a_written_one_value_sentence_gives_one_value_at_its_instances`].
#[test]
fn the_symbol_classes_kink_reads_are_decided_by_the_declaration() {
    use k_rust_backend::term::HeadRole;
    fn fixture() -> &'static str {
        kink_patch::repo::repo_text(
            "crates/k-rust-backend/tests/fixtures/overloaded-list-owise.kore",
        )
    }
    let (head, tail) = fixture().rsplit_once("endmodule").expect("one module");
    let source = format!(
        r#"{head}
    symbol clsCtor{{}}(SortVal{{}}) : SortVal{{}} [constructor{{}}()]
    symbol clsTotalFn{{}}(SortVal{{}}) : SortVal{{}} [function{{}}(), total{{}}()]
    symbol clsFunctional{{}}(SortVal{{}}) : SortVal{{}} [functional{{}}()]
    symbol clsPartialFn{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]
    symbol clsTotalAlone{{}}(SortVal{{}}) : SortVal{{}} [total{{}}()]
    symbol clsAnywhere{{}}(SortVal{{}}) : SortVal{{}} [anywhere{{}}()]
    symbol clsAnywhereStated{{}}(SortVal{{}}) : SortVal{{}} [anywhere{{}}()]
    symbol clsAnywhereTotal{{}}(SortVal{{}}) : SortVal{{}} [anywhere{{}}(), total{{}}()]
    symbol clsBare{{}}(SortVal{{}}) : SortVal{{}} []
    symbol clsInjective{{}}(SortVal{{}}) : SortVal{{}} [injective{{}}()]
    symbol clsBareStated{{}}(SortVal{{}}) : SortVal{{}} []
    symbol clsMacroTotal{{}}(SortVal{{}}) : SortVal{{}} [macro{{}}(), total{{}}()]
    symbol clsPartialStated{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]
    axiom{{R}} \exists{{R}}(V:SortVal{{}}, \equals{{SortVal{{}}, R}}(V:SortVal{{}}, clsAnywhereStated{{}}(X:SortVal{{}}))) []
    axiom{{R}} \exists{{R}}(V:SortVal{{}}, \equals{{SortVal{{}}, R}}(V:SortVal{{}}, clsBareStated{{}}(X:SortVal{{}}))) []
    axiom{{R}} \exists{{R}}(V:SortVal{{}}, \equals{{SortVal{{}}, R}}(V:SortVal{{}}, clsPartialStated{{}}(X:SortVal{{}}))) []
endmodule{tail}"#
    );
    let definition = BackendDefinition::internalize(
        &parse_definition(&source).unwrap(),
        "OVERLOADED-LIST-OWISE",
    )
    .unwrap();
    let function = HeadRole::Function {
        declared: true,
        refutable_arguments: true,
    };
    // (constructed, computed, exactly one value, at most one value, total function, partial
    // function, plain, head role)
    let expected = [
        (
            "clsCtor",
            (true, false, true, true, false, false, false),
            HeadRole::FreeConstructor,
        ),
        (
            "clsTotalFn",
            (false, true, true, true, true, false, false),
            function,
        ),
        // functional-axiom rulings (k-rust `f30c3e0c1d`): `functional{}()` alone states no
        // value count, so the attributes give a partial function; its one value is kk:t397's
        // `functional-axiom`, which a step asks through the scope-aware accessor.
        (
            "clsFunctional",
            (false, true, false, false, false, true, false),
            HeadRole::Uninterpreted,
        ),
        (
            "clsPartialFn",
            (false, true, false, true, false, true, false),
            function,
        ),
        (
            "clsTotalAlone",
            (false, false, false, false, false, false, true),
            HeadRole::Plain,
        ),
        (
            "clsAnywhere",
            (false, true, false, false, false, true, true),
            HeadRole::EquationHead,
        ),
        (
            "clsAnywhereStated",
            (false, true, true, true, true, false, true),
            HeadRole::EquationHead,
        ),
        (
            "clsAnywhereTotal",
            (false, true, false, false, false, true, true),
            HeadRole::EquationHead,
        ),
        (
            "clsBare",
            (false, false, false, false, false, false, true),
            HeadRole::Plain,
        ),
        (
            "clsInjective",
            (false, false, false, false, false, false, true),
            HeadRole::Plain,
        ),
        (
            "clsBareStated",
            (false, false, true, true, false, false, true),
            HeadRole::Plain,
        ),
        (
            "clsMacroTotal",
            (false, true, false, true, false, true, false),
            HeadRole::Residual,
        ),
        // ONEVALUE (kk:t296): `clsPartialFn` with its F1 written, total by the sentence.
        (
            "clsPartialStated",
            (false, true, true, true, true, false, false),
            function,
        ),
    ];
    for (name, properties, role) in expected {
        let attributes = &definition
            .symbols()
            .get(name)
            .unwrap_or_else(|| panic!("{name} is declared"))
            .attributes;
        assert_eq!(
            (
                attributes.is_constructed(),
                attributes.is_computed(),
                attributes.exactly_one_value(),
                attributes.at_most_one_value(),
                attributes.is_total_function(),
                attributes.is_partial_function(),
                attributes.is_plain(),
            ),
            properties,
            "{name}"
        );
        assert_eq!(
            attributes.owes_definedness(),
            !properties.2,
            "{name}: owes definedness"
        );
        assert_eq!(attributes.head_role(), role, "{name}: head role");
        // Rigid normal forms (two irreducible applications are different values) only at an
        // equation head that is not plain: none of these classes is one. A plain head with
        // `anywhere` (B, C and its stated F1 widening) is an equation head, yet `anywhere{}()`
        // adds no sentence (kk:t490), so nothing states its normal forms apart, and the data
        // heads must not read them as values.
        assert!(
            !attributes.has_rigid_normal_forms(),
            "{name}: rigid normal forms"
        );
    }
}

/// What kink reads of a written F1 sentence at the instances of a sort-parametric symbol
/// (k-rust ONEVALUE, `krust-one-value` `5ce35d24df`; kk:t454 (3), a8's ruling): an axiom holds at
/// every instance of its own sort variables, so F1 written at `f{S}` with `S` the axiom's
/// variable states one value at every instance of `f`, and F1 written at `f{SortVal{}}` states
/// it at that instance and nothing at another. kink reads this on two surfaces:
///
/// - the walk kink's data judgement runs (`ground_defined`, through `ceil_term_node`) and the
///   node check `application_owes_nothing`, which ask the instance form
///   (`owes_definedness_at`, `exactly_one_value_at`, `StatedSymbolFacts::one_value_at` and its
///   one-sided `instance_of`): an application at a stated instance owes nothing of its own, at
///   any other it owes what it owed;
/// - the bare form `exactly_one_value`, read by kink's plain withhold (`plain.rs`) and the
///   bridge's negated-position and partial-equality checks (`bridge.rs`): it answers for every
///   instance at once, so an F1 at one instance does not reach it, and every-instance F1 does.
///
/// A wrong `true` here would be a wrong `\top` in the walk, so each answer is probed with its
/// control: `clsParNone`, the same declaration with no sentence, owes at every instance, and a
/// sort variable of the application (a sort not known) is covered only by the axiom's variable.
#[test]
fn a_written_one_value_sentence_gives_one_value_at_its_instances() {
    use k_rust_backend::definedness::application_owes_nothing;
    use k_rust_backend::term::{Sort, Term};
    fn fixture() -> &'static str {
        kink_patch::repo::repo_text(
            "crates/k-rust-backend/tests/fixtures/overloaded-list-owise.kore",
        )
    }
    let (head, tail) = fixture().rsplit_once("endmodule").expect("one module");
    let source = format!(
        r#"{head}
    sort SortOther{{}} []
    symbol clsVal{{}}() : SortVal{{}} [constructor{{}}()]
    symbol clsOther{{}}() : SortOther{{}} [constructor{{}}()]
    symbol clsParAt{{S}}(S) : S [function{{}}()]
    symbol clsParEvery{{S}}(S) : S [function{{}}()]
    symbol clsParNone{{S}}(S) : S [function{{}}()]
    axiom{{R}} \exists{{R}}(V:SortVal{{}}, \equals{{SortVal{{}}, R}}(V:SortVal{{}}, clsParAt{{SortVal{{}}}}(X:SortVal{{}}))) []
    axiom{{R, S}} \exists{{R}}(V:S, \equals{{S, R}}(V:S, clsParEvery{{S}}(X:S))) []
endmodule{tail}"#
    );
    let definition = BackendDefinition::internalize(
        &parse_definition(&source).unwrap(),
        "OVERLOADED-LIST-OWISE",
    )
    .unwrap();
    let symbol = |name: &str| {
        definition
            .symbols()
            .get(name)
            .unwrap_or_else(|| panic!("{name} is declared"))
            .clone()
    };
    let (val, other) = (Sort::simple("SortVal"), Sort::simple("SortOther"));
    let constant = |name: &str| Term::application(symbol(name), Vec::new(), Vec::new());
    // (bare form; at SortVal, SortOther, a sort variable; the node and the walk at SortVal, then
    // at SortOther)
    let expected = [
        (
            "clsParAt",
            (false, [true, false, false], [true, true], [false, false]),
        ),
        (
            "clsParEvery",
            (true, [true, true, true], [true, true], [true, true]),
        ),
        (
            "clsParNone",
            (false, [false, false, false], [false, false], [false, false]),
        ),
    ];
    for (name, properties) in expected {
        let head = symbol(name);
        let attributes = &head.attributes;
        let at = |sort: Sort| {
            Term::application(
                head.clone(),
                vec![sort],
                vec![constant(if sort == val { "clsVal" } else { "clsOther" })],
            )
        };
        let judged = |term: Term| {
            [
                application_owes_nothing(&definition, &term),
                definition.ground_defined(&term),
            ]
        };
        assert_eq!(
            (
                attributes.exactly_one_value(),
                [val, other, Sort::variable("Q")]
                    .map(|sort| attributes.exactly_one_value_at(&[sort])),
                judged(at(val)),
                judged(at(other)),
            ),
            properties,
            "{name}"
        );
        assert_eq!(
            attributes.owes_definedness(),
            !properties.0,
            "{name}: owes definedness"
        );
    }
}

/// What kink reads of a ground `^Int` or `^%Int` at a negative literal exponent through k-rust's
/// definedness walk (`step_events`' `configuration_exists`, `ground_defined_in_scope` under the
/// decided readings, and the one-sided `ground_defined`): such a power is off the domain every
/// reading of int-pow-negative (int-powmod-negative) gives, so it must never be shown to exist.
///
/// Since POWERGROUND (a8 FNEQ-D2 ruling (d)) a ground power states no region: the walk owes the
/// power's own `\ceil`, which the evaluator answers at its point, as it does any ground term of
/// an open region, rather than `power_region`'s `stated OR Defined(term)`. Until then the probe
/// pinned that disjunction, `stated` being the region a symbolic power still states (`E >= 0`,
/// and `C` not 0 for `^%Int`); that route is now reached only by symbolic powers, which k-rust's
/// own tests cover. What kink relies on is unchanged: neither answer is `true`, in no scope and
/// in the decided readings' (`execution::under_decided_readings`, the scope of kink's runs).
///
/// On `guardeddiv.k` (kink-compiled, `imports INT`, so the ceil equations are the embedded
/// `domains.md` ones): `2 ^Int -1`, `2 ^%Int -1 5` and `2 ^%Int -1 0`. The controls, at a
/// nonnegative literal exponent, are at no open point (`builtin::power_point`): `2 ^%Int 3 0` is
/// not shown to exist, and `2 ^Int 3` and `2 ^%Int 3 5` are, so the walk does give these heads a
/// `\top` and the negative answers are not vacuous. A negative answer is compared as kink reads
/// it, a scope that answers nothing being `false` (`configuration_exists`'s `unwrap_or(false)`).
///
/// The same probe at `SortN`, a sort hooked `INT.Int` under another name (kk:t405-hook-attribute
/// D), beside a Boolean sort under its own name (`SortBool`) and under another (`SortB`), with
/// `domains.md`'s ceil equation for `powN` written out: `2 ^Int -1` there is not shown to exist
/// either.
#[test]
fn a_power_off_its_domain_is_never_shown_to_exist() {
    use std::sync::Arc;

    use k_rust_backend::definedness::ceil_term;
    use k_rust_backend::evaluation::{EvaluationMode, with_evaluation};
    use k_rust_backend::rule::Predicate;
    use k_rust_backend::term::{Symbol, Term};
    use kink_native::execution::under_decided_readings;

    fn hooked(definition: &BackendDefinition, hook: &str) -> Arc<Symbol> {
        definition
            .symbols()
            .values()
            .find(|symbol| {
                symbol.sort_variables.is_empty() && symbol.attributes.hook.as_deref() == Some(hook)
            })
            .unwrap_or_else(|| panic!("{hook} is declared"))
            .clone()
    }
    // The walk's obligations, as `ground_defined` takes them (proof mode, no scope open), and
    // the two answers kink reads (a scope that answers nothing is `false`, as kink reads it).
    let obligations = |definition: &BackendDefinition, term: &Term| {
        with_evaluation(EvaluationMode::Proof, || ceil_term(definition, term))
            .unwrap_or_else(|_| panic!("{term:?}: no deferred outcome"))
    };
    let answers = |definition: &BackendDefinition, term: &Term| {
        (
            definition.ground_defined(term),
            under_decided_readings(definition, || definition.ground_defined_in_scope(term))
                .unwrap_or(false),
        )
    };

    let compiled = NativeValidator::bind(support::load("guardeddiv.k"), CompileOptions::default())
        .compile_baseline()
        .unwrap();
    let definition = loaded_definition(&compiled).unwrap();
    let (pow, powmod) = (
        hooked(&definition, "INT.pow"),
        hooked(&definition, "INT.powmod"),
    );
    let int = Term::int;
    let power = |base: i64, exponent: i64| {
        Term::application(pow.clone(), Vec::new(), vec![int(base), int(exponent)])
    };
    let power_mod = |base: i64, exponent: i64, modulus: i64| {
        Term::application(
            powmod.clone(),
            Vec::new(),
            vec![int(base), int(exponent), int(modulus)],
        )
    };
    for term in [power(2, -1), power_mod(2, -1, 5), power_mod(2, -1, 0)] {
        assert_eq!(
            obligations(&definition, &term),
            [Predicate::Ceil(term.clone())],
            "{term:?}: a ground power states no region; it owes its own definedness"
        );
        assert_eq!(answers(&definition, &term), (false, false), "{term:?}");
    }
    assert_eq!(answers(&definition, &power_mod(2, 3, 0)), (false, false));
    for term in [power(2, 3), power_mod(2, 3, 5)] {
        assert_eq!(answers(&definition, &term), (true, true), "{term:?}");
    }

    for boolean in ["SortBool", "SortB"] {
        let source = format!(
            r#"[]
module MAIN
  hooked-sort SortN{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort {boolean}{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  hooked-symbol powN{{}}(SortN{{}}, SortN{{}}) : SortN{{}} [function{{}}(), hook{{}}("INT.pow")]
  hooked-symbol geN{{}}(SortN{{}}, SortN{{}}) : {boolean}{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.ge"), smt-hook{{}}(">=")]
  hooked-symbol eqN{{}}(SortN{{}}, SortN{{}}) : {boolean}{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
  hooked-symbol orB{{}}({boolean}{{}}, {boolean}{{}}) : {boolean}{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.or")]
  axiom{{R}} \implies{{R}}(\top{{R}}(), \equals{{R, R}}(
      \ceil{{SortN{{}}, R}}(powN{{}}(I1:SortN{{}}, I2:SortN{{}})),
      \equals{{{boolean}{{}}, R}}(
        orB{{}}(geN{{}}(I2:SortN{{}}, \dv{{SortN{{}}}}("0")),
          orB{{}}(eqN{{}}(I1:SortN{{}}, \dv{{SortN{{}}}}("1")),
            eqN{{}}(I1:SortN{{}}, \dv{{SortN{{}}}}("-1")))),
        \dv{{{boolean}{{}}}}("true"))
  )) [simplification{{}}(), org'Stop'kframework'Stop'attributes'Stop'Source{{}}("Source(krust-builtin://domains.md)"), org'Stop'kframework'Stop'attributes'Stop'Location{{}}("Location(3082,3,3082,155)")]
endmodule []
"#
        );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let pow = hooked(&definition, "INT.pow");
        let n = |value: &str| {
            definition
                .domain_value(pow.result_sort, value)
                .expect("an integer at SortN")
        };
        let term = Term::application(pow.clone(), Vec::new(), vec![n("2"), n("-1")]);
        assert_eq!(
            obligations(&definition, &term),
            [Predicate::Ceil(term.clone())],
            "{boolean}: a ground power at SortN states no region"
        );
        assert_eq!(answers(&definition, &term), (false, false), "{boolean}");
    }
}

fn listrow_facts(names: &[String]) -> DataFacts {
    let compiled = NativeValidator::bind(
        support::load_path(&support::dir().join("kbf/listrow.k"), "LISTROW"),
        CompileOptions::default(),
    )
    .compile_baseline()
    .unwrap();
    DataFacts::of(&loaded_definition(&compiled).unwrap(), names)
}

/// Review S1: an `IndexedAt` row is read by the consistency gate for every set of heads, the
/// empty one included, so a comparison of the findings outside no head misses it; when the gate
/// read no head, every finding is compared. Review N4: the row's name is pinned (k-rust-fuzz's
/// `tests/kink_names.rs` pins it too) and, being decided, refused.
#[test]
fn every_finding_is_compared_when_the_gate_read_no_head() {
    on_a_big_stack(|| {
        let listrow = listrow_facts(&[]);
        let clean = counter_facts();
        let [row] = listrow.unnamed().try_into().unwrap();
        assert_eq!(row.name.as_deref(), Some(LISTROW_ROW));
        assert_eq!(row.verdict, FindingVerdict::Decided);
        assert_eq!(data_ends(&listrow), DataEnds::None);
        let none = BTreeSet::new();
        assert!(!listrow.differs_outside(&clean, Some(&none)));
        assert!(listrow.differs(&clean));
        assert!(clean.differs(&listrow));
        assert!(!listrow.differs(&listrow_facts(&[])));
        let named = listrow_facts(&[LISTROW_ROW.to_owned()]);
        let [refusal] = named.refused_names().try_into().unwrap();
        assert_eq!(refusal.reason, "decided", "{refusal:?}");
        assert!(refusal.detail.contains("decided finding"), "{refusal:?}");
        // An unlabelled sentence's refusal suggests a label.
        assert!(refusal.detail.contains("give it a label"), "{refusal:?}");
        assert!(listrow.incomplete().is_none() && clean.incomplete().is_none());
    });
}

/// Review N4: a side prefix is k-rust-fuzz's; kink says so when it refuses one.
#[test]
fn a_side_prefixed_name_is_refused_as_such() {
    on_a_big_stack(|| {
        let strict = flow_facts("r4-empty", "R4", &[]);
        let name = strict.unnamed()[0].name.clone().expect("named");
        let facts = flow_facts("r4-empty", "R4", &[format!("baseline:{name}")]);
        let [refusal] = facts.refused_names().try_into().unwrap();
        assert_eq!(refusal.reason, "no-finding", "{refusal:?}");
        assert!(
            refusal.detail.contains("without a side prefix"),
            "{refusal:?}"
        );
    });
}

/// A compiled fixture of this directory, loaded as kink runs it, with its context freezers.
fn freezers_of(
    name: &str,
) -> (
    std::sync::Arc<BackendDefinition>,
    kink_native::data::Freezers,
) {
    let compiled = NativeValidator::bind(support::load(name), CompileOptions::default())
        .compile_baseline()
        .unwrap();
    let definition = loaded_definition(&compiled).unwrap();
    let freezers =
        kink_native::data::Freezers::of(&compiled.artifacts().execution_definition, &definition);
    (definition, freezers)
}

/// KORE patterns for the freezer tests.
mod kore {
    use k_rust::kore::ast::{Pattern, Sort, Symbol};

    pub fn sort(name: &str) -> Sort {
        Sort::Application {
            name: name.to_owned(),
            arguments: Vec::new(),
        }
    }

    pub fn app(name: &str, arguments: Vec<Pattern>) -> Pattern {
        Pattern::Application {
            symbol: Symbol {
                name: name.to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments,
        }
    }

    pub fn int(value: &str) -> Pattern {
        Pattern::DomainValue {
            sort: sort("SortInt"),
            value: value.into(),
        }
    }

    pub fn inj(from: &str, to: &str, argument: Pattern) -> Pattern {
        Pattern::Application {
            symbol: Symbol {
                name: "inj".to_owned(),
                sort_parameters: vec![sort(from), sort(to)],
            },
            arguments: vec![argument],
        }
    }

    /// The one-item K sequence of `item`.
    pub fn k(item: Pattern) -> Pattern {
        app("kseq", vec![item, app("dotk", Vec::new())])
    }
}

/// PJ-35 (U35b): the context freezers of a compiled definition ([`Freezers`]) are the `KItem`
/// productions k-rust's `resolve_contexts` generates, one per evaluation context, found by their
/// origin record: strictness.k's twelve strict positions (`+`, `-`, `*`, `/` and `pair` two each,
/// `&` and `~` one each) give twelve, and none of its written productions is one. Judging an end
/// of that definition under another one (strictunary.k, which has no context of their hints but
/// `~`'s, the same context on both sides), an application of one of its freezers is read as a free constructor
/// of `KItem` once the decider reads its freezers ([`FreezerReadings::between`],
/// [`ObservationDecider::reading_freezers`]); without them it is a symbol the definition does not
/// declare. Its argument is judged as a term of `K` under the judging definition: an injected
/// `Int` and an application of strictunary.k's constructor `neg` pass, an application of INT's
/// function `_+Int_`, which strictunary.k declares, does not. A written symbol the other
/// definition does not declare (`plus`) is never read so.
#[test]
fn a_freezer_only_the_other_definition_declares_is_a_free_constructor_of_kitem() {
    use kink_native::data::{FreezerReading, FreezerReadings};
    use kink_native::feasibility::TestInitialState;
    use kink_native::step_events::{LocalTest, ObservationDecider};
    use kore::{app, inj, int, k};
    on_a_big_stack(|| {
        let (strictness, freezers) = freezers_of("strictness.k");
        let names = freezers.names().collect::<Vec<_>>();
        assert_eq!(names.len(), 12, "{names:?}");
        assert!(
            names
                .iter()
                .all(|name| name.starts_with("Lbl'Hash'freezer")),
            "{names:?}"
        );
        assert!(strictness.symbols().get("Lblplus").is_some());
        let (unary, unary_freezers) = freezers_of("strictunary.k");
        assert_eq!(unary_freezers.names().count(), 1);
        // `~` (`neg`) is strict in both definitions, so its freezer is the same context on both
        // sides and is judged as strictunary.k declares it; the other eleven are foreign.
        let readings = FreezerReadings::between(&unary_freezers, &freezers);
        assert_eq!(readings.iter().count(), 11);
        assert!(
            readings
                .iter()
                .all(|(_, reading)| matches!(reading, FreezerReading::Foreign(_)))
        );

        let one = k(inj("SortInt", "SortKItem", int("1")));
        let freezer = readings
            .iter()
            .find_map(|(name, reading)| {
                matches!(reading, FreezerReading::Foreign(sorts) if sorts.len() == 1)
                    .then_some(name)
            })
            .expect("a foreign freezer of one argument");
        let frozen = |argument: k_rust::kore::ast::Pattern| k(app(freezer, vec![argument]));
        let solver = k_rust_backend::smt::NoSolver;
        let decider = || ObservationDecider::new(&unary, &solver, TestInitialState::of_test(&one));
        let held = frozen(one.clone());
        assert_eq!(decider().terminal_value(&held), None);
        assert_eq!(
            decider().first_non_value(&held).map(|failure| failure.test),
            Some(LocalTest::DeclaredSymbol)
        );
        let reading = || decider().reading_freezers(&readings);
        assert_eq!(reading().terminal_value(&held), Some(held.clone()));
        assert!(reading().definition_independent(&held));
        // Its argument is judged as a term of `K` under the judging definition.
        let unary_neg = unary
            .symbols()
            .keys()
            .find(|name| name.as_ref() == "Lblneg")
            .expect("strictunary.k declares neg")
            .to_string();
        let constructed = frozen(k(inj(
            "SortExp",
            "SortKItem",
            app(&unary_neg, vec![inj("SortInt", "SortExp", int("2"))]),
        )));
        assert_eq!(
            reading().terminal_value(&constructed),
            Some(constructed.clone())
        );
        let plus_int = "Lbl'UndsPlus'Int'Unds'";
        assert!(
            unary.symbols().get(plus_int).is_some(),
            "strictunary.k declares _+Int_"
        );
        let function = frozen(k(inj(
            "SortInt",
            "SortKItem",
            app(plus_int, vec![int("1"), int("1")]),
        )));
        assert_eq!(reading().terminal_value(&function), None);
        assert_eq!(
            reading()
                .first_non_value(&function)
                .map(|failure| failure.test),
            Some(LocalTest::FreeConstructor)
        );
        // A written symbol of the other definition is no freezer.
        let written = app("Lblplus", vec![one.clone(), one.clone()]);
        assert_eq!(reading().terminal_value(&written), None);
    });
}

/// PJ-35 (U35b review): a freezer name is read across a pair only where it denotes the same
/// context on both sides. In freezershared.k the written `context HOLE + _` is the only context
/// of `+`'s first operand; its mutant freezersharedm.k makes `+` `strict`, which adds a second
/// context of that head and hole position, and k-rust numbers the two by content. Every freezer
/// of that hint, on either side, is refused: an end holding one is not data under the other
/// definition ([`LocalTest::CanonicalFreezer`]), so it can kill nothing. The freezers of the
/// unchanged hints (`+`'s second operand, `-`) are judged as either definition declares them.
/// In freezerarity.k and its mutant freezeraritym.k the name `#freezerfoo0_` is the strict first
/// position's freezer of one argument on one side and `context foo(HOLE, 1)`'s freezer of none
/// on the other: refused both ways.
#[test]
fn a_freezer_name_that_denotes_another_context_on_the_other_side_is_refused() {
    use kink_native::data::{FreezerReading, FreezerReadings};
    use kink_native::feasibility::TestInitialState;
    use kink_native::step_events::{LocalTest, ObservationDecider};
    use kore::{app, inj, int, k};
    on_a_big_stack(|| {
        let (shared, shared_freezers) = freezers_of("freezershared.k");
        let (_, mutant_freezers) = freezers_of("freezersharedm.k");
        let of_hint = |freezers: &kink_native::data::Freezers, hint: &str| {
            freezers
                .names()
                .filter(|name| name.contains(hint))
                .map(str::to_owned)
                .collect::<Vec<_>>()
        };
        assert_eq!(of_hint(&shared_freezers, "plus0").len(), 1);
        assert_eq!(of_hint(&mutant_freezers, "plus0").len(), 2);
        for (judging, ends) in [
            (&shared_freezers, &mutant_freezers),
            (&mutant_freezers, &shared_freezers),
        ] {
            let readings = FreezerReadings::between(judging, ends);
            for name in of_hint(ends, "plus0") {
                assert_eq!(
                    readings.reading(&name),
                    Some(&FreezerReading::Refused),
                    "{name}"
                );
            }
            for name in of_hint(ends, "plus1")
                .into_iter()
                .chain(of_hint(ends, "minus"))
            {
                assert_eq!(readings.reading(&name), None, "{name}");
            }
        }
        // The mutant's numbered freezer, held in an end, is not data under freezershared.k.
        let readings = FreezerReadings::between(&shared_freezers, &mutant_freezers);
        let one = k(inj("SortInt", "SortKItem", int("1")));
        let solver = k_rust_backend::smt::NoSolver;
        for name in of_hint(&mutant_freezers, "plus0") {
            let held = k(app(&name, vec![one.clone()]));
            let decider =
                ObservationDecider::new(&shared, &solver, TestInitialState::of_test(&one))
                    .reading_freezers(&readings);
            assert_eq!(decider.terminal_value(&held), None, "{name}");
            assert_eq!(
                decider.first_non_value(&held).map(|failure| failure.test),
                Some(LocalTest::CanonicalFreezer),
                "{name}"
            );
        }

        let (arity, arity_freezers) = freezers_of("freezerarity.k");
        let (_, arity_mutant_freezers) = freezers_of("freezeraritym.k");
        let foo = of_hint(&arity_freezers, "foo0");
        assert_eq!(foo, of_hint(&arity_mutant_freezers, "foo0"));
        let [foo] = foo.try_into().expect("one freezer of foo's first position");
        for (judging, ends) in [
            (&arity_freezers, &arity_mutant_freezers),
            (&arity_mutant_freezers, &arity_freezers),
        ] {
            let readings = FreezerReadings::between(judging, ends);
            assert_eq!(readings.reading(&foo), Some(&FreezerReading::Refused));
        }
        // The mutant's end `#freezerfoo0_()` is not data under freezerarity.k, which declares the
        // name with one argument: refused, and by arity even on the bindings' path.
        let readings = FreezerReadings::between(&arity_freezers, &arity_mutant_freezers);
        let held = k(app(&foo, Vec::new()));
        let decider = || ObservationDecider::new(&arity, &solver, TestInitialState::of_test(&one));
        assert!(
            !decider()
                .reading_freezers(&readings)
                .definition_independent(&held)
        );
        assert_eq!(
            decider()
                .reading_freezers(&readings)
                .first_non_value(&held)
                .map(|failure| failure.test),
            Some(LocalTest::CanonicalFreezer)
        );
        assert!(!decider().definition_independent(&held));
        assert_eq!(
            decider().first_dependent(&held).map(|failure| failure.test),
            Some(LocalTest::Arity)
        );
    });
}
