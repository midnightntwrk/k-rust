//! The readings of the catalogue's frontend-only points, told apart by the K frontend krs pins
//! (FRONTCOV, k-rust-a8, graph v104; corrected 2026-11-28).
//!
//! `kk:t430-literal-two-prec`, `kk:t431-literal-keyword-and-token`,
//! `kk:t433-literal-own-prec-before-regex`, `kk:t434-literal-equal-prec-regex` and
//! `kk:t435-literal-rule-view` ask how a literal token production ranks against another literal or
//! against a regular expression; `kk:t112-prio-owise-written-rejected`, settled, rules that the text
//! whose rule writes `owise` and `priority` beside another rule is a definition, kompile's rejection
//! of it being the evidence mutant `t112-not-a-definition-evidence`. kompile rejects every text
//! of these entries, so they have no KORE and kore.k cannot speak to them. Each test here loads the
//! entry's committed text (`include_str!`), runs krs's frontend (the pinned `k-rust` loader,
//! program parser, rule parser and compiler) on the inputs where the readings differ, and compares
//! what it does with what the reading predicts. `krs/semantics/kore/FRONTEND-TESTS.toml` maps each
//! reading id to its test, and [`the_index_names_exactly_the_tests_here`] checks the map against
//! this file.
//!
//! A reading predicts, for the inputs of its point, the outcomes a consumer that takes it may give:
//! a set of outcome vectors, one for a reading that fixes every outcome, several for one that leaves
//! a choice open. A reading whose open choice is one of several behaviours, each fixing every
//! outcome, is a family ([`Family`], FRONTCOV-4, k-rust-a8 2026-11-28): its hypotheses are its
//! members, `<reading>[<member>]`, one vector each ([`family`]). A reading whose vectors are
//! exactly a member's is that member, one hypothesis ([`is_the_member`]): the relation gives no
//! status of its own, and the hypotheses are compared with the reading left out, since the member
//! has no outcome of its own against it; the member's control is the reading's. A hypothesis is
//! told apart where one of its vectors is
//! no other hypothesis's: a parser whose outcomes are that vector implements it and no other. Such a
//! vector is a distinguishing control, and showing it exists covers nothing: a hypothesis is covered
//! only where `KCore`'s registry decides it and a test asserts that krs computes its outcome on the
//! control.
//!
//! Each test asserts the state of `KCore`'s registry (`kcore/open-points.toml`) at its point
//! ([`registry_is_as_stated`]): no row, or the one decided row the point states, and it fails
//! once that state changes, until it is rewritten to assert what the change calls for. Every
//! literal point here is decided (rel51): `kk:t430-literal-two-prec` by the row
//! `literal-two-token-productions` at per-production, `kk:t431-literal-keyword-and-token` by
//! `literal-keyword-and-token-production` at per-production-token (the member
//! `per-production-arbitrary[token]`), `kk:t433-literal-own-prec-before-regex` by
//! `literal-own-prec-below-regex`, `kk:t434-literal-equal-prec-regex` by
//! `literal-equal-prec-regex` (the member `prec-order[kw]`) and `kk:t435-literal-rule-view` by
//! `literal-own-prec-in-rule-view`, the last three at literal-first. Where a program is the input,
//! krs's program parser lexes `abc` by the decided reading and records the row's reading on each
//! answer that rests on it (`ParsedProgram::readings`, `ProgramParseError::readings`), and the
//! tests assert both: that krs computes the decided reading's outcome on the control, which covers
//! the decided reading's hypothesis, and that the answers name the reading they rest on
//! ([`decided_reading_is_computed`]). Where a reading is a family's member the outcome vector alone
//! could not say so, since the two admit the same one; the record names the reading. A rule view's
//! load (t435) records none, so there the outcome alone is asserted. Every test asserts what krs
//! does now, exactly, its record included.

//!
//! A point is observed through a [`Subject`]: the part of krs's frontend its readings are about,
//! run at the point's inputs. [`Parse`] is the program parser, the rule view's load or the
//! compile; [`ClaimBuilder`] is krust's kprove route, which writes a specification's claims and
//! internalizes them for the prover (`kk:t230-claim-reading`, whose points the registry decides
//! and DEFAULTS-EXEMPT.toml classes frontend); [`StartBuilder`] is k-rust's start builder, which
//! writes the start of a run of a kompiled text (`kk:t439-kompiled-start`, at a text kompile
//! accepts, the start being kore.k's input). The harness's checks (the registry's state, krs's
//! outcomes and records, the hypotheses' own vectors) only compare outcomes; a subject alone
//! builds them, and a subject's mutants are variants of what it runs, each giving one other
//! hypothesis, which a control runs to show its input tells that hypothesis apart from krs's
//! ([`distinguishing_control`]).

use k_rust::{
    builtin::embedded,
    definition::{CheckMode, ResolvedDefinition},
    inner::{ParseError, ProgramParser, RuleError},
    k_rust_backend::{
        claim::{ReachabilityClaim, ReachabilityMode},
        definition::BackendDefinition,
        open_point::ParameterReading,
        rule::RuleAttributes,
        term::{Term as BackendTerm, TermKind, Variable as BackendVariable},
    },
    kast::{Sort, identifier::encode_label, names::InternalLabel},
    kompile::{
        CompilationBackend, CompileOptions, ProgramStart, compile_loaded_definition,
        compile_loaded_definition_for_proof, program_start,
    },
    kore::{
        ast::{
            Definition as KoreDefinition, Pattern, Sentence as KoreSentence, Sort as KoreSort,
            Variable, VariableKind,
        },
        parser::parse_definition,
        validity::pattern_from_text,
        walk::for_each_post_order,
    },
    outer::{LoadError, LoadOptions, LoadedDefinition, ResolvedSource, load_with_options},
};

/// What a consumer does at one input of a point. Each subject gives the outcomes of its own
/// kind; the harness compares them and builds none.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outcome {
    /// The input parses; for a text, the text compiles to a definition.
    Parses,
    /// The input does not parse: a parse error, a token lexed as another sort than the one its
    /// place needs; for a text, the frontend refuses it.
    NoParse,
    /// The consumer refuses the input naming the point's entry, as one whose parse the text does
    /// not state: the `rest` reading's outcome where the other readings part. A lexer gives it by
    /// stopping at the token `abc`, citing the entry ([`halts_at_abc`]); krs gives it at no point
    /// here, every point being decided.
    Halt,
    /// The claim the prover reads is an all-path claim ([`ClaimBuilder`]).
    AllPath,
    /// The claim the prover reads is a one-path claim.
    OnePath,
    /// The claim's right side holds the generated counter as a variable its right side binds by
    /// an existential, one the left side does not hold: the counter ends with any value.
    CounterAny,
    /// The claim's right side holds the generated counter as the left side's free variable: the
    /// counter ends as it starts.
    CounterUnchanged,
    /// The start the builder writes is initializer-value's start of kk:t439-kompiled-start
    /// [ruling.kore] (5): the counter is the one the written initGeneratedCounterCell equation
    /// states ([`StartBuilder`]).
    InitializerValueStart,
    /// The start is counter-unstated's of (5): the counter cell a variable under the start's
    /// existential.
    CounterUnstatedStart,
}

use Outcome::{
    AllPath, CounterAny, CounterUnchanged, CounterUnstatedStart, Halt, InitializerValueStart,
    NoParse, OnePath, Parses,
};

/// The inputs a point is observed at, in its entry's text.
#[derive(Clone, Copy)]
enum Inputs {
    /// Programs at the program sort `Pgm`, parsed by the main module's program parser.
    Programs(&'static [&'static str]),
    /// The text's rules, which the loader parses in the rule view: one outcome, the load's.
    Rules,
    /// The text itself, compiled by krs's frontend: one outcome, `Parses` where it compiles,
    /// `NoParse` where the frontend refuses it. `control` is a text of the same module that the
    /// frontend must compile, so that a refusal is not a harness that cannot load the module.
    Definition { control: &'static str },
}

/// A frontend point of the catalogue: its entry, text, subject, readings and what krs does.
struct Point {
    /// The entry's full id, which a halt cites and a registry row names.
    entry: &'static str,
    /// The point's name where the entry has several (a registry row's `point`, the `/<point>` of
    /// its reading ids), `None` where it has one.
    #[expect(
        clippy::struct_field_names,
        reason = "A registry row's `point` column, named as the registry names it."
    )]
    point: Option<&'static str>,
    /// The entry's committed K text.
    text: &'static str,
    file: &'static str,
    module: &'static str,
    /// What krs runs at the point's inputs.
    subject: &'static dyn Subject,
    /// Each reading's name and its admissible outcome vectors, one outcome per input, as the
    /// entry's `[[reading]]` answers state.
    readings: &'static [(&'static str, &'static [&'static [Outcome]])],
    /// The readings that are families, with their members.
    families: &'static [Family],
    /// Each reading that is a family's member, as `(reading, family, member)`: one hypothesis.
    identified: &'static [(&'static str, &'static str, &'static str)],
    /// The registry row the point states `KCore`'s registry has, `(name, default)`, decided; `None`
    /// where the registry has no row for the entry.
    decided: Option<(&'static str, &'static str)>,
    /// krs's outcomes now, one per input.
    krust: &'static [Outcome],
    /// The readings of registry rows krs records at each input now, as `(parameter, reading)`,
    /// one list per input: a program parse's record on its answer, success or failure; a load or
    /// a compile records none.
    recorded: &'static [&'static [Recorded]],
    /// Whether krs's frontend now compiles the text to a definition (load and compile).
    krust_compiles: bool,
}

impl Point {
    /// The prefix of the point's reading ids: `kk:<entry>` or `kk:<entry>/<point>`.
    fn id(&self) -> String {
        match self.point {
            Some(point) => format!("{}/{point}", self.entry),
            None => self.entry.to_owned(),
        }
    }
}

/// Which variant of a subject runs: krs's frontend as it is, or a mutant of it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Variant {
    Krs,
    /// The variant of what the subject runs that gives this hypothesis of the point (a reading,
    /// or a family's member `<reading>[<member>]`) where krs gives its own: one of
    /// [`Subject::mutants`].
    Mutant(&'static str),
}

/// The part of krs's frontend a point is observed through. Every kind of subject stands behind
/// this one interface, and the harness reaches a point only through it.
trait Subject: Sync {
    /// How many inputs the subject observes the point at: one outcome each.
    fn inputs(&self) -> usize;
    /// Whether an answer of the subject carries the readings of registry rows it rests on, so
    /// that where the registry decides the point some input records the decided reading.
    fn records(&self) -> bool;
    /// The hypotheses of the point a mutant of the subject gives, one mutant each.
    fn mutants(&self) -> &'static [&'static str];
    /// The variant's outcome at each input, in the order of [`Point::readings`]' vectors, each
    /// with the readings of registry rows it records there.
    fn observe(&self, point: &Point, variant: Variant) -> Vec<(Outcome, Vec<Recorded>)>;
    /// Whether the point's input is its entry's K text ([`Point::text`]), which krs's frontend
    /// may compile ([`Point::krust_compiles`]); a start builder reads a kompiled KORE text instead.
    fn reads_k_text(&self) -> bool {
        true
    }
}

/// krs's frontend parsers: the program parser at `Inputs::Programs`, the loader's rule view at
/// `Inputs::Rules`, the compile at `Inputs::Definition`. It has no mutant.
struct Parse {
    inputs: Inputs,
    /// A program the frontend must parse whatever the readings, so that a halt is not a grammar
    /// that failed to build, or `None` where every program of the text writes the token.
    control: Option<&'static str>,
}

impl Subject for Parse {
    fn inputs(&self) -> usize {
        match self.inputs {
            Inputs::Programs(programs) => programs.len(),
            Inputs::Rules | Inputs::Definition { .. } => 1,
        }
    }

    fn records(&self) -> bool {
        matches!(self.inputs, Inputs::Programs(_))
    }

    fn mutants(&self) -> &'static [&'static str] {
        &[]
    }

    fn observe(&self, point: &Point, variant: Variant) -> Vec<(Outcome, Vec<Recorded>)> {
        assert_eq!(
            variant,
            Variant::Krs,
            "{}: the parsers have no mutant",
            point.entry
        );
        parse_outcomes(point, self)
    }
}

/// What of a claim [`ClaimBuilder`] observes.
#[derive(Clone, Copy)]
enum ClaimAspect {
    /// The modality the prover reads ([`AllPath`], [`OnePath`]).
    Modality,
    /// What the right side states of the generated counter ([`CounterAny`], [`CounterUnchanged`]).
    Counter,
}

/// krust's kprove route: the point's text loaded with its module as the specification and
/// `definition_module` as the definition module, compiled for proof with kprove's options (an
/// unmarked claim defaulted to all-path, as `krust kprove` compiles; main.rs's
/// `compile_proof_source`), and internalized for the prover. Each input is one of the
/// specification's claims, by label; the outcome is what the prover reads of it, and the record
/// the readings the claim lists (`ReachabilityClaim::frontend_readings`). A mutant is the route
/// with its claim writing changed to give the mutant's hypothesis at the observed claims, applied
/// to the KORE the route writes, before the internalization the outcome is read from.
struct ClaimBuilder {
    definition_module: &'static str,
    claims: &'static [&'static str],
    aspect: ClaimAspect,
}

impl Subject for ClaimBuilder {
    fn inputs(&self) -> usize {
        self.claims.len()
    }

    fn records(&self) -> bool {
        true
    }

    fn mutants(&self) -> &'static [&'static str] {
        match self.aspect {
            ClaimAspect::Modality => &["claim-one-path"],
            ClaimAspect::Counter => &["counter-unchanged"],
        }
    }

    fn observe(&self, point: &Point, variant: Variant) -> Vec<(Outcome, Vec<Recorded>)> {
        let mut definition = self.proof_definition(point);
        let labels = self
            .claims
            .iter()
            .map(|claim| format!("{}.{claim}", point.module))
            .collect::<Vec<_>>();
        if let Variant::Mutant(mutant) = variant {
            assert!(
                self.mutants().contains(&mutant),
                "{}: no mutant gives {mutant}",
                point.id()
            );
            for label in &labels {
                let claim = claim_pattern(&mut definition, point.module, label);
                match self.aspect {
                    ClaimAspect::Modality => one_path(claim),
                    ClaimAspect::Counter => counter_unchanged(claim),
                }
            }
        }
        let backend = BackendDefinition::internalize(&definition, point.module)
            .unwrap_or_else(|error| panic!("{}: the claims internalize: {error}", point.id()));
        labels
            .iter()
            .map(|label| {
                let claims = backend
                    .reachability_claims()
                    .iter()
                    .filter(|claim| claim.attributes.label.as_deref() == Some(label.as_str()))
                    .collect::<Vec<_>>();
                let [claim] = claims.as_slice() else {
                    panic!(
                        "{}: {} reachability claims labelled {label}",
                        point.id(),
                        claims.len()
                    );
                };
                let outcome = match self.aspect {
                    ClaimAspect::Modality => match claim.mode {
                        ReachabilityMode::AllPath => AllPath,
                        ReachabilityMode::OnePath => OnePath,
                    },
                    ClaimAspect::Counter => counter_end(claim),
                };
                // A mutant's record is discarded (`distinguishing_control` reads its outcomes
                // alone), so the one-path mutant's leftover `kRustClaimReadings`
                // (claim-all-path) is left as the route wrote it.
                (outcome, recorded(&claim.frontend_readings))
            })
            .collect()
    }
}

impl ClaimBuilder {
    /// The definition the route writes for the point's specification.
    fn proof_definition(&self, point: &Point) -> KoreDefinition {
        let loaded = load(point, point.file, point.text, Some(self.definition_module))
            .unwrap_or_else(|error| panic!("{}: the specification loads: {error}", point.id()));
        compile_loaded_definition_for_proof(
            &loaded,
            CompileOptions {
                backend: CompilationBackend::Rust,
                default_claims_to_all_path: true,
                check_mode: CheckMode::Proof {
                    definition_module: self.definition_module.to_owned(),
                },
                ..CompileOptions::default()
            },
        )
        .unwrap_or_else(|error| {
            panic!(
                "{}: the specification compiles for proof: {}: {}",
                point.id(),
                error.stage,
                error.message
            )
        })
        .definition
    }
}

/// The pattern of the one claim sentence of `module` labelled `label`.
fn claim_pattern<'a>(
    definition: &'a mut KoreDefinition,
    module: &str,
    label: &str,
) -> &'a mut Pattern {
    let module = definition
        .modules
        .iter_mut()
        .find(|candidate| candidate.name == module)
        .unwrap_or_else(|| panic!("the definition has no module {module}"));
    let mut claims = module
        .sentences
        .iter_mut()
        .filter_map(|sentence| match sentence {
            KoreSentence::Claim {
                pattern,
                attributes,
                ..
            } => RuleAttributes::parse(attributes)
                .ok()
                .filter(|parsed| parsed.label.as_deref() == Some(label))
                .map(|_| pattern.as_mut()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(claims.len(), 1, "the claim sentences labelled {label}");
    claims.pop().expect("one claim")
}

/// The claim's sides: its left side and the argument of its modality.
fn claim_sides(claim: &mut Pattern) -> (&mut Pattern, &mut Pattern, &mut String) {
    let Pattern::Implies { left, right, .. } = claim else {
        panic!("a claim that is no implication: {claim:?}");
    };
    let Pattern::Application { symbol, arguments } = right.as_mut() else {
        panic!("a claim whose right side has no modality");
    };
    let [argument] = arguments.as_mut_slice() else {
        panic!("a modality of other than one argument");
    };
    (left.as_mut(), argument, &mut symbol.name)
}

/// The one variable the generated counter cell holds in `pattern`.
fn counter_variable(pattern: &Pattern) -> Variable {
    let counter = encode_label("<generatedCounter>");
    let mut found = Vec::new();
    for_each_post_order(pattern, |node| {
        if let Pattern::Application { symbol, arguments } = node
            && symbol.name == counter
        {
            found.push(arguments.clone());
        }
    });
    match found.as_slice() {
        [arguments] => match arguments.as_slice() {
            [Pattern::Variable(variable)] => variable.clone(),
            other => panic!("the counter cell holds no one variable: {other:?}"),
        },
        other => panic!("{} counter cells, not one", other.len()),
    }
}

/// The existential variables binding the top of the right side, outermost first, and what they
/// bind.
fn right_binders(right: &Pattern) -> (Vec<Variable>, &Pattern) {
    let mut bound = Vec::new();
    let mut body = right;
    while let Pattern::Exists {
        variable,
        body: inner,
        ..
    } = body
    {
        bound.push(variable.as_ref().clone());
        body = inner;
    }
    (bound, body)
}

/// What the claim the prover reads states of the generated counter, read from the internalized
/// claim as the modality is: [`CounterAny`] where the right side's counter is a variable among
/// the claim's existentials that the left side does not hold, [`CounterUnchanged`] where it is
/// the left side's variable and no existential; any other form fails the test, so a route that
/// writes neither is never read as a reading.
fn counter_end(claim: &ReachabilityClaim) -> Outcome {
    let before = internal_counter(&claim.lhs.term);
    let [right] = claim.rhs.as_slice() else {
        panic!("a claim of {} right sides, not one", claim.rhs.len());
    };
    let after = internal_counter(&right.term);
    let bound = claim.existentials.contains(&after);
    if bound && after != before {
        CounterAny
    } else if after == before && !bound {
        CounterUnchanged
    } else {
        panic!(
            "the right side's counter {after:?} is neither its own nor the left's {before:?} \
             (existentials {:?})",
            claim.existentials
        )
    }
}

/// The one variable the generated counter cell holds in an internalized configuration `term`.
/// The cell is searched in the configuration's cell tree (applications, injections and `\and`),
/// not inside a collection, where no configuration here holds it.
fn internal_counter(term: &BackendTerm) -> BackendVariable {
    let counter = encode_label("<generatedCounter>");
    let mut found = Vec::new();
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => {
                if *symbol.name == *counter {
                    found.push(arguments);
                } else {
                    pending.extend(arguments);
                }
            }
            TermKind::And(left, right) => pending.extend([left, right]),
            TermKind::Injection { term, .. } => pending.push(term),
            _ => {}
        }
    }
    match found.as_slice() {
        [arguments] => match arguments.as_slice() {
            [argument] => match argument.kind() {
                TermKind::Variable(variable) => variable.clone(),
                other => panic!("the counter cell holds no variable: {other:?}"),
            },
            other => panic!("the counter cell holds {} arguments", other.len()),
        },
        other => panic!("{} counter cells, not one", other.len()),
    }
}

/// The mutant that writes an unmarked claim as a one-path claim: the modality the route wrote,
/// all-path, written as one-path.
fn one_path(claim: &mut Pattern) {
    let (_, _, modality) = claim_sides(claim);
    assert_eq!(
        modality,
        InternalLabel::WeakAlwaysFinally.as_str(),
        "the route's modality"
    );
    InternalLabel::WeakExistsFinally
        .as_str()
        .clone_into(modality);
}

/// The mutant that writes the unmentioned counter unchanged: the right side's counter, which
/// its existential binds, replaced by the left side's variable, the binder dropped.
fn counter_unchanged(claim: &mut Pattern) {
    let (left, right, _) = claim_sides(claim);
    let before = counter_variable(left);
    let (_, body) = right_binders(right);
    let after = counter_variable(body);
    *right = unbind(right, &after, &Pattern::Variable(before));
}

/// `pattern`, a chain of existentials, with the binder of `variable` dropped and `variable`
/// replaced by `replacement` in what it bound.
fn unbind(pattern: &Pattern, variable: &Variable, replacement: &Pattern) -> Pattern {
    match pattern {
        Pattern::Exists {
            variable: bound,
            body,
            ..
        } if bound.as_ref() == variable => body
            .substitute_free(variable, replacement)
            .expect("no binder inside captures the counter"),
        Pattern::Exists {
            sort,
            variable: bound,
            body,
        } => Pattern::Exists {
            sort: sort.clone(),
            variable: bound.clone(),
            body: Box::new(unbind(body, variable, replacement)),
        },
        _ => panic!("no existential binds {variable:?}"),
    }
}

/// k-rust's start builder (`kompile::program_start`): the start of a run of a kompiled KORE text
/// `definition` at module `module` and the program `program`, a pattern of the sort of `$PGM`'s
/// cast (kk:t439-kompiled-start). The text is one kompile accepted, so the point is out of kore.k's
/// reach not by a rejection but because the start is kore.k's input, written by the builder. One
/// input, the start; the outcome is which reading's start of t439 [ruling.kore] (5) the builder
/// wrote, by pattern equality ([`start_outcome`]), and the record the readings the start's content
/// rests on (`ProgramStart::content_readings`). The mutant is the builder with the counter left
/// unstated (`counter-unstated`, check.py's `t439-counter-unstated-taken`), [`counter_unstated`]
/// applied to the start the builder writes.
struct StartBuilder {
    definition: &'static str,
    module: &'static str,
    program: &'static str,
}

impl Subject for StartBuilder {
    fn inputs(&self) -> usize {
        1
    }

    fn records(&self) -> bool {
        true
    }

    fn mutants(&self) -> &'static [&'static str] {
        &["counter-unstated"]
    }

    fn reads_k_text(&self) -> bool {
        false
    }

    fn observe(&self, point: &Point, variant: Variant) -> Vec<(Outcome, Vec<Recorded>)> {
        let built = self.build(point);
        match variant {
            Variant::Krs => vec![(
                start_outcome(point, &built.pattern),
                built
                    .content_readings
                    .iter()
                    .map(|reading| (reading.parameter, reading.reading))
                    .collect(),
            )],
            Variant::Mutant(mutant) => {
                assert!(
                    self.mutants().contains(&mutant),
                    "{}: no mutant gives {mutant}",
                    point.id()
                );
                // The variant states no counter, so its start rests on no reading of the row.
                vec![(start_outcome(point, &counter_unstated(&built)), Vec::new())]
            }
        }
    }
}

impl StartBuilder {
    /// The start the builder writes for the point's kompiled text and program.
    fn build(&self, point: &Point) -> ProgramStart {
        let definition = parse_definition(self.definition)
            .unwrap_or_else(|error| panic!("{}: the kompiled text parses: {error}", point.id()));
        program_start(&definition, self.module, self.program).unwrap_or_else(|error| {
            panic!(
                "{}: the builder writes a start ({}): {error}",
                point.id(),
                error.cause()
            )
        })
    }
}

/// kk:t439-kompiled-start [ruling.kore] (5)'s start of c16 (P its pgm.kore) under
/// initializer-value.
const T439_INITIALIZER_VALUE_START: &str = r#"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(Lblb'LParUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Bool{}(\dv{SortBool{}}("false"))), dotk{}())), Lbl'-LT-'generatedCounter'-GT-'{}(\dv{SortInt{}}("0")))"#;

/// (5)'s start of c16 under counter-unstated.
const T439_COUNTER_UNSTATED_START: &str = r#"\exists{SortGeneratedTopCell{}}(C:SortGeneratedCounterCell{}, Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{}, SortKItem{}}(Lblb'LParUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Bool{}(\dv{SortBool{}}("false"))), dotk{}())), C:SortGeneratedCounterCell{}))"#;

/// A start of (5), parsed by k-rust's KORE reader.
fn t439_start(text: &str) -> Pattern {
    pattern_from_text(text).unwrap_or_else(|error| panic!("(5)'s start parses: {error:?}"))
}

/// Which reading's start of (5) `start` is; any other start fails the test, so a builder that
/// writes neither is never read as a reading.
fn start_outcome(point: &Point, start: &Pattern) -> Outcome {
    if *start == t439_start(T439_INITIALIZER_VALUE_START) {
        InitializerValueStart
    } else if *start == t439_start(T439_COUNTER_UNSTATED_START) {
        CounterUnstatedStart
    } else {
        panic!(
            "{}: a start that is neither reading's: {start:?}",
            point.id()
        )
    }
}

/// The builder variant that leaves the counter unstated: at the position of the start's content
/// that rests on start-counter, the counter cell is replaced by the variable
/// `C:SortGeneratedCounterCell{}`, which the start's existential binds. A content reading's
/// `symbols[i]` is the application at `path[..i]`, so where the last is `<generatedCounter>`
/// the path names that cell's content, and the cell is at `path[..n-1]`; a path that names the
/// cell itself, or anything else, fails the test.
fn counter_unstated(built: &ProgramStart) -> Pattern {
    let counter = encode_label("<generatedCounter>");
    let [reading] = built
        .content_readings
        .iter()
        .filter(|reading| reading.parameter == START_COUNTER.0)
        .collect::<Vec<_>>()[..]
    else {
        panic!(
            "not one content reading of start-counter: {:?}",
            built.content_readings
        );
    };
    assert_eq!(
        reading.path.len(),
        reading.symbols.len(),
        "a content reading names one symbol per step: {reading:?}"
    );
    assert_eq!(
        reading.symbols.last(),
        Some(&counter),
        "the reading's path names the counter cell's content: {reading:?}"
    );
    let cell_path = &reading.path[..reading.path.len() - 1];
    let mut start = built.pattern.clone();
    let cell = cell_path
        .iter()
        .fold(&mut start, |node, &index| match node {
            Pattern::Application { arguments, .. } => arguments
                .get_mut(usize::try_from(index).expect("an index fits"))
                .unwrap_or_else(|| panic!("no argument {index} on the path {reading:?}")),
            other => panic!("the path {reading:?} leaves no application: {other:?}"),
        });
    assert!(
        matches!(cell, Pattern::Application { symbol, .. } if symbol.name == counter),
        "the cell on the path is no counter cell: {cell:?}"
    );
    let sort = |name: &str| KoreSort::Application {
        name: name.to_owned(),
        arguments: Vec::new(),
    };
    let variable = Variable {
        kind: VariableKind::Element,
        name: "C".to_owned(),
        sort: sort("SortGeneratedCounterCell"),
    };
    *cell = Pattern::Variable(variable.clone());
    Pattern::Exists {
        sort: sort("SortGeneratedTopCell"),
        variable: Box::new(variable),
        body: Box::new(start),
    }
}

/// A reading of a registry row as krs's frontend records it: `(parameter, reading)`.
type Recorded = (&'static str, &'static str);

/// The registry row of `kk:t430-literal-two-prec`, decided at per-production.
const LITERAL_TWO_TOKEN_PRODUCTIONS: Recorded = ("literal-two-token-productions", "per-production");

/// The registry row of `kk:t431-literal-keyword-and-token`, decided at per-production-token.
const LITERAL_KEYWORD_AND_TOKEN_PRODUCTION: Recorded = (
    "literal-keyword-and-token-production",
    "per-production-token",
);

/// The registry row of `kk:t434-literal-equal-prec-regex`, decided at literal-first.
const LITERAL_EQUAL_PREC_REGEX: Recorded = ("literal-equal-prec-regex", "literal-first");

/// The registry row of `kk:t433-literal-own-prec-before-regex`, decided at literal-first.
const LITERAL_OWN_PREC_BELOW_REGEX: Recorded = ("literal-own-prec-below-regex", "literal-first");

/// The registry row of `kk:t435-literal-rule-view`, decided at literal-first. The rule view's
/// load records no reading, so it is the decided row only.
const LITERAL_OWN_PREC_IN_RULE_VIEW: Recorded = ("literal-own-prec-in-rule-view", "literal-first");

/// A reading whose open choice is one of its members' behaviours: its hypotheses are its members,
/// each named `<reading>[<member>]` and given the outcome vectors of its one behaviour.
struct Family {
    reading: &'static str,
    members: &'static [(&'static str, &'static [&'static [Outcome]])],
}

/// `kk:t430-literal-two-prec`: `Foo ::= "abc" [token, prec(1)]` and `Bar ::= "abc" [token, prec(2)]`.
/// per-production: `abc` lexes as `Bar`, so `foo(abc)` does not parse and `bar(abc)` does;
/// one-terminal: both parse; rest: `bar(abc)` parses, on which both agree, and `foo(abc)` is
/// refused naming the entry. The registry decides per-production (`literal-two-token-productions`):
/// the two literals are equally specific, so `prec` orders them as written and Bar's, at 2, is
/// tried first. krs lexes `abc` as Bar in both programs, so it parses `bar(abc)` and fails to
/// parse `foo(abc)` as an ordinary failure, recording the reading at both. Every program writes
/// the token, so there is no control.
const T430: Point = Point {
    entry: "kk:t430-literal-two-prec",
    text: include_str!(
        "../../../semantics/kore/texts/t430-literal-two-prec/t430-literal-two-prec.k"
    ),
    file: "t430-literal-two-prec.k",
    module: "T430-LITERAL-TWO-PREC",
    point: None,
    subject: &Parse {
        inputs: Inputs::Programs(&["foo(abc)", "bar(abc)"]),
        control: None,
    },
    readings: &[
        ("per-production", &[&[NoParse, Parses]]),
        ("one-terminal", &[&[Parses, Parses]]),
        ("rest", &[&[Halt, Parses]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(LITERAL_TWO_TOKEN_PRODUCTIONS),
    krust: &[NoParse, Parses],
    recorded: &[
        &[LITERAL_TWO_TOKEN_PRODUCTIONS],
        &[LITERAL_TWO_TOKEN_PRODUCTIONS],
    ],
    krust_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t431-literal-keyword-and-token`: `Exp ::= "abc"` and `Foo ::= "abc" [token, prec(1)]`.
/// per-production-keyword: `exp(abc)` parses, `foo(abc)` does not; per-production-token: the
/// converse; per-production-arbitrary: exactly one of them, the text not saying which, a family
/// whose members are the keyword chosen and Foo's token chosen, per-production-keyword and
/// per-production-token being those members; one-terminal: both; rest: both refused naming the
/// entry, no reading agreeing on either. The registry decides per-production-token
/// (`literal-keyword-and-token-production`): the keyword has the default precedence zero and
/// Foo's token writes 1, so Foo's is tried first. krs lexes `abc` as Foo in both programs, so it
/// parses `foo(abc)` and fails to parse `exp(abc)` as an ordinary failure, recording the reading
/// at both, which covers the member `per-production-arbitrary[token]`. Every program writes the
/// token, so there is no control.
const T431: Point = Point {
    entry: "kk:t431-literal-keyword-and-token",
    text: include_str!(
        "../../../semantics/kore/texts/t431-literal-keyword-and-token/t431-literal-keyword-and-token.k"
    ),
    file: "t431-literal-keyword-and-token.k",
    module: "T431-LITERAL-KEYWORD-AND-TOKEN",
    point: None,
    subject: &Parse {
        inputs: Inputs::Programs(&["exp(abc)", "foo(abc)"]),
        control: None,
    },
    readings: &[
        ("per-production-keyword", &[&[Parses, NoParse]]),
        ("per-production-token", &[&[NoParse, Parses]]),
        (
            "per-production-arbitrary",
            &[&[Parses, NoParse], &[NoParse, Parses]],
        ),
        ("one-terminal", &[&[Parses, Parses]]),
        ("rest", &[&[Halt, Halt]]),
    ],
    families: &[Family {
        reading: "per-production-arbitrary",
        members: &[
            ("keyword", &[&[Parses, NoParse]]),
            ("token", &[&[NoParse, Parses]]),
        ],
    }],
    identified: &[
        (
            "per-production-keyword",
            "per-production-arbitrary",
            "keyword",
        ),
        ("per-production-token", "per-production-arbitrary", "token"),
    ],
    decided: Some(LITERAL_KEYWORD_AND_TOKEN_PRODUCTION),
    krust: &[NoParse, Parses],
    recorded: &[
        &[LITERAL_KEYWORD_AND_TOKEN_PRODUCTION],
        &[LITERAL_KEYWORD_AND_TOKEN_PRODUCTION],
    ],
    krust_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t433-literal-own-prec-before-regex`: `Name ::= r"[a-c]+" [token, prec(2)]` and
/// `Kw ::= "abc" [token, prec(1)]`. literal-first: `kw(abc)` parses, `name(abc)` does not;
/// prec-order: the converse; rest: both refused naming the entry. Under every reading `name(cab)`
/// is a `Name`. The registry decides literal-first (`literal-own-prec-below-regex`): krs parses
/// `kw(abc)` and fails to parse `name(abc)` as an ordinary failure, recording the reading at both,
/// and parses the control with none recorded.
const T433: Point = Point {
    entry: "kk:t433-literal-own-prec-before-regex",
    text: include_str!(
        "../../../semantics/kore/texts/t433-literal-own-prec-before-regex/t433-literal-own-prec-before-regex.k"
    ),
    file: "t433-literal-own-prec-before-regex.k",
    module: "T433-LITERAL-OWN-PREC-BEFORE-REGEX",
    point: None,
    subject: &Parse {
        inputs: Inputs::Programs(&["kw(abc)", "name(abc)"]),
        control: Some("name(cab)"),
    },
    readings: &[
        ("literal-first", &[&[Parses, NoParse]]),
        ("prec-order", &[&[NoParse, Parses]]),
        ("rest", &[&[Halt, Halt]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(LITERAL_OWN_PREC_BELOW_REGEX),
    krust: &[Parses, NoParse],
    recorded: &[
        &[LITERAL_OWN_PREC_BELOW_REGEX],
        &[LITERAL_OWN_PREC_BELOW_REGEX],
    ],
    krust_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t434-literal-equal-prec-regex`: the regex and the literal both at `prec(2)`. literal-first:
/// `kw(abc)` parses, `name(abc)` does not; prec-order: exactly one of them, the text not saying
/// which, a family whose members are `Kw` chosen and `Name` chosen, literal-first being the member
/// `kw`. Under both, `name(cab)` is a `Name`. The registry decides literal-first
/// (`literal-equal-prec-regex`): krs parses `kw(abc)` and fails to parse `name(abc)` as an
/// ordinary failure, recording the reading at both, and parses the control with none recorded.
const T434: Point = Point {
    entry: "kk:t434-literal-equal-prec-regex",
    text: include_str!(
        "../../../semantics/kore/texts/t434-literal-equal-prec-regex/t434-literal-equal-prec-regex.k"
    ),
    file: "t434-literal-equal-prec-regex.k",
    module: "T434-LITERAL-EQUAL-PREC-REGEX",
    point: None,
    subject: &Parse {
        inputs: Inputs::Programs(&["kw(abc)", "name(abc)"]),
        control: Some("name(cab)"),
    },
    readings: &[
        ("literal-first", &[&[Parses, NoParse]]),
        ("prec-order", &[&[Parses, NoParse], &[NoParse, Parses]]),
    ],
    families: &[Family {
        reading: "prec-order",
        members: &[
            ("kw", &[&[Parses, NoParse]]),
            ("name", &[&[NoParse, Parses]]),
        ],
    }],
    identified: &[("literal-first", "prec-order", "kw")],
    decided: Some(LITERAL_EQUAL_PREC_REGEX),
    krust: &[Parses, NoParse],
    recorded: &[&[LITERAL_EQUAL_PREC_REGEX], &[LITERAL_EQUAL_PREC_REGEX]],
    krust_compiles: KRS_COMPILES_PROGRAMS,
};

/// `kk:t435-literal-rule-view`: `Kw ::= "abc" [token, prec(1)]` written in the rule
/// `<k> kw(abc) => .K </k>`, where K's `#LowerId` at 2 matches it. literal-first: the rule parses;
/// prec-order: the rule is a parse error at `abc`; rest: the readings part on the text's validity,
/// and the text is refused naming the entry. Under literal-first and prec-order the program
/// `kw(abc)` parses, no regex matching `abc` in the program view, so the rule alone tells them apart
/// and is the one input. The registry decides literal-first (`literal-own-prec-in-rule-view`):
/// krs's rule parser lexes `abc` as the literal, the rule parses and the text compiles; a load
/// records no reading.
const T435: Point = Point {
    entry: "kk:t435-literal-rule-view",
    text: include_str!(
        "../../../semantics/kore/texts/t435-literal-rule-view/t435-literal-rule-view.k"
    ),
    file: "t435-literal-rule-view.k",
    module: "T435-LITERAL-RULE-VIEW",
    point: None,
    subject: &Parse {
        inputs: Inputs::Rules,
        control: None,
    },
    readings: &[
        ("literal-first", &[&[Parses]]),
        ("prec-order", &[&[NoParse]]),
        ("rest", &[&[Halt]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(LITERAL_OWN_PREC_IN_RULE_VIEW),
    krust: &[Parses],
    recorded: &[&[]],
    krust_compiles: true,
};

/// `kk:t112-prio-owise-written-rejected`: a rule writing `[owise, priority(40)]` beside a second
/// rewrite rule. The entry is settled: the text is a definition, its two rules as written (its
/// ruling, `ruling`). kompile's rejection of the text (exit 113) is no reading but the evidence
/// mutant `t112-not-a-definition-evidence`, a consumer that refuses the text. The one input is the
/// text, compiled by krs's frontend; the control is the same module with the first rule's
/// attributes removed. krs's frontend compiles the text, the ruling's outcome, so the mutant is
/// killed. The entry is settled, so the registry has no row for it.
const T112: Point = Point {
    entry: "kk:t112-prio-owise-written-rejected",
    text: include_str!(
        "../../../semantics/kore/texts/t112-prio-owise-written-rejected/t112-prio-owise-written-rejected.k"
    ),
    file: "t112-prio-owise-written-rejected.k",
    module: "T112-PRIO-OWISE-WRITTEN-REJECTED",
    point: None,
    subject: &Parse {
        inputs: Inputs::Definition {
            control: "module T112-PRIO-OWISE-WRITTEN-REJECTED
  imports INT
  imports BOOL
  syntax Cmd ::= a(Int) [symbol(a)] | b(Int) [symbol(b)] | c() [symbol(c)]
  configuration <k> $PGM:Cmd </k>
  rule <k> a(X) => b(X) </k>
  rule <k> a(_) => c() </k>
endmodule
",
        },
        control: None,
    },
    readings: &[
        ("ruling", &[&[Parses]]),
        ("t112-not-a-definition-evidence", &[&[NoParse]]),
    ],
    families: &[],
    identified: &[],
    decided: None,
    krust: &[Parses],
    recorded: &[&[]],
    krust_compiles: true,
};

/// Whether krs's frontend compiles the texts of t430, t431, t433 and t434 now.
const KRS_COMPILES_PROGRAMS: bool = true;

/// The registry row of `kk:t230-claim-reading`'s point claim-modality, decided at claim-all-path.
const CLAIM_WITHOUT_PATH_ATTRIBUTE: Recorded = ("claim-without-path-attribute", "claim-all-path");

/// The registry row of `kk:t230-claim-reading`'s point unmentioned-counter, decided at
/// counter-any.
const CLAIM_UNMENTIONED_COUNTER: Recorded = ("claim-unmentioned-counter", "counter-any");

/// What krust writes for each of t230's claims: neither marks a path or states the counter, so
/// each lists both rows' readings, the modality's first.
const T230_RECORDED: &[&[Recorded]] = &[
    &[CLAIM_WITHOUT_PATH_ATTRIBUTE, CLAIM_UNMENTIONED_COUNTER],
    &[CLAIM_WITHOUT_PATH_ATTRIBUTE, CLAIM_UNMENTIONED_COUNTER],
];

/// `kk:t230-claim-reading`, point claim-modality: the claims `sum-spec` and `two-sum-spec` of
/// IMP-SUM-SPEC carry neither `one-path` nor `all-path`, on them or their module. claim-all-path:
/// each is an all-path claim; claim-one-path: each is a one-path claim. The inputs are the two
/// claims as krust's kprove route writes them for the prover ([`ClaimBuilder`]), which the
/// readings' consequences speak of: on these deterministic programs the two modalities would give
/// one proof verdict, while the claims they state differ. The registry decides claim-all-path
/// (`claim-without-path-attribute`): the route writes both all-path and lists the reading on
/// each. The mutant writes them one-path (`claim-one-path`), the other reading's outcome. kompile,
/// and krust's kompile route, refuse the text: a definition holds no claim.
const T230_MODALITY: Point = Point {
    entry: "kk:t230-claim-reading",
    point: Some("claim-modality"),
    text: T230_TEXT,
    file: "imp-sum-spec.k",
    module: "IMP-SUM-SPEC",
    subject: &ClaimBuilder {
        definition_module: "IMP-VERIFICATION",
        claims: T230_CLAIMS,
        aspect: ClaimAspect::Modality,
    },
    readings: &[
        ("claim-all-path", &[&[AllPath, AllPath]]),
        ("claim-one-path", &[&[OnePath, OnePath]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(CLAIM_WITHOUT_PATH_ATTRIBUTE),
    krust: &[AllPath, AllPath],
    recorded: T230_RECORDED,
    krust_compiles: false,
};

/// `kk:t230-claim-reading`, point unmentioned-counter: neither claim mentions the generated
/// counter. counter-any: the right side's counter is any value; counter-unchanged: it is the left
/// side's. The registry decides counter-any (`claim-unmentioned-counter`): the route binds each
/// right side's counter by an existential of its own and lists the reading. The mutant writes the
/// left side's counter on the right, the binder dropped (`counter-unchanged`).
const T230_COUNTER: Point = Point {
    entry: "kk:t230-claim-reading",
    point: Some("unmentioned-counter"),
    text: T230_TEXT,
    file: "imp-sum-spec.k",
    module: "IMP-SUM-SPEC",
    subject: &ClaimBuilder {
        definition_module: "IMP-VERIFICATION",
        claims: T230_CLAIMS,
        aspect: ClaimAspect::Counter,
    },
    readings: &[
        ("counter-any", &[&[CounterAny, CounterAny]]),
        (
            "counter-unchanged",
            &[&[CounterUnchanged, CounterUnchanged]],
        ),
    ],
    families: &[],
    identified: &[],
    decided: Some(CLAIM_UNMENTIONED_COUNTER),
    krust: &[CounterAny, CounterAny],
    recorded: T230_RECORDED,
    krust_compiles: false,
};

const T230_TEXT: &str =
    include_str!("../../../semantics/kore/texts/t230-claim-reading/imp-sum-spec.k");

const T230_CLAIMS: &[&str] = &["sum-spec", "two-sum-spec"];

/// The registry row of `kk:t439-kompiled-start`'s one point, decided at initializer-value.
const START_COUNTER: Recorded = ("start-counter", "initializer-value");

/// The start builder at c16's haskell text, module CASE, and its program (t439's input).
const T439_START_BUILDER: StartBuilder = StartBuilder {
    definition: include_str!(
        "../../../semantics/kore/cases/c16-bool-pattern/definition.kompile-7.1.337-haskell.kore"
    ),
    module: "CASE",
    program: include_str!("../../../semantics/kore/cases/c16-bool-pattern/pgm.kore"),
};

/// `kk:t439-kompiled-start`, its one point start-counter: what `<generatedCounter>` holds at the
/// start of a run of a kompiled text. The input is the text [ruling.kore] (1) reads, c16's
/// haskell `definition.kore` at module CASE, with P its `pgm.kore`, through k-rust's start builder
/// ([`StartBuilder`]). initializer-value: the start is (5)'s constructor pattern with the counter
/// initGeneratedCounterCell's equation states; counter-unstated: (5)'s `\exists` over the counter
/// cell. The registry decides initializer-value (`start-counter`): the builder writes that start
/// and lists the reading at the counter's content. The mutant leaves the counter unstated
/// ([`counter_unstated`]). The input is no K text, so krs's frontend compiles none.
const T439: Point = Point {
    entry: "kk:t439-kompiled-start",
    point: None,
    text: "",
    file: "",
    module: "CASE",
    subject: &T439_START_BUILDER,
    readings: &[
        ("initializer-value", &[&[InitializerValueStart]]),
        ("counter-unstated", &[&[CounterUnstatedStart]]),
    ],
    families: &[],
    identified: &[],
    decided: Some(START_COUNTER),
    krust: &[InitializerValueStart],
    recorded: &[&[START_COUNTER]],
    krust_compiles: false,
};

const POINTS: [&Point; 9] = [
    &T430,
    &T431,
    &T433,
    &T434,
    &T435,
    &T112,
    &T230_MODALITY,
    &T230_COUNTER,
    &T439,
];

/// `text`, of the point's module, loaded as krust loads a definition for the Rust backend, with the
/// builtin prelude: the loader parses its configuration and its rules. With a
/// `definition_module`, the module is a specification proved against that one, as kprove loads it.
fn load(
    point: &Point,
    file: &str,
    text: &str,
    definition_module: Option<&str>,
) -> Result<LoadedDefinition, LoadError> {
    let mut resolver =
        |_: &str, path: &str| embedded(path).ok_or_else(|| format!("missing builtin {path}"));
    load_with_options(
        ResolvedSource::new(file, text),
        point.module,
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").expect("the embedded prelude")],
            configuration_module: definition_module.map(str::to_owned),
            ..CompilationBackend::Rust.load_options()
        },
    )
}

/// Whether `text` loads and compiles through krs's frontend; the error where it does not.
fn compiles(point: &Point, file: &str, text: &str) -> Result<(), String> {
    let loaded = load(point, file, text, None).map_err(|error| format!("load: {error}"))?;
    compile_loaded_definition(&loaded, CompileOptions::default())
        .map(|_| ())
        .map_err(|error| format!("compile: {}: {}", error.stage, error.message))
}

/// Whether `error` is the lexer's stop at `abc` that cites the point's entry.
fn halts_at_abc(point: &Point, error: &ParseError) -> bool {
    matches!(error, ParseError::LexingHalt(halt) if halt.token == "abc")
        && error.to_string().contains(point.entry)
}

/// The readings of registry rows a frontend answer records, as `(parameter, reading)`.
fn recorded(readings: &[ParameterReading]) -> Vec<Recorded> {
    readings
        .iter()
        .map(|reading| (reading.parameter, reading.reading))
        .collect()
}

/// krs's parsers' outcomes at the point's inputs ([`Parse`]), in the order of
/// [`Point::readings`]' vectors, each with the readings of registry rows krs records there.
fn parse_outcomes(point: &Point, subject: &Parse) -> Vec<(Outcome, Vec<Recorded>)> {
    let programs = match subject.inputs {
        Inputs::Programs(programs) => programs,
        Inputs::Definition { control } => {
            compiles(point, "control.k", control).unwrap_or_else(|error| {
                panic!("{}: the control text compiles: {error}", point.entry)
            });
            let outcome = match compiles(point, point.file, point.text) {
                Ok(()) => Parses,
                Err(_) => NoParse,
            };
            return vec![(outcome, Vec::new())];
        }
        Inputs::Rules => {
            let outcome = match load(point, point.file, point.text, None) {
                Ok(_) => Parses,
                Err(LoadError::RuleParsing(RuleError::LexingHalt(halt)))
                    if halts_at_abc(point, &halt.error) =>
                {
                    Halt
                }
                Err(LoadError::RuleParsing(RuleError::LexingHalt(halt))) => {
                    panic!(
                        "{}: a halt at another token or point: {}",
                        point.entry, halt.error
                    )
                }
                Err(LoadError::RuleParsing(_)) => NoParse,
                Err(error) => panic!(
                    "{}: the text fails to load before its rules: {error}",
                    point.entry
                ),
            };
            return vec![(outcome, Vec::new())];
        }
    };
    let definition = load(point, point.file, point.text, None)
        .unwrap_or_else(|error| panic!("{}: the text loads: {error}", point.entry))
        .into_definition();
    let resolved = ResolvedDefinition::resolve(&definition)
        .unwrap_or_else(|error| panic!("{}: the definition resolves: {error:?}", point.entry));
    let parser = ProgramParser::from_resolved(&resolved, point.module)
        .unwrap_or_else(|error| panic!("{}: the program grammar builds: {error}", point.entry));
    let pgm = Sort::new("Pgm");
    if let Some(control) = subject.control {
        let parsed = parser.parse(&pgm, control).unwrap_or_else(|error| {
            panic!(
                "{}: the control {control} parses under every reading: {error}",
                point.entry
            )
        });
        assert_eq!(
            recorded(parsed.readings()),
            [],
            "{}: the control {control} rests on no reading",
            point.entry
        );
    }
    let mut outcomes = Vec::new();
    for program in programs {
        outcomes.push(match parser.parse(&pgm, program) {
            Ok(parsed) => (Parses, recorded(parsed.readings())),
            Err(error) if halts_at_abc(point, &error.error) => (Halt, recorded(&error.readings)),
            Err(error) if matches!(*error.error, ParseError::LexingHalt(_)) => {
                panic!(
                    "{}: {program}: a halt at another token or point: {error}",
                    point.entry
                )
            }
            Err(error) => {
                assert!(
                    !error.to_string().contains("kk:"),
                    "{}: {program}: a failure naming an entry: {error}",
                    point.entry
                );
                (NoParse, recorded(&error.readings))
            }
        });
    }
    outcomes
}

/// The admissible outcome vectors of `reading` at `point`.
fn vectors(point: &Point, reading: &str) -> &'static [&'static [Outcome]] {
    point
        .readings
        .iter()
        .find(|(name, _)| *name == reading)
        .unwrap_or_else(|| panic!("{} has no reading {reading}", point.entry))
        .1
}

/// The family `reading` of `point`.
fn family_of<'a>(point: &'a Point, reading: &str) -> &'a Family {
    point
        .families
        .iter()
        .find(|family| family.reading == reading)
        .unwrap_or_else(|| panic!("{}#{reading} is no family", point.entry))
}

/// The admissible outcome vectors of a hypothesis of `point`: a reading, or a family's member
/// `<reading>[<member>]`.
fn hypothesis_vectors(point: &Point, hypothesis: &str) -> &'static [&'static [Outcome]] {
    let Some((reading, member)) = hypothesis
        .strip_suffix(']')
        .and_then(|named| named.split_once('['))
    else {
        return vectors(point, hypothesis);
    };
    family_of(point, reading)
        .members
        .iter()
        .find(|(name, _)| *name == member)
        .unwrap_or_else(|| panic!("{}#{reading} has no member {member}", point.entry))
        .1
}

/// The hypotheses of `point`: each reading that is no family and no family's member, and each
/// family's member (a reading that is a member is that member, so it is left out).
fn hypotheses(point: &Point) -> Vec<String> {
    let mut out = point
        .readings
        .iter()
        .map(|(name, _)| *name)
        .filter(|name| point.families.iter().all(|family| family.reading != *name))
        .filter(|name| {
            point
                .identified
                .iter()
                .all(|&(reading, ..)| reading != *name)
        })
        .map(str::to_owned)
        .collect::<Vec<_>>();
    for family in point.families {
        for (member, _) in family.members {
            out.push(format!("{}[{member}]", family.reading));
        }
    }
    out
}

/// The vectors of `hypothesis` that no other hypothesis of `point` admits: the outcomes that tell
/// it apart.
fn own_vectors(point: &Point, hypothesis: &str) -> Vec<&'static [Outcome]> {
    let all = hypotheses(point);
    assert!(
        all.iter().any(|h| h == hypothesis),
        "{}#{hypothesis} is no hypothesis: {all:?}",
        point.entry
    );
    hypothesis_vectors(point, hypothesis)
        .iter()
        .copied()
        .filter(|vector| {
            all.iter()
                .filter(|other| *other != hypothesis)
                .all(|other| !hypothesis_vectors(point, other).contains(vector))
        })
        .collect()
}

/// Whether `a` and `b` hold the same vectors.
fn same_vectors(a: &[&[Outcome]], b: &[&[Outcome]]) -> bool {
    a.iter().all(|vector| b.contains(vector)) && b.iter().all(|vector| a.contains(vector))
}

/// `KCore`'s registry, `kcore/open-points.toml`, read as TOML.
fn registry() -> toml::Table {
    toml::from_str(include_str!("../../../../kcore/open-points.toml"))
        .expect("kcore/open-points.toml parses")
}

/// A registry row as the tests here read it.
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Row {
    name: String,
    /// The row's `point`, where its entry has several.
    point: Option<String>,
    status: Option<String>,
    default: Option<String>,
}

/// The registry's `[[parameter]]` rows whose `entry` is `entry`.
fn rows_for(registry: &toml::Table, entry: &str) -> Vec<Row> {
    let field = |row: &toml::Value, key: &str| {
        row.get(key)
            .and_then(toml::Value::as_str)
            .map(str::to_owned)
    };
    registry
        .get("parameter")
        .and_then(toml::Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default()
        .iter()
        .filter(|row| row.get("entry").and_then(toml::Value::as_str) == Some(entry))
        .map(|row| Row {
            name: field(row, "name").unwrap_or_else(|| "<no name>".to_owned()),
            point: field(row, "point"),
            status: field(row, "status"),
            default: field(row, "default"),
        })
        .collect()
}

/// The registry rows the points of `entry` state, each a decided row at its point.
fn stated_rows(entry: &str) -> Vec<Row> {
    POINTS
        .iter()
        .filter(|point| point.entry == entry)
        .filter_map(|point| {
            point.decided.map(|(name, default)| Row {
                name: name.to_owned(),
                point: point.point.map(str::to_owned),
                status: Some("decided".to_owned()),
                default: Some(default.to_owned()),
            })
        })
        .collect()
}

/// The registry state every test here depends on: the `[[parameter]]` rows that name the point's
/// entry are exactly the decided rows its points state ([`Point::decided`], one per point, at the
/// row's `point` where the entry has several), and none where they state none; the point's own
/// default is one of its readings. A change to any row of the entry, a new one included, fails the
/// test until it is rewritten to assert what krs must then do: at a landed row, that krs computes
/// the decided reading's outcome on the control and records the reading.
fn registry_is_as_stated(point: &Point) {
    let mut rows = rows_for(&registry(), point.entry);
    let mut stated = stated_rows(point.entry);
    rows.sort();
    stated.sort();
    if stated.is_empty() {
        assert!(
            rows.is_empty(),
            "{}: kcore/open-points.toml now has the row(s) {rows:?} for this entry; this test \
             asserts that the point awaits a decision and must be rewritten to assert that krs \
             computes the decided reading's outcome on its control and records the reading",
            point.entry
        );
    }
    assert_eq!(
        rows, stated,
        "{}: the registry's rows for this entry",
        point.entry
    );
    if let Some((_, default)) = point.decided {
        vectors(point, default);
    }
}

/// Where the registry decides the point: krs's outcomes are among the decided reading's, every
/// reading krs records at an input is a decided row's default of the point's entry ([`stated_rows`],
/// the point's own or another point's of its entry, which the same answer may rest on), and at
/// least one input records the point's own, so its answers name the reading they rest on. Nothing
/// where the point is undecided. A subject whose answers carry no record ([`Subject::records`]: a
/// load or a compile, whose caller gets no reading) has none to name it, so there the outcome
/// alone is asserted, and that no reading is recorded.
fn decided_reading_is_computed(point: &Point, krs: &[(Outcome, Vec<Recorded>)]) {
    let Some(row @ (_, default)) = point.decided else {
        return;
    };
    let outcomes = krs.iter().map(|(outcome, _)| *outcome).collect::<Vec<_>>();
    assert!(
        vectors(point, default).contains(&outcomes.as_slice()),
        "{}: krs's outcomes {outcomes:?} are not the decided reading {default}'s",
        point.id()
    );
    let decided = stated_rows(point.entry);
    assert!(
        krs.iter()
            .all(|(_, readings)| readings.iter().all(|(parameter, reading)| {
                decided
                    .iter()
                    .any(|row| row.name == *parameter && row.default.as_deref() == Some(*reading))
            })),
        "{}: krs records a reading other than the entry's decided rows': {krs:?}",
        point.id()
    );
    if !point.subject.records() {
        assert!(
            krs.iter().all(|(_, readings)| readings.is_empty()),
            "{}: a load or a compile records a reading: {krs:?}",
            point.id()
        );
        return;
    }
    assert!(
        krs.iter().any(|(_, readings)| readings.contains(&row)),
        "{}: no answer of krs records the decided reading: {krs:?}",
        point.id()
    );
}

/// krs's outcomes at `point`, asserted to be what it does now, with what it records at each
/// input, and whether it compiles the text; where the registry decides the point, asserted to be
/// the decided reading's ([`decided_reading_is_computed`]).
fn krust_is_as_now(point: &Point) -> Vec<Outcome> {
    let krs = point.subject.observe(point, Variant::Krs);
    let outcomes = krs.iter().map(|(outcome, _)| *outcome).collect::<Vec<_>>();
    assert_eq!(
        outcomes,
        point.krust,
        "{}: krs's outcomes changed",
        point.id()
    );
    let records = krs
        .iter()
        .map(|(_, readings)| readings.as_slice())
        .collect::<Vec<_>>();
    assert_eq!(
        records,
        point.recorded,
        "{}: the readings krs records changed",
        point.id()
    );
    if point.subject.reads_k_text() {
        assert_eq!(
            compiles(point, point.file, point.text).is_ok(),
            point.krust_compiles,
            "{}: whether krs compiles the text changed",
            point.id()
        );
    }
    decided_reading_is_computed(point, &krs);
    outcomes
}

/// The test of one hypothesis with a distinguishing control: the registry's state at its point
/// is the stated one, the hypothesis has an outcome of its own, and krs's outcomes are exactly
/// what it does now, which `takes` says are, or are not, among the hypothesis's. Where the
/// registry decides the point and `takes` holds, the hypothesis is the decided reading's (or the
/// member it is), and krs computes its outcome on the control, recording the reading: that test
/// covers it. Each mutant of the point's subject runs too, and its outcomes are a vector of its
/// own hypothesis that no other hypothesis admits: the inputs tell the variant apart from every
/// other hypothesis, krs's among them, so the control is not one at which every variant of the
/// subject answers alike.
fn distinguishing_control(point: &Point, hypothesis: &str, takes: bool) {
    registry_is_as_stated(point);
    assert!(
        !own_vectors(point, hypothesis).is_empty(),
        "{}#{hypothesis}: no outcome of its own; the inputs do not tell it apart",
        point.id()
    );
    let krs = krust_is_as_now(point);
    assert_eq!(
        hypothesis_vectors(point, hypothesis).contains(&krs.as_slice()),
        takes,
        "{}#{hypothesis}: krs's outcomes {krs:?}",
        point.id()
    );
    for &mutant in point.subject.mutants() {
        let outcomes = point
            .subject
            .observe(point, Variant::Mutant(mutant))
            .into_iter()
            .map(|(outcome, _)| outcome)
            .collect::<Vec<_>>();
        assert!(
            own_vectors(point, mutant).contains(&outcomes.as_slice()),
            "{}: the mutant giving {mutant} answers {outcomes:?}, no outcome of its own",
            point.id()
        );
        assert_ne!(
            outcomes,
            krs,
            "{}: the mutant giving {mutant} answers as krs",
            point.id()
        );
    }
}

/// One test per hypothesis with a distinguishing control, and the table of their names that the
/// index's `[[control]]` rows are checked against. `takes` is whether krs's outcomes now are among
/// the hypothesis's, a coverage where the registry decides the point at that hypothesis: t430's
/// per-production, t431's `per-production-arbitrary[token]` (per-production-token), t433's and
/// t435's literal-first, and t434's `prec-order[kw]` (literal-first).
macro_rules! control_tests {
    ($($id:literal => $name:ident ($point:ident, $hypothesis:literal, $takes:literal);)*) => {
        $(
            #[doc = concat!("`", $id, "`: a distinguishing control.")]
            #[test]
            fn $name() {
                distinguishing_control(&$point, $hypothesis, $takes);
            }
        )*
        /// Each hypothesis id with a distinguishing control (a member's
        /// `kk:<entry>#<reading>[<member>]`) and the name of its test.
        const CONTROL_TESTS: &[(&str, &str)] = &[$(($id, stringify!($name))),*];
        /// Each control's id, its point and its hypothesis, which the id must name.
        const CONTROL_HYPOTHESES: &[(&str, &Point, &str)] = &[$(($id, &$point, $hypothesis)),*];
    };
}

control_tests! {
    "kk:t430-literal-two-prec#per-production" =>
        t430_per_production(T430, "per-production", true);
    "kk:t430-literal-two-prec#one-terminal" => t430_one_terminal(T430, "one-terminal", false);
    "kk:t430-literal-two-prec#rest" => t430_rest(T430, "rest", false);
    "kk:t431-literal-keyword-and-token#per-production-arbitrary[keyword]" =>
        t431_per_production_arbitrary_keyword(T431, "per-production-arbitrary[keyword]", false);
    "kk:t431-literal-keyword-and-token#per-production-arbitrary[token]" =>
        t431_per_production_arbitrary_token(T431, "per-production-arbitrary[token]", true);
    "kk:t431-literal-keyword-and-token#one-terminal" =>
        t431_one_terminal(T431, "one-terminal", false);
    "kk:t431-literal-keyword-and-token#rest" => t431_rest(T431, "rest", false);
    "kk:t433-literal-own-prec-before-regex#literal-first" =>
        t433_literal_first(T433, "literal-first", true);
    "kk:t433-literal-own-prec-before-regex#prec-order" =>
        t433_prec_order(T433, "prec-order", false);
    "kk:t433-literal-own-prec-before-regex#rest" => t433_rest(T433, "rest", false);
    "kk:t434-literal-equal-prec-regex#prec-order[kw]" =>
        t434_prec_order_kw(T434, "prec-order[kw]", true);
    "kk:t434-literal-equal-prec-regex#prec-order[name]" =>
        t434_prec_order_name(T434, "prec-order[name]", false);
    "kk:t435-literal-rule-view#literal-first" =>
        t435_literal_first(T435, "literal-first", true);
    "kk:t435-literal-rule-view#prec-order" => t435_prec_order(T435, "prec-order", false);
    "kk:t435-literal-rule-view#rest" => t435_rest(T435, "rest", false);
    "kk:t230-claim-reading/claim-modality#claim-all-path" =>
        t230_claim_all_path(T230_MODALITY, "claim-all-path", true);
    "kk:t230-claim-reading/claim-modality#claim-one-path" =>
        c2200_t230_claim_one_path(T230_MODALITY, "claim-one-path", false);
    "kk:t230-claim-reading/unmentioned-counter#counter-any" =>
        t230_counter_any(T230_COUNTER, "counter-any", true);
    "kk:t230-claim-reading/unmentioned-counter#counter-unchanged" =>
        c2201_t230_counter_unchanged(T230_COUNTER, "counter-unchanged", false);
}

/// `t112-not-a-definition-evidence`, the evidence mutant of the settled
/// `kk:t112-prio-owise-written-rejected`: a consumer that refuses the text, as kompile does (exit
/// 113). The text tells it from the ruling, which compiles it; krs's frontend compiles it, the
/// ruling's outcome, so the mutant is killed. The registry has no row for the entry.
#[test]
fn t112_not_a_definition_evidence() {
    distinguishing_control(&T112, "t112-not-a-definition-evidence", false);
    assert!(
        vectors(&T112, "ruling").contains(&T112.krust),
        "krs does not compute the ruling's outcome on the text: the mutant is not killed"
    );
}

/// `kk:t439-kompiled-start#counter-unstated`, the start builder's alternative at start-counter,
/// and the kill of its variant (FRONTEND-TESTS.toml's `[[control]]` with `subject =
/// "start-builder"`; check.py's mutant `t439-counter-unstated-taken`, whose killer this test is).
/// The registry holds the one decided row; the builder writes, for c16 at its program, (5)'s
/// initializer-value start and lists exactly that reading; the variant writes (5)'s
/// counter-unstated start. The kill: the decided start this test pins fails on the variant, whose
/// outcome is counter-unstated's alone ([`distinguishing_control`]). The default is covered only
/// through such kills (a8's rule (a)), so it has no test row of its own.
#[test]
fn t439_counter_unstated() {
    assert_eq!(
        rows_for(&registry(), T439.entry),
        [Row {
            name: START_COUNTER.0.to_owned(),
            point: None,
            status: Some("decided".to_owned()),
            default: Some(START_COUNTER.1.to_owned()),
        }],
        "the registry's rows for t439"
    );
    let built = T439_START_BUILDER.build(&T439);
    assert_eq!(
        built
            .content_readings
            .iter()
            .map(|reading| (reading.parameter, reading.reading))
            .collect::<Vec<_>>(),
        [START_COUNTER],
        "the readings the builder's start rests on"
    );
    let decided = t439_start(T439_INITIALIZER_VALUE_START);
    assert_eq!(
        built.pattern, decided,
        "the builder's start is (5)'s decided one"
    );
    let variant = counter_unstated(&built);
    assert_eq!(
        variant,
        t439_start(T439_COUNTER_UNSTATED_START),
        "the variant's start is (5)'s counter-unstated one"
    );
    // The kill: the pinned decided start fails on the variant, whose outcome belongs to
    // counter-unstated alone; krs's outcome is the decided reading's.
    let outcome = start_outcome(&T439, &variant);
    assert!(
        !vectors(&T439, START_COUNTER.1).contains(&[outcome].as_slice()),
        "the decided start's check passes on the variant"
    );
    distinguishing_control(&T439, "counter-unstated", false);
}

/// Each start-builder control's id, its point, and the name of its test, which the index's
/// `[[control]]` rows with `subject = "start-builder"` are checked against: one per alternative
/// of a start-builder point, the record of its variant's kill.
const START_BUILDER_TESTS: &[(&str, &Point, &str)] = &[(
    "kk:t439-kompiled-start#counter-unstated",
    &T439,
    "t439_counter_unstated",
)];

/// Each frontend evidence mutant and the name of its test, which the index's `[[evidence]]` rows
/// are checked against.
const EVIDENCE_TESTS: &[(&str, &str)] = &[(
    "t112-not-a-definition-evidence",
    "t112_not_a_definition_evidence",
)];

/// The test of a family: its reading's outcome vectors are exactly its members', each member's
/// vectors no other member's, so a parser that implements the reading implements exactly one
/// member. Over the tabulated inputs this is a check; that no other input parts them otherwise is
/// the argument of its `[[family]]` row. krs's outcomes are what it does now.
fn family(point: &Point, reading: &str) {
    registry_is_as_stated(point);
    let family = family_of(point, reading);
    for (at, (member, theirs)) in family.members.iter().enumerate() {
        for (other, others) in &family.members[at + 1..] {
            assert!(
                theirs.iter().all(|vector| !others.contains(vector)),
                "{}#{reading}: the members {member} and {other} share an outcome",
                point.entry
            );
        }
    }
    let members = family
        .members
        .iter()
        .flat_map(|(_, theirs)| theirs.iter().copied())
        .collect::<Vec<_>>();
    assert!(
        same_vectors(vectors(point, reading), &members),
        "{}#{reading}: its outcomes are not exactly its members'",
        point.entry
    );
    krust_is_as_now(point);
}

/// The test of a reading that is a family's member (a `[[not_distinguishable]]` row, a relation):
/// the two admit the same outcome vectors, so they are one hypothesis, the member, whose control is
/// the reading's. Over the tabulated inputs this is a check; that no other input separates them is the
/// row's argument. krs's outcomes are what it does now.
fn is_the_member(point: &Point, reading: &str, of: &str, member: &str) {
    registry_is_as_stated(point);
    assert!(
        point.identified.contains(&(reading, of, member)),
        "{}#{reading}: the point does not make it {of}[{member}]",
        point.entry
    );
    assert!(
        same_vectors(
            vectors(point, reading),
            hypothesis_vectors(point, &format!("{of}[{member}]"))
        ),
        "{}#{reading}: its outcomes are not {of}[{member}]'s",
        point.entry
    );
    krust_is_as_now(point);
}

/// One test per family, and the table the index's `[[family]]` rows are checked against.
macro_rules! family_tests {
    ($($id:literal => $name:ident ($point:ident, $reading:literal);)*) => {
        $(
            #[doc = concat!("`", $id, "`: a family; its hypotheses are its members.")]
            #[test]
            fn $name() {
                family(&$point, $reading);
            }
        )*
        /// Each family's reading id, its point and reading, and the name of its test.
        const FAMILY_TESTS: &[(&str, &Point, &str, &str)] =
            &[$(($id, &$point, $reading, stringify!($name))),*];
    };
}

family_tests! {
    "kk:t431-literal-keyword-and-token#per-production-arbitrary" =>
        t431_per_production_arbitrary_is_a_family(T431, "per-production-arbitrary");
    "kk:t434-literal-equal-prec-regex#prec-order" =>
        t434_prec_order_is_a_family(T434, "prec-order");
}

/// One test per reading that is a family's member, and the table the index's
/// `[[not_distinguishable]]` rows are checked against.
macro_rules! member_tests {
    ($($id:literal => $name:ident ($point:ident, $reading:literal, $of:literal, $member:literal);)*) => {
        $(
            #[doc = concat!("`", $id, "` is the member `", $of, "[", $member, "]`.")]
            #[test]
            fn $name() {
                is_the_member(&$point, $reading, $of, $member);
            }
        )*
        /// Each reading id that is a member, its point, reading, family and member, and the name
        /// of its test.
        const MEMBER_TESTS: &[(&str, &Point, &str, &str, &str, &str)] =
            &[$(($id, &$point, $reading, $of, $member, stringify!($name))),*];
    };
}

member_tests! {
    "kk:t431-literal-keyword-and-token#per-production-keyword" =>
        t431_per_production_keyword_is_the_member_keyword(
            T431, "per-production-keyword", "per-production-arbitrary", "keyword");
    "kk:t431-literal-keyword-and-token#per-production-token" =>
        t431_per_production_token_is_the_member_token(
            T431, "per-production-token", "per-production-arbitrary", "token");
    "kk:t434-literal-equal-prec-regex#literal-first" =>
        t434_literal_first_is_the_member_kw(T434, "literal-first", "prec-order", "kw");
}

/// [`registry_is_as_stated`]'s lookup finds a row that names an entry, and only such a row, with
/// its status and default.
#[test]
fn a_registry_row_for_an_entry_is_found() {
    let registry: toml::Table = toml::from_str(
        "[[parameter]]\nname = \"literal-pairing\"\nentry = \"kk:t430-literal-two-prec\"\nstatus = \"decided\"\n\
         default = \"rest\"\n\
         [[parameter]]\nname = \"other\"\nentry = \"kk:t431-literal-keyword-and-token\"\n",
    )
    .expect("the literal parses");
    assert_eq!(
        rows_for(&registry, T430.entry),
        [Row {
            name: "literal-pairing".to_owned(),
            status: Some("decided".to_owned()),
            point: None,
            default: Some("rest".to_owned()),
        }]
    );
    assert!(rows_for(&registry, T433.entry).is_empty());
    assert!(rows_for(&toml::Table::new(), T430.entry).is_empty());
}

/// The vectors stated above have one outcome per input, and so has krs's.
#[test]
fn every_point_states_one_outcome_per_input_for_each_reading() {
    for point in POINTS {
        let inputs = point.subject.inputs();
        assert_eq!(point.krust.len(), inputs, "{}", point.entry);
        assert_eq!(point.recorded.len(), inputs, "{}", point.entry);
        let members = point.families.iter().flat_map(|family| {
            family
                .members
                .iter()
                .map(move |(member, theirs)| (format!("{}[{member}]", family.reading), *theirs))
        });
        for (name, vectors) in point
            .readings
            .iter()
            .map(|(name, theirs)| ((*name).to_owned(), *theirs))
            .chain(members)
        {
            assert!(!vectors.is_empty(), "{}#{name}", point.entry);
            assert!(
                vectors.iter().all(|vector| vector.len() == inputs),
                "{}#{name}",
                point.entry
            );
        }
    }
}

/// A member's vectors are one behaviour's: one vector each, the family's reading being one of
/// the point's readings, and a reading that is a member names a family of its point and one of
/// its members.
#[test]
fn every_family_member_is_one_behaviour_and_every_relation_names_one() {
    for point in POINTS {
        for family in point.families {
            vectors(point, family.reading);
            assert!(
                family.members.len() >= 2,
                "{}#{}",
                point.entry,
                family.reading
            );
            for (member, theirs) in family.members {
                assert_eq!(
                    theirs.len(),
                    1,
                    "{}#{}[{member}]",
                    point.entry,
                    family.reading
                );
            }
        }
        for &(reading, of, member) in point.identified {
            vectors(point, reading);
            hypothesis_vectors(point, &format!("{of}[{member}]"));
            assert!(
                point
                    .families
                    .iter()
                    .all(|family| family.reading != reading),
                "{}#{reading} is a family",
                point.entry
            );
        }
    }
}

/// What each row of FRONTEND-TESTS.toml's table `key` names, and its `test`, every row's other
/// string fields checked present: a `[[control]]`'s hypothesis (`reading`, or
/// `reading[member]`), a `[[family]]`'s `reading` and then its `members`, a
/// `[[not_distinguishable]]`'s `reading`, `family` and `member`, an `[[evidence]]`'s `mutant`.
/// Only the rows whose `subject` is `subject` are read (`None`: the rows without one); the one
/// subject a row may name is `start-builder`, on a `[[control]]` without `member`.
fn index_rows(index: &toml::Table, key: &str, subject: Option<&str>) -> Vec<(Vec<String>, String)> {
    index
        .get(key)
        .and_then(toml::Value::as_array)
        .unwrap_or_else(|| panic!("FRONTEND-TESTS.toml has [[{key}]] rows"))
        .iter()
        .filter(|row| {
            let named = row.get("subject").map(|value| {
                value
                    .as_str()
                    .unwrap_or_else(|| panic!("a subject is no string: {row:?}"))
            });
            if let Some(named) = named {
                assert!(
                    key == "control" && named == "start-builder" && row.get("member").is_none(),
                    "a [[{key}]] row of subject {named}: only a [[control]] without member names \
                     one, start-builder: {row:?}"
                );
            }
            named == subject
        })
        .map(|row| {
            let field = |name: &str| {
                row.get(name)
                    .and_then(toml::Value::as_str)
                    .filter(|value| !value.trim().is_empty())
                    .unwrap_or_else(|| panic!("a [[{key}]] row without {name}: {row:?}"))
                    .to_owned()
            };
            if matches!(key, "family" | "not_distinguishable" | "evidence") {
                field("argument");
            }
            let names = match key {
                "evidence" => {
                    assert!(
                        row.get("kompile_exit")
                            .and_then(toml::Value::as_integer)
                            .is_some_and(|code| code != 0),
                        "an [[evidence]] row without a nonzero kompile_exit: {row:?}"
                    );
                    vec![field("mutant")]
                }
                "family" => std::iter::once(field("reading"))
                    .chain(
                        row.get("members")
                            .and_then(toml::Value::as_array)
                            .unwrap_or_else(|| panic!("a [[family]] row without members: {row:?}"))
                            .iter()
                            .map(|member| {
                                member
                                    .as_str()
                                    .unwrap_or_else(|| panic!("a member is no string: {row:?}"))
                                    .to_owned()
                            }),
                    )
                    .collect(),
                "not_distinguishable" => vec![field("reading"), field("family"), field("member")],
                _ if row.get("member").is_some() => {
                    vec![format!("{}[{}]", field("reading"), field("member"))]
                }
                _ => vec![field("reading")],
            };
            (names, field("test"))
        })
        .collect()
}

/// `krs/semantics/kore/FRONTEND-TESTS.toml` holds exactly one `[[control]]` row per hypothesis with
/// a distinguishing control, one `[[family]]` row (with its members) per family, one
/// `[[not_distinguishable]]` row per reading that is a family's member (with the family and the
/// member), and one `[[evidence]]` row per evidence mutant, each naming its test in this file, and
/// no other row: check.py's frontend line reads the index alone, and this test keeps it the tests
/// that exist. The families and the members' tables are the points' own. At a text kompile
/// rejects no row form records a coverage, so there each hypothesis the registry decides and a
/// test covers (t430's per-production, t431's `per-production-arbitrary[token]`, t433's and t435's
/// literal-first, t434's `prec-order[kw]`) stands as a control, and the killed
/// `t112-not-a-definition-evidence` as an evidence row. One row form does record a coverage: a
/// `[[control]]` with `subject = "start-builder"` ([`START_BUILDER_TESTS`]), the record of the
/// kill of the builder variant that takes its alternative, which check.py counts
/// covered-by-krs-case. Its point's default is covered only where each alternative of the point
/// has such a row (a8's rule (a)), so for each start-builder point the rows name exactly its
/// alternatives, never its default, and no other row names a reading of it.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One index read against every point: its rows, each start-builder point's alternatives, and no stray row."
)]
fn the_index_names_exactly_the_tests_here() {
    let index: toml::Table =
        toml::from_str(include_str!("../../../semantics/kore/FRONTEND-TESTS.toml"))
            .expect("FRONTEND-TESTS.toml parses");
    let this_file = file!().replace('\\', "/");
    let test = |name: &str| format!("{this_file}::{name}");
    let families = FAMILY_TESTS
        .iter()
        .map(|&(id, point, reading, name)| {
            assert_eq!(id, format!("{}#{reading}", point.id()), "{name}");
            let members = family_of(point, reading).members.iter().map(|(m, _)| *m);
            let names = std::iter::once(id)
                .chain(members)
                .map(str::to_owned)
                .collect();
            (names, test(name))
        })
        .collect::<Vec<_>>();
    let members = MEMBER_TESTS
        .iter()
        .map(|&(id, point, reading, of, member, name)| {
            assert_eq!(id, format!("{}#{reading}", point.id()), "{name}");
            let family = format!("{}#{of}", point.id());
            (vec![id.to_owned(), family, member.to_owned()], test(name))
        })
        .collect::<Vec<_>>();
    for point in POINTS {
        let mut tested = FAMILY_TESTS
            .iter()
            .filter(|(_, of, _, _)| std::ptr::eq(*of, point))
            .map(|(_, _, reading, _)| *reading)
            .collect::<Vec<_>>();
        let mut stated = point
            .families
            .iter()
            .map(|family| family.reading)
            .collect::<Vec<_>>();
        tested.sort_unstable();
        stated.sort_unstable();
        assert_eq!(tested, stated, "{}: the families tested", point.entry);
        let mut tested = MEMBER_TESTS
            .iter()
            .filter(|(_, of, ..)| std::ptr::eq(*of, point))
            .map(|&(_, _, reading, of, member, _)| (reading, of, member))
            .collect::<Vec<_>>();
        let mut stated = point.identified.to_vec();
        tested.sort_unstable();
        stated.sort_unstable();
        assert_eq!(tested, stated, "{}: the members tested", point.entry);
    }
    for &(id, point, hypothesis) in CONTROL_HYPOTHESES {
        assert_eq!(id, format!("{}#{hypothesis}", point.id()), "a control's id");
    }
    let single = |tests: &[(&str, &str)]| {
        tests
            .iter()
            .map(|(id, name)| (vec![(*id).to_owned()], test(name)))
            .collect::<Vec<_>>()
    };
    // Points are told apart by their ids: a `&CONST` need not be one address.
    for point in POINTS.iter().filter(|point| {
        START_BUILDER_TESTS
            .iter()
            .any(|(_, of, _)| of.id() == point.id())
    }) {
        let Some((_, default)) = point.decided else {
            panic!(
                "{}: a start-builder point the registry does not decide",
                point.id()
            );
        };
        let mut killed = START_BUILDER_TESTS
            .iter()
            .filter(|(_, of, _)| of.id() == point.id())
            .map(|(id, _, _)| (*id).to_owned())
            .collect::<Vec<_>>();
        let mut alternatives = hypotheses(point)
            .into_iter()
            .filter(|hypothesis| hypothesis != default)
            .map(|hypothesis| format!("{}#{hypothesis}", point.id()))
            .collect::<Vec<_>>();
        killed.sort();
        alternatives.sort();
        assert_eq!(
            killed,
            alternatives,
            "{}: a start-builder default is covered only by each alternative's kill",
            point.id()
        );
        assert!(
            CONTROL_HYPOTHESES
                .iter()
                .all(|(_, of, _)| of.id() != point.id()),
            "{}: a start-builder point has a control of another form",
            point.id()
        );
    }
    let start_builder = START_BUILDER_TESTS
        .iter()
        .map(|&(id, _, name)| (vec![id.to_owned()], test(name)))
        .collect::<Vec<_>>();
    for (key, subject, mut expected) in [
        ("control", None, single(CONTROL_TESTS)),
        ("control", Some("start-builder"), start_builder),
        ("family", None, families),
        ("not_distinguishable", None, members),
        ("evidence", None, single(EVIDENCE_TESTS)),
    ] {
        let mut indexed = index_rows(&index, key, subject);
        indexed.sort();
        expected.sort();
        assert_eq!(indexed, expected, "[[{key}]] of subject {subject:?}");
    }
    assert!(
        index.get("covered").is_none(),
        "FRONTEND-TESTS.toml has [[covered]] rows, a row form check.py does not read yet"
    );
}
