//! The seeded chooser (`k_rust_backend::choice_sampling`, feature `choice-sampling`) reaches
//! every class of implementation-chosen value and only the values the definition leaves open
//! (`docs/compatibility.md`, "Implementation-chosen hook values").
//!
//! A run whose `implementationChosenValues` list is empty is read as the run of every model of
//! the definition. Under `with_seed`, each site computing an open value computes another value
//! some model gives; a run without a mark must then be unchanged, and a probe of each class,
//! whose run is marked, must change under some seed (else the chooser does not reach the class
//! and a harness over unmarked runs tests nothing for it).
//!
//! Each program is compiled and run inside the seed's scope (a compile-time choice is read
//! there), for the seeds 1 to 3 and once without a scope, with a console and in `Execution`
//! mode, where k-rust takes its own value for every open application.
//! The chooser's count of the open values each class's sites took (`choice_sampling::take_counts`)
//! is read apart for the compilation and the run: a probe's class takes one under some seed, and
//! a control's run takes none. The class the chooser has no other value for (`literal`;
//! `k_rust_backend::choice_sampling`) is run as a control, unchanged under every seed. (Moved:
//! `String2Token` naming no element was an exempt `outside-domain` site, asserted marked; it is
//! the open point string-to-token-no-element, a reading, and its program is a control.)
//!
//! The member `choice` gives of two or more items and the order of `keys_list`, `values` and
//! `Set2List` are no mark: they are the open point collection-member-order
//! (kk:t451-collection-member-order), whose reading `value-order` an unseeded default run records.
//! The chooser still samples them, per application, which is no `value-order`: a seeded run takes
//! another model's member or listing and records no reading ([`OPEN_POINT_PROBES`]).

use std::{
    collections::{BTreeMap, BTreeSet},
    num::NonZeroU64,
};

use k_rust::{
    backend::{Backend, BackendOptions},
    builtin::embedded,
    kast::Sort,
    kompile::{
        CompilationBackend, CompileOptions, ConfigurationAssembler, ProgramGrammar,
        compile_loaded_definition,
    },
    kore::ast::Pattern,
    outer::{LoadOptions, ResolvedSource, load_with_options},
};
use k_rust_backend::{
    choice_sampling,
    evaluation::EvaluationMode,
    rewrite::{ExecutionOptions, execute_with_io_state},
    transition::ExecutionIoState,
};

/// One probe per class, and a control beside it on which the value is determined.
const PROBES: &str = r#"
requires "substitution.md"
module MAIN
  imports INT
  imports FLOAT
  imports STRING
  imports MAP
  imports SET
  imports LIST
  imports COLLECTIONS
  imports SUBSTITUTION
  imports K-IO
  syntax Exp ::= KVar | lam(KVar, Exp) [binder] | app(Exp, Exp) | Int
  syntax Pgm ::= keys(Int) | vals(Int) | s2l(Int) | keysOne(Int) | choiceMap(Int) | choiceSet(Int)
               | choiceOne(Int) | mixed(Float) | nan(Float) | sg(Float) | b2s(Int) | mz(Float)
               | sub(Exp, Exp, KVar) | rd(Int) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule keys(N) => done(keys_list((N |-> 0) (N +Int 1 |-> 0)))
  rule vals(N) => done(values((N |-> 0) (N +Int 1 |-> 1)))
  rule s2l(N) => done(Set2List(SetItem(N) SetItem(N +Int 1)))
  rule keysOne(N) => done(keys_list(N |-> 0))
  rule choiceMap(N) => done(choice((N |-> 0) (N +Int 1 |-> 0)))
  rule choiceSet(N) => done(choice(SetItem(N) SetItem(N +Int 1)))
  rule choiceOne(N) => done(choice(N |-> 0))
  rule mixed(F) => done(minFloat(F, 2.0))
  rule nan(F) => done(signFloat(F /Float F))
  rule sg(F) => done(signFloat(F))
  rule b2s(I) => done(Base2String(I, 16))
  rule mz(F) => done(minFloat(F, --Float F))
  rule sub(T, V, X) => done(T[V / X])
  rule rd(N) => done(#read(0, N))
endmodule
"#;

/// `tests/implementation_chosen.rs`'s `FRESH`: `mk` binds two `!` names (class
/// `fresh-association`), `one` and `again` one each.
const FRESH: &str = r#"
module MAIN
  imports INT
  imports BOOL
  syntax Pgm ::= mk(Int) | one(Int) | go(Int)
  syntax KItem ::= "again"
  configuration <T> <k> $PGM:Pgm </k> <a> 7 </a> <b> 7 </b> <r> 7 </r> </T>
  rule [mk]: <k> mk(_) => .K ... </k> <a> _ => !_A:Int </a> <b> _ => !_B:Int </b>
  rule <k> one(_) => again ... </k> <a> _ => !_A:Int </a>
  rule <k> again => .K ... </k> <b> _ => !_B:Int </b>
  rule [div]: <k> go(_) => .K ... </k> <r> _ => 10 /Int !_A:Int </r> <b> _ => !_B:Int </b>
  rule <k> go(_) => .K ... </k>
endmodule
"#;

/// GAP's classes (`docs/compatibility.md`, "Implementation-chosen hook values"): a Float
/// rounding, and the values and `\bottom`s of hooks outside their described domains, each probe
/// beside a control on which the value is determined; and the values the amendments AM-1, AM-2
/// and AM-3 of `docs/amendments.md` determine, as controls. A `\bottom` probe reaches the pick as
/// a step's result (`dec`, `add`), and as an operand a decided `#if` discards, whose
/// definedness alone is read (`skipd`, a `suspend`ed evaluation). `upd` and `skip` read
/// `Base2String` in a radix outside `2..36`: a `LIST` update off its range is no class but the
/// parameter list-off-range (kk:t356-list-off-range), a reading no seed changes. Moved: `upd(1)`
/// and `skip(1)` were `outside-domain` probes; `Base2String` at radix 1 has no value in every
/// model (kk:t466-string-int-conversions-off-syntax (6), settled), so they are controls, and
/// `skipd` reads `decodeBytes` off its encoding as the discarded operand instead. Moved:
/// `ordChar` off one code point (`ord`, and `cnd`, the condition whose rule gives way to its
/// `owise` rule) has no value, kk:t174-chr-off-range settled (before CHRROWS a registry row), and
/// `replaceAtBytes` (`rpl`) no longer has an `outside-domain` region: at a negative index whose
/// end is an index it is the parameter bytes-negative-start
/// (kk:t447-replaceat-memset-negative-start, default `no-value`, which a default-mode run takes
/// and records; it was refused while the entry had no registry row, then stopped while the
/// parameter was undecided), and at the end bound it is the parameter replaceat-end-bound
/// (kk:t178-replaceat-end-bound); each stays as a control.
const GAP: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  imports STRING
  imports BYTES
  imports LIST
  imports K-EQUAL
  syntax String ::= Keccak256(Bytes) [function, hook(KRYPTO.keccak256)]
                  | ECDSAPubKey(Bytes) [function, hook(KRYPTO.ecdsaPubKey)]
  syntax Bytes ::= Keccak256raw(Bytes) [function, hook(KRYPTO.keccak256raw)]
                 | ECDSARecover(Bytes, Int, Bytes, Bytes) [function, hook(KRYPTO.ecdsaRecover)]
  syntax G1Point ::= g1(Int, Int)
  syntax G1Point ::= BN128Add(G1Point, G1Point) [function, hook(KRYPTO.bn128add)]
  syntax Pgm ::= kec(Bytes) | kraw(Bytes) | s2b(String) | b2s(Bytes) | enc(String) | i2f(Int)
               | rnd(Float) | f2i(Float) | rt(Float, Int) | fl(Float) | flinf(Float) | rec(Int)
               | pub(Bytes) | sub(Int) | fnd(Int) | rpl(Int) | ord(String) | upd(Int)
               | dec(Bytes) | cnd(String) | skip(Int) | skipd(Bytes) | add(Int, Int)
               | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule kec(B) => done(Keccak256(B))
  rule kraw(B) => done(Keccak256raw(B))
  rule s2b(S) => done(String2Bytes(S))
  rule b2s(B) => done(Bytes2String(B))
  rule enc(S) => done(encodeBytes("UTF-8", S))
  rule i2f(I) => done(Int2Float(I, 24, 8))
  rule rnd(F) => done(roundFloat(F, 24, 8))
  rule f2i(F) => done(Float2Int(F))
  rule rt(F, N) => done(rootFloat(F, N))
  rule fl(F) => done(floorFloat(F))
  rule flinf(F) => done(floorFloat(F /Float 0.0))
  rule rec(V) => done(ECDSARecover(b"", V, b"", b""))
  rule pub(B) => done(ECDSAPubKey(B))
  rule sub(I) => done(substrString("abc", I, I))
  rule fnd(I) => done(findString("abc", "a", I))
  rule rpl(I) => done(replaceAtBytes(b"\x01\x02\x03", I, b"\x00\x00"))
  rule ord(S) => done(ordChar(S))
  rule upd(I) => done(Base2String(1, I))
  rule dec(B) => done(decodeBytes("UTF-8", B))
  rule cnd(S) => done(1) requires ordChar(S) ==Int 0
  rule cnd(_) => done(2) [owise]
  rule skip(I) => done(#if true #then 1 #else lengthString(Base2String(1, I)) #fi)
  rule skipd(B) => done(#if true #then 1 #else lengthString(decodeBytes("UTF-8", B)) #fi)
  rule add(X, Y) => done(BN128Add(g1(0, 0), g1(X, Y)))
endmodule
"#;

/// Open values inside an operand a decided `#if` discards, whose definedness alone is read (a
/// `suspend`ed evaluation, `k_rust_backend::path_facts`): `substrString` of an empty range
/// strictly inside its string (`outside-domain`, defined in every model: the symbol is
/// `total`), a failed `ECDSARecover` (`outside-domain` at a partial symbol, which a model may
/// leave undefined), and `replaceAtBytes` at a negative start at a symbol `RA` declared `total`
/// (the open point bytes-negative-start, kk:t447-replaceat-memset-negative-start, default
/// `no-value`, which the `total` declaration excludes, so k-rust takes no reading and computes
/// no value: the application is a defined value left unevaluated; it was an undescribed
/// `\bottom`, no model at a `total` symbol, then refused while the entry had no registry row,
/// then left with no reading while the parameter was undecided), discarded (`rs`) and as a
/// step's result (`ra`).
const SUSPENDED: &str = r#"
module MAIN
  imports INT
  imports STRING
  imports BYTES
  imports K-EQUAL
  syntax Bytes ::= ECDSARecover(Bytes, Int, Bytes, Bytes) [function, hook(KRYPTO.ecdsaRecover)]
                 | RA(Bytes, Int, Bytes) [function, total, hook(BYTES.replaceAt)]
  syntax Pgm ::= ss(Int) | sr(Int) | rs(Int) | ra(Int) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule ss(I) => done(#if true #then 1 #else lengthString(substrString("abc", I, I)) #fi)
  rule sr(V) => done(#if true #then 1 #else lengthBytes(ECDSARecover(b"", V, b"", b"")) #fi)
  rule rs(I) => done(#if true #then 1 #else lengthBytes(RA(b"\x01\x02\x03", I, b"\x00\x00")) #fi)
  rule ra(I) => done(RA(b"\x01\x02\x03", I, b"\x00\x00"))
endmodule
"#;

/// The class the chooser leaves at k-rust's value, with its reason
/// (`k_rust_backend::choice_sampling`): a literal's element (`literal`, a machine integer its
/// width cannot hold: fixed when the definition is loaded); and `String2Token` of a text naming
/// no element of its sort, the open point string-to-token-no-element
/// (kk:t529-string2token-hooked-sort), whose default `unnamed-element` a default-mode run
/// records, leaving the application unevaluated, which no seed changes.
const EXEMPT: &str = r#"
module MAIN
  imports INT
  imports FLOAT
  imports MINT
  imports STRING
  syntax Int ::= String2PInt(String) [function, hook(STRING.string2token)]
  syntax MInt{8} ::= m8() [function]
  syntax Pgm ::= inf(Int) | wide(Int) | tok(String) | done(KItem)
  configuration <k> $PGM:Pgm </k>
  rule [inf]: inf(_) => done(Infinity)
  rule [wide]: wide(_) => done(256p8)
  rule [m8]: m8() => 1p8
  rule tok(S) => done(String2PInt(S))
endmodule
"#;

/// A program of a definition, and the class whose probe or control it is.
struct Program {
    class: &'static str,
    source: &'static str,
    program: &'static str,
}

const fn program(class: &'static str, source: &'static str, program: &'static str) -> Program {
    Program {
        class,
        source,
        program,
    }
}

/// The console input of every run: `rd(3)` reads its three characters.
const CONSOLE: &[u8] = b"ABC";

/// Programs whose run reads a value of the class.
const POWER: &[Program] = &[
    program("fresh-name", PROBES, "sub(lam(y, app(x, y)), 1, x)"),
    program("fresh-association", FRESH, "mk(3)"),
    program("float-rounding", GAP, "f2i(2.5)"),
    program("outside-domain", GAP, "rec(29)"),
    program("outside-domain", GAP, r#"pub(b"")"#),
    program("outside-domain", GAP, "rt(-4.0, 2)"),
    program("outside-domain", GAP, "add(1, 3)"),
    program("outside-domain", GAP, r#"dec(b"\xff")"#),
    program("outside-domain", GAP, r#"skipd(b"\xff")"#),
];

/// Programs whose run reads the open point collection-member-order, labelled by the class the
/// chooser counts its sampled value under. (Moved from [`POWER`]: they were the marks `order`
/// and `item`.)
const OPEN_POINT_PROBES: &[Program] = &[
    program("order", PROBES, "keys(1)"),
    program("order", PROBES, "vals(1)"),
    program("order", PROBES, "s2l(1)"),
    program("item", PROBES, "choiceMap(1)"),
    program("item", PROBES, "choiceSet(1)"),
];

/// Programs beside each probe whose value of the class is determined, and programs whose value
/// the console contract (`console`) or an amendment (`AM-<n>`) determines, labelled by that text.
/// GAP A2: the class-labelled controls include the conversions, the inexact root and the
/// roundings to an integer the amendments determine (`docs/amendments.md`, AM-4 to AM-6; K5's
/// probes of `float-rounding` and `outside-domain`), and the `Infinity` lexeme (AM-8; K5's
/// exempted `literal` probe). GAP A3: the roots in a positive degree of a NaN, a zero, and an
/// odd one of a negative value (AM-11).
const CONTROLS: &[Program] = &[
    program("collection-member-order", PROBES, "keysOne(1)"),
    program("collection-member-order", PROBES, "choiceOne(1)"),
    // `minFloat` over two formats (kk:t821-float-max-min-formats): the selected operand at
    // values that differ, and at one value (`mixed(2.0f)`, moved from the probes, class
    // float-destination, since removed) one of the two data, unnamed, left unevaluated, which
    // no seed picks.
    program("float-max-min-formats", PROBES, "mixed(0.5)"),
    program("float-max-min-formats", PROBES, "mixed(0.1f)"),
    program("float-max-min-formats", PROBES, "mixed(2.0f)"),
    // Moved from the probes, where it was the mark `nan-sign`: `signFloat` of a NaN is the
    // decided point nan-literal-sign, whose default `one-positive-nan` a default-mode run
    // records, no class, which no seed changes.
    program("float-nan-literal-identity", PROBES, "nan(0.0)"),
    program("float-zero-literal-sign", PROBES, "sg(-0.0)"),
    // Moved from the probes, where `b2s(255)` was `letter-case`: Base2String's letter case is
    // the open point base2string-letter-case, whose `lowercase` a default run takes and records,
    // and which no seed changes; `b2s(9)` holds no letter digit and reads nothing.
    program("base2string-letter-case", PROBES, "b2s(255)"),
    program("base2string-letter-case", PROBES, "b2s(9)"),
    // `minFloat` of a format's two zeros (`mz(0.0)`, moved from the probes, class signed-zero,
    // since removed) is a zero whose sign the text does not state, one datum of the two and no
    // open point (kk:t814-float-max-min-zero (4)), left unevaluated, which no seed picks; at a
    // nonzero value (`mz(1.0)`) the operand of smaller value (t814 (3), kk:t523-float-max-min).
    program("float-max-min-zero", PROBES, "mz(0.0)"),
    program("float-max-min-zero", PROBES, "mz(1.0)"),
    program("fresh-name", PROBES, "sub(app(x, x), 1, x)"),
    program("console", PROBES, "rd(3)"),
    program("console", PROBES, "rd(1)"),
    program("fresh-association", FRESH, "one(3)"),
    // The byte conversions were the open point bytes-string-char-map, whose `latin1` a default
    // run took and recorded; KCore dropped the row when kk:t461-bytes-string-char-map settled at
    // latin1, which krust computes reading nothing, no class, and which no seed changes.
    program("kk:t461-bytes-string-char-map", GAP, r#"s2b("\xe9")"#),
    program("kk:t461-bytes-string-char-map", GAP, r#"b2s(b"\xc3\xa9")"#),
    program("AM-1", GAP, r#"enc("\xe9")"#),
    program("AM-2", GAP, r#"kec(b"")"#),
    program("AM-2", GAP, r#"kraw(b"")"#),
    program("AM-3", GAP, "add(1, 2)"),
    // Moved from the probes or from AM-7's controls: open points, which no seed changes
    // (kk:t178-replaceat-end-bound, kk:t447-replaceat-memset-negative-start,
    // kk:t174-chr-off-range). `rpl(-1)` was a refusal, labelled `t447`, while its entry had no
    // registry row, then a stop while bytes-negative-start was undecided; its default run now
    // takes `no-value`, records it, and has no successor (t447 no-value: recorded), which no
    // seed changes. Moved: `ord("ab")` and `cnd("ab")` were labelled by kk:t174's registry
    // row; the entry settled, `ordChar("ab")` has no value, determined, and they are labelled
    // by the entry (cause: CHRROWS).
    program("replaceat-end-bound", GAP, "rpl(1)"),
    program("bytes-negative-start", GAP, "rpl(-1)"),
    program("kk:t174-chr-off-range", GAP, r#"ord("ab")"#),
    program("kk:t174-chr-off-range", GAP, r#"cnd("ab")"#),
    // Moved from the probes, where they were `outside-domain`: `sub(1)`, an empty range strictly
    // inside, reads `empty-range` of substr-empty-range-inside (KCore's row of
    // kk:t171-substr-empty-range), recorded and no class. `fnd(-1)` read `rest` of
    // find-negative-index; KCore's rel51 dropped the row, kk:t184-find-negative-index settled at
    // the search from 0, which krust computes reading nothing, no class.
    program("substr-empty-range-inside", GAP, "sub(1)"),
    program("kk:t184-find-negative-index", GAP, "fnd(-1)"),
    program("float-rounding", GAP, "i2f(3)"),
    program("float-rounding", GAP, "f2i(2.4)"),
    program("float-rounding", GAP, "rt(4.0, 2)"),
    program("float-rounding", GAP, "i2f(16777217)"),
    program("float-rounding", GAP, "i2f(0)"),
    program("float-rounding", GAP, "rnd(0.1)"),
    program("float-rounding", GAP, "rt(2.0, 3)"),
    program("outside-domain", GAP, "rt(-8.0, 3)"),
    program("outside-domain", GAP, "rt(0.0, 2)"),
    program("outside-domain", GAP, "rt(NaN, 2)"),
    program("outside-domain", GAP, "fl(1.5)"),
    program("outside-domain", GAP, "fl(0.5)"),
    // flinf(1.0), floorFloat(1.0 /Float 0.0), is no control since the t143 rows: the quotient is
    // float-zero-divisor's point and the floor of an infinity float-floor-infinity's, each a
    // recorded registry reading (signed-limits), not a determined value.
    program("literal", EXEMPT, "inf(0)"),
    // Moved from the exempt programs, where it was an `outside-domain` mark the chooser had no
    // other value for: it reads `unnamed-element` of string-to-token-no-element, recorded and no
    // class.
    program("string-to-token-no-element", EXEMPT, r#"tok("x")"#),
    program("outside-domain", GAP, "sub(0)"),
    program("outside-domain", GAP, "fnd(0)"),
    program("outside-domain", GAP, "rpl(0)"),
    program("outside-domain", GAP, r#"ord("a")"#),
    program("outside-domain", GAP, "upd(10)"),
    program("outside-domain", GAP, r#"cnd("a")"#),
    program("outside-domain", GAP, "skip(10)"),
    program("outside-domain", GAP, r#"skipd(b"a")"#),
    // Moved from the probes, where they were `outside-domain`: `Base2String(1, 1)` has no value
    // in every model (kk:t466-string-int-conversions-off-syntax (6), point
    // base2string-radix-off-range, settled), so the step of `upd(1)`, and of `skip(1)`, whose
    // discarded operand is undefined, has an undefined result in every model, which no seed
    // changes.
    program("kk:t466-string-int-conversions-off-syntax", GAP, "upd(1)"),
    program("kk:t466-string-int-conversions-off-syntax", GAP, "skip(1)"),
];

// No program reads a site the chooser exempts, so no exempt-program list is kept: `tok("x")`, the
// last, is a control since string-to-token-no-element (above). `wide(0)` reads a
// machine-integer literal its width cannot hold, which is no chosen value but the reading
// `residue` of the parameter mint-literal-out-of-range (`k_rust_backend::literal`).

const SEEDS: [u64; 3] = [1, 2, 3];

/// What a run gives: its leaves, as the set of (state, halt reason), the classes of the run's
/// list of implementation-chosen values, and the readings its leaves record.
#[derive(Debug, PartialEq, Eq)]
struct Run {
    leaves: BTreeSet<(String, String)>,
    classes: BTreeSet<&'static str>,
    readings: BTreeSet<(&'static str, &'static str)>,
}

/// Compile `source` (main and syntax module `MAIN`) with the prelude and assemble the initial
/// configuration whose `$PGM` is `program` at sort `Pgm`.
fn compile(source: &str, program: &str) -> (String, Pattern) {
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("test.k", source),
        "MAIN",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            ..CompilationBackend::Rust.load_options()
        },
    )
    .unwrap();
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap();
    let frontend = loaded.into_definition();
    let grammar = ProgramGrammar::new(&frontend).unwrap();
    let mut assembler =
        ConfigurationAssembler::new(&grammar, "MAIN", "MAIN", &artifacts.configuration_variables);
    assembler.program(&Sort::new("Pgm"), program).unwrap();
    (
        artifacts.definition_kore,
        assembler.finish().unwrap().pattern,
    )
}

/// Per class name, the open values the chooser's sites took (`choice_sampling::take_counts`).
type Taken = BTreeMap<&'static str, u64>;

/// The open values taken while compiling, and while running.
#[derive(Debug, Default)]
struct Choices {
    compile: Taken,
    run: Taken,
}

/// Compile and run `program` with the console [`CONSOLE`], inside `seed`'s scope when there is
/// one.
fn run(program: &Program, seed: Option<u64>) -> Run {
    run_counting(program, seed).0
}

/// [`run`], and the open values the chooser took.
fn run_counting(program: &Program, seed: Option<u64>) -> (Run, Choices) {
    let go = || {
        choice_sampling::take_counts();
        let (kore, initial) = compile(program.source, program.program);
        let mut backend = Backend::new(&kore, "MAIN", BackendOptions::DEFAULT).unwrap();
        let definition = backend.select_definition(None).unwrap();
        let pattern = definition
            .admit_unverified(&initial, &[])
            .internalize_pattern()
            .unwrap();
        let compile = choice_sampling::take_counts();
        let result = execute_with_io_state(
            &definition,
            pattern,
            ExecutionOptions {
                evaluation: EvaluationMode::Execution,
                ..ExecutionOptions::default()
            },
            ExecutionIoState::new(CONSOLE.to_vec()),
        );
        let choices = Choices {
            compile,
            run: choice_sampling::take_counts(),
        };
        let run = Run {
            leaves: result
                .leaves
                .iter()
                .map(|leaf| {
                    (
                        format!("{:?}", leaf.pattern),
                        format!("{:?}", leaf.halt_reason),
                    )
                })
                .collect(),
            classes: result
                .implementation_chosen_values
                .iter()
                .map(|value| value.class.name())
                .collect(),
            readings: result
                .leaves
                .iter()
                .flat_map(|leaf| leaf.readings())
                .map(|reading| (reading.parameter, reading.reading))
                .collect(),
        };
        (run, choices)
    };
    match seed {
        Some(seed) => choice_sampling::with_seed(NonZeroU64::new(seed).unwrap(), go),
        None => go(),
    }
}

/// Every probe's default run lists its class's mark, takes no value under no seed, and some seed
/// gives the probe other leaves and takes a value of the class: the chooser reaches the class's
/// computing site.
#[test]
fn every_class_probe_reads_a_mark_and_some_seed_changes_it() {
    // Every probe is run and the ones no seed changes are reported together.
    let mut unchanged = Vec::new();
    for probe in POWER {
        let context = format!("{} ({})", probe.program, probe.class);
        let (default, unseeded) = run_counting(probe, None);
        assert!(!default.leaves.is_empty(), "{context}: {default:#?}");
        assert!(
            default.classes.contains(probe.class),
            "{context}: the default run lists the class: {default:#?}"
        );
        assert!(
            unseeded.compile.is_empty() && unseeded.run.is_empty(),
            "{context}: no value is taken without a seed: {unseeded:?}"
        );
        let mut changed = false;
        let mut taken = false;
        for seed in SEEDS {
            let (seeded, choices) = run_counting(probe, Some(seed));
            changed |= seeded.leaves != default.leaves;
            taken |=
                choices.compile.contains_key(probe.class) || choices.run.contains_key(probe.class);
        }
        if !(changed && taken) {
            unchanged.push(format!(
                "{context}: changed {changed}, taken {taken}, default {default:?}"
            ));
        }
    }
    assert!(
        unchanged.is_empty(),
        "probes that no seed changes, or whose class no seed takes a value of: {unchanged:#?}"
    );
}

/// Every probe of collection-member-order (kk:t451-collection-member-order): its unseeded run
/// records the reading `value-order` and lists no mark, and takes no value; some seed gives it
/// other leaves and takes a value of the probe's class; and no seeded run records a reading or a
/// mark, since the chooser's per-application member or listing is no `value-order`.
#[test]
fn a_seeded_run_at_collection_member_order_records_no_value_order() {
    let value_order = BTreeSet::from([("collection-member-order", "value-order")]);
    let mut unchanged = Vec::new();
    for probe in OPEN_POINT_PROBES {
        let context = format!("{} ({})", probe.program, probe.class);
        let (default, unseeded) = run_counting(probe, None);
        assert!(!default.leaves.is_empty(), "{context}: {default:#?}");
        assert!(default.classes.is_empty(), "{context}: {default:#?}");
        assert_eq!(default.readings, value_order, "{context}: {default:#?}");
        assert!(
            unseeded.compile.is_empty() && unseeded.run.is_empty(),
            "{context}: no value is taken without a seed: {unseeded:?}"
        );
        let mut changed = false;
        let mut taken = false;
        for seed in SEEDS {
            let (seeded, choices) = run_counting(probe, Some(seed));
            assert!(
                seeded.readings.is_empty() && seeded.classes.is_empty(),
                "{context}: seed {seed} records: {seeded:#?}"
            );
            changed |= seeded.leaves != default.leaves;
            taken |= choices.run.contains_key(probe.class);
        }
        if !(changed && taken) {
            unchanged.push(format!("{context}: changed {changed}, taken {taken}"));
        }
    }
    assert!(unchanged.is_empty(), "{unchanged:#?}");
}

/// Every control's default run has an empty list, and every seed gives it the same leaves and
/// list and takes no value while running: the chooser takes only values the definition leaves
/// open. (Compiling `FRESH` takes associations, of its rules with two names, which the control's
/// run does not apply.)
#[test]
fn no_seed_changes_a_control_probe() {
    for control in CONTROLS {
        let context = format!("{} ({} control)", control.program, control.class);
        let default = run(control, None);
        assert!(!default.leaves.is_empty(), "{context}: {default:#?}");
        assert!(
            default.classes.is_empty(),
            "{context}: the default run is unmarked: {default:#?}"
        );
        for seed in SEEDS {
            let (seeded, choices) = run_counting(control, Some(seed));
            assert_eq!(seeded, default, "{context}: seed {seed} changes the run");
            assert!(
                choices.run.is_empty(),
                "{context}: seed {seed}'s run takes {:?}",
                choices.run
            );
        }
    }
}

/// A value taken where only the application's definedness is read (an operand a decided `#if`
/// discards) is counted exactly where its mark is noted. Where every model defines the
/// application (`substrString`, `total`) the value does not reach the run's result, the mark is
/// dropped, and the chooser counts no value taken, so an unmarked run takes none. Where a model
/// may leave it undefined (a failed `ECDSARecover` at a partial symbol) the definedness read is
/// the pick: the run is marked and the value is counted. Where the application is at an open
/// point whose default the `total` declaration excludes (`replaceAtBytes` at a negative start,
/// bytes-negative-start, kk:t447-replaceat-memset-negative-start, default `no-value`), k-rust
/// takes no reading and computes no value: as a step's result (`ra(-1)`) the application is a
/// defined value left unevaluated, and discarded (`rs(-1)`) the declaration defines the operand;
/// nothing stops (moved: it was refused while the entry had no registry row, and `ra(-1)`
/// stopped at the point while the parameter was undecided; t447 no-value: recorded, excluded
/// here by the declaration). No seed takes an outcome, and the run is unchanged and unmarked.
#[test]
fn a_value_taken_where_only_definedness_is_read_is_counted_as_its_mark_is() {
    let cases = [
        (program("outside-domain", SUSPENDED, "ss(1)"), false),
        (program("outside-domain", SUSPENDED, "sr(29)"), true),
        (program("outside-domain", SUSPENDED, "rs(-1)"), false),
        (program("outside-domain", SUSPENDED, "ra(-1)"), false),
    ];
    let mut failures = Vec::new();
    for (case, marked) in &cases {
        let context = format!("{} ({})", case.program, case.class);
        let default = run(case, None);
        assert!(!default.leaves.is_empty(), "{context}: {default:#?}");
        if default.classes.contains(case.class) != *marked {
            failures.push(format!(
                "{context}: default marked != {marked}: {default:?}"
            ));
        }
        for seed in SEEDS {
            let (seeded, choices) = run_counting(case, Some(seed));
            if seeded != default {
                failures.push(format!(
                    "{context}: seed {seed} changes the run (leaves changed: {}, classes {:?})",
                    seeded.leaves != default.leaves,
                    seeded.classes
                ));
            }
            if choices.run.contains_key(case.class) != *marked {
                failures.push(format!(
                    "{context}: seed {seed} takes a value != {marked}: {:?}",
                    choices.run
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}
