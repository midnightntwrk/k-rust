# k-rust

Performance comparisons against pinned reference K builds are documented in
[`benchmarks/README.md`](benchmarks/README.md). `kbench` runs the benchmark registry (IMP, FUN and
the other tutorial languages, KEVM, KWASM, KMIR, KRS, and the programs that drove past
optimizations) and prints a fixed-format report of wall time, CPU time, and process-tree peak memory
against cached reference K measurements.

`k-rust` is a Rust implementation of the [K Framework](https://kframework.org/). It parses K
definitions and programs, runs the frontend checking and lowering pipeline, emits KORE artifacts,
and includes an in-process symbolic backend.

The documentation site in [`docs-site/`](docs-site/README.md) publishes KRS's tour and reference and
k-rust's [compatibility contract](docs/compatibility.md) and [fuzzing guide](docs/fuzzing.md), mirrored by `docs-site/scripts/sync-k-rust.py`
(`bun run --cwd docs-site sync:snippets` after editing it).

[`krs/`](krs/README.md) holds KRS, a Rust-shaped language for authoring K semantic definitions
that lowers natively through these crates. Its crates are members of this workspace, so a change
to `k-rust` builds, lints, and tests KRS with it, and updates KRS in the same commit when it
affects KRS.

[`kink/`](kink/README.md) holds kink, semantic mutation testing and execution pattern matching
for K definitions, built on these crates (developed as the repository k-in-k2 and merged with its
history). Its crates are members of this workspace, so `cargo nextest run --workspace` runs kink's
light tier, whose drift pins fail when a k-rust passage or source kink rests on moves; its kink and
heavy tiers run with `kink/scripts/kink-tier.py` (the `kink` and `kink-heavy` entries of
`scripts/gates.toml`). [`kink/README.md`](kink/README.md) is kink's user guide (running the
corpus loop over a K definition with `kink-flow`) and says how to run the tiers, and
[`kink/trust.md`](kink/trust.md) says what a kill trusts. For a KRS specification, `krs kink`
runs the same loop over a KRS package; the docs-site guide "Mutation testing a KRS
specification" (`docs-site/src/pages/verification/mutation-testing.mdx`) teaches it.

[`k2lean/`](k2lean/README.md) holds k2lean, which generates a Lean 4 library from a definition krust
compiles (its sorts, functions, rules and proved K equations) and proves preserved invariants over
it. Its generator is a member of this workspace; its Lean libraries, demos and regression gate
(the `k2lean-light` and `k2lean-heavy` entries of `scripts/gates.toml`) are under `k2lean/`.

[`kcore/`](kcore/kcore-spec/README.md) holds KCore, a Lean 4 semantics of the fragment of K a
kompiled KORE text is read into, with soundness and completeness of its rewrite step against the
text's matching-logic theory (`kcore/kcore-spec`, its two path dependencies `kcore/aml-port` and
`kcore/kore-lean`, the review cone `kcore/core-cone.txt` and the design notes `kcore/designs/`).
It is work in progress: several headline statements still carry named hypotheses that later work
discharges.

## Running examples

Exercise Z3-backed parametric sort inference with the installed CLI:

```console
krust kast examples/z3-inference.k \
  --module Z3-INFERENCE \
  --sort Box \
  --expression 'box(same(1))' \
  --no-prelude
```

The result should contain an `Int` token below `same`, showing that Z3 inferred the concrete sort:

```text
box(same(#token("1","Int")))
```

This example only parses the term.
Compiling the same term in a rule with `kcompile` or as a program with `krun` rejects `same{Int}`: its applications build values with their own root, while `Int` has domain values.

Compile and execute a small rewriting definition with the in-process backend:

```console
krust krun examples/rewrite.k \
  --main-module REWRITE \
  --sort State \
  --expression a
```

The final `<k>` cell contains `Lblb{}()`.

Exercise the pinned backend's concrete List-unification scenario through the full frontend and
in-process backend:

```console
krust krun examples/list-unification.k \
  --main-module LIST-UNIFICATION \
  --sort Val \
  --expression test1
```

The final `<k>` cell contains `Lblsuccess...`, and both List cells contain `x`, `y`, and `z`.

Exercise associative-commutative Map matching with a framed remainder:

```console
krust krun examples/map-framing.k \
  --main-module MAP-FRAMING \
  --sort Val \
  --expression a
```

The final `<store>` cell contains only the `b |-> 2` and `c |-> 3` entries.

On macOS, verify that the default GitHub-release build does not dynamically load Z3:

```console
otool -L ~/.local/bin/krust
```

The output should contain only system libraries and no `libz3.dylib`.
Together with the inference example succeeding, this confirms that the default statically linked Z3 implementation was exercised.

## Status

The repository is a usable early implementation, not yet a universal drop-in replacement for
every K command-line workflow.

Implemented end to end:

- K outer syntax, Markdown/literate-K sources, recursive `requires`, imports, source spans, syntax
  declarations, configurations, and rule-like bubbles.
- A portable agenda-driven Earley parser whose packed forest is built during completion, with K's scanner winner rules, layout, priorities,
  associativity, records, user lists, casts, cells, ambiguity factoring, and sort inference.
- Native Z3-backed ambiguous and parametric inference by default, with a portable non-Z3 subset.
- KAST text and JSON v4; KORE text, JSON v1, binary KORE 1.0–1.2, ASTs, compact and pretty
  printers, and explicit syntax/KAST normalization.
- Definition catalogs, import resolution (import DAG on petgraph), structural checks, configuration expansion, the ordered 39-stage backend lowering pipeline, and sort injections; catalogs use linear grouping after equivalence dedup.
- KORE generation through declarations, generated axioms, and per-rule emission with the `owise` priority predicate for ordinary rules, claims, equations, functions, `owise`, macros, aliases,
  reachability claims, subsorts, overloads, algebraic axioms, no-confusion, and no-junk.
- In-process concrete and symbolic execution, `ONE`/`FINAL`/`STAR`/`PLUS` reachability search,
  simplification, implication and reachability checks, builtin collections, Z3
  satisfiability/validity queries, and satisfying-model extraction.
- Native `krust kast`, `krust kcompile`, `krust kore-exec`, `krust kore-simplify`,
  `krust kore-get-model`, `krust kore-implies`, `krust kore-match-disjunction`, and experimental
  `krust krun` and `krust kprove` commands.
- Bundled builtin sources pinned to K v7.1.337, so an installed CLI does not require a separate K
  source checkout; the lines k-rust changes in them are marked and stated in
  [docs/amendments.md](docs/amendments.md). Explicit sources always take precedence.
- Native, portable, and `wasm32-unknown-unknown` build gates.

The frontend implementation lives in the `k-rust` crate, with shared KORE syntax and serialization
in `k-rust-kore` so the in-process backend can consume the same representation without depending on
frontend internals. K token regexes (syntax, parsing, printing, and the checks that need no
definition) live in the dependency-free `k-rust-regex` crate, re-exported as
`k_rust::definition::regex`, so proc macros and WebAssembly tools can validate them without building
the frontend. The values of builtin tokens (domain kinds, literal validation, the canonical text of
`Int`, `MInt` and `Float` values, `String` and `Bytes` unquoting, and the value a token denotes)
live in `k-rust-domain`, which needs only big-integer arithmetic: the backend builds every domain
value with it, and KRS compares its builtin tokens by it without building the frontend. Thin `k-rust-napi` and `k-rust-wasm` crates expose the host-independent APIs to
native Node.js and portable WebAssembly respectively.
A Rust host embeds the in-process backend through `k_rust::backend`, which re-exports the cancellation surface; the backend types its signatures carry are named through `k_rust::k_rust_backend`, so the host needs no separate `k-rust-backend` dependency.

## Install and build

Each GitHub release ships two archives per target (Linux and macOS, x86-64 and AArch64), built from the tagged commit: `k-rust`, holding `krust`, and `k-rust-fuzz`, holding `krust-fuzz`, which `krust fuzz` runs.
Each has a shell installer, `k-rust-installer.sh` and `k-rust-fuzz-installer.sh`, that installs its executable into `$XDG_BIN_HOME` or `~/.local/bin`; install both from the same release, so that `krust-fuzz` lands beside `krust` and was built from the same k-rust sources (`krust fuzz` refuses a `krust-fuzz` of another build).

The native frontend enables statically linked Z3 support by default.
Z3 is downloaded from its official GitHub release rather than compiled from source:

```console
cargo install --path crates/k-rust
cargo install --path crates/k-rust-fuzz --features cli,z3-gh-release   # krust-fuzz, for `krust fuzz`
# or
cargo build --workspace --release --features k-rust-fuzz/cli
```

The Z3 binding does not call a `z3` executable or require a system Z3 installation in this default mode.
The upstream `z3-sys` build selects the release artifact at build time; this repository does not content-hash-pin that artifact.

Consumers that pin Z3 outside Cargo can select system linkage for the library or CLI:

```console
cargo build -p k-rust --no-default-features --features z3-inference
cargo build -p k-rust --no-default-features --features cli
```

System mode requires the development library and headers to be discoverable by the platform linker or `pkg-config`; a `z3` executable alone is insufficient.
It commonly links dynamically, so the selected library must also be discoverable at runtime.
The repository checks both system feature graphs and exercises a clean system-linked build with `scripts/z3-acquisition-check.sh`, which CI runs when a manifest, the lockfile, or one of the check's inputs changes, and every night.

The portable library subset disables native inference and floating-point folding:

```console
cargo build -p k-rust --no-default-features
cargo build -p k-rust-wasm --target wasm32-unknown-unknown
```

The portable subset includes the embedded standard prelude: loading it as an implicit source
(`builtin::embedded("prelude.md")`, for example through `load_structured`) needs no Z3 and gives
the same loaded definition and `definition.kore` as the native build, under either backend's
module exclusion. The CLI is deliberately native-only. A portable build returns a structured
`Z3InferenceRequired` error when a rule needs parametric sort inference or contains an ambiguous
forest the portable decision does not settle. Of the semantics the compatibility manifest
compiles, the portable build refuses none this way today and gives the native build's KORE for
every definition the native build compiles; the `build-agreement` entry of `scripts/gates.toml`
records that empty refusal set and fails when it changes.

## CLI

Compile a definition into backend KORE artifacts:

```console
krust kcompile definition.k \
  --main-module MAIN \
  --backend llvm \
  --output-directory definition-kompiled
```

`--backend rust` (the default; `haskell` remains an alias) selects the symbolic KORE dialect used
by the in-process Rust backend. Both modes write:

- `definition.kore`
- `syntaxDefinition.kore`
- `macros.kore`

On Linux, set `KRUST_RULE_PARSE_CACHE` to a trusted directory outside the output directory to reuse successful rule parses across fresh `krust kcompile` invocations.
The cache is off by default and bypassed for checked inference and ambiguity listings.
An unidentified build or solver, an inaccessible cache or a damaged entry falls back to parsing.
The directory contains source-derived data and has no automatic eviction. It can be deleted at any time.

An ordinary successful Rust definition compilation also publishes a versioned runnable artifact in the output directory.
Run it without reopening or transforming the source definition:

```console
krust krun --definition definition-kompiled --sort Exp --expression '1 + 2'
krust krun --definition definition-kompiled --sort Exp program.exp --depth 1000
```

The artifact records its main and syntax modules, configuration variables, frontend and execution definitions, rewrite order, and Rust KORE payload.
`krun` validates its version, backend, completeness, and SHA-256 payload identities before execution.
Recompile the directory when validation fails.
The files inside the directory are private implementation details; compatibility is provided through the `kcompile` and `krun` CLI and library interfaces.
`--emit-json` remains the opt-in external KAST JSON output and is independent of the runtime payload.
`krust fuzz --definition definition-kompiled --program program.exp --campaign holes.toml --reach-rule MAIN.rule` crafts input values that make the program reach a target; it runs the `krust-fuzz` executable, which releases ship beside `krust` ([Install and build](#install-and-build); [crates/k-rust-fuzz/README.md](crates/k-rust-fuzz/README.md#command-line)). The Node-API and WebAssembly packages run the same campaigns in-process with `runFuzzCampaign`. [docs/fuzzing.md](docs/fuzzing.md) is the user guide to `krust fuzz` and kink's `kink-flow fuzz`: marking holes, choosing a template, killing a mutant, reaching a rule, hitting a pattern, and reading and replaying the result.

Generate an executable parser or a shared library for the `$PGM` sort through the system Bison, Flex, and C compiler:

```console
krust kcompile definition.k --main-module MAIN --gen-bison-parser -o definition-kompiled
krust kcompile definition.k --main-module MAIN --gen-glr-bison-parser --bison-parser-library -o definition-kompiled
```

The shared-library form installs `libparser_<Sort>_<Module>` with the platform extension and a relative `parser_PGM` link.
A generated parser reads each user list element after element, so a list's length does not grow its stack (`--bison-stack-max-depth`); each program gets the term krust's in-process parser gives it, and K's `--bison-lists` is not accepted ([compatibility](docs/compatibility.md#generated-parser-list-recursion)).

Prepare semantics once, then prove new specifications against that parsed definition:

```console
krust kcompile semantics.k --main-module SEMANTICS --for-proving -o semantics-kompiled
krust kprove spec.k --compiled-definition semantics-kompiled \
  --main-module SPEC --definition-module SEMANTICS
```

This reuses parsed semantics without reopening their source files. The new specification is
parsed, then compiler passes run on the combined definition. It is not yet a fully incremental
compiler: those passes still process the semantics AST.

To move specification compilation outside repeated proofs as well:

```console
krust kcompile spec.k \
  --compiled-definition semantics-kompiled \
  --main-module SPEC \
  --definition-module SEMANTICS \
  --for-proving \
  --output-directory spec-kompiled
```

`--definition-module` defaults to the main module and is only needed when the specification
imports the module that owns the configuration. Omit `--compiled-definition` to compile the
specification and its source dependencies together. `--for-proving` selects all-path semantics
for bare claims and writes, alongside the KORE files, `parsed.json`, the parsed definition as
`KRUST-PROVENANCE` in `parsed.provenance.json`, and a versioned `krust.json` manifest that names
that file and records source identities. Later specifications reuse the parsed AST from
`parsed.provenance.json`, which keeps every sentence (KAST JSON has no context-alias node) and the
source table of its spans; `parsed.json` is the KAST interchange artifact and is not read back.
A bundle whose manifest names no such file was prepared by an older `krust` and is rejected.
Keep the bundle together and rebuild it when its semantics change; source freshness is not
automatically checked. Source identities currently refer to their original absolute locations.
Library consumers read `parsed.json` with `k_rust::definition::json::from_str`, which rejects the bodiless
`badsentence` a context alias leaves there; `from_str_omitting_unrepresentable` instead returns
the rest of the definition with the wire position of each omitted sentence, for inspection only.
`module_list_from_str` reads a KAST JSON `KFlatModuleList`, such as a claim module and the
modules it adds to a definition.

Parse a concrete program as textual KAST or KAST JSON v4:

```console
krust kast definition.k --module MAIN --sort Exp --expression '1 + 2'
krust kast definition.k --module MAIN --sort Exp program.exp --output json
```

The JSON is pretty-printed with two spaces per level and each line's indentation capped at 100
spaces, so its size is linear in the program however deep its term nests (a statement list nests
one level per statement); KORE JSON pretty-prints the same way.

In the Rust API, the legacy `ProgramParser::parse` omits source spans, while `parse_program` records the caller-provided `SourceId` in term spans.

Write a standalone executable parser for an explicitly selected module and sort:

```console
krust kast definition.k --module MAIN --sort Exp --gen-parser parser_Exp_MAIN
```

`--gen-glr-parser` selects GLR generation and `--bison-stack-max-depth` sets the generated parser's stack bound.
Printing the parsed term recurses once per level of nesting on the C stack, so a deep enough term ends in a segmentation fault under the default stack limit.

Execute a concrete program using the in-process Rust backend:

```console
krust krun definition.k --main-module MAIN --sort Exp --expression '1 + 2'
krust krun definition.k --main-module MAIN --sort Exp program.exp --depth 1000
```

The source positional and `--definition DIR` select mutually exclusive input modes.
The compiled-directory mode takes its module identities and parser data from the artifact and performs no source loading or compiler transforms.

`-c NAME=VALUE` binds the configuration variable `$NAME` to `VALUE` parsed at its declared sort.
`--config-file NAME=PATH` binds it to the file's whole contents, which must be UTF-8, read byte for byte with nothing trimmed, and parsed as a `-c` value is; it carries a value longer than Linux's 128 KiB limit on one command-line argument.
Both flags may be repeated, and a name bound more than once, by either flag, is an error.
`-c` takes no `@PATH` form: a value may begin with `@`.
In the Rust API, `kompile::ConfigurationAssembler` builds the same `initGeneratedTopCell` pattern from a frontend definition, its main and syntax modules, and the declared variable sorts, without the CLI (it is available in the portable build).
It parses the program with the syntax module.
It parses a variable with its cell's `parser` module, or without one, with `STRING-SYNTAX` for a `String` `$IO` or `$STDIN`; any other variable is input as a program is, so it is parsed with the syntax module first wherever that module has the variable's sort (or the sort is `K` or `KItem`), then with the main module, and with the main module alone otherwise ([Configuration variable text](docs/compatibility.md#configuration-variable-text)).
It then expands macros, adds sort injections, and converts tokens with the hooks of the module that parsed them:

```rust
let grammar = ProgramGrammar::new(&frontend_definition)?;
let mut assembler = ConfigurationAssembler::new(&grammar, "MAIN", "MAIN-SYNTAX", &variables);
assembler.program(&Sort::new("Pgm"), program_text)?;
assembler.bind("ENV", env_text)?;
assembler.bind_stream_defaults(false, false, || Ok::<_, ConfigurationError>(input_bytes))?;
let initial = assembler.finish()?;
```

Errors are `ConfigurationError` values with structured fields. Reuse one `ProgramGrammar` and one assembler per definition: parsers and the macro expander are built on first use and kept, and `finish` leaves the assembler empty for the next configuration.

Pass `--output captured` to emit only a completed program's buffered stdout bytes:

```console
printf 'input\n' | krust krun definition.k --main-module MAIN --sort Pgm program.pgm --output captured
```

This explicit batch mode selects `--io off`, reads standard input to end of file into `$STDIN`, and suppresses KORE rendering.
It succeeds only when ordinary execution produces exactly one complete unconstrained terminal leaf containing exactly one stdout stream buffer.
Bottom, residual constraints, multiple leaves, malformed stream state, search, `--pattern`, and an explicit `--io on` are errors.
The default `--output kore` behavior remains unchanged.

Execution follows one successor per step by default (`--strategy any`: the first rule, by
priority then definition order, that gives the configuration a defined result, where a rule
whose result is undefined still blocks the lower priorities; the choice among equal-priority
rules is unspecified, see
[Search results](docs/compatibility.md#search-results)), so a `strict` production with
several unevaluated arguments is heated in one order, not every order. Pass `--strategy all` to
explore every applicable rule (kore-exec's default, and the mode every `--search-*` run uses), and
`--execute-to-branch` to return the configuration at the first branch point instead. Pass
`--breadth N` to cap the live frontier: when the bound is exceeded, execution returns the leaves
reached so far and the live frontier as breadth-bound leaves, while search reports that it is incomplete.

Bounded execution, search, and proof operations allow 100 simplifier iterations per step by default.
The bound counts simplification-rule, builtin, and symbolic rewriting; determined ground function evaluation (a function equation on a variable-free argument with no residual condition) runs to its value, bounded only by the step deadline (`--step-timeout`), cancellation or Ctrl-C, and the thread's stack, whose exhaustion is a typed error.
Pass `--max-simplification-iterations N` to `krun`, `kore-exec`, or `kprove` to select a request-specific bound.
Execution, search, and proof continue with the partially simplified term when the bound is exhausted.
Node and WebAssembly execution and search results carry diagnostics on the affected leaf or search state; `krust` reports returned leaf and search-state diagnostics as warnings on stderr.
The standalone simplifier returns a typed iteration-limit error when run with a finite bound.
The standalone `kore-simplify` command remains deliberately unbounded so it can serve as the complete Kore-style simplification fallback.

Search final states, every reachable state, states after exactly one step, or states after one or
more steps:

```console
krust krun definition.k --main-module MAIN --sort Exp --expression '1 + 2' --search-final
krust krun definition.k --main-module MAIN --sort Exp --expression '1 + 2' --search-all
krust krun definition.k --main-module MAIN --sort Exp --expression '1 + 2' --search-one-step
krust krun definition.k --main-module MAIN --sort Exp --expression '1 + 2' \
  --search-one-or-more-steps --search-bound 10
```

Without a target, each solution binds `Result` to a matching configuration. Pass
`--search-pattern target.kore` to match solutions against a constrained raw KORE pattern; an empty
solution set prints `#Bottom`, while a ground match prints `#Top`.

Execute an already compiled textual KORE definition directly, using the same in-process backend
and search options as `krun`:

```console
krust kore-exec definition.kore --module MAIN --pattern pgm.kore
krust kore-exec definition.kore --module MAIN --pattern pgm.kore \
  --search-final --search-pattern target.kore
krust kore-exec definition.kore --module MAIN --pattern pgm.kore --output result.kore
```

Use `--step-timeout MILLISECONDS` for a fixed cooperative rewrite-step deadline and
`--moving-average-step-timeout` to use twice the measured moving average, capped by the fixed
deadline when both are supplied. The same flags are available on `krun`.

Rule-only modules can be added transactionally before execution. Their source names are available
as module IDs for the command, while the backend also assigns the KORE RPC-compatible
`m<sha256>` identifier internally:

```console
krust kore-exec definition.kore --module NEW --add-module new-rules.kore --pattern pgm.json
```

Serve that same in-process backend through the KORE JSON-RPC 2.0 protocol used by K tooling:

```console
krust kore-rpc definition.kore --module MAIN --server-port 31337
```

The service uses newline-delimited JSON over a persistent raw TCP socket (not HTTP). Requests may
call `execute`, `simplify`, `implies`, `add-module`, and `get-model`; module additions remain visible
to later requests and connections for the lifetime of the server. A standalone `cancel` request or
notification cooperatively interrupts the active request on that connection with the reference
`Request cancelled` error. A connection is one session: closing either direction of the socket,
including a half-close of the client's sending side, ends it and cancels that connection's active
and queued requests without answering them, so a client keeps its socket open until it has read
every response it wants. A peer that vanishes without closing is detected about 25 seconds after
the later of its last segment and the first transmission of a response it has not acknowledged, so
under 50 seconds after it falls silent: TCP keepalive covers an idle connection, and on Linux a
25-second `TCP_USER_TIMEOUT` covers a connection with a response still unacknowledged (elsewhere
that case waits for the OS retransmission limit, about 15 minutes by default). The same timeout
ends the session of a client that stops reading a response larger than the socket buffers for 25
seconds.
The server binds to `127.0.0.1` by default; pass `--host 0.0.0.0` to expose it on every interface
or `--server-port 0` to request an ephemeral port.

`execute` also honors `assume-state-defined` by treating partial subterms of the current
configuration as defined while matching rewrite rules. `implies` accepts `assume-defined` as the
reference proxy's backend-routing hint; the unified Rust service already uses that in-process path.
`execute` accepts the k-rust extension `max-simplification-iterations`; omitted values use the same shared default as the library and CLI.
`execute` also accepts the k-rust extension `evaluation-mode`: `proof` (the default) leaves `keys_list`, `values` and `Set2List` of two or more items unevaluated, since `domains.md` fixes no order and a prover reads the states, and `execution` lists them in k-rust's order, as `krun` does ([Implementation-chosen hook values](docs/compatibility.md#implementation-chosen-hook-values)).
`execute` also accepts the k-rust extension `start-readings`, `[{"parameter", "reading"}]`: the readings of KCore's registry a configured start rests on, the `readings` a configure step returned beside it; the run takes them at its start, and a pair naming no reading of a registry parameter is rejected with `-32602` (`start-counter` in [docs/compatibility.md](docs/compatibility.md)).
A parameter object with a key the method does not declare is rejected with `-32602`, `Invalid params`, and is not executed; the reason is in [RPC behavior](docs/compatibility.md#rpc-behavior).
The standalone RPC `simplify` method remains deliberately unbounded.

Execution can return reference-shaped rewrite diagnostics through `log-successful-rewrites` and
`log-failed-rewrites`. Requests may also select legacy context names through `haskell-logging`;
the selected entries are returned in `haskell-log-entries`. Names match exactly and case-sensitively:
`Proxy` or the method name (`Execute`, `Simplify`, `Implies`, `AddModule`, `GetModel`) selects the
proxy entry; for `execute`, `Booster`, `Execute`, `Success`, or the step kind (`Rewrite`,
`Simplification`, `Remainder`) selects a trace step's success entry, and `Booster`, `Execute`,
`Failure`, plus `Indeterminate` and `Abort` on an indeterminate halt, select the failure entry.
Any other name selects no entry; the selection never changes another result field. Why an
unmatched name is an empty selection rather than an error is in
[RPC behavior](docs/compatibility.md#rpc-behavior).

Simplify an arbitrary text, KORE JSON v1, or binary KORE pattern. Unlike execution, this accepts
pure ML predicates without requiring a configuration term:

```console
krust kore-simplify definition.kore --module MAIN --pattern predicate.json
krust kore-simplify definition.kore --module MAIN --pattern predicate.kore --output result.kore
```

Decide the predicate portion of a KORE pattern, then ask Z3 for a satisfying assignment to any residual.
The JSON result distinguishes `Sat`, `Unsat`, and `Unknown` and includes a typed KORE substitution when one exists.
A predicate simplified to truth returns `Sat` without a substitution; every valuation satisfies it, so unconstrained variables have no binding to report.
A predicate simplified to false returns `Unsat`.
For a residual, `Sat` requires an exact SMT translation of the residual and its substitution bindings.
A satisfiable approximation returns `Unknown` without a substitution; `Unsat` is unchanged.

```console
krust kore-get-model definition.kore --module MAIN --pattern predicate.json
krust kore-get-model definition.kore --module MAIN --pattern predicate.kore --output model.json
```

Check whether one constrained KORE pattern implies another. The JSON result includes the original
implication, its `valid`, `invalid`, or `unknown` status, and any matching condition. `invalid`
means an instance of the antecedent outside the consequent was shown to exist, syntactically or by
a solver `Sat` on a query that approximates nothing; a refutation whose antecedent may be empty is
`unknown`, keeping its condition. Conditions keep the residual `predicate`, term-match
`substitution`, and existential `witnesses` separate:

```console
krust kore-implies definition.kore --module MAIN \
  --antecedent left.json --consequent right.json
```

Match a constrained KORE pattern against every alternative in a disjunction of configurations:

```console
krust kore-match-disjunction definition.kore --module MAIN \
  --disjunction states.kore --match target.kore
```

Prove all modal reachability claims in a specification module, or select claims by label:

```console
krust kprove spec.k --main-module SPEC
krust kprove spec.k --main-module SPEC --claim reaches-result --depth 1000
krust kprove spec.k --main-module SPEC --graph-search depth-first
krust kprove spec.k --main-module SPEC --definition-module SEMANTICS
krust kprove --compiled-definition spec-kompiled --main-module SPEC
krust kprove --compiled-definition spec-kompiled --main-module SPEC --load-only
krust kprove --compiled-definition spec-kompiled --main-module SPEC --timings proof-timings.json
```

`kprove` and `kompile --for-proving` read bare claims, with neither `all-path` nor `one-path` on the
claim or its module, as all-path claims; no option chooses one-path instead. Use
`--definition-module` (or `--def-module`) when the configuration belongs to an imported semantics
module rather than the specification module. `kprove` handles one-path and all-path claims,
trusted claims, guarded claim circularities,
branching semantic rules, breadth-first or depth-first traversal, depth bounds, and Z3-backed side
conditions entirely in process. A specification can `requires` and import its semantics definition
in the normal K source layout.
A currently false destination condition leaves execution open: the proof continues until it reaches the destination, establishes a terminal refutation, applies a justified circularity, or meets a bound or undecided operation.
If only part of the current state meets the destination, that part closes and the uncovered part continues.
The former `--disable-stuck-check` option and `stuckCheck` request field have been removed; ordinary continuation is the single policy.

Claims have weak reachability meaning: guarded circularities may prove a claim about an infinite execution that never reaches its destination.
A successful proof therefore establishes partial correctness and does not certify termination or finite reachability.
The API's default circularities are the selected claim and trusted claims; `ProveRequest { circularities: Some(vec![]), .. }` asks for exploration without them.
The CLI supplies all claims selected for its proof group as mutual guarded circularities; KRS's per-claim proof route uses the API default.
See [Weak reachability and continuation](docs/compatibility.md#weak-reachability-and-continuation) for the exact distinction and checked countdown/cycle examples.
The [native local-contract boundary](docs/compatibility.md#native-local-state-transition-contracts) states the supported scalar/helper, typed observation, finite map/product/list and checked input-case laws, their domain premises and remaining proof limits.
`--save-proofs` reuses a proven all-path claim for the same one-path body, but does not reuse a one-path proof for an all-path claim.
A claim whose left-hand side is a disjunction (`(A #Or B) => C`) holds only if it holds for each disjunct: `kprove` proves and reports each disjunct on its own line, `claim <label> (disjunct <i> of <n>): <verdict>`, selects all of them by the claim's label, and counts and saves the claim as proven only when every disjunct is proven.
A saved proof is a verdict, so `kprove` saves and reuses only proofs that stand on their own: a claim is saved once every disjunct is proven, under an id that names one claim body (a claim written in KORE with no `UNIQUE'Unds'ID`, or with another claim's label, is proven but never saved or reused), and only from a run in which every claim is proven, saved or trusted, since each claim of a run is a circularity of the others' proofs; otherwise the run's new proofs are not saved, and `kprove` names them.
A proof that rests on readings of open parameters (its own steps', or those of the circularities it may apply, saved ones included) is saved only when each is decided, the registry's default or a policy pick, and the saved claim lists them (`kRustDecidedReadings`); reusing it reports them again (`--report-readings`, whose JSON lists every reading the proofs took or rest on, decided ones warning of nothing), and a claim proven through it rests on them too; a proof resting on a reading no registry choice admits is not saved (a8 ruling 2026-11-28; see [the reading modes](docs/compatibility.md)).
A saved proof file carries the format marker `kRustSavedProofsV2` and the SHA-256 digest of what its proofs were made under (`kRustSavedProofsDefinition`).
The digest covers the compiled definition: every declaration and axiom of the compiled KORE, lemmas of the specification module included, in any order, with their attributes, which name the source file and line of each sentence, so moving a file or a sentence within it gives another digest; it leaves out the claims and the specification module's name, so a claim proven under one specification module is reused under another whose sentences come from the same files at the same positions.
It covers as well the assumptions of the run that change what a proof certifies: every claim the run trusts (by `[trusted]` or `--trusted`), the text of the `--smt-prelude`, and `--allow-vacuous`; and it names the reading k-rust gives a claim's KORE, so a proof saved by a k-rust that decided a claim's constraints as written, without their definedness, is not reused (docs/compatibility.md, "Undefined instances of the initial configuration").
The bounds (`--depth`, `--breadth`, `--min-depth`, `--max-counterexamples`, `--max-simplification-iterations`, `--set-step-timeout`, `--moving-average`, the SMT timeout and retry limit), the search order (`--graph-search`) decide only whether a proof is found, and `--claim` and `--exclude` only which claims the run proves, whose proofs a saved file records claim by claim; none of them is bound.
A file made under another digest is not reused, with a warning, and is rewritten. A file in another format (the earlier `kRustModalitySafeProofsV1`, one without a marker, or a later format) is rejected with a message that names it; remove the file and rerun `kprove` to regenerate it.

Each selected claim prints `claim <label>: <verdict>`, followed by its unproven leaves, each as
`<outcome> at depth <n>` with the outcome named as the host bindings name it (below), then its
detail in words when it has one, then the open values it holds, then its configuration.
An open value is an application whose value the definition leaves to the implementation, which a
proof leaves unevaluated ([Implementation-chosen hook values](docs/compatibility.md#implementation-chosen-hook-values)):
a leaf of a claim that is neither `proven` nor `disproved` prints
`open value: <hook> (<class>); one occurrence:` once for each hook and class whose applications
its configuration or its path condition holds, followed by one of them, indented further
([Open values in proof reports](docs/compatibility.md#open-values-in-proof-reports)). The verdict
words are:

- `proven`: every leaf reached the destination.
- `disproved`: the claim is false. Some leaf is a certified stuck leaf, printed
  `stuck (certified)`: it was reached on an all-path trace (or a one-path trace on which every
  step kept every successor of every configuration it covered) without a circularity or trusted
  claim, every destination check on the way was decided, and it has a configuration outside the
  destination with no successor. That configuration is shown either for the whole leaf or for its
  instance that binds every `K` variable, such as the frame of a claim written with `...`, to `.K`.
  Non-emptiness requires a term that is not itself a conjunction of terms and is built only from
  constructors, domain values, variables and built-in `Map`, `List` and `Set` values over them (no
  other function application), and constraints that, together with the term's definedness, hold
  syntactically or are satisfiable by an SMT query that approximates nothing: its variables are
  `Int` or `Bool`, it abstracts no subterm, and it applies no partial
  function. A one-path step keeps every successor when the instances its applicable rules of
  equal priority take to a defined result are pairwise disjoint (refuted syntactically or by an
  `Unsat` answer), each
  follows one collection match, and each rewrites to one term over its left-hand side's variables
  (no `?X` and no disjunction).
- `failed`: the proof stopped at a leaf outside the destination that it did not continue (an
  uncertified stuck leaf, such as a leaf whose non-emptiness rests on an
  abstracted SMT query), or at an empty leaf that the vacuity policy rejects (`trivial`, `vacuous`).
  It does not show the claim false. A `trivial` leaf holds the instances whose step is undefined: a
  rule applies to them, but its result is empty there (a refuted or undecided `ensures`, or an
  undefined right-hand side) and no rule of the same priority gives them a defined result; a
  one-path step also offers them to the later rules of that priority. Such a
  leaf is dropped only when its constraint is shown unsatisfiable, so a symbolic claim fails
  whenever one of its instances would, and `--allow-vacuous` accepts it.
- `indeterminate`, `depth bound`, `breadth bound`: the search could not decide a leaf, or hit a
  bound. A state whose term matches the destination's but whose destination condition is not
  decided there ends its path as an `indeterminate` leaf: the search does not step past it, even
  where a later state would be decided.
- `refused (<reason>)`: the claim's constraints have no definedness-explicit form (their
  definedness depends on an impure application under `#if`, `andThenBool` or `orElseBool`, or an
  atom holds a term-level `\and`, or an `\equals` reads a term as a predicate), so the claim is
  not proven, nor trusted, nor used as a circularity; the run goes on with the next claim.

When leaves disagree the first word of this list applies, in the order `disproved`, `failed`,
`indeterminate`, `depth bound`, `breadth bound`. The Node.js and WebAssembly `status` field uses the
same words, with `depth-bound` and `breadth-bound`. Each of their leaves names its `outcome`:
`proven`, `trusted`, `stuck`, `trivial`, `vacuous`, `depth-bound`, `breadth-bound`, `timeout`,
`stack-exhausted` or `indeterminate`, the last three with a `detail` in words for a reader; their
`implies` names a failed implication's `failure` as `term-mismatch`, `partial-coverage` or
`consequent-condition` (`typescript/index.ts` of either package states what each means). The
exit status is 0 exactly when every selected claim is proven. `--compiled-definition` accepts either a `kcompile --for-proving` output
directory or its `definition.kore` file. Without a positional source file, it never reloads the
original K sources. With a source file, it uses the neighboring `krust.json` and the
`parsed.provenance.json` it names to compile that new specification against the prepared semantics. `--load-only`
parses, validates, and internalizes that prepared definition without running a claim, which is
useful for separating artifact-load cost from proof-command latency.

`--timings FILE` writes seconds spent preparing the input (`input_seconds`), internalizing the
backend (`internalize_seconds`), setting up the solver and selecting claims
(`proof_setup_seconds`), and inside `prove_claim` (`proof_seconds`, also reported per claim).
For prepared KORE, input preparation means file reading and KORE parsing; for source input it
includes frontend compilation. Timings exclude process startup/teardown, output formatting,
checkpoint writes, and the timing-file write. Load-only runs report zero proof time. Saved claims
report `saved` with zero execution time, and refused claims report `refused`. Failed verdicts still write timings; errors that abort
before a verdict do not.

Common source options:

- `-I DIR` / `--include DIR` adds a `requires` lookup directory.
- `--md-selector EXPR` selects Markdown fences; the default is `k`.
- `--builtin-directory DIR` overrides the bundled builtin sources.
- `KRUST_BUILTIN_DIRECTORY` provides the same override through the environment.
- `--no-prelude` disables the implicit `prelude.md` load.

Resolution checks explicit builtin overrides, the requiring file's directory, the working
directory, `-I` directories, and finally the embedded pinned sources.

## Node.js and TypeScript

The `k-rust-napi` crate builds a Node-API addon and a typed TypeScript facade. The facade accepts
in-memory definitions, resolves additional virtual sources used by `requires`, and can either parse
programs into typed KAST JSON or compile definitions into the three backend-facing KORE artifacts.

Build and test it locally:

```console
cd crates/k-rust-napi
npm install
npm run build:debug
npm test
```

```typescript
import { parseProgram } from '@midnightntwrk/k-rust'

const result = parseProgram({
  definition: `
    module ARITHMETIC
      syntax Int ::= r"[0-9]+" [token]
      syntax Exp ::= Int
      syntax Exp ::= left: Exp "+" Exp [symbol(plus)]
    endmodule
  `,
  moduleName: 'ARITHMETIC',
  sort: 'Exp',
  program: '1 + 2 + 3',
  includePrelude: false,
})

console.log(result.text)
console.log(result.kast)
```

Use `compileDefinition({ definition, moduleName, backend })` to run the same ordered compilation
pipeline as `krust kcompile` without filesystem output. It returns `definitionKore`,
`syntaxDefinitionKore`, `macrosKore`, and diagnostics. The facade also exports `parseKast`,
`printKast`, `parseKore`, `printKore`, and `formatKoreDefinition`. The generated raw Node-API
functions remain available from `native.js` for hosts that want the lowest possible wrapper
overhead.

Every diagnostic carries a `severity` (`error` or `warning`) and a `code` such as
`UndefinedKLabel`. The code is a stable public identifier, the same one `krust` prints and the
Rust crate returns from `DiagnosticCode::as_str` (`DiagnosticCode::ALL` lists every code): a
refactor that renames the Rust variant keeps the spelling, and a retired spelling is never reused.

`compileBackend(options)` compiles and immediately creates a persistent native backend;
`createBackend({ definitionKore, moduleName })` starts from existing KORE. The backend exposes
execution, simplification, implication checking, model generation, reachability proving, and
stateful module addition. Native sessions cache Z3 preludes per selected module.
`execute` and `executeObserved` accept `resultModality`: `state-set` (the default) merges structurally equal final configurations and expands each distinct state of a depth once, so converging paths (such as the evaluation orders of a `strict` production) cost the distinct states rather than the paths, `path-set` returns one leaf per explored path, so converging paths keep their own trace, branch identity, and observations; every `ExecutionResult` reports its `modality`.
They also accept `trace` (default `true`): with `false` every leaf's `trace` is empty and the rest of the result is unchanged, so the traces no longer grow with the total path length; an observed run's `branch` and `observations` stay proportional to each leaf's depth, so only an unobserved branching run's output is then linear in its leaves (state sizes aside).
For the same request, observation preserves every non-observation leaf field and leaf order; `executeObserved` with `rules: []` returns every branch identity and no events.
`execute` and `executeObserved` accept `collectCoverage`: the result then lists, in `coverage`, the rules and equations the run applied and those whose condition it began to decide, over every explored path whatever the modality ([Run coverage](docs/compatibility.md#run-coverage)); with `collectOffered` beside it, also every rule and equation whose left-hand side matched a state, application or predicate the run selected it for, tried or not (`offered`); with `collectCounts` beside it, also how many times the run applied each rule and equation of `applied` (`appliedCounts`, [Applied counts](docs/compatibility.md#applied-counts)); leaf traces are diagnostics, not a coverage surface.
Persistent reachability is available as separate state-set/path-set and graph/pattern methods, with opt-in observed twins that serialize branch-local transition evidence and effects.
Observed `transition` events are the committed transitions of `branch` that the rule filter admits, in branch order; equation, simplification, and builtin applications are `evaluation` events whose `anchor` counts the branch entries that precede the state they normalized, and they are diagnostics whose presence and order depend on the simplifier's strategy.
Search requests negotiate schema version 1, reject unknown fields, and return a closed structural `incomplete` union; bounded synchronous responses are fully materialized and do not yet expose streaming or cancellation.
Implication results advertise schema version 2 and expose structured `predicate`, `substitution`,
and `witnesses` fields without flattening those bindings into one KORE conjunction.

## WebAssembly and TypeScript

The separate `@midnightntwrk/k-rust-wasm` package exposes the portable frontend through standard
WebAssembly and ES modules. It has the same typed KAST/KORE and virtual-source API as the native
package, but does not bundle Z3 and can run in browsers and workers.

Build and test it locally:

```console
cd crates/k-rust-wasm
npm install
npm run build:dev
npm test
```

```typescript
import init, { parseProgram } from '@midnightntwrk/k-rust-wasm'

await init()

const result = parseProgram({
  definition: `
    module ARITHMETIC
      syntax Int ::= r"[0-9]+" [token]
      syntax Exp ::= Int
    endmodule
  `,
  moduleName: 'ARITHMETIC',
  sort: 'Exp',
  program: '42',
  includePrelude: false,
})
```

After initialization, parsing is synchronous. Use a worker for large inputs in latency-sensitive
applications. `compileDefinition` exposes the same in-memory compiler API and returns all three KORE
artifacts. Definitions that require native Z3 inference return an explicit unsupported-boundary
error rather than silently choosing a different result. The WASM package offers the same embedded
prelude as the native build through `includePrelude: true`; it defaults to `false`, in which case
dependencies must be passed explicitly through `sources`.

The WASM facade also exports `compileBackend` and `createBackend` with the same persistent API.
Concrete execution and proofs work in-process; `capabilities.smt` and `capabilities.stepTimeouts`
are `false`, while `capabilities.search` and `capabilities.observation` are `true`; SMT-only model generation or host-clock-dependent timeouts fail explicitly.

## Compatibility evidence

The implementation is compared against these pinned references:

| Component | Commit |
|---|---|
| [`runtimeverification/k`](https://github.com/runtimeverification/k) | `4a46d1231473b599c699160132fd6e76a5c46406` (v7.1.337) |
| [`runtimeverification/imp-semantics`](https://github.com/runtimeverification/imp-semantics) | `683a773418add3bcae8ded47c2b24e94494e1988` |
| [`runtimeverification/wasm-semantics`](https://github.com/runtimeverification/wasm-semantics) | `212271bd434bd402e27c42f6416854342733386d` |
| [`runtimeverification/evm-equivalence`](https://github.com/runtimeverification/evm-equivalence) | `3a757eb6f88000047d6fd064d6b72b78b6e23592` |
| [`runtimeverification/evm-semantics`](https://github.com/runtimeverification/evm-semantics) | `5dd05ea7936c13f4029389bafd25785ed9ff0a55` (plugin `651a2db5afc1789c89553f9113c1afa39e391e35`) |
| [`runtimeverification/mir-semantics`](https://github.com/runtimeverification/mir-semantics) | `4d793252bcd77091ee759ca6cd1629db41ed5496` |
| [`runtimeverification/scala-kore`](https://github.com/runtimeverification/scala-kore) | `844214975c` (v0.3.3) |

The outer parser accepts 1,499 of the 1,504 `.k` files probed at the pinned commit. Four rejected
files are intentional malformed-string tests; the fifth is a legacy `Token{...}` fixture also
rejected by the pinned JavaCC grammar.

The compile differential manifest declares 18 cases, including the pinned IMP, WASM, MIR, and EVM-equivalence semantics.
Each case compares semantic KORE, syntax KORE, macro KORE, and parsed-definition JSON after the artifact-specific normalizers remove only documented non-semantic differences.

```console
K_KOMPILE=/path/to/pinned/bin/kompile scripts/reference-differential.sh
scripts/reference-differential.sh casts cell-map  # selected cases
```

The real-semantics certification protocol is manual rather than a CI job.
Every gate is an entry of the registry `scripts/gates.toml`, whose header holds the protocol, and `scripts/run-gates.sh` runs entries by name, by kind, or by what a change touches, logging each one's exit status, wall time and peak RSS:

```console
scripts/run-gates.sh --changed main..HEAD           # the entries this branch owes
scripts/run-gates.sh --list --touched crates/k-rust/src/inner/parser.rs
scripts/run-gates.sh kast-real-semantics            # one entry by name; an unknown name fails
scripts/run-gates.sh --run heavy --changed main..HEAD
```

Each certification and heavy entry names the paths whose change owes it; record the runner's summary in the change description.
Heavy entries (the WASM, MIR and KEVM compiles, parses and runs, the WASM execution gate and the critical-pair corpus) need a host UID with a user systemd manager; the runner lists them as not run under an `agent-N` user and exits 3.

`scripts/reference-differential.toml` is the source of truth for pins, checkout paths, compiler options, compared artifacts, parser cases, execution/search programs, proof claims, RPC cases, and the six documented oracle exclusions.
A recorded divergence, a compile case with `expect = "port-accepts"` or a kast entry under `port-accepts` or `port-rejects`, states its reason, which links the `docs/compatibility.md` section that names it; its gate runs both sides and fails when either moves.
The scripts enforce clean checkouts at the manifest revisions and require the matching K release.
Gates compare decided answers: every krust run a gate compares runs in the default reading mode (the gates export `KRUST_READING_MODE=default`) and records the readings of KCore's decided parameters it took; an execution case's decided-readings table (`decided-reading`) states the readings at the programs it lists, where a strict run must also halt, and its open-point table lists the programs that stop at an undecided parameter ([Backend scope](docs/compatibility.md#backend-scope), N53).
Set `K_CHECKOUT`, `IMP_SEMANTICS_CHECKOUT`, `WASM_SEMANTICS_CHECKOUT`, `EVM_SEMANTICS_CHECKOUT`, `EVM_EQUIVALENCE_CHECKOUT`, or `MIR_SEMANTICS_CHECKOUT` when a checkout is not at its ignored workspace-default path.
Each of the six Java-backed differential scripts re-executes its complete job in one transient user systemd scope before loading the manifest, validating pins, or starting reference and Rust phases.
The single scope contains the aggregate process tree, including reference JVMs, k-rust, backend servers, Cargo children, and cleanup; the Java and Rust phases are sequential rather than concurrent.
A gate's verdict must not depend on the process that started it, so the guard (`reference_enter_whole_job` in `scripts/reference-memory-guard.sh`) first points standard input at `/dev/null`, closes every inherited descriptor above 2, and removes `GHCRTS`.
Each reference call sets the GHC runtime options of the binary it runs: none for the non-threaded tools (`kore-parser`, `kore-rpc-client`, `kore-match-disjunction`), which refuse `-N`, and `-N1` for the threaded ones, which `REFERENCE_GHCRTS` replaces when set.
The scope is created in the deepest slice of the caller's cgroup path, under a unique unit name, whether or not the caller is already bounded; its `MemoryMax` and `MemoryHigh` are no larger than the `memory.max` and `memory.high` of any cgroup the job leaves, so the guard never loosens a memory limit and the job stays in the caller's slice.
A left cgroup's other limits (CPU, tasks, runtime such as `RuntimeMaxSec`) do not follow the job, and its memory limit then applies to the job alone, not to the job and what stays behind; bound a gate's time from its caller with a process such as `timeout`.
`REFERENCE_DIFFERENTIAL_JOB_MEMORY_HIGH_KIB` and `REFERENCE_DIFFERENTIAL_JOB_MEMORY_MAX_KIB` both default to 16 GiB, and swap is disabled for the scope.
The equal defaults make the hard stop authoritative for anonymous-memory-heavy compiler workloads; operators may still configure an earlier soft throttle when a measured workload can reclaim or swap memory under pressure.
An inner `systemd-run` scope would be a sibling of the aggregate scope rather than its child, so `reference_run_rust_frontend` executes directly once the script has entered the guard.
`REFERENCE_DIFFERENTIAL_JOB_GUARD_KIND` reports the guard in effect to the processes a gate starts; the guard never reads it, so a value exported by a caller cannot skip it.
The reference-output cache and the conformance driver, which act on the guard (a result under the address-space fallback may fail for want of address space and is not stored), do not read it either: the gate's shell states the guard it entered on their command line (`--memory-guard`).
When user scopes are unavailable, `REFERENCE_DIFFERENTIAL_JOB_FALLBACK_VIRTUAL_MEMORY_KIB` supplies a separate 24 GiB whole-job virtual-address ceiling, or keeps the caller's tighter one, and emits a warning identifying its RLIMIT_AS semantics.
The fallback is deliberately larger because a healthy process can reserve substantially more address space than it keeps resident; it is not a resident-memory guarantee.
`REFERENCE_DIFFERENTIAL_MEMORY_KIB` independently controls only the reference JVM's virtual memory and remains unset by default for the same reservation reason.
Raise a hard ceiling only after checking current machine headroom.

The backend acceptance gate compiles, executes, and proves with the in-process Rust backend:

```console
scripts/backend-smoke.sh
```

Set `KRUST_BIN` to an existing CLI executable to run the gate without invoking Cargo.
Without `KRUST_BIN`, the script builds and runs the CLI with the committed Cargo lockfile, acquiring Z3 as
`KRUST_GATE_Z3` selects for the reference gates (`system` links the Z3 the build environment provides instead of
downloading the release; [Testing contracts](docs/testing.md#reference-gates-the-conformance-ratchet-and-coverage)).
Its in-process flows also run on every push as the `backend_smoke_*` tests of `crates/k-rust/tests/all/cli.rs`;
the nightly workflow runs the whole script, LLVM half included, with the release CLI.

No Haskell executable is required. The gate also generates LLVM matching decision trees for the
collection-cell fixture and links a native interpreter when `K_BACKEND_BIN` points to an LLVM
backend installation. `K_KOMPILE` may be supplied instead; its sibling LLVM executables will be
used. Set `K_CHECKOUT` when the ignored reference checkout is not at `k/`.

The WASM execution gate runs the pinned WASM semantics with the in-process backend: it compiles `test.md` with krust, runs `krust krun` on the 28 programs of upstream's `tests/simple` and `krust kprove` on the 6 specs of `tests/proofs`, and compares every exit status, standard error, final configuration (or its digest), proof verdict and failed proof output (by its digest) with `scripts/wasm-execution-gate.toml`; krust runs in the default reading mode, and its warnings naming the readings it took are printed per case and taken out of the compared standard error:

```console
scripts/wasm-execution-gate.sh
scripts/wasm-execution-gate.sh simple/arithmetic proofs/loops  # selected cases
```

It needs only the pinned `wasm-semantics` and `k` checkouts, no reference toolchain, and takes about a minute and a half (each program runs under a 30 s limit and each proof under 60 s).
krust is resolved as for `scripts/backend-smoke.sh` (`KRUST_BIN`, otherwise the gate build).
It is the only gate that executes or proves with the WASM definition; run it after a change to the backend's rewriting, matching, simplification or value claims. `--update` rewrites the expected results, and a change in them is to be explained.
As recorded, 23 programs reach upstream's success configuration (`scripts/wasm-execution-gate.success.kore`); `desugaring`, `functions_call`, `modules` and `fconversions-c` stop on a `trap` and `table` on `#assertTable`; five specs are proven and `wrc20-spec.k` fails at depth 1.

## Development gates

See [Testing contracts](docs/testing.md) for test placement, subsystem ownership, reference evidence, and the manual conformance acceptance workflow.
See the generated [algorithm map](docs/algorithm-map.md) first for work that spans algorithms: pipelines, representations, contracts, and cost bounds.
See [finding structural optimizations](docs/optimization-method.md) for the measurement procedure behind performance work that spans algorithms.

The workspace requires Rust 1.99 or newer.
CI checks all targets with the locked dependency graph on exactly Rust 1.99 so source and dependency changes cannot silently exceed the declared minimum supported Rust version.

The `dev` profile, which `cargo build` and `cargo test` use, compiles the workspace at opt-level 1 with line tables only and its dependencies, build scripts and proc macros at opt-level 3; debug assertions and overflow checks stay on, so every test still runs the debug-only invariant checks.
For a debugger session that shows local variables, use the `debugging` profile, which compiles the workspace unoptimized with full debug information (dependencies stay optimized): `cargo build --profile debugging` writes `target/debugging`, and `cargo test --profile debugging` runs the tests that way.

CI runs the release-independent gates on every push and pull request:

```console
cargo fmt --all -- --check
cargo build --workspace --all-targets --locked
cargo clippy --workspace --all-targets --locked -- -D warnings
KRUST_TYPE_INFERENCE_MODE=checked cargo nextest run --workspace --locked --no-fail-fast --profile ci-checked
cargo test --doc --workspace --exclude k-rust-napi --locked
scripts/measure-ratchet.sh --gh-release
cargo clippy -p k-rust -p k-rust-wasm --all-targets --no-default-features --locked -- -D warnings
cargo nextest run --locked --no-fail-fast --profile ci --no-default-features -p k-rust -p k-rust-wasm --lib --test all -E 'not binary_id(k-rust::all) | test(/^(inner_parser|definition_regex)::/)'
cargo nextest run --locked --no-fail-fast --profile ci -p k-rust-backend -p k-rust-domain
cargo build -p k-rust-wasm --target wasm32-unknown-unknown --locked
```

The full portable suite (`cargo nextest run -p k-rust -p k-rust-wasm -p k-rust-backend -p k-rust-domain --no-default-features`)
and `scripts/z3-acquisition-check.sh` run when a push or pull request changes their trigger paths, and
every night together with `scripts/backend-smoke.sh`. [Testing contracts](docs/testing.md#running-the-suites)
describes the local loop, the trigger paths, and when to run the reference gates.

Snapshot updates are intentional and source-driven. Review them locally with `cargo insta review`;
CI only runs ordinary tests and never accepts snapshots.

Release packaging is checked with:

```console
cargo package --workspace --exclude k-rust-napi --exclude k-rust-wasm --locked
```

## Scope and known limitations

- The LLVM backend remains external. `krust kcompile --backend llvm` emits its input but does not
  invoke LLVM compilation; symbolic execution is handled by the in-process Rust backend.
- Context/freezer labels take their numeric suffixes in declaration order, so the emitted
  definition does not depend on source paths or hash-set iteration; Java K's suffixes follow its
  `HashSet` traversal and can differ. The difference is deliberate
  ([compatibility](docs/compatibility.md#comparison-contract)). The exact corpus does not
  normalize arbitrary user labels.
- The WASM-compatible feature set intentionally omits Z3 inference and host-clock-dependent
  step timeouts.
- Coverage instrumentation and the optional unsafe-`anywhere` removal mode are not exposed by the
  CLI. They are identity stages here; K's `kompile` runs them only when explicitly requested.
- LSP and `kserver` are outside the current CLI scope; Bison and Flex remain external system tools whose executable and shared-library artifacts are supported through the CLI interoperability contract.
- AC unification remains conservative when more than one unmatched opaque Set or Map chunk
  remains after common chunks are cancelled: the remaining elements can be divided among those
  chunks in more than one way, so no single most general unifier exists.
- Step deadlines cooperatively interrupt native hooks and every round of the simplifier's
  fixed-point loops, so an equation loop is bounded by the deadline even when the iteration budget
  is not; a deadline that passes while a step simplifies its state or result ends the step with the
  `timeout` halt (proofs: a timed-out leaf), and one that passes while a halted leaf is normalised
  for output leaves that leaf as it stands. Long-running Rust loops check the deadline while
  working; one-shot third-party cryptographic operations are checked at hook boundaries. The SMT
  solver polls the deadline before each attempt of a query, so a query posed after it passed
  does not run: no answer to it could still be used by the step that posed it.

## TODOs

- Incremental specification compilation: reuse lowered semantics passes as well as parsed KAST;
  make prepared-source identities relocatable and add artifact freshness validation.

- Add unused-symbol and deprecated-production warnings.
- Add an AST-level differential oracle against the JavaCC outer parser and broaden exact lexical
  error and ambiguous/parametric inference coverage across rules, claims, contexts, and aliases.
- Reproduce exact Java scanner diagnostic wording.
- Add a native diagnostic presentation adapter after the portable diagnostic model stabilizes;
  `miette` remains a possible renderer, not a core dependency.
- Extend standalone sort injection for manually constructed parametric KAST whose labels omit the
  concrete parameters normally supplied by parser inference.
- Emit the optional legacy priority aliases supported by `ModuleToKORE` compatibility modes.
  The backend already accepts their conjuncts and discharges them at load (`docs/compatibility.md`,
  "Priority conjuncts in rewrite left-hand sides").
- Measure Z3-path usage across a substantially larger real-definition corpus.
- Revisit package splitting only if real build or release pressure justifies it.

## License

`k-rust` is licensed under either of the Apache License, Version 2.0
([`LICENSE-APACHE`](LICENSE-APACHE)) or the MIT license ([`LICENSE-MIT`](LICENSE-MIT)), at your
option. KRS, everything under [`krs/`](krs/), is licensed the same way, and so is kink, under
[`kink/`](kink/), except the K tutorial's IMP that `kink/examples/imp` copies, which keeps its
BSD 3-Clause license (`kink/examples/imp/LICENSE-K.md`), and blockchain-k-plugin's
`plugin/krypto.md`, which `kink/crates/kink-native/reference` copies and keeps its University of
Illinois/NCSA license (`kink/crates/kink-native/reference/LICENSE-blockchain-k-plugin.txt`), and
so is k2lean, under [`k2lean/`](k2lean/), except the third-party material its README lists.

The third-party material keeps its BSD 3-Clause license and copyright notices: the K Framework
builtin sources and parser runtime copied into `crates/k-rust`, the K test data among its fixtures,
and, to the extent it derives from it, the Haskell backend that `k-rust-backend` ports. The
licenses are in [`licenses/`](licenses/); kink's copies keep theirs beside them, as named above.
[NOTICE](NOTICE) says what each license covers.
