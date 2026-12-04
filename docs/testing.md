# Testing contracts

The permanent regression suite must express the Rust implementation's contracts and run without another K installation.
A reference implementation helps establish an expected answer when a contract is uncertain and detects compatibility changes when its pin moves.
Live differential tests are supplementary evidence; they are not required for every new Rust test.

## Running the suites

### After a change

The workspace suite runs with `cargo test --workspace`, or, with [cargo-nextest](https://nexte.st) installed, with `cargo nextest run --workspace`, which runs every test in its own process across all CPUs instead of one test binary after another.
`.config/nextest.toml` (nextest 0.9.91 or newer) gives the tests that measure the machine a slot of their own and starts the tests that reserve several slots first.
nextest does not run doc-tests, so the loop after a change is:

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo nextest run --workspace --locked
cargo test --doc --workspace --exclude k-rust-napi --locked
```

The default features download the Z3 release into each target directory (README, "Install and build").
To link a system or otherwise preinstalled Z3 instead, give every workspace command `--exclude k-rust-napi --no-default-features --features k-rust/cli`: `k-rust-napi` always selects the downloaded release, and it has no Rust tests.
A static archive found that way (`Z3_LIBRARY_PATH_OVERRIDE` with `Z3_STATIC=1`) is named by its SHA-256, which k-rust's build script records for `z3_build` and remembers in its `OUT_DIR` until the archive's size or modification time changes (`crates/k-rust/build/z3_archive.rs`); the script reruns on every edit of a k-rust source, and with the archive remembered and build scripts compiled at opt-level 3 (`[profile.dev.build-override]`) that rerun no longer reads the archive.
Keep the same flags on every command, including the narrower ones below, so that they share one build.

While iterating, run one crate, one test binary, or a filterset, and the whole loop once before handing the change on.
A filterset over the workspace reuses the workspace build:

```sh
cargo nextest run --workspace -E 'package(k-rust-backend)'
cargo nextest run --workspace -E 'binary_id(k-rust::all) & test(/^inner_rules::/)'
cargo nextest run --workspace -E 'binary_id(k-rust::all) & test(/^cli::.*kprove/)'
```

`-p k-rust --test all -- inner_rules::` builds less after a change, but Cargo resolves the features of the selected crates alone, so its first run builds a second copy of the workspace crates.

### Where a k-rust integration test goes

k-rust's integration tests are modules of one test binary, `all` (`crates/k-rust/tests/all/main.rs`), which links the crate, its dependencies and static Z3 once for all of them; a binary per file linked them once per file.
A new test goes in `crates/k-rust/tests/all/`, with a `mod` line in `main.rs` (carrying the file's `#[cfg(feature = ...)]` if it has one).
Its tests are named `FILE::TEST`: nextest selects one file with `binary_id(k-rust::all) & test(/^FILE::/)`, a test that reruns its own binary passes `--exact FILE::TEST`, and its insta snapshots are `tests/all/snapshots/all__FILE__*.snap`.
`cargo test -p k-rust --test all -- FILE::` is a substring filter: it runs FILE's tests and any test whose path contains `FILE::` further in (`-- cli::` also runs `cell_less_bound::cli::*` and `krun_front::cli::*`), so a script or CI step that must select exactly one file uses the nextest filter above, or names each test with `--exact`.
Paths in `include_str!` and `#[path]` resolve from `tests/all/`; the shared helpers stay in `tests/support/` and the fixtures in `tests/fixtures/`.

A file at the top of `crates/k-rust/tests/` still builds and runs as a binary of its own, because Cargo discovers it, so it is allowed only with an entry in `crates/k-rust/tests/separate.toml` that gives its kind and its reason: a `#[global_allocator]`, process state no other test may share (the machine measurements, and a process-wide panic hook, which concurrent `take_hook`/`set_hook` calls under `cargo test` can lose), `harness = false`, `required-features`, an attribute only a crate root takes, or a binary the gates run by name.
`test_layout` (in `all`) fails on a top-level file without an entry, on an entry without a file, and on a file of `tests/all/` that `main.rs` does not declare, which would never compile.

A change to code under a `cfg(feature = ...)` gate, to the backend's `z3` sites, or to the bindings also needs the portable build, which compiles the other side of those gates:

```sh
cargo nextest run -p k-rust -p k-rust-wasm -p k-rust-backend -p k-rust-domain --no-default-features
```

The registry entry `no-z3-clippy` (`kink/scripts/kink-tier.py clippy`) lints that side with Clippy, warnings denied: k-rust-backend, k-rust-fuzz and every kink package with `--no-default-features --all-targets`, the route kink's portable profile builds.

The registry entry `build-agreement` (`scripts/build-agreement.sh`) compiles every compile case of `scripts/reference-differential.toml`, the real semantics included, through the library in both builds and fails when they compile a case differently, when a build does not compile a case expected to compile, or when the portable build's `Z3InferenceRequired` refusals differ from the set its entry records; a change to the rule grammar, the parser, or any source with a `z3-inference` cfg owes it.

A frontend change, one to the outer syntax and its lowering, the inner parser, KAST, the definition model or kompile (`crates/k-rust/src/outer/`, `outer/lower.rs` included, `inner/`, `kast/`, `definition/` and `kompile/`), owes one parsed-definition case of the reference differential before it lands: `scripts/reference-differential.sh append`, about two minutes with a warm build.
Its parsed-definition comparison reads every production of the prelude as well as the case's own, so a change to what a production lowers to shows there even where no test of the change looks.
This is guidance under the interim validation policy, not a registry entry; the registry's `compile-light` (`scripts/gates.toml`) runs the same comparison over sixteen cases.

CI runs the workspace suite under checked sort inference, which runs the portable and Z3 engines on every inference and fails when they disagree; reproduce it with `KRUST_TYPE_INFERENCE_MODE=checked cargo nextest run --workspace --profile ci-checked`.
The `ci-checked` profile leaves out k-rust's `measure_ratchet`, whose snapshots pin one engine's work, and `k-rust-wasm`, which ships without Z3; `scripts/measure-ratchet.sh` runs the former in the default mode.
`inner_rules` also reruns itself under checked inference in an ordinary run, so parser changes get the engine-agreement check without the whole checked run.

### KRS

[KRS](../krs/README.md) lowers its definitions through these crates, and its crates (`krs/crates/*`) are workspace members, so the loop above builds, lints, and tests them too; `-E 'package(/^krs/)'` selects them in a filterset.
A change that breaks KRS fixes KRS in the same change: there is no k-rust pin to move.
Beyond its Rust tests, KRS has gates (`krs/tests/<gate>/verify.py`) that compare its emitted K and its route through these crates with Java K results; `scripts/gates.toml` names them:

- `krs-light` (certification, owed by a change to krust's sources or to KRS): every gate but the browser and heavy ones, as many at a time as the available memory has room for at 3 GiB each (`KRS_LIGHT_JOBS` overrides).
  The gates build their tools (`krs`, `krs-gate`), the packages they check, and the collectors `krs` generates for those packages in the workspace's `target/`, so a change to these crates rebuilds each once; the run then removes the collectors of the gates' temporary packages from that target.
  On 2026-10-20, on a 32-core host under a load of about 30 from other work, it took about four minutes after a change to these crates or to KRS, three with nothing changed, and nine from an empty target;
  most of that is the gates' several hundred `krs` invocations, each of which runs Cargo to build or check a collector;
- `krs-ports-emit` (certification, runs in an agent sandbox): for the complete IMP definition and the three language ports, the steps of each port's heavy gate that read only the port's packages and the `krs` binary (`krs fmt --check`, the `krs check` count and warnings, the `krs expand` digest and its independent compile, two fresh emissions and a cached replay), against that gate's own pins, plus the digest of what the macros hand rustc for every port source file (`krs/tests/ports-emit/verify.py`).
  It owns only that last pin, which `krs/tests/gates.sh ports-emit --record` rewrites; a moved artifact pin is recorded by the port's own gate.
  `--macro-output-only` checks (with `--record`, rewrites) that pin alone and skips the emission: during a schema step, the emission is red until the heavy gates re-record their pins, but the macro output, which does not depend on them, can be checked and recorded already; the full run is owed once the heavy gates have recorded.
  A source file the whole-file expander refuses (two of IMP's test-only files, which define descriptors in inline modules) is pinned by its diagnostics, which do not show its macro output.
  On 2026-10-24, with the tools and port targets warm, under a load of about 15, it took about two minutes with a peak RSS of 1.3 GiB.
- `krs-class` (certification, runs in an agent sandbox): the class tests' full tier (`scripts/krs-class.sh`, the ignored shards of `krs/crates/krs-cli/tests/class_matrix.rs`).
  Every case `krs_test_support::class_matrix` generates (one construct in one slot of an otherwise accepted base: readable records and claims, `cells!` rules, initializers, every term shape at the term positions of every sentence form, bare variants under a module-level import, and the readable records and `cells!` rules again on a base with driver commands and a Set collection whose instances hold a map cell) goes through Cargo, rustc, the collector, and `emit-k`'s lowering, and a refused case must be refused with one error, carrying a registered KRS author code (not an internal or environment one), located, by its primary range or one of its labels, inside the case's entry (or the site its mistake class names), without a panic or an internal error; and it must do what `krs/tests/class-matrix/expected.toml` says: be refused with the code of its mistake class, or be accepted and emit the K the table records.
  The cases of one base share batch packages, one command constructor per case; an error is attributed to the case that holds it, and the batch is collected again without the refused cases, so each case is judged from the descriptors of the base and its own.
  Each accepted case that is no initializer is then printed by `krs expand` with the others of its batch, and the printed source must emit the case's sentences again, up to alpha-renaming and the `...` spellings of rests and frames (K3); the shards print how many cases of each form are byte-identical, equal after that normalization, different, or refused when printed.
  Each accepted case's definition, its base and the case alone, must then pass the judgement `krs check` makes on the native routes (K6, `krs_cli::CollectedDefinition::check`): the capability tables, `krs build`'s native compile on both backends, and the run commands' definition load, so a case KRS accepts but no `krs` command can build, run or prove is red; the accepted cases of a batch are judged as one definition when its sentences are exactly theirs, and a refusal is bisected down to the case alone. K6 compiles natively, so the tier links the Z3 release `krs/Krs.lock` `[solver] linked` names (5.3.3) as the other KRS gates do, and `KRS_CLASS_NATIVE=0` skips it.
  Each case K6 accepts then runs on that compile (K7): its program, written by its slot's driver from the generator's witness of the case's construct (a ground term it matches) or for its value (what it denotes), is configured and run as `krs run` runs a file, bounded by the driver's step count and a time limit, and its sentence must apply, with the stated value where the generator states one, and not apply on a counter-witness; `KRS_CLASS_RUN=0` skips it.
  Its `runs` shard runs the readable records and `cells!` rules: each is instantiated again on the run base, whose driver commands write each cell kind's witness, counter-witness or old value in one step, as the twin of its machine-base case, judged by the same refusal rules and emitting the same K, and the run must show what the spelling matches or writes in its cell (a leaf, the computation, a list, a map, a group, an optional cell, a List collection's and a Set collection's instances).
  Its `attrs` shard writes every sentence attribute (each key of a sentence's marker and each helper beside it, read from `krs-syntax`'s attribute parsers, found by a scan of the parser files, by a coverage test) on every sentence form, and a few placements and combinations (a helper before its marker, two conditions, `#[doc]` and `#[cfg]` on a clause, `recursive` on a production, `smt_lemma` of an `smtlib` function), accepted or refused as the generator's oracle states from what the attribute denotes on that form, a refusal's class naming the mistake whatever the form, an accepted one run by K7 to show what it does (a failing condition or postcondition, `owise`, two priorities with opposite winners, `heat`/`cool`, `result`); and every class carries `advice` in `expected.toml`, `"none"` or the cases (an ID or a `{form}` template) that write what its refusal advises, which must be accepted, pass K6 and run as K7 states, and which must write the form each refusal proposes (K8, keyed `k8/<case ID>`), a refusal that advises a form its class marks `none` being red.
  Its `k5` shard breaks the header of each of the 53 entry points in one package that uses them all, and requires exactly one diagnostic under `krs check` and under plain `cargo check`.
  On 2026-10-25, under a load of about 50 from other work, the whole tier took 21 minutes on one worker (the script then sized workers by CPU load; it now sizes them by available memory, 3 GiB each), with a peak RSS of 2.7 GiB and 30 GB of scratch at its end (removed); under a load of about 10, before K3, K4, and K5 were added, five workers ran the five case shards in 200 s.
  Its `k4` shard compares KRS's five sort judges with k-rust's subsort relations (`compute_subsorts`, `compute_disambiguation_subsorts`) of each generated base's emitted definition, as k-rust adapts and loads it.
  `krs/tests/class-matrix/expected.toml` decides every case (a new case needs its entry), its accepted K written by `scripts/krs-class.sh --record` and reviewed as a diff, and `pending.toml` lists the cases known not to conform, each with its finding and its exact deviation, and `findings.toml` registers each finding's owner (a ticket or a step) and kind; `krs/tests/class-matrix/README.md` says how to run one shard and how to record a deviation.
- `krs-ports-rust` (heavy, at a host UID): the four port gates with `--artifacts-only`, which add the ports' Clippy, tests, MSRV check, and rust-analyzer probes, as many at a time as the available memory has room for at 8 GiB each (`KRS_PORTS_JOBS` overrides).
- `krs-imp`, `krs-kevm`, `krs-kmir`, `krs-kwasm` (heavy, at a host UID): the complete IMP definition and the three language ports, through their native compile, behavior corpus, and proofs; run several at once only when the available memory has room for them.
- `krs-tour-pages` (certification, owed by a change to one of the three site pages whose proof claims `tour-proof-evidence` checks against KRS's pinned results): that gate alone (`krs/tests/gates.sh tour-pages`).
  No other KRS gate reads `docs-site/`, so an edit to any other page owes no KRS gate; the site's own checks are in `docs-site/README.md`.
- `kore-native-documents` (certification, at a host UID; owed by a change to krust's sources, the napi binding's crates, or the native kore.k flow's documents and tools): `krs/semantics/kore/native/check-documents.sh` builds krust, kcompiles the native `kore.k`, and builds a debug napi binding, all in `target/kore-native-documents`, then checks that every native control's `kore-k.toml` is current (`tools/expect.ts --check`, under bun and node), that every mutation's premises are listed and every premise is broken (`tools/premises.ts`), that `N3.json` and `N1.json` are current, and that `kore-syntax.k` parses each accept case and refuses each reject case of `native/parse-cases.sh` (its exit status).
  It exits 1 when a check fails and 2 when a build fails or a runtime cannot load the binding.
  A bun or node packaged by Nix needs `K_RUST_NAPI_NIXPKGS`, the nixpkgs flake reference the runtime comes from (the setup flake's nixpkgs ref, the argument `crates/k-rust-napi/scripts/build-native-nix.sh` takes), set in the environment; the value goes in no tracked file.
  It is human-uid because n1 and n3 read the kompiled caches under `/artifacts` and the build uses the host's Nix and npm stores. On 2026-11-27, warm, it took 109 s with a peak RSS of 1.2 GiB.

`krs/tests/gates.sh lint`, which `krs.yml` runs, lints the standalone test packages (`krs/tests/support/packages.py`) with Clippy and checks them on the MSRV; the gates only format-check them, since the lint judges the packages' source rather than what KRS does with it.

The gates build `krs` with the Z3 release `krs/Krs.lock` `[solver] linked` names (5.3.3): by default its published build, downloaded at build time, so they need no Z3 on the machine, and under `KRUST_GATE_Z3=system` the library in `KRS_Z3_LIB` (or the Nix store).
They check that library's release and the release each `krs` and `krs-gate` they build links; the IMP gate's artifact probe needs the library on both routes.
The gates replay Java K results from a per-user cache; a cold cache runs K 7.1.337 through `KRS_K_BIN` or `PATH` (`krs/README.md`, "Prerequisites").
When a change alters an output a gate pins on purpose, rerun that gate with `--record` and review the pin diff with the change; `--record` never rewrites an input pin.

#### What each KRS gate observes

The registry's path patterns name the changes each KRS gate is a candidate for, because the gate observes what they change; `scripts/run-gates.sh --list --changed BASE..HEAD` lists the candidates of committed work and `--list --worktree` those of uncommitted work.
A candidate is assessed against the change, not run by rote: run the checks the change justifies, and report one that contention keeps from running as pending.

The heavy port gates observe, in order: the port's Rust checks (Clippy, tests, the MSRV check, rust-analyzer), which see the macro output, the facade crate, and the toolchain; its formatting, `krs check` warnings, expansion, and emitted artifacts; and its native compile, behavior corpus, and proofs, which read the `definition-ir.json` that `emit-k --ir` writes through the native code (`krs-ir`, `krs-ir-levels`, `krs-k-rust`, `krs-exec`, `krs-unparse`, `krs-gate`) and krust; IMP's also run `krs build` and `krs run`, so they read `krs-cli` too.
`krs-ports-emit` checks the middle layer against the heavy gates' own pins and pins the macro output, so while it passes, a heavy gate's later layers would read the same bytes through the same code unless that code changed.

| A change to | Candidates | Not candidates, and why |
|---|---|---|
| `docs/`, Markdown, `krs/docs-plan/` | none but `scripts/repo_hygiene.py` (the registry's `repo-hygiene`, seconds), which every change owes; under `krs/`, also `python3 krs/tests/repo-hygiene/verify.py` (seconds), which scans every tracked file of KRS | no other gate reads them |
| a `docs-site/` page | the site's own checks (`docs-site/README.md`); `krs-tour-pages` for the three pages it reads | every other KRS gate: none reads `docs-site/` |
| `krs-fmt` | its crate tests, `krs-light`, `krs-ports-emit` (the ports' `krs fmt --check`) | heavy: formatting reaches no emitted K, and the ports' format check is in `krs-ports-emit` |
| the browser crates (`krs-expand-wasm`, `krs-wasm-abi`, `krs-lesson-policy`) | their crate tests, the `krs.yml` wasm lints, the browser gates; `krs-light` by its path set | `krs-ports-emit`, heavy: neither the `krs` binary nor the ports link them |
| the collector, compiler, or CLI (`krs-collector`, `krs-compiler`, `krs-cli`), diagnostics included | crate tests, `krs-light`, `krs-ports-emit`, `krs-class`; `krs-imp` for `krs-cli`, whose `build` and `run` IMP's later layers execute | the other heavy gates, while `krs-ports-emit` passes: the ports compile without errors, their warnings and artifacts are pinned, and identical artifacts give the later layers identical inputs |
| the parser and expander (`krs-syntax`, `krs-expand`, `krs-diagnostic`) | as above (`krs-imp` aside); `krs-ports-rust` when the macro-output pin moved | full heavy, while no artifact pin moved |
| the facade or the macros (`krs`, `krs-macros`), or `Cargo.lock` | as above, and `krs-ports-rust` | the macro-output digest does not see spans inside a segment, which can change what Clippy treats as macro code, nor the facade's API |
| the native code, the port harness (`krs/tests/gates.sh`, `krs/tests/support/`, `krs/Krs.lock`), or krust | crate tests, `krs-light`, `krs-ports-emit`, all four heavy gates; `krs-class`, whose K6 compiles and loads every accepted case's definition natively as `krs check` does, whose K7 runs each accepted case's program on it, and whose `k4` shard reads krust's definition loader and relations | none: the later layers run this code, and nothing cheaper pins it |
| a port (`krs/semantics/<port>/`, `krs/tests/<port>/`, its pins included) | `cargo test --manifest-path krs/semantics/Cargo.toml`, `krs-ports-emit`, that port's heavy gate | the other ports' heavy gates |
| the class tests' generator or table (`krs-test-support`, `krs/tests/class-matrix/`) | `cargo test -p krs-test-support`, `krs-class`; `krs-light` by its path set | heavy, `krs-ports-emit`: no port reads them |
| one light gate's directory | that gate (`python3 krs/tests/<gate>/verify.py`); `krs-light` by its path set | heavy, except IMP's, for the corpora IMP reuses |

When `krs-ports-emit` fails because a port's artifact moved on purpose, the port's own gate records the new pins with `--record`, and that pin edit makes the port's heavy gate a candidate; when only the macro output moved, `krs/tests/gates.sh ports-emit --record` records it, and the moved pin makes `krs-ports-rust` one.

### k2lean

[k2lean](../k2lean/README.md) generates Lean 4 libraries from krust's KORE; its generator (`k2lean/crates/k2lean`) is a workspace member, so the loop above builds, lints and tests it: unit tests, and snapshot tests that generate the Lean projects of small krust-compiled fixtures (`k2lean/tests/fixtures`) and compare them byte for byte.
After an intended change of the generated Lean, `k2lean/tests/fixtures/regen.sh --bless` rewrites the snapshots; without `--bless` it first recompiles the fixtures with krust.
Its gate (`k2lean/tests/gate.sh`) regenerates every library and demonstration from the K sources in a work tree of its own (`target/k2lean-gate/` by default), builds them with Lean, and compares the open-obligation sets, the axiom guards, the `k2l_preserve` counts, kimp's golden cases and step traces, the recorded outputs and the hash of every generated file (not of the open lists and hand modules a person writes, which the builds check) with its baseline (`k2lean/tests/baseline/AREA.toml`, and the recorded outputs in `k2lean/tests/expected/AREA/`); `scripts/gates.toml` names its tiers:

- `k2lean-light` (certification, owed by a change to krust's sources or to `k2lean/`): every entry of tier light, in every area of the table below.
  It needs krust, the pinned K release's `kompile` with its LLVM backend (kimp's interpreter for the step traces), the K and kimp sources at their pins, Lean through elan, and `z3` (the generator's rule-pair classification and overlap witnesses).
  On 2026-10-24, on Lean v4.34.0 and a 32-core host, a run from an empty work tree took 1,103 s (1,552 s of CPU, 4.1 GB peak) under a load of 28 to 31 from other work (one-minute averages at its start and end), and one with nothing changed took 26 s (measured on Lean v4.30.0, before the libraries of the invariant closers and the widened invariants were added);
- `k2lean-heavy` (heavy): light, then every entry of tier heavy: SIMPLE (its acceptance against krust and the K tests' `.out` files), SIMPLE's invariants, the classification of SIMPLE's pairs of rules for confluence modulo scheduling (`simple-confluence.toml`), and the claims.
  A run from an empty work tree took 2,709 s (3,343 s of CPU, 8.5 GB peak) on the same host, under a load of 26 to 56, and one with nothing changed 50 s (on Lean v4.30.0, with fewer entries); in the run that moved k2lean to Lean v4.34.0, that peak was the lake build of SIMPLE's `Terms` (8.5 GB, where Lean v4.30.0 took 3.3 GB).
Since 2026-10-25 every library is generated in the arity-indexed term universe (`k2lean/docs/design.md`, §2.1) except the per-sort holdouts that section lists, and `gate.sh list` prints each entry's encoding (`arity` or `per-sort`, the `encoding` field of its registry entry).
kimp and SIMPLE are also generated per-sort (`kimp-ps`, light; `simple-ps`, heavy), which keep the per-sort encoding under test while it exists, and their golden cases, step traces and SIMPLE cases are compared with kimp's and SIMPLE's recorded outputs (an `OUTPUTS` entry with `same_as`, which names the recorded output it must equal and is never recorded itself), so both encodings stay cross-checked while the per-sort one is in use; the former tier `k2lean-arity` (`gate.sh arity`), which did that comparison the other way round, is gone.

`k2lean/tests/gate.sh list [TIER]` prints every registered entry with its area, kind and tier.
Each entry belongs to one area, which registers it in `k2lean/tests/areas/AREA.sh` (its generator calls and the phase that builds it) and `k2lean/tests/areas/AREA.py` (what is measured, with the entry's tier), and owns its baseline file and recorded outputs:

| area | owns |
|---|---|
| `core` | kimp with its golden cases and step traces, KRS IMP, determinism along the rule index (`kimp-d2`, `ovl`), rules with `ensures` (`ens`), the fixture `freekey`, SIMPLE and its acceptance, the synthesized termination measures (`kterm-ar`), kimp and SIMPLE in the per-sort universe (`kimp-ps`, `simple-ps`), the generator's test count and the allowed axioms |
| `invariants` | the kind 1 invariant libraries and KRS IMP's sidecar invariant, the negative check, the kind 2 demonstrations and the kind 2 template |
| `relational` | `relate` (ImpRel, ImpMut, the fixture self-relations) and `refine` (ImpUnroll) |
| `soundness` | `soundness` (ImpTypes) |
| `confluence` | `confluence` (RaceConf; UtxoConf, the views by process of the fixture utxo; HandoffConf and HandoffSeqRel, the fixtures handoff and handoffseq; DrfConf, a slot refuted by two runs of a program; RaceLogOwConf and JobsOwConf, modulo an equivalence with priority ranks; SimpleConf and the classification of SIMPLE's pairs of rules) |
| `noninterference` | `noninterference` (ImpNI; ContractNI, up to disclosure, the fixtures contract and contractsec; with priority ranks, ImpOwiseNI and ContractOwiseNI) |
| `claims` | `claims` over kimp's specifications, the claims under kimpinv's invariant, and the claim transferred along ImpRel's bisimulation (heavy); IMP++'s claims, a `Step` that is not a function, kstrict's, whose framed claim steps by the cases of `Step`, and kprio's (the fixture `prio`), a decoder of bit patterns against an independently written table at one opcode and over a family of opcodes, with the family's swapped claim refuted by hand, and some of kprio's equations by their own rows alone (light) |

The areas run in that order, and an area's phase may use a library an earlier area built.

A tier fails on any regression and passes when an open set shrinks, printing what to lower; after a deliberate change, read the `FAIL` and `NOTE` lines and record the new baseline with `k2lean/tests/gate.sh accept --area AREA`, which refuses a run with a failed step.
It writes only that area's baseline file and recorded outputs, and refuses, naming the entries, when another area's measured entries differ from that area's baseline; `accept` without `--area` writes every area.
A run keeps a copy of the baseline and registry it started from (`measured/against/`), so another area's difference that is only that area's baseline moving since the run started (another branch landing) does not refuse: when the run measured that area exactly as its starting baseline records it, the current baseline of that area stays.
`accept --area AREA` refuses when AREA's own baseline changed since the run started; a change since then that reaches AREA without moving any entry (the prelude, a tactic) is the rerun's job, not the check's.
A recorded output is rewritten only when its content differs after the normalization the comparison applies.
The gate starts every library from its tracked open-obligation list (`k2lean/generated/*/open-obligations.txt`), so it finds a proof that stopped working but not one that started working; `GATE_RETRY_OPEN=1` attempts every open obligation again, except those marked refuted.
An entry marked `| refuted` (or `| refuted hand`) is a statement shown false, whose refutation the library's axiom guard checks (`#k2l_refuted`; `k2lean/docs/design.md` §3); the baseline records it under `refuted`, apart from `open`.
A confluence demonstration's slots are compared by name, from the statuses `k2l-eval --result` reads in its built environment: each is generic, by hand or refuted as its open-joins list marks it, or open, and the baseline records each with the identity of its statement (the fingerprints of the statement and of the definitions it reaches).
The one change that fails by itself is a slot that was generic and no longer is while its statement and those definitions are unchanged (or the result does not say); a slot that appears, disappears, or changes status after its statement changed is listed for the landing note to explain, and a list mark the result does not bear out fails.
An entry may move from open to refuted; one that is open again, or proved, or newly refuted without having been open, fails until accepted, since its statement changed.
Each library prints a G1 line: stated, proved, refuted, open.
`k2lean/tests/gate.sh` with no argument lists its environment variables, and `k2lean/docs/invariants.md` (section 10) shows how to put a new invariant under the gate.

### In CI

| When | Workflow | Checks |
|---|---|---|
| Every push and pull request | `ci.yml` | formatting; the benchmark registry and reference cache (`kbench validate` and a dry run); the MSRV `cargo check`; build and clippy with Z3; the workspace suite under nextest and checked inference (`ci-checked` profile); doc-tests; `scripts/measure-ratchet.sh`; the Node-API and WebAssembly packages' builds and tests; portable clippy; the portable subset (k-rust's library tests, `inner_parser`, `definition_regex`, and `k-rust-wasm`); `k-rust-backend` and `k-rust-domain` without the backend's `z3` feature; the `wasm32` build; the dependency-free regex crate; the scripts' Python unit tests (`scripts/script-unit-tests.sh`) |
| A push or pull request that changes a trigger path | `nightly.yml`, called from `ci.yml` | the full portable suite of `k-rust`, `k-rust-wasm`, `k-rust-backend` and `k-rust-domain`, and the system-linked Z3 acquisition check (`scripts/z3-acquisition-check.sh`), each when its own trigger paths change |
| Every night on the default branch, or on demand | `nightly.yml` | both path-triggered checks (the portable suite with its doc-tests), `scripts/backend-smoke.sh` with the release `krust` and the pinned K release's LLVM backend, and the value-contract oracle (`crates/k-rust-backend/src/tests/definedness_oracle`) at 20,000 random definitions with a date-derived seed printed in hexadecimal |
| Every week, or on demand | `differential.yml` | the reference differential gates, the `weekly` entries of `scripts/gates.toml` |
| Every week, or on demand | `k2lean.yml` | `k2lean/tests/gate.sh light`, the `k2lean-light` entry of `scripts/gates.toml`, with the pinned K release and Lean |
| A push to `main`, or a pull request that changes the workspace manifests, `crates/`, or `krs/` | `krs.yml` | KRS's tour verifiers, gate support tests, repository hygiene, documentation, feature and `wasm32` lint variants, the standalone test packages' Clippy and MSRV checks, the `semantics/` workspace, and the browser worker |

`scripts/ci-changed-paths.sh` defines the trigger paths and decides which path-triggered checks a push or pull request needs.
The full portable suite follows the sources and tests of `k-rust` (including the embedded prelude), `k-rust-backend` and `k-rust-wasm`, the sources of `k-rust-domain`, `k-rust-kore` and `k-rust-regex`, the build scripts of `k-rust` and `k-rust-backend` with the registry (`kcore/open-points.toml`) and the catalogue's `entry.toml` files the backend generates its registry table from, the crate manifests, the lockfile and the nextest configuration; the acquisition check follows the manifests, the lockfile, the script, `z3_acquisition.rs`, `inner_rules.rs` and `examples/z3-inference.k`; a change to the workflows or to the script triggers both.
A push is compared with the commit before it and a pull request with its merge base; a new branch, a force push, a previous commit missing from the clone, or a failing comparison runs every path-triggered check.
A check that is not needed appears as a skipped job, which GitHub counts as passing for a required check.
A failed scheduled run shows only on the repository's Actions page; `gh run list --workflow nightly.yml --limit 1` reads the latest one.

### Reference gates, the conformance ratchet, and coverage

The reference gates need the pinned reference toolchain and checkouts (README, "Compatibility evidence").
Every gate, tool and scheduled check outside `cargo test` is an entry of `scripts/gates.toml`, and `scripts/run-gates.sh --changed BASE..HEAD` runs the entries a change owes: those with a path pattern that matches a path the change touched, or whose own entry it changed (`--list` shows the selection without running it, `--worktree` asks about the uncommitted work, `--touched PATH` about one path).
The reference-output cache (below) replays unchanged reference results, so a repeated run costs mostly the krust side.
The gates build krust and the comparator with Cargo's default features, which download the Z3 release; `KRUST_GATE_Z3=system` builds them with `--no-default-features --features cli` instead, the same features linked to the Z3 the build environment provides (for example under `with-z3-static-5.3.3`); `scripts/backend-smoke.sh` follows the same selection when it builds krust itself (without `KRUST_BIN`).
`KRUST_GATE_TARGET_DIR` and `KRUST_GATE_INVARIANT_CHECKS` (`scripts/reference-memory-guard.sh`) select the gate krust's target directory and its kompile invariant checks.

Every reference entry is owed by any change to the sources krust is built from, since kompile itself runs backend code; the entries differ in the harness each runs.
Beyond what the registry selects, run `scripts/conformance-ratchet.sh --cases` with a subsystem's cases (`scripts/conformance/subsystems.toml`) after a change to that subsystem's code, and `scripts/conformance-ratchet.sh --all` after a change to the conformance driver or before merging an integration branch.

No workflow runs the ratchet: its LLVM recipes need the pinned reference tools under a user systemd scope (see "Manual conformance acceptance"), so even `--all` is a manual run.
`scripts/reference-fixtures-refresh.sh` is for reference pin moves only.

`scripts/coverage.sh` measures which production lines the Z3 and portable suites execute, per crate, per test and per algorithm card; its header documents the options and the report.
It is a manual check, not a gate: run it before removing tests or restructuring a suite, and now and then to follow the trend.

## Choosing a test home

| Contract | Test home | Expected answer |
|---|---|---|
| Internal algorithm, invariant, or algebraic property | The owning module's tests | A stated invariant, independent calculation, or property |
| Backend orchestration (`k_rust::backend::*`) | The module's inline tests, or CLI/RPC tests when rendering contributes | One host-independent operation plus the surface-specific rendering contract |
| Public subsystem behavior across modules | The subsystem's integration test under `crates/k-rust/tests` | A concrete contract, optionally backed by a committed reference artifact |
| CLI options, process status, RPC schema, or host binding behavior | CLI, RPC, Node, or WASM surface tests | The public surface contract |
| Compatibility requiring a running reference | The applicable `scripts/reference-*.sh` gate and `scripts/reference-differential.toml` | Output from the pinned reference toolchain |
| Broad upstream corpus exploration and acceptance tracking | `scripts/conformance/run.py` and `scripts/conformance/expectations.toml` | Upstream recipes, recorded outputs, and confirmed live oracles |
| Execution and proof results of the pinned WASM semantics with the in-process backend | `scripts/wasm-execution-gate.sh` and `scripts/wasm-execution-gate.toml` | The recorded exit statuses, final configurations, proof verdicts and failed proofs' output digests; a change is a behavior change to explain |
| The load-time critical-pair check's verdict on whole definitions (FUN, SIMPLE, KOOL, WASM, IELE, the overload cases, and issue-4114 and KEVM, which withdraw claims) | `scripts/value-contract-corpus.sh` and `scripts/value-contract-corpus.toml`, on the definitions the conformance driver compiled (the ratchet runs it on the cases it measured) and on WASM and KEVM, compiled by the script | The recorded verdicts and counts; a change is a precision or cost change to explain |

A kompile stage's contract belongs in its pass module, stated on the definition the pipeline hands that stage: `kompile::stage_harness::run_to_stage` (test-only) loads a prelude-free source with the load options `kcompile --no-prelude` uses, compiles it with the compiler's own driver, and returns what the named stage received and produced in that compile, so the test needs no hand-built input that later drifts from what the earlier stages produce. The source declares the `BOOL` and `INT` productions the stages generate terms of, and must compile in full: the harness fails the test when the named stage succeeds and the rest of the compile rejects the definition.
A backend semantic contract belongs with backend tests even when it was discovered through a CLI command.
When its input is a definition only the frontend writes (one that imports the prelude), the test compiles that definition in-process and hands the KORE to the backend (`crates/k-rust/tests/all/proof_semantics.rs`, `execution_semantics.rs`), so no committed KORE goes stale when the frontend changes; the CLI test of the same definition stays for what the CLI adds (verdict lines, printed results, exit status).
Within `crates/k-rust-backend`, a contract stated through `pub` items belongs in `tests/backend/`, one that needs a `pub(crate)` entry point in `src/tests/`, and the invariant of a private helper stays inline next to the helper.
A separate CLI test is warranted when argument handling, initialization, rendering, or process status contributes to the defect.
Snapshots are an assertion format within these homes, not a separate test system.

Tests must declare the capabilities their fixtures require.
The embedded standard prelude is portable: it loads without Z3, under either backend's module exclusion, to the same definition as in the native build (`inner_rules::the_standard_prelude_loads_to_the_same_definition_in_both_builds`), so loading it is not by itself a reason to gate a test.
A test that runs the `krust` binary (`CARGO_BIN_EXE_krust`) needs the `cli` feature: the binary is `required-features = ["cli"]`, so a portable build defines the variable but never builds the file it names, and a binary left in the target directory by another build would not be built from the tested sources. Gate such a test, or its whole file, on `cfg(feature = "cli")`; cargo then builds `krust` before the test runs.
Frontend tests that require parametric inference, or an ambiguous forest outside the portable decision described next, belong to the native `z3-inference` feature, even when their final assertion concerns another subsystem.
An ambiguous forest is portable when every tree is monomorphic and has a greatest typing (`inner/parser/inference.rs`, decided on the forest whatever its number of trees), unless trees of one typing instantiate formal parameters differently and do not all lower to one term; other ambiguous forests also need the native feature.
The native engine keeps every reading that some formal-parameter vector types, so `prefer`/`avoid` decides among such readings (`Encoding::admissible_parameters` in `inner/parser/z3_inference.rs`); the portable engine still leaves them to it.
Alternatives that are equal once bracket nodes are erased are one reading, whose instantiation the `K`/`KItem`/`Bag` preference picks (`LivenessGraph` reading classes); the concrete instances of one parametric production are already one production of the parsed term, since the parser gives each of them its family's production index (`Production::term_production`).
Portable tests must cover the supported subset and explicit `Z3InferenceRequired` boundary.
Use a reduced fixture when the contract can be exercised without native inference; do not require the full prelude merely for convenience.
Feature selection changes which contracts can run, not their subsystem ownership.

`scripts/conformance/subsystems.toml` is the shared registry of subsystem names, source ownership, and reference fixture homes.
The fixture validator checks the registered homes; the census uses the same mapping.
A dedicated subsystem test retains that subsystem's ownership even when it consumes a shared fixture from another directory.
For generic surface tests, a referenced fixture home supplies the semantic owner when available.
Fixture directory names and the historical `subsystem` field in fixture manifests identify storage homes; they are not an additional subsystem taxonomy.

## Turning a conformance failure into a regression

1. Reduce the failure and identify the owning subsystem and contract.
2. Establish the expected behavior from the contract and, when necessary, the pinned reference.
3. Add a focused Rust regression in the owning subsystem, including a contrasting valid or invalid case when it distinguishes the contract.
4. Preserve small reference-produced evidence under `crates/k-rust/tests/fixtures/reference` when needed, using its provenance and refresh conventions.
5. Keep the upstream case in the broad conformance expectations.
   Add a curated live case only when it protects a distinct compatibility boundary that the existing gates do not exercise.

One fixture may support multiple assertions; tests must not duplicate an entire frontend or backend pipeline merely to give the same fixture another home.
Reference attribution documents where an expectation came from.
It does not establish completeness, and the census is an inventory rather than a maturity score.

## Manual conformance acceptance

`scripts/conformance/expectations.toml` records each case's historical `baseline_verdict` and the newer `accepted_verdict` and `accepted_stage` from certification.
The acceptance metadata identifies the full certification that established the initial floor, including its measured revision and source-results digest.
Per-case `accepted_basis` records later measured increases to the acceptance floor.
These are recorded measurements, not a claim that the current checkout has been recertified.

Initialize a local log without private history or a reference installation:

```sh
scripts/conformance-ratchet.sh --seed-acceptance --label accepted --log target/conformance/ratchet.toml
```

After configuring the pinned reference tools, measure selected cases and retain their logs:

```sh
scripts/conformance-ratchet.sh --label change --cases append --log target/conformance/ratchet.toml --runs-dir target/conformance/runs
scripts/conformance-ratchet.sh --audit --log target/conformance/ratchet.toml
```

Selectors are combined as a union: `--cases NAME...` selects named cases, `--stage STAGE` selects their historical baseline stage, and `--all` selects every case.
Stage selection uses `baseline_stage`, which stays stable as the implementation progresses; inspect current per-step results to identify the affected contract.
Version-1 logs with historical ownership fields remain readable and retain their original entries, but new entries and reports contain only measurements, deltas, and exclusions.

The required rank is at least the versioned acceptance rank and the local log's first measured rank.
A fresh log or a different driver version must not lower the versioned floor.
Existing exclusions still apply; reference errors remain explicitly reported oracle changes rather than evidence of a Rust pass.
A case with step exclusions is ranked by its remaining steps (its logged `ranked_verdict`), and a case exclusion leaves the case unranked ([compatibility.md](compatibility.md#driver-scope)).
A run records the scale of its ranks (`ranking`); a rank logged on an earlier scale still bounds the floor, the case's first rank on the current scale bounds it too, and comparing against a run on another scale is a driver change.
The rank is a coarse outcome ordering, not proof that every recipe or pipeline stage is covered.
Review per-step results when accepting a change.
Under the `RLIMIT_AS` fallback of `scripts/reference-memory-guard.sh`, the pinned LLVM interpreter cannot start because it reserves 2 TiB of address space; LLVM-recipe steps whose text differs therefore report `reference-error` in a sandbox and require a host-UID run under a user systemd scope for a verdict.
The pinned `kore-exec` and `kore-rpc` executables accept the threaded-runtime `GHCRTS=-N1` bound, while `kore-parser` and `kore-match-disjunction` are non-threaded and reject it.
The conformance driver therefore clears `GHCRTS` for parser calls and for `krun --pattern`, which delegates to `kore-match-disjunction`, and gives the other reference calls `-N1`, or `REFERENCE_GHCRTS` when it is set.
A caller's `GHCRTS` reaches no reference call: the gates' guard removes it (README, "Compatibility evidence").

Every accepted non-`match` verdict is either justified by an exclusion category with an inline reason or is pending work with an empty exclusion and a measured reason ([compatibility.md](compatibility.md#driver-scope)); `crates/k-rust/tests/all/conformance_ratchet.rs` fails when a committed accepted non-`match` verdict has neither.
That reason is the whole justification for a pending case, so judging one needs nothing beyond the log and the expectations file: a non-excluded case measured below `match` is either at or above an accepted non-`match` verdict, whose reason states the pending work, or below its required floor, which `--audit` lists and fails on with status 3.
Ticket identifiers never appear in the expectations file.

Update accepted verdicts only after inspecting the measured result and its reference evidence.
A lower floor requires a documented contract or scope change; a failing run is not sufficient reason to lower it.
Do not commit full measurement histories or temporary run output.

Expensive reference runs remain manual and selected according to the affected contract.
Changes to CI coverage, frequency, or resource budgets require a separate cost decision.

A `step_budget` in `scripts/conformance/expectations.toml` bounds the CPU seconds of one krust program execution (`RLIMIT_CPU`), and its companion `step_wall_budget` bounds that execution's wall seconds.
The budgets exist so that one divergent program cannot consume the case budget of the programs behind it: the program's own CPU time measures divergence without depending on the other jobs on the machine, and the wall budget, set well above the program's measured cost, ends a program that stops accruing CPU time.
The case budget still bounds the wall time of the whole case, and must leave room for the rest of the case after a step that uses its whole wall budget.

### Reference-output cache

The reference gates (`scripts/reference-*.sh`, through `scripts/reference-cache.sh`) and the conformance driver replay a pinned reference tool's result when none of its inputs changed (`scripts/reference_cache.py` defines the key and the entry).
krust, every comparison, and every pin check still run; a hit restores the reference's exit status, streams, and files byte for byte from a digest-checked entry.
`REFERENCE_CACHE` selects `on` (the default), `off`, `refresh` (recompute and overwrite), or `verify` (recompute each stored result, and fail when the fresh one differs beyond the reference's run-to-run variation: line order, generated-name numbering, binary artifacts, and any difference a second fresh run does not reproduce).
The default is `off` when `CI` is true, because CI keeps no cache between runs, and always `off` under `REFERENCE_DIFFERENTIAL_ALLOW_UNPINNED=1`.
Entries live per user under `${XDG_CACHE_HOME:-~/.cache}/k-rust/reference-outputs/v1` (`REFERENCE_CACHE_DIR`), and an entry older than `REFERENCE_CACHE_MAX_AGE_DAYS` (14) is recomputed.
The conformance ratchet runs every fourth measured `--all` run of a log in `verify` mode unless `REFERENCE_CACHE` is set.
Each gate prints its hit and miss counts; the conformance driver records each step's reference calls as `reference_cache`.
`scripts/reference-fixtures-refresh.sh` runs the reference tools directly and never reads the cache.
Three reference runs of the gates stay uncached: the MIR gate's kmir Python step, whose Python environment the manifest does not pin (the krun after it is keyed on the pattern it writes), the RPC gate's oracle server session, whose responses depend on every earlier request to the same server and which costs under two CPU seconds, and the execution gate's one-request reference simplifier session (N41).

## Comparator evidence

`scripts/reference-normalisations.toml` records the permitted normalizations and exclusions.
[Compatibility decisions](compatibility.md) explain the governing semantics and reference evidence; each conformance exclusion category points to the applicable policy.
The execution comparator first compares normalized structures and may use k-rust implication in both directions to establish equivalence of remaining constraints.
That fallback is supplementary evidence: it depends on the same Rust implication implementation being tested elsewhere and cannot independently validate it.
A pair that passes only through it is printed under the N15 label with both constraint sets, and a passing comparison that rests on it ends with an `N15 summary: <count>` line; the conformance driver then records a distinct comparison label and the count as `implication_pairs`, so a prover-vouched pass is never logged as a structural one.
The fallback does not decide emptiness: a direction that `krust kore-implies` answers `valid` only because it finds the antecedent empty (condition predicate `\bottom`) holds only when the reference's own search finds no instance of that antecedent (N48), and a `valid` answer whose condition says neither fails.
Implication correctness must therefore have direct Rust contract tests, including variable-renaming invariance and negative controls.
The conformance driver's C8 comparison (`scripts/conformance/run.py` `compare_simplified_kore`) is supplementary evidence in the same sense: it simplifies the reference's `--output kore` result and the krust result with `krust kore-simplify` before the structural comparison, so it depends on the port's simplifier, which must have its own contract tests, and it cannot independently validate that simplifier.
A step that matches only under C8 keeps its text difference and records the C8 comparison label.
A simplification or comparison that fails or is unavailable leaves the text mismatch in place; a reference re-run that produces no result records `reference-error` with the reference's stderr, which is an oracle change and not evidence for either side.
The `oracle_confirmed` field is `true` when the reference re-run reproduces the checked-in output, `false` when a completed re-run refutes it, and `"not-run (reference crash)"` when a crash, timeout, or environmental failure prevents the re-run from producing an oracle.
The driver uses `"not-run (budget)"` when the case budget prevents the confirmation attempt.
An unavailable or inconclusive equivalence check must not be counted as a successful comparison.
No gate comparison drops a disjunct because the port's simplifier reduces it to `\bottom`: that would let the code under test remove the reference's copy of a branch the port lost.
When the reference reports branches it did not refute, an execution case may instead carry `reference-result-simplification-reason`, and the execution gate compares the port's result against the reference result as the reference's own simplifier (one `simplify` request to the Haskell backend's `kore-rpc`) rewrites it, printing the reason with the N41 label; that evidence comes from the reference, not the port.
A compile case may carry `lifted-cells`, the rule labels and cells of rules that write a cell inside a cell that does not contain it, with a written `lifted-cells-reason`; the semantic KORE comparison then compares those axioms with the port's cell replaced by the variable the reference has in its place (N45, [Cells written inside another cell](compatibility.md#cells-written-inside-another-cell)).
The manifest names those cells, not the port's own cell completion, so the code under test does not decide which of its axioms are excused.

## Harness recipes

These recipes hold on any host; machine-specific paths and memory-guard settings belong in local notes.

Compare a krust definition against an existing reference `definition.kore` without re-running the compile gate:

```sh
K_REFERENCE_KORE=<reference definition.kore> K_RUST_KORE=<krust definition.kore> \
  cargo test -p k-rust --test reference_differential -- \
  --ignored --exact emitted_kore_matches_the_reference_frontend --nocapture --test-threads=1
```

The `--ignored` flag is required: without it the test is skipped and the run exits 0.
A kompile-stage mismatch report names every axiom that mentions a differing generated symbol, so one differing `#lambda` or `#freezer` name hides a second difference in the same axioms; the comparator collapses multi-suffix `#lambda` families first (`scripts/reference-normalisations.toml` N23) and prints the collapsed axiom count per case, and what remains is the difference to read.

Reproduce one conformance driver step with the `krust_cmd` recorded in the run's `results.toml` rather than with a hand-written command.
Under `--io off`, both `krust krun` and the pinned `krun` read standard input to end of file into `$STDIN`, so a manual probe must redirect standard input from `/dev/null` or the step's `.in` file or it blocks with no output at any depth; the driver already supplies one of those inputs.
For every kprove recipe, the driver first compiles a separate proof-ready definition with the kompile recipe's Markdown selector and `--for-proving`, then passes the specification source unchanged through `--compiled-definition` with only the kprove recipe's Markdown selector.
This preserves the frontend boundary between definition and specification parsing; a generated source wrapper does not model that boundary.
The checked-inference probe of a regression case has the shape

```sh
KRUST_TYPE_INFERENCE_MODE=checked krust kcompile test.k --main-module TEST --backend llvm \
  --output-directory <tmp> -I . --builtin-directory <k checkout>/k-distribution/include/kframework/builtin \
  [--warnings all] [--warnings-to-errors]
```

and must run under the same memory guard as the gates.
`--backend llvm` excludes modules attributed `symbolic` and `--backend rust` excludes modules attributed `concrete` (`CompilationBackend::excluded_module_attribute`; [Backend scope](compatibility.md#backend-scope) states what this selection makes of `STRING-BUFFER`), so a checked-inference verdict may differ between the two backends.

The symbolic and MIR execution gates pass the initial pattern to the comparator through `K_DIFFERENTIAL_INITIAL_PATTERN`; every result variable that is not free in it is treated as engine-named and renamed (N4).
The conformance driver applies the same reading to kprint text: every `?Name:Sort` token is renamed by first occurrence per disjunct (C7) except the `?` variables the recipe's `--pattern` text names, and a step whose texts match only after that renaming records `renamed_existentials = true`.
A step whose texts differ but whose reference and krust KORE are equal after `krust kore-simplify` (C8) records `simplified_kore_equal = true`, the C8 comparison label, and the text difference as `text_divergence`; a step where C8 could not establish equality records why in `simplified_kore_divergence`.
`kore-exec --depth N` lists the leaves stuck within `N` steps and drops the leaves that merely reached the limit whenever a stuck leaf exists (`Kore/Exec/GraphTraversal.hs` `checkLeftUnproven`), so one-step symbolic fixtures in `scripts/reference-differential.toml` pin `depth = 2`.

A `driver-delta` label in a ratchet report marks a rank decrease that stays at or above the floor while the driver version changed (`scripts/conformance/ratchet.py`); it is not a pass, and the decrease must be diagnosed like a regression.

## Generative compile test

`scripts/generative-compile.sh [--count N] [--seed S] [--jobs J]` is an exploratory tool, separate from `cargo test`, CI, and the gates.
It generates N small definitions from seed S (`scripts/generative/gen.py`, 1000 by default), compiles each with the release example `crates/k-rust/examples/generative-compile.rs` (built only under the `generative-harness` feature, with the kompile invariant checkers), loads every emitted `definition.kore` in the Rust backend, and triages the rows with `scripts/generative/triage.py`.
A panic, crash, timeout, or backend failure after a successful compilation, an error located in a builtin source, and a rejection that no category of `scripts/generative/expected.toml` explains as invalid input are unexpected; the script then exits 1 and keeps the corpus, and `scripts/generative/reduce.py` reduces a case.
Workers load the prelude once and compile each case against it, about 0.26 s of CPU per case, so the default run takes about 40 s with 8 jobs after a build of about a minute; `--fresh` reloads the prelude for every case (about 0.5 s per case), which is needed to see a case whose syntax changes how builtin rules parse.
The corpus is not committed, since the seed and count reproduce it.
A finding becomes a focused regression in its owning subsystem as described above; `expected.toml` holds only rejections of invalid input, each with its reason.

## Alpha-invariance harness

`crates/k-rust/tests/alpha_invariance.rs` checks one property of the compiler on whole definitions: a sentence and any renaming of its variables that keeps sigils (`?`, `!`, `@`), `_` prefixes and the fixed names `HOLE`, `HERE` and `#Configuration` compile to alpha-equivalent KORE and give the same `krun` answers.
The binding rule it assumes is the KORE rule: after anonymous resolution, anonymity never affects binding, `#Exists V . P` and `#Forall V . P` bind exactly `V` with lexical scope, each `_` is its own variable, and every other variable is bound by its sentence (a rule, context, context alias, macro rule or claim).
A difference is a defect of the compiler whichever spelling it gets wrong, so the harness needs no expected answer for a definition.

Each case loads one definition, renames the sentences in its scope on the parsed definition, relinks the result (`LoadedDefinition::with_definition`), and compiles base and variant through the library route of `kcompile`, with the options of `kcompile --for-proving` for a case that holds claims.
The strategies (`alpha_invariance/rename.rs`) are:

- `fresh`: every named variable to a fresh name;
- `k-index`: every named variable to `K<i>`, the spelling of the strictness variables the compiler mints;
- `rotate`: within each class of sigil and `_` prefix, every name to the name of another variable of the sentence;
- `binder-apart`: every quantifier's variable to a fresh name within its scope;
- `binder-capture`: every quantifier's variable to the name of another variable of the sentence that does not occur in its body, at the same inferred sort, so that the binder shadows it;
- `binder-capture-any-sort`: the same at any sort, since a binder binds exactly its own variable whatever the sort of the one it shadows;
- `binder-capture-sibling`: every quantifier's variable to the name of a sibling binder, a quantifier of the same sentence in a disjoint scope over a variable at another inferred sort, so that one name is bound at two sorts in two scopes;
- `anon-named`: every anonymous variable to its own `_`-prefixed name.

Two routes write the variant as text instead:

- a source twin (`Case::twin`) is an alpha-variant of an inline case's text with every line of the same length, loaded and parsed on its own, so the parser's sort inference sees each spelling (`text-shadow-lhs`, `text-shadow-sibling`); each twin also gives a parse-stage result (`text-shadow-*-parse`), the twin's loaded definition compared as terms with the base's loaded definition in which the twin's binder is renamed in its scope, so the parser's scoping is checked on its own, before any compiler pass reads the parse; a variable twin (`Case::twin_variable`) renames one free variable or local-function parameter instead, and its parse stage renames that variable throughout the base's parse (`text-mark-*`, a written name holding U+E000, which a definition's own `#KVariable` token admits, beside a binder the parser renames apart; `text-shadow-parameter`, a parameter spelled like a variable of the rule at another sort);
- a search twin (`Case::search`) is a search pattern and an alpha-variant of it, and a search pattern (`Case::pattern`) is parsed, renamed by every strategy and written back as text (`<pattern>/<strategy>`); each is compiled against the case's compiled definition by `compile_search_pattern` with the program grammar of the compiled frontend definition, the route of `krun --pattern`, and compared in alpha-normal form; a panic never passes, and two refusals pass only with the same code and the same message up to the variable names.

The comparison reads `definition.kore` and the macros' KORE; it renames each axiom's and claim's free variables by first occurrence and its binders by position, keeping the encoded sigil and `_` prefix (`alpha_invariance/kore_alpha.rs`); it renames the `#lambda` symbols the compiler mints by first occurrence, since their names carry a variable argument's spelling; and it compares each rule's `UNIQUE_ID`, a digest of the rule, on its own.
A claim's `UNIQUE_ID` is not compared: it is kept spelling-based, since an identifier only has to tell a claim apart within its definition (FU-44).
The runs follow `krun`'s route: the compiled definition is internalized with the compiler's rewrite order (`Backend::internalize_source_definition` with `execution_rewrite_order`, which joins the order to the axioms by `UNIQUE_ID`), and every program the case runs is executed from the initial configuration `krun` assembles with `--io off` and empty standard input, under both strategies, `all` and `any` (`krun`'s default); the leaves are compared in alpha-normal form.
A refused base must be refused by every variant with the same error codes at the same lines and the same messages up to the variable names, and a panic, such as a kompile invariant of the test profile, never passes.

The harness has two modes:

- the corpus mode renames every sentence of a corpus definition: the manifest's compile and execution cases (`scripts/reference-differential.toml`), the prelude's own rules, and, in the whole corpus, every tracked K file under `crates/k-rust/tests` (with its last module as the main module, or else the first of its other modules, from the last, that loads; a file that loads with none is listed as left out) and the manifest cases in the `k` and `imp-semantics` checkouts when they are present;
- the generated mode (`alpha_invariance/generate.rs`) builds small definitions with up to three binders per sentence, along the axes binder kind, the bound name's relation to the sentence's other names (fresh, the left side's variable, another binder, a macro parameter, a context alias's variable, a function or `owise` rule's variable, a minted name, anonymous, a name only a `concrete` or `symbolic` attribute mentions), sort (annotated or inferred), position (`requires`, `ensures`, a function argument in the condition, the right side), sentence kind (rewrite, `anywhere`, `simplification`, function with `owise`, `macro`, `macro-rec` and `alias` rules, a context with `HOLE`, a context alias, a claim), the frozen variables of a context (two or more, written in a context or a context alias's variable beside the minted strictness variables, with no cell or in the main cell), the connective around the binder (`#Not`, `#Or`), a binder in a part a stage copies into a second position of its sentence (a rewrite's shared context, a macro argument used twice, a context's body), the sigil of the bound variable (`?` binders in the right side, the `ensures` and a claim's `ensures`, nested, spelled alike or like a free `?` variable, and in function, `anywhere` and macro rules), a named variable that occurs only in a rule's condition (`condition-only`: one, two of one sort, or beside a binder, in a rewrite rule, a function with `owise` and a `simplification`), a `?` variable of a macro's right side (`macro-existential`: beside a binder, used twice, or bound by the macro's quantifier), two free `?` variables of one sentence whose names and first occurrences are in opposite orders (`two-existentials`), a match pattern's variable spelled like a rule variable (`match`, source twins), a `?` binder respelled without its sigil in a `requires` and below a constructor in a left side (`sigil-binder`, source twins), and route; it includes the `owise` cross product of `tests/all/owise_binders.rs` (`owise-cross`, through the shared `tests/all/owise_binders/shapes.rs`), and the defect probes (`alpha_invariance/probes.rs`) add one definition per known binding defect and per reviewer seed.

`EXPECTED` (`alpha_invariance/expected.rs`) lists every result that fails today, with the set of tickets that must all land before it passes (or the out-of-scope class it belongs to, FU-53 for the `UNIQUE_ID`s that digest attribute names and local function labels as written), its kind of failure and a needle, the failure's whole signature: every differing sentence with the first differing text of each side, then the first differing run and the first `UNIQUE_ID` difference of a sentence whose text agrees; or the first diagnostic, the panic or the first differing run.
An empty or generic needle is refused, and every entry must name a case some test gives and a strategy, twin or pattern variant of that case (`every_expected_entry_names_a_result_and_a_specific_needle`).
A listed result must still fail with that kind and that signature and an unlisted one must pass, so a fix shows as entries leaving the list, or as signatures that lose exactly the fixed ticket's sentences, and a second defect in a listed result changes its signature; the assertion message prints every failing result in entry syntax, with its signature as the needle.
An entry is expected to pass only when every ticket of its set has landed: for example, a compiled source twin and a base that binds one name at two sorts in two scopes waited for both the parser's scoping (BIND/A5) and the renaming of bound variables apart before cast resolution (BIND/A6), and pass since both landed, while the twins' parse-stage results waited for BIND/A5 alone.
A binding finding is stated as a new axis value or family of the generator, or as a new probe, and its failing results become entries of the list; it is never fixed as a one-off shape without one.

`cargo test --test alpha_invariance` runs the probes, the prelude, the manifest's runnable workspace cases and a sample of the generated grammar (in each family, the first case that holds an entry of each ticket set of `EXPECTED`, so each family's defects run on every push for every ticket they wait for, and every 24th case), on worker threads (`ALPHA_INVARIANCE_JOBS`, default the available parallelism, at most 4), in about 30 seconds per build (27 s portable and 28 s native on 2026-10-19, with a memory peak of 0.6 to 0.9 GB for the test binary alone).
The whole corpus and the whole generated grammar are ignored tests, run in the portable and the native build by the `alpha-invariance` gate (`scripts/alpha-invariance.sh`, `scripts/gates.toml`), which a change to krust's sources owes; at the default of 4 jobs its tests take 7 to 8 minutes in each build, 14 to 15 minutes in all (2026-10-19, `--test-threads 1`, on a loaded host), with a maximum resident set of 0.9 to 1.3 GB and a memory peak of 1.4 to 3 GB for the whole script, the builds and the page cache included.
`ALPHA_INVARIANCE_OUT=<directory>` writes one line per result to `<directory>/<test>.tsv` (the result, its kind, its signature and its report) and each case's wall time to `<directory>/<test>.times.tsv`.

The binding module (`crates/k-rust/src/kast/binding.rs`), which states the binding rule for the compiler's passes, is checked by property tests against a locally nameless reference written in its tests and by a census of substitution cases that also states how often its generators reach each case (captures, simultaneous chains, captures in terms that bind a name twice, keys spelled like a fresh name).
Both run from fixed seeds: `cargo test` runs 256 cases per property and 1,024 census draws, and the `alpha-invariance` gate runs 50,000 of each (`KAST_BINDING_CASES`, `KAST_BINDING_CENSUS`).

## Durable regression descriptions

Committed filenames, test names, fixture metadata, and comments must identify the behavior or scenario they describe.
A contributor must be able to understand an expectation without private review notes, task ledgers, or temporary run directories.
Keep upstream issue numbers and repository-defined normalization identifiers when they provide traceable evidence.
Record lasting contracts and exception rationales in tracked documentation or fixture metadata; keep work assignment, completion history, and temporary investigation narratives in development history.
A provenance record may identify a historical tool invocation, but local paths must not serve as the only explanation or as required inputs to a permanent check.

## Measurement

`k_rust_kore::measure` holds fifty-three named work counters (`Counter::ALL`) that the compiler, the parser, provenance tracking, and the backend increment at the loops whose cost they measure.
Without the `measure` Cargo feature the increments compile to nothing and `krust` behaves exactly as before; the shipped binary is feature-off.
Test builds enable the feature through each crate's dev-dependencies, so `cargo test --workspace` runs the counter ratchets (`crates/k-rust/tests/all/measure_ratchet.rs`, `crates/k-rust-backend/tests/measure_ratchet.rs`) without a CI change.

To read the counters from a run, build with the feature and name the output file:

```sh
cargo build --release -p k-rust --bin krust --features measure
KRUST_COUNTERS=counters.json target/release/krust kcompile examples/rewrite.k --main-module REWRITE --output-directory out
```

The file is one JSON document, `{"format": "krust-counters", "version": 5, "counters": {...}}`, with every counter in `Counter::ALL` order and zeros included, written at process exit on success and on failure.
The counters are thread-local and the one-shot subcommands do their work on the main thread; `krust kore-rpc` answers requests on connection threads, so its dump shows zeros for the backend families.
A ratchet asserts a bound on a checked-in input and a growth shape on a parameterised one; a bound that trips after a deliberate algorithm change is re-pinned in a commit that states the new measured value and why it moved.
Renaming or removing a counter changes the dump schema and bumps `version`.
A `measure` build also reads `KRUST_CONDITION_MEMO=off`, which turns the condition memo (`simplify::ConditionMemo`) off for the run, so that a measurement can compare the work a run does with and without it; the memo serves only the verdict a new decision gives, so the outputs are the same either way. Builds without the feature do not read the variable.
