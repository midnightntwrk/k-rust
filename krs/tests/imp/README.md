# Complete IMP equivalence gate

IMP is the first gate over one complete, ordinary Rust-authored IMP package.
It is not a roll-up of the state, control flow, or static semantics oracle PASS lines. The gate starts from
the single package in `rust-definition`, resolves one Descriptor Bundle into
one Semantic IR and one Definition IR, and sends that same Definition IR to
both canonical `.k` emission and native `k-rust` lowering.

The resulting Semantic IR intentionally contains `KRS-FRAMEWORK` for the
built-in `KItem`/`KResult` declarations and `KRS-IMP` for the
authored language.

The complete package contains the closed IMP control flow operational language, the four
IMP verification simplifications, the separately identified static adjunct,
all 15 upstream IMP claims, and five independently selectable adjunct claims.
Its only normal dependency is the author-facing `krs` facade renamed to `k`.
Every authored source file is rustc-valid Rust.

The authored and independently expanded IMP packages and the artifact probe are checked with Clippy and on the `Krs.lock` MSRV, Rust 1.99.0, by the standalone package lint (`tests/gates.sh lint`); IMP.2 format-checks them.
Native/frontend helpers are additionally qualified on the current stable Rust, which must be at or above that MSRV.
Workspace-wide formatting, Clippy, tests, and the MSRV check belong to the repository CI's Rust jobs, which cover KRS's crates with k-rust's.
The complete nine-phase IMP gate last passed on 2026-10-14 JST, against k-rust `bbd05fd319f21c7d3a588808698533f4f4455d1f`, before KRS joined the k-rust repository.

## Evidence layers

`verify.py` owns the ordered top-level gate of eight layers and stops at the
first failed layer; its `PASS` and `FAIL` lines use these names:

- IMP.1 `preflight`: external checkout revisions and file digests,
  `Krs.lock` tool and schema versions, and the corpus;
  it requires only the tools of the layers that will run (see "Java K");
- IMP.2 `rust-and-lsp`: authored package formatting checks; authored and expanded helper tests; authored helper docs;
  kompile tests; gate self-tests; `krs` and `krs-gate` builds; and
  diagnostic and readable IMP LSP evidence;
- IMP.3 `deterministic-artifacts`: repeated KRS collection, byte-exact
  layer-2 Rust expansion, the expansion's K round trip (the printed package
  emits the authored K up to `support/k_round_trip.py`'s normalization),
  `.k`, sidecar, IR, and native artifact determinism;
- IMP.4 `source-definition`: fail-closed parsed and compiled
  source-definition comparison;
- IMP.5 `native-kore`: native Definition/KORE comparison with reviewed
  constructor-axiom order canonicalization; no sentence is excluded;
- IMP.6 `parser-execution-search`: parser and unparser comparison over the
  expression, IMP state, and IMP control flow corpora; concrete execution,
  all frozen depth states, stuck states, and failures; finite and
  bounded-live search frontier comparison; and `krun --output pretty` of
  every complete execution on the actual route, recorded for IMP.9;
- IMP.7 `bounded-proofs`: bounded proof comparison for the 20 claims plus
  the depth-zero invocation;
- IMP.8 `compatibility-reproduction`: stable-name, diagnostic-boundary,
   clean-reproduction, and final byte-for-byte compatibility checks;
- IMP.9 `native-run-and-proofs`: every complete execution, depth state, and
  bounded search of IMP.6 runs again through `krs-exec` (the `krs run` and
  `krs search` code paths, in one `krs-gate` session over the emitted
  Definition IR) and must equal krun's normalized result; each complete
  execution's final state, printed as `krs run` prints it (KF-017,
  `krs-unparse`), must equal `krun --output pretty` byte for byte, and each
  accepted parse case printed as `krs parse --output program` must equal the
  actual route's `kast --module KRS-IMP --output program` (including the
  `zeroAlias` pairs of `allowed_unparse_pairs`); one finished and
  one stuck program also run through the real `krs run --output json`, whose
  stdout must be the session's report, and through the real `krs run`, whose
  default output must equal `krun --output pretty`; both stdouts are pinned
  (`native_run`); and
  `krs prove` proves every claim with Z3 at the Java proof bound, with each
  verdict pinned in `native_proof_verdicts`. A verdict must agree with the
  pinned Java status in `proof_outcomes` (`proved` with `proven`,
  `incomplete` with `depth-bound`, `failed` with `disproved` or `failed`)
  or be a named known divergence in `native_proof_divergences`, which
  records both sides and fails closed when either changes. One execution
  divergence is reviewed in `native_run_divergences` (with krun's root label): LLVM `krun --depth 0`
  prints the unevaluated `initGeneratedTopCell` application, while `krs run
  --depth 0` prints the evaluated initial configuration; every depth-zero
  state must show exactly that difference.

`--audit-all` runs every layer whose prerequisites passed and reports every
failure instead of stopping at the first.

Layers are serial. Inside the behavior, proof, and compatibility layers every
independent case runs concurrently, bounded by `KRS_IMP_ORACLE_WORKERS`
(default 4, at most 32); the results are then checked serially in corpus and
pin order, so the evidence digests and the first reported difference do not
depend on the worker count. A timeout, unknown KAST/KORE node, missing
artifact, ambient pin mismatch, native/source fallback, or unclassified
difference fails the gate.

## Directory ownership

- `rust-definition/` is the complete facade-only authored language.
- `goldens/imp.expanded.rs` is the reviewed, rustc-checked layer-2 projection
  produced by `krs expand`; the gate byte-compares two live projections to it.
- `oracle/` contains fail-closed source, behavior, search, and proof
  comparison libraries.
- `native/` retains the comparator policy and parity evidence; the implementation lives in `crates/krs-gate/src/kore_compare.rs` and `crates/krs-gate/src/proof.rs`.
- `compatibility/` contains stable-name and four-boundary diagnostic cases.
- `corpus.json`, `pins.json`, and `verify.py` are the root integration
  contract and contain no alternate semantics.
- `proof-pins/` holds the three frozen reference-proof ledgers (`selected`,
  `reference`, and `adjunct`) as provenance; IMP does not read them and
  re-proves all 21 outcomes from `pins.json` itself.

The expression corpus lives in `corpus/expr/`; `corpus.json` names it and is
hash-pinned in `pins.json`. The IMP state, IMP control flow, and IMP static semantics corpora and upstream IMP sources
remain the canonical input files for the other cases; `corpus.json` points to
the IMP state, IMP control flow, and IMP static semantics ledgers, IMP checks those corpora against the ledgers'
`corpus_sha256` tables, and IMP does not copy them.

## Pins

`pins.json` holds three kinds of values:

- inputs IMP does not control: the IMP revision and the corpus digest.
  The K revision, the K, kore-exec, LLVM backend, and Z3
  versions, the MSRV, and the schema versions come from `Krs.lock`.
  Each external checkout must be clean at its pinned revision, which fixes every
  external file, so no external file is digested separately;
- outputs KRS produces: the artifact digests and the native build's ownership
  marker, the source-definition projection digests,
  the behavior summary, the compatibility report digest, the native-run
  summary (`native_run`) and `krs prove` verdicts (`native_proof_verdicts`),
  and the manifest digest of each reference snapshot (`reference_sha256`, see "Java K");
  The native and LLVM builds' KORE is k-rust's output, which k-rust's own gates
  check: IMP requires two builds to be byte-identical but pins no KORE digest;
  IMP.5 compares the native KORE with Java K's, and IMP.6-IMP.9 check what it does.
  The `proofs` snapshot still keys its `kore-exec` runs on the native KORE, so a
  k-rust change to IMP's native KORE needs a `--refresh-reference --record` run;
- reviewed comparison policy: claim labels, the source-definition and term
  allowances, the native label map, the 21 reference proof outcomes, which
  describe the upstream reference route rather than KRS output, and the named
  known divergences between `krs prove` and kore-exec (`native_proof_divergences`).

KRS source is not pinned, so a change that leaves every output identical passes
unchanged. After an intended output change, run the gate with `--record` (with
the same memory-bounded recipe below). It runs every phase and, only if all of
them pass, rewrites exactly the output pins it measured. It never rewrites an
input or a reviewed policy value; edit those deliberately.

## Java K

Every K invocation of the gate belongs to a reference snapshot (`tests/support/reference.py`).
By default the gate replays the per-user reference cache entry that `pins.json` `reference_sha256` pins for each snapshot,
so with a warm cache neither a full run nor `--artifacts-only` needs a K tool, the `z3` binary, or the K source checkout.
IMP.1 requires the Rust toolchain, `git`, and `rust-analyzer` (for the live LSP probes of IMP.2 and IMP.8) on every run.
Every KRS step stays live: the builds, the emitted and native artifacts, the native KORE comparator,
krs-gate's normalization, projection, frontier, and proof classification, and the native proof split.

The gate pins one snapshot per layer:

- `kompile-tests` (IMP.2): `kompile` of the canonical sources the `control_flow_lowering` and `fixed_state_lowering` kompile tests export through `KRS_REFERENCE_EXPORT_DIR`, keyed by each exported source;
- `source-definitions` (IMP.4): the Haskell and LLVM `kompile` runs of the upstream reference (the static adjunct over upstream IMP) and of the emitted `definition.k`.
  It stores the `parsed.json` and `compiled.json` of both Haskell definitions and the actual `definition.kore` IMP.5 compares;
- `native-claims` (IMP.5): `kprove --dry-run` on the emitted claims, storing the `spec.kore` the native comparator merges.
  The spec module imports only the emitted definition: the emitted claims spell every `Id` token as `#token`, so they need no upstream `Id` syntax;
- `behavior` (IMP.6): every `kast` and `krun` run of both routes, storing their output;
- `proofs` (IMP.7): the two `kompile` runs, the 21 reference, 21 actual, and 21 dry-run `kprove` runs, the residual KORE `kprove` run of each incomplete proof with the claim KORE of that same run (its `--temp-dir` `spec.kore`, which `--debug` keeps), and the 21 `kore-exec` runs on the native build.
  A residual's free variables are its claim's, so `krs-gate proof compare-patterns` renames each residual with the claim its own run proved as context, after checking that the two claims are one claim in those names.
  Each proof's exit status is in the manifest, and its JSON result and emitted claim are stored one member per line, without source locations, so a proof result reads and diffs as text;
- `frontend-diagnostic` (IMP.8): the `kompile` run of the K frontend probe's induced spec failure.

The reference side of each snapshot is keyed by the `Krs.lock` K version, the upstream IMP revision, and the static adjunct fixture.
The actual side is keyed by the digest of the emitted `definition.k`, which IMP.3 pins,
and by the digest of every file the invocation's argument vector names, such as `spec.k`, a generated execution input, or the native `definition.kore`.
`kore-exec` is keyed by the `Krs.lock` kore-exec version and the native definition and claim KORE that KRS built.
A cached entry that no longer matches what KRS emits or builds therefore fails closed at the first stale invocation;
after an intended change, run the gate with `--refresh-reference --record`, which reruns Java K and re-pins the digests.
Replay never falls back to a live tool and never skips a layer.

The stored evidence is reduced only where no comparator reads the difference, and a live run hands the comparators the same reduced text:
the definitions omit the metadata attributes krs-gate removes and list each module's `localSentences` and `imports` in sorted order,
and the actual `definition.kore` and `spec.kore` are stored as `krs-gate kore-canonicalize --compact` writes them:
each module's imports first and then its other sentences (claims included), each part ordered by printed form, one per line, and each sentence's generated `_Gen` variables renumbered in order of first occurrence,
because K writes all of these in a run-dependent order
(the imports of a module even differ between checkouts of the same revision);
krs-gate's projection reads a module's imports and sentences as sets, and its KORE comparator reads sentences as an alpha-normalized multiset, so none of these orders is evidence.
The stored `definition.kore` lies beside the kompiled directory, whose own file the live K runs of later layers read.
The install path of K's prelude, the name of `kprove`'s directory under `--temp-dir`, and the run-dependent number of each `kore-exec` log line are replaced by fixed text.

A snapshot the cache does not hold, and every snapshot under `--refresh-reference`, runs Java K live,
except each invocation whose answer an earlier live run kept: every live invocation that exits with status 0 keeps its answer in the cache at once, whatever a later layer finds,
and a later live run replays it instead of running the tool (`tests/support/reference.py`).
Each `kompile` declares its kompiled directory as a product, which its kept answer holds whole and a replay restores before a later layer reads it,
and each `kast`, `krun`, and `kprove` declares the compiled definition it reads, whose whole contents key its answer.
A refusal, a timeout, or a killed run keeps nothing and runs again.
IMP.1 then requires the K tools (`kompile`, `kast`, `krun`, `kprove`, `kore-exec`, `llvm-kompile`) at the `Krs.lock` versions, in `KRS_K_BIN` or on `PATH`,
the `z3` binary, and the clean K source checkout, and names the missing tool otherwise.
A live snapshot must reproduce its pinned digest, and it is stored in the cache only when every layer passed.
The proof harness and the K frontend probe run as child processes; each stages its finished snapshot in the gate workspace,
and the gate checks it against the pin and stores it with its own snapshots.
With an empty cache the run is a full live Java K run of the gate, and it needs memory for `KRS_IMP_ORACLE_WORKERS` concurrent JVMs.
Under the host recipe below with a warm Cargo target, on a loaded 32-core host, a cold-cache run took about 6.5 minutes,
against under 30 seconds with a warm cache (about 4 minutes when the Cargo target is cold as well).
Under heavy machine load, the live LLVM division-by-zero execution of IMP.6 can reach its eight-second watchdog before it prints the hook diagnostic;
that run then fails and stores nothing, and a rerun on a less loaded machine passes.
`--refresh-reference` may be combined with `--artifacts-only`, which then reruns only the `kompile-tests` snapshot, and with `--record`.

## Proof policy

All IMP proof invocations freeze semantic `depth = 100` and
`branching_allowed = 64`. Wall-clock time is only a process-safety watchdog.
Every proof command owns a new process session; timeout terminates and reaps
the complete Java/kore-exec/solver process group and produces no pinnable
status.

At those bounds, the reviewed reference route proves the six newly selected
finite upstream claims and retains one exact normalized frontier for `sum-N`,
both BMC claims, and `two-sum-spec`. Earlier IMP static semantics outcomes and the five adjunct
claims are selected independently. The IMP route must match status, claim,
complete result/frontier constraints, and the exact bounds; exit status alone
is not evidence.

## Running the gate

Use a filesystem with sufficient build space. Generated Cargo targets,
kompiled directories, and proof workspaces are disposable and are never
checked in.
By default, the IMP Cargo target is under `KRS_GATE_SCRATCH/krs-<checkout>-<key>/imp-root-target`,
where `KRS_GATE_SCRATCH` defaults to `/var/tmp` and `<key>` identifies the resolved checkout path.
`--target-dir` and `KRS_IMP_TARGET_DIR` select an explicit target instead.
Compatibility probe targets are under the selected target's `probes/` directory.

On a host without a memory envelope, run the oracle in parallel and leave
Cargo, the test harness, and the JVM their default parallelism:

```bash
TMPDIR=/tmp \
KRS_IMP_ORACLE_WORKERS=16 \
K_OPTS='-Xmx4096m -Xss2m' \
PYTHONDONTWRITEBYTECODE=1 \
python3 tests/imp/verify.py
```

`K_OPTS` matters only to a run that starts Java K: a cache miss or `--refresh-reference`.
In such a run, each worker runs one `kast`, `krun`, `kprove`, or `kore-exec` process at a
time, so the worker count bounds the number of concurrent JVMs and should be
sized to the memory available, not only to the core count.

A memory-bounded environment uses the single-worker recipe below.
The LLVM runtime reserves a sparse 2 TiB virtual region for its semispace allocator.
This reservation does not consume 2 TiB of resident memory, but a hard `RLIMIT_AS` prevents the interpreter from starting.
For a memory-bounded run, set only the soft address-space limit and leave its hard limit unlimited.
In a live run, the behavior oracle uses `prlimit` to restore the unlimited soft limit only for the two LLVM division-by-zero executions; Cargo, the K frontend, Haskell, and all proof routes retain the 12.5 GB ceiling.

```bash
ulimit -S -v 12500000
TMPDIR=/tmp \
KRS_IMP_ORACLE_WORKERS=1 \
CARGO_BUILD_JOBS=1 \
RUST_TEST_THREADS=1 \
GHCRTS=-N1 \
K_OPTS='-Xmx4096m -Xss2m -XX:ActiveProcessorCount=1' \
PYTHONDONTWRITEBYTECODE=1 \
python3 tests/imp/verify.py
```

The final PASS summary prints the KRS schema version, the K pin,
proof-bound policy, artifact hashes, and compatibility-policy version.

`--artifacts-only` runs IMP.1-IMP.3 (preflight, the Rust checks, and the
repeated emission, probe, and native builds with every emitted artifact
compared to its pin) and stops with a PASS line that says the comparison
layers IMP.4-IMP.8 were skipped. Those layers compare the emitted artifacts
with the reference routes and cannot find anything new while every artifact is
byte-identical to its pin, so the mode suits a change expected to leave the
output unchanged. Any artifact difference fails and asks for the full gate; the
mode cannot be combined with `--record` or `--audit-all`. The full run stays
the default.
