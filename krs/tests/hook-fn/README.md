# A KRS package with a project hook

A semantics package whose functions are computed by its own hooks crate (`hook = language_hooks::f` on a `#[k::function]`, `#[k::hook_fn]` on `f`), run end to end through `krs run`, `krs search`, `krs prove`, `krs cases` and `krs compare`, accepted by `krs check` and `krs parse`, and observed by an observer package whose view applies `addOne`.

- `language/src/lib.rs` is the semantics. `addOne` is a `total` function with a hook. `half` is a `partial` function with a hook, and it has no value at an odd argument.
- `hooks/src/lib.rs` is its hooks crate. `add_one` returns `BigInt`, so it has a value on every argument. `half` returns `Option<BigInt>`, so it is partial.
- `import-hooks/src/lib.rs` gives the same two entries, but its `add_one` calls a function the module imports from its host. The hook loader refuses that module, and the command fails with the loader's diagnostic.

The test `krs/crates/krs-cli/tests/hook_fn_package.rs` writes the manifests. Each path dependency must be absolute where the test materializes the package, in a temporary directory. That directory also keeps the package's `Cargo.lock`, its collector and its stage cache out of the tree.
The semantics manifest names the hooks crate and the namespace its module serves:

```toml
[package.metadata.krs]
k-namespace = "KRS-HOOK-FN"
hooks = { crate = "language_hooks", namespace = "HOOKFN" }
```

The accepted package serves `HOOKFN`, or `HOOKFN_CHECK` in the test of `krs check` and `krs parse`, `HOOKFN_CASES` in the test of `krs cases` and `krs compare`, `HOOKFN_OBSERVE` in the test of the observer, and `HOOKFN_KINK` in the test of `krs kink`. The refused one serves `HOOKFN_IMPORT`. A module's wrapper lives under `<target>/krs/hook-modules/<NAMESPACE>/`, so tests that share a fixture target keep their modules apart.
The observer's test writes a workspace of the hooks crate, the semantics and `observe`, a package that depends on the semantics and whose view `Bumped` applies its `addOne`. The observer composes the semantics, its project hooks included, so krs builds its hook modules from its own composition and loads it with them.

The test builds each package's hook module for `wasm32-unknown-unknown`, as a release build with the pinned toolchain (rustup's `1.99.0` with that target). The tests are therefore ignored by default and run by name:

```sh
cargo +stable test -p krs-cli --no-default-features --features z3-inference,kink \
  --test hook_fn_package -- --ignored --nocapture
```

The test pins these results:

| Command | Input | Result |
| --- | --- | --- |
| `krs run` | `inc 41` | stuck after 1 step at `done 42` |
| `krs run` | `halve 8` | stuck after 1 step at `done 4` |
| `krs run` | `halve 7` | `undefined` after 0 steps at `halve 7`, since `half(7)` has no value |
| `krs search` | `either 40` | 2 solutions: `done 41` and `done 20` |
| `krs search` | `either 41` | 1 solution: `done 42` (the `either_halve` successor has no value) |
| `krs prove` | all claims | `increments`, `halves` and `prunes` are `proven`, and `branches` is `disproved` (exit 1) |
| `krs check` | the package | passes; `KRS check passed: …` (the `native-llvm` route cannot run a project hook, a warning) |
| `krs parse` | `inc 41` | exit 0 |
| `krs cases` | `inc 41` and `halve 84` expecting `done 42`, `inc 41` expecting `done 43` | 2 met, 1 unmet (exit 1) |
| `krs compare` | the runs of `inc 41` and `halve 84`, on `k` | `krs compare: equal` |
| `krs cases` | `inc 41` expecting `done 7` under the observer's view `Bumped` (`addOne(41)` of any `k`) | met |
| `krs compare` | the ends of `inc 41` and `halve 14`, on `k` | differ without the view; equal under `Bumped` in the observer |
| `krs run` | `inc 41`, with `import-hooks` | exit 2, with `error[krs::exec::backend]` naming the module's identity and the validator's import refusal |
| `krs kink run` | `inc -1`, two mutations of `inc` | admitted; `addOne(addOne(n))` killed, `half(addOne(n))` survived (`half(0)` is 0); `kink.lock`'s `[run.spec] hook_modules` names the module's identity, `run --locked` passes, and after an edit of `half` that changes the module's bytes but no value here it is stale on `spec.hook_modules` alone |
| `krs check` | `import-hooks` | exit 1 (a command that executes nothing exits 1 on any failure but a usage error), with the same diagnostic |

## In the browser

`browser/run.sh [WORK_DIR]` is the browser acceptance of the package (HM-60e).
It writes the package three ways (its module accepted, one that imports a function, one whose `add_one` never returns), records what the desktop answers, writes each `krs bundle`, and runs them in headless Chromium through the worker controller (`krs/browser/worker`, `driver.ts`):

| Check | Result |
| --- | --- |
| `inc 41` through the bundle's backend | the final state `krs run` ends in (`done 42`) |
| the importing module | refused with the desktop validator's text (`the module imports "host" "host_offset" …`) |
| the never-returning `add_one` | the run ends with the fuel stop the desktop reports (`hook module exhausted: … exhausted its fuel`), and the page's main thread keeps running |

It needs k-rust-wasm built for the web (`npm run build:wasm` in `crates/k-rust-wasm`), a krs binary (`KRS`, default `target/debug/krs`), bun, and `chromium` with `chromedriver` on `PATH`.
