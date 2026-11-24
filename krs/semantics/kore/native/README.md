# Native kore.k: KORE's grammar as a K syntax module

This directory is the base of the native `kore.k`, the rebuild of `../kore.k` in which a case's program is the real `.kore` text, with no encoder (`../README.md`, "Retired").
It holds the grammar and the reader:

- `kore-syntax.k`: module `KORE-NATIVE-SYNTAX`, every production of `haskell-backend/docs/kore-syntax.md` written as K syntax. A program of this module is a KORE text.
- `kore.k`: module `KORE-NATIVE`, the reader (WAVE0-PLAN lane L2, "The reader" below).
- `parse-cases.sh`: `KRUST=…/krust ./parse-cases.sh`. It runs two `krust kast` sessions over `kore-syntax.k`. The first holds 45 one-construct texts, each of which must parse. The second holds 29 texts KORE does not admit, each of which must be refused. It exits 0 only if both hold. The cases are written inline, so there are no separate input files.

## Where it came from

The KK-native spike, branch `q-kknative` at `6b59e5f0d`.
- `kore-syntax.k` is that commit's `krs/semantics/kore-native/kore-syntax.k`, byte for byte (blob `8f15558255858ddfa1a75e48bf4350dccc8d4cb8`).
- `parse-cases.sh` is the two `--batch-case` and `--batch-reject-case` blocks of that commit's `run.sh`, with the same cases. Two things are dropped: the accept count, and the spike's own probes (`kore-native.k`, `kore-names.k`, the sentence-count comparison).

## Workarounds kept from the spike

These are k-rust frontend gaps the spike met. They are k-rust's, and the grammar writes around them as they are.
A k-rust fix of one of them changes the text that writes around it.
1. **`#Layout` alternatives.** Three `|`-separated `#Layout` productions in a user module give `Error[DuplicateKLabel]`. `#Layout` is one alternation regex instead (`kore-syntax.k:29`).
2. **Regex escapes.** A k-rust regex reads only `\n`, `\r` and `\t` as escapes: `\f` is the letter f, and `\x0b` is three characters. So the whitespace class is the range `\n-\r` (line 29), and the token regexes use bracket classes rather than escapes.
3. **The default layout is looser than KORE's.** It also takes U+0085, U+2028 and U+2029 as whitespace. The module declares KORE's own `#Layout`, and the reject case `u2028-layout` holds it to that.
4. **`endmodule` and `claim` end a K sentence inside open brackets.** This leaves no trace in `kore-syntax.k`, but it constrains the rules over it: a rule writes a module or a claim by its symbol (`` `kore'Module`(..) ``), not in KORE's concrete syntax.
5. **String-token precedence.** At equal precedence every `"…"` of a rule scans as `KoreString`, not as K's `String`. `KoreString` keeps `prec(-1)` (line 43).

The spike's findings 6 (KORE names in rule text read as K variables) and 7 (program-parse speed) are not grammar workarounds. WAVE0-PLAN P2 and R4 carry finding 6.

## Checks at landing (2026-11-24, main `fda11df14`)

The stub is one line, in a scratch directory beside nothing else:

```k
requires "kore-syntax.k" module KORE-NATIVE-STUB imports KORE-NATIVE-SYNTAX endmodule
```

The krust used was a release build of main `fda11df14`, from `cargo +stable build --release -p k-rust --bin krust --no-default-features --features cli --locked` under `with-z3-static-5.3.3`.

- **`krust kcompile stub.k -I <this dir> --main-module KORE-NATIVE-STUB --syntax-module KORE-NATIVE-SYNTAX`**
  - With `-w all --warnings-to-errors`: exit 1, with 48 `Error[UnusedSymbol]`. That is every `symbol(..)` production (42) and the unit of each `List`/`NeList` (6).
    - The stub has no rules, and krust counts a symbol as used only where a sentence of the definition names it (`crates/k-rust/src/definition/checks/labels.rs`). So a rule-free stub over a grammar with labelled productions cannot pass this flag pair.
    - Marking the productions `unused` would make the grammar state something false of the `kore.k` built over it, so the grammar is unchanged.
  - With `-w all`: exit 0. The only warnings are those 48 `UnusedSymbol`.
  - With `--warnings-to-errors` at the normal level: exit 0.
  - Consequence for L2: under `-w all --warnings-to-errors`, every labelled production of this module must be named by some sentence of `kore.k`, or carry `unused` with a stated reason. Labels declared at one source location count as used together, so naming a list's cons or its unit covers both.
- **`parse-cases.sh`**: exit 0. Both batches hold: 45 parsed, 29 refused. As negative controls, a valid text given as a reject case exits 1, and an invalid one given as an accept case exits 1.
- **Reference kompile**, K 7.1.337, run from the stub's directory (`<main>` is the checkout holding the `k` symlink):

  ```sh
  ulimit -v 25165824
  K_OPTS='-Xmx2048m -Xss1m -XX:+UseSerialGC -XX:CompressedClassSpaceSize=128m -XX:MaxMetaspaceSize=256m -XX:ReservedCodeCacheSize=128m -Dscala.concurrent.context.numThreads=2 -Dscala.concurrent.context.maxThreads=2' \
    <main>/k/result/bin/kompile --backend haskell -w all -I <this dir> \
    --main-module KORE-NATIVE-STUB --syntax-module KORE-NATIVE-SYNTAX -o <scratch>/ref-kompiled stub.k
  ```

  - `K_OPTS` is `scripts/reference-memory-guard.sh`'s `reference_default_k_opts`, and the `ulimit` is its RLIMIT_AS fallback.
  - Exit 0, 5.62 s wall, 346408 KB maximum resident (GNU time).
  - It gave 49 warnings, each "Symbol … defined but not used": the same 48 symbol names as krust's (the lists compared), plus `_KORE-NATIVE-SYNTAX_#Layout`, which krust does not report.
  - It was not run with `--warnings-to-errors`.

## The reader

`kore.k` reads three inputs: `configuration <k> start($DEF:KoreDefinition, $PGM:KorePattern, $MODULE:KoreId) </k>`.
`$MODULE` names the module whose theory is read.
Its cells are `start`, `sorts`, `symbols`, `rules`, `stated`, `missing` and `answer`.

- **Scope.** The named module and its imports, transitively. Each module is read once, so a diamond or a cycle of imports terminates. A name in scope that no module of the text has goes in `<missing>`.
- **Signature by name.** Sort and symbol declarations, `hooked-` forms included and marked, in Maps keyed by the name's token. A name declared twice is marked as duplicated (`dupSort`, `dupSymbol`).
- **Validity.** It checks the conditions `kk:t412-ill-sorted-application` rules, and no other:
  - 1a, the number of sort parameters;
  - 1b, the number of arguments, and each argument's sort at the declaration's instance;
  - 4, a connective's operand at its argument sort parameter, the first of `\ceil`, `\floor`, `\equals` and `\in`'s two.

  The declaration's sort parameters are replaced once, in its own sorts, so an axiom's sort variables stay free. Attributes are not checked.
- **The answer.** It does not depend on sentence order.
  - An ill pattern anywhere in scope refuses the whole text: `refused("kk:t412-ill-sorted-application")`.
  - Otherwise a construct not read answers `unsupported`, with its ticket:
    - `KK-WAVE0-S2`: `\mu`, `\nu`, `\left-assoc`, `\right-assoc`, a string literal as a pattern, an alias or a claim sentence;
    - `KK-WAVE0-L2`: a module name in scope that no module has, or that two modules have; an application of a symbol declared twice or not at all; an application of a declaration that repeats a sort parameter. These are validity conditions no entry rules yet. A symbol declared twice and never applied, and a sort declared twice, change no answer. `KK-WAVE0-L2` is a ticket name, not a catalogue id.
      - Candidate validity entry: a duplicate declaration of a sort, symbol or alias is invalid KORE (kore-syntax.md:309, a definition's condition 3), but no catalogue entry rules it yet.
  - Otherwise the text is valid. Its rewrite axioms are held in `<rules>` with their attributes, and its other axioms are stated, not executed, in `<stated>`. It answers `unsupported("KK-WAVE0-L3")`, since the step is lane L3's.
- **Unused answers.** `done(Set)` and `open(String)` are declared `unused` until L3 produces them.
  - L2 never answers `done(SetItem(start))`, even for t413's text, which has no rewrite axiom.
  - Closure (2) of `kk:t02-step-successors` makes every element final there. But whether the start `Lbla{}()` denotes exactly one element is the open point of `kk:t396-ctor-attribute-alone` and `kk:t397-functional-attribute-alone`.

Every labelled production of `kore-syntax.k` is named by a sentence of `kore.k`, so `krust kcompile -w all --warnings-to-errors` passes with `kore-syntax.k` unchanged.
VariableShadowsToken is on: every variable at a sort above `KoreId` carries a written cast.

```sh
krust kcompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -w all --warnings-to-errors -o OUT
krust krun --definition OUT --sort KorePattern -c "DEF=$(cat TEXT.kore)" -c MODULE=MODULE-NAME start.kore
```

The negatives `../malformed/n20-arity`, `n20-arity-count`, `n20-arity-sorts` and `n21-connective-operand` are native texts of this reader (`../README.md`, "Malformed programs").

## Next

- **L3** adds the step: t02 (1) to (3), with t409, t410 and t411 recognised and ending in `open`.
- **L2b: validity over every module, each in its own import scope.**
  - t412 rules the *text* invalid. A module's patterns are well-sorted relative to that module's own imports, so "the text is valid" means every module of the definition is valid in its own scope.
  - Today the reader checks only `$MODULE` and its transitive imports. An ill pattern in a module `$MODULE` does not import is not read, and a text that is otherwise valid answers `unsupported("KK-WAVE0-L3")`.
