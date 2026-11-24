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

### Validity, over the whole text (L2b)

The reader checks every validity condition of `haskell-backend/docs/kore-syntax.md:299-331` over the whole definition, each module in its own scope: its own declarations and those in scope through its imports (`:320`), whether or not `$MODULE` imports it.
A text that fails one is not a valid KORE definition, and `kore.k` refuses it with the entry that rules the condition, `refused("kk:<id>")`, and no other field.
Each entry's statement says, case by case, whether the text would otherwise have a meaning: no meaning, argued, or the definite theory the invalid text would have. The refusal is the same either way (`../SCHEMA.md`, form `invalid`).

| condition (kore-syntax.md) | entry | meaning the invalid text would have |
| --- | --- | --- |
| definition 1a, a sort variable used and not in the sentence's list (`:304`) | `kk:t418-variable-binding` | none |
| definition 1b, a sort variable twice in a sentence's list (`:305`) | `kk:t414-duplicate-declaration` | definite |
| definition 2a, a symbol's or alias's sort parameters not distinct (`:307`) | `kk:t414-duplicate-declaration` | none |
| definition 2b, a symbol's or alias's argument or result sort with no declaration in scope (`:308`) | `kk:t416-undeclared-in-scope` | none |
| definition 3, a sort, symbol or alias declared twice (`:309`) | `kk:t414-duplicate-declaration` | definite where the declarations are the same, none where they differ |
| definition 3, a name shared between categories (`:309`) | `kk:t414-duplicate-declaration` | definite |
| definition 4a to 4d, an alias sentence (`:310-314`) | `kk:t419-alias-sentence` (4c: the right side's sort; that it is a valid pattern is the pattern conditions') | none |
| definition 5, two modules of one name (`:315`) | `kk:t414-duplicate-declaration` | none |
| definition 6a, an import of a module not earlier: undefined (`:317`) | `kk:t415-import-order` | none |
| definition 6a, an import of a later module or of the module itself (`:317`) | `kk:t415-import-order` | definite |
| definition 6b, an import after another sentence (`:318`) | `kk:t415-import-order` | definite |
| pattern 1a, 1b, 2, 4 (`:325-328`, `:330`), in an axiom, a claim, an alias's right side | `kk:t412-ill-sorted-application` | none |
| pattern 3, a symbol, alias or sort used with no declaration in scope (`:329`) | `kk:t417-undeclared-use` | none |
| pattern 5, a binder's variable at another sort than a free occurrence in its body (`:331`) | `kk:t418-variable-binding` | definite |

Every condition of the list is a validity condition by its text; none is only informative.
Pattern 3's "declared before being used" is read as declared in scope, not earlier in the text (`kk:t417-undeclared-use` (2), from `:320` and `:321`).
Pattern 5 is read of a binder and the occurrences free in its body (`:331`, "In any binder"); two occurrences `X:SortA{}` and `X:SortB{}` that no binder of `X` encloses are two variables and fail nothing, so such an axiom is valid (scratch `toplevel-two-sorts`, `unsupported("KK-WAVE0-L3")`).

**The order.** Where a text fails several conditions, the answer names the first of
`kk:t414-duplicate-declaration` > `kk:t418-variable-binding` > `kk:t415-import-order` > `kk:t416-undeclared-in-scope` > `kk:t417-undeclared-use` > `kk:t412-ill-sorted-application` > `kk:t419-alias-sentence`.
Each condition is decided only on a text that meets the conditions it presupposes:
- every later condition reads a name's declaration, or the binding of a variable, which is one only when names are unique (t414);
- t418 reads neither a declaration nor a scope; it is a property of one sentence and comes after the definition-wide t414;
- a module's scope is computed through its imports and is determined only when each import names an earlier module of the text (t415), and which module that is, only when module names are unique (t414);
- t416 and t417 read the declarations in scope; t417 reads the declarations of the symbols a pattern applies, whose sorts t416 checks;
- pattern conditions 1, 2 and 4 read "its declaration", which t417 asks for (t412 after t417);
- an alias's right side has a sort to compare with the declared one only when it is a valid pattern (t419 after t417 and t412).
Within one entry the cases its statement argues to have no meaning come before those that would have a definite theory, so that a fault of form only never stands in place of one of meaning within an entry; the answer is the entry's id either way.
The order does not depend on the order of sentences or of modules.

### The theory of `$MODULE`

Reached only for a valid text.
- **Scope.** `$MODULE` and its imports, transitively. Each module is read once. A `$MODULE` that no module of the text has goes in `<missing>` and answers `unsupported("KK-WAVE0-L2")`: every validity condition has its entry, and which theory a valid text has under a name it gives no module is what no entry rules. `KK-WAVE0-L2` is a ticket name, not a catalogue id, and this is now its only use.
- **Signature by name.** Sort, symbol and alias declarations, `hooked-` forms included and marked, in Maps keyed by the name's token. Every name has one declaration, the text having met t414.
- **The answer.** A construct not read answers `unsupported("KK-WAVE0-S2")`: `\mu`, `\nu`, `\left-assoc`, `\right-assoc`, a string literal as a pattern, an alias or a claim sentence, anywhere in the text. Otherwise the text's rewrite axioms are held in `<rules>` with their attributes, and its other axioms are stated, not executed, in `<stated>`. It answers `unsupported("KK-WAVE0-L3")`, since the step is lane L3's.
- **Unused answers.** `done(Set)` and `open(String)` are declared `unused` until L3 produces them.
  - L2 never answers `done(SetItem(start))`, even for t413's text, which has no rewrite axiom.
  - Closure (2) of `kk:t02-step-successors` makes every element final there. But whether the start `Lbla{}()` denotes exactly one element is the open point of `kk:t396-ctor-attribute-alone` and `kk:t397-functional-attribute-alone`.

Every labelled production of `kore-syntax.k` is named by a sentence of `kore.k`, so `krust kcompile -w all --warnings-to-errors` passes with `kore-syntax.k` unchanged.
VariableShadowsToken is on: every variable at a sort above `KoreId` carries a written cast.

```sh
krust kcompile kore.k --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -w all --warnings-to-errors -o OUT
krust krun --definition OUT --sort KorePattern -c "DEF=$(cat TEXT.kore)" -c MODULE=MODULE-NAME start.kore
```

The negatives `../malformed/n20-*` to `n32-*` are native texts of this reader (`../README.md`, "Malformed programs").

### Evidence: the census of kompiled texts

`evidence/validity-census/` holds three TypeScript scripts over the napi binding (`bun SCRIPT BINDING DIR`, `DIR/*/definition.kore`). They read only the binding's KORE definition JSON, never KORE text:
- `census-definition.ts`: definition conditions 3, 5, 6a and 6b;
- `census-scope.ts`: 2b and pattern 3, each use against its module's transitive scope;
- `census-sentences.ts`: 1a, 1b, 2a, 4a to 4d, and pattern conditions 2 and 5.

`corpus-*.json` is their output on the 193 cached kompiled texts of K 7.1.337 (`/artifacts/kk-kompiled/k-7.1.337-4a46d1231473/`). Every count is 0: no kompile output breaks a condition (772 imports, 61790 declared sort names, 110246 symbol applications, 405049 sort occurrences, 25946 binders, 579 alias sentences, 79731 sentences).
`controls/` holds hand texts with one fault of each kind, and `controls-*.json` shows each counter at 1 (the alias left side's number, which the controls do not exercise, aside).

## Next

- **L3** adds the step: t02 (1) to (3), with t409, t410 and t411 recognised and ending in `open`.
