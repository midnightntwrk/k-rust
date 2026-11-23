#!/usr/bin/env node
import { readFileSync, writeFileSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const siteRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..')
const snippets = [
  { source: '../krs/tests/tour-minimal/src/lib.rs', mirror: 'src/snippets/tour-minimal.rs' },
  { source: '../krs/tests/tour-minimal/Cargo.toml', mirror: 'src/snippets/tour-minimal.Cargo.toml' },
  {
    source: 'tour/definitions-compile-into-tools/src/lib.rs',
    mirror: 'src/snippets/tour/definitions-compile-into-tools.rs',
  },
  {
    source: 'tour/definitions-compile-into-tools/Cargo.toml',
    mirror: 'src/snippets/tour/definitions-compile-into-tools.Cargo.toml',
  },
  {
    source: 'tour/sorts-and-constructors/src/lib.rs',
    mirror: 'src/snippets/tour/sorts-and-constructors.rs',
  },
  {
    source: 'tour/functions-defined-by-rules/src/lib.rs',
    mirror: 'src/snippets/tour/functions-defined-by-rules.rs',
  },
  {
    source: 'tour/patterns-and-substitution/src/lib.rs',
    mirror: 'src/snippets/tour/patterns-and-substitution.rs',
  },
  {
    source: '../krs/tests/tour-imp/chapters/01-sorts.rs',
    mirror: 'src/snippets/imp-sorts.rs',
  },
  {
    source: '../krs/tests/tour-imp/chapters/02-concrete-grammar.rs',
    mirror: 'src/snippets/imp-grammar.rs',
  },
  {
    source: '../krs/tests/tour-imp/chapters/04-configuration-and-state.rs',
    mirror: 'src/snippets/imp-state.rs',
  },
  {
    source: '../krs/tests/tour-imp/chapters/03-evaluation.rs',
    mirror: 'src/snippets/imp-evaluation.rs',
  },
  {
    source: '../krs/tests/tour-imp/chapters/05-control-flow.rs',
    mirror: 'src/snippets/imp-control.rs',
  },
  {
    source: '../krs/tests/tour-imp/chapters/06-machine-rules.rs',
    mirror: 'src/snippets/imp-machine-rules.rs',
  },
  {
    source: '../krs/tests/tour-imp/src/lib.rs',
    mirror: 'src/snippets/tour-imp-capstone.rs',
  },
  {
    source: '../krs/tests/tour-imp/generated/eval-add-readable.txt',
    mirror: 'src/snippets/eval-add-readable.rs',
  },
  {
    source: '../krs/tests/tour-imp/generated/eval-add-expanded.txt',
    mirror: 'src/snippets/eval-add-expanded.rs',
  },
  {
    source: '../krs/tests/tour-imp/generated/eval-add-descriptor.json',
    mirror: 'src/snippets/eval-add-descriptor.json',
  },
  {
    source: '../krs/tests/tour-imp/generated/eval-add.k',
    mirror: 'src/snippets/eval-add.k',
  },
  {
    source: '../krs/tests/imp/rust-definition/src/static_adjunct.rs',
    mirror: 'src/snippets/static-semantics.rs',
  },
  {
    source: '../krs/tests/imp/rust-definition/src/verification.rs',
    mirror: 'src/snippets/simplifications.rs',
  },
  {
    source: '../krs/tests/imp/rust-definition/src/claims.rs',
    mirror: 'src/snippets/claim-branching.rs',
    start: '#[k::claim(all_paths, label = "branching")]',
    end: '#[k::claim(all_paths, label = "branching-program")]',
  },
  {
    source: '../krs/tests/imp/rust-definition/src/claims.rs',
    mirror: 'src/snippets/claim-circular.rs',
    start: '#[k::claim(all_paths, label = "sum-spec", circularity)]',
    end: '#[k::claim(all_paths, label = "two-sum-spec", circularity)]',
  },
  {
    source: '../krs/crates/krs-macros/tests/fixtures/positive/src/main.rs',
    mirror: 'src/snippets/guarded-transition.rs',
    start: '#[language_host::rule]\n#[language_host::requires(language_host::builtin::int::gt(value, 0))]',
    end: '#[language_host::rule(label = "state-var")]',
  },
  {
    source: '../krs/crates/krs-macros/tests/fixtures/positive/src/main.rs',
    mirror: 'src/snippets/typed-hook.rs',
    start: '#[language_host::function(\n    total,\n    sort = language_host::builtin::Bytes,\n    syntax = "Keccak256raw({value})"',
    end: '#[language_host::function(\n    total,\n    sort = language_host::builtin::Bytes,\n    syntax = "Sha256raw({value})"',
  },
  { source: '../krs/tests/hook-fn/hooks/src/lib.rs', mirror: 'src/snippets/hook-fn/hooks.rs' },
  {
    source: '../krs/tests/hook-fn/language/src/lib.rs',
    mirror: 'src/snippets/hook-fn/functions.rs',
    start: '/// One more than `n`, computed by the hooks crate',
    end: '#[krs::configuration]',
  },
  {
    source: '../krs/tests/hook-fn/language/src/lib.rs',
    mirror: 'src/snippets/hook-fn/rules.rs',
    start: 'krs::rules! {',
    end: 'krs::claims! {',
  },
  {
    source: '../krs/tests/hook-fn/language/src/lib.rs',
    mirror: 'src/snippets/hook-fn/claims.rs',
    start: 'krs::claims! {',
  },
  {
    source: '../krs/tests/hook-fn/import-hooks/src/lib.rs',
    mirror: 'src/snippets/hook-fn/import-hooks.rs',
    start: '#[cfg(krs_hook_module)]',
    end: '/// Half of `n` where `n` is even, as the package',
  },
  {
    source: '../krs/tests/grammar-lexing/packages/tokens/src/lib.rs',
    mirror: 'src/snippets/token.rs',
    start: 'k::sorts! {',
    end: '/// Double-quoted text',
  },
  {
    source: '../krs/tests/grammar-lexing/packages/layout/src/lib.rs',
    mirror: 'src/snippets/layout.rs',
    start: 'k::lexical! {',
    end: '#[k::constructors',
  },
  {
    source: '../krs/tests/grammar-lexing/packages/lists/src/lib.rs',
    mirror: 'src/snippets/lists.rs',
    start: '/// A comma-separated list of integers',
    end: '#[k::function(partial, sort = Int, syntax = "count',
  },
  {
    source: '../krs/tests/grammar-lexing/packages/strict-lists/src/lib.rs',
    mirror: 'src/snippets/strict-lists.rs',
    start: 'k::sorts! {',
    end: '/// Reads a list of digits',
  },
  {
    source: '../krs/semantics/kevm/src/lib.rs',
    mirror: 'src/snippets/kevm-accounts.rs',
    start: '#[k::cell]\npub struct Account {',
    end: '#[k::configuration]',
  },
  {
    source: '../krs/tests/tour-composition/packages/base-semantics/Cargo.toml',
    mirror: 'src/snippets/composition-base.Cargo.toml',
  },
  {
    source: '../krs/tests/tour-composition/packages/root-semantics/Cargo.toml',
    mirror: 'src/snippets/composition-root.Cargo.toml',
  },
  {
    source: '../krs/tests/tour-composition/packages/root-semantics/src/lib.rs',
    mirror: 'src/snippets/composition-rule.rs',
    start: '#[k::rule]\npub fn cross_package(',
    end: '#[must_use]',
  },
  {
    source: '../krs/tests/tour-composition/packages/root-semantics/src/lib.rs',
    mirror: 'src/snippets/composition-symbol.rs',
    start: '#[k::symbol("tour::RootCommon")]',
    end: '#[k::constructor(sort = Expr, syntax = "pair({first},{second})")]',
  },
  {
    source: 'story/plus/kink/FLOW.toml',
    mirror: 'src/snippets/mutation-testing/intro-FLOW.toml',
    start: '[spec]',
  },
  { source: 'story/plus/guide/FLOW.toml', mirror: 'src/snippets/mutation-testing/FLOW.toml' },
  { source: 'story/plus/guide/cases/t5.nat', mirror: 'src/snippets/mutation-testing/t5.nat' },
  {
    source: 'story/plus/guide/mutations/correlated.toml',
    mirror: 'src/snippets/mutation-testing/correlated.toml',
  },
  {
    source: 'story/plus/guide/mutations/survivors.toml',
    mirror: 'src/snippets/mutation-testing/survivors.toml',
  },
  { source: 'story/plus/guide/refused.toml', mirror: 'src/snippets/mutation-testing/refused.toml' },
  {
    source: 'story/plus/guide/TEMPLATES.toml',
    mirror: 'src/snippets/mutation-testing/TEMPLATES.toml',
  },
  {
    source: '../krs/tests/tour-negatives/src/lib.rs',
    mirror: 'src/snippets/overlapping-rules.rs',
    start: 'k::rules! {',
  },
]

for (const snippet of snippets) {
  const sourcePath = resolve(siteRoot, snippet.source)
  const mirrorPath = resolve(siteRoot, snippet.mirror)
  const completeSource = readFileSync(sourcePath, 'utf8')
  const start = snippet.start ? completeSource.indexOf(snippet.start) : 0
  if (start < 0) throw new Error(`${snippet.source}: missing start anchor ${snippet.start}`)
  const end = snippet.end ? completeSource.indexOf(snippet.end, start) : completeSource.length
  if (end < 0) throw new Error(`${snippet.source}: missing end anchor ${snippet.end}`)
  const source = completeSource.slice(start, end).trimEnd().concat('\n')
  if (process.argv.includes('--write')) {
    writeFileSync(mirrorPath, source)
    console.log(`updated ${mirrorPath}`)
  } else if (readFileSync(mirrorPath, 'utf8') !== source) {
    throw new Error(`${snippet.mirror} is stale; run \`node scripts/sync-snippets.mjs --write\``)
  } else {
    console.log(`${snippet.mirror} is current`)
  }
}
