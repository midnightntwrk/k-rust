import { mkdtempSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

import { defineConfig, Twoslash } from 'vocs/config'

const rustTwoslashEnabled = process.env.KRS_RUST_TWOSLASH === '1'

export default defineConfig({
  title: 'k-rust and KRS',
  titleTemplate: '%s – k-rust and KRS',
  description: 'k-rust, a Rust implementation of the K Framework, and KRS, a Rust-shaped language for K semantics.',
  checkDeadlinks: true,
  sidebar: [
    {
      text: 'Start here',
      collapsed: false,
      items: [
        { text: 'Introduction', link: '/' },
        { text: 'What KRS defines', link: '/start/what-krs-defines' },
        { text: 'Definition package', link: '/start/definition-package' },
      ],
    },
    {
      text: 'Part I: Definitions and terms',
      collapsed: false,
      items: [
        { text: 'A definition compiles into tools', link: '/tour/definitions-compile-into-tools' },
        { text: 'Sorts and constructors', link: '/tour/sorts-and-constructors' },
        { text: 'Functions defined by rules', link: '/tour/functions-defined-by-rules' },
        { text: 'Patterns and substitution', link: '/tour/patterns-and-substitution' },
      ],
    },
    {
      text: 'Build IMP',
      collapsed: false,
      items: [
        { text: 'Sorts and values', link: '/imp/sorts-and-values' },
        { text: 'Concrete grammar', link: '/imp/concrete-grammar' },
        { text: 'Evaluation', link: '/imp/evaluation' },
        { text: 'Configuration and state', link: '/imp/configuration-and-state' },
        { text: 'Machine rules', link: '/imp/machine-rules' },
        { text: 'Control flow', link: '/imp/control-flow' },
      ],
    },
    {
      text: 'Understand the semantics',
      collapsed: false,
      items: [
        { text: 'Applicability and failure', link: '/semantics/applicability-and-failure' },
        { text: 'Inspect the lowering', link: '/semantics/lowering' },
        { text: 'Static semantics', link: '/semantics/static-semantics' },
      ],
    },
    {
      text: 'Verify semantics',
      collapsed: false,
      items: [
        { text: 'Reachability claims', link: '/verification/reachability-claims' },
        { text: 'Mutation testing', link: '/verification/mutation-testing' },
        { text: 'Fuzzing an implementation', link: '/verification/implementation-fuzzing' },
      ],
    },
    {
      text: 'Scale and compose',
      collapsed: false,
      items: [
        { text: 'Language-scale state', link: '/advanced/language-scale' },
        { text: 'Compose definitions', link: '/advanced/composition' },
        { text: 'Hook a Rust function', link: '/advanced/hook-functions' },
      ],
    },
    {
      text: 'Reference',
      collapsed: false,
      items: [
        { text: 'Daily workflow', link: '/reference/workflow' },
        { text: 'Language surface', link: '/reference/language' },
        { text: 'Boundaries and open questions', link: '/reference/boundaries' },
      ],
    },
    {
      text: 'A definition in Lean',
      collapsed: false,
      items: [
        { text: 'Overview', link: '/lean' },
        { text: '1. What is claimed', link: '/lean/claims' },
        { text: '2. From KRS to KORE', link: '/lean/definition' },
        { text: '3. From KORE to Lean', link: '/lean/kore-to-lean' },
        { text: '4. What a step is', link: '/lean/step' },
        { text: '5. The theory Γ', link: '/lean/theory' },
        { text: '6. The headline statements in depth', link: '/lean/statements' },
        { text: '7. The tie: c and the KORE text', link: '/lean/tie' },
        { text: '8. The two rows', link: '/lean/rows' },
        { text: 'State of the core', link: '/lean/state-of-the-core' },
      ],
    },
    {
      text: 'Try it',
      collapsed: false,
      items: [{ text: 'Compile in the browser', link: '/lessons/tour-minimal' }],
    },
    {
      text: 'k-rust',
      collapsed: false,
      items: [
        { text: 'Overview', link: '/k-rust' },
        { text: 'Compatibility contract', link: '/k-rust/compatibility' },
        { text: 'Amendments', link: '/k-rust/amendments' },
        { text: 'Fuzzing guide', link: '/k-rust/fuzzing' },
      ],
    },
  ],
  twoslash: rustTwoslashEnabled
    ? {
        transformers: [
          Twoslash.experimental_rust({
            cargoToml: './.vocs/twoslash-Cargo.toml',
            // The upstream cache key omits the manifest and toolchain. A fresh directory
            // prevents a stale success from bypassing the fail-closed preflight gate.
            cacheDir: mkdtempSync(join(tmpdir(), 'krs-vocs-rust-twoslash-')),
            throws: true,
            verbose: true,
          }),
        ],
      }
    : undefined,
})
