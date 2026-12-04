// The whole text's answer of a backend's module (`Backend.textAnswer`), on the texts the CLI pins
// `krun`'s answer on (crates/k-rust/tests/cli.rs,
// `krun_answers_no_model_off_the_path_where_an_equation_gives_an_existing_application_no_value`):
// an `anywhere` equation that gives an application of a symbol whose existence sentence is
// written no value, at an instance every model has, is false there against that sentence
// (kk:t836-written-facts-no-denotation (c), and kk:t190-eq-ens-total beside it where the no value
// is the equation's `ensures`: KCore's NOMODELSET rulings of 2026-12-04), so the text has no
// model whatever program is run, and
// the answer is `noModel` with `krun`'s ticket, status and message. Each contrast differs from its
// text only in the cause (a divisor of 1; an `ensures` implied by a `requires`) and answers
// `none`. No KORE or K text is taken apart here: the texts go to the binding as written, and every
// check reads the answer's fields.

import assert from 'node:assert/strict'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun.
import binding from '../dist/index.js'

const { compileBackend, createBackend } = binding

const DIVZ = (divisor: string) => `
module DIVZ
  imports INT
  syntax Exp ::= Int | wrap(Int) [symbol(wrap)] | mk(Int) [symbol(mk)]
  configuration <k> $PGM:Exp </k>
  rule wrap(X) => mk(X /Int ${divisor}) [anywhere]
endmodule
`

const ENS = (guard: string) => `
module ENS
  imports INT
  syntax Exp ::= Int | g(Int) [symbol(g)] | h(Int) [symbol(h)]
  configuration <k> $PGM:Exp </k>
  rule g(X) => h(X) ${guard} ensures X >Int 0 [anywhere]
endmodule
`

const backendOf = (definition: string, moduleName: string) =>
  compileBackend({ definition, moduleName, includePrelude: true })

const T190 = 'kk:t190-eq-ens-total'
const T836 = 'kk:t836-written-facts-no-denotation'

for (const [name, text, moduleName, entries] of [
  ['divz', DIVZ('0'), 'DIVZ', [T836]],
  ['ens', ENS(''), 'ENS', [T190, T836]],
] as const) {
  test(`textAnswer: ${name} has no model by ${entries.join(', ')}, as krun answers`, () => {
    const backend = backendOf(text, moduleName)
    const answer = backend.textAnswer()
    assert.equal(answer.kind, 'noModel', JSON.stringify(answer))
    if (answer.kind !== 'noModel') return
    assert.equal(answer.ticket, 'KK-KRUST-L3-NO-MODEL')
    assert.equal(answer.exit, 3)
    assert.ok(answer.sentences.length > 0)
    for (const sentence of answer.sentences) {
      assert.equal(sentence.form, 'existence-no-value')
    }
    assert.deepEqual(
      [...new Set(answer.sentences.map((sentence: { entry: string }) => sentence.entry))].sort(),
      [...entries],
    )
    // The strings `krun`'s error line carries on this text (the CLI test's `assert_no_model`).
    for (const part of [
      'no model: the text states a sentence of its own that is false of every model',
      'KK-KRUST-L3-NO-MODEL',
      '(existence-no-value), false ',
      ...entries.map((entry) => `no model (${entry})`),
    ]) {
      assert.ok(answer.message.includes(part), `${part} not in ${answer.message}`)
    }
    // A decided no model holds under every reading, so it takes none.
    assert.deepEqual(answer.readings, [])
    // Read once per module definition: the same answer again, by name as by default.
    assert.deepEqual(backend.textAnswer(moduleName), answer)
  })
}

for (const [name, text, moduleName] of [
  ['divz contrast', DIVZ('1'), 'DIVZ'],
  ['ens contrast', ENS('requires X >Int 0'), 'ENS'],
] as const) {
  test(`textAnswer: ${name} answers none`, () => {
    assert.deepEqual(backendOf(text, moduleName).textAnswer(), { kind: 'none', readings: [] })
  })
}

// A function hooked `hook` declared `assoc`, whose associativity sentence the frontend writes (the
// CLI's `HOOKED_ASSOC`, crates/k-rust/tests/cli.rs,
// `krun_refuses_where_a_hooked_assoc_sentence_is_undecided`). Hooked `INT.xor`, a hook whose laws
// krust does not list, the sentence is neither shown true nor refuted (the exclusive or is
// associative): it is not decided and bears on every model (kk:t398-hooked-algebraic-attribute
// (1)), so the answer is `refused` with `krun`'s ticket, status and message. Hooked `INT.add`, the
// sentence is a law of the sum (its (2)), decided true, and the answer is `none`.
const XORC = (hook: string) => `
module XORC
  imports INT
  syntax Exp ::= Int | x(Int) [symbol(x)]
  syntax Int ::= xorc(Int, Int) [function, hook(${hook}), assoc, symbol(xorc)]
  configuration <k> $PGM:Exp </k>
endmodule
`

test('textAnswer: an undecided hooked assoc sentence is refused, as krun answers', () => {
  const backend = backendOf(XORC('INT.xor'), 'XORC')
  const answer = backend.textAnswer()
  assert.equal(answer.kind, 'refused', JSON.stringify(answer))
  if (answer.kind !== 'refused') return
  assert.equal(answer.ticket, 'KK-KRUST-L3-COLLECTION-SENTENCE')
  assert.equal(answer.exit, 6)
  assert.equal(answer.sentence.form, 'hook-algebraic')
  // What `krun`'s error line carries after `error: ` on this text (the CLI test's
  // `assert_whole_text_refusal`): the refusal, its ticket, and the form it ends with.
  assert.ok(
    answer.message.startsWith(
      'undecided text: the text states a sentence of its own that could leave it no model',
    ),
    answer.message,
  )
  assert.ok(answer.message.includes('KK-KRUST-L3-COLLECTION-SENTENCE'), answer.message)
  assert.ok(answer.message.endsWith(' (hook-algebraic)'), answer.message)
  assert.deepEqual(answer.readings, [])
  assert.deepEqual(backend.textAnswer('XORC'), answer)
})

test('textAnswer: a hooked assoc sentence true of its hook answers none', () => {
  assert.deepEqual(backendOf(XORC('INT.add'), 'XORC').textAnswer(), { kind: 'none', readings: [] })
})

// A class of `function{}()`, `functional{}()` constants written equal and apart, as KORE: no model
// by kk:t397-functional-attribute-alone's `functional-axiom`, the default reading of
// functional-attribute-meaning (k_rust::direct_answer::theory_no_model; the CLI's
// `every_route_answers_the_theory_s_no_model_resting_on_a_reading`, crates/k-rust/tests/all/cli.rs).
// k-rust-a8's THEORYROUTES ruling (2026-12-05): `textAnswer` answers through it. Default: `noModel`
// recording the reading in `readings`, with no sentence of the text's own; strict: `stopped` at
// the point, krun's status 1. The text goes to the binding as written.
const APART_CLASS = (apart: boolean) => `[]
module APART-CLASS
  sort SortS{} []
  sort SortP{} []
  symbol Lbla{}() : SortS{} [function{}(), functional{}()]
  symbol Lblb{}() : SortS{} [function{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \\implies{R}(\\and{R}(\\top{R}(), \\top{R}()), \\equals{SortS{}, R}(Lbla{}(), \\and{SortS{}}(Lblb{}(), \\top{SortS{}}()))) []
${apart ? '  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lbla{}(), Lblb{}())) []\n' : ''}endmodule []
`

test("textAnswer: the theory's no model resting on a reading, by mode", () => {
  const backend = createBackend({ definitionKore: APART_CLASS(true), moduleName: 'APART-CLASS' })
  const answer = backend.textAnswer()
  assert.equal(answer.kind, 'noModel', JSON.stringify(answer))
  if (answer.kind !== 'noModel') return
  assert.equal(answer.exit, 3)
  assert.deepEqual(answer.sentences, [])
  assert.deepEqual(answer.entries, ['kk:t836-written-facts-no-denotation'])
  assert.deepEqual(answer.readings, ['kk:t397-functional-attribute-alone#functional-axiom'])
  assert.ok(answer.message.startsWith('no model: '), answer.message)
  assert.deepEqual(backend.textAnswer(undefined, { readingMode: 'default' }), answer)
  const strict = backend.textAnswer(undefined, { readingMode: 'strict' })
  assert.equal(strict.kind, 'stopped', JSON.stringify(strict))
  if (strict.kind !== 'stopped') return
  assert.equal(strict.exit, 1)
  assert.equal(strict.ticket, 'KK-KRUST-E2-OPEN-SET')
  assert.deepEqual(strict.readings, [])
  assert.ok(
    strict.message.includes('a strict run stops at the open point functional-attribute-meaning'),
    strict.message,
  )
  const control = createBackend({ definitionKore: APART_CLASS(false), moduleName: 'APART-CLASS' })
  for (const readingMode of ['default', 'strict'] as const) {
    assert.deepEqual(control.textAnswer(undefined, { readingMode }), { kind: 'none', readings: [] })
  }
})

test('textAnswer: a module the backend cannot select throws', () => {
  const backend = backendOf(DIVZ('1'), 'DIVZ')
  assert.throws(() => backend.textAnswer('NO-SUCH-MODULE'))
})

// whole_text's NJONE-SEVEN-UNFREE text (NJONE-7, KCore's t396 bullet; the RPC server's and
// crates/k-rust-napi/tests/text_answer.rs's pin), given to the binding as written: D = z | s(D) | e,
// e a function generator tied to s(z), so D's generators are not all free, and h, applied by
// go => r(h()), is not determined. The default answer is `none` resting on t396's
// constructors-unless-equated, which `readings` lists (a8 RPCSTART ruling 3); with go => r(z()),
// which applies no h, it takes none.
const UNFREE = (right: string) => String.raw`[]
module NJONE-SEVEN-UNFREE
  sort SortD{} []
  sort SortP{} []
  symbol Lblz{}() : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbls{}(SortD{}) : SortD{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblh{}() : SortD{} [function{}(), functional{}()]
  symbol Lble{}() : SortD{} [function{}(), functional{}()]
  symbol Lblgo{}() : SortP{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblr{}(SortD{}) : SortP{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \exists{R} (Val:SortD{}, \equals{SortD{}, R} (Val:SortD{}, Lblh{}())) [functional{}()]
  axiom{} \or{SortD{}} (Lblz{}(), \exists{SortD{}} (X:SortD{}, Lbls{}(X:SortD{})), Lble{}(), \bottom{SortD{}}()) [constructor{}()]
  axiom{R} \implies{R} (\and{R} (\top{R} (), \top{R} ()), \equals{SortD{}, R} (Lble{}(), \and{SortD{}} (Lbls{}(Lblz{}()), \top{SortD{}} ()))) []
  axiom{} \rewrites{SortP{}} (Lblgo{}(), ${right}) []
endmodule []
`

test("textAnswer: a default answer resting on t396's no confusion lists its reading", () => {
  const answerOf = (right: string) =>
    createBackend({ definitionKore: UNFREE(right), moduleName: 'NJONE-SEVEN-UNFREE' }).textAnswer()
  assert.deepEqual(answerOf('Lblr{}(Lblh{}())'), {
    kind: 'none',
    readings: ['kk:t396-ctor-attribute-alone#constructors-unless-equated'],
  })
  assert.deepEqual(answerOf('Lblr{}(Lblz{}())'), { kind: 'none', readings: [] })
})
