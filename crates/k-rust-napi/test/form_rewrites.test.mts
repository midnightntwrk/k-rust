// `wrapRewriteSides` and `addHasDomainValues` over a native control, one with a requires clause in
// a rule's left side and hooked sorts. No KORE text is
// written or compared here: each result is read back by `KoreDefinition.parse` and compared as
// definition JSON with the control's own JSON, edited where the report says. That the bytes
// outside the change are the text's is the Rust tests' (`k-rust-kore` `kore::form_rewrites`).

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { FREE_CONSTRUCTOR_HYPOTHESIS, KoreDefinition, addHasDomainValues, markFreeConstructors, wrapRewriteSides } =
  binding

// Marking runs over c205, a control kept unmarked on purpose (KK-KSHAPE's `KEPT_BY_HAND` in
// `krs/semantics/kore/native/tools/kshape.ts`): it has symbols to mark and a hooked function
// symbol to leave alone. c707 is K-shaped, so every constructor of it is already marked.
test('marking free constructors changes exactly the reported declarations and names its hypothesis', () => {
  const input = addHasDomainValues(wrapRewriteSides(unmarkedText).text).text
  const marked = markFreeConstructors(input)
  assert.ok(marked.applied.length > 0)
  assert.equal(marked.hypothesis, FREE_CONSTRUCTOR_HYPOTHESIS)
  const expected = KoreDefinition.parse(input).toJson()
  const symbols = expected.definition.modules.flatMap((module) => module.sentences).filter((sentence) => sentence.tag === 'Symbol')
  assert.ok(marked.applied.length < symbols.length, 'some symbol declaration is left unmarked')
  for (const mark of marked.applied) {
    assert.equal(mark.hypothesis, FREE_CONSTRUCTOR_HYPOTHESIS)
    const module = expected.definition.modules.find((module) => module.name === mark.module)
    assert.ok(module)
    const sentence = module.sentences[mark.sentence]
    assert.ok(sentence.tag === 'Symbol' && sentence.name === mark.symbol)
    const lacking = (['constructor', 'functional', 'injective'] as const).filter(
      (name) => !sentence.attributes.some((attribute) => attribute.tag === 'App' && attribute.name === name),
    )
    assert.deepEqual(mark.marks, lacking)
    for (const name of lacking) sentence.attributes.push({ tag: 'App', name, sorts: [], args: [] })
  }
  assert.deepEqual(KoreDefinition.parse(marked.text).toJson(), expected)

  const again = markFreeConstructors(marked.text)
  assert.deepEqual(again.applied, [])
  assert.equal(again.hypothesis, null)
  assert.deepEqual(KoreDefinition.parse(again.text).toJson(), expected)
})

const text = fs.readFileSync(
  path.join(
    import.meta.dirname,
    '../../..',
    'krs/semantics/kore/native/controls/c707-req-true-applies/c707-req-true-applies.kore',
  ),
  'utf8',
)

const unmarkedText = fs.readFileSync(
  path.join(
    import.meta.dirname,
    '../../..',
    'krs/semantics/kore/native/controls/c205-strslice-t171-substr-empty/c205-strslice-t171-substr-empty.kore',
  ),
  'utf8',
)

test('both rewrites change exactly the reported sentences, and a second run changes nothing', () => {
  const wrapped = wrapRewriteSides(text)
  const added = addHasDomainValues(wrapped.text)
  assert.ok(wrapped.applied.length > 0 && added.applied.length > 0)

  const expected = KoreDefinition.parse(text).toJson()
  const moduleIndex = (name: string) => expected.definition.modules.findIndex((module) => module.name === name)
  for (const wrap of wrapped.applied) {
    assert.equal(wrap.rewrite, 0)
    const sentence = expected.definition.modules[moduleIndex(wrap.module)].sentences[wrap.sentence]
    assert.ok(sentence.tag === 'Axiom' && sentence.pattern.tag === 'Rewrites')
    const rewrite = sentence.pattern
    for (const [side, outcome] of [['source', wrap.left], ['dest', wrap.right]] as const) {
      if (outcome === 'wrapped') {
        rewrite[side] = { tag: 'And', sort: rewrite.sort, patterns: [{ tag: 'Top', sort: rewrite.sort }, rewrite[side]] }
      } else if (outcome === 'requires-moved-first') {
        const conjunction = rewrite[side]
        assert.ok(conjunction.tag === 'And' && conjunction.patterns.length === 2)
        conjunction.patterns.reverse()
      }
    }
  }
  // c707's r1 holds its requires clause after its pattern; r2 holds none.
  assert.deepEqual(wrapped.applied.map(({ left, right }) => [left, right]), [['requires-moved-first', 'wrapped'], ['wrapped', 'wrapped']])
  for (const sort of added.applied) {
    const sentence = expected.definition.modules[moduleIndex(sort.module)].sentences[sort.sentence]
    assert.ok(sentence.tag === 'Sort' && sentence.name === sort.sort)
    sentence.attributes.push({ tag: 'App', name: 'hasDomainValues', sorts: [], args: [] })
  }
  assert.deepEqual(KoreDefinition.parse(added.text).toJson(), expected)

  const again = wrapRewriteSides(added.text)
  assert.deepEqual(again.applied.map(({ left, right }) => [left, right]), [['requires-first', 'already-wrapped'], ['already-wrapped', 'already-wrapped']])
  assert.deepEqual(addHasDomainValues(again.text).applied, [])
})

test('a rewrite off the spine is refused, naming the axiom', () => {
  const definition = KoreDefinition.parse(text).toJson()
  const isRewrite = (sentence: (typeof definition.definition.modules)[number]['sentences'][number]) =>
    sentence.tag === 'Axiom' && sentence.pattern.tag === 'Rewrites'
  const module = definition.definition.modules.find((module) => module.sentences.some(isRewrite))
  assert.ok(module)
  const sentence = module.sentences.findIndex(isRewrite)
  const axiom = module.sentences[sentence]
  assert.ok(axiom.tag === 'Axiom' && axiom.pattern.tag === 'Rewrites')
  axiom.pattern = { tag: 'Not', sort: axiom.pattern.sort, arg: axiom.pattern }
  const refused = KoreDefinition.fromJson(definition).print()
  assert.throws(() => wrapRewriteSides(refused), new RegExp(`sentence ${sentence} of module "${module.name}" is refused`))
})
