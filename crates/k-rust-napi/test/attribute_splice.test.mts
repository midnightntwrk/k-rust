// `replaceKoreAttributes` over a definition read from the Rust tests' fixture files. No KORE text
// is written or compared here: the new attributes are another sentence's, as
// `KoreDefinition.sentences` gives them, and each result is read back by `KoreDefinition.parse`
// and compared as definition JSON. That the bytes outside a replaced list are the text's is the
// Rust test's (`k-rust-kore/tests/attribute_splice.rs`).

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { KoreDefinition, replaceKoreAttributes } = binding

const text = fs.readFileSync(
  path.join(import.meta.dirname, '../..', 'k-rust-kore/tests/fixtures/query-cells.kore'),
  'utf8',
)

test("a sentence's and a module's lists are replaced, and nothing else changes", () => {
  const definition = KoreDefinition.parse(text)
  const [top] = definition.sentences({ module: 'CELLS', kind: 'Symbol', attribute: 'topcell' })
  const account = definition
    .sentences({ module: 'CELLS', kind: 'Symbol', attribute: 'cellName' })
    .find(({ index }) => index !== top.index)
  assert.ok(top && account && account.sentence.tag === 'Symbol')
  const attributes = top.sentence.attributes

  const byName = replaceKoreAttributes(text, [
    { module: 'CELLS', kind: 'Symbol', name: account.sentence.name, attributes },
    { module: 'SPEC', attributes },
  ])
  const expected = definition.toJson()
  const cells = expected.definition.modules.findIndex(({ name }) => name === 'CELLS')
  const spec = expected.definition.modules.findIndex(({ name }) => name === 'SPEC')
  expected.definition.modules[cells].sentences[account.index].attributes = attributes
  expected.definition.modules[spec].attributes = attributes
  assert.deepEqual(KoreDefinition.parse(byName).toJson(), expected)

  // The same sentence by its index, the edits in another order, reads back the same.
  const byIndex = replaceKoreAttributes(text, [
    { module: 'SPEC', attributes },
    { module: 'CELLS', index: account.index, attributes },
  ])
  assert.deepEqual(KoreDefinition.parse(byIndex).toJson(), expected)
})

test('an unknown module or sentence is refused by name', () => {
  const attributes = KoreDefinition.parse(text).toJson().definition.attributes
  assert.throws(() => replaceKoreAttributes(text, [{ module: 'NOWHERE', attributes }]), {
    message: 'no module "NOWHERE" in the KORE definition',
  })
  assert.throws(
    () => replaceKoreAttributes(text, [{ module: 'CELLS', kind: 'Sort', name: 'SortNowhere', attributes }]),
    { message: 'no sort "SortNowhere" of module "CELLS"' },
  )
  assert.throws(() => replaceKoreAttributes(text, [{ module: 'SPEC', index: 99, attributes }]), {
    message: /^no sentence 99 of module "SPEC" \(it has \d+ sentences\)$/,
  })
})
