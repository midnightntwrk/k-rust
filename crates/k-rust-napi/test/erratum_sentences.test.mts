// `erratumSentences` over definitions read from the Rust tests' fixture files and a catalogue
// case's texts. No KORE text is written or compared here: each check reads the answers' `entry`,
// `module` and `sentenceIndex`, and places them against `KoreDefinition.sentences`' answers.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'
import type { ErratumSentence } from '../dist/index.js'

const { KoreDefinition, erratumSentences } = binding

const fixture = (relative: string): string =>
  fs.readFileSync(path.join(import.meta.dirname, '../..', relative), 'utf8')

const setConcatOverlap = 'kk:t35-set-concat-overlap'
const cellCollectionNoJunk = 'kk:t446-cell-collection-nojunk-erratum'
const caseDir = '../krs/semantics/kore/cases/c131-set-overlap-library-and-cell'

const places = (found: ErratumSentence[]): string[] => found.map(({ module, sentenceIndex }) => `${module}#${sentenceIndex}`)

// The places of the axioms labelled `labels`, in that order, as `KoreDefinition.sentences` finds them.
const labelled = (text: string, labels: string[]): string[] => {
  const definition = KoreDefinition.parse(text)
  return labels.flatMap((label) => definition.sentences({ kind: 'Axiom', label }).map(({ module, index }) => `${module}#${index}`))
}

test('the idempotent set concatenation cases are reported where their labels are', () => {
  const text = fixture('k-rust-kore/tests/fixtures/errata.kore')
  const found = erratumSentences(text, 'ERRATA')
  assert.ok(found.every(({ entry }) => entry === setConcatOverlap))
  assert.deepEqual(places(found), labelled(text, ['t35', 'renamed-with-attributes']))
})

test('the set and map cell collection no-junk sentences are reported where their labels are', () => {
  const text = fixture('k-rust-kore/tests/fixtures/errata-cell-collection-nojunk.kore')
  const found = erratumSentences(text, 'CELL-COLLECTION-NOJUNK')
  assert.ok(found.every(({ entry }) => entry === cellCollectionNoJunk))
  assert.deepEqual(places(found), labelled(text, ['set-collection', 'map-collection']))
})

test('a kompiled text reports one sentence of each form in its main module, none in its imports', () => {
  const text = fixture(`${caseDir}/definition.kompile-7.1.337-haskell.kore`)
  const found = erratumSentences(text, 'CASE')
  assert.deepEqual(
    found.map(({ entry, module }) => ({ entry, module })),
    [
      { entry: setConcatOverlap, module: 'CASE' },
      { entry: cellCollectionNoJunk, module: 'CASE' },
    ],
  )
  // The places are not pinned by number (the recorded text's order is the catalogue's to change):
  // each is the place of one of CASE's axioms, as `KoreDefinition.sentences` finds them.
  const axioms = new Set(
    KoreDefinition.parse(text)
      .sentences({ kind: 'Axiom' })
      .map(({ module, index }) => `${module}#${index}`),
  )
  assert.ok(places(found).every((place) => axioms.has(place)), places(found).join(', '))
  assert.deepEqual(erratumSentences(text, 'K'), [])
})

// krust's recorded text predates its emission's leaving out the no-junk form (as the Rust test
// says): it holds no set concatenation axiom, and at most that one sentence.
test("krust's recorded text of the same definition holds at most the no-junk sentence", () => {
  const found = erratumSentences(fixture(`${caseDir}/definition.krust.kore`), 'CASE')
  assert.ok(found.every(({ entry }) => entry === cellCollectionNoJunk))
  assert.ok(found.length <= 1)
})

test('a text with no erratum sentence reports nothing', () => {
  assert.deepEqual(erratumSentences(fixture('k-rust-kore/tests/fixtures/query-cells.kore'), 'SPEC'), [])
})

test('a module name the text does not declare is refused by name', () => {
  assert.throws(
    () => erratumSentences(fixture('k-rust-kore/tests/fixtures/query-cells.kore'), 'NOWHERE'),
    { message: 'no module "NOWHERE" in the KORE definition' },
  )
})
