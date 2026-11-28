// Locating a symbol or a rule label, and reading a sentence's K source location, over the Rust
// tests' fixture k-rust-kore/tests/fixtures/query-where.kore. No KORE text is written here: the
// definition comes from that file, and every check reads the answers' fields.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'
import type { KoreSentenceFilter } from '../dist/index.js'

const { KoreDefinition, decodeKoreLabel, koreSentenceLocation } = binding

const whereFixture = () =>
  KoreDefinition.parse(
    fs.readFileSync(path.join(import.meta.dirname, '../..', 'k-rust-kore/tests/fixtures/query-where.kore'), 'utf8'),
  )

test('each sentence carries its K source location, where its Location attribute writes one', () => {
  const definition = whereFixture()
  const located = (module: string, index: number) => {
    const [found] = definition.sentences({ module }).filter((sentence) => sentence.index === index)
    return found
  }
  const ticketClaim = located('WHERE-SYNTAX', 1)
  assert.deepEqual(ticketClaim.location, {
    source: '/src/where.k',
    startLine: 3,
    startColumn: 22,
    endLine: 3,
    endColumn: 48,
  })
  assert.deepEqual(koreSentenceLocation(ticketClaim.sentence), ticketClaim.location)
  assert.deepEqual(located('WHERE', 1).location, {
    source: '/src/where.k',
    startLine: 9,
    startColumn: 8,
    endLine: 10,
    endColumn: 30,
  })
  // A Location with no Source.
  assert.equal(located('WHERE', 6).location?.source, null)
  assert.equal(located('WHERE', 6).location?.startLine, 12)
  // No Location attribute, and one with three numbers: no location, and no error.
  for (const [module, index] of [
    ['WHERE-SYNTAX', 4],
    ['WHERE-SYNTAX', 3],
    ['WHERE', 2],
  ] as const) {
    const sentence = located(module, index)
    assert.equal(sentence.location, undefined, `${module}#${index}`)
    assert.equal(koreSentenceLocation(sentence.sentence), null, `${module}#${index}`)
  }
})

test('name selects a symbol by its KORE name, its symbol attribute or its decoded label', () => {
  const definition = whereFixture()
  const places = (filter: KoreSentenceFilter) => definition.sentences(filter).map(({ module, index }) => `${module}#${index}`)
  const [plus] = definition.sentences({ module: 'WHERE-SYNTAX', name: 'plusInt' })
  assert.equal(`${plus.module}#${plus.index}`, 'WHERE-SYNTAX#2')
  const koreName = (plus.sentence as { name: string }).name
  for (const name of [koreName, 'plusInt', decodeKoreLabel(koreName)]) {
    assert.deepEqual(places({ name }), ['WHERE-SYNTAX#2'], name)
  }
  assert.deepEqual(places({ name: 'ticketClaim' }), ['WHERE-SYNTAX#1'])
  assert.deepEqual(places({ name: 'LblticketClaim' }), ['WHERE-SYNTAX#1'])
  assert.deepEqual(places({ name: 'ticketClaim', kind: 'Axiom' }), [])
  for (const name of ['ticket', 'plus', 'LblticketClaimA', 't13-rest']) {
    assert.deepEqual(places({ name }), [], name)
  }
})

test('labelUnqualified is the label after a module qualifier, exactly', () => {
  const definition = whereFixture()
  const places = (filter: KoreSentenceFilter) => definition.sentences(filter).map(({ module, index }) => `${module}#${index}`)
  assert.deepEqual(places({ labelUnqualified: 't13-rest' }), ['WHERE#1'])
  assert.equal(definition.sentences({ labelUnqualified: 't13-rest' })[0].label, 'WHERE.t13-rest')
  assert.deepEqual(places({ labelUnqualified: 't13' }), ['WHERE#2'])
  assert.deepEqual(places({ labelUnqualified: 'a.b' }), ['WHERE#3'])
  for (const labelUnqualified of ['rest', 'b', 'WHERE.t13-rest', 't13-res']) {
    assert.deepEqual(places({ labelUnqualified }), [], labelUnqualified)
  }
  // The bare label is the whole-label condition's alone.
  assert.deepEqual(places({ label: 't13-rest' }), ['WHERE#5'])
  assert.throws(() => definition.sentences({ labelQualified: 'x' } as KoreSentenceFilter))
})
