// The start of a run of a kompiled text at a pgm.kore: `KoreDefinition.kompiledStart`, on c131's
// text as K 7.1.337's kompile writes it for the haskell backend (configuration
// `<t> <k> $PGM:S </k> <xs> .. </xs> </t>`). No KORE text is written or taken apart here: the start
// is read back through `parseKore`, and every check reads the fields of its KORE JSON.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { KompiledStartError, KoreDefinition, parseKore, printKore } = binding

const caseFile = (name: string): string =>
  fs.readFileSync(
    path.join(import.meta.dirname, '../../../krs/semantics/kore/cases/c131-set-overlap-library-and-cell', name),
    'utf8',
  )
const definition = () => KoreDefinition.parse(caseFile('definition.kompile-7.1.337-haskell.kore'))

type App = { tag: 'App'; name: string; sorts: unknown[]; args: any[] }
const app = (pattern: any, name: string): App => {
  assert.equal(pattern.tag, 'App')
  assert.equal(pattern.name, name)
  return pattern as App
}

test('the start holds the program in <k> and takes the counter reading by its registry names', () => {
  const answer = definition().kompiledStart('CASE', caseFile('pgm.kore'))
  const start = parseKore(answer.start)
  // The start is printed as the binding prints it.
  assert.equal(printKore(start.kore), answer.start)

  const top = app(start.kore.term, "Lbl'-LT-'generatedTop'-GT-'")
  assert.equal(top.args.length, 2)
  const t = app(top.args[0], "Lbl'-LT-'t'-GT-'")
  const k = app(t.args[0], "Lbl'-LT-'k'-GT-'")
  const kseq = app(k.args[0], 'kseq')
  const item = app(kseq.args[0], 'inj')
  assert.deepEqual(item.sorts, [
    { tag: 'SortApp', name: 'SortS', args: [] },
    { tag: 'SortApp', name: 'SortKItem', args: [] },
  ])
  assert.deepEqual(item.args, [parseKore(caseFile('pgm.kore')).kore.term])
  app(kseq.args[1], 'dotk')
  const counter = app(top.args[1], "Lbl'-LT-'generatedCounter'-GT-'")
  assert.equal(counter.args.length, 1)
  assert.equal(counter.args[0].tag, 'DV')

  assert.deepEqual(answer.readings, [{ parameter: 'start-counter', reading: 'initializer-value' }])
})

test('an unknown module throws a KompiledStartError naming the cause', () => {
  assert.throws(
    () => definition().kompiledStart('NO-SUCH-MODULE', caseFile('pgm.kore')),
    (error: unknown) => error instanceof KompiledStartError && error.refusal.cause === 'definition',
  )
})

test('a program text that is no pattern throws a KompiledStartError naming the cause', () => {
  assert.throws(
    () => definition().kompiledStart('CASE', 'Lblgo{}('),
    (error: unknown) => error instanceof KompiledStartError && error.refusal.cause === 'program-text',
  )
})
