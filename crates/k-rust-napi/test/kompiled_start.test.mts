// The start of a run of a kompiled text at a pgm.kore: `KoreDefinition.kompiledStart`, on the
// texts in test/fixtures/kompiled-start, written as a kompile writes `<k> $PGM:S </k>`: a top cell
// `<generatedTop>(<t>(<k>, <mode>), <generatedCounter>)` whose `<k>` initializer applies
// `project:S` to the lookup of `$PGM`, and a look-alike `sel` declared and stated as `project:S`
// is, applied in `<mode>`. `imports-first.kore` and `imports-last.kore` differ only in where MAIN
// imports BASE. No KORE text is built or taken apart here: the definitions and the two program
// literals are passed to the binding as written, the start is read back through `parseKore`, and
// every check reads the fields of its KORE JSON.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { KompiledStartError, KoreDefinition, parseKore, printKore } = binding

const fixture = (name: string): string =>
  fs.readFileSync(path.join(import.meta.dirname, 'fixtures/kompiled-start', name), 'utf8')
const definition = (name = 'imports-first.kore') => KoreDefinition.parse(fixture(name))

// A program of sort S holding the look-alike `sel` at an instance of its form.
const program = String.raw`Lblwrap{}(Lblsel{}(inj{SortS{}, SortKItem{}}(Lblc{}())))`

type App = { tag: 'App'; name: string; sorts: unknown[]; args: any[] }
const app = (pattern: any, name: string): App => {
  assert.equal(pattern.tag, 'App')
  assert.equal(pattern.name, name)
  return pattern as App
}

const refusal = (run: () => unknown) => {
  try {
    run()
  } catch (error) {
    assert.ok(error instanceof KompiledStartError, String(error))
    return error.refusal
  }
  return assert.fail('kompiledStart built a start')
}

test('only the projection above the program is reduced, and the counter reading is named by the registry', () => {
  const answer = definition().kompiledStart('MAIN', program)
  const start = parseKore(answer.start)
  // The start is printed as the binding prints it.
  assert.equal(printKore(start.kore), answer.start)

  const top = app(start.kore.term, "Lbl'-LT-'generatedTop'-GT-'")
  const t = app(top.args[0], "Lbl'-LT-'t'-GT-'")
  // `<k>` holds the program as written: `project:S` is reduced, `sel` inside the program is not.
  const k = app(t.args[0], "Lbl'-LT-'k'-GT-'")
  assert.deepEqual(k.args, [parseKore(program).kore.term])
  // `<mode>`, written without `$PGM`, keeps its `sel` application.
  const mode = app(t.args[1], "Lbl'-LT-'mode'-GT-'")
  app(app(mode.args[0], 'inj').args[0], 'Lblsel')
  const counter = app(top.args[1], "Lbl'-LT-'generatedCounter'-GT-'")
  assert.equal(counter.args[0].tag, 'DV')

  assert.deepEqual(answer.readings, [{ parameter: 'start-counter', reading: 'initializer-value' }])
})

test('an import after another sentence is refused as import-order, naming the module and kk:t415', () => {
  const refused = refusal(() => definition('imports-last.kore').kompiledStart('MAIN', program))
  assert.ok(refused.cause === 'import-order', refused.cause)
  assert.equal(refused.entry, 'kk:t415-import-order')
  assert.equal(refused.module, 'MAIN')
  assert.equal(refused.import, 'BASE')
})

test('a projection above the program at an argument outside its form is refused as unreduced', () => {
  const refused = refusal(() => definition().kompiledStart('MAIN', String.raw`\dv{SortInt{}}("1")`))
  assert.ok(refused.cause === 'unreduced', refused.cause)
  assert.equal(refused.symbol, "Lblproject'Coln'S")
})

test('an unknown module throws a KompiledStartError naming the cause', () => {
  assert.equal(refusal(() => definition().kompiledStart('NO-SUCH-MODULE', program)).cause, 'definition')
})

test('a program text that is no pattern throws a KompiledStartError naming the cause', () => {
  assert.equal(refusal(() => definition().kompiledStart('MAIN', 'Lblgo{}(')).cause, 'program-text')
})
