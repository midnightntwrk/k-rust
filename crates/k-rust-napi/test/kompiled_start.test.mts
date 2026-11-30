// The start of a run of a kompiled text at a pgm.kore: `KoreDefinition.kompiledStart`, on the
// texts in test/fixtures/kompiled-start, written as a kompile writes `<k> $PGM:S </k>`: a top cell
// `<generatedTop>(<t>(<k>, <mode>), <generatedCounter>)` whose `<k>` initializer applies
// `project:S` to the lookup of `$PGM`, and a look-alike `sel` declared and stated as `project:S`
// is, applied in `<mode>`. `imports-first.kore` and `imports-last.kore` differ only in where MAIN
// imports BASE. No KORE text is built or taken apart here: the definitions, the two program
// literals and a search's target are passed to the binding as written, the start is read back
// through `parseKore`, and every check reads the fields of its KORE JSON or of a search result.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { KompiledStartError, KoreDefinition, createBackend, parseKore, printKore } = binding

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

type Reading = { parameter: string; reading: string }
const namesStartCounter = (readings?: Reading[]) =>
  (readings ?? []).some(
    (reading) => reading.parameter === 'start-counter' && reading.reading === 'initializer-value',
  )

// A pattern search of the start against a variable of the top sort, at the start only (`all`,
// depth 0), so the start matches unless it stops: what it finds is what the readings allow. The
// start's `readings` are passed as `startReadings` unchanged, as `search` takes them: in default
// mode the search and each match's path record start-counter; in strict mode the start stops at
// `open(start-counter)` and matches nothing unless the reading is granted by name (`readings`).
// Without the field the state is the caller's own and nothing names start-counter.
test('a pattern search of the start takes the readings the start rests on, by both forms', () => {
  const answer = definition().kompiledStart('MAIN', program)
  const backend = createBackend({ definitionKore: fixture('imports-first.kore'), moduleName: 'MAIN' })
  const search = {
    state: parseKore(answer.start).kore,
    pattern: parseKore('Top:SortGeneratedTopCell{}').kore,
    searchType: 'all' as const,
    maxDepth: 0,
  }
  const passed = { ...search, startReadings: answer.readings }
  const strict = { ...passed, readingMode: 'strict' as const }
  const granted = { ...strict, readings: ['kk:t439-kompiled-start#initializer-value'] }

  const own = backend.searchPattern(search)
  assert.ok(own.matches.length > 0)
  assert.ok(!namesStartCounter(own.readings))
  for (const found of own.matches) assert.ok(!namesStartCounter(found.state.readings))

  const taken = backend.searchPattern(passed)
  assert.ok(namesStartCounter(taken.readings))
  assert.ok(taken.matches.length > 0)
  for (const found of taken.matches) assert.ok(namesStartCounter(found.state.readings))
  const paths = backend.searchPatternPaths(passed)
  assert.ok(paths.matches.length > 0)
  for (const found of paths.matches) assert.ok(namesStartCounter(found.witness.readings))

  const stopped = backend.searchPattern(strict)
  assert.equal(stopped.matches.length, 0)
  assert.ok(
    stopped.incomplete.some(
      (entry) => entry.kind === 'indeterminate' && (entry.reason as any).parameter === 'start-counter',
    ),
    JSON.stringify(stopped.incomplete),
  )
  const underGrant = backend.searchPattern(granted)
  assert.ok(underGrant.matches.length > 0)
  for (const found of underGrant.matches) assert.ok(namesStartCounter(found.state.readings))

  assert.throws(
    () =>
      backend.searchPattern({
        ...search,
        startReadings: [{ parameter: 'no-such-row', reading: 'initializer-value' }],
      }),
    /no-such-row/,
  )
  assert.throws(
    () =>
      backend.searchPattern({
        ...search,
        startReadings: [{ parameter: 'start-counter', reading: 'no-such-reading' }],
      }),
    /no-such-reading/,
  )
  assert.throws(
    () => backend.searchPatternPaths({ ...search, readings: ['kk:no-such-entry#no-reading'] }),
    /no-such-entry/,
  )
})
