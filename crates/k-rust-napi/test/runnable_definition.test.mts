// K terms read against a runnable definition, and the KAST queries. No K, KAST or KORE text is
// written here: the definition, the program, the pattern and the KAST term are fixture files.
//
// The runnable directory is written by `krust kcompile`, the one implementation of it: the
// binary is `$KRUST`, or the workspace's release or debug build. Without one these tests are
// skipped, and say so.

import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import test from 'node:test'

import binding from '../dist/index.js'

const { RunnableDefinition, kastApply, kastFirstDifference, kastSequenceItems, kastToken, kastTokens, parseKast, parseKore } = binding

const fixtures = path.join(import.meta.dirname, 'fixtures/runnable')
const fixture = (name: string): string => fs.readFileSync(path.join(fixtures, name), 'utf8')

const workspaceTarget = path.join(import.meta.dirname, '../../../target')
const krust = [
  process.env.KRUST,
  path.join(workspaceTarget, 'release/krust'),
  path.join(workspaceTarget, 'debug/krust'),
].find((candidate) => candidate !== undefined && fs.existsSync(candidate))
const skip = krust === undefined ? 'no krust binary: set KRUST or build krust' : false

const kcompiled = (file: string, main: string) => {
  let definition: InstanceType<typeof RunnableDefinition> | undefined
  return () => {
    if (definition === undefined) {
      const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'k-rust-runnable-'))
      process.on('exit', () => fs.rmSync(directory, { recursive: true, force: true }))
      execFileSync(krust as string, [
        'kcompile',
        path.join(fixtures, file),
        '--main-module',
        main,
        '--syntax-module',
        `${main}-SYNTAX`,
        '--output-directory',
        directory,
      ])
      definition = RunnableDefinition.open(directory)
    }
    return definition
  }
}
const compiled = kcompiled('run.k', 'RUN')
const canonical = kcompiled('canonical.k', 'CANONICAL')

test('a runnable definition names its modules', { skip }, () => {
  assert.equal(compiled().mainModule, 'RUN')
  assert.equal(compiled().syntaxModule, 'RUN-SYNTAX')
})

test('a program is read as KAST and as the KORE krun runs, which reads back as KAST', { skip }, () => {
  const definition = compiled()
  const program = definition.parseProgram(fixture('program.run'), { sort: 'Pgm' })
  assert.deepEqual(
    kastTokens(program.kast).map(({ sort }) => sort),
    ['Id', 'Int', 'Id', 'Int'],
  )
  assert.equal(kastTokens(program.kast, 'Int').length, 2)
  const kore = definition.programKore(fixture('program.run'), { sort: 'Pgm' })
  const back = definition.koreToKast(kore.kore)
  assert.equal(kastTokens(back.kast, 'Int').length, 2)
  assert.throws(() => definition.parseProgram(fixture('program.run'), { sort: 'Pgm', width: 1 } as never))
})

test('a pattern compiles to a configuration whose cells are the declared ones', { skip }, () => {
  const definition = compiled()
  const pattern = definition.patternKore(fixture('pattern.txt'))
  const converted = definition.koreToKast(pattern.kore)
  // The pattern's variables carry sorts, which textual KAST cannot spell.
  assert.equal(converted.text, null)
  const configuration = converted.kast
  const names = definition.cells(configuration).map(({ name }) => name)
  for (const name of ['T', 'k', 'count']) assert.ok(names.includes(name), `${name} in ${names}`)
  const [k] = definition.cells(configuration, 'k')
  assert.equal(k.name, 'k')
  assert.ok(k.path.length > 0)
  assert.equal(definition.cells(configuration, 'none').length, 0)
})

test('a computation is its items, and equal terms have no first difference', () => {
  const sequence = parseKast(fixture('sequence.kast')).kast
  const items = kastSequenceItems(sequence)
  assert.deepEqual(items.map(({ path }) => path), [[0], [1]])
  assert.equal(kastFirstDifference(sequence, sequence), null)
  assert.deepEqual(kastFirstDifference(sequence, items[0].term), [])
  assert.deepEqual(kastFirstDifference(items[0].term, items[1].term), [])
})

test('terms equal by the collection laws have one canonical text, and others do not', { skip }, () => {
  const definition = canonical()
  const int = (n: number) => kastToken(String(n), 'Int')
  // The terms are built from their parts by the binding, never written as text.
  const set = (...items: number[]) =>
    kastApply('done', [items.map((n) => kastApply('SetItem', [int(n)])).reduceRight((rest, item) => kastApply('_Set_', [item, rest]))])
  const list = (...items: number[]) =>
    kastApply('trace', [items.map((n) => kastApply('ListItem', [int(n)])).reduceRight((rest, item) => kastApply('_List_', [item, rest]))])
  const map = (...pairs: [number, number][]) =>
    kastApply('store', [pairs.map(([k, v]) => kastApply('_|->_', [int(k), int(v)])).reduceRight((rest, item) => kastApply('_Map_', [item, rest]))])
  const text = (kast: unknown) => definition.canonicalTerm(kast as never).text

  // A Set's items in two orders: one canonical text. Its written texts differ.
  assert.notEqual(binding.printKast(set(1, 2)), binding.printKast(set(2, 1)))
  assert.equal(text(set(1, 2)), text(set(2, 1)))
  // Contrast: another item is another term, and a repeated item is kept, never merged.
  assert.notEqual(text(set(1, 2)), text(set(1, 3)))
  assert.notEqual(text(set(1, 2)), text(set(1, 2, 2)))
  // The empty Set and a Set padded with its unit: the unit is dropped, and no Set is empty but
  // the unit itself. Contrast: a one-item Set is not the empty one.
  const empty = kastApply('done', [kastApply('.Set', [])])
  const padded = kastApply('done', [kastApply('_Set_', [kastApply('SetItem', [int(1)]), kastApply('.Set', [])])])
  assert.equal(text(padded), text(set(1)))
  assert.equal(text(empty), text(empty))
  assert.notEqual(text(empty), text(set(1)))
  // A List keeps its order: its items swapped are another term.
  assert.notEqual(text(list(1, 2)), text(list(2, 1)))
  assert.equal(text(list(1, 2)), text(list(1, 2)))
  // A Map's bindings in two orders: one canonical text; another value is another term.
  assert.equal(text(map([1, 10], [2, 20])), text(map([2, 20], [1, 10])))
  assert.notEqual(text(map([1, 10], [2, 20])), text(map([1, 10], [2, 30])))
  // The canonical KORE pattern is printed beside the KAST, and the KAST reads back as itself.
  const once = definition.canonicalTerm(set(2, 1))
  assert.equal(text(once.kast), once.text)
  assert.equal(once.kore, definition.canonicalTerm(set(1, 2)).kore)
  // A term the definition has no production for has no canonical form.
  assert.throws(() => definition.canonicalTerm(kastApply('noSuchLabel', [int(1)])))
})

const korePattern = kcompiled('kore-pattern.k', 'KORE-PATTERN')

test('a term of a grammar that spells KORE is the KORE pattern it spells, and a term at another sort is refused', { skip }, () => {
  const definition = korePattern()
  const text = fixture('kore-pattern.kore')
  const term = definition.parseProgram(text, { sort: 'KorePattern' })
  assert.deepEqual(definition.korePatternOf(term.kast, 'KorePattern').kore, parseKore(text).kore)
  // A sort is refused at KorePattern by its sort; at its own sort it is written, and refused only
  // because a sort's text is not a KORE pattern.
  const sort = definition.parseProgram(fixture('kore-sort.kore'), { sort: 'KoreSort' })
  assert.throws(() => definition.korePatternOf(sort.kast, 'KorePattern'), /has sort KoreSort, which is neither KorePattern nor a subsort of it/)
  assert.throws(() => definition.korePatternOf(sort.kast, 'KoreSort'), /is not a KORE pattern/)
})
