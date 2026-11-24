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

const { RunnableDefinition, kastFirstDifference, kastSequenceItems, kastTokens, parseKast } = binding

const fixtures = path.join(import.meta.dirname, 'fixtures/runnable')
const fixture = (name: string): string => fs.readFileSync(path.join(fixtures, name), 'utf8')

const workspaceTarget = path.join(import.meta.dirname, '../../../target')
const krust = [
  process.env.KRUST,
  path.join(workspaceTarget, 'release/krust'),
  path.join(workspaceTarget, 'debug/krust'),
].find((candidate) => candidate !== undefined && fs.existsSync(candidate))
const skip = krust === undefined ? 'no krust binary: set KRUST or build krust' : false

const compiled = (() => {
  let definition: InstanceType<typeof RunnableDefinition> | undefined
  return () => {
    if (definition === undefined) {
      const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'k-rust-runnable-'))
      process.on('exit', () => fs.rmSync(directory, { recursive: true, force: true }))
      execFileSync(krust as string, [
        'kcompile',
        path.join(fixtures, 'run.k'),
        '--main-module',
        'RUN',
        '--syntax-module',
        'RUN-SYNTAX',
        '--output-directory',
        directory,
      ])
      definition = RunnableDefinition.open(directory)
    }
    return definition
  }
})()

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
