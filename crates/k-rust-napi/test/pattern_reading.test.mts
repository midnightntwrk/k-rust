// Reading a reference start and a reference search result: `KoreDefinition.patternViolation`,
// `searchSolutions` and `appliedSymbols`, over the Rust tests' fixture files. No KORE text is
// written here: every pattern is read from a file through `parseKore`, and every check reads the
// answers' fields or compares the binding's own prints.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { KoreDefinition, appliedSymbols, parseKore, printKore, searchSolutions } = binding

const fixture = (relative: string): string =>
  fs.readFileSync(path.join(import.meta.dirname, '../../k-rust-kore/tests/fixtures', relative), 'utf8')
const reading = (name: string) => parseKore(fixture(`pattern-reading/${name}.kore`)).kore
const result = (name: string) => parseKore(fixture(`search-solutions/${name}.kore`)).kore
const printed = (name: string) => parseKore(fixture(`search-solutions/${name}.kore`)).text
const definition = () => KoreDefinition.parse(fixture('pattern-reading/definition.kore'))

// The expected sorts are the binding's own answers, so no sort is written here: the top cell's
// sort and the `<k>` cell's.
const sortOf = (name: string) => {
  const sort = definition().patternViolation('PATTERN-READING', reading(name)).sort
  assert.ok(sort !== null)
  return sort
}

test('a well-sorted top cell reads, and matches the top cell sort', () => {
  const answer = definition().patternViolation('PATTERN-READING-MAIN', reading('top'), sortOf('top'))
  assert.equal(answer.violation, null)
  assert.equal(answer.sortMatches, true)
})

test('the same top cell against another sort does not match, and is no violation', () => {
  const answer = definition().patternViolation('PATTERN-READING-MAIN', reading('top'), sortOf('k-cell'))
  assert.equal(answer.violation, null)
  assert.equal(answer.sortMatches, false)
})

test('with no expected sort, sortMatches is null', () => {
  const answer = definition().patternViolation('PATTERN-READING-MAIN', reading('top'))
  assert.equal(answer.violation, null)
  assert.equal(answer.sortMatches, null)
  assert.notEqual(answer.sort, null)
})

test('a pattern of another sort reads, and matches its own sort', () => {
  const answer = definition().patternViolation('PATTERN-READING', reading('k-cell'), sortOf('k-cell'))
  assert.equal(answer.violation, null)
  assert.equal(answer.sortMatches, true)
})

test('an unknown sort matches nothing', () => {
  const answer = definition().patternViolation('UNRELATED', reading('top'), sortOf('top'))
  assert.equal(answer.sort, null)
  assert.equal(answer.sortMatches, false)
})

test('an unknown symbol is an undeclared head, though the root sort is known', () => {
  const answer = definition().patternViolation('PATTERN-READING', reading('unknown-symbol'))
  assert.equal(answer.violation?.condition, 'UndeclaredHead')
  assert.equal(answer.violation?.entry, 'kk:t417-undeclared-use')
  assert.equal(answer.violation?.module, 'PATTERN-READING')
  assert.equal('sentence' in (answer.violation ?? {}), false)
  assert.equal(definition().patternViolation('PATTERN-READING', reading('unknown-symbol'), sortOf('top')).sortMatches, true)
})

test('a sort mismatch is an argument of another sort', () => {
  const answer = definition().patternViolation('PATTERN-READING', reading('sort-mismatch'))
  assert.equal(answer.violation?.condition, 'ArgumentSort')
  assert.equal(answer.violation?.entry, 'kk:t412-ill-sorted-application')
})

test('an unknown module is refused naming it', () => {
  const definitionRead = definition()
  assert.throws(
    () => definitionRead.patternViolation('PATTERN-READING-MISSING', reading('top')),
    /declares no module PATTERN-READING-MISSING/,
  )
  // The scope matters: a module that imports nothing declares none of the heads.
  assert.equal(definitionRead.patternViolation('UNRELATED', reading('top')).violation?.condition, 'UndeclaredHead')
})

test('bottom has no solution, one binding one', () => {
  assert.deepEqual(searchSolutions(result('bottom'), 'VarResult'), [])
  const [only, ...rest] = searchSolutions(result('one'), 'VarResult')
  assert.equal(rest.length, 0)
  assert.equal(printKore(only.configuration), printed('configuration-1'))
  assert.equal(only.predicate, null)
})

test('a nested disjunction of three gives three solutions in written order', () => {
  const found = searchSolutions(result('three'), 'VarResult')
  assert.equal(found.length, 3)
  assert.equal(printKore(found[0].configuration), printed('configuration-1'))
  assert.equal(printKore(found[2].configuration), printed('configuration-3'))
  assert.notEqual(printKore(found[1].configuration), printKore(found[0].configuration))
  assert.ok(found.every(({ predicate }) => predicate === null))
})

test('a solution under predicates carries them conjoined', () => {
  const found = searchSolutions(result('predicate'), 'VarResult')
  assert.equal(found.length, 2)
  assert.ok(found[0].predicate !== null)
  assert.equal(printKore(found[0].predicate), printed('predicate-1'))
  assert.ok(found[1].predicate !== null)
})

test('a wrong variable, a leaf that is no binding and the variable on the right are refused', () => {
  assert.throws(() => searchSolutions(result('one'), 'VarOther'), /disjunct 1: .*binds no VarOther/)
  assert.throws(
    () => searchSolutions(result('non-equals-leaf'), 'VarResult'),
    /disjunct 2: an application of .* is neither/,
  )
  assert.throws(() => searchSolutions(result('variable-on-the-right'), 'VarResult'), /right of \\equals/)
})

test('applied symbols are every head once, sorted', () => {
  // The configuration applies each of the five symbols the definition declares, `kseq` twice.
  const declared = definition()
    .sentences({ kind: 'Symbol' })
    .map(({ sentence }) => (sentence as { name: string }).name)
    .sort()
  assert.equal(declared.length, 5)
  assert.deepEqual(appliedSymbols(result('configuration-1')), declared)
  // Under binders, in `\equals`, as an associative application, and one more head; a domain
  // value spelling a symbol applies nothing.
  const names = appliedSymbols(result('applied-symbols'))
  assert.equal(names.length, 6)
  assert.deepEqual([...names].sort(), names)
  assert.ok(declared.every((name) => names.includes(name)))
})
