// A catalogue entry's expected finals as patterns, and its ruling's status: `entryExpectedEnds` and
// `entryRulingStatus` over the fixture entries in `fixtures/entries`, which `tests/expected_ends.rs`
// and `tests/ruling_status.rs` read too. No KORE text is written here: the expected final is read
// from `final.kore` through `parseKore`, and patterns are compared as the binding gives them.

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { entryExpectedEnds, entryRulingStatus, parseKore } = binding

const entry = (name: string): string => path.join(import.meta.dirname, 'fixtures/entries', name)
// The entries under `fixtures/catalogue` are frozen copies of krs catalogue entries (copied at
// c21cb6e922), so that a krs decision moving an entry's status does not move this test of the reader.
const catalogue = (relative: string): string => path.join(import.meta.dirname, 'fixtures/catalogue', relative)

test("a finals end gives each final's pattern as parseKore reads it", () => {
  const ends = entryExpectedEnds(entry('final-pattern'))
  assert.ok(ends !== null && ends.length === 1)
  const [{ patterns, ...end }] = ends
  assert.deepEqual(end, { assignment: null, kind: 'finals', ids: [], finals: 1 })
  const expected = parseKore(fs.readFileSync(path.join(entry('final-pattern'), 'final.kore'), 'utf8'))
  assert.deepEqual(patterns, [expected])
})

test('no ruling gives no end, a stated empty end gives no pattern, and a malformed final is refused', () => {
  assert.equal(entryExpectedEnds(entry('no-ruling')), null)
  assert.deepEqual(entryExpectedEnds(entry('no-status')), [
    { assignment: null, kind: 'finals', ids: [], finals: 0, patterns: [] },
  ])
  assert.throws(
    () => entryExpectedEnds(entry('malformed-final')),
    /malformed-final: \[ruling\.kore\.end\] finals\[1\] is not a KORE pattern/,
  )
})

test("a ruling's status is the string written", () => {
  assert.equal(entryRulingStatus(entry('final-pattern')), 'settled')
  assert.equal(entryRulingStatus(entry('malformed-final')), 'unsettled')
  assert.equal(entryRulingStatus(catalogue('texts/t01-rule-applies')), 'settled')
  assert.equal(entryRulingStatus(catalogue('cases/c08-undef-rhs-blocks')), 'unsettled')
  assert.equal(entryRulingStatus(catalogue('texts/t420-priority-numerals')), 'settled')
})

test('no ruling or no status gives null, and a status that is no string is refused', () => {
  assert.equal(entryRulingStatus(entry('no-ruling')), null)
  assert.equal(entryRulingStatus(entry('no-status')), null)
  assert.throws(
    () => entryRulingStatus(entry('status-not-string')),
    /status-not-string: \[ruling\] status is a integer, not a string/,
  )
  assert.throws(() => entryRulingStatus(entry('no-such-entry')), /no-such-entry: cannot read entry\.toml/)
})
