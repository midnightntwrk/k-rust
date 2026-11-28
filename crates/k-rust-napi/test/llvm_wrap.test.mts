// `addKPrelude`, `statedFactAxioms` and `normalizeLlvmEnd` over c320, the native control the LLVM
// wrap was found on. No KORE text is parsed, written or compared here: definitions are read back
// by `KoreDefinition.parse` and compared as definition JSON, and finals come back as KORE JSON
// documents. The byte-level checks are the Rust tests' (`k-rust` `llvm_wrap`, `tests/*.rs`).

import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import test from 'node:test'

// `dist` is CommonJS: its default import is the exports object under both node and Bun, where a
// named import of it is not detected by every runtime.
import binding from '../dist/index.js'

const { KoreDefinition, addKPrelude, normalizeLlvmEnd, statedFactAxioms } = binding

const text = fs.readFileSync(
  path.join(
    import.meta.dirname,
    '../../..',
    'krs/semantics/kore/native/controls/c320-floatslice-values/c320-floatslice-values.kore',
  ),
  'utf8',
)

test('the K prelude opens the module, the case follows unchanged, and a second run reuses it all', () => {
  const added = addKPrelude(text)
  assert.deepEqual(
    added.applied.map(({ sentence, kind, name }) => [sentence, kind, name]),
    [
      [0, 'sort', 'SortK'],
      [1, 'sort', 'SortKItem'],
      [2, 'symbol', 'inj'],
      [3, 'axiom', null],
    ],
  )
  const before = KoreDefinition.parse(text).toJson().definition.modules[0].sentences
  const after = KoreDefinition.parse(added.text).toJson().definition.modules[0].sentences
  assert.deepEqual(after.slice(4), before)
  // The text now holds each prelude sentence as the prelude has it: nothing is written again.
  const again = addKPrelude(added.text)
  assert.deepEqual(
    again.applied.map(({ sentence, kind, name }) => [sentence, kind, name]),
    [
      [0, 'reused', 'SortK'],
      [1, 'reused', 'SortKItem'],
      [2, 'reused', 'inj'],
      [3, 'reused', null],
    ],
  )
  assert.deepEqual(
    KoreDefinition.parse(again.text).toJson().definition,
    KoreDefinition.parse(added.text).toJson().definition,
  )
})

test('c320 states two one-value facts and one apart fact, and the prelude axiom states none', () => {
  assert.deepEqual(
    statedFactAxioms(text).map(({ fact }) => fact),
    [
      { form: 'one-value', symbols: ['Lblgo'] },
      { form: 'one-value', symbols: ['Lblc'] },
      { form: 'apart', symbols: ['Lblgo', 'Lblc'] },
    ],
  )
  const prelude = statedFactAxioms(addKPrelude(text).text).find(({ sentence }) => sentence === 3)
  assert.deepEqual(prelude, { module: 'C320-FLOATSLICE-VALUES', sentence: 3, fact: null, erratum: null, silence: null })
})

test("LLVM's end of c320 and the same values in other spellings are one set of finals", () => {
  const llvm = normalizeLlvmEnd(
    text,
    '\\or{SortGeneratedTopCell{}}(Lblc{}(\\dv{SortF{}}("0.15000000000000000e4"),\\dv{SortF{}}("0.500000000e0f"),\\dv{SortF{}}("0.12500000000000000e0"),\\dv{SortB{}}("true"),\\dv{SortB{}}("true"),\\dv{SortB{}}("true"),\\dv{SortN{}}("24"),\\dv{SortN{}}("11")))',
  )
  const control = normalizeLlvmEnd(
    text,
    'Lblc{}(\\dv{SortF{}}("1500.0p53x11"),\\dv{SortF{}}("0.5p24x8"),\\dv{SortF{}}("0.125p53x11"),\\dv{SortB{}}("true"),\\dv{SortB{}}("true"),\\dv{SortB{}}("true"),\\dv{SortN{}}("24"),\\dv{SortN{}}("11"))',
  )
  assert.equal(llvm.finals.length, 1)
  assert.deepEqual(llvm.finals, control.finals)
  assert.equal(llvm.floats.length, 3)
  assert.throws(() => normalizeLlvmEnd(text, 'Lblc{}('), /the end is not a KORE pattern/)
})
