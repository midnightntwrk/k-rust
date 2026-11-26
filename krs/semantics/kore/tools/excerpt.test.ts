// bun test tools/excerpt.test.ts (K_RUST_NAPI: a built crates/k-rust-napi; the kk-kompiled cache).
// Every KORE text here is a committed kore.txt or a cached definition.kore, read and compared by
// the binding; a test changes only a marker comment line, found by the line the binding gives.
import { describe, expect, test } from 'bun:test'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import {
  DROP, PACKAGE, WRITER, cacheKey, checkEntry, checkFrozen, classify, emptyBase, entryRow, loadBinding, readDefinition,
  readManifest, render, select,
} from './excerpt.ts'

const b = loadBinding()
const manifest = readManifest()
const base = emptyBase(b, manifest)
const koreTxt = (dir: string) => readFileSync(join(PACKAGE, dir, 'kore.txt'), 'utf8')

/** `text` with its line `line` (from 1) replaced by `by`. */
function replaceLine(text: string, line: number, by: string | null): string {
  const lines = text.split('\n')
  lines.splice(line - 1, 1, ...(by === null ? [] : [by]))
  return lines.join('\n')
}

describe('rows', () => {
  test('a key is the key rule of kompiled.toml', () => {
    for (const id of ['c01-fn-prio', 'empty-module', 't408-syntactic-list']) {
      const row = manifest.rows.get(id)!
      expect(cacheKey(row)).toBe(row.key)
    }
  })
})

describe('the index N', () => {
  test('N is the binding index plus one (c01, //@ 7 is the main module sentence #6)', () => {
    const row = entryRow(manifest, 'c01-fn-prio')
    const definition = readDefinition(manifest, row)
    const parsed = b.KoreDefinition.parse(definition)
    const names = parsed.moduleNames()
    const main = parsed.sentences({ module: names[names.length - 1] })
    const form = classify(b, koreTxt(row.dir!))
    if ('status' in form) throw new Error(form.status)
    expect(form.ns[0]).toBe(7)
    expect(b.koreSentencesEqual(form.seq.sentences[0].sentence, main[6].sentence, DROP)).toBe(true)
    expect(b.koreSentencesEqual(form.seq.sentences[0].sentence, main[7].sentence, DROP)).toBe(false)
    // kompile.txt: "kore.txt: 54 of the main module's 410 sentences" counts `module` and `endmodule`.
    expect(main.length).toBe(408)
    expect(select(b, definition, base).length).toBe(54)
  })
})

describe('check mode, frozen files', () => {
  test('c01 passes', () => {
    const row = entryRow(manifest, 'c01-fn-prio')
    expect(checkEntry(b, manifest, base, row.dir!, row)).toEqual({ status: 'pass', sentences: 54 })
  })

  test('a wrong index fails, naming the sentence', () => {
    const row = entryRow(manifest, 'c01-fn-prio')
    const text = koreTxt(row.dir!)
    const first = b.parseKoreSentences(text).comments[0]
    const form = classify(b, replaceLine(text, first.startLine, '//@ 8'))
    if ('status' in form) throw new Error(form.status)
    const v = checkFrozen(b, form.seq, form.ns, select(b, readDefinition(manifest, row), base))
    expect(v.status).toBe('fail')
    expect(v.status === 'fail' && v.reason).toContain('sentence 0 (line 2) is marked //@ 8')
  })

  test('a sentence with no marker fails', () => {
    const row = entryRow(manifest, 'c01-fn-prio')
    const text = koreTxt(row.dir!)
    const second = b.parseKoreSentences(text).comments[1]
    const v = classify(b, replaceLine(text, second.startLine, null))
    expect('status' in v && v.status).toBe('fail')
  })

  test('the forms that are no excerpt are classified, never passed', () => {
    expect(checkEntry(b, manifest, base, 'texts/t398-hooked-algebraic-attribute', undefined).status).toBe('refused')
    expect(checkEntry(b, manifest, base, 'texts/t406-ctor-algebraic-attribute', undefined).status).toBe('quote-form')
    expect(checkEntry(b, manifest, base, 'texts/t90-float-literal-forms', undefined).status).toBe('unmarked')
  })

  // kompile's [owise] disjunct order depends on the text's absolute path; t12's sentence 32 and
  // t343's sentence 22 differ from the cache's only in it (KB-6, orderConnectiveOperands).
  for (const [id, k, n] of [['t12-eq-priority-owise', 32, 34], ['t343-pred-user-equation', 22, 26]] as const) {
    test(`${id}: passes with connective operands ordered, and its sentence ${k} differs without`, () => {
      const row = entryRow(manifest, id)
      expect(checkEntry(b, manifest, base, row.dir!, row)).toEqual({ status: 'pass', sentences: n })
      const form = classify(b, koreTxt(row.dir!))
      if ('status' in form) throw new Error(form.status)
      const chosen = select(b, readDefinition(manifest, row), base)[k].sentence
      expect(b.koreSentencesEqual(form.seq.sentences[k].sentence, chosen, DROP)).toBe(false)
    })
  }

  test('an index-form file with no row is missing-cache', () => {
    expect(checkEntry(b, manifest, base, 'cases/c01-fn-prio', undefined).status).toBe('missing-cache')
  })
})

describe('write mode', () => {
  test('what it prints reads back as the selection (c01)', () => {
    const row = entryRow(manifest, 'c01-fn-prio')
    const selected = select(b, readDefinition(manifest, row), base)
    const form = classify(b, render(b, selected))
    if ('status' in form) throw new Error(form.status)
    expect(checkFrozen(b, form.seq, form.ns, selected)).toEqual({ status: 'pass', sentences: 54 })
  })

  for (const [id, n] of [['t409-priority-not-numeral', 54], ['t411-rewrite-free-set-variable', 54], ['t408-syntactic-list', 59]] as const) {
    test(`${id}: its kore.txt is what write mode prints, byte for byte`, () => {
      const row = entryRow(manifest, id)
      expect(row.excerpt).toBe(WRITER)
      expect(checkEntry(b, manifest, base, row.dir!, row)).toEqual({ status: 'pass', sentences: n })
    })
  }
})
