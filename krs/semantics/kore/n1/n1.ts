// N1, slice 1: the universe ledger's grammar, validity and attribute-key rows, the census of what
// each catalogue entry exercises, and the uncovered list (README.md beside this file), through the
// k-rust napi binding. No KORE or K text is parsed, printed, compared or rewritten here: the binding
// reads every text and decides every sentence equality, and this script selects, routes, counts
// and joins (by whole-value equality) fields of the binding's JSON answers.
//
//   bun n1/n1.ts           regenerate n1/N1.json
//   bun n1/n1.ts --check   regenerate and compare with the committed N1.json (exit 1 on a difference)
//
// It runs under Bun and under Node (erasable TypeScript only). The binding is the directory
// K_RUST_NAPI names (a crates/k-rust-napi whose native module is built), else this checkout's
// crates/k-rust-napi; only its native functions (native.js) are called. It never kompiles.
//
// Copied from native/n3/n3.ts, not imported (n3.ts runs on import and has no main guard):
// loadBinding, readToml, the sha256 refusal of a cache entry, isObj and firstDifference, layout.
//
// Inputs (every cache entry is refused unless its sha256 is its row's definition_kore_sha256):
//   - kompiled.toml: the rows `empty-module` (its `text` checked against file_sha256 and key) and
//     `universe` (n1/universe.k checked against file_sha256 and key), and one row per entry;
//   - native/kompiled.toml's row `kore-k` (native kore.k, N3's text);
//   - n1/ROWS.toml, the hand rows; the entry directories cases/* and texts/*, by file name only.
// The cache root is the one tools/excerpt.ts resolves (KK_KOMPILED moves it).
//
// An entry's text. A kompiled entry's sentences are those of its main module (the last) that
//   (1) carry no Source attribute, or one whose string is a member of no builtin compile's set of
//       Source strings: the empty module's and the universe's (every sentence of every module);
//   (2) and are equal to no sentence of the empty module's main module (koreSentencesEqual,
//       Source and Location dropped).
// (1) uses a Source string only as an opaque key, joined by whole-value set membership; nothing
// reads inside it. A residue holding sentences under more than one Source string not in the
// builtin set is "not separated" and listed. A hand-written KORE text's sentences are all of its
// sentences, and its definition and modules count too.
import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { createRequire } from 'node:module'
import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { cacheKey, definitionPath } from '../tools/excerpt.ts'

const HERE = dirname(fileURLToPath(import.meta.url))
const PACKAGE = dirname(HERE)
const CHECKOUT = join(PACKAGE, '..', '..', '..')
const OUT = join(HERE, 'N1.json')
const SOURCE = "org'Stop'kframework'Stop'attributes'Stop'Source"
const LOCATION = "org'Stop'kframework'Stop'attributes'Stop'Location"
const DROP = [SOURCE, LOCATION]

type Json = null | boolean | number | string | Json[] | { [key: string]: Json }
type Obj = { [key: string]: Json }

type NativeDefinition = {
  moduleNames(): string[]
  sentences(filter?: string | null): string
  toJson(pretty?: boolean | null): string
  validity(): string | null
}
type Native = {
  parseKoreDefinitionNative(source: string): NativeDefinition
  koreSentenceAttributeStringNative(sentence: string, key: string): string | null
  koreSentencesEqualNative(left: string, right: string, dropAttributes?: string[] | null): boolean
  decodeKoreLabelNative(symbol: string): string
}

function loadBinding(): Native {
  const dir = process.env.K_RUST_NAPI ?? join(CHECKOUT, 'crates', 'k-rust-napi')
  const index = join(dir, 'native.js')
  if (!existsSync(index)) throw new Error(`no binding at ${index} (set K_RUST_NAPI to a built crates/k-rust-napi)`)
  const b = createRequire(import.meta.url)(index) as Partial<Native>
  for (const name of ['parseKoreDefinitionNative', 'koreSentenceAttributeStringNative', 'koreSentencesEqualNative', 'decodeKoreLabelNative'] as const) {
    if (typeof b[name] !== 'function') throw new Error(`the binding at ${dir} lacks ${name}`)
  }
  return b as Native
}

// TOML files are plumbing data: Bun's TOML reader, else Python's tomllib as tools/expect.ts reads TOML.
function readToml<T>(file: string): T {
  const bun = (globalThis as { Bun?: { TOML: { parse(text: string): unknown } } }).Bun
  if (bun) return bun.TOML.parse(readFileSync(file, 'utf8')) as T
  const script = 'import json, sys, tomllib\nwith open(sys.argv[1], "rb") as f:\n    json.dump(tomllib.load(f), sys.stdout)\n'
  return JSON.parse(execFileSync('python3', ['-I', '-c', script, file], { encoding: 'utf8', maxBuffer: 1 << 28 })) as T
}

type Row = {
  id: string; dir?: string; key: string; command: string; files: string[]; file_sha256: string[]
  exit: number; definition_kore_sha256: string; text?: string
}
type Manifest = { pin: string; entry: Row[] }

const sha256 = (data: string | Buffer) => createHash('sha256').update(data).digest('hex')

class MissingCache extends Error {}

/** A cache entry's definition.kore, refused unless its sha256 is the row's. */
function readCached(path: string, row: Row, where: string): string {
  if (row.exit !== 0) throw new Error(`${where} row ${row.id}: exit ${row.exit}, no definition`)
  if (!existsSync(path)) throw new MissingCache(`${where} row ${row.id}: no cache entry ${path}`)
  const bytes = readFileSync(path)
  const got = sha256(bytes)
  if (got !== row.definition_kore_sha256) {
    throw new Error(`refused: ${path} has sha256 ${got}, not ${where} row ${row.id}'s definition_kore_sha256 ${row.definition_kore_sha256}`)
  }
  return bytes.toString('utf8')
}

const isObj = (v: Json | undefined): v is Obj => typeof v === 'object' && v !== null && !Array.isArray(v)

type Located = { module: string; index: number; sentence: Obj; hook?: string }
type Parsed = { definition: NativeDefinition; modules: string[]; located: Located[]; json: Obj }

function parse(b: Native, text: string): Parsed {
  const definition = b.parseKoreDefinitionNative(text)
  const json = JSON.parse(definition.toJson(false)) as Obj
  if (!isObj(json.definition)) throw new Error('the definition JSON has no definition member')
  return { definition, modules: definition.moduleNames(), located: JSON.parse(definition.sentences(null)) as Located[], json: json.definition }
}

/** The KORE names of a list of attribute patterns (each an `App` node). */
function attributeKeys(attributes: Json | undefined): string[] {
  if (!Array.isArray(attributes)) throw new Error('an attributes member is not an array')
  return attributes.map(a => {
    if (!isObj(a) || a.tag !== 'App' || typeof a.name !== 'string') throw new Error('an attribute is not an application')
    return a.name
  })
}

/** The module and definition attribute keys of a definition JSON. */
function outerKeys(def: Obj): string[] {
  const out = attributeKeys(def.attributes)
  if (!Array.isArray(def.modules)) throw new Error('the definition JSON has no modules array')
  for (const m of def.modules) {
    if (!isObj(m)) throw new Error('a module is not an object')
    out.push(...attributeKeys(m.attributes))
  }
  return out
}

/** Every `tag` value of the nodes of a JSON tree. */
function tagsOf(node: Json, into: Set<string>): void {
  if (Array.isArray(node)) {
    for (const child of node) tagsOf(child, into)
  } else if (isObj(node)) {
    if (typeof node.tag === 'string') into.add(node.tag)
    for (const key of Object.keys(node)) tagsOf(node[key], into)
  }
}

/** The symbols and aliases a pattern applies: `App` names and `LeftAssoc`/`RightAssoc` symbols. */
function heads(node: Json, into: Set<string>): void {
  if (Array.isArray(node)) {
    for (const child of node) heads(child, into)
  } else if (isObj(node)) {
    if (node.tag === 'App' && typeof node.name === 'string') into.add(node.name)
    if ((node.tag === 'LeftAssoc' || node.tag === 'RightAssoc') && typeof node.symbol === 'string') into.add(node.symbol)
    for (const key of Object.keys(node)) heads(node[key], into)
  }
}

/** A sentence's kind: the binding's tag, Sort and Symbol split by the binding's `hooked`. */
function kindOf(s: Obj): string {
  const tag = String(s.tag)
  if ((tag === 'Sort' || tag === 'Symbol') && s.hooked === true) return `Hooked${tag}`
  return tag
}

type Facts = {
  sentences: number
  kinds: Set<string>
  tags: Set<string>
  attributeTags: Set<string>
  attributeKeys: Set<string>
  hooksDeclared: Set<string>
  hooksApplied: Set<string>
  structure: Set<string>
  validity: string | null
}

/** What a list of sentences exercises. `hookOf` maps a declared name to its hook, over the whole text. */
function factsOf(sentences: Located[], hookOf: Map<string, string>): Facts {
  const f: Facts = { sentences: sentences.length, kinds: new Set(), tags: new Set(), attributeTags: new Set(), attributeKeys: new Set(), hooksDeclared: new Set(), hooksApplied: new Set(), structure: new Set(), validity: null }
  for (const s of sentences) {
    f.kinds.add(kindOf(s.sentence))
    // A row of a pattern or sort form is tied by the sentence's body; the tags inside its
    // attributes (application patterns, kore-syntax.md:232-233) are recorded apart.
    for (const key of Object.keys(s.sentence)) {
      if (key !== 'tag') tagsOf(s.sentence[key], key === 'attributes' ? f.attributeTags : f.tags)
    }
    for (const k of attributeKeys(s.sentence.attributes)) f.attributeKeys.add(k)
    if (s.hook !== undefined) f.hooksDeclared.add(s.hook)
    const applied = new Set<string>()
    for (const member of ['pattern', 'left', 'right']) heads(s.sentence[member], applied)
    for (const n of applied) {
      const h = hookOf.get(n)
      if (h !== undefined) f.hooksApplied.add(h)
    }
  }
  if (f.attributeKeys.size > 0) f.structure.add('attributes')
  return f
}

function hookTable(located: Located[]): Map<string, string> {
  const out = new Map<string, string>()
  for (const s of located) if (s.hook !== undefined && typeof s.sentence.name === 'string') out.set(s.sentence.name, s.hook)
  return out
}

/** The number of sentences carrying each attribute key, plus module and definition attributes. */
function keyCounts(p: Parsed): Map<string, number> {
  const out = new Map<string, number>()
  const bump = (k: string) => out.set(k, (out.get(k) ?? 0) + 1)
  for (const s of p.located) for (const k of new Set(attributeKeys(s.sentence.attributes))) bump(k)
  for (const k of outerKeys(p.json)) bump(k)
  return out
}

type HandRow = {
  id: string; group: string; family: string; construct: string; locator: string
  tags?: string[]; kinds?: string[]; structure?: string; conditions?: string[]; entries?: string[]; state?: string
}
type HandRows = { row: HandRow[]; manual: { locator: string; attributes: string[]; internal: string[] } }

type Entry = { id: string; kind: 'case' | 'text'; dir: string; cls: string; facts: Facts | null; residueSources?: number; note?: string }

const sorted = (s: Iterable<string>) => [...s].sort()

function generate(b: Native): Obj {
  const manifest = readToml<Manifest>(join(PACKAGE, 'kompiled.toml'))
  const loc = { pin: manifest.pin, rows: new Map() }
  const rowById = new Map(manifest.entry.map(r => [r.id, r]))
  const rowByDir = new Map(manifest.entry.filter(r => r.dir !== undefined).map(r => [r.dir!, r]))
  const cached = (row: Row) => readCached(definitionPath(loc, row as never), row, 'kompiled.toml')
  const one = (id: string) => {
    const r = rowById.get(id)
    if (!r) throw new Error(`kompiled.toml has no row ${id}`)
    return r
  }

  // The empty module and the universe, with their texts checked against their rows.
  const emptyRow = one('empty-module')
  if (emptyRow.text === undefined || sha256(emptyRow.text) !== emptyRow.file_sha256[0] || cacheKey(emptyRow as never) !== emptyRow.key) {
    throw new Error('kompiled.toml row empty-module: text, file_sha256 and key disagree')
  }
  const universeRow = one('universe')
  const universeFile = readFileSync(join(HERE, 'universe.k'))
  if (universeRow.files.length !== 1 || sha256(universeFile) !== universeRow.file_sha256[0] || cacheKey(universeRow as never) !== universeRow.key) {
    throw new Error('kompiled.toml row universe: n1/universe.k, file_sha256 and key disagree')
  }
  const empty = parse(b, cached(emptyRow))
  const universe = parse(b, cached(universeRow))

  // native kore.k (N3's text).
  const native = readToml<Manifest>(join(PACKAGE, 'native', 'kompiled.toml'))
  const koreKRows = native.entry.filter(r => r.id === 'kore-k')
  if (koreKRows.length !== 1) throw new Error(`native/kompiled.toml: ${koreKRows.length} rows with id kore-k, not 1`)
  const koreKRow = koreKRows[0]
  const koreKPath = join(dirname(definitionPath({ pin: native.pin, rows: new Map() }, { key: koreKRow.key } as never)), 'kompiled', 'definition.kore')
  const koreK = parse(b, readCached(koreKPath, koreKRow, 'native/kompiled.toml'))

  // The builtin Source keys and the empty module's main-module sentences, by kind and name.
  const source = (s: Obj) => b.koreSentenceAttributeStringNative(JSON.stringify(s), SOURCE)
  const builtinSources = new Set<string>()
  for (const p of [empty, universe]) for (const s of p.located) {
    const src = source(s.sentence)
    if (src !== null) builtinSources.add(src)
  }
  const bucket = (s: Obj) => `${String(s.tag)}\u0000${typeof s.name === 'string' ? s.name : ''}`
  const base = new Map<string, string[]>()
  for (const s of empty.located) {
    if (s.module !== empty.modules[empty.modules.length - 1]) continue
    const k = bucket(s.sentence)
    base.set(k, [...(base.get(k) ?? []), JSON.stringify(s.sentence)])
  }

  // Attribute keys seen in compiled texts.
  type Seen = { universe: number; koreK: number; entryTexts: number; koreTexts: number }
  const seen = new Map<string, Seen>()
  const seenRecord = (k: string) => {
    let r = seen.get(k)
    if (!r) { r = { universe: 0, koreK: 0, entryTexts: 0, koreTexts: 0 }; seen.set(k, r) }
    return r
  }
  for (const [k, n] of keyCounts(universe)) seenRecord(k).universe = n
  for (const [k, n] of keyCounts(koreK)) seenRecord(k).koreK = n

  // The entries, by directory and file name.
  const entries: Entry[] = []
  for (const group of ['cases', 'texts'] as const) {
    for (const id of readdirSync(join(PACKAGE, group)).sort()) {
      const dir = `${group}/${id}`
      const files = new Set(readdirSync(join(PACKAGE, dir)))
      const kind = group === 'cases' ? 'case' : 'text'
      // A row decides first (a text's K file need not be named after the entry: t408's is lst.k).
      const row = rowByDir.get(dir)
      if (row) rowByDir.delete(dir)
      const kText = [...files].some(f => f.endsWith('.k'))
      const koreText = kind === 'text' && files.has(`${id}.kore`)
      const e: Entry = { id, kind, dir, cls: '', facts: null }
      entries.push(e)
      if (!row && koreText) {
        let p: Parsed
        try {
          p = parse(b, readFileSync(join(PACKAGE, dir, `${id}.kore`), 'utf8'))
        } catch (err) {
          e.cls = 'unparsed'
          e.note = String((err as Error).message ?? err).split('\n')[0]
          continue
        }
        e.cls = 'kore-text'
        const f = factsOf(p.located, hookTable(p.located))
        for (const k of outerKeys(p.json)) f.attributeKeys.add(k)
        if (f.attributeKeys.size > 0) f.structure.add('attributes')
        f.structure.add('definition')
        if (p.modules.length > 0) f.structure.add('module')
        const v = p.definition.validity()
        if (v !== null) {
          const violation = JSON.parse(v) as Obj
          f.validity = typeof violation.condition === 'string' ? violation.condition : null
        }
        for (const k of new Set([...attributeKeys(p.json.attributes), ...p.located.flatMap(s => attributeKeys(s.sentence.attributes)), ...outerKeys(p.json)])) seenRecord(k).koreTexts++
        e.facts = f
      } else if (!row) {
        e.cls = kText ? 'no-row' : 'declaration'
      } else if (row.exit !== 0) {
        e.cls = 'rejected'
      } else {
        let p: Parsed
        try {
          p = parse(b, cached(row))
        } catch (err) {
          if (!(err instanceof MissingCache)) throw err
          e.cls = 'no-cache'
          continue
        }
        e.cls = 'kompiled'
        for (const k of keyCounts(p).keys()) seenRecord(k).entryTexts++
        const main = p.modules[p.modules.length - 1]
        const ownSources = new Set<string>()
        const residue = p.located.filter(s => {
          if (s.module !== main) return false
          const src = source(s.sentence)
          if (src !== null && builtinSources.has(src)) return false
          const j = JSON.stringify(s.sentence)
          if ((base.get(bucket(s.sentence)) ?? []).some(c => b.koreSentencesEqualNative(j, c, DROP))) return false
          if (src !== null) ownSources.add(src)
          return true
        })
        e.residueSources = ownSources.size
        e.facts = factsOf(residue, hookTable(p.located))
      }
    }
  }

  if (rowByDir.size > 0) throw new Error(`kompiled.toml rows of no entry directory: ${[...rowByDir.keys()].join(', ')}`)

  // The rows: hand rows, then one attribute-key row per key seen anywhere.
  const hand = readToml<HandRows>(join(HERE, 'ROWS.toml'))
  const handIds = new Set<string>()
  for (const r of hand.row) {
    if (handIds.has(r.id)) throw new Error(`ROWS.toml: two rows ${r.id}`)
    handIds.add(r.id)
  }
  const entryIds = new Set(entries.map(e => e.id))
  for (const r of hand.row) for (const id of r.entries ?? []) {
    if (!entryIds.has(id)) throw new Error(`ROWS.toml row ${r.id}: hand tie ${id} names no entry`)
  }
  const tieOf = (r: HandRow, e: Entry): string | null => {
    const f = e.facts
    if (f) {
      if (r.tags?.some(t => f.tags.has(t))) return 'tag'
      if (r.kinds?.some(k => f.kinds.has(k))) return 'kind'
      if (r.structure !== undefined && f.structure.has(r.structure)) return 'structure'
      if (r.conditions !== undefined && f.validity !== null && r.conditions.includes(f.validity)) return 'condition'
    }
    if (r.entries?.includes(e.id)) return 'hand'
    return null
  }
  const decode = (k: string) => {
    try { return b.decodeKoreLabelNative(k) } catch { return null }
  }

  type Ledger = { id: string; group: string; family: string; construct: string; locator: string; entries: string[]; byTie: Record<string, number>; cases: number; texts: number; state: string; done: Obj }
  const ledger: Ledger[] = []
  const tiedRows = new Map<string, string[]>(entries.map(e => [e.id, []]))
  const finish = (r: Omit<Ledger, 'cases' | 'texts' | 'state' | 'done'>, handState: string | undefined): Ledger => {
    const tied = entries.filter(e => r.entries.includes(e.id))
    const cases = tied.filter(e => e.kind === 'case').length
    const texts = tied.length - cases
    for (const e of tied) tiedRows.get(e.id)!.push(r.id)
    const state = handState !== undefined && tied.length > 0 ? handState : 'open'
    return {
      ...r, cases, texts, state,
      done: {
        ruled: tied.length > 0 ? `tied to ${tied.length} entries (${cases} cases, ${texts} texts)` : 'no entry',
        mutations: 'unknown', kcore: 'unknown', compare: 'unknown',
      },
    }
  }
  for (const r of hand.row) {
    const byTie: Record<string, number> = {}
    const ids: string[] = []
    for (const e of entries) {
      const t = tieOf(r, e)
      if (t === null) continue
      ids.push(e.id)
      byTie[t] = (byTie[t] ?? 0) + 1
    }
    ledger.push(finish({ id: r.id, group: r.group, family: r.family, construct: r.construct, locator: r.locator, entries: ids, byTie }, r.state))
  }
  const attributeRows: Obj[] = []
  for (const key of sorted(seen.keys())) {
    const ids = entries.filter(e => e.facts?.attributeKeys.has(key)).map(e => e.id)
    const name = decode(key)
    const l = finish({ id: `a:${key}`, group: 'attribute-key', family: 'attribute', construct: name ?? key, locator: 'compiled texts', entries: ids, byTie: ids.length > 0 ? { key: ids.length } : {} }, undefined)
    ledger.push(l)
    attributeRows.push({ key, decoded: name, seenIn: seen.get(key)! as unknown as Json, entries: ids.length })
  }

  // The census.
  const census: Obj[] = entries.map(e => {
    const rec: Obj = { id: e.id, kind: e.kind, class: e.cls }
    if (e.note !== undefined) rec.note = e.note
    if (e.facts) {
      rec.sentences = e.facts.sentences
      if (e.residueSources !== undefined) rec.separated = e.residueSources <= 1
      rec.kinds = sorted(e.facts.kinds)
      rec.tags = sorted(e.facts.tags)
      rec.attributeTags = sorted(e.facts.attributeTags)
      rec.attributeKeys = sorted(e.facts.attributeKeys)
      rec.hooksDeclared = sorted(e.facts.hooksDeclared)
      rec.hooksApplied = sorted(e.facts.hooksApplied)
      if (e.cls === 'kore-text') { rec.structure = sorted(e.facts.structure); rec.validity = e.facts.validity }
    }
    rec.rows = tiedRows.get(e.id)!
    return rec
  })

  // The uncovered list.
  const decodedNames = new Set(attributeRows.map(r => r.decoded).filter((n): n is string => typeof n === 'string'))
  const manualMissing = [...hand.manual.attributes, ...hand.manual.internal].filter(n => !decodedNames.has(n))
  const entriesWithNoRow = entries.filter(e => tiedRows.get(e.id)!.length === 0).map(e => ({ id: e.id, class: e.cls }))
  const rowsWithNoEntry = ledger.filter(r => r.entries.length === 0).map(r => r.id)
  const notSeparated = entries.filter(e => e.residueSources !== undefined && e.residueSources > 1).map(e => e.id)

  const count = <T>(xs: T[], f: (x: T) => string) => {
    const m: Record<string, number> = {}
    for (const x of xs) m[f(x)] = (m[f(x)] ?? 0) + 1
    return m
  }
  return {
    n1: 'the universe ledger, slice 1: grammar, validity and attribute-key rows, the census tie and the uncovered list (n1/README.md)',
    source: {
      pin: manifest.pin,
      universe: { key: universeRow.key, definition_kore_sha256: universeRow.definition_kore_sha256 },
      emptyModule: { key: emptyRow.key, definition_kore_sha256: emptyRow.definition_kore_sha256 },
      koreK: { pin: native.pin, key: koreKRow.key, definition_kore_sha256: koreKRow.definition_kore_sha256 },
      builtinSourceKeys: builtinSources.size,
    },
    counts: {
      rows: count(ledger, r => r.group),
      rowStates: count(ledger, r => `${r.group}: ${r.state}`),
      entries: entries.length,
      entryClasses: count(entries, e => `${e.kind} ${e.cls}`),
      entriesTied: entries.length - entriesWithNoRow.length,
      entriesWithNoRow: entriesWithNoRow.length,
      rowsTied: ledger.length - rowsWithNoEntry.length,
      rowsWithNoEntry: rowsWithNoEntry.length,
      manualAttributesInNoText: manualMissing.length,
      notSeparated: notSeparated.length,
      universe: { sentences: count(universe.located, s => String(s.sentence.tag)), hooks: new Set(universe.located.flatMap(s => s.hook === undefined ? [] : [s.hook])).size, attributeKeys: keyCounts(universe).size },
    },
    uncovered: {
      rowsWithNoEntry,
      entriesWithNoRow: entriesWithNoRow as unknown as Json,
      manualAttributesInNoText: manualMissing,
      notSeparated,
    },
    rows: ledger as unknown as Json,
    attributeKeys: attributeRows,
    census,
  }
}

/** The first path where two JSON values differ, or null when they are equal. */
function firstDifference(a: Json, b: Json, path = '$'): string | null {
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b)) return path
    if (a.length !== b.length) return `${path} (length ${a.length} vs ${b.length})`
    for (let i = 0; i < a.length; i++) {
      const d = firstDifference(a[i], b[i], `${path}[${i}]`)
      if (d) return d
    }
    return null
  }
  if (isObj(a) || isObj(b)) {
    if (!isObj(a) || !isObj(b)) return path
    const ka = Object.keys(a), kb = Object.keys(b)
    if (ka.length !== kb.length || ka.some((k, i) => k !== kb[i])) return `${path} (members ${ka.join(',')} vs ${kb.join(',')})`
    for (const k of ka) {
      const d = firstDifference(a[k], b[k], `${path}.${k}`)
      if (d) return d
    }
    return null
  }
  return a === b ? null : path
}

/** N1.json's layout: the top-level members, each list of records one record per line. */
function layout(doc: Obj): string {
  const members = Object.keys(doc).map(k => {
    const v = doc[k]
    const body = Array.isArray(v) && v.length > 0 && v.every(isObj)
      ? `[\n${v.map(r => '  ' + JSON.stringify(r)).join(',\n')}\n ]`
      : JSON.stringify(v, null, 1).split('\n').join('\n ')
    return ` ${JSON.stringify(k)}: ${body}`
  })
  return `{\n${members.join(',\n')}\n}\n`
}

const args = process.argv.slice(2)
if (args.length > 1 || (args.length === 1 && args[0] !== '--check')) {
  process.stderr.write('usage: n1.ts [--check]\n')
  process.exit(2)
}
const fresh = generate(loadBinding())
if (args[0] === '--check') {
  if (!existsSync(OUT)) {
    process.stderr.write(`n1: no committed ${OUT}\n`)
    process.exit(1)
  }
  const committed = JSON.parse(readFileSync(OUT, 'utf8')) as Json
  const d = firstDifference(committed, JSON.parse(JSON.stringify(fresh)) as Json)
  if (d) {
    process.stderr.write(`n1: N1.json differs from the regenerated ledger at ${d}; run n1.ts to regenerate\n`)
    process.exit(1)
  }
  process.stdout.write('n1: N1.json is current\n')
} else {
  writeFileSync(OUT, layout(fresh))
  process.stdout.write(`n1: wrote ${OUT}\n`)
}
