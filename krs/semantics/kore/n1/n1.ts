// N1, slices 1 and 2 (partial): the universe ledger's grammar, validity, attribute-key, hook and
// declaration rows (each hook row's family and dispatch from the binding's hookParts), the census
// of what each catalogue entry exercises, and the uncovered list (README.md beside this file), through the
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
// Shared with native/n3/n3.ts (imported; n3.ts runs only as the entry script): the binding loader,
// the TOML reader, sha256, the cache-root resolution of a build, the reader of native/kompiled.toml's
// current kore-k row, and the JSON comparison and layout of the --check mode.
//
// Inputs (every cache entry is refused unless its sha256 is its row's definition_kore_sha256):
//   - kompiled.toml (the catalogue): the row `empty-module` (its `text` checked against file_sha256
//     and key) and one row per entry, under the catalogue's cache root as tools/excerpt.ts resolves
//     it (KK_KOMPILED moves it);
//   - n1/kompiled.toml: the row `universe` (n1/universe.k checked against file_sha256 and key),
//     under N1's own cache root, KK_KOMPILED_N1, by default the directory kk-kompiled-n1 beside
//     the catalogue's cache root (so no host path is written here), as
//     <root>/<pin>/<key>/definition.kore;
//   - native/kompiled.toml's current kore-k row (native kore.k, N3's text), read by n3.ts;
//   - n1/ROWS.toml, the hand rows; the entry directories cases/* and texts/*, by file name only.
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
import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { cacheKey, definitionPath } from '../tools/excerpt.ts'
import {
  type Json, type Obj, firstDifference, isEntry, isObj, layout, loadBinding, readDefinition, readToml, sha256,
} from '../native/n3/n3.ts'

const HERE = dirname(fileURLToPath(import.meta.url))
const PACKAGE = dirname(HERE)
const OUT = join(HERE, 'N1.json')
const SOURCE = "org'Stop'kframework'Stop'attributes'Stop'Source"
const LOCATION = "org'Stop'kframework'Stop'attributes'Stop'Location"
const DROP = [SOURCE, LOCATION]
// The catalogue's cache root is <root> in excerpt.ts's <root>/<pin>/<key>/definition.kore.
const CATALOGUE_ROOT = dirname(dirname(dirname(definitionPath({ pin: 'pin', rows: new Map() }, { key: 'key' } as never))))
const N1_ROOT = process.env.KK_KOMPILED_N1 ?? join(dirname(CATALOGUE_ROOT), 'kk-kompiled-n1')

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
  hookPartsNative(hook: string): { namespace: string; name: string; dispatched: boolean } | null | undefined
}
const N1_FUNCTIONS = ['parseKoreDefinitionNative', 'koreSentenceAttributeStringNative', 'koreSentencesEqualNative', 'decodeKoreLabelNative', 'hookPartsNative']

type Row = {
  id: string; dir?: string; key: string; command: string; files: string[]; file_sha256: string[]
  exit: number; definition_kore_sha256: string; text?: string; backend?: string
}
type Manifest = { pin: string; entry: Row[] }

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
type HandRows = {
  row: HandRow[]
  manual: { locator: string; attributes: string[]; internal: string[] }
  world: { locator: string; hooks: string[] }
  hookValue: { entry: string; hooks: string[] }[]
}

type HookParts = { family: string; dispatched: boolean | 'unknown' }
/**
 * Each hook name's family (its namespace) and whether krust evaluates it, from one call per hook
 * name of the binding's hookPartsNative (the native function the binding's hookPartsAll maps over;
 * only native functions are loaded here). The family is keyed by hook namespace (a8's ruling): the
 * answer's `namespace`, and `dispatched` is the same answer's. A null answer (krust's code names no
 * namespace for the name) is `unknown` in both columns, as hookPartsAll's `unknown: true`. The hook
 * name is never split here.
 */
function hookParts(b: Native, hooks: string[]): Map<string, HookParts> {
  return new Map(hooks.map(h => {
    const p = b.hookPartsNative(h) ?? null
    return [h, p === null ? { family: 'unknown', dispatched: 'unknown' } : { family: p.namespace, dispatched: p.dispatched }]
  }))
}

type Entry = { id: string; kind: 'case' | 'text'; dir: string; cls: string; facts: Facts | null; residueSources?: number; note?: string }

const sorted = (s: Iterable<string>) => [...s].sort()

function generate(b: Native): Obj {
  const manifest = readToml<Manifest>(join(PACKAGE, 'kompiled.toml'))
  const loc = { pin: manifest.pin, rows: new Map() }
  // By id alone, an id's haskell row where it has two (kompiled.toml's header): later rows win a Map.
  const byIdOrder = [...manifest.entry.filter(r => r.backend !== 'haskell'), ...manifest.entry.filter(r => r.backend === 'haskell')]
  const rowById = new Map(byIdOrder.map(r => [r.id, r]))
  const rowByDir = new Map(byIdOrder.filter(r => r.dir !== undefined).map(r => [r.dir!, r]))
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
  const n1Table = readToml<Manifest>(join(HERE, 'kompiled.toml'))
  const universeRows = n1Table.entry.filter(r => r.id === 'universe')
  if (universeRows.length !== 1) throw new Error(`n1/kompiled.toml: ${universeRows.length} rows with id universe, not 1`)
  const universeRow = universeRows[0]
  const universeFile = readFileSync(join(HERE, 'universe.k'))
  if (universeRow.files.length !== 1 || sha256(universeFile) !== universeRow.file_sha256[0] || cacheKey(universeRow as never) !== universeRow.key) {
    throw new Error('n1/kompiled.toml row universe: n1/universe.k, file_sha256 and key disagree')
  }
  const empty = parse(b, cached(emptyRow))
  const universe = parse(b, readCached(join(N1_ROOT, n1Table.pin, universeRow.key, 'definition.kore'), universeRow, 'n1/kompiled.toml'))

  // native kore.k (N3's text): the current kore-k row, read and checked by n3.ts.
  const koreKRead = readDefinition()
  const koreKRow = koreKRead.row
  const koreK = parse(b, koreKRead.text)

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

  type Ledger = { id: string; group: string; family: string; construct: string; locator: string; entries: string[]; byTie: Record<string, number>; detail?: Obj; cases: number; texts: number; state: string; done: Obj }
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

  // Hook rows: one per hook name the universe's compile declares (a sort's or symbol's hook{}("H"),
  // whole), with its declarations and whether each carries `total` (an attribute key whose
  // decoding is "total"). An entry is tied by the census's hook facts (a hook its own sentences
  // declare or apply) or by a hand tie: a hook-value entry whose `hook = [..]` lists the name.
  const isTotal = (s: Obj) => attributeKeys(s.attributes).some(k => decode(k) === 'total')
  const declarationsOf = new Map<string, Obj[]>()
  for (const s of universe.located) {
    if (s.hook === undefined) continue
    const d: Obj = { kind: String(s.sentence.tag), name: String(s.sentence.name), total: isTotal(s.sentence) }
    declarationsOf.set(s.hook, [...(declarationsOf.get(s.hook) ?? []), d])
  }
  const hookNames = sorted(declarationsOf.keys())
  const world = new Set(hand.world.hooks)
  for (const h of world) if (!declarationsOf.has(h)) throw new Error(`ROWS.toml [world]: ${h} is no hook name of the universe's compile`)
  const handHooks = new Map<string, Set<string>>()
  for (const t of hand.hookValue) {
    if (!entryIds.has(t.entry)) throw new Error(`ROWS.toml [[hookValue]]: ${t.entry} names no entry`)
    if (handHooks.has(t.entry)) throw new Error(`ROWS.toml [[hookValue]]: two tables for ${t.entry}`)
    handHooks.set(t.entry, new Set(t.hooks))
  }
  const hookTie = (h: string, e: Entry): string | null => {
    if (e.facts && (e.facts.hooksDeclared.has(h) || e.facts.hooksApplied.has(h))) return 'census'
    if (handHooks.get(e.id)?.has(h)) return 'hand'
    return null
  }
  const tiesOf = (hooks: string[]) => {
    const byTie: Record<string, number> = {}
    const ids: string[] = []
    for (const e of entries) {
      const t = hooks.map(h => hookTie(h, e)).find(x => x !== null) ?? null
      if (t === null) continue
      ids.push(e.id)
      byTie[t] = (byTie[t] ?? 0) + 1
    }
    return { ids, byTie }
  }
  const parts = hookParts(b, hookNames)
  for (const h of hookNames) {
    const { ids, byTie } = tiesOf([h])
    const p = parts.get(h)!
    ledger.push(finish({
      id: `h:${h}`, group: 'hook', family: p.family, construct: h, locator: 'the universe compile', entries: ids, byTie,
      detail: { dispatched: p.dispatched, class: world.has(h) ? 'W' : 'P', declarations: declarationsOf.get(h)! },
    }, undefined))
  }

  // Declaration rows: one per sort the universe's compile declares, with its sort hook if any, tied
  // as its hook's row is.
  const sortDeclarations = universe.located.filter(s => s.sentence.tag === 'Sort')
  for (const s of sortDeclarations) {
    const name = String(s.sentence.name)
    const { ids, byTie } = s.hook === undefined ? { ids: [], byTie: {} } : tiesOf([s.hook])
    ledger.push(finish({
      id: `d:${name}`, group: 'declaration', family: 'sort', construct: name, locator: `the universe compile, module ${s.module}`, entries: ids, byTie,
      detail: { hook: s.hook ?? null },
    }, undefined))
  }
  const rowIds = new Set<string>()
  for (const r of ledger) {
    if (rowIds.has(r.id)) throw new Error(`two ledger rows ${r.id}`)
    rowIds.add(r.id)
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
  const hookValueHooksWithNoRow = hand.hookValue.flatMap(t => t.hooks.filter(h => !declarationsOf.has(h)).map(h => ({ entry: t.entry, hook: h })))
  const censusHooksWithNoRow = entries.flatMap(e => e.facts === null ? [] : sorted(new Set([...e.facts.hooksDeclared, ...e.facts.hooksApplied])).filter(h => !declarationsOf.has(h)).map(h => ({ entry: e.id, hook: h })))
  const allDeclarations = [...declarationsOf.values()].flat()
  const groupOf = new Map(ledger.map(r => [r.id, r.group]))

  const count = <T>(xs: T[], f: (x: T) => string) => {
    const m: Record<string, number> = {}
    for (const x of xs) m[f(x)] = (m[f(x)] ?? 0) + 1
    return m
  }
  return {
    n1: 'the universe ledger, slice 2 (partial): grammar, validity, attribute-key, hook and declaration rows, hook families and dispatch from the binding\'s hookParts, the census tie and the uncovered list; the comparison with HOOK-PLAN section 2 pending (n1/README.md)',
    source: {
      pin: manifest.pin,
      universe: { pin: n1Table.pin, key: universeRow.key, definition_kore_sha256: universeRow.definition_kore_sha256 },
      emptyModule: { key: emptyRow.key, definition_kore_sha256: emptyRow.definition_kore_sha256 },
      koreK: { pin: koreKRead.pin, key: koreKRow.key, definition_kore_sha256: koreKRow.definition_kore_sha256 },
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
      rowsWithNoEntryByGroup: count(ledger.filter(r => r.entries.length === 0), r => r.group),
      entriesTiedOnlyByHookRows: entries.filter(e => {
        const rs = tiedRows.get(e.id)!
        return rs.length > 0 && rs.every(id => groupOf.get(id) === 'hook' || groupOf.get(id) === 'declaration')
      }).length,
      manualAttributesInNoText: manualMissing.length,
      notSeparated: notSeparated.length,
      universe: { sentences: count(universe.located, s => String(s.sentence.tag)), hooks: hookNames.length, attributeKeys: keyCounts(universe).size },
      hooks: {
        names: hookNames.length,
        declarations: allDeclarations.length,
        declarationsByKind: count(allDeclarations, d => String(d.kind)),
        totalDeclarations: allDeclarations.filter(d => d.total === true).length,
        namesWithMoreThanOneDeclaration: hookNames.filter(h => declarationsOf.get(h)!.length > 1),
        classes: count(hookNames, h => (world.has(h) ? 'W' : 'P')),
        families: Object.fromEntries(sorted(new Set(hookNames.map(h => parts.get(h)!.family))).map(fam => {
          const rows = ledger.filter(r => r.group === 'hook' && r.family === fam)
          const names = rows.map(r => r.construct)
          return [fam, {
            names: rows.length,
            tied: rows.filter(r => r.entries.length > 0).length,
            dispatched: names.filter(h => parts.get(h)!.dispatched === true).length,
            notDispatched: names.filter(h => parts.get(h)!.dispatched === false).length,
            W: names.filter(h => world.has(h)).length,
          }]
        })),
        unknownFamily: hookNames.filter(h => parts.get(h)!.family === 'unknown'),
      },
      sortDeclarations: { sorts: sortDeclarations.length, hooked: sortDeclarations.filter(s => s.hook !== undefined).length },
      hookValueHooksWithNoRow: hookValueHooksWithNoRow.length,
      censusHooksWithNoRow: censusHooksWithNoRow.length,
    },
    uncovered: {
      rowsWithNoEntry,
      entriesWithNoRow: entriesWithNoRow as unknown as Json,
      manualAttributesInNoText: manualMissing,
      notSeparated,
      hookValueHooksWithNoRow,
      censusHooksWithNoRow,
    },
    rows: ledger as unknown as Json,
    attributeKeys: attributeRows,
    census,
  }
}

function main(): void {
  const args = process.argv.slice(2)
  if (args.length > 1 || (args.length === 1 && args[0] !== '--check')) {
    process.stderr.write('usage: n1.ts [--check]\n')
    process.exit(2)
  }
  const fresh = generate(loadBinding<Native>(N1_FUNCTIONS))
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
}

if (isEntry(import.meta)) main()
