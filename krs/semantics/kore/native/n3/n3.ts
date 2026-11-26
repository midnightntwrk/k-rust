// N3: the construct set of native kore.k's compiled KORE (README.md beside this file), listed
// through the k-rust napi binding. No KORE text is parsed, printed, compared or rewritten here: the
// binding reads the definition and prints every declaration, and this script selects, routes and
// counts fields of the binding's JSON answers.
//
//   bun native/n3/n3.ts           regenerate native/n3/N3.json
//   bun native/n3/n3.ts --check   regenerate and compare with the committed N3.json (exit 1 on a difference)
//
// It runs under Bun and under Node (erasable TypeScript only). The binding is the directory
// K_RUST_NAPI names (a crates/k-rust-napi whose native module is built), else this checkout's
// crates/k-rust-napi; only its native functions (native.js) are called. It never kompiles.
//
// Input. native/kompiled.toml's current row gives the pin, the key and definition_kore_sha256: the
// one row with id `kore-k` whose key is the file's top-level `current` (the table may hold rows of
// earlier kore.k builds that a consumer pins by key). The definition is <root>/<pin>/<key>/kompiled/definition.kore, where <root> is the cache root
// as tools/excerpt.ts resolves it (KK_KOMPILED moves it). Its sha256 must be the row's, else the
// script refuses. N3.json records the row's key and sha, so a new kore.k build (a new row key)
// shows as a --check difference until N3.json is regenerated.
//
// Origin groups. The binding returns a sentence's Source attribute as kompile writes it, one
// string (koreSentenceAttributeStringNative); it has no field naming the file a sentence comes
// from. So sentences are grouped by that exact string, used only as an opaque key, and the groups
// are numbered by first appearance in module and sentence order (0 for no Source). The string
// itself is never written out (it holds host paths) and never looked into: which group is
// kore.k's is not decided here (README.md, "The origin gap").
//
// Applied. An axiom applies a symbol or alias when an `App` node of its pattern names it (or a
// `LeftAssoc` or `RightAssoc` node's `symbol` does), and a sort when a `SortApp` node of its
// pattern names it (its sorts and its subpatterns' sorts). Every other tag of the binding's
// pattern JSON names no symbol or sort (`kore::json`'s pattern and sort fields). This
// walk over the axiom's pattern JSON, joined to the declarations by the exact `name` field, is
// the one place this script traverses the binding's JSON. An axiom's attributes are not walked
// for this; they give the attribute keys (the `name` of each attribute's `App` node).
//
// Shared. It runs only as the entry script (import.meta.main, or argv[1] where that is absent);
// imported, it runs nothing and exports what other generators share (n1/n1.ts): the binding
// loader, the TOML reader, sha256, the cache-root resolution of an entry (cacheEntryDir), the
// reader of native/kompiled.toml's current kore-k row and its checked definition (readDefinition),
// and the JSON comparison and layout of the --check mode.
import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { createRequire } from 'node:module'
import { existsSync, readFileSync, realpathSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { definitionPath } from '../../tools/excerpt.ts'

const HERE = dirname(fileURLToPath(import.meta.url))
const NATIVE = dirname(HERE)
const CHECKOUT = join(NATIVE, '..', '..', '..', '..')
const OUT = join(HERE, 'N3.json')
const ROW = 'kore-k'
const SOURCE = "org'Stop'kframework'Stop'attributes'Stop'Source"

export type Json = null | boolean | number | string | Json[] | { [key: string]: Json }
export type Obj = { [key: string]: Json }

type NativeDefinition = {
  moduleNames(): string[]
  sentences(filter?: string | null): string
  toJson(pretty?: boolean | null): string
}
type Native = {
  parseKoreDefinitionNative(source: string): NativeDefinition
  koreSentenceAttributeStringNative(sentence: string, key: string): string | null
  printKoreSentenceNative(sentence: string, options?: { dropAttributes?: string[]; compact?: boolean; renumberGenerated?: boolean }): string
}
const N3_FUNCTIONS = ['parseKoreDefinitionNative', 'koreSentenceAttributeStringNative', 'printKoreSentenceNative']

/** The binding's native functions, refused unless each of `functions` is one. */
export function loadBinding<T>(functions: readonly string[]): T {
  const dir = process.env.K_RUST_NAPI ?? join(CHECKOUT, 'crates', 'k-rust-napi')
  const index = join(dir, 'native.js')
  if (!existsSync(index)) throw new Error(`no binding at ${index} (set K_RUST_NAPI to a built crates/k-rust-napi)`)
  const b = createRequire(import.meta.url)(index) as Record<string, unknown>
  for (const name of functions) {
    if (typeof b[name] !== 'function') throw new Error(`the binding at ${dir} lacks ${name}`)
  }
  return b as T
}

type Row = { id: string; key: string; exit: number; definition_kore_sha256: string }

// kompiled.toml is plumbing data (no KORE): Bun's TOML reader, else Python's tomllib as tools/expect.ts reads TOML.
type Table = { pin: string; current?: unknown; entry: Row[] }
export function readToml<T = Table>(file: string): T {
  const bun = (globalThis as { Bun?: { TOML: { parse(text: string): unknown } } }).Bun
  if (bun) return bun.TOML.parse(readFileSync(file, 'utf8')) as T
  const script = 'import json, sys, tomllib\nwith open(sys.argv[1], "rb") as f:\n    json.dump(tomllib.load(f), sys.stdout)\n'
  return JSON.parse(execFileSync('python3', ['-I', '-c', script, file], { encoding: 'utf8', maxBuffer: 1 << 28 })) as T
}

export const sha256 = (data: string | Buffer) => createHash('sha256').update(data).digest('hex')

/** <root>/<pin>/<key>, the cache directory of a build, <root> resolved as tools/excerpt.ts resolves it. */
export function cacheEntryDir(pin: string, key: string): string {
  return dirname(definitionPath({ pin, rows: new Map() }, { key } as never))
}

/** native/kompiled.toml's current kore-k row and its definition, refused unless the sha256 is the row's. */
export function readDefinition(): { pin: string; row: Row; text: string } {
  const doc = readToml(join(NATIVE, 'kompiled.toml'))
  if (typeof doc.current !== 'string') throw new Error('native/kompiled.toml: no top-level current key')
  const rows = doc.entry.filter(r => r.id === ROW && r.key === doc.current)
  if (rows.length !== 1) throw new Error(`native/kompiled.toml: ${rows.length} rows with id ${ROW} and the current key ${doc.current}, not 1`)
  const row = rows[0]
  if (row.exit !== 0) throw new Error(`native/kompiled.toml row ${ROW}: exit ${row.exit}, no definition`)
  // excerpt.ts's path is <root>/<pin>/<key>/definition.kore; a native row keeps it under kompiled/.
  const path = join(cacheEntryDir(doc.pin, row.key), 'kompiled', 'definition.kore')
  if (!existsSync(path)) throw new Error(`native/kompiled.toml row ${ROW}: no cache entry ${path}`)
  const bytes = readFileSync(path)
  const got = sha256(bytes)
  if (got !== row.definition_kore_sha256) {
    throw new Error(`refused: ${path} has sha256 ${got}, not the row's definition_kore_sha256 ${row.definition_kore_sha256}`)
  }
  return { pin: doc.pin, row, text: bytes.toString('utf8') }
}

export const isObj = (v: Json | undefined): v is Obj => typeof v === 'object' && v !== null && !Array.isArray(v)

/** The value of member `member` of every node tagged one of `tags` in a JSON tree. */
function namesTagged(node: Json, tags: string[], member: string, into: Set<string>): void {
  if (Array.isArray(node)) {
    for (const child of node) namesTagged(child, tags, member, into)
  } else if (isObj(node)) {
    const value = node[member]
    if (typeof node.tag === 'string' && tags.includes(node.tag) && typeof value === 'string') into.add(value)
    for (const key of Object.keys(node)) namesTagged(node[key], tags, member, into)
  }
}

/** The KORE names of a list of attribute patterns (each an `App` node). */
function attributeKeys(attributes: Json | undefined): string[] {
  if (!Array.isArray(attributes)) throw new Error('an attributes member is not an array')
  return attributes.map(a => {
    if (!isObj(a) || a.tag !== 'App' || typeof a.name !== 'string') throw new Error('an attribute is not an application')
    return a.name
  })
}

type Located = { module: string; index: number; sentence: Obj; hook?: string }

type Use = { [group: string]: number }
const bump = (u: Use, g: number) => { u[String(g)] = (u[String(g)] ?? 0) + 1 }
const count = <K extends string>(m: Record<string, number>, k: K) => { m[k] = (m[k] ?? 0) + 1 }

function generate(b: Native): Obj {
  const { pin, row, text } = readDefinition()
  const definition = b.parseKoreDefinitionNative(text)
  const modules = definition.moduleNames()
  const located = JSON.parse(definition.sentences(null)) as Located[]

  // Origin groups, by the exact Source string as an opaque key.
  const groupOf = new Map<string | null, number>([[null, 0]])
  const groups: { group: number; byKind: Record<string, number>; byModule: Record<string, number> }[] = [
    { group: 0, byKind: {}, byModule: {} },
  ]
  const sentenceGroup: number[] = []
  for (const s of located) {
    const source = b.koreSentenceAttributeStringNative(JSON.stringify(s.sentence), SOURCE)
    let g = groupOf.get(source)
    if (g === undefined) {
      g = groups.length
      groupOf.set(source, g)
      groups.push({ group: g, byKind: {}, byModule: {} })
    }
    sentenceGroup.push(g)
    count(groups[g].byKind, String(s.sentence.tag))
    count(groups[g].byModule, s.module)
  }

  // What each group's axioms apply.
  const appliedNames = new Map<number, Set<string>>()
  const appliedSorts = new Map<number, Set<string>>()
  located.forEach((s, i) => {
    if (s.sentence.tag !== 'Axiom' && s.sentence.tag !== 'Claim') return
    const g = sentenceGroup[i]
    if (!appliedNames.has(g)) { appliedNames.set(g, new Set()); appliedSorts.set(g, new Set()) }
    namesTagged(s.sentence.pattern, ['App'], 'name', appliedNames.get(g)!)
    namesTagged(s.sentence.pattern, ['LeftAssoc', 'RightAssoc'], 'symbol', appliedNames.get(g)!)
    namesTagged(s.sentence.pattern, ['SortApp'], 'name', appliedSorts.get(g)!)
  })
  const appliedBy = (name: string, table: Map<number, Set<string>>) =>
    [...table.keys()].sort((x, y) => x - y).filter(g => table.get(g)!.has(name))

  // The declarations, with each one printed by the binding without its attributes.
  const printed = (s: Obj) =>
    b.printKoreSentenceNative(JSON.stringify(s), { dropAttributes: attributeKeys(s.attributes), compact: true })
  const sorts: Obj[] = []
  const symbols: Obj[] = []
  const aliases: Obj[] = []
  located.forEach((s, i) => {
    const tag = s.sentence.tag
    if (tag !== 'Sort' && tag !== 'Symbol' && tag !== 'Alias') return
    const name = s.sentence.name
    if (typeof name !== 'string') throw new Error(`a ${String(tag)} declaration has no name`)
    const record: Obj = { name, module: s.module, index: s.index, group: sentenceGroup[i], printed: printed(s.sentence) }
    if (tag !== 'Alias') record.hooked = s.sentence.hooked === true
    if (s.hook !== undefined) record.hook = s.hook
    const by = appliedBy(name, tag === 'Sort' ? appliedSorts : appliedNames)
    record.appliedBy = by
    ;(tag === 'Sort' ? sorts : tag === 'Symbol' ? symbols : aliases).push(record)
  })
  for (const [kind, list] of [['Sort', sorts], ['Symbol', symbols], ['Alias', aliases]] as const) {
    const seen = new Set<string>()
    for (const r of list) {
      if (seen.has(r.name as string)) throw new Error(`two ${kind} declarations named alike; N3 keys them by name`)
      seen.add(r.name as string)
    }
  }

  // Attribute keys, in first-appearance order (definition, modules, sentences): on each sentence
  // (by kind and group), on each module, on the definition.
  const document = JSON.parse(definition.toJson(false)) as Obj
  if (!isObj(document.definition)) throw new Error('the definition JSON has no definition member')
  const whole = document.definition
  const keys = new Map<string, { onKind: Record<string, number>; onGroup: Use; onModule: number; onDefinition: number }>()
  const keyRecord = (k: string) => {
    let r = keys.get(k)
    if (!r) { r = { onKind: {}, onGroup: {}, onModule: 0, onDefinition: 0 }; keys.set(k, r) }
    return r
  }
  for (const k of attributeKeys(whole.attributes)) keyRecord(k).onDefinition++
  if (!Array.isArray(whole.modules)) throw new Error('the definition JSON has no modules array')
  for (const m of whole.modules) {
    if (!isObj(m)) throw new Error('a module is not an object')
    for (const k of attributeKeys(m.attributes)) keyRecord(k).onModule++
  }
  located.forEach((s, i) => {
    for (const k of new Set(attributeKeys(s.sentence.attributes))) {
      const r = keyRecord(k)
      count(r.onKind, String(s.sentence.tag))
      bump(r.onGroup, sentenceGroup[i])
    }
  })
  const attributeKeyList: Obj[] = [...keys.entries()]
    .map(([key, r]) => {
      const axiomGroups = located
        .map((s, i) => ({ s, g: sentenceGroup[i] }))
        .filter(({ s }) => s.sentence.tag === 'Axiom' && attributeKeys(s.sentence.attributes).includes(key))
      const onAxiomGroup: Use = {}
      for (const { g } of axiomGroups) bump(onAxiomGroup, g)
      return { key, onKind: r.onKind, onGroup: r.onGroup, onAxiomGroup, onModule: r.onModule, onDefinition: r.onDefinition }
    })

  // Hooks, in first-appearance order: each distinct hook string the binding reports, with the sorts
  // and symbols carrying it.
  const hooks = new Map<string, { sorts: string[]; symbols: string[] }>()
  for (const r of [...sorts, ...symbols]) {
    if (typeof r.hook !== 'string') continue
    const h = hooks.get(r.hook) ?? { sorts: [], symbols: [] }
    ;(sorts.includes(r) ? h.sorts : h.symbols).push(r.name as string)
    hooks.set(r.hook, h)
  }
  const hookList: Obj[] = [...hooks.entries()]
    .map(([hook, h]) => {
      const groupsApplying = new Set<number>()
      for (const n of h.symbols) for (const g of appliedBy(n, appliedNames)) groupsApplying.add(g)
      for (const n of h.sorts) for (const g of appliedBy(n, appliedSorts)) groupsApplying.add(g)
      return { hook, sorts: h.sorts, symbols: h.symbols, appliedBy: [...groupsApplying].sort((x, y) => x - y) }
    })

  // Counts.
  const byModuleKind: Record<string, Record<string, number>> = {}
  for (const m of modules) byModuleKind[m] = {}
  for (const s of located) count(byModuleKind[s.module], String(s.sentence.tag))
  const byKind: Record<string, number> = {}
  for (const s of located) count(byKind, String(s.sentence.tag))
  const appliedCount = (list: Obj[], g: number) => list.filter(r => (r.appliedBy as number[]).includes(g)).length
  const perGroupApplied = groups.map(gr => ({
    group: gr.group,
    sorts: appliedCount(sorts, gr.group),
    symbols: appliedCount(symbols, gr.group),
    aliases: appliedCount(aliases, gr.group),
    hooks: hookList.filter(h => (h.appliedBy as number[]).includes(gr.group)).length,
    hookedSymbols: symbols.filter(r => r.hook !== undefined && (r.appliedBy as number[]).includes(gr.group)).length,
    hookedSorts: sorts.filter(r => r.hook !== undefined && (r.appliedBy as number[]).includes(gr.group)).length,
  }))

  return {
    n3: 'the sorts, symbols, aliases, attribute keys and hooks of native kore.k\'s compiled KORE (native/n3/README.md)',
    source: { row: ROW, selected: 'current', pin, key: row.key, definition_kore_sha256: row.definition_kore_sha256 },
    modules,
    counts: {
      sentences: byKind,
      byModule: byModuleKind,
      hooks: hookList.length,
      hookedSorts: sorts.filter(r => r.hook !== undefined).length,
      hookedSymbols: symbols.filter(r => r.hook !== undefined).length,
      attributeKeys: attributeKeyList.length,
      appliedByGroup: perGroupApplied,
    },
    groups: groups.map(g => ({ group: g.group, source: g.group === 0 ? 'none' : 'one Source string', byKind: g.byKind, byModule: g.byModule })),
    sorts,
    symbols,
    aliases,
    attributeKeys: attributeKeyList,
    hooks: hookList,
  }
}

/** The first path where two JSON values differ, or null when they are equal. */
export function firstDifference(a: Json, b: Json, path = '$'): string | null {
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


/**
 * The layout of N3.json (and N1.json): the top-level members, each list of records one record per
 * line. An empty list is written as `[]` (no N3 member is empty).
 */
export function layout(doc: Obj): string {
  const members = Object.keys(doc).map(k => {
    const v = doc[k]
    const body = Array.isArray(v) && v.length > 0 && v.every(isObj)
      ? `[\n${v.map(r => '  ' + JSON.stringify(r)).join(',\n')}\n ]`
      : JSON.stringify(v, null, 1).split('\n').join('\n ')
    return ` ${JSON.stringify(k)}: ${body}`
  })
  return `{\n${members.join(',\n')}\n}\n`
}

/** Whether the module whose import.meta is `meta` is the entry script (Bun and Node set import.meta.main; argv[1] otherwise). */
export function isEntry(meta: ImportMeta): boolean {
  const main = (meta as ImportMeta & { main?: boolean }).main
  if (typeof main === 'boolean') return main
  const argv1 = process.argv[1]
  return argv1 !== undefined && existsSync(argv1) && realpathSync(argv1) === realpathSync(fileURLToPath(meta.url))
}

function main(): void {
  const args = process.argv.slice(2)
  if (args.length > 1 || (args.length === 1 && args[0] !== '--check')) {
    process.stderr.write('usage: n3.ts [--check]\n')
    process.exit(2)
  }
  const fresh = generate(loadBinding<Native>(N3_FUNCTIONS))
  if (args[0] === '--check') {
    if (!existsSync(OUT)) {
      process.stderr.write(`n3: no committed ${OUT}\n`)
      process.exit(1)
    }
    const committed = JSON.parse(readFileSync(OUT, 'utf8')) as Json
    const d = firstDifference(committed, fresh as Json)
    if (d) {
      process.stderr.write(`n3: N3.json differs from the regenerated list at ${d}; run n3.ts to regenerate\n`)
      process.exit(1)
    }
    process.stdout.write('n3: N3.json is current\n')
  } else {
    writeFileSync(OUT, layout(fresh))
    process.stdout.write(`n3: wrote ${OUT}\n`)
  }
}

if (isEntry(import.meta)) main()
