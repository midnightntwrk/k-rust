// N1, slices 1 and 2 (partial): the universe ledger's grammar, validity, attribute-key, hook and
// declaration rows (each hook row's family and dispatch from the binding's hookParts), the census
// of what each catalogue entry exercises, and the uncovered list (README.md beside this file), through the
// k-rust napi binding. No KORE or K text is parsed, printed, compared or rewritten here: the binding
// reads every text and decides every sentence equality, and this script selects, routes, counts
// and joins (by whole-value equality) fields of the binding's JSON answers.
//
//   bun n1/n1.ts           regenerate n1/N1.json, and the report n1/COLUMNS.json (the corpus columns)
//   bun n1/n1.ts --check   regenerate N1.json and compare with the committed one, reporting
//                          staleness (the first JSON path that differs) as information, exit 0;
//                          the corpus columns are neither computed nor checked. It exits nonzero
//                          only where n1 cannot run: a refused binding (2), an input it refuses
//                          (a cache entry, a row, a claim; an error, exit 1)
//
// It runs under Bun and under Node (erasable TypeScript only). The binding is the directory
// K_RUST_NAPI names (a crates/k-rust-napi whose native module is built), else this checkout's
// crates/k-rust-napi; only its native functions (native.js) are called. It never kompiles.
// N1.json's hook rows read krust's dispatch from the binding (hookPartsNative), so a binding built
// from other sources than this tree's writes another dispatch. n1 refuses to run on such a binding
// (bindingSource below), in both modes: the binding's build identity (buildIdentityNative,
// `<version>+src.<digest>`) carries the source digest it was built from, which covers every member
// crate's sources and the registry inputs (kcore/open-points.toml and the entry.toml files its rows
// name); the binding computes the same digest of this tree (sourceDigestOfNative, krust's own
// source_digest code), and n1 refuses where the two differ, naming both, or where either cannot be
// had (a binding built before KOREROOT, a tree whose digest cannot be verified). The digest covers
// neither Cargo.lock, the features, the toolchain nor test files.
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
//   - n1/ROWS.toml, the hand rows; the entry directories cases/* and texts/*, by file name, and
//     each entry.toml's claims (below);
//   - for the corpus columns only (README.md, "The corpus columns"; without --check): native/FLOW.toml's and
//     native/LEGACY-FLOW.toml's program patterns and expectation waivers, native/kink.lock's (and,
//     where it exists, native/kink-legacy.lock's) [compare] programs,
//     native/READINGS-BASELINE.toml, each entry.toml's rests_on and holds_under, [ruling.kore] end and [[reading]],
//     each control's and malformed program's end.toml and text, and each entry's evidence.json;
//     the reference legs' [compare] rows of native/kink.lock, and the kink-flow compare document the
//     environment variable N1_LEG_COMPARE names, if any (its structured fields only).
//
// Two ties (README.md, "Ties"). A row is ruled by an entry that names it: [rules].hook, .grammar,
// .validity, .attribute or .sort, or [ruling].hook, each a list of strings spelled as the row's key
// is (../SCHEMA.md, "What an entry rules"), joined by whole-value equality; ROWS.toml holds no tie.
// Only a ruled tie covers a row. A row is exercised by an entry whose own text holds
// the construct (a computed fact below); that moves no coverage, and checks the claims: a claim
// an entry with a text does not exercise is listed. For the ties, of entry.toml only those
// string lists are read: no prose, no K and no KORE field. The corpus columns read an end's key
// and its ids, `rests_on`, whether [[reading]] is present, and the full ids a control's
// `argument` holds (whole-string matches of `kk:<id>`, never a reading of the prose).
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
import { spawnSync } from 'node:child_process'
import { realpathSync, existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { cacheKey, definitionPath } from '../tools/excerpt.ts'
import {
  type Json, type Obj, firstDifference, isEntry, isObj, layout, loadBinding, readDefinition, readToml, sha256,
} from '../native/n3/n3.ts'

const HERE = dirname(fileURLToPath(import.meta.url))
const PACKAGE = dirname(HERE)
const OUT = join(HERE, 'N1.json')
const COLUMNS_OUT = join(HERE, 'COLUMNS.json')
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
export type Native = {
  parseKoreDefinitionNative(source: string): NativeDefinition
  koreSentenceAttributeStringNative(sentence: string, key: string): string | null
  koreSentencesEqualNative(left: string, right: string, dropAttributes?: string[] | null): boolean
  decodeKoreLabelNative(symbol: string): string
  hookPartsNative(hook: string): { namespace: string; name: string; dispatched: boolean } | null | undefined
  parseKoreNative(source: string, width?: number | null): { text: string; json: string }
  appliedSymbolsNative(patternJson: string): string[]
}
const N1_FUNCTIONS = ['parseKoreDefinitionNative', 'koreSentenceAttributeStringNative', 'koreSentencesEqualNative', 'decodeKoreLabelNative', 'hookPartsNative', 'parseKoreNative', 'appliedSymbolsNative']

/**
 * The symbols and aliases a binding JSON pattern applies, by the binding's applied_symbols
 * (`kore::query::applied_symbols`), the fact a symbol row (`s:`) is held by. A sentence's member is
 * a term, given to the binding as the term of a KORE JSON v1 document; a document (parseKoreNative's
 * answer) is given whole. Absent members are none.
 */
export const appliedBy = (b: Pick<Native, 'appliedSymbolsNative'>) => (pattern: Json | undefined): string[] =>
  pattern === undefined || pattern === null ? []
    : b.appliedSymbolsNative(JSON.stringify(isObj(pattern) && pattern.format === 'KORE' ? pattern : { format: 'KORE', version: 1, term: pattern }))

type Row = {
  id: string; dir?: string; key: string; command: string; files: string[]; file_sha256: string[]
  exit: number; definition_kore_sha256: string; text?: string; backend?: string
}
type Manifest = { pin: string; entry: Row[] }

/**
 * A cache entry's definition.kore, refused unless its sha256 is the row's. A row of exit 0 names its
 * definition (definition_kore_sha256), so its cache entry is an input: one absent on this host stops
 * the run, as an input n1 cannot read, and is never written as a class of the entry, which would
 * make N1.json depend on the host (a8, 2026-11-30). An entry with no definition by design is one
 * with no row (`no-row`, `declaration`, `kore-text`) or a row of another exit (`rejected`).
 */
function readCached(path: string, row: Row, where: string): string {
  if (row.exit !== 0) throw new Error(`${where} row ${row.id}: exit ${row.exit}, no definition`)
  if (!existsSync(path)) throw new Error(`${where} row ${row.id}: no cache entry ${path} on this host (an input n1 cannot read)`)
  const bytes = readFileSync(path)
  const got = sha256(bytes)
  if (got !== row.definition_kore_sha256) {
    throw new Error(`refused: ${path} has sha256 ${got}, not ${where} row ${row.id}'s definition_kore_sha256 ${row.definition_kore_sha256}`)
  }
  return bytes.toString('utf8')
}

export type Located = { module: string; index: number; sentence: Obj; hook?: string }
export type Parsed = { definition: NativeDefinition; modules: string[]; located: Located[]; json: Obj }

export function parse(b: Native, text: string): Parsed {
  const definition = b.parseKoreDefinitionNative(text)
  const json = JSON.parse(definition.toJson(false)) as Obj
  if (!isObj(json.definition)) throw new Error('the definition JSON has no definition member')
  return { definition, modules: definition.moduleNames(), located: JSON.parse(definition.sentences(null)) as Located[], json: json.definition }
}

/** The KORE names of a list of attribute patterns (each an `App` node). */
export function attributeKeys(attributes: Json | undefined): string[] {
  if (!Array.isArray(attributes)) throw new Error('an attributes member is not an array')
  return attributes.map(a => {
    if (!isObj(a) || a.tag !== 'App' || typeof a.name !== 'string') throw new Error('an attribute is not an application')
    return a.name
  })
}

/** The module and definition attribute keys of a definition JSON. */
export function outerKeys(def: Obj): string[] {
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
export function heads(node: Json, into: Set<string>): void {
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

export type Facts = {
  sentences: number
  kinds: Set<string>
  tags: Set<string>
  attributeTags: Set<string>
  attributeKeys: Set<string>
  hooksDeclared: Set<string>
  hooksApplied: Set<string>
  /** Every symbol or alias a sentence applies, by the binding's applied_symbols (`appliedBy`). */
  symbolsApplied: Set<string>
  /** The sorts the sentences declare, by KORE name. */
  sortsDeclared: Set<string>
  structure: Set<string>
  validity: string | null
}

/**
 * What a list of sentences exercises. `hookOf` maps a declared name to its hook, over the whole text;
 * `applied` gives the symbols a pattern applies (`appliedBy`).
 */
export function factsOf(sentences: Located[], hookOf: Map<string, string>, appliedIn: (pattern: Json | undefined) => string[]): Facts {
  const f: Facts = { sentences: sentences.length, kinds: new Set(), tags: new Set(), attributeTags: new Set(), attributeKeys: new Set(), hooksDeclared: new Set(), hooksApplied: new Set(), symbolsApplied: new Set(), sortsDeclared: new Set(), structure: new Set(), validity: null }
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
    for (const member of ['pattern', 'left', 'right']) for (const n of appliedIn(s.sentence[member])) f.symbolsApplied.add(n)
    if (s.sentence.tag === 'Sort' && typeof s.sentence.name === 'string') f.sortsDeclared.add(s.sentence.name)
  }
  if (f.attributeKeys.size > 0) f.structure.add('attributes')
  return f
}

export function hookTable(located: Located[]): Map<string, string> {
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

export type HandRow = {
  id: string; group: string; family: string; construct: string; locator: string; name?: string
  tags?: string[]; kinds?: string[]; structure?: string; conditions?: string[]; state?: string
}
export type HandRows = {
  row: HandRow[]
  manual: { locator: string; attributes: string[]; internal: string[] }
  world: { locator: string; hooks: string[] }
}

/** What an entry claims to rule: [rules]'s six lists, with [ruling].hook joined to `hook`. */
const CLAIM_FIELDS = ['hook', 'grammar', 'validity', 'attribute', 'sort', 'symbol'] as const
type ClaimField = typeof CLAIM_FIELDS[number]
type Claims = Record<ClaimField, Set<string>>

function stringList(v: Json | undefined, where: string): string[] {
  if (v === undefined) return []
  if (typeof v === 'string') return [v]
  if (Array.isArray(v) && v.every(x => typeof x === 'string')) return v as string[]
  throw new Error(`${where}: not a string or a list of strings`)
}

function claimsOf(dir: string): Claims {
  const claims = Object.fromEntries(CLAIM_FIELDS.map(f => [f, new Set<string>()])) as Claims
  const path = join(PACKAGE, dir, 'entry.toml')
  if (!existsSync(path)) return claims
  const t = readToml<Obj>(path)
  if (t.ruling !== undefined && isObj(t.ruling)) for (const h of stringList(t.ruling.hook, `${dir} [ruling].hook`)) claims.hook.add(h)
  if (t.rules !== undefined) {
    if (!isObj(t.rules)) throw new Error(`${dir}: [rules] is not a table`)
    for (const k of Object.keys(t.rules)) {
      if (k === UNDESCRIBED) continue
      if (!(CLAIM_FIELDS as readonly string[]).includes(k)) throw new Error(`${dir} [rules]: unknown key ${k}`)
      if (!Array.isArray(t.rules[k])) throw new Error(`${dir} [rules].${k}: not a list`)
      for (const n of stringList(t.rules[k], `${dir} [rules].${k}`)) claims[k as ClaimField].add(n)
    }
  }
  return claims
}

/**
 * [rules].undescribed: the hooks the entry rules to be described by no sentence of K's text (SCHEMA
 * 2.5). Not a construct kind: each name must also be one of the entry's hook claims.
 */
const UNDESCRIBED = 'undescribed'
function undescribedOf(dir: string): string[] {
  const path = join(PACKAGE, dir, 'entry.toml')
  if (!existsSync(path)) return []
  const t = readToml<Obj>(path)
  if (t.rules === undefined || !isObj(t.rules) || t.rules[UNDESCRIBED] === undefined) return []
  if (!Array.isArray(t.rules[UNDESCRIBED])) throw new Error(`${dir} [rules].${UNDESCRIBED}: not a list`)
  return stringList(t.rules[UNDESCRIBED], `${dir} [rules].${UNDESCRIBED}`)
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

/**
 * The two universe texts: universe.k by the haskell backend, and universe-concrete.k by the llvm
 * backend for the [concrete] modules the first leaves out (README.md, "The universe texts"), each
 * checked against its row of n1/kompiled.toml and read from N1's cache root.
 */
function universeBuilds(b: Pick<Native, 'parseKoreDefinitionNative'>): { n1Table: Manifest; universeRow: Row; universe: Parsed; concreteRow: Row; concrete: Parsed } {
  const n1Table = readToml<Manifest>(join(HERE, 'kompiled.toml'))
  const build = (id: string, file: string) => {
    const rows = n1Table.entry.filter(r => r.id === id)
    if (rows.length !== 1) throw new Error(`n1/kompiled.toml: ${rows.length} rows with id ${id}, not 1`)
    const row = rows[0]
    if (row.files.length !== 1 || row.files[0] !== file || sha256(readFileSync(join(HERE, file))) !== row.file_sha256[0] || cacheKey(row as never) !== row.key) {
      throw new Error(`n1/kompiled.toml row ${id}: n1/${file}, file_sha256 and key disagree`)
    }
    return { row, parsed: parse(b as Native, readCached(join(N1_ROOT, n1Table.pin, row.key, 'definition.kore'), row, 'n1/kompiled.toml')) }
  }
  const u = build('universe', 'universe.k')
  const c = build('universe-concrete', 'universe-concrete.k')
  return { n1Table, universeRow: u.row, universe: u.parsed, concreteRow: c.row, concrete: c.parsed }
}

/** ROWS.toml's [world] hooks (the class W), each refused unless it is one of the library's hook names. */
function worldHooks(hand: HandRows, hookNames: Set<string>): Set<string> {
  const world = new Set(hand.world.hooks)
  for (const h of world) if (!hookNames.has(h)) throw new Error(`ROWS.toml [world]: ${h} is no hook name of the universe compiles`)
  return world
}

/** The undescribed hooks: each marked by an entry that claims it, at a library hook name. */
function undescribedHooks(entries: Pick<Entry, 'id' | 'dir' | 'claims' | 'undescribed'>[], hookNames: Set<string>): { hook: string; entries: string[] }[] {
  const undescribedBy = new Map<string, string[]>()
  for (const e of entries) for (const h of e.undescribed) {
    if (!e.claims.hook.has(h)) throw new Error(`${e.dir} [rules].${UNDESCRIBED}: ${h} is none of the entry's hook claims`)
    if (!hookNames.has(h)) throw new Error(`${e.dir} [rules].${UNDESCRIBED}: ${h} is no hook row`)
    undescribedBy.set(h, [...(undescribedBy.get(h) ?? []), e.id])
  }
  return sorted(new Set(undescribedBy.keys())).map(h => ({ hook: h, entries: undescribedBy.get(h)! }))
}

/** The library's hook names: every hook either universe compile declares (a sentence's hook{}("H"), whole). */
function libraryHooks(universe: Parsed, concrete: Parsed): Set<string> {
  return new Set([universe, concrete].flatMap(p => p.located.flatMap(s => (s.hook === undefined ? [] : [s.hook]))))
}

/**
 * The library's hookless symbols: every symbol sentence either universe compile declares with no hook,
 * by KORE name, with the module and compile of its first declaration (the haskell compile's first). A
 * name either compile declares with a hook is a hook row's declaration, not one of these.
 */
function librarySymbols(universe: Parsed, concrete: Parsed): Map<string, { module: string; compile: string }> {
  const hooked = new Set([universe, concrete].flatMap(p => p.located.filter(s => s.hook !== undefined && typeof s.sentence.name === 'string').map(s => s.sentence.name as string)))
  const out = new Map<string, { module: string; compile: string }>()
  for (const [compile, p] of [['universe', universe], ['universe-concrete', concrete]] as const) {
    for (const s of p.located) {
      if (s.sentence.tag !== 'Symbol' || s.hook !== undefined || typeof s.sentence.name !== 'string') continue
      if (hooked.has(s.sentence.name) || out.has(s.sentence.name)) continue
      out.set(s.sentence.name, { module: s.module, compile })
    }
  }
  return out
}

/** The library's sorts: every sort either universe compile declares, by KORE name (N1.json's declaration rows). */
function librarySorts(universe: Parsed, concrete: Parsed): Set<string> {
  return new Set([universe, concrete].flatMap(p => p.located.filter(s => s.sentence.tag === 'Sort').map(s => String(s.sentence.name))))
}

/**
 * The library's sorts and hookless symbols (N1.json's `d:` and `s:` rows), from the universe compiles
 * (N1's cache root): the constructs of those groups corpusn.ts's census counts, so that a claim on
 * either maps a point (README.md, "N1: open points met"). It needs only parseKoreDefinitionNative.
 */
export function treeLibrary(b: Pick<Native, 'parseKoreDefinitionNative'>): { sorts: Set<string>; symbols: Set<string> } {
  const { universe, concrete } = universeBuilds(b)
  return { sorts: librarySorts(universe, concrete), symbols: new Set(librarySymbols(universe, concrete).keys()) }
}

/**
 * The three hook sets N1.json records, computed from this tree alone and never read from a committed
 * N1.json, so a check against them is right at every commit (a8, 2026-11-30): the library's hook
 * names (N1.json's hook rows), the world-dependent ones (its rows of class W) and the undescribed ones
 * (its hooksUndescribed). It reads the universe compiles (N1's cache root), ROWS.toml and the
 * entries' [rules] and [ruling].hook, with the same refusals as n1.ts; it needs only the binding's
 * parseKoreDefinitionNative, and none of krust's hook dispatch, so it applies no source guard.
 * native/tools/undescribed.ts holds kore.k's sets to these.
 */
export function treeHookSets(b: Pick<Native, 'parseKoreDefinitionNative'>): { library: string[]; world: string[]; undescribed: string[] } {
  const { universe, concrete } = universeBuilds(b)
  const library = libraryHooks(universe, concrete)
  const world = worldHooks(readToml<HandRows>(join(HERE, 'ROWS.toml')), library)
  const entries = (['cases', 'texts'] as const).flatMap(g => readdirSync(join(PACKAGE, g)).sort().map(id => {
    const dir = `${g}/${id}`
    return { id, dir, claims: claimsOf(dir), undescribed: undescribedOf(dir) }
  }))
  return { library: sorted(library), world: sorted(world), undescribed: undescribedHooks(entries, library).map(u => u.hook) }
}

type Entry = { id: string; kind: 'case' | 'text'; dir: string; cls: string; facts: Facts | null; claims: Claims; undescribed: string[]; residueSources?: number; note?: string }

const sorted = (s: Iterable<string>) => [...s].sort()

function generate(b: Native, withColumns: boolean): { n1: Obj; columns: Obj | null } {
  const applied = appliedBy(b)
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
  const { n1Table, universeRow, universe, concreteRow, concrete } = universeBuilds(b)
  const empty = parse(b, cached(emptyRow))

  // native kore.k (N3's text): the current kore-k row, read and checked by n3.ts.
  const koreKRead = readDefinition()
  const koreKRow = koreKRead.row
  const koreK = parse(b, koreKRead.text)

  // The builtin Source keys and the empty module's main-module sentences, by kind and name.
  const source = (s: Obj) => b.koreSentenceAttributeStringNative(JSON.stringify(s), SOURCE)
  const builtinSources = new Set<string>()
  for (const p of [empty, universe, concrete]) for (const s of p.located) {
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
  type Seen = { universe: number; universeConcrete: number; koreK: number; entryTexts: number; koreTexts: number }
  const seen = new Map<string, Seen>()
  const seenRecord = (k: string) => {
    let r = seen.get(k)
    if (!r) { r = { universe: 0, universeConcrete: 0, koreK: 0, entryTexts: 0, koreTexts: 0 }; seen.set(k, r) }
    return r
  }
  for (const [k, n] of keyCounts(universe)) seenRecord(k).universe = n
  for (const [k, n] of keyCounts(concrete)) seenRecord(k).universeConcrete = n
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
      const e: Entry = { id, kind, dir, cls: '', facts: null, claims: claimsOf(dir), undescribed: undescribedOf(dir) }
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
        const f = factsOf(p.located, hookTable(p.located), applied)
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
        const p = parse(b, cached(row))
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
        // A hook is applied by the entry's text only where a sentence the text wrote applies it (one
        // with a source). kompile writes sentences with none in the main module: the functional axiom
        // of every total hooked symbol the text imports, and the configuration's initialisation, whose
        // map lookup and its simplification apply MAP hooks. Those apply what the text imports, not
        // what it writes. They still count for every other fact (their attributes and patterns).
        const hookOf = hookTable(p.located)
        e.facts = factsOf(residue, hookOf, applied)
        // Likewise a symbol (a library symbol's row, `s:`): kompile's sentences with no source apply
        // what the text imports.
        const written = factsOf(residue.filter(s => source(s.sentence) !== null), hookOf, applied)
        e.facts.hooksApplied = written.hooksApplied
        e.facts.symbolsApplied = written.symbolsApplied
        // The definition's own attributes (topCellInitializer and the like), which kompile writes for the
        // text, are keys of its text, as a kore-text entry's outer keys are.
        for (const k of outerKeys(p.json)) e.facts.attributeKeys.add(k)
      }
    }
  }

  if (rowByDir.size > 0) throw new Error(`kompiled.toml rows of no entry directory: ${[...rowByDir.keys()].join(', ')}`)

  // The rows: hand rows, then one attribute-key row per key seen anywhere.
  const hand = readToml<HandRows>(join(HERE, 'ROWS.toml'))
  const handIds = new Set<string>()
  // A row's keys (ROWS.toml's header). A row holds no tie: an entry's [rules] is the only one.
  const ROW_KEYS = new Set(['id', 'group', 'family', 'construct', 'locator', 'name', 'tags', 'kinds', 'structure', 'conditions', 'state'])
  for (const r of hand.row) {
    if (handIds.has(r.id)) throw new Error(`ROWS.toml: two rows ${r.id}`)
    handIds.add(r.id)
    for (const k of Object.keys(r)) if (!ROW_KEYS.has(k)) throw new Error(`ROWS.toml row ${r.id}: unknown key ${k}`)
  }
  // A grammar or validity row's name, unique within its group, is the value [rules].grammar or
  // [rules].validity names it by.
  const rowNames = { grammar: new Map<string, string>(), validity: new Map<string, string>() }
  for (const r of hand.row) {
    if (r.group !== 'grammar' && r.group !== 'validity') throw new Error(`ROWS.toml row ${r.id}: group ${r.group}`)
    const names = rowNames[r.group]
    if (r.name === undefined) throw new Error(`ROWS.toml ${r.group} row ${r.id}: no name`)
    if (names.has(r.name)) throw new Error(`ROWS.toml: two ${r.group} rows named ${r.name}`)
    names.set(r.name, r.id)
  }
  // Exercised: the entry's own text holds the construct. Ruled: the entry names it.
  const exercisedOf = (r: HandRow, e: Entry): boolean => {
    const f = e.facts
    if (!f) return false
    return (r.tags?.some(t => f.tags.has(t)) ?? false) || (r.kinds?.some(k => f.kinds.has(k)) ?? false)
      || (r.structure !== undefined && f.structure.has(r.structure))
      || (r.conditions !== undefined && f.validity !== null && r.conditions.includes(f.validity))
  }
  const ruledOf = (r: HandRow, e: Entry): string | null =>
    r.name !== undefined && e.claims[r.group as 'grammar' | 'validity'].has(r.name) ? 'claim' : null
  const decode = (k: string) => {
    try { return b.decodeKoreLabelNative(k) } catch { return null }
  }

  // A row's `entries` are the entries that rule it (`byTie` counts them by kind of tie), and
  // its `exercisedBy` the entries whose own text holds it. Only `entries` covers the row.
  type Ledger = { id: string; group: string; family: string; construct: string; locator: string; entries: string[]; byTie: Record<string, number>; exercisedBy: string[]; detail?: Obj; cases: number; texts: number; state: string; done: Obj }
  const ledger: Ledger[] = []
  const ruledRows = new Map<string, string[]>(entries.map(e => [e.id, []]))
  const exercisedRows = new Map<string, string[]>(entries.map(e => [e.id, []]))
  const finish = (r: Omit<Ledger, 'cases' | 'texts' | 'state' | 'done'>, handState: string | undefined): Ledger => {
    const tied = entries.filter(e => r.entries.includes(e.id))
    const cases = tied.filter(e => e.kind === 'case').length
    const texts = tied.length - cases
    for (const e of tied) ruledRows.get(e.id)!.push(r.id)
    for (const id of r.exercisedBy) exercisedRows.get(id)!.push(r.id)
    const state = handState !== undefined && tied.length > 0 ? handState : 'open'
    return {
      ...r, cases, texts, state,
      // The other columns are joined below, once the programs are read ("The corpus columns").
      done: {
        ruled: tied.length > 0 ? `ruled by ${tied.length} entries (${cases} cases, ${texts} texts)` : 'no entry',
      },
    }
  }
  /** The ruled ties of a row: each entry with a tie, counted by its kind. */
  const ruledTies = (tie: (e: Entry) => string | null) => {
    const byTie: Record<string, number> = {}
    const ids: string[] = []
    for (const e of entries) {
      const t = tie(e)
      if (t === null) continue
      ids.push(e.id)
      byTie[t] = (byTie[t] ?? 0) + 1
    }
    return { ids, byTie }
  }
  for (const r of hand.row) {
    const { ids, byTie } = ruledTies(e => ruledOf(r, e))
    const exercisedBy = entries.filter(e => exercisedOf(r, e)).map(e => e.id)
    ledger.push(finish({ id: r.id, group: r.group, family: r.family, construct: r.construct, locator: r.locator, entries: ids, byTie, exercisedBy }, r.state))
  }
  const attributeRows: Obj[] = []
  for (const key of sorted(seen.keys())) {
    const { ids, byTie } = ruledTies(e => (e.claims.attribute.has(key) ? 'claim' : null))
    const exercisedBy = entries.filter(e => e.facts?.attributeKeys.has(key)).map(e => e.id)
    const name = decode(key)
    const l = finish({ id: `a:${key}`, group: 'attribute-key', family: 'attribute', construct: name ?? key, locator: 'compiled texts', entries: ids, byTie, exercisedBy }, undefined)
    ledger.push(l)
    attributeRows.push({ key, decoded: name, seenIn: seen.get(key)! as unknown as Json, entries: ids.length, exercisedBy: exercisedBy.length })
  }

  // Hook rows: one per hook name the universe's compile declares (a sort's or symbol's hook{}("H"),
  // whole), with its declarations and whether each carries `total` (an attribute key whose
  // decoding is "total"). An entry rules it by naming it ([rules].hook or [ruling].hook) and
  // exercises it by the census's hook facts (a hook its own sentences declare or apply).
  // A hook name of the concrete compile that the haskell one also declares keeps the haskell one's
  // declarations; a name only the concrete compile declares takes its declarations from it.
  const isTotal = (s: Obj) => attributeKeys(s.attributes).some(k => decode(k) === 'total')
  const declarationsOf = new Map<string, Obj[]>()
  const hookCompile = new Map<string, string>()
  for (const [compile, p] of [['universe', universe], ['universe-concrete', concrete]] as const) {
    const own = new Map<string, Obj[]>()
    for (const s of p.located) {
      if (s.hook === undefined) continue
      const d: Obj = { kind: String(s.sentence.tag), name: String(s.sentence.name), total: isTotal(s.sentence) }
      own.set(s.hook, [...(own.get(s.hook) ?? []), d])
    }
    for (const [h, ds] of own) if (!declarationsOf.has(h)) { declarationsOf.set(h, ds); hookCompile.set(h, compile) }
  }
  const compileLocator = (c: string) => (c === 'universe' ? 'the universe compile' : 'the concrete universe compile')
  const hookNames = sorted(declarationsOf.keys())
  const world = worldHooks(hand, libraryHooks(universe, concrete))
  const hookExercised = (h: string, e: Entry) => e.facts !== null && (e.facts.hooksDeclared.has(h) || e.facts.hooksApplied.has(h))
  const parts = hookParts(b, hookNames)
  for (const h of hookNames) {
    const { ids, byTie } = ruledTies(e => (e.claims.hook.has(h) ? 'claim' : null))
    const p = parts.get(h)!
    ledger.push(finish({
      id: `h:${h}`, group: 'hook', family: p.family, construct: h, locator: compileLocator(hookCompile.get(h)!), entries: ids, byTie,
      exercisedBy: entries.filter(e => hookExercised(h, e)).map(e => e.id),
      detail: { dispatched: p.dispatched, class: world.has(h) ? 'W' : 'P', declarations: declarationsOf.get(h)! },
    }, undefined))
  }

  // Declaration rows: one per sort either universe compile declares, with its sort hook if any. A
  // sort both declare is one row; its hook is the one either gives (the concrete compile gives
  // StringBuffer its hook, the haskell one declares it hookless through STRING-BUFFER-IN-K), and two
  // different hooks are refused. An entry rules it by naming the sort ([rules].sort, its KORE name)
  // or by ruling its sort hook, and exercises it as it exercises the sort hook.
  type SortDeclaration = { name: string; hook?: string; module: string; compile: string }
  const sortDeclarations: SortDeclaration[] = []
  for (const [compile, p] of [['universe', universe], ['universe-concrete', concrete]] as const) {
    for (const s of p.located.filter(s => s.sentence.tag === 'Sort')) {
      const name = String(s.sentence.name)
      const prior = sortDeclarations.find(d => d.name === name)
      if (prior === undefined) { sortDeclarations.push({ name, hook: s.hook, module: s.module, compile }); continue }
      if (s.hook === undefined || s.hook === prior.hook) continue
      if (prior.hook !== undefined) throw new Error(`sort ${name}: hook ${prior.hook} in ${prior.compile}, ${s.hook} in ${compile}`)
      Object.assign(prior, { hook: s.hook, module: s.module, compile })
    }
  }
  const sortNames = new Set(sortDeclarations.map(s => s.name))
  for (const s of sortDeclarations) {
    const { name, hook } = s
    const { ids, byTie } = ruledTies(e => (e.claims.sort.has(name) ? 'claim' : hook !== undefined && e.claims.hook.has(hook) ? 'hook' : null))
    ledger.push(finish({
      id: `d:${name}`, group: 'declaration', family: 'sort', construct: name, locator: `${compileLocator(s.compile)}, module ${s.module}`, entries: ids, byTie,
      exercisedBy: hook === undefined ? [] : entries.filter(e => hookExercised(hook, e)).map(e => e.id),
      detail: { hook: hook ?? null },
    }, undefined))
  }
  // Symbol rows: one per hookless symbol either universe compile declares (`librarySymbols`), by KORE
  // name. An entry rules it by naming it ([rules].symbol) and exercises it where its own sentences
  // apply it (the binding's applied_symbols; for a kompiled entry, the sentences the text wrote, as for
  // a hook). The census of the reference outputs counts the same fact (corpusn.ts).
  const symbolDeclarations = librarySymbols(universe, concrete)
  for (const name of sorted(symbolDeclarations.keys())) {
    const d = symbolDeclarations.get(name)!
    const { ids, byTie } = ruledTies(e => (e.claims.symbol.has(name) ? 'claim' : null))
    ledger.push(finish({
      id: `s:${name}`, group: 'symbol', family: 'symbol', construct: name, locator: `${compileLocator(d.compile)}, module ${d.module}`, entries: ids, byTie,
      exercisedBy: entries.filter(e => e.facts?.symbolsApplied.has(name) ?? false).map(e => e.id),
      detail: { decoded: decode(name) },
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
      rec.librarySymbolsApplied = sorted([...e.facts.symbolsApplied].filter(n => symbolDeclarations.has(n)))
      if (e.cls === 'kore-text') { rec.structure = sorted(e.facts.structure); rec.validity = e.facts.validity }
    }
    const claims = Object.fromEntries(CLAIM_FIELDS.filter(f => e.claims[f].size > 0).map(f => [f, sorted(e.claims[f])]))
    if (Object.keys(claims).length > 0) rec.claims = claims
    rec.rules = ruledRows.get(e.id)!
    rec.exercises = exercisedRows.get(e.id)!
    return rec
  })

  const hooksUndescribed = undescribedHooks(entries, new Set(hookNames))

  // The claims: each claimed name's row, or none (listed), and whether the entry exercises it.
  const rowOfClaim = (f: ClaimField, n: string): string | null => {
    if (f === 'hook') return declarationsOf.has(n) ? `h:${n}` : null
    if (f === 'grammar' || f === 'validity') return rowNames[f].get(n) ?? null
    if (f === 'attribute') return seen.has(n) ? `a:${n}` : null
    if (f === 'symbol') return symbolDeclarations.has(n) ? `s:${n}` : null
    return sortNames.has(n) ? `d:${n}` : null
  }
  const ledgerRow = new Map(ledger.map(r => [r.id, r]))
  // Rows no computed fact can exercise: a hand row with no tags, kinds, structure or conditions (the
  // escapes and comments: the binding gives a literal's decoded value and drops comments), and a
  // sort with no sort hook. A claim of one is not checked.
  const uncomputed = new Set([
    ...hand.row.filter(r => r.tags === undefined && r.kinds === undefined && r.structure === undefined && r.conditions === undefined).map(r => r.id),
    ...sortDeclarations.filter(s => s.hook === undefined).map(s => `d:${s.name}`),
  ])
  const claimsWithNoRow: Obj[] = []
  const claimsNotExercised: Obj[] = []
  for (const e of entries) for (const f of CLAIM_FIELDS) for (const n of sorted(e.claims[f])) {
    const id = rowOfClaim(f, n)
    if (id === null) { claimsWithNoRow.push({ entry: e.id, field: f, name: n }); continue }
    // An entry with no text of its own (a declaration entry, a rejected text) exercises nothing.
    if (e.facts !== null && !uncomputed.has(id) && !ledgerRow.get(id)!.exercisedBy.includes(e.id)) claimsNotExercised.push({ entry: e.id, field: f, name: n, row: id })
  }

  // The corpus columns are computed only for the report (n1.ts without --check), into
  // n1/COLUMNS.json, which no gate checks (a8, 2026-11-29): they measure the corpus as it stands.
  const corpusColumns = (): Obj => {
    // The corpus columns (README.md, "The corpus columns"): per row, its cases, kore.k's answer on
    // them, its entries' mutants and the reference implementations' recorded answers, joined from
    // committed outputs by whole-value equality. No KORE or K is read here but through the binding
    // (a program's text, for what it exercises); an answer is classified by the key of its end
    // (end.toml, [ruling.kore].end), never by its K text.
    //
    // The programs: kink's program list (native/FLOW.toml), the strict document of each.
    //   - texts/<id>/kore-k.toml and cases/<id>/kore-k.toml: the entry's own; it cites the entry,
    //     and a case also each id of its `rests_on` and `holds_under`; its text is the entry's (its census facts).
    //   - malformed/<n>/kore-k.toml: it cites the full ids its end.toml's end names; its text is <n>.kore.
    //   - native/controls/<c>/kore-k.toml: it cites each entry whose full id `kk:<id>` its end.toml's
    //     `argument` holds as a whole id (the next character none of an id's), and the ids its strict
    //     end names; its text is <c>.kore.
    // A row's cases: the programs that cite an entry ruling the row and whose text holds the row's
    // construct by the census's facts. A row no computed fact can exercise (`uncomputed`) takes the
    // programs by citation alone, and its column says so.
    type EntryToml = { rests_on?: Json; holds_under?: Json; ruling?: { kore?: { end?: Json; default_end?: Json } }; reading?: Json[] }
    type EndForm = { key: string; decided: boolean; ids: string[] }
    // A control's validity by the decision, from its end.toml's end keys only: invalid where the end
    // under the decision is refused, valid where it is an end of a definition that holds (finals,
    // nomodel), undecided where the end turns on an open point the registry does not answer, or where
    // kore.k's ticket (unsupported) stands in for it.
    type Validity = 'valid' | 'invalid' | 'undecided'
    type Program = { path: string; cites: Set<string>; facts: Facts | null; end: EndForm; entry?: Entry; validity?: Validity }
    const keyOf = (b: Obj): string | undefined => END_KEYS.find(k => b[k] !== undefined)
    const validityOf = (blocks: Obj[], defaultEnd: Json | undefined): Validity => {
      const strict = blocks.find(x => x.readings === undefined) ?? blocks[0]
      const decided = isObj(defaultEnd) && defaultEnd.defaults !== undefined ? keyOf(defaultEnd)
        : strict?.defaults !== undefined ? keyOf(strict) : undefined
      // unwritable and undetermined are ends of a definition that holds (a stated value, models that
      // disagree on the finals), as finals and nomodel are.
      const of = (k: string | undefined): Validity | null => k === 'refused' ? 'invalid'
        : k === 'finals' || k === 'nomodel' || k === 'unwritable' || k === 'undetermined' ? 'valid' : null
      if (decided !== undefined) return of(decided) ?? 'undecided'
      const keys = new Set(blocks.map(keyOf).filter((k): k is string => k !== undefined && k !== 'open'))
      if (keys.size === 0 || keys.has('unsupported')) return 'undecided'
      if (keys.has('refused')) return keys.size === 1 ? 'invalid' : 'undecided'
      return 'valid'
    }
    const entryById = new Map(entries.map(e => [e.id, e]))
    const entryToml = new Map(entries.map(e => [e.id, readToml<EntryToml>(join(PACKAGE, e.dir, 'entry.toml'))]))
    // The end keys of ../SCHEMA.md 2.3 and native/tools/expect.ts (exactly one per end): `unwritable`
    // (a settled value the text's signature cannot write, `unwritable = { sort, entry }`) and
    // `undetermined` (the text's models disagree on the finals, `undetermined = { entry }`,
    // kk:t423-unstated-fact-conditional-end (7)) are terminal ends by design, decided, never tickets.
    const END_KEYS = ['finals', 'nomodel', 'refused', 'open', 'unsupported', 'unwritable', 'undetermined']
    /** An end's one key, whether a decision stands in it, and the full ids it names. */
    const endForm = (end: Json | undefined, decided: boolean, where: string): EndForm => {
      if (!isObj(end)) throw new Error(`${where}: no end table`)
      const keys = Object.keys(end).filter(k => END_KEYS.includes(k))
      if (keys.length !== 1) throw new Error(`${where}: end keys ${keys.join(', ') || 'none'}`)
      const key = keys[0]
      // An unwritable or undetermined end names its entry as `kk:<id>`, or `kk:<id> (N)` where one
      // part states it (SCHEMA.md 2.3): the id is the text before the first space.
      const entryOf = (v: Json): string[] => {
        if (!isObj(v) || typeof v.entry !== 'string') throw new Error(`${where} ${key}: no entry string`)
        return [v.entry.split(' ')[0]]
      }
      const ids = key === 'nomodel' || key === 'refused' || key === 'open' ? stringList(end[key], `${where} ${key}`)
        : key === 'unwritable' || key === 'undetermined' ? entryOf(end[key]) : []
      return { key, decided, ids: ids.filter(i => i.startsWith('kk:')).map(i => i.slice(3)) }
    }
    const textProgram = (e: Entry, path: string, more: string[]): Program => {
      const kore = entryToml.get(e.id)!.ruling?.kore ?? {}
      return { path, cites: new Set([e.id, ...more]), facts: e.facts, end: endForm(kore.end, kore.default_end !== undefined, path), entry: e }
    }
    // A control's start (start.kore, a pattern of its text) is part of the program: a hook its start
    // applies is applied by the program, as one its axioms apply. Only applied hooks are read from it.
    const handFacts = (file: string, start?: string): Facts | null => {
      let p: Parsed
      try { p = parse(b, readFileSync(file, 'utf8')) } catch { return null }
      const hookOf = hookTable(p.located)
      const f = factsOf(p.located, hookOf, applied)
      if (start !== undefined && existsSync(start)) {
        const startHeads = new Set<string>()
        let startJson: Json
        try { startJson = JSON.parse(b.parseKoreNative(readFileSync(start, 'utf8')).json) as Json; heads(startJson, startHeads) } catch { return null }
        for (const n of startHeads) { const h = hookOf.get(n); if (h !== undefined) f.hooksApplied.add(h) }
        for (const n of applied(startJson)) f.symbolsApplied.add(n)
      }
      for (const k of outerKeys(p.json)) f.attributeKeys.add(k)
      if (f.attributeKeys.size > 0) f.structure.add('attributes')
      f.structure.add('definition')
      if (p.modules.length > 0) f.structure.add('module')
      const v = p.definition.validity()
      if (v !== null) {
        const violation = JSON.parse(v) as Obj
        f.validity = typeof violation.condition === 'string' ? violation.condition : null
      }
      return f
    }
    const ID_CHAR = new Set('abcdefghijklmnopqrstuvwxyz0123456789-')
    /** The entries whose full id the prose holds whole. A citation is matched as a whole string. */
    const citedIn = (prose: string): string[] => entries.filter(e => {
      const id = `kk:${e.id}`
      for (let at = prose.indexOf(id); at >= 0; at = prose.indexOf(id, at + 1)) {
        if (!ID_CHAR.has(prose[at + id.length] ?? ' ')) return true
      }
      return false
    }).map(e => e.id)
    const programs: Program[] = []
    // The legacy cases are LEGACY-FLOW.toml's programs, every other kind FLOW.toml's (both under
    // native/, one corpus root); each pattern is required of the flow that runs it.
    type Flow = { program: { cases: string }[]; waiver?: { check: string; program: string }[] }
    const flows: [string, Flow, string[]][] = [
      ['FLOW.toml', readToml<Flow>(join(PACKAGE, 'native', 'FLOW.toml')), ['texts/*/kore-k.toml', 'malformed/*/kore-k.toml', 'native/controls/*/kore-k.toml']],
      ['LEGACY-FLOW.toml', readToml<Flow>(join(PACKAGE, 'native', 'LEGACY-FLOW.toml')), ['cases/*/kore-k.toml']],
    ]
    for (const [name, f, wants] of flows) {
      const patterns = new Set(f.program.map(p => p.cases))
      for (const want of wants) if (!patterns.has(want)) throw new Error(`native/${name}: no program pattern ${want}`)
    }
    for (const e of entries) {
      if (!existsSync(join(PACKAGE, e.dir, 'kore-k.toml'))) continue
      // A case also cites the entries of `holds_under` (../SCHEMA.md 2.2): unsettled entries under
      // every reading of whose point its finals hold, credited as `rests_on`'s are.
      const t = entryToml.get(e.id)!
      const more = e.kind === 'case'
        ? [...stringList(t.rests_on, `${e.dir} rests_on`), ...(t.holds_under === undefined ? [] : stringList(t.holds_under, `${e.dir} holds_under`))].map(i => i.replace(/^kk:/, ''))
        : []
      programs.push(textProgram(e, `${e.dir}/kore-k.toml`, more))
    }
    for (const n of readdirSync(join(PACKAGE, 'malformed')).sort()) {
      const dir = join(PACKAGE, 'malformed', n)
      if (!existsSync(join(dir, 'kore-k.toml'))) continue
      const t = readToml<{ end: Json }>(join(dir, 'end.toml'))
      const end = endForm(Array.isArray(t.end) ? t.end[0] : t.end, false, `malformed/${n}/end.toml`)
      programs.push({ path: `malformed/${n}/kore-k.toml`, cites: new Set(end.ids), facts: handFacts(join(dir, `${n}.kore`)), end })
    }
    for (const c of readdirSync(join(PACKAGE, 'native', 'controls')).sort()) {
      const dir = join(PACKAGE, 'native', 'controls', c)
      if (!existsSync(join(dir, 'kore-k.toml'))) continue
      const t = readToml<{ argument?: string; end: Json; default_end?: Json }>(join(dir, 'end.toml'))
      const blocks = (Array.isArray(t.end) ? t.end : [t.end]).filter(isObj)
      const strict = blocks.find(x => x.readings === undefined) ?? blocks[0]
      // A control is decided where the registry answers its open end: a top-level [default_end] (the
      // entries' shape, a8 2026-11-29), or `defaults` in its strict block (the earlier shape).
      const end = endForm(strict, (isObj(t.default_end) && t.default_end.defaults !== undefined) || strict?.defaults !== undefined, `native/controls/${c}/end.toml`)
      programs.push({ path: `native/controls/${c}/kore-k.toml`, cites: new Set([...citedIn(t.argument ?? ''), ...end.ids]), facts: handFacts(join(dir, `${c}.kore`), join(dir, 'start.kore')), end, validity: validityOf(blocks, t.default_end) })
    }
    for (const p of programs) for (const id of p.cites) if (!entryById.has(id)) p.cites.delete(id)

    // native/kink.lock's [compare] rows: the verdicts of comparing an implementation's run with
    // kore.k's (kink-flow compare, written at a record). They are agreement between two runs, not
    // kore.k's answer against the decision, so they feed the reference and implementation columns
    // below and not `koreK` (a8 from kink's finding, 2026-12-02); `koreK` reads the run document
    // N1_RUN_DOC names (answerOf, below). A legacy case's rows are in LEGACY-FLOW.toml's record,
    // native/kink-legacy.lock, once recorded.
    type Verdict = { implementation?: string; program?: string; view?: string; verdict?: string; outcome?: string; class?: string }
    const lockRows: [string, Verdict][] = []
    // The run a verdict was judged against (a8, 2026-12-03): kink-flow compare judges a leg's answer
    // against kore.k's own run at the compare, so a verdict says nothing of another kore.k. Each
    // source of verdicts is identified by what its record states of that run: k-rust's source
    // revision (`k_rust_revision`), the spec's digest (`spec.digest`, which digests the definition
    // kink-flow read: k-rust's revision, the profile, [spec] and the bytes of each specification file,
    // kore.k among them, whatever --only selects), the build's profile, the execution's digest
    // (`spec.execution_digest.digest`, kind kink-flow/execution/v1: the baseline runs, their budget,
    // beside the definition; a run document and the compare over its cache state the same pair, kink,
    // main dc71b56d5d), and kink's own build (`kink_build`): k_rust_revision digests k-rust's sources
    // only, and neither spec digest covers kink's code, which classifies each baseline and writes each
    // compare verdict (kink, 2026-12-03). null where the record states none: a compare document older
    // than dc71b56d5d states no execution digest, and kink.lock's [compare] states its profile only.
    type RunIdentity = { kRustRevision: string | null; kinkBuild: string | null; specDigest: string | null; executionDigest: string | null; profile: string | null }
    const identityOf = (o: { k_rust_revision?: unknown; kink_build?: unknown; spec?: { digest?: unknown; execution_digest?: { digest?: unknown } | null } | null; profile?: unknown }): RunIdentity => ({
      kRustRevision: typeof o.k_rust_revision === 'string' ? o.k_rust_revision : null,
      kinkBuild: typeof o.kink_build === 'string' ? o.kink_build : null,
      specDigest: typeof o.spec?.digest === 'string' ? o.spec.digest : null,
      executionDigest: typeof o.spec?.execution_digest?.digest === 'string' ? o.spec.execution_digest.digest : null,
      profile: typeof o.profile === 'string' ? o.profile : null,
    })
    const lockIdentity = new Map<string, RunIdentity>()
    for (const name of ['kink.lock', 'kink-legacy.lock']) {
      if (name !== 'kink.lock' && !existsSync(join(PACKAGE, 'native', name))) continue
      const lock = readToml<{ compare?: { verdict?: Verdict[]; profile?: string; spec?: { digest?: string } } }>(join(PACKAGE, 'native', name))
      lockIdentity.set(name, identityOf(lock.compare ?? {}))
      for (const v of lock.compare?.verdict ?? []) lockRows.push([name, v])
    }

    // The reference legs' answers on each program (README.md, "The corpus columns", reference):
    // reference-k-direct (the Haskell backend run directly on the program's KORE text) and
    // llvm-direct (the LLVM backend), each judged by kink-flow compare against kore.k's run. Read
    // from native/kink.lock's [compare] rows of those implementations, and, where N1_LEG_COMPARE names
    // a saved document of `kink-flow compare --output json`, from its rows, which take precedence for
    // the programs they hold (a record not yet written to the lock). Only structured fields are read:
    // the row's implementation, program, outcome (the lock's `outcome`, the document's `answer.end`),
    // `class` and the answer view's verdict; no reason text and no K or KORE text.
    //   agree: the leg's end is final and its answer verdict `equal` (it ends as kore.k does);
    //   differ: final and `different`; answered: final and any other verdict (incomplete,
    //   not-compared: an answer recorded, unjudged); error: could-not-apply of class backend-refused,
    //   backend-internal-error or aborted (the backend's own refusal or failure, a recorded answer, as
    //   an evidence.json `error` is; a backend process that aborts or faults on its input has failed
    //   on it, wherever in the process the abort lies). An adapter's refusal (adapter-refused,
    //   adapter-cannot-hold-constrained-final) or a run that gave no answer is no reference answer.
    // The implementation checks (REFCOL2, the owner via a8, 2026-11-30): krust-direct (krust run on the
    // program, its answer view) and kcore (KCore's acceptance, its kore-text view), read the same way,
    // each against kore.k's run on the same view. krust and KCore are implementations under decision:
    // their columns check them and are no evidence of K's meaning, so they count toward no ruling and
    // not toward `complete`.
    type LegClass = 'agree' | 'differ' | 'answered' | 'error'
    const LEGS = {
      haskell: { impl: 'reference-k-direct', view: 'answer' },
      llvm: { impl: 'llvm-direct', view: 'answer' },
      krust: { impl: 'krust-direct', view: 'answer' },
      kcore: { impl: 'kcore', view: 'kore-text' },
    } as const
    type LegName = keyof typeof LEGS
    const REFERENCE_LEGS: LegName[] = ['haskell', 'llvm']
    const BACKEND_CLASSES = new Set(['backend-refused', 'backend-internal-error', 'aborted'])
    // An implementation's own end: final (a run), or rejected, stopped, horizon (other answers the
    // protocol names). could-not-apply of a backend class is its own refusal or failure.
    const ANSWER_ENDS = new Set(['final', 'rejected', 'stopped', 'horizon'])
    const legClass = (outcome: string | undefined, cls: string | undefined, verdict: string | undefined): LegClass | null =>
      outcome !== undefined && ANSWER_ENDS.has(outcome) ? (verdict === 'equal' ? 'agree' : verdict === 'different' ? 'differ' : 'answered')
        : outcome === 'could-not-apply' && cls !== undefined && BACKEND_CLASSES.has(cls) ? 'error' : null
    // KCore's leg holds two verdicts (the owner via a8, 2026-11-30): its parser's, accepting or
    // refusing the text (a `rejected` answer is a refusal), and its interpreter's, the finals of an
    // accepting run. The leg's column is the interpreter's, so it reads `final` answers only; the
    // parser's is read from KCore's own per-control table (N1_KCORE_PARSER, below).
    const interpreted = (leg: LegName, outcome: string | undefined): boolean => leg !== 'kcore' || outcome === 'final'
    const CHECK_NAME: Record<LegName, string> = { haskell: 'haskell', llvm: 'llvm', krust: 'krust', kcore: 'kcoreInterpreter' }
    const legOf: Record<LegName, Map<string, LegClass>> = { haskell: new Map(), llvm: new Map(), krust: new Map(), kcore: new Map() }
    const legNameOf = (impl: string | undefined): LegName | undefined =>
      (Object.keys(LEGS) as LegName[]).find(k => LEGS[k].impl === impl)
    // Which source gave each program's verdict on each leg: an index into legSources.
    const legSources: (RunIdentity & { source: string })[] = []
    const legSourceOf: Record<LegName, Map<string, number>> = { haskell: new Map(), llvm: new Map(), krust: new Map(), kcore: new Map() }
    const lockSourceIndex = new Map([...lockIdentity].map(([name, id]) => [name, legSources.push({ source: `native/${name}`, ...id }) - 1]))
    for (const [name, v] of lockRows) {
      const leg = legNameOf(v.implementation)
      if (leg === undefined || v.view !== LEGS[leg].view || typeof v.program !== 'string') continue
      const c = interpreted(leg, v.outcome) ? legClass(v.outcome, v.class, v.verdict) : null
      if (c !== null) { legOf[leg].set(v.program, c); legSourceOf[leg].set(v.program, lockSourceIndex.get(name)!) }
      else { legOf[leg].delete(v.program); legSourceOf[leg].delete(v.program) }
    }
    const legSource: Obj = { lock: Object.fromEntries((Object.keys(LEGS) as LegName[]).map(k => [k, legOf[k].size])), lockRuns: Object.fromEntries(lockIdentity) as unknown as Json }
    // N1_LEG_COMPARE: one or more compare documents, separated by ':', read in order, a later one's
    // row taking precedence over an earlier one's and over the lock's.
    const legDocuments = (process.env.N1_LEG_COMPARE ?? '').split(':').filter(x => x !== '')
    const documents: Obj[] = []
    for (const legDocument of legDocuments) {
      const text = readFileSync(legDocument, 'utf8')
      const doc = JSON.parse(text) as { schema?: string; k_rust_revision?: unknown; spec?: { digest?: unknown; execution_digest?: { digest?: unknown } | null } | null; profile?: unknown; kink_build?: unknown; rows?: { implementation?: string; program?: string; class?: string | null; answer?: { end?: string } | null; views?: { view?: string; verdict?: string }[] }[] }
      if (doc.schema !== 'kink-flow-compare') throw new Error(`N1_LEG_COMPARE: ${legDocument} is no kink-flow compare document (schema ${doc.schema})`)
      const identity = identityOf(doc)
      const index = legSources.push({ source: legDocument, ...identity }) - 1
      const read: Record<string, number> = {}
      for (const row of doc.rows ?? []) {
        const leg = legNameOf(row.implementation)
        if (leg === undefined || typeof row.program !== 'string') continue
        const verdict = (row.views ?? []).find(w => w.view === LEGS[leg].view)?.verdict
        const c = interpreted(leg, row.answer?.end ?? undefined) ? legClass(row.answer?.end ?? undefined, row.class ?? undefined, verdict) : null
        if (c !== null) { legOf[leg].set(row.program, c); legSourceOf[leg].set(row.program, index) }
        else { legOf[leg].delete(row.program); legSourceOf[leg].delete(row.program) }
        read[leg] = (read[leg] ?? 0) + 1
      }
      documents.push({ sha256: sha256(text), rows: (doc.rows ?? []).length, legs: read, ...identity })
    }
    if (documents.length > 0) legSource.documents = documents

    // KCore's parser against the decision (the owner via a8, 2026-11-30): per control, whether KCore's
    // reader accepts the text or refuses it as having no meaning, against the control's validity by
    // the decision (validityOf). Read from the table N1_KCORE_PARSER names, KCore's own (tab-separated,
    // `#` comment lines, a header; the columns control, expected, parser, refusal and refused_entry,
    // of which control, parser and refusal are read). Its parser column: read+answered and
    // read+exec-refused accept (an exec refusal is the interpreter's), reader:no-meaning refuses,
    // reader:unsupported is no verdict (could-not-apply), norun was not run. Agreement is of validity
    // alone: whether KCore's refusal names the control's refused entry is not compared here.
    type ParserClass = 'agree' | 'differ' | 'could-not-apply' | 'not-run' | 'undecided'
    const PARSER_CLASSES: ParserClass[] = ['agree', 'differ', 'could-not-apply', 'not-run', 'undecided']
    const parserOf = new Map<string, { parser: string; refusal: string }>()
    let parserSource: Obj | null = null
    const parserTable = process.env.N1_KCORE_PARSER
    if (parserTable !== undefined && parserTable !== '') {
      const text = readFileSync(parserTable, 'utf8')
      const lines = text.split('\n').filter(l => l !== '' && !l.startsWith('#')).map(l => l.split('\t'))
      const head = lines[0] ?? []
      const at = (name: string) => { const i = head.indexOf(name); if (i < 0) throw new Error(`N1_KCORE_PARSER: no column ${name}`); return i }
      const [ci, pi, ri] = [at('control'), at('parser'), at('refusal')]
      for (const l of lines.slice(1)) parserOf.set(`native/controls/${l[ci]}/kore-k.toml`, { parser: l[pi], refusal: l[ri] })
      parserSource = { sha256: sha256(text), rows: lines.length - 1 }
    }
    const parserClass = (p: Program): ParserClass | null => {
      const r = parserOf.get(p.path)
      if (r === undefined || p.validity === undefined) return null
      if (r.parser === 'norun') return 'not-run'
      if (r.parser === 'reader:unsupported') return 'could-not-apply'
      const accepts = r.parser === 'read+answered' || r.parser === 'read+exec-refused'
      if (!accepts && r.parser !== 'reader:no-meaning') throw new Error(`N1_KCORE_PARSER: ${p.path}: parser ${r.parser}`)
      if (p.validity === 'undecided') return 'undecided'
      return accepts === (p.validity === 'valid') ? 'agree' : 'differ'
    }

    // kore.k against the decision (REFCOL2, the owner via a8, 2026-11-30): whether kore.k's end on
    // each program meets the program's expectation, its end.toml, which states the end the entries'
    // rulings and the registry's decisions give. kink keeps this in its run documents only (each
    // program's `expectation.verdict`: holds, does-not-hold, waived, inconclusive), not in the lock,
    // so it is read from the `kink-flow run` document N1_RUN_DOC names (its JSON output, or the
    // cache's report.json), its structured fields only (`programs[].id`, `programs[].expectation.verdict`, `programs[].ends[].facts.kind`).
    // A program the document does not hold has no verdict here: unmeasured. The run's commit, where
    // N1_RUN_REV names it, marks the programs whose end moved since (below).
    type Expectation = 'holds' | 'does-not-hold' | 'waived' | 'inconclusive'
    const EXPECTATIONS: Expectation[] = ['holds', 'does-not-hold', 'waived', 'inconclusive']
    const expectationOf = new Map<string, Expectation>()
    // Each program's baseline answer kinds (`programs[].ends[].facts.kind`, native/FLOW.toml's [[end]]
    // facts), where the run states them: a document that holds may accept a ticket or, beside a P3
    // record, a value (native/tools/expect.ts's BOUNDARY and P3_BESIDE), which is not the decided end.
    const kindsOf = new Map<string, string[]>()
    let runSource: Obj | null = null
    let runIdentity: RunIdentity | null = null
    const runDocument = process.env.N1_RUN_DOC
    if (runDocument !== undefined && runDocument !== '') {
      const text = readFileSync(runDocument, 'utf8')
      const doc = JSON.parse(text) as { schema?: string; profile?: unknown; k_rust_revision?: unknown; spec?: { digest?: unknown; execution_digest?: { digest?: unknown } | null } | null; kink_build?: unknown; programs?: { id?: string; expectation?: { verdict?: string } | null; ends?: { facts?: { kind?: unknown } | null }[] }[] }
      if (doc.schema !== 'kink-flow-run') throw new Error(`N1_RUN_DOC: ${runDocument} is no kink-flow run document (schema ${doc.schema})`)
      for (const p of doc.programs ?? []) {
        const v = p.expectation?.verdict
        if (typeof p.id === 'string' && v !== undefined && (EXPECTATIONS as string[]).includes(v)) expectationOf.set(p.id, v as Expectation)
        if (typeof p.id === 'string') kindsOf.set(p.id, (p.ends ?? []).map(e => e.facts?.kind).filter((k): k is string => typeof k === 'string'))
      }
      // The profile kink-flow was built in (the document's `profile`: z3 or no-z3), which its verdicts
      // were measured in; documents of two profiles are not one measurement (a8, 2026-12-03). null
      // where the document states none.
      runSource = { sha256: sha256(text), profile: typeof doc.profile === 'string' ? doc.profile : null, programs: (doc.programs ?? []).length, verdicts: expectationOf.size }
      runIdentity = identityOf(doc)
      runSource.kRustRevision = runIdentity.kRustRevision
      runSource.specDigest = runIdentity.specDigest
      runSource.executionDigest = runIdentity.executionDigest
      runSource.kinkBuild = runIdentity.kinkBuild
    }
    // A leg's verdict is off the run where the source that gave it (legSources) was not judged
    // against the run document's kore.k run: its k-rust revision, kink build, spec digest, execution
    // digest or profile differs from the run document's, or one of them is stated by neither or one
    // only (a8, 2026-12-03). Its agree or differ then compares the reference with another kore.k run
    // than the one koreK reads. No run document, no mark.
    const sameRun = (s: RunIdentity, r: RunIdentity): boolean =>
      s.kRustRevision !== null && s.kinkBuild !== null && s.specDigest !== null && s.executionDigest !== null && s.profile !== null
      && s.kRustRevision === r.kRustRevision && s.kinkBuild === r.kinkBuild && s.specDigest === r.specDigest
      && s.executionDigest === r.executionDigest && s.profile === r.profile
    const offRunOf = (leg: LegName, program: string): boolean => {
      if (runIdentity === null) return false
      const i = legSourceOf[leg].get(program)
      return i !== undefined && !sameRun(legSources[i], runIdentity)
    }
    for (const d of documents) d.matchesRun = runIdentity === null ? null : sameRun(d as unknown as RunIdentity, runIdentity)
    legSource.lockRuns = Object.fromEntries([...lockIdentity].map(([name, id]) => [name, { ...id, matchesRun: runIdentity === null ? null : sameRun(id, runIdentity) }])) as unknown as Json
    // N1_RUN_REV: the commit the run document's corpus was read at. A program whose expected end
    // changed since (its kore-k.toml, or the end.toml beside it, differs between that commit and this
    // tree, or is new) is `moved`: its verdict judged an end the corpus no longer states. Which files
    // differ is git's answer (their paths only); no file's content is read for it.
    const movedFiles = new Set<string>()
    const runRev = process.env.N1_RUN_REV
    if (runRev !== undefined && runRev !== '') {
      if (runSource === null) throw new Error('N1_RUN_REV: no N1_RUN_DOC to date')
      const git = (...args: string[]): string => {
        const r = spawnSync('git', ['-C', PACKAGE, ...args], { encoding: 'utf8', maxBuffer: 1 << 28 })
        if (r.status !== 0) throw new Error(`N1_RUN_REV: git ${args.join(' ')}: ${r.stderr}`)
        return r.stdout
      }
      const commit = git('rev-parse', '--verify', `${runRev}^{commit}`).trim()
      for (const out of [git('diff', '--name-only', '--relative', '-z', commit, '--', '.'), git('ls-files', '--others', '--exclude-standard', '-z', '--', '.')]) {
        for (const f of out.split('\0')) if (f !== '') movedFiles.add(f)
      }
      runSource.rev = commit
    }
    const movedOf = (path: string): boolean => runSource?.rev !== undefined
      && (movedFiles.has(path) || movedFiles.has(join(dirname(path), 'end.toml')))
    const waived = new Set(flows.flatMap(([, f]) => f.waiver ?? []).filter(w => w.check === 'expectation').map(w => w.program))
    // kore.k's answer on a program against the decision, from the run document's expectation verdict
    // (expectationOf). By the key of the program's expected end first: `unsupported` is a ticket, and
    // so is a program FLOW.toml's [[waiver]] check = "expectation" excuses; `open` with no decided
    // default in it (a control's `defaults`, an entry's `default_end`) is undecided. Then by the
    // verdict: `holds` is `decided` (kore.k's end meets the decided end), `does-not-hold` is `differs`,
    // `waived` is a ticket; `inconclusive` (no baseline the run could judge), a program the document
    // does not hold, and, with N1_RUN_REV, a program whose end moved since the run (its verdict judged
    // an end the corpus no longer states) have no record. With no run document every program but the
    // tickets and the undecided has no record.
    const answerOf = (p: Program): 'ticket' | 'open' | 'no-record' | 'decided' | 'differs' => {
      if (p.end.key === 'unsupported' || waived.has(p.path)) return 'ticket'
      if (p.end.key === 'open' && !p.end.decided) return 'open'
      const v = movedOf(p.path) ? undefined : expectationOf.get(p.path)
      // A document that holds at a ticket answer (BOUNDARY, P3_BESIDE) is a ticket; one that holds at a
      // value or an open set beside a P3 record (P3_BESIDE: the end is nomodel, kore.k answered finals or open) is no record of
      // the decision, information only.
      const kinds = kindsOf.get(p.path) ?? []
      if (v === 'holds' && kinds.includes('ticket')) return 'ticket'
      if (v === 'holds' && p.end.key === 'nomodel' && (kinds.includes('finals') || kinds.includes('open-point'))) return 'no-record'
      return v === 'holds' ? 'decided' : v === 'does-not-hold' ? 'differs' : v === 'waived' ? 'ticket' : 'no-record'
    }

    // Mutants: an entry's reading ids and their status in native/READINGS-BASELINE.toml (written by
    // the Python catalogue checker's --readings-baseline, deleted 2026-12-09; nothing regenerates
    // the file since, so its statuses stand as last written, 2026-12-03); a reading id kk:<entry>#<r> or kk:<entry>/<p>#<r> names
    // its entry before its first `#` or `/`. An entry with no [[reading]] owes no mutant; one with
    // readings the baseline does not hold has no record. Covered asks whether the reading's flip is
    // killed (a8, 2026-12-03): a frontend id's krs test kills it where it asserts krs's outcome under
    // the registry's decided reading (covered-by-krs-case) or where the hypotheses differ
    // (distinguishing-control).
    const COVERED = new Set(['covered-by-default', 'covered-by-mutant', 'covered-with-recorded', 'covered-by-krs-case', 'recorded-no-mutation', 'equivalent', 'distinguishing-control'])
    const baseline = readToml<{ reading: Record<string, { status: string }> }>(join(PACKAGE, 'native', 'READINGS-BASELINE.toml'))
    const readingsOf = new Map<string, { id: string; status: string }[]>()
    for (const [id, v] of Object.entries(baseline.reading)) {
      const rest = id.slice(3)
      const cut = Math.min(...['#', '/'].map(ch => rest.indexOf(ch)).filter(i => i >= 0))
      const entry = rest.slice(0, cut)
      readingsOf.set(entry, [...(readingsOf.get(entry) ?? []), { id, status: v.status }])
    }

    // The reference implementations: an entry's evidence.json `implementations.haskell` and `.llvm`
    // rows (written by the deleted tools/case.py), each `finals` or `error` (the implementation failed: a recorded answer
    // too). Recorded only: whether they agree with the ruling was the per-case standing of the
    // Python catalogue checker (deleted 2026-12-09), which printed it and wrote nothing.
    type Recorded = 'finals' | 'error' | null
    const referenceOf = new Map(entries.map(e => {
      const file = join(PACKAGE, e.dir, 'evidence.json')
      const impl = existsSync(file) ? (JSON.parse(readFileSync(file, 'utf8')) as Obj).implementations : undefined
      const row = (k: string): Recorded => !isObj(impl) || !isObj(impl[k]) ? null : Array.isArray(impl[k].finals) ? 'finals' : impl[k].error !== undefined ? 'error' : null
      return [e.id, { haskell: row('haskell'), llvm: row('llvm') }]
    }))

    const handById = new Map(hand.row.map(r => [r.id, r]))
    /** Whether facts hold a row's construct; null where no computed fact can (`uncomputed`). */
    const holds = (r: Ledger): ((f: Facts) => boolean) | null => {
      if (uncomputed.has(r.id)) return null
      if (r.group === 'grammar' || r.group === 'validity') { const h = handById.get(r.id)!; return f => exercisedOf(h, { facts: f } as Entry) }
      if (r.group === 'attribute-key') return f => f.attributeKeys.has(r.id.slice(2))
      if (r.group === 'symbol') return f => f.symbolsApplied.has(r.construct)
      // A sort's hook is held where a sort declares it; a symbol's only where a sentence applies it.
      const hook = r.group === 'hook' ? r.construct : (r.detail as Obj).hook as string
      const sortHook = (declarationsOf.get(hook) ?? []).some(d => d.kind === 'Sort')
      return f => f.hooksApplied.has(hook) || (sortHook && f.hooksDeclared.has(hook))
    }
    const heldUncited: string[] = []
    const heldBy = new Map<string, string[]>()
    const doneOf = new Map<string, Obj>()
    for (const r of ledger) {
      const ex = holds(r)
      const cases = programs.filter(p => r.entries.some(id => p.cites.has(id)) && (ex === null || (p.facts !== null && ex(p.facts))))
      const answers: Record<string, string[]> = { decided: [], differs: [], ticket: [], open: [], 'no-record': [] }
      for (const p of cases) answers[answerOf(p)].push(p.path)
      const owed = r.entries.filter(id => (entryToml.get(id)!.reading ?? []).length > 0)
      const ids = owed.flatMap(id => readingsOf.get(id) ?? [])
      const noRecord = owed.filter(id => !readingsOf.has(id))
      const uncovered = ids.filter(x => !COVERED.has(x.status)).map(x => x.id)
      const withRef = (k: 'haskell' | 'llvm', want: Recorded) => cases.filter(p => p.entry !== undefined && referenceOf.get(p.entry.id)![k] === want).map(p => p.path)
      const withLeg = (k: LegName) => {
        const out: Record<LegClass, string[]> = { agree: [], differ: [], answered: [], error: [] }
        for (const p of cases) { const c = legOf[k].get(p.path); if (c !== undefined) out[c].push(p.path) }
        return out
      }
      doneOf.set(r.id, {
        case: { programs: cases.map(p => p.path), byCitationOnly: ex === null },
        koreK: answers,
        mutants: {
          state: r.entries.length === 0 ? 'no entry' : owed.length === 0 ? 'none owed' : uncovered.length > 0 ? 'uncovered' : noRecord.length > 0 ? 'no record' : 'covered',
          readings: ids.length, uncovered, noRecord,
        },
        reference: {
          haskell: withRef('haskell', 'finals'), llvm: withRef('llvm', 'finals'), haskellError: withRef('haskell', 'error'), llvmError: withRef('llvm', 'error'),
          legs: Object.fromEntries(REFERENCE_LEGS.map(k => [k, withLeg(k)])),
          // the row's programs whose leg verdict was judged against another kore.k run than the run
          // document's (offRunOf)
          legsOffRun: Object.fromEntries(REFERENCE_LEGS.map(k => [k, cases.filter(p => legOf[k].has(p.path) && offRunOf(k, p.path)).map(p => p.path)])),
        },
        implementationChecks: {
          krust: withLeg('krust'),
          kcoreParser: (() => {
            const out = Object.fromEntries(PARSER_CLASSES.map(c => [c, [] as string[]]))
            for (const p of cases) { const c = parserClass(p); if (c !== null) out[c].push(p.path) }
            return out
          })(),
          kcoreInterpreter: withLeg('kcore'),
        },
        expectation: (() => {
          const out: Record<string, number | string[] | Record<string, string>> = { holds: 0, 'does-not-hold': 0, waived: 0, inconclusive: 0, unmeasured: 0, doesNotHold: [], moved: [], programs: {} }
          for (const p of cases) {
            const v = expectationOf.get(p.path)
            ;(out.programs as Record<string, string>)[p.path] = v ?? 'unmeasured'
            if (movedOf(p.path)) (out.moved as string[]).push(p.path)
            if (v === undefined) { (out.unmeasured as number)++; continue }
            ;(out[v] as number)++
            if (v === 'does-not-hold') (out.doesNotHold as string[]).push(p.path)
          }
          return out
        })(),
      })
      const holding = ex === null || cases.length > 0 ? [] : programs.filter(p => p.facts !== null && ex(p.facts)).map(p => p.path)
      if (holding.length > 0) { heldUncited.push(r.id); heldBy.set(r.id, holding) }
    }
    const tally = (xs: string[]) => {
      const m: Record<string, number> = {}
      for (const x of xs) m[x] = (m[x] ?? 0) + 1
      return m
    }
    const col = (f: (d: Obj) => boolean) => ledger.filter(r => r.entries.length > 0 && f(doneOf.get(r.id)!)).length
    const listed = (d: Obj, k: string, s: string) => ((d[k] as Obj)[s] as string[]).length > 0
    // A reference answer of an implementation is recorded at a row where a case's evidence.json holds
    // its finals or its error, or its leg's answer on a case is one (agree, differ, answered, error).
    const legListed = (d: Obj, k: LegName, c: LegClass) => ((((d.reference as Obj).legs as Obj)[k] as Obj)[c] as string[]).length > 0
    const checkListed = (d: Obj, k: LegName, c: LegClass) => (((d.implementationChecks as Obj)[CHECK_NAME[k]] as Obj)[c] as string[]).length > 0
    const parserListed = (d: Obj, c: ParserClass) => (((d.implementationChecks as Obj).kcoreParser as Obj)[c] as string[]).length > 0
    const checkCounts = (k: LegName) => ({
      rows: col(d => (['agree', 'differ', 'answered', 'error'] as LegClass[]).some(c => checkListed(d, k, c))),
      agree: col(d => checkListed(d, k, 'agree')),
      differ: col(d => checkListed(d, k, 'differ')),
      answered: col(d => checkListed(d, k, 'answered')),
      error: col(d => checkListed(d, k, 'error')),
    })
    const refAnswer = (d: Obj, k: LegName) => listed(d, 'reference', k) || (['agree', 'differ', 'answered'] as LegClass[]).some(c => legListed(d, k, c))
    const refAny = (d: Obj, k: LegName) => refAnswer(d, k) || listed(d, 'reference', `${k}Error`) || legListed(d, k, 'error')
    const columns = {
      ruled: ledger.length - ledger.filter(r => r.entries.length === 0).length,
      case: col(d => listed(d, 'case', 'programs')),
      caseByCitationOnly: col(d => listed(d, 'case', 'programs') && (d.case as Obj).byCitationOnly === true),
      koreKDecided: col(d => listed(d, 'koreK', 'decided')),
      koreKDiffers: col(d => listed(d, 'koreK', 'differs')),
      koreKTicketOnly: col(d => !listed(d, 'koreK', 'decided') && listed(d, 'koreK', 'ticket')),
      koreKNoRecordOnly: col(d => !listed(d, 'koreK', 'decided') && !listed(d, 'koreK', 'ticket') && listed(d, 'koreK', 'no-record')),
      mutants: tally(ledger.filter(r => r.entries.length > 0).map(r => String((doneOf.get(r.id)!.mutants as Obj).state))),
      caseHeldUncited: heldUncited.filter(id => ledgerRow.get(id)!.entries.length > 0).length,
      referenceHaskell: col(d => refAny(d, 'haskell')),
      referenceHaskellError: col(d => refAny(d, 'haskell') && !refAnswer(d, 'haskell')),
      referenceHaskellLegAgree: col(d => legListed(d, 'haskell', 'agree')),
      referenceHaskellLegDiffer: col(d => legListed(d, 'haskell', 'differ')),
      referenceLlvm: col(d => refAny(d, 'llvm')),
      referenceLlvmError: col(d => refAny(d, 'llvm') && !refAnswer(d, 'llvm')),
      referenceLlvmLegAgree: col(d => legListed(d, 'llvm', 'agree')),
      referenceLlvmLegDiffer: col(d => legListed(d, 'llvm', 'differ')),
      // rows with a leg verdict judged against another kore.k run than the run document's
      referenceHaskellLegOffRun: col(d => ((((d.reference as Obj).legsOffRun as Obj).haskell) as string[]).length > 0),
      referenceLlvmLegOffRun: col(d => ((((d.reference as Obj).legsOffRun as Obj).llvm) as string[]).length > 0),
      complete: col(d => listed(d, 'koreK', 'decided') && ['none owed', 'covered'].includes(String((d.mutants as Obj).state))
        && refAny(d, 'haskell') && refAny(d, 'llvm')),
    }
    // A claim N1 lists as not exercised by its entry's own text is held elsewhere where a program
    // citing that entry holds the construct (the same test as a row's cases). Those held by no such
    // program are the claims no text of the corpus exercises.
    // The case plan (n1/CASEPLAN.toml, README "The case plan"): for each row with no case, the one
    // program that would give it one. Joined to the rows by whole id; a structural error stops the run.
    type PlanTest = { row: string; entry: string; point: string; expected: string }
    type PlanGroup = { id: string; action: string; program?: string; source: string; rows: string[]; what: string; test?: PlanTest[] }
    const planPath = join(HERE, 'CASEPLAN.toml')
    const casePlan = ((): Obj | null => {
      if (!existsSync(planPath)) return null
      const groups = readToml<{ group?: PlanGroup[] }>(planPath).group ?? []
      const programPaths = new Set(programs.map(p => p.path))
      const groupOf = new Map<string, string>()
      const ids = new Set<string>()
      for (const g of groups) {
        const where = `n1/CASEPLAN.toml group ${g.id}`
        if (ids.has(g.id)) throw new Error(`${where}: two groups of this id`)
        ids.add(g.id)
        if (!['cite', 'extend', 'new'].includes(g.action)) throw new Error(`${where}: action ${g.action}`)
        if (!['hand-written', 'reference-k'].includes(g.source)) throw new Error(`${where}: source ${g.source}`)
        if ((g.action === 'new') !== (g.program === undefined)) throw new Error(`${where}: a program exactly where the action is cite or extend`)
        if (g.program !== undefined && !programPaths.has(g.program)) throw new Error(`${where}: ${g.program} is no corpus program`)
        for (const r of g.rows) {
          if (!ledgerRow.has(r)) throw new Error(`${where}: ${r} is no row`)
          if (groupOf.has(r)) throw new Error(`${where}: ${r} is planned in ${groupOf.get(r)} too`)
          groupOf.set(r, g.id)
        }
        for (const t of g.test ?? []) {
          if (!g.rows.includes(t.row)) throw new Error(`${where}: a test of ${t.row}, which is none of its rows`)
          if (!ledgerRow.get(t.row)!.entries.map(e => `kk:${e}`).includes(t.entry)) throw new Error(`${where}: ${t.entry} rules no ${t.row}`)
        }
      }
      const caseless = ledger.filter(r => r.entries.length > 0 && ((doneOf.get(r.id)!.case as Obj).programs as string[]).length === 0).map(r => r.id)
      const count = (k: 'action' | 'source') => {
        const m: Record<string, { groups: number; rows: number }> = {}
        for (const g of groups) { const e = (m[g[k]] ??= { groups: 0, rows: 0 }); e.groups++; e.rows += g.rows.length }
        return m
      }
      return {
        counts: { groups: groups.length, rowsPlanned: groupOf.size, byAction: count('action'), bySource: count('source'), caselessUnplanned: caseless.filter(r => !groupOf.has(r)).length, plannedWithCase: [...groupOf.keys()].filter(r => !caseless.includes(r)).length },
        caselessUnplanned: caseless.filter(r => !groupOf.has(r)),
        plannedWithCase: [...groupOf.keys()].filter(r => !caseless.includes(r)).sort(),
      }
    })()
    const claimsHeldNowhere = claimsNotExercised.filter(c => {
      const ex = holds(ledgerRow.get(c.row as string)!)!
      return !programs.some(p => p.cites.has(c.entry as string) && p.facts !== null && ex(p.facts))
    })
    const programCounts = {
      programs: programs.length,
      citing: programs.filter(p => p.cites.size > 0).length,
      citingNothing: programs.filter(p => p.cites.size === 0).map(p => p.path),
      unparsed: programs.filter(p => p.facts === null).map(p => p.path),
      answers: tally(programs.map(answerOf)),
    }
    return {
      columns: 'the corpus columns per ruled row (n1/README.md, "The corpus columns"); a report, regenerated by `bun n1/n1.ts`, checked by no gate',
      referenceLegs: legSource as Json,
      expectation: runSource === null ? null : {
        note: 'kore.k against the decision: whether kore.k\'s end on each program meets its end.toml (kink\'s expectation verdict, from the run document N1_RUN_DOC names)',
        source: runSource,
        counts: {
          rowsAllHold: col(d => { const e = d.expectation as Obj; return (e.holds as number) > 0 && (e['does-not-hold'] as number) === 0 && (e.inconclusive as number) === 0 && (e.unmeasured as number) === 0 }),
          rowsSomeDoesNotHold: col(d => ((d.expectation as Obj)['does-not-hold'] as number) > 0),
          rowsSomeWaived: col(d => ((d.expectation as Obj).waived as number) > 0),
          rowsSomeInconclusive: col(d => ((d.expectation as Obj).inconclusive as number) > 0),
          rowsSomeUnmeasured: col(d => ((d.expectation as Obj).unmeasured as number) > 0),
          rowsSomeMoved: col(d => ((d.expectation as Obj).moved as string[]).length > 0),
          programs: Object.fromEntries(EXPECTATIONS.map(v => [v, [...expectationOf.values()].filter(x => x === v).length])),
          programsMoved: programs.filter(p => movedOf(p.path)).length,
        },
        // Every program of the corpus: its verdict (`unmeasured` where the document holds none) and,
        // with N1_RUN_REV, whether its end moved since the run.
        programs: Object.fromEntries(programs.map(p => [p.path, { verdict: expectationOf.get(p.path) ?? 'unmeasured', ...(runSource!.rev === undefined ? {} : { moved: movedOf(p.path) }) }])),
      } as unknown as Json,
      implementationChecks: {
        note: 'krust-direct and KCore, implementations under decision: no evidence of K\'s meaning; counted toward no ruling and not toward complete',
        krust: { note: 'krust-direct\'s answer against kore.k\'s run (kink-flow compare, view answer)', counts: checkCounts('krust') },
        kcoreParser: parserSource === null ? null : {
          note: 'KCore\'s parser: whether it accepts or refuses each control, against the control\'s validity by the decision (its end.toml); validity alone, its refusal\'s entry not compared; from KCore\'s table N1_KCORE_PARSER names',
          source: parserSource,
          counts: {
            programs: Object.fromEntries(PARSER_CLASSES.map(c => [c, programs.filter(p => parserClass(p) === c).length])),
            rows: Object.fromEntries(PARSER_CLASSES.map(c => [c, col(d => parserListed(d, c))])),
          },
          programs: Object.fromEntries(programs.flatMap(p => { const c = parserClass(p); return c === null ? [] : [[p.path, { class: c, validity: p.validity!, ...parserOf.get(p.path)! }]] })),
        },
        kcoreInterpreter: { note: 'KCore\'s interpreter: the finals of an accepting run against kore.k\'s run (the kcore leg\'s final answers only, view kore-text); a refusal is the parser\'s', counts: checkCounts('kcore') },
      } as unknown as Json,
      counts: { columns, programs: { programs: programCounts.programs, citing: programCounts.citing, citingNothing: programCounts.citingNothing.length, unparsed: programCounts.unparsed.length, answers: programCounts.answers }, claimsHeldNowhere: claimsHeldNowhere.length, casePlan: casePlan === null ? null : casePlan.counts as Json },
      uncovered: { casePlanUnplanned: casePlan === null ? [] : casePlan.caselessUnplanned as Json, casePlanWithCase: casePlan === null ? [] : casePlan.plannedWithCase as Json, claimsHeldNowhere: claimsHeldNowhere as unknown as Json, programsCitingNothing: programCounts.citingNothing, programsUnparsed: programCounts.unparsed, rowsHeldUncited: heldUncited.filter(id => ledgerRow.get(id)!.entries.length > 0).map(id => ({ row: id, entries: ledgerRow.get(id)!.entries, heldBy: heldBy.get(id)! })) as unknown as Json },
      rows: ledger.filter(r => r.entries.length > 0).map(r => ({ id: r.id, ...doneOf.get(r.id)! })) as unknown as Json,
    }
  }

  // The uncovered list.
  const decodedNames = new Set(attributeRows.map(r => r.decoded).filter((n): n is string => typeof n === 'string'))
  const manualMissing = [...hand.manual.attributes, ...hand.manual.internal].filter(n => !decodedNames.has(n))
  const entriesWithNoRow = entries.filter(e => ruledRows.get(e.id)!.length === 0 && exercisedRows.get(e.id)!.length === 0).map(e => ({ id: e.id, class: e.cls }))
  const rowsNotRuled = ledger.filter(r => r.entries.length === 0)
  const rowsWithNoTie = rowsNotRuled.filter(r => r.exercisedBy.length === 0)
  const notSeparated = entries.filter(e => e.residueSources !== undefined && e.residueSources > 1).map(e => e.id)
  const censusHooksWithNoRow = entries.flatMap(e => e.facts === null ? [] : sorted(new Set([...e.facts.hooksDeclared, ...e.facts.hooksApplied])).filter(h => !declarationsOf.has(h)).map(h => ({ entry: e.id, hook: h })))
  const allDeclarations = [...declarationsOf.values()].flat()

  const count = <T>(xs: T[], f: (x: T) => string) => {
    const m: Record<string, number> = {}
    for (const x of xs) m[f(x)] = (m[f(x)] ?? 0) + 1
    return m
  }
  const n1: Obj = {
    n1: 'the universe ledger, slice 2 (partial): grammar, validity, attribute-key, hook, declaration and library-symbol rows, hook families and dispatch from the binding\'s hookParts, ruled ties from the entries\' claims and exercised ties from the census, and the uncovered list (the corpus columns are n1/COLUMNS.json\'s); the comparison with HOOK-PLAN section 2 pending (n1/README.md)',
    source: {
      pin: manifest.pin,
      universe: { pin: n1Table.pin, key: universeRow.key, definition_kore_sha256: universeRow.definition_kore_sha256 },
      universeConcrete: { pin: n1Table.pin, key: concreteRow.key, definition_kore_sha256: concreteRow.definition_kore_sha256 },
      emptyModule: { key: emptyRow.key, definition_kore_sha256: emptyRow.definition_kore_sha256 },
      koreK: { pin: koreKRead.pin, key: koreKRow.key, definition_kore_sha256: koreKRow.definition_kore_sha256 },
      builtinSourceKeys: builtinSources.size,
    },
    counts: {
      rows: count(ledger, r => r.group),
      rowStates: count(ledger, r => `${r.group}: ${r.state}`),
      rowsRuled: ledger.length - rowsNotRuled.length,
      rowsNotRuled: rowsNotRuled.length,
      rowsRuledByGroup: count(ledger.filter(r => r.entries.length > 0), r => r.group),
      rowsNotRuledByGroup: count(rowsNotRuled, r => r.group),
      rowsExercisedOnly: rowsNotRuled.length - rowsWithNoTie.length,
      rowsWithNoTie: rowsWithNoTie.length,
      entries: entries.length,
      entryClasses: count(entries, e => `${e.kind} ${e.cls}`),
      entriesRuling: entries.filter(e => ruledRows.get(e.id)!.length > 0).length,
      entriesWithNoRow: entriesWithNoRow.length,
      claims: count(entries.flatMap(e => CLAIM_FIELDS.flatMap(f => [...e.claims[f]].map(() => f))), f => f),
      claimsWithNoRow: claimsWithNoRow.length,
      claimsNotExercised: claimsNotExercised.length,
      manualAttributesInNoText: manualMissing.length,
      notSeparated: notSeparated.length,
      universe: { sentences: count(universe.located, s => String(s.sentence.tag)), attributeKeys: keyCounts(universe).size },
      universeConcrete: { sentences: count(concrete.located, s => String(s.sentence.tag)), attributeKeys: keyCounts(concrete).size, hooksOnlyHere: hookNames.filter(h => hookCompile.get(h) === 'universe-concrete'), sortsOnlyHere: sortDeclarations.filter(s => s.compile === 'universe-concrete').map(s => s.name) },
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
            ruled: rows.filter(r => r.entries.length > 0).length,
            exercised: rows.filter(r => r.exercisedBy.length > 0).length,
            dispatched: names.filter(h => parts.get(h)!.dispatched === true).length,
            notDispatched: names.filter(h => parts.get(h)!.dispatched === false).length,
            W: names.filter(h => world.has(h)).length,
          }]
        })),
        unknownFamily: hookNames.filter(h => parts.get(h)!.family === 'unknown'),
      },
      sortDeclarations: { sorts: sortDeclarations.length, hooked: sortDeclarations.filter(s => s.hook !== undefined).length },
      symbols: { names: symbolDeclarations.size, onlyConcrete: [...symbolDeclarations.values()].filter(d => d.compile === 'universe-concrete').length },
      censusHooksWithNoRow: censusHooksWithNoRow.length,
      hooksUndescribed: hooksUndescribed.length,
    },
    hooksUndescribed: hooksUndescribed as unknown as Json,
    uncovered: {
      rowsNotRuled: rowsNotRuled.map(r => r.id),
      rowsWithNoTie: rowsWithNoTie.map(r => r.id),
      entriesWithNoRow: entriesWithNoRow as unknown as Json,
      claimsWithNoRow,
      claimsNotExercised,
      manualAttributesInNoText: manualMissing,
      notSeparated,
      censusHooksWithNoRow,
    },
    rows: ledger as unknown as Json,
    attributeKeys: attributeRows,
    census,
  }
  return { n1, columns: withColumns ? corpusColumns() : null }
}

const REPO = join(PACKAGE, '..', '..', '..')
type Identity = { buildIdentityNative?: () => string; sourceDigestOfNative?: (checkoutRoot: string) => string | null }

/**
 * Refuses (exit 2) a binding whose source digest, the part of its build identity after `+src.`,
 * differs from the digest the binding computes of this tree (realpath of the checkout's root), its
 * uncommitted changes included; and a binding or a tree of which either digest cannot be had.
 */
function bindingSource(): void {
  const dir = process.env.K_RUST_NAPI ?? join(REPO, 'crates', 'k-rust-napi')
  const head = spawnSync('git', ['-C', REPO, 'rev-parse', '--short=10', 'HEAD'], { encoding: 'utf8' }).stdout.trim()
  const refuse = (why: string): never => {
    process.stderr.write(`n1: the binding at ${dir} ${why}; n1 would write another krust's hook dispatch. ` +
      `Use a binding built from this tree (HEAD ${head}, uncommitted changes included).\n`)
    process.exit(2)
  }
  const b = loadBinding<Identity>([])
  if (typeof b.buildIdentityNative !== 'function' || typeof b.sourceDigestOfNative !== 'function') {
    refuse('exports no build identity (buildIdentityNative, sourceDigestOfNative): it is built from a tree before KOREROOT')
  }
  const identity = b.buildIdentityNative!()
  const cut = identity.lastIndexOf('+src.')
  if (cut < 0) refuse(`gives the build identity ${identity}, which carries no source digest`)
  const built = identity.slice(cut + '+src.'.length)
  const tree = b.sourceDigestOfNative!(realpathSync(REPO))
  if (tree === null) refuse(`cannot compute this tree's source digest (the tree lacks the layout or cannot be verified)`)
  if (tree !== built) refuse(`is built from sources of digest ${built}, and this tree's sources and registry inputs have digest ${tree}`)
}

function main(): void {
  const args = process.argv.slice(2)
  if (args.length > 1 || (args.length === 1 && args[0] !== '--check')) {
    process.stderr.write('usage: n1.ts [--check]\n')
    process.exit(2)
  }
  bindingSource()
  const { n1: fresh, columns } = generate(loadBinding<Native>(N1_FUNCTIONS), args[0] !== '--check')
  if (args[0] === '--check') {
    // Staleness is information, not a failure (a8 for the owner, 2026-11-30): main moves faster
    // than a land, so lands keep main's N1.json and COLUMNS.json, and one forward commit on main
    // regenerates them (README.md, "Regenerate and check").
    if (!existsSync(OUT)) {
      process.stdout.write(`n1: stale: no committed ${OUT}; \`bun n1/n1.ts\` on main writes it\n`)
      return
    }
    const committed = JSON.parse(readFileSync(OUT, 'utf8')) as Json
    const d = firstDifference(committed, JSON.parse(JSON.stringify(fresh)) as Json)
    if (d) {
      process.stdout.write(`n1: stale: N1.json differs from the regenerated ledger at ${d}; \`bun n1/n1.ts\` on main regenerates it\n`)
      return
    }
    process.stdout.write('n1: N1.json is current\n')
  } else {
    writeFileSync(OUT, layout(fresh))
    writeFileSync(COLUMNS_OUT, layout(columns!))
    process.stdout.write(`n1: wrote ${OUT} and ${COLUMNS_OUT}\n`)
  }
}

if (isEntry(import.meta)) main()
