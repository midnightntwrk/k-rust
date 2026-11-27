// From kcore-spec: bun prelude/extract_builtin.mts DEFINITION.KORE...
// Set K_RUST_NAPI to a built crates/k-rust-napi directory.
// Each krust input is paired with its compiler's frontend.json. Input order fixes
// the order of generated sentences shared between probes (p23/probe/out/kryp,
// p23/probe/out/bytesp, p23/kevm-out/kore, then krust’s wasm-semantics definition).
// --add RANGEMAP DEFINITION.KORE [EMBEDDED_FRONTEND] uses K's sibling parsed.json
// (--emit-json) and checks the module against krust's independently parsed copy.
import { readFileSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { createRequire } from 'node:module'
import { isDeepStrictEqual } from 'node:util'
import type {
  KoreDefinitionDocument,
  KoreModuleJson,
  KorePattern,
  KoreSentence,
  KoreSort,
} from '../../../crates/k-rust-napi/typescript/index.ts'
import { dataFile, namesFile, readNames, readRows, type Row } from './builtin-data.mts'

const binding = process.env.K_RUST_NAPI ?? resolve(import.meta.dir, '../../../crates/k-rust-napi')
const { KoreDefinition, koreSentenceAttributeString } = createRequire(import.meta.url)(
  resolve(binding, 'dist/index.js'),
) as typeof import('../../../crates/k-rust-napi/typescript/index.ts')
const files = ['kast.md', 'domains.md', 'json.md']
const source = "org'Stop'kframework'Stop'attributes'Stop'Source"
const location = "org'Stop'kframework'Stop'attributes'Stop'Location"
const prefix = 'krust-builtin://'
const paths = ['prelude/builtin.kore', 'prelude/builtin-arg.kore']
type SymbolDecl = Extract<KoreSentence, { tag: 'Symbol' }>
type Place = { name: string; file: string; first: number; last: number }
type Group = Place & { sentences: KoreSentence[]; stored: KoreSentence[] }
type KAtt = { att: Record<string, unknown> }
type KSentence = { node: string; att: KAtt; tags?: string[]; priorities?: string[][] }
type KModule = { name: string; att: KAtt; imports: unknown[]; localSentences: KSentence[] }

function fail(message: string): never {
  throw new Error(message)
}
function requireEqual(left: unknown, right: unknown, message: string) {
  if (!isDeepStrictEqual(left, right)) fail(message)
}
function get<K, V>(map: Map<K, V>, key: K): V {
  return map.get(key) ?? fail('missing ' + String(key))
}
function parse(path: string) {
  return KoreDefinition.parse(readFileSync(path, 'utf8')).toJson()
}
function compiledModules(path: string): KModule[] {
  const doc = JSON.parse(readFileSync(path, 'utf8'))
  if (
    !(doc.format === 'KRUST-PROVENANCE' || (doc.format === 'KAST' && doc.version === 4)) ||
    doc.term.node !== 'KDefinition'
  )
    fail(path + ': expected a parsed K definition')
  return doc.term.modules
}
function builtinFile(path: string, reference: boolean) {
  if (!reference) return path.startsWith(prefix) ? path.slice(prefix.length) : undefined
  const parts = path.split('/')
  if (parts.slice(-4, -1).join('/') === 'include/kframework/builtin') return parts.at(-1)
}
function ranges(modules: KModule[], reference: boolean) {
  const result = new Map<string, Place[]>()
  for (const { name, att } of modules) {
    const path = att.att['org.kframework.attributes.Source']
    if (typeof path !== 'string') continue
    const file = builtinFile(path, reference)
    if (!file) continue
    const loc = att.att['org.kframework.attributes.Location']
    if (!Array.isArray(loc) || !Number.isInteger(loc[0]) || !Number.isInteger(loc[2]) || loc[0] > loc[2])
      fail('invalid module location for ' + name)
    const places = result.get(path) ?? []
    places.push({ name, file, first: loc[0], last: loc[2] })
    result.set(path, places)
  }
  return result
}
function form(sentence: KoreSentence, arg: boolean): KoreSentence {
  return {
    ...sentence,
    attributes: sentence.attributes.map((attr) => {
      if (attr.tag !== 'App' || attr.name !== 'simplification' || attr.sorts.length) return attr
      if (
        attr.args.length &&
        !(attr.args.length === 1 && attr.args[0].tag === 'String' && attr.args[0].value === '')
      )
        return attr
      return { ...attr, args: arg ? [{ tag: 'String', value: '' }] : [] }
    }),
  }
}
function readProbe(path: string, reference = false) {
  const modules = compiledModules(join(dirname(path), reference ? 'parsed.json' : 'frontend.json'))
  const bySource = ranges(modules, reference)
  const groups = new Map<string, Group>()
  const generated: KoreSentence[] = []
  const main = parse(path).definition.modules.at(-1) ?? fail(path + ': empty definition')
  for (const raw of main.sentences) {
    let s = form(raw, false)
    const origin = koreSentenceAttributeString(s, source)
    const pathAttr = origin?.startsWith('Source(') && origin.endsWith(')') ? origin.slice(7, -1) : ''
    if (!builtinFile(pathAttr, reference)) {
      generated.push(s)
      continue
    }
    const match = /^Location\((\d+),\d+,(\d+),\d+\)$/.exec(koreSentenceAttributeString(s, location) ?? '')
    const places = bySource
      .get(pathAttr)
      ?.filter((p) => match && p.first <= Number(match[1]) && Number(match[2]) <= p.last)
    if (places?.length !== 1) fail(path + ': no unique module for ' + origin + ' ' + match?.[0])
    const place = places[0]
    if (!files.includes(place.file)) fail('unknown builtin file ' + place.file)
    if (reference)
      s = {
        ...s,
        attributes: s.attributes.map((a) =>
          a.tag === 'App' && a.name === source
            ? { ...a, args: [{ tag: 'String', value: 'Source(' + prefix + place.file + ')' }] }
            : a,
        ),
      }
    if (!groups.has(place.name)) groups.set(place.name, { ...place, sentences: [], stored: [] })
    const group = get(groups, place.name)
    if (group.file !== place.file || group.first !== place.first || group.last !== place.last)
      fail('ambiguous ' + place.name)
    group.sentences.push(s)
  }
  return { modules, groups, generated }
}

const rangeSorts = ['Range', 'RangeMap']
const rangeSyms = [
  "LblRangeMap'Coln'Range",
  "Lbl'Stop'RangeMap",
  "Lbl'Unds'r'Pipe'-'-GT-Unds'",
  "Lbl'Unds'RangeMap'Unds'",
  "LblRangeMap'Coln'lookup",
  "LblRangeMap'Coln'lookupOrDefault",
  "LblRangeMap'Coln'find'Unds'range",
  "LblRangeMap'Coln'update",
  "Lbl'Unds'r'LSqBUnds-LT-'-undef'RSqB'",
  "Lbl'Unds'-RangeMap'UndsUnds'RANGEMAP'Unds'RangeMap'Unds'RangeMap'Unds'RangeMap",
  "LblupdateRangeMap'LParUndsCommUndsRParUnds'RANGEMAP'Unds'RangeMap'Unds'RangeMap'Unds'RangeMap",
  "LblremoveAll'LParUndsCommUndsRParUnds'RANGEMAP'Unds'RangeMap'Unds'RangeMap'Unds'Set",
  "Lblkeys'LParUndsRParUnds'RANGEMAP'Unds'Set'Unds'RangeMap",
  "Lbl'Unds'in'Unds'keys'LParUndsRParUnds'RANGEMAP'Unds'Bool'Unds'KItem'Unds'RangeMap",
  'LblsizeRangeMap',
  "Lbl'Unds-LT-Eqls'RangeMap'UndsUnds'RANGEMAP'Unds'Bool'Unds'RangeMap'Unds'RangeMap",
  "LblRangeMap'Coln'choice",
  "Lblkeys'Unds'list'LParUndsRParUnds'RANGEMAP'Unds'List'Unds'RangeMap",
  "Lblvalues'LParUndsRParUnds'RANGEMAP'Unds'List'Unds'RangeMap",
]
const pred = (x: string) => ['Lblis' + x, "Lblproject'Coln'" + x]
const kernelNames = new Set([
  'K',
  'KItem',
  'kseq',
  'dotk',
  'inj',
  'append',
  ...pred('K'),
  ...pred('KItem'),
  "Lbl'Hash'KConfigValue",
  "Lbl'Hash'unboxKConfigValue",
])
const collectionLaw = (s: KoreSentence) =>
  s.tag === 'Axiom' &&
  s.attributes.length === 1 &&
  s.attributes.some(
    (a) => a.tag === 'App' && ['assoc', 'unit', 'idem'].includes(a.name) && !a.sorts.length && !a.args.length,
  )
function sortName(name: string) {
  return name.startsWith('Sort') ? name.slice(4) : fail('expected a K sort, got ' + name)
}
function simple(s: KoreSort) {
  return s.tag === 'SortApp' && !s.args.length ? sortName(s.name) : fail('expected a monomorphic K sort')
}
function has(s: KoreSentence, key: string) {
  return s.attributes.some((a) => a.tag === 'App' && a.name === key)
}
function signature(d: SymbolDecl) {
  return [...d.argumentSorts, d.resultSort].map(simple)
}
function before(a: Place, b: Place) {
  return files.indexOf(a.file) - files.indexOf(b.file) || a.first - b.first
}

// Collect references from the binding's typed nodes, including attribute arguments.
// String payloads and variable names do not refer to symbols.
function references(s: KoreSentence) {
  const names = new Set<string>()
  let mapCeil = false
  function visit(node: unknown) {
    if (typeof node !== 'object' || node === null) return
    const n = node as KorePattern | KoreSort | KoreSentence
    if (n.tag === 'SortApp' || n.tag === 'Sort') names.add(sortName(n.name))
    if (n.tag === 'App' || n.tag === 'Symbol' || n.tag === 'Alias') {
      if (n.name.startsWith('Lbl') || kernelNames.has(n.name)) names.add(n.name)
    }
    if (n.tag === 'LeftAssoc' || n.tag === 'RightAssoc') names.add(n.symbol)
    if (
      n.tag === 'Ceil' &&
      n.argSort.tag === 'SortApp' &&
      n.argSort.name === 'SortMap' &&
      n.sort.tag === 'SortVar' &&
      n.sort.name === 'Q0'
    )
      mapCeil = true
    for (const value of Object.values(node)) visit(value)
  }
  visit(s)
  return { names, mapCeil }
}

function indexDeclarations(groups: Group[], generated: KoreSentence[]) {
  const sorts = new Map<string, Group>(),
    symbols = new Map<string, Group>(),
    polymorphic = new Map<string, Group>()
  const decls = new Map<string, SymbolDecl>()
  for (const g of groups)
    for (const s of g.sentences) {
      if (s.tag === 'Sort') (s.parameters.length ? polymorphic : sorts).set(sortName(s.name), g)
      if (s.tag === 'Symbol') {
        if (s.sortParameters.length) polymorphic.set(s.name, g)
        else {
          symbols.set(s.name, g)
          decls.set(s.name, s)
        }
      }
    }
  for (const s of generated)
    if (s.tag === 'Sort' && !s.parameters.length && !s.attributes.length) {
      const name = sortName(s.name)
      if (sorts.has(name)) continue
      const d = [...decls.values()].find((d) => signature(d).includes(name))
      if (d) sorts.set(name, get(symbols, d.name))
    }
  const range = groups.find((g) => g.name === 'RANGEMAP')
  if (range) {
    requireEqual(
      [...sorts]
        .filter(([, g]) => g === range)
        .map(([n]) => n)
        .sort(),
      [...rangeSorts].sort(),
      'RANGEMAP sorts differ',
    )
    requireEqual(
      [...symbols]
        .filter(([, g]) => g === range)
        .map(([n]) => n)
        .sort(),
      [...rangeSyms].sort(),
      'RANGEMAP symbols differ',
    )
  }
  return { sorts, symbols, polymorphic, decls }
}
function facts(generated: KoreSentence[]) {
  const subs: [string, string][] = [],
    totals = new Set<string>(),
    uids = new Map<string, string>()
  for (const s of generated) {
    if (s.tag !== 'Axiom') continue
    const attr = s.attributes.length === 1 ? s.attributes[0] : undefined
    if (
      attr?.tag === 'App' &&
      attr.name === 'subsort' &&
      attr.sorts.length === 2 &&
      attr.sorts.every((t) => t.tag === 'SortApp' && !t.args.length)
    )
      subs.push([simple(attr.sorts[0]), simple(attr.sorts[1])])
    if (attr?.tag === 'App' && attr.name === 'functional') for (const n of references(s).names) totals.add(n)
    const eq = s.pattern.tag === 'Implies' ? s.pattern.second : s.pattern
    if (eq.tag !== 'Equals' || eq.first.tag !== 'App') continue
    const lhs = eq.first,
      x = lhs.args[0]
    if (
      lhs.args.length !== 1 ||
      x.tag !== 'EVar' ||
      x.name !== 'X0' ||
      x.sort.tag !== 'SortApp' ||
      x.sort.name !== 'SortK'
    )
      continue
    const head = lhs.name
    let key: string
    if (eq.argSort.tag !== 'SortApp' || eq.argSort.args.length || lhs.sorts.length) continue
    if (head === "Lblproject'Coln'" + sortName(eq.argSort.name)) {
      key = head
    } else if (head.startsWith('Lblis') && eq.argSort.name === 'SortBool' && eq.second.tag === 'And') {
      const value = eq.second.patterns[0]
      if (value?.tag !== 'DV' || value.sort.tag !== 'SortApp' || value.sort.name !== 'SortBool') continue
      key = head + ':' + value.value
    } else continue
    const uid = koreSentenceAttributeString(s, "UNIQUE'Unds'ID")
    if (uid && !uids.has(key)) uids.set(key, uid)
  }
  return { subs, totals, uids, below: new Set(subs.filter(([, b]) => b === 'KItem').map(([a]) => a)) }
}
function partition(generated: KoreSentence[], index: ReturnType<typeof indexDeclarations>, below: Set<string>) {
  const { sorts, symbols, polymorphic } = index
  const known = new Set([
    ...sorts.keys(),
    ...symbols.keys(),
    ...polymorphic.keys(),
    ...kernelNames,
    ...[...sorts.keys()].filter((x) => below.has(x)).flatMap(pred),
  ])
  const selectors = new Map<string, Group>()
  for (const s of generated) {
    if (s.tag !== 'Symbol' || !s.name.startsWith("Lblproject'ColnHash'")) continue
    const owner = s.name.slice("Lblproject'ColnHash'".length, s.name.lastIndexOf("'Coln'"))
    const group = symbols.get("Lbl'Hash'" + owner)
    if (group) {
      selectors.set(s.name, group)
      known.add(s.name)
    }
  }
  const polySymbols = new Map([...polymorphic].filter(([name]) => name.startsWith('Lbl')))
  const kernel: KoreSentence[] = []
  for (const s of generated) {
    const { names, mapCeil } = references(s)
    if ([...names].some((n) => !known.has(n))) continue
    if (s.tag === 'Import') {
      kernel.push(s)
      continue
    }
    const owners = (map: Map<string, Group>) => [
      ...new Set([...names].map((n) => map.get(n)).filter((x) => x !== undefined)),
    ]
    const polys = owners(polySymbols)
    const isCollectionLaw = collectionLaw(s) || mapCeil
    const targets = isCollectionLaw ? owners(symbols) : polys.length ? polys : owners(selectors)
    if (isCollectionLaw && !targets.length) fail('collection law has no declared symbol in the library')
    if (targets.length > 1) fail('ambiguous module for generated sentence')
    if (targets.length) targets[0].stored.push(s)
    else if (
      [...names].some((n) => [...pred('K'), ...pred('KItem'), "Lbl'Hash'unboxKConfigValue"].includes(n)) ||
      [...names].every((n) => ['K', 'KItem', 'inj', 'kseq', 'dotk', "Lbl'Hash'KConfigValue"].includes(n))
    )
      kernel.push(s)
  }
  return kernel
}

const number = (names: string[]) => new Map(names.map((n, i) => [n, i]))
function row(
  group: Group,
  index: ReturnType<typeof indexDeclarations>,
  f: ReturnType<typeof facts>,
  sortNo: Map<string, number>,
  symNo: Map<string, number>,
  regSyms: string[],
  libSort: (x: string) => boolean,
): Row {
  const { name, file, first, last, sentences } = group
  const sorts = [...index.sorts].filter(([, g]) => g === group).map(([n]) => n)
  const decls = [...index.decls.values()].filter((s) => index.symbols.get(s.name) === group)
  const declared = sentences.filter((s) => s.tag === 'Sort')
  const below = sorts.filter((x) => f.below.has(x))
  if (name === 'RANGEMAP')
    requireEqual([...below].sort(), [...rangeSorts].sort(), 'RANGEMAP sorts below KItem differ')
  const placeless = sorts.filter((x) => !declared.some((s) => sortName(s.name) === x))
  const dv = sorts.filter((x) => declared.some((s) => sortName(s.name) === x && has(s, 'hasDomainValues')))
  const num = (s: string) => get(sortNo, s)
  const sig = (s: SymbolDecl) =>
    '⟨' +
    get(symNo, s.name) +
    ', [' +
    s.argumentSorts.map((t) => num(simple(t))).join(', ') +
    '], ' +
    num(simple(s.resultSort)) +
    '⟩'
  const list = (xs: (string | number)[]) => '[' + xs.join(', ') + ']'
  const nums = (xs: string[]) => list(xs.map(num))
  let pairs = f.subs.filter(([a, b]) => libSort(a) && sorts.includes(b))
  if (name === 'JSON-SYNTAX') {
    // KEVM's own productions add Int < JSONKey, Bytes < JSON and Map < JSON.
    const allowed = [
      ['String', 'JSONKey'],
      ['String', 'JSON'],
      ['Int', 'JSON'],
      ['Float', 'JSON'],
      ['Bool', 'JSON'],
    ]
    if (!allowed.every((p) => pairs.some((q) => isDeepStrictEqual(p, q)))) fail('missing declared JSON subsort')
    pairs = pairs.filter((p) => allowed.some((q) => isDeepStrictEqual(p, q)))
  }
  const subs = [...new Set(pairs.map(([a, b]) => '(' + num(a) + ', ' + num(b) + ')'))]
  const ids = below.map((x) => {
    const [is, project] = pred(x)
    const uids = [f.uids.get(project) ?? '', get(f.uids, is + ':true'), get(f.uids, is + ':false')]
    return '(' + num(x) + ', ' + uids.map((u) => JSON.stringify(u)).join(', ') + ')'
  })
  const parts = [
    JSON.stringify(name),
    JSON.stringify(prefix + file),
    first,
    last,
    nums(sorts),
    nums(placeless),
    nums(dv),
    nums(below),
    nums(sorts.filter((x) => x === 'Id' || x === 'String')),
    nums(sorts.filter((x) => x === 'Bytes')),
    list(subs),
  ]
  const functions = decls.filter((s) => !has(s, 'constructor'))
  const tail = [
    list(decls.filter((s) => has(s, 'constructor')).map(sig)),
    list(functions.filter((s) => !regSyms.includes(s.name)).map(sig)),
    list(functions.filter((s) => f.totals.has(s.name)).map(sig)),
    list(ids),
  ]
  return {
    name,
    file,
    first,
    last,
    sorts: sorts.map(num),
    text: '  (' + parts.join(', ') + ',\n    ' + tail.join(',\n    ') + ')',
  }
}
const reg = 'KcoreSpec/FixedSignature.lean',
  namesPath = 'KcoreSpec/BuiltinNames.lean',
  dataPath = 'KcoreSpec/BuiltinData.lean'
function writeLibrary(modules: KoreModuleJson[], rows: Row[], names?: string) {
  const outputs = paths.map((path, i) => {
    const doc: KoreDefinitionDocument = {
      format: 'KORE-DEFINITION',
      version: 1,
      definition: {
        attributes: [],
        modules: modules.map((m) => ({ ...m, sentences: m.sentences.map((s) => form(s, i === 1)) })),
      },
    }
    return [path, KoreDefinition.fromJson(doc).print()] as const
  })
  for (const [path, text] of outputs) writeFileSync(path, text)
  writeFileSync(dataPath, dataFile(rows))
  if (names !== undefined) writeFileSync(namesPath, names)
}
function extract(paths: string[]) {
  const modules = new Map<string, Group>(),
    gen = new Map<string, KoreSentence>()
  for (const path of paths) {
    const { groups, generated } = readProbe(path)
    for (const [name, group] of groups) {
      if (modules.has(name))
        requireEqual(group, get(modules, name), path + ': ' + name + ' differs from earlier probe')
      else modules.set(name, group)
    }
    for (const s of generated) {
      const key = JSON.stringify(s)
      if (!gen.has(key)) gen.set(key, s)
    }
  }
  const groups = [...modules.values()].sort(before),
    generated = [...gen.values()]
  const index = indexDeclarations(groups, generated),
    f = facts(generated)
  const kernel = partition(generated, index, f.below)
  const regSorts = readNames(reg, 'regSortNames'),
    regSyms = readNames(reg, 'regSymNames')
  const extraSorts = [...index.sorts.keys()].filter((x) => !regSorts.includes(x) && !rangeSorts.includes(x))
  const extraPreds = extraSorts.filter((x) => f.below.has(x))
  const appended = [...rangeSyms, ...rangeSorts.flatMap(pred)]
  const newSorts = [...extraSorts, ...rangeSorts.filter((x) => !regSorts.includes(x))]
  const newSyms = [
    ...extraPreds.flatMap(pred),
    ...[...index.decls.keys()].filter((x) => !regSyms.includes(x) && !appended.includes(x)),
    ...appended.filter((x) => !regSyms.includes(x)),
  ]
  const sortNo = number([...regSorts, ...newSorts]),
    symNo = number([...regSyms, ...newSyms])
  const rows = groups.map((g) => row(g, index, f, sortNo, symNo, regSyms, (x) => index.sorts.has(x)))
  const module = (name: string, sentences: KoreSentence[]) => ({ name, attributes: [], sentences })
  writeLibrary(
    [module('KERNEL', kernel), ...groups.map((g) => module(g.name, [...g.sentences, ...g.stored]))],
    rows,
    namesFile(newSorts, newSyms, [...extraPreds, ...rangeSorts], sortNo, symNo),
  )
}

// KAST represents module sentences, imports, associativity tags and each precedence
// level as sets. Item and precedence-level order are significant. Compare both
// compilers' parsed source modules without machine paths or compiler provenance.
function moduleMeaning(m: KModule) {
  const attributes = (a: KAtt) =>
    Object.fromEntries(
      Object.entries(a.att).filter(
        ([key]) =>
          ![
            'org.kframework.attributes.Source',
            'org.kframework.attributes.Location',
            'org.kframework.attributes.SourceId',
            'digest',
          ].includes(key) && !key.startsWith('org.krust.provenance.'),
      ),
    )
  const sentences = m.localSentences.map((s) => ({
    ...s,
    att: attributes(s.att),
    ...(s.node === 'KSyntaxAssociativity' && { tags: new Set(s.tags) }),
    ...(s.node === 'KSyntaxPriority' && { priorities: s.priorities?.map((tags) => new Set(tags)) }),
  }))
  return { name: m.name, att: attributes(m.att), imports: new Set(m.imports), sentences: new Set(sentences) }
}
function add(name: string, path: string, embedded: string) {
  if (name !== 'RANGEMAP') fail('--add requires a module with reserved names: RANGEMAP')
  const { modules, groups, generated } = readProbe(path, true)
  const group = get(groups, name)
  const ref = modules.find((m) => m.name === name) ?? fail('missing reference module')
  const own = compiledModules(embedded).find(
    (m) => m.name === name && m.att.att['org.kframework.attributes.Source'] === prefix + group.file,
  )
  if (!own) fail(embedded + ': missing embedded ' + name)
  const [a, b] = [ref, own].map((m) => m.att.att['org.kframework.attributes.Location'])
  requireEqual(a, b, name + ': module ranges differ')
  requireEqual(moduleMeaning(ref), moduleMeaning(own), name + ': K source modules disagree')
  const oldRows = readRows(),
    old = parse(paths[0]).definition.modules,
    oldArg = parse(paths[1]).definition.modules
  requireEqual(
    old.map((m) => m.name),
    ['KERNEL', ...oldRows.map((r) => r.name)],
    'plain modules differ from rows',
  )
  requireEqual(
    oldArg,
    old.map((m) => ({ ...m, sentences: m.sentences.map((s) => form(s, true)) })),
    'arg modules differ from plain',
  )
  const base = new Set(
    old
      .filter((m) => m.name !== name)
      .flatMap((m) =>
        m.sentences.filter((s) => s.tag === 'Symbol' || s.tag === 'Sort').map((s) => JSON.stringify(s)),
      ),
  )
  for (const g of groups.values())
    if (g !== group)
      for (const s of g.sentences) {
        if ((s.tag === 'Symbol' || s.tag === 'Sort') && !base.has(JSON.stringify(s)))
          fail('foreign declaration in ' + g.name + ': ' + s.name)
      }
  // Other generated sorts belong to the importing definition. Only the
  // appended sorts may be claimed by a declaration in this one module.
  const plainSorts = generated.filter((s) => s.tag === 'Sort' && rangeSorts.includes(sortName(s.name)))
  const index = indexDeclarations([group], plainSorts)
  const f = facts(generated)
  const regSyms = readNames(reg, 'regSymNames'),
    newSyms = readNames(namesPath, 'newSymNames'),
    newSorts = readNames(namesPath, 'newSortNames')
  const appended = [...rangeSyms, ...rangeSorts.flatMap(pred)]
  requireEqual(newSyms.slice(-appended.length), appended, 'reserved symbol numbers differ')
  requireEqual(newSorts.slice(-rangeSorts.length), rangeSorts, 'reserved sort numbers differ')
  const sortNo = number([...readNames(reg, 'regSortNames'), ...newSorts]),
    symNo = number([...regSyms, ...newSyms])
  const lib = new Set([
    ...oldRows.filter((r) => r.name !== name).flatMap((r) => r.sorts),
    ...rangeSorts.map((n) => get(sortNo, n)),
  ])
  const stored = generated.filter((s) => {
    if (!collectionLaw(s)) return false
    const ns = [...references(s).names]
    return (
      ns.some((n) => index.decls.has(n)) &&
      ns.every((n) => kernelNames.has(n) || index.decls.has(n) || index.sorts.has(n))
    )
  })
  const r = row(group, index, f, sortNo, symNo, regSyms, (x) => sortNo.has(x) && lib.has(get(sortNo, x)))
  const rows = [...oldRows.filter((r) => r.name !== name), r].sort(before)
  const blocks = new Map(old.map((m) => [m.name, m]))
  blocks.set(name, { name, attributes: [], sentences: [...group.sentences, ...stored] })
  writeLibrary(
    ['KERNEL', ...rows.map((r) => r.name)].map((n) => get(blocks, n)),
    rows,
  )
}
const args = process.argv.slice(2)
if (args[0] === '--add' && (args.length === 3 || args.length === 4)) {
  const embedded =
    args[3] ?? process.env.K_RUST_EMBEDDED_FRONTEND ?? join(dirname(args[2]), '../embedded/frontend.json')
  add(args[1], args[2], embedded)
} else if (args.length && !args[0].startsWith('-')) extract(args)
else fail('usage: extract_builtin.mts KORE... | --add MODULE KORE [EMBEDDED_FRONTEND]')
