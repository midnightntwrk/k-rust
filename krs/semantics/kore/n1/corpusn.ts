// CORPUSN: the go-ahead numbers N2, N3 and N4 (draft-personal OBLIGATIONS.md, "Go-ahead for the clean
// room"; decided by the owner and a8, 2026-12-10, measured on the kink corpus, real compiler output only
// as the denominator) as mechanical counts. README.md beside this file, "The go-ahead counts (corpusn.ts)".
//
// Two steps:
//   bun n1/corpusn.ts census [--entries DIR]
//       The denominator: a static census over the distinct reference kompile outputs (the k-rust
//       reference-output cache, `~/.cache/k-rust/reference-outputs/v1/entries` by default), through the
//       binding: the constructs each definition uses (grammar rows of ROWS.toml, attribute keys, hooks,
//       and the repairs kompileBoundary sets aside). Writes n1/REAL-CENSUS.json, which the join reads,
//       so a re-run after a land needs neither the host's cache nor a re-parse of KEVM.
//   bun n1/corpusn.ts join RUN.json [--out FILE]
//       The join of REAL-CENSUS.json, native/BOUNDARY.toml, each program's text (through the binding)
//       and a `kink-flow run native/FLOW.toml --baselines-only` document: N2, N3 and N4 with the lists
//       behind each number. Prints a summary and writes the full report as JSON (--out).
//
// N2's denominator (a8, 2026-12-10, DECISIONS.md "Metadata attributes state no fact; N2 counts only
// constructs some inside text uses"): the constructs at least one inside reference output uses
// (REAL-CENSUS.json's insideDefinitions > 0). A construct only outside or unjudged outputs use is not
// owed by T4. The total over every construct the outputs use is still computed and printed beside it.
//
// What a construct is, on both sides alike (n1.ts's census facts, `factsOf`):
//   - a grammar row of ROWS.toml by its tags, sentence kinds or structure (`g-...`);
//   - an attribute key a sentence, module or the definition carries (`a:<key>`);
//   - a hook the text uses (`h:<hook>`): a hook of a symbol some axiom applies (by name through the
//     text's own declarations), or the hook of a sort the text declares;
//   - a repair (`r:<entry>`): a sentence kompileBoundary sets aside as a registered erratum
//     (t35, t100, t446) or as t493-same-head-anywhere;
//   - in the census only, a library sort the text declares (`d:<sort>`) and a library symbol with no
//     hook some sentence applies (`s:<symbol>`, the binding's applied_symbols), the library being the
//     universe compiles' (n1.ts's treeLibrary, N1.json's declaration and symbol rows). They map N1's
//     points (n1met.ts) and are no constructs of N2 or N3: the join reads only N2_KINDS (N1D2,
//     2026-12-10; whether T4 owes them is not decided here).
// A program exercises a construct when its text (or, for a hook, its start) contains it: containment,
// an upper bound on what its run reaches (README.md).
//
// No KORE or K is read here but through the binding: the texts by parseKoreDefinitionNative and
// kompileBoundaryNative, the starts by parseKoreNative. An end is classified by the keys of end.toml or
// entry.toml (never by its K text) and kore.k's answer by the run document's structured `facts`
// (answerKind, answerPoint), never by the printed end.

import { spawnSync } from 'node:child_process'
import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { basename, dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { type Json, type Obj, isEntry, isObj, layout, loadBinding, readToml, sha256 } from '../native/n3/n3.ts'
import { type Facts, type HandRow, type HandRows, type Located, type Native, appliedBy, factsOf, heads, hookTable, outerKeys, parse, treeLibrary } from './n1.ts'

const HERE = dirname(fileURLToPath(import.meta.url))
const PACKAGE = dirname(HERE)
const NATIVE = join(PACKAGE, 'native')
const CENSUS = join(HERE, 'REAL-CENSUS.json')
const DEFAULT_ENTRIES = join(homedir(), '.cache', 'k-rust', 'reference-outputs', 'v1', 'entries')
// The number of distinct reference kompile outputs the 2026-12-09 censuses found (tracker 5.1, 5.10);
// a census that finds another number says so and is refused unless --any-count is given.
const EXPECTED_DEFINITIONS = 440

type Binding = Native & {
  kompileBoundaryNative(definitionText: string, mainModule: string): string
  buildIdentityNative?: () => string
}
const FUNCTIONS = ['parseKoreDefinitionNative', 'parseKoreNative', 'kompileBoundaryNative', 'decodeKoreLabelNative', 'appliedSymbolsNative']
// The kinds of construct N2 and N3 count (README.md, "The go-ahead counts"); the census's `declaration`
// and `symbol` constructs serve N1's mapping alone.
const N2_KINDS = ['grammar', 'attribute', 'hook', 'repair']
type Library = { sorts: Set<string>; symbols: Set<string> }

type Boundary = { verdict: string; repairs: { module: string; sentence: number; entry: string }[] }

// ---------------------------------------------------------------------------------------------------
// Constructs of a text.

const grammarRows = (): HandRow[] =>
  readToml<HandRows>(join(HERE, 'ROWS.toml')).row.filter(r => r.group === 'grammar' && (r.tags !== undefined || r.kinds !== undefined || r.structure !== undefined))

type TextConstructs = { constructs: Set<string>; modules: string[]; imports: Set<string> }

/**
 * The constructs a whole text holds, with the hooks its start (a pattern, if given) applies; with
 * `library`, also the library sorts it declares and the library symbols it applies (`d:`, `s:`).
 */
function constructsOf(b: Binding, rows: HandRow[], text: string, start: string | null, library: Library | null): TextConstructs {
  const p = parse(b, text)
  const hookOf = hookTable(p.located)
  const f: Facts = factsOf(p.located, hookOf, library === null ? () => [] : appliedBy(b))
  for (const k of outerKeys(p.json)) f.attributeKeys.add(k)
  if (f.attributeKeys.size > 0) f.structure.add('attributes')
  f.structure.add('definition')
  if (p.modules.length > 0) f.structure.add('module')
  if (start !== null) {
    const applied = new Set<string>()
    heads(JSON.parse(b.parseKoreNative(start).json) as Json, applied)
    for (const n of applied) { const h = hookOf.get(n); if (h !== undefined) f.hooksApplied.add(h) }
  }
  const out = new Set<string>()
  for (const r of rows) {
    if ((r.tags?.some(t => f.tags.has(t)) ?? false) || (r.kinds?.some(k => f.kinds.has(k)) ?? false)
      || (r.structure !== undefined && f.structure.has(r.structure))) out.add(r.id)
  }
  for (const k of f.attributeKeys) out.add(`a:${k}`)
  for (const h of f.hooksApplied) out.add(`h:${h}`)
  for (const s of p.located) if (s.hook !== undefined && s.sentence.tag === 'Sort') out.add(`h:${s.hook}`)
  if (library !== null) {
    for (const n of f.sortsDeclared) if (library.sorts.has(n)) out.add(`d:${n}`)
    for (const n of f.symbolsApplied) if (library.symbols.has(n)) out.add(`s:${n}`)
  }
  const imports = new Set<string>()
  for (const s of p.located as Located[]) if (s.sentence.tag === 'Import' && typeof s.sentence.module === 'string') imports.add(s.sentence.module)
  return { constructs: out, modules: p.modules, imports }
}

function boundaryOf(b: Binding, text: string, module: string): Boundary {
  return JSON.parse(b.kompileBoundaryNative(text, module)) as Boundary
}

const kindOfConstruct = (id: string): string =>
  id.startsWith('g-') ? 'grammar' : id.startsWith('a:') ? 'attribute' : id.startsWith('h:') ? 'hook' : id.startsWith('r:') ? 'repair' : id.startsWith('d:') ? 'declaration' : id.startsWith('s:') ? 'symbol' : 'other'

// ---------------------------------------------------------------------------------------------------
// The census of the reference kompile outputs.

type CensusDefinition = { sha256: string; source: string; cacheEntry: string; main: string; mainFrom: string; verdict: string; bytes: number; error?: string }
type CensusConstruct = { kind: string; decoded?: string; definitions: number; insideDefinitions: number; examples: string[] }

function census(b: Binding, entries: string, anyCount: boolean): void {
  const rows = grammarRows()
  const library = treeLibrary(b)
  const seen = new Set<string>()
  const defs: CensusDefinition[] = []
  const constructs = new Map<string, { defs: number; inside: number; examples: string[] }>()
  // The enumeration is measure/census2.ts's: every cache entry whose argv names kompile and whose
  // files hold a definition.kore, de-duplicated by the definition's bytes (sha256 here).
  for (const a of readdirSync(entries).sort()) for (const e of readdirSync(join(entries, a)).sort()) {
    const dir = join(entries, a, e)
    const tar = join(dir, 'files.tar.zst')
    if (!existsSync(tar) || !existsSync(join(dir, 'key.json'))) continue
    const key = JSON.parse(readFileSync(join(dir, 'key.json'), 'utf8')) as { argv?: string[] }
    const argv = key.argv ?? []
    if (!argv.join(' ').includes('kompile')) continue
    const list = spawnSync('tar', ['--zstd', '-tf', tar], { encoding: 'utf8', maxBuffer: 1 << 28 }).stdout.split('\n')
      .filter(m => m.endsWith('/definition.kore') || m === 'definition.kore')
    if (list.length === 0) continue
    const bytes = spawnSync('tar', ['--zstd', '-xOf', tar, list[0]], { maxBuffer: 2 ** 31 }).stdout as Buffer
    const sha = sha256(bytes)
    if (seen.has(sha)) continue
    seen.add(sha)
    const text = bytes.toString('utf8')
    // The source file's name, from the argv (process glue, not KORE), as census2.ts takes it: the first
    // word of the joined argv ending .k or .md.
    const source = (argv.join(' ').match(/([\w.-]+\.(?:k|md))\b/) ?? [])[1] ?? '?'
    const d: CensusDefinition = { sha256: sha, source, cacheEntry: `${a}/${e}`, main: '', mainFrom: '', verdict: 'error', bytes: bytes.length }
    try {
      const c = constructsOf(b, rows, text, null, library)
      // The main module (boundary3.ts's rule): the argv's --main-module, else the one module no other
      // imports, else the one named as the source's upper-cased base name, else the last written.
      const mm = argv.indexOf('--main-module')
      if (mm >= 0) { d.main = argv[mm + 1]; d.mainFrom = 'argv' } else {
        const roots = c.modules.filter(m => !c.imports.has(m))
        const base = source.replace(/\.(k|md)$/, '').toUpperCase()
        if (roots.length === 1) { d.main = roots[0]; d.mainFrom = 'root' } else { d.main = roots.find(r => r === base) ?? roots[roots.length - 1]; d.mainFrom = 'root-ambiguous' }
      }
      const bv = boundaryOf(b, text, d.main)
      d.verdict = bv.verdict
      for (const r of bv.repairs) c.constructs.add(`r:${r.entry}`)
      for (const id of c.constructs) {
        const s = constructs.get(id) ?? { defs: 0, inside: 0, examples: [] }
        s.defs++
        if (bv.verdict === 'inside') s.inside++
        if (s.examples.length < 3) s.examples.push(source)
        constructs.set(id, s)
      }
    } catch (err) {
      d.error = String(err instanceof Error ? err.message : err).slice(0, 300)
    }
    defs.push(d)
    if (defs.length % 25 === 0) process.stderr.write(`corpusn census: ${defs.length} definitions\n`)
  }
  if (defs.length !== EXPECTED_DEFINITIONS && !anyCount) {
    throw new Error(`the census found ${defs.length} distinct reference kompile outputs, not ${EXPECTED_DEFINITIONS} (--any-count to write it anyway)`)
  }
  const decode = (k: string) => { try { return b.decodeKoreLabelNative(k) } catch { return undefined } }
  const out: Record<string, CensusConstruct> = {}
  for (const id of [...constructs.keys()].sort()) {
    const s = constructs.get(id)!
    const kind = kindOfConstruct(id)
    out[id] = { kind, ...(kind === 'attribute' ? { decoded: decode(id.slice(2)) } : {}), definitions: s.defs, insideDefinitions: s.inside, examples: s.examples }
  }
  const verdicts: Record<string, number> = {}
  for (const d of defs) verdicts[d.verdict] = (verdicts[d.verdict] ?? 0) + 1
  const doc: Obj = {
    corpusn: 'the denominator of N2/N3: the constructs the distinct reference kompile outputs use (n1/README.md, "The go-ahead counts")',
    source: { entries: entries.replace(homedir(), '~'), binding: b.buildIdentityNative?.() ?? null, definitions: defs.length, verdicts },
    counts: Object.fromEntries([...N2_KINDS, 'declaration', 'symbol'].map(k => [k, Object.values(out).filter(c => c.kind === k).length])),
    constructs: out as unknown as Json,
    definitions: defs as unknown as Json,
  }
  writeFileSync(CENSUS, layout(doc))
  process.stdout.write(`corpusn: wrote ${CENSUS}: ${defs.length} definitions, ${Object.keys(out).length} constructs\n`)
}

// ---------------------------------------------------------------------------------------------------
// The join.

// The end keys (../SCHEMA.md 2.3) and the answerKind each corresponds to (FLOW.toml's facts table).
const KIND_OF_KEY: Record<string, string> = {
  finals: 'finals', nomodel: 'nomodel', refused: 'refused', open: 'open-point', unsupported: 'ticket', unwritable: 'unwritable', undetermined: 'undetermined',
}
const VALUE_KINDS = new Set(['finals', 'nomodel', 'unwritable', 'undetermined'])
const endKey = (end: Json | undefined): string | null => {
  if (!isObj(end)) return null
  const keys = Object.keys(end).filter(k => k in KIND_OF_KEY)
  return keys.length === 1 ? keys[0] : null
}

/** The argued end's kind of one case document, by the rule native/tools/expect.ts writes it by. */
function arguedKind(dir: string, doc: string): { kind: string | null; how: string; p3Beside?: boolean } {
  const abs = join(PACKAGE, dir)
  if (dir.startsWith('native/controls/')) {
    const t = readToml<{ end: Json; default_end?: Json; p3?: Json[] }>(join(abs, 'end.toml'))
    const blocks = (Array.isArray(t.end) ? t.end : [t.end]).filter(isObj)
    if (doc === 'kore-k.toml') {
      // CONTROL_DEFAULT_END: the strict document takes [default_end] where the control states one.
      // P3_BESIDE: a nomodel end with a [[p3]] record under the same run ("default" or "strict") also
      // accepts done(_), unsupported(_), open(_), undetermined(_) and unwritable(_, _), whose answers stand
      // beside the record as information.
      const under = isObj(t.default_end) ? 'default' : 'strict'
      const end = isObj(t.default_end) ? t.default_end : blocks.find(x => x.readings === undefined || (Array.isArray(x.readings) && x.readings.length === 0))
      const kind = KIND_OF_KEY[endKey(end) ?? ''] ?? null
      const p3Beside = kind === 'nomodel' && (t.p3 ?? []).some(r => isObj(r) && r.under === under)
      return { kind, how: isObj(t.default_end) ? 'default_end' : 'strict', p3Beside }
    }
    // END_BLOCKS: kore-k.<R>.toml, R the block's readings as `<entry>.<reading>`, sorted, joined by `+`.
    const r = doc.slice('kore-k.'.length, -'.toml'.length)
    const block = blocks.find(x => Array.isArray(x.readings)
      && (x.readings as string[]).map(i => i.replace(/^kk:/, '').replace('#', '.')).sort().join('+') === r)
    return { kind: KIND_OF_KEY[endKey(block) ?? ''] ?? null, how: block === undefined ? 'no-block' : 'readings' }
  }
  if (dir.startsWith('malformed/')) {
    const t = readToml<{ end: Json }>(join(abs, 'end.toml'))
    return { kind: KIND_OF_KEY[endKey(Array.isArray(t.end) ? t.end[0] : t.end) ?? ''] ?? null, how: 'end' }
  }
  if (dir.startsWith('texts/') || dir.startsWith('cases/')) {
    const t = readToml<{ ruling?: { kore?: { end?: Json; default_end?: Json; p3?: Json[] } } }>(join(abs, 'entry.toml'))
    const kore = t.ruling?.kore ?? {}
    // DEFAULT_MODE_DOCUMENT: the no-hypothesis document takes default_end where the entry states one.
    // ENTRY_P3: an entry's [[ruling.kore.p3]] records make its nomodel end P3_BESIDE's, as a control's.
    const under = isObj(kore.default_end) ? 'default' : 'strict'
    const kind = KIND_OF_KEY[endKey(isObj(kore.default_end) ? kore.default_end : kore.end) ?? ''] ?? null
    const p3Beside = doc === 'kore-k.toml' && kind === 'nomodel' && (kore.p3 ?? []).some(r => isObj(r) && r.under === under)
    return { kind, how: isObj(kore.default_end) ? 'default_end' : 'end', p3Beside }
  }
  return { kind: null, how: 'unknown-dir' }
}

type Inputs = { DEF?: Json; PGM?: Json; MODULE?: Json }
const fileOf = (v: Json | undefined): string | null => (isObj(v) && typeof v.$file === 'string' ? v.$file : null)

type RunEnd = { facts?: { kind?: Json; count?: Json; point?: Json } }
type RunProgram = { id: string; class?: string; cause?: Json; ends?: RunEnd[] | null; expectation?: { verdict?: string } | null }

type Program = {
  id: string; dir: string; document: string; defaultRun: boolean
  boundary: string; argued: string | null; arguedHow: string; p3Beside: boolean
  verdict: string; runClass: string; run: string | null; point: string | null
  constructs: string[]; repairs: string[]; error?: string
}

function join_(b: Binding, runFile: string, outFile: string | null): void {
  if (!existsSync(CENSUS)) throw new Error(`no ${CENSUS}: run \`bun n1/corpusn.ts census\` first`)
  const census = JSON.parse(readFileSync(CENSUS, 'utf8')) as { source: Obj; constructs: Record<string, CensusConstruct> }
  // N2 and N3 count the kinds N2_KINDS names; the census's declaration and symbol constructs are N1's.
  const real = Object.fromEntries(Object.entries(census.constructs).filter(([, c]) => N2_KINDS.includes(c.kind)))
  const boundaryDoc = readToml<{ checker: string; program: { id: string; verdict: string }[] }>(join(NATIVE, 'BOUNDARY.toml'))
  const boundary = new Map(boundaryDoc.program.map(p => [p.id, p.verdict]))
  const run = JSON.parse(readFileSync(runFile, 'utf8')) as Obj
  const runPrograms = run.programs as unknown as RunProgram[]
  if (!Array.isArray(runPrograms)) throw new Error(`${runFile}: no programs array`)
  const rows = grammarRows()
  const textMemo = new Map<string, { constructs: string[]; repairs: string[]; error?: string }>()
  const programs: Program[] = []
  const unjoined: string[] = []
  for (const rp of runPrograms) {
    const dir = dirname(rp.id)
    const document = basename(rp.id)
    const bv = boundary.get(dir)
    if (bv === undefined) { unjoined.push(rp.id); continue }
    // The text's constructs, once per program directory (its documents share the text).
    let tc = textMemo.get(dir)
    if (tc === undefined) {
      const inputs = (readToml<{ inputs?: Inputs }>(join(PACKAGE, rp.id)).inputs ?? {}) as Inputs
      const def = fileOf(inputs.DEF); const pgm = fileOf(inputs.PGM)
      const module = typeof inputs.MODULE === 'string' ? inputs.MODULE : null
      try {
        if (def === null) throw new Error('no DEF file')
        const text = readFileSync(join(PACKAGE, dir, def), 'utf8')
        const start = pgm === null ? null : readFileSync(join(PACKAGE, dir, pgm), 'utf8')
        const c = constructsOf(b, rows, text, start, null)
        const repairs: string[] = []
        if (module !== null && c.modules.includes(module)) for (const r of boundaryOf(b, text, module).repairs) { c.constructs.add(`r:${r.entry}`); repairs.push(r.entry) }
        tc = { constructs: [...c.constructs].sort(), repairs: [...new Set(repairs)].sort() }
      } catch (err) {
        tc = { constructs: [], repairs: [], error: String(err instanceof Error ? err.message : err).slice(0, 200) }
      }
      textMemo.set(dir, tc)
    }
    const a = arguedKind(dir, document)
    const facts = (rp.ends ?? []).map(e => e.facts ?? {})
    const kinds = [...new Set(facts.map(f => (typeof f.kind === 'string' ? f.kind : null)).filter((k): k is string => k !== null))]
    const points = [...new Set(facts.map(f => (typeof f.point === 'string' ? f.point : '')).filter(p => p !== ''))]
    programs.push({
      id: rp.id, dir, document, defaultRun: document === 'kore-k.toml', boundary: bv, argued: a.kind, arguedHow: a.how, p3Beside: a.p3Beside === true,
      verdict: rp.expectation?.verdict ?? 'none', runClass: rp.class ?? 'none',
      run: kinds.length === 1 ? kinds[0] : kinds.length === 0 ? null : kinds.join('|'), point: points.length === 0 ? null : points.join('|'),
      constructs: tc.constructs, repairs: tc.repairs, ...(tc.error === undefined ? {} : { error: tc.error }),
    })
  }
  if (unjoined.length > 0) throw new Error(`run programs with no BOUNDARY.toml row (${unjoined.length}): ${unjoined.slice(0, 5).join(', ')}`)
  const ran = new Set(programs.map(p => p.dir))
  const boundaryNotRun = boundaryDoc.program.filter(p => !ran.has(p.id)).map(p => p.id)

  // Sanity: where kink says holds, the run's kind is one the argued end admits (outside and unjudged
  // documents also admit a ticket or an open set, except at a recorded refusal).
  const kindMismatch = programs.filter(p => p.verdict === 'holds' && p.argued !== null && p.run !== null && p.run !== p.argued
    && !(p.boundary !== 'inside' && p.argued !== 'refused' && (p.run === 'ticket' || p.run === 'open-point'))
    && !(p.p3Beside && (p.run === 'finals' || p.run === 'ticket' || p.run === 'open-point'))).map(p => ({ id: p.id, argued: p.argued, run: p.run }))
  const arguedUnknown = programs.filter(p => p.argued === null).map(p => ({ id: p.id, how: p.arguedHow }))

  const owedDefault = (p: Program) => p.defaultRun && p.argued === 'finals'
  const count = (ps: Program[], f: (p: Program) => string) => { const o: Record<string, number> = {}; for (const p of ps) o[f(p)] = (o[f(p)] ?? 0) + 1; return o }
  // Cross-check with native/OWED.toml (expect.ts's rule OWED, Q37b): the inside programs whose default
  // run's argued end is finals, as kink reads them. The join's own owed set must be the same.
  const owedFile = join(NATIVE, 'OWED.toml')
  const owedListed = existsSync(owedFile) ? new Set(readToml<{ programs: string[] }>(owedFile).programs) : null
  const owedHere = new Set(programs.filter(p => p.boundary === 'inside' && owedDefault(p)).map(p => p.id))
  const owedCheck = owedListed === null ? null : {
    listed: owedListed.size, computed: owedHere.size,
    onlyListed: [...owedListed].filter(i => !owedHere.has(i)).sort(), onlyComputed: [...owedHere].filter(i => !owedListed.has(i)).sort(),
  }
  const matched = (p: Program) => p.verdict === 'holds' && p.run === p.argued
  const noAnswer = (p: Program) => p.verdict === 'inconclusive' || p.run === null

  // N2: per real construct, the inside default-run programs with an argued finals end that kore.k
  // meets (holds, not waived) and whose text contains it.
  const n2rows: Obj[] = []
  const realIds = Object.keys(real).sort()
  const byConstruct = new Map<string, Program[]>()
  for (const p of programs) for (const c of p.constructs) if (c in real) (byConstruct.get(c) ?? byConstruct.set(c, []).get(c)!).push(p)
  for (const id of realIds) {
    const ps = byConstruct.get(id) ?? []
    const inside = ps.filter(p => p.boundary === 'inside' && p.defaultRun)
    const owed = inside.filter(owedDefault)
    const witnesses = owed.filter(matched)
    const otherMatched = inside.filter(p => !owedDefault(p) && matched(p) && p.run !== null && VALUE_KINDS.has(p.run))
    n2rows.push({
      id, kind: real[id].kind, ...(real[id].decoded === undefined ? {} : { decoded: real[id].decoded! }),
      definitions: real[id].definitions, insideDefinitions: real[id].insideDefinitions,
      covered: witnesses.length > 0,
      witnesses: witnesses.length, witnessExamples: witnesses.slice(0, 3).map(p => p.dir),
      insidePrograms: inside.length, insideOwed: owed.length,
      owedTicket: owed.filter(p => p.run === 'ticket').length, owedOpen: owed.filter(p => p.run === 'open-point').length,
      owedNoAnswer: owed.filter(noAnswer).length, owedWaived: owed.filter(p => p.verdict === 'waived').length,
      owedDoesNotHold: owed.filter(p => p.verdict === 'does-not-hold').length,
      otherValueMatched: otherMatched.length,
      unjudgedOrOutsideOnly: inside.length === 0 && ps.some(p => p.defaultRun),
    })
  }
  const n2ByKind: Obj = {}
  for (const k of ['grammar', 'attribute', 'hook', 'repair']) {
    const rs = n2rows.filter(r => r.kind === k)
    n2ByKind[k] = { constructs: rs.length, covered: rs.filter(r => r.covered).length, uncovered: rs.filter(r => !r.covered).map(r => r.id as string) }
  }
  // N2's denominator: the constructs some inside reference output uses (the header, "N2's denominator").
  const n2Inside = n2rows.filter(r => (r.insideDefinitions as number) > 0)
  const n2OutsideOnly = n2rows.filter(r => !((r.insideDefinitions as number) > 0))
  const n2InsideByKind: Obj = {}
  for (const k of ['grammar', 'attribute', 'hook', 'repair']) {
    const rs = n2Inside.filter(r => r.kind === k)
    n2InsideByKind[k] = { constructs: rs.length, covered: rs.filter(r => r.covered).length, uncovered: rs.filter(r => !r.covered).map(r => r.id as string) }
  }

  // N3: inside default-run programs with an argued finals end, exercising a construct real output uses,
  // whose run ends at a ticket or an open set; clustered by ticket.
  const usesReal = (p: Program) => p.constructs.some(c => c in real)
  const n3 = programs.filter(p => p.boundary === 'inside' && owedDefault(p) && usesReal(p) && (p.run === 'ticket' || p.run === 'open-point'))
  const clusters = new Map<string, Program[]>()
  for (const p of n3) { const k = p.run === 'ticket' ? (p.point ?? '(ticket, no point)') : 'open(_)'; (clusters.get(k) ?? clusters.set(k, []).get(k)!).push(p) }
  const n3Clusters = [...clusters.entries()].sort((x, y) => y[1].length - x[1].length || (x[0] < y[0] ? -1 : 1))
    .map(([ticket, ps]) => ({ ticket, programs: ps.length, waived: ps.filter(p => p.verdict === 'waived').length, ids: ps.map(p => p.dir) }))
  const n3Unjudged = programs.filter(p => p.boundary === 'unjudged' && owedDefault(p) && (p.run === 'ticket' || p.run === 'open-point'))
  const n3NoAnswer = programs.filter(p => p.boundary === 'inside' && owedDefault(p) && noAnswer(p))
  // The owed programs, partitioned by what kore.k does on them, so nothing falls between N2, N3 and N4.
  const owedAll = programs.filter(p => p.boundary === 'inside' && owedDefault(p))
  const owedPartition = count(owedAll, p => matched(p) ? 'holds' : noAnswer(p) ? 'no-answer-within-budget'
    : (p.run === 'ticket' || p.run === 'open-point') ? `${p.run}${p.verdict === 'waived' ? ' (waived)' : ''}`
    : `${p.verdict}: run ${p.run ?? 'none'}`)

  // N4: documents, anywhere, whose run gives a value other than the argued end (OBLIGATIONS N4: "a
  // value that differs from the argued end, anywhere"). The argued end may itself be a ticket, an open
  // set or a refusal: a value where one of those is argued is a value the document does not argue. A
  // run of several ends counts where one of them is a value. (Until MAINRUN2 the argued end had to be a
  // value kind and the run a single value kind, so a finals answer to an argued ticket, open set or
  // refusal fell in neither N3 nor N4; `n4.valueArguedOnly` keeps that count beside the fixed one.)
  const runHasValue = (p: Program) => p.run !== null && p.run.split('|').some(k => VALUE_KINDS.has(k))
  const wrong = programs.filter(p => (p.verdict === 'does-not-hold' || p.verdict === 'waived')
    && p.argued !== null && runHasValue(p))
  const wrongValueArguedOnly = wrong.filter(p => VALUE_KINDS.has(p.argued!) && VALUE_KINDS.has(p.run!))
  // A waived document's waiver (FLOW.toml [[waiver]] check = "expectation"): its class is the reason's
  // leading word (`precision`, `survivor`, ...), as the waivers write it, so a reader sees why kink accepts it.
  const waivers = new Map<string, string>()
  for (const w of readToml<{ waiver?: { check: string; program: string; reason?: string }[] }>(join(NATIVE, 'FLOW.toml')).waiver ?? []) {
    if (w.check === 'expectation') waivers.set(w.program, w.reason ?? '')
  }
  const waiverClass = (p: Program): string | null => {
    const r = waivers.get(p.id)
    if (r === undefined) return null
    const cut = r.search(/[:;,(]/)
    return (cut < 0 ? r : r.slice(0, cut)).trim().slice(0, 40)
  }
  const n4Item = (p: Program) => ({ id: p.id, boundary: p.boundary, argued: p.argued, run: p.run, verdict: p.verdict, defaultRun: p.defaultRun, ...(p.verdict === 'waived' ? { waiver: waiverClass(p) } : {}) })
  const n4Vacuous = wrong.filter(p => p.argued === 'nomodel' && p.run === 'finals')
  // Two nomodel answers make the same claim (no model): not a different value. Why kink refutes the
  // match (the ids, or another part of the configuration) is not classified here.
  const n4SameKind = wrong.filter(p => p.argued === 'nomodel' && p.run === 'nomodel')
  // N4 proper: kink's does-not-hold; a waived difference is one the flow accepts with its reason
  // (a `precision` waiver: a sound, less precise value), listed apart with the waiver's class.
  const n4All = wrong.filter(p => !n4Vacuous.includes(p) && !n4SameKind.includes(p))
  const n4 = n4All.filter(p => p.verdict === 'does-not-hold')
  const n4Waived = n4All.filter(p => p.verdict === 'waived')
  const n4OldAll = n4All.filter(p => wrongValueArguedOnly.includes(p))
  const n4Added = n4All.filter(p => !wrongValueArguedOnly.includes(p))
  const refusedOnValue = programs.filter(p => p.run === 'refused' && p.argued !== null && VALUE_KINDS.has(p.argued)).map(n4Item)

  // P3_BESIDE (stateview.ts's p3Answer): a nomodel end beside its [[p3]] record that kink judges holds is
  // "agrees" where every end is nomodel, "beside" where some end is finals, a ticket, an open set, undetermined or
  // unwritable (information: the
  // P2 answer stands beside the P3 record, neither N3 nor N4), "other" for another kind kink accepts there.
  const p3AnswerOf = (p: Program): string => p.verdict !== 'holds' ? `not-holds:${p.verdict}`
    : p.run === 'nomodel' ? 'agrees' : p.run !== null && p.run.split('|').some(k => k === 'finals' || k === 'ticket' || k === 'open-point' || k === 'undetermined' || k === 'unwritable') ? 'beside' : p.run === null ? 'unclassified' : 'other'
  const p3 = programs.filter(p => p.p3Beside)
  const spec = isObj(run.spec) ? run.spec : {}
  const report: Obj = {
    corpusn: 'N2, N3 and N4 over the kink corpus (n1/README.md, "The go-ahead counts")',
    source: {
      run: { file: basename(runFile), k_rust_revision: (run.k_rust_revision ?? null) as Json, profile: (run.profile ?? null) as Json, scope: (run.scope ?? null) as Json,
        spec_digest: (spec.digest ?? null) as Json, execution_digest: isObj(spec.execution_digest) ? (spec.execution_digest.digest ?? null) : null },
      boundary: boundaryDoc.checker, census: census.source,
    },
    corpus: {
      documents: programs.length, defaultRuns: programs.filter(p => p.defaultRun).length, readingDocuments: programs.filter(p => !p.defaultRun).length,
      byBoundary: count(programs.filter(p => p.defaultRun), p => p.boundary),
      byVerdict: count(programs, p => p.verdict), byRunKind: count(programs, p => p.run ?? 'none'),
      insideDefaultByArgued: count(programs.filter(p => p.defaultRun && p.boundary === 'inside'), p => p.argued ?? 'unknown'),
      boundaryProgramsNotRun: boundaryNotRun.length, textErrors: programs.filter(p => p.error !== undefined).map(p => ({ id: p.id, error: p.error! })),
    },
    checks: { kindMismatch, arguedUnknown, owedToml: owedCheck as unknown as Json },
    p3Beside: {
      note: 'P3_BESIDE documents (a nomodel end beside its [[p3]] record); "beside" is information, counted in neither N3 nor N4',
      documents: p3.length,
      byBoundaryAndAnswer: count(p3, p => `${p.boundary}:${p3AnswerOf(p)}`),
      beside: p3.filter(p => p3AnswerOf(p) === 'beside').map(p => ({ id: p.dir, boundary: p.boundary, run: p.run, point: p.point })),
    },
    n2: {
      definition: 'per construct the reference outputs use: covered when an inside default-run program whose argued end is finals, and whose text contains the construct, has kore.k meet that end (holds, not waived)',
      inside: {
        definition: 'N2 (a8, 2026-12-10): the constructs at least one inside reference output uses (insideDefinitions > 0)',
        constructs: n2Inside.length, covered: n2Inside.filter(r => r.covered).length, byKind: n2InsideByKind,
      },
      outsideOnly: {
        note: 'constructs only outside or unjudged reference outputs use: not owed by T4, counted in the total only',
        constructs: n2OutsideOnly.length, covered: n2OutsideOnly.filter(r => r.covered).length,
        uncovered: n2OutsideOnly.filter(r => !r.covered).map(r => r.id as string),
      },
      constructs: n2rows.length, covered: n2rows.filter(r => r.covered).length, byKind: n2ByKind, rows: n2rows as unknown as Json,
    },
    n3: {
      definition: 'inside default-run programs whose argued end is finals and whose text contains a construct the reference outputs use, where kore.k ends at a ticket or an open set; clustered by ticket',
      count: n3.length, denominator: programs.filter(p => p.boundary === 'inside' && owedDefault(p) && usesReal(p)).length,
      clusters: n3Clusters as unknown as Json,
      noAnswerWithinBudget: n3NoAnswer.map(p => p.dir),
      owedPartition: { owed: owedAll.length, usingRealConstructs: owedAll.filter(usesReal).length, byOutcome: owedPartition, otherValue: owedAll.filter(p => !matched(p) && !noAnswer(p) && p.run !== 'ticket' && p.run !== 'open-point').map(n4Item) },
      unjudgedAlike: { count: n3Unjudged.length, byTicket: count(n3Unjudged, p => p.run === 'ticket' ? (p.point ?? '?') : 'open(_)') },
    },
    n4: {
      definition: 'documents anywhere (inside or outside, default or reading runs) whose run gives a value (finals, nomodel, unwritable, undetermined; in a run of several ends, one of them) other than the argued end, whatever its kind (does-not-hold, or waived)',
      count: n4.length, items: n4.map(n4Item),
      valueArguedOnly: { note: 'the rule before MAINRUN2: the argued end a value kind and the run a single value kind; the fixed rule adds the rest', count: n4OldAll.filter(p => p.verdict === 'does-not-hold').length, waived: n4OldAll.filter(p => p.verdict === 'waived').length, added: { count: n4Added.filter(p => p.verdict === 'does-not-hold').length, waived: n4Added.filter(p => p.verdict === 'waived').length, items: n4Added.map(n4Item) } },
      waived: { note: 'value differences FLOW.toml waives, with the waiver reason\'s leading word', count: n4Waived.length, byClass: count(n4Waived, p => waiverClass(p) ?? '?'), items: n4Waived.map(n4Item) },
      nomodelAgainstNomodel: { note: 'argued nomodel, run nomodel, kink does-not-hold: the same claim (no model), not a different value; the cause of the refuted match is not classified', count: n4SameKind.length, items: n4SameKind.map(n4Item) },
      vacuousUnderT3: { note: 'argued nomodel, run finals: sound under T3 when the text has no model (OBLIGATIONS T3 Consequence); P3HARNESS judges these by projection', count: n4Vacuous.length, items: n4Vacuous.map(n4Item) },
      refusedWhereValueArgued: refusedOnValue,
    },
  }
  if (outFile !== null) writeFileSync(outFile, layout(report))
  const n2 = report.n2 as Obj
  const lines = [
    `corpusn: run ${basename(runFile)} (k-rust ${String(run.k_rust_revision ?? '?')}, profile ${String(run.profile ?? '?')}); boundary: ${boundaryDoc.checker}`,
    `corpus: ${programs.length} documents (${programs.filter(p => p.defaultRun).length} default runs); BOUNDARY programs not in the run: ${boundaryNotRun.length}`,
    `N2: ${n2Inside.filter(r => r.covered).length} of ${n2Inside.length} constructs some inside output uses covered; ` + ['grammar', 'attribute', 'hook', 'repair'].map(k => `${k} ${(n2InsideByKind[k] as Obj).covered}/${(n2InsideByKind[k] as Obj).constructs}`).join(', '),
    `  all constructs the outputs use: ${n2.covered} of ${n2.constructs} covered; ` + ['grammar', 'attribute', 'hook', 'repair'].map(k => `${k} ${(n2ByKind[k] as Obj).covered}/${(n2ByKind[k] as Obj).constructs}`).join(', ') + `; only outside or unjudged outputs use ${n2OutsideOnly.length} (${n2OutsideOnly.filter(r => r.covered).length} covered)`,
    `N3: ${n3.length} of ${(report.n3 as Obj).denominator} inside owed programs end at a ticket or open; no answer within budget: ${n3NoAnswer.length}`,
    `  owed partition: ` + Object.entries(owedPartition).map(([k, v]) => `${k} ${v}`).join(', ') + `; using a real construct ${owedAll.filter(usesReal).length} of ${owedAll.length}`,
    ...n3Clusters.slice(0, 15).map(c => `  ${String(c.programs).padStart(4)}  ${c.ticket}${c.waived > 0 ? ` (${c.waived} waived)` : ''}`),
    `N4: ${n4.length} does-not-hold value differences; apart: ${n4Waived.length} waived (` + Object.entries(count(n4Waived, p => waiverClass(p) ?? '?')).map(([k, v]) => `${k} ${v}`).join(', ') + `), ${n4SameKind.length} nomodel against nomodel, ${n4Vacuous.length} argued nomodel / run finals, ${refusedOnValue.length} refused where a value is argued`,
    `  before MAINRUN2's rule (argued end a value kind): ${n4OldAll.filter(p => p.verdict === 'does-not-hold').length} does-not-hold, ${n4OldAll.filter(p => p.verdict === 'waived').length} waived; the fixed rule adds ${n4Added.filter(p => p.verdict === 'does-not-hold').length} does-not-hold, ${n4Added.filter(p => p.verdict === 'waived').length} waived`,
    ...n4.map(p => `  ${p.id} [${p.boundary}] argued ${p.argued}, run ${p.run}`),
    ...n4Waived.map(p => `  waived: ${p.id} [${p.boundary}] argued ${p.argued}, run ${p.run} (${waiverClass(p)})`),
    ...n4SameKind.map(p => `  nomodel against nomodel (does-not-hold, cause not classified): ${p.id} [${p.boundary}]`),
    `P3 beside (information): ${p3.length} documents; ` + Object.entries(count(p3, p => p3AnswerOf(p))).map(([k, v]) => `${k} ${v}`).join(', '),
    `checks: ${kindMismatch.length} holds with a kind other than the argued one; ${arguedUnknown.length} documents with no argued kind; OWED.toml ` + (owedCheck === null ? 'absent' : `${owedCheck.listed} listed, ${owedCheck.computed} computed, ${owedCheck.onlyListed.length} only listed, ${owedCheck.onlyComputed.length} only computed`),
  ]
  process.stdout.write(lines.join('\n') + '\n')
}

function main(): void {
  const args = process.argv.slice(2)
  const opt = (name: string): string | null => { const i = args.indexOf(name); return i < 0 ? null : args[i + 1] ?? null }
  const b = loadBinding<Binding>(FUNCTIONS)
  if (args[0] === 'census') census(b, opt('--entries') ?? DEFAULT_ENTRIES, args.includes('--any-count'))
  else if (args[0] === 'join' && args[1] !== undefined) join_(b, args[1], opt('--out'))
  else {
    process.stderr.write('usage: corpusn.ts census [--entries DIR] [--any-count] | corpusn.ts join RUN.json [--out FILE]\n')
    process.exit(2)
  }
}

if (isEntry(import.meta)) main()
