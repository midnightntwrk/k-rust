// N1MET: the go-ahead number N1 (draft-personal OBLIGATIONS.md, "Go-ahead for the clean room": "open
// meaning decisions met by real compiler output") as a mechanical count. README.md beside this file,
// "N1: open points met (n1met.ts)", states the definition this script computes.
//
//   bun n1/n1met.ts RUN.json [--coverage COVERAGE.json] [--out FILE]      (from krs/semantics/kore)
//
// RUN.json is a `kink-flow run native/FLOW.toml --baselines-only` document (the one corpusn.ts joins).
// COVERAGE.json, optional, is a `kink-flow coverage` document over some of the same programs; where
// given, each witness is also checked against the rules its run fired (below, "Fired").
//
// Inputs, each read as TOML or JSON alone:
//   - kcore/open-points.toml: the registry rows (one per decided point);
//   - texts/*/entry.toml: the unsettled entries, their [[reading]] `points` and `same_as`, their strict
//     and default ends;
//   - native/DEFAULTS.toml and native/DEFAULTS-EXEMPT.toml: which registry rows kore.k takes by a
//     labelled choice rule, and which are not kore.k's to take;
//   - native/BOUNDARY.toml: each program's boundary verdict;
//   - native/controls/*/end.toml: each control's strict [[end]] block and [default_end] (an open strict
//     end, or an exact strict `finals` end beside a more decided [default_end], ../SCHEMA.md 2.3);
//   - n1/N1.json (rows' `entries`, the entries whose claims rule the row) and n1/REAL-CENSUS.json
//     (per construct, how many inside reference outputs use it): the construct-to-point mapping;
//   - n1/NO-CONSTRUCT.toml: the entries whose point no construct of a kompiled text carries, each
//     with its reason (README.md, "N1: open points met");
//   - n1/INERT.toml: the decided points that owe no witness, each with its kind and reason: no reading
//     moves an end inside the boundary (no-end-moves), the readings part only on whether a model
//     exists (p3-only), or the decided default adds no sentence to Th_∅ (default-adds-nothing, which
//     owes instead a recorded mutation kill of another reading) (README.md, ibid.);
//   - native/MUTATIONS.toml's mutation ids and native/kink.lock's [run] verdicts: a default-adds-nothing
//     point's mutation and its recorded killer;
//   - n1/SAME-POINT.toml: the K-level entries whose point another entry states at the KORE level, each
//     with its reason; the KORE-level entry's claims join the point's reach (README.md, ibid.).
// No KORE or K is read, printed or compared: ends are classified by their TOML keys (that an exact strict
// end and the [default_end] beside it differ by meaning is native/tools/expect.ts's check through the
// binding, EXACT_STRICT_DEFAULT, which refuses the form where they agree; that a naming-only point
// parts no strict end is read from its entry's readings, `namingOnly` below), kore.k's answer
// by the run document's `facts.kind`, and ids are compared whole. A point's id and a reading id are
// composed from the registry row's fields (`kk:` + entry [+ `/` + point] + `#` + reading), never cut
// out of an id.

import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { basename, dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { type Json, type Obj, isEntry, isObj, layout, readToml } from '../native/n3/n3.ts'

const HERE = dirname(fileURLToPath(import.meta.url))
const PACKAGE = dirname(HERE)
const NATIVE = join(PACKAGE, 'native')
const CHECKOUT = dirname(dirname(dirname(PACKAGE)))

type RegRow = { name: string; entry: string; point?: string; default?: string; policy?: string; picks?: string[]; status: string; kind?: string }
type Reading = { name: string; points?: string[]; same_as?: string; value?: Json }
type EntryToml = {
  reading?: Reading[]
  ruling?: { status?: string; kore?: { end?: Obj; default_end?: Obj } }
}
type Point = {
  id: string; entry: string; point: string | null; parameter: string | null; status: string
  decision: string | null; readingIds: string[]
  /** Every reading of the point, by full id: the entry's readings that are of it (a reading with no
   *  `points` is of every point of its entry). readingIds are the decided ones among them. */
  allReadingIds: string[]
  /** The unsettled entries all of whose readings alias this point's (../SCHEMA.md 2.4, "A reading
   *  alias"): their point is this one, decided by its row, so they state it and are no point of their own. */
  aliases: string[]
}
type RunProgram = { id: string; ends?: { facts?: { kind?: Json }; readings?: Json }[] | null; expectation?: { verdict?: string } | null }

// ---------------------------------------------------------------------------------------------------
// The open points.

/** The open points: one per registry row, and one per point of an unsettled entry with no row whose
 *  readings are not all aliases of one row's point. A point is decided where its `status` is the
 *  registry row's "decided"; a point of no row is "no-row", undecided. `read` reads a TOML file
 *  (native/tools/expect.ts passes its own, OPEN_UNDECIDED), and `registry` is the registry's file. */
export function openPoints(
  read: (file: string) => unknown = readToml,
  registry: string = join(CHECKOUT, 'kcore', 'open-points.toml'),
): { points: Point[]; entries: Map<string, EntryToml> } {
  const reg = (read(registry) as { parameter: RegRow[] }).parameter
  const entries = new Map<string, EntryToml>()
  for (const d of readdirSync(join(PACKAGE, 'texts')).sort()) {
    const f = join(PACKAGE, 'texts', d, 'entry.toml')
    if (existsSync(f)) entries.set(`kk:${d}`, read(f) as EntryToml)
  }
  const points: Point[] = []
  const withRow = new Set<string>()
  // Each row's point by the full id of each reading of its entry that is of the point (a reading with
  // no `points` is of every point of its entry), composed as the row's id + `#` + the reading's name.
  const byReadingId = new Map<string, Point>()
  for (const r of reg) {
    withRow.add(r.entry)
    const id = r.point === undefined ? r.entry : `${r.entry}/${r.point}`
    const picks = r.policy !== undefined ? (r.picks ?? []) : r.default !== undefined ? [r.default] : []
    const p: Point = {
      id, entry: r.entry, point: r.point ?? null, parameter: r.name, status: r.status,
      decision: r.policy !== undefined ? `policy ${r.policy}` : r.default ?? null,
      readingIds: picks.map(p => `${id}#${p}`), allReadingIds: [], aliases: [],
    }
    points.push(p)
    for (const rd of entries.get(r.entry)?.reading ?? []) {
      if (r.point === undefined || rd.points === undefined || rd.points.includes(r.point)) {
        byReadingId.set(`${id}#${rd.name}`, p)
        p.allReadingIds.push(`${id}#${rd.name}`)
      }
    }
  }
  // An unsettled entry with readings and no registry row. Where every reading is an alias (`same_as`)
  // of a reading of one row's point, the entry's point is that point (../SCHEMA.md 2.4, "A reading
  // alias": the same claim at the same point, decided by the target's row, the aliasing entry carrying
  // no [default]); it is recorded on the point and is no point of its own. Otherwise its points are the
  // names its readings' `points` list, or the entry itself where no reading names one (../SCHEMA.md 2.4).
  for (const [e, t] of entries) {
    if (withRow.has(e) || t.ruling?.status !== 'unsettled' || (t.reading ?? []).length === 0) continue
    const targets = [...new Set((t.reading ?? []).map(r => (r.same_as === undefined ? undefined : byReadingId.get(r.same_as))))]
    if (targets.length === 1 && targets[0] !== undefined) {
      targets[0].aliases.push(e)
      continue
    }
    const named = [...new Set((t.reading ?? []).flatMap(r => r.points ?? []))].sort()
    for (const p of named.length > 0 ? named : [null]) {
      points.push({ id: p === null ? e : `${e}/${p}`, entry: e, point: p, parameter: null, status: 'no-row', decision: null, readingIds: [], allReadingIds: [], aliases: [] })
    }
  }
  return { points, entries }
}

// ---------------------------------------------------------------------------------------------------
// Reach: the construct-to-point mapping.

type Reach = 'claims-inside' | 'claims-outside-only' | 'claims-unused' | 'unmapped' | 'no-construct'
const REACHES: Reach[] = ['claims-inside', 'unmapped', 'claims-outside-only', 'claims-unused', 'no-construct']

/** n1/NO-CONSTRUCT.toml: per entry, why no construct of a kompiled text carries its point. */
function noConstruct(openEntries: Set<string>): Map<string, string> {
  const rows = readToml<{ entry?: { id: string; reason: string }[] }>(join(HERE, 'NO-CONSTRUCT.toml')).entry ?? []
  const out = new Map<string, string>()
  for (const r of rows) {
    if (typeof r.id !== 'string' || typeof r.reason !== 'string' || r.reason.trim() === '') throw new Error(`NO-CONSTRUCT.toml: an entry needs an id and a reason (${JSON.stringify(r)})`)
    if (!openEntries.has(r.id)) throw new Error(`NO-CONSTRUCT.toml: ${r.id} is the entry of no open point`)
    if (out.has(r.id)) throw new Error(`NO-CONSTRUCT.toml: ${r.id} is listed twice`)
    out.set(r.id, r.reason)
  }
  return out
}

/** n1/INERT.toml: per point id, its kind and why. `no-end-moves`: no reading of it moves an end on any
 *  text inside the boundary. `p3-only` (a8, DECISIONS 12-10, on N1B2): its readings part only on
 *  whether the text has a model, a question of P3, so kore.k takes no choice at it.
 *  `default-adds-nothing` (a8, DECISIONS 12-11, at t770): its decided default adds no sentence to Th_∅,
 *  so every default end is its strict end and no witness can exist, and kore.k has nothing to take;
 *  another reading must instead be shown to move an end: the row names `killer`, a program whose strict
 *  end names the point's entry, and `mutation`, a MUTATIONS.toml mutation taking that reading, once one
 *  is written. The point is met once kink.lock records that mutation killed at that program. */
type InertKind = 'no-end-moves' | 'p3-only' | 'default-adds-nothing'
const INERT_KINDS: InertKind[] = ['no-end-moves', 'p3-only', 'default-adds-nothing']
type Inert = { kind: InertKind; reason: string; killer?: string; mutation?: string }
function inertPoints(pointIds: Set<string>): Map<string, Inert> {
  const rows = readToml<{ point?: { id: string; kind: string; reason: string; killer?: unknown; mutation?: unknown }[] }>(join(HERE, 'INERT.toml')).point ?? []
  const out = new Map<string, Inert>()
  for (const r of rows) {
    if (typeof r.id !== 'string' || typeof r.reason !== 'string' || r.reason.trim() === '') throw new Error(`INERT.toml: a point needs an id and a reason (${JSON.stringify(r)})`)
    if (!INERT_KINDS.includes(r.kind as InertKind)) throw new Error(`INERT.toml: ${r.id}'s kind is one of ${INERT_KINDS.join(', ')}`)
    if (!pointIds.has(r.id)) throw new Error(`INERT.toml: ${r.id} is no open point`)
    if (out.has(r.id)) throw new Error(`INERT.toml: ${r.id} is listed twice`)
    const row: Inert = { kind: r.kind as InertKind, reason: r.reason }
    if (r.kind === 'default-adds-nothing') {
      if (typeof r.killer !== 'string' || r.killer === '') throw new Error(`INERT.toml: ${r.id} is default-adds-nothing and needs a killer, a program id`)
      if (r.mutation !== undefined && (typeof r.mutation !== 'string' || r.mutation === '')) throw new Error(`INERT.toml: ${r.id}'s mutation is a MUTATIONS.toml id`)
      row.killer = r.killer
      if (typeof r.mutation === 'string') row.mutation = r.mutation
    } else if (r.killer !== undefined || r.mutation !== undefined) {
      throw new Error(`INERT.toml: ${r.id}: killer and mutation are written at a default-adds-nothing point alone`)
    }
    out.set(r.id, row)
  }
  return out
}

/** native/kink.lock's [run] verdicts: per mutation id, whether it is killed and the programs that kill it
 *  (its `killer`, and each projection's). */
function lockKills(): Map<string, { status: string; killers: string[] }> {
  type LockRow = { id: string; status: string; killer?: string; projections?: { killer?: string }[] }
  const rows = readToml<{ run?: { mutation?: LockRow[] } }>(join(NATIVE, 'kink.lock')).run?.mutation ?? []
  return new Map(rows.map(r => [r.id, { status: r.status, killers: [...new Set([r.killer, ...(r.projections ?? []).map(p => p.killer)].filter((k): k is string => typeof k === 'string'))] }]))
}

/**
 * n1/SAME-POINT.toml: per K-level entry, the entries that state its point at the KORE level (a K/KORE
 * twin the alias fold does not cover: both entries are points of their own, each with its row). Their
 * claims join the point's reach; nothing else of the point moves (its decision, its witnesses).
 */
function samePoint(openEntries: Set<string>): Map<string, string[]> {
  const rows = readToml<{ tie?: { entry: string; kore_level: string; reason: string }[] }>(join(HERE, 'SAME-POINT.toml')).tie ?? []
  const out = new Map<string, string[]>()
  for (const r of rows) {
    if (typeof r.entry !== 'string' || typeof r.kore_level !== 'string' || typeof r.reason !== 'string' || r.reason.trim() === '') {
      throw new Error(`SAME-POINT.toml: a tie needs an entry, a kore_level and a reason (${JSON.stringify(r)})`)
    }
    if (!openEntries.has(r.entry)) throw new Error(`SAME-POINT.toml: ${r.entry} is the entry of no open point`)
    const dir = r.kore_level.startsWith('kk:') ? r.kore_level.slice('kk:'.length) : ''
    if (dir === '' || !existsSync(join(PACKAGE, 'texts', dir, 'entry.toml'))) throw new Error(`SAME-POINT.toml: ${r.kore_level} is no entry`)
    if (r.kore_level === r.entry) throw new Error(`SAME-POINT.toml: ${r.entry} is tied to itself`)
    const ks = out.get(r.entry) ?? []
    if (ks.includes(r.kore_level)) throw new Error(`SAME-POINT.toml: ${r.entry} and ${r.kore_level} are tied twice`)
    out.set(r.entry, [...ks, r.kore_level])
  }
  return out
}

/** A point's reach and constructs are those of the claims of every entry that states it, given as the
 *  point's own entry first and then its aliasing entries (the same point, read at their texts). Whether
 *  NO-CONSTRUCT.toml lists the point is read of its own entry. */
function reachOf(listed: Map<string, string>): { reach: (entries: string[]) => Reach; claimsReach: (entries: string[]) => Reach; constructsOf: (entries: string[]) => string[]; source: Obj } {
  const n1 = JSON.parse(readFileSync(join(HERE, 'N1.json'), 'utf8')) as { rows: { id: string; entries: string[] }[]; source?: Json }
  const census = JSON.parse(readFileSync(join(HERE, 'REAL-CENSUS.json'), 'utf8')) as { constructs: Record<string, { definitions: number; insideDefinitions: number }>; source?: Json }
  const claims = new Map<string, string[]>()
  for (const r of n1.rows) for (const e of r.entries) (claims.get(`kk:${e}`) ?? claims.set(`kk:${e}`, []).get(`kk:${e}`)!).push(r.id)
  // A row group the census does not count (validity rows `v-`) maps nothing: a claim on it says
  // nothing of whether real output reaches the point. The census's groups are read from the prefixes
  // of its own construct ids (`g-`, `a:`, `h:`, `r:`, and since N1D2 `d:` and `s:`), as corpusn.ts
  // writes them.
  const group = (id: string) => (id.startsWith('g-') ? 'g-' : id.includes(':') ? id.slice(0, id.indexOf(':') + 1) : id)
  const censused = new Set(Object.keys(census.constructs).map(group))
  const claimsOf = (es: string[]) => [...new Set(es.flatMap(e => claims.get(e) ?? []))]
  // What the entries' claims alone give, whether or not NO-CONSTRUCT.toml lists the point (reported
  // beside the listing, so a listed entry whose claims reach inside outputs stays visible).
  const claimsReach = (es: string[]): Reach => {
    const rows = claimsOf(es).filter(r => censused.has(group(r)))
    if (rows.length === 0) return 'unmapped'
    if (rows.some(r => (census.constructs[r]?.insideDefinitions ?? 0) > 0)) return 'claims-inside'
    if (rows.some(r => (census.constructs[r]?.definitions ?? 0) > 0)) return 'claims-outside-only'
    return 'claims-unused'
  }
  const reach = (es: string[]): Reach => (listed.has(es[0]) ? 'no-construct' : claimsReach(es))
  const constructsOf = (es: string[]) => claimsOf(es).filter(r => (census.constructs[r]?.insideDefinitions ?? 0) > 0).sort()
  return { reach, claimsReach, constructsOf, source: { n1: n1.source ?? null, census: census.source ?? null } }
}

// ---------------------------------------------------------------------------------------------------
// Witnesses: programs whose default end rests on the point's decided reading and differs by meaning
// from their strict end (DEEPREVIEW Q23 (a), a8 2026-12-11): a strict open set that names the point's
// entry, or an exact strict finals end beside the [default_end] (EXACT_STRICT_DEFAULT: expect.ts admits
// that form where the two differ by meaning through the binding, or, agreeing, where every parameter
// the defaults record is a naming-only point's at its unnamed decided reading: Q23FIN, below).

type Witness = { program: string; document: string; boundary: string; verdict: string; argued: string | null; run: string; strict: string[]; form: StrictForm | 'naming'; how: 'defaults' | 'readings' }

// Naming alone parts nothing (DEEPREVIEW Q23 (a), ../SCHEMA.md 2.3; Q23SWEEP, a8 2026-12-12). A point
// whose every reading only names the value of an application, or says it has none (value some, none or
// some-or-none), one of them the unnamed reading (the value left unnamed), parts no strict end: the
// list holding the application as the step writes it holds in every model of every reading. Its
// decided default still spells the default end (the value named, against the unnamed list), so a
// control whose [default_end] names the point's parameter beside a strict open set that does not name
// the entry is consistent, and a witness of the point: kore.k's run checks the decided reading (a8,
// 2026-12-12, "Q23 (a) and N1"). That holds where the decided reading is the unnamed one too (a8,
// 2026-12-12, Q23FIN): kore.k must still compute that decision, and not name the value. t90 is left out (its finals are a spelling question, Q10),
// and t207 (hook-carries leaves the text without a model). t290 is in since ENDFIX (lane ENDFIX's reading, 2026-12-12, for a8 to confirm): written-sign
// names which zero a literal of value 0 denotes and rest leaves it unnamed, each a value claim (some), so
// a list that holds the literal as written holds in every model of each reading; how a strict final spells
// a zero is that final's question (Q20), not whether the point parts an end (c1767, its one control
// affected). Whether a control's strict end may leave the
// entry out (one rule from the start, a none reading only at a symbol with no value fixed) is that
// control's argument, checked where its strict end was written (Q23SWEEP); this reads the point alone.
export const UNNAMED_READINGS = new Set(['rest', 'unnamed', 'unnamed-or-none', 'uncovered-rest'])
const NAMING_VALUES = new Set(['some', 'none', 'some-or-none'])
const NOT_NAMING_ONLY = new Set(['kk:t90-float-literal-forms', 'kk:t207-hook-result-sort'])
export const namingOnly = (p: Point, entries: Map<string, EntryToml>): boolean => {
  if (p.parameter === null || NOT_NAMING_ONLY.has(p.entry)) return false
  const rs = (entries.get(p.entry)?.reading ?? []).filter(r => p.point === null || r.points === undefined || r.points.includes(p.point))
  const valueOf = (r: Reading): Json | undefined => (isObj(r.value) ? (p.point === null ? undefined : r.value[p.point]) : r.value)
  return rs.length > 0 && rs.some(r => UNNAMED_READINGS.has(r.name))
    && rs.every(r => { const v = valueOf(r); return typeof v === 'string' && NAMING_VALUES.has(v) })
}

/** The parameters of the decided naming-only points whose decided reading is the unnamed one, each
 *  with that reading (Q23FIN, a8 2026-12-12). A control's [default_end] whose `defaults` records only
 *  such parameters, each at its decided reading, may agree by meaning with an exact strict end
 *  (native/tools/expect.ts, EXACT_STRICT_DEFAULT): its default end spells the unnamed list, which is
 *  the strict end's, and kore.k's run checks that it computes the decision without naming the value. */
export const unnamedNamingParameters = (points: Point[], entries: Map<string, EntryToml>): Map<string, string> =>
  new Map(points.filter(p => p.status === 'decided' && p.parameter !== null && p.decision !== null
    && UNNAMED_READINGS.has(p.decision) && namingOnly(p, entries)).map(p => [p.parameter!, p.decision!]))

const strictBlock = (end: Json | undefined): Obj | undefined => {
  const blocks = (Array.isArray(end) ? end : [end]).filter(isObj)
  return blocks.find(b => b.readings === undefined || (Array.isArray(b.readings) && b.readings.length === 0))
}
const idsOf = (v: Json | undefined): string[] => (typeof v === 'string' ? [v] : Array.isArray(v) ? v.filter((x): x is string => typeof x === 'string') : [])

/** How a program's strict end stands beside its default end: `open`, a strict open set (`strict` its ids);
 *  `exact`, an exact strict `finals` end beside a [default_end] that differs from it by meaning, or
 *  agrees with it where its defaults are naming-only points' unnamed decisions alone
 *  (EXACT_STRICT_DEFAULT, Q23FIN; `strict` is empty). */
type StrictForm = 'open' | 'exact'
type StrictOpen = { program: string; document: string; form: StrictForm; strict: string[]; defaults: string[]; readings: string[]; defaultKind: string | null
  /** An entry's `[ruling.kore.default_end] readings` table (SCHEMA.md 2.3: `{ <parameter> = "<reading>", ... }`),
   *  as [parameter, reading] pairs. Until MAINRUN2 the table was read as a list of reading ids (`readings`
   *  above, which only the list spelling fills), so no entry text was ever found to rest on a decision. */
  readingPairs: [string, string][]
  /** The reading ids under which a [[p3]] record with under = "reading" says the text has no model. */
  p3Readings: string[] }


/** The default end rests on point p's decision through its readings: a reading id it lists that is a
 *  decided one of p, or a `readings` table naming p's parameter at a decided reading of p. */
const restsByReadings = (p: { id: string; parameter: string | null; readingIds: string[] }, s: StrictOpen): boolean =>
  p.readingIds.some(r => s.readings.includes(r))
  || (p.parameter !== null && s.readingPairs.some(([k, v]) => k === p.parameter && p.readingIds.includes(`${p.id}#${v}`)))

/** Every program whose strict end is `open`, or an exact strict `finals` end beside a [default_end]
 *  (a control's only: an entry's [ruling.kore.default_end] stands beside an open end alone), with what
 *  its default end names. */
function strictOpenPrograms(entries: Map<string, EntryToml>): StrictOpen[] {
  const out: StrictOpen[] = []
  const endKind = (o: Obj | undefined) => (o === undefined ? null : Object.keys(o).filter(k => k !== 'defaults' && k !== 'readings').join('|') || null)
  const controls = join(NATIVE, 'controls')
  for (const c of readdirSync(controls).sort()) {
    const f = join(controls, c, 'end.toml')
    if (!existsSync(f)) continue
    const t = readToml<{ end?: Json; default_end?: Obj; p3?: Json }>(f)
    const s = strictBlock(t.end)
    const d = isObj(t.default_end) ? t.default_end : undefined
    // EXACT_STRICT_DEFAULT: an exact strict finals end beside a finals [default_end].
    const exact = s !== undefined && s.finals !== undefined && d !== undefined && d.finals !== undefined
    if (s === undefined || (s.open === undefined && !exact)) continue
    const p3Readings = (Array.isArray(t.p3) ? t.p3 : []).filter(isObj)
      .filter(r => r.under === 'reading' && typeof r.point === 'string' && typeof r.reading === 'string')
      .map(r => `${r.point as string}#${r.reading as string}`)
    out.push({
      program: `native/controls/${c}`, document: `native/controls/${c}/kore-k.toml`, form: exact ? 'exact' : 'open', strict: exact ? [] : idsOf(s.open),
      defaults: d !== undefined && isObj(d.defaults) ? Object.keys(d.defaults) : [], readings: [], readingPairs: [], defaultKind: endKind(d), p3Readings,
    })
  }
  for (const [e, t] of entries) {
    const k = t.ruling?.kore
    if (!isObj(k?.end) || k!.end!.open === undefined) continue
    const d = isObj(k!.default_end) ? k!.default_end : undefined
    const dir = `texts/${e.slice('kk:'.length)}`
    out.push({ program: dir, document: `${dir}/kore-k.toml`, form: 'open', strict: idsOf(k!.end!.open), defaults: [], readings: d !== undefined ? idsOf(d.readings) : [],
      readingPairs: d !== undefined && isObj(d.readings) ? Object.entries(d.readings).filter((x): x is [string, string] => typeof x[1] === 'string') : [],
      defaultKind: endKind(d), p3Readings: [] })
  }
  return out
}

// ---------------------------------------------------------------------------------------------------
// Fired: a coverage document's rules, by label.

function firedByLabel(file: string): { fired: Map<string, Set<string>>; programs: Set<string>; source: Obj } {
  const doc = JSON.parse(readFileSync(file, 'utf8')) as Obj
  const fam = isObj(doc.families) && isObj(doc.families.rules) ? doc.families.rules : null
  if (fam === null || !Array.isArray(fam.items)) throw new Error(`${file}: no families.rules.items (a kink-flow coverage document is expected)`)
  const fired = new Map<string, Set<string>>()
  for (const it of fam.items) {
    if (!isObj(it) || typeof it.label !== 'string' || !Array.isArray(it.fired_by)) continue
    const s = fired.get(it.label) ?? fired.set(it.label, new Set()).get(it.label)!
    for (const p of it.fired_by) if (typeof p === 'string') s.add(p)
  }
  const programs = new Set<string>()
  for (const p of Array.isArray(doc.programs) ? doc.programs : []) if (isObj(p) && typeof p.id === 'string' && p.class === 'comparable') programs.add(p.id)
  return { fired, programs, source: { file: basename(file), k_rust_revision: (doc.k_rust_revision ?? null) as Json, programs: programs.size } }
}

// ---------------------------------------------------------------------------------------------------

function main(): void {
  const args = process.argv.slice(2)
  const opt = (name: string): string | null => { const i = args.indexOf(name); return i < 0 ? null : args[i + 1] ?? null }
  const runFile = args[0]
  if (runFile === undefined || runFile.startsWith('--')) {
    process.stderr.write('usage: n1met.ts RUN.json [--coverage COVERAGE.json] [--out FILE]\n')
    process.exit(2)
  }
  const coverageFile = opt('--coverage')
  const outFile = opt('--out')

  const { points, entries } = openPoints()
  const listed = noConstruct(new Set(points.map(p => p.entry)))
  const inert = inertPoints(new Set(points.map(p => p.id)))
  const { reach, claimsReach, constructsOf, source: reachSource } = reachOf(listed)
  const defaults = readToml<{ default: { parameter: string; labels: string[] }[] }>(join(NATIVE, 'DEFAULTS.toml')).default
  const labelsOf = new Map<string, string[]>()
  for (const d of defaults) labelsOf.set(d.parameter, [...(labelsOf.get(d.parameter) ?? []), ...d.labels])
  const exempt = new Map(readToml<{ exempt: { parameter: string; class: string }[] }>(join(NATIVE, 'DEFAULTS-EXEMPT.toml')).exempt.map(x => [x.parameter, x.class]))
  const boundary = new Map(readToml<{ program: { id: string; verdict: string }[] }>(join(NATIVE, 'BOUNDARY.toml')).program.map(p => [p.id, p.verdict]))
  const run = JSON.parse(readFileSync(runFile, 'utf8')) as Obj
  const runPrograms = new Map((run.programs as unknown as RunProgram[]).map(p => [p.id, p]))
  const verdictOf = (doc: string) => runPrograms.get(doc)?.expectation?.verdict ?? 'not-run'
  const kindsOf = (doc: string) => [...new Set((runPrograms.get(doc)?.ends ?? []).map(e => (typeof e.facts?.kind === 'string' ? e.facts.kind : 'none')))].sort().join('|') || 'none'
  const cov = coverageFile === null ? null : firedByLabel(coverageFile)
  // The reading ids the run's ends record (k-rust's registry readings taken while it ran kore.k: those
  // of kore.k's own text, and those of a host hook kore.k's evaluation reaches), per id the documents.
  const recorded = new Map<string, number>()
  for (const p of runPrograms.values()) {
    const ids = new Set((p.ends ?? []).flatMap(e => idsOf(e.readings)))
    for (const i of ids) recorded.set(i, (recorded.get(i) ?? 0) + 1)
  }

  // The entries that state a point: its own and its aliasing entries. A strict open set names the point
  // where it names any of them.
  const entriesOf = (p: Point) => [p.entry, ...p.aliases]
  // The entries whose claims give a point's reach: those that state it, then the KORE-level entries
  // SAME-POINT.toml ties its own entry to (reach only: they name no point in a strict open set).
  const twins = samePoint(new Set(points.map(p => p.entry)))
  const reachEntriesOf = (p: Point) => [...entriesOf(p), ...(twins.get(p.entry) ?? [])]

  // The witnesses of each point.
  const strictOpen = strictOpenPrograms(entries)
  const witnessesOf = new Map<string, Witness[]>()
  // The strict end differs by meaning from the default end at the point: an open set naming it, or the
  // exact form, whose two ends differ by meaning (EXACT_STRICT_DEFAULT), the difference resting on the
  // decisions its `defaults` names (the clause below).
  const differsAt = (p: Point, s: StrictOpen) => s.form === 'exact' || entriesOf(p).some(e => s.strict.includes(e))
  // A naming-only point's parameter in a control's [default_end] beside a strict open set that does not
  // name the entry (namingOnly above): the default end differs from the strict end by its spelling of
  // the value the decided reading names.
  const naming = new Set(points.filter(p => namingOnly(p, entries)).map(p => p.id))
  // Where the decided reading is the unnamed one, the default end spells the unnamed list, the strict
  // end's own, and is still a witness: kore.k's run checks that it computes the decision without
  // naming the value (Q23FIN, a8 2026-12-12; Q23SWEEP2 had counted it consistent but no witness).
  const namesBeside = (p: Point, s: StrictOpen) => s.form === 'open' && naming.has(p.id) && p.parameter !== null && s.defaults.includes(p.parameter)
  // An exact strict end beside a [default_end] that agrees with it by meaning (expect.ts admits that
  // only where every parameter its defaults records is such a point's, at its unnamed decided
  // reading): its witnesses are of form naming.
  const unnamedNaming = new Set(unnamedNamingParameters(points, entries).keys())
  const exactNaming = (p: Point, s: StrictOpen) => s.form === 'exact' && p.parameter !== null && unnamedNaming.has(p.parameter) && s.defaults.every(d => unnamedNaming.has(d))
  for (const p of points) {
    const ws: Witness[] = []
    for (const s of strictOpen) {
      const form = exactNaming(p, s) ? 'naming' : differsAt(p, s) ? s.form : namesBeside(p, s) ? 'naming' : null
      if (form === null) continue
      const how = p.parameter !== null && s.defaults.includes(p.parameter) ? 'defaults'
        : restsByReadings(p, s) ? 'readings' : null
      if (how === null) continue
      ws.push({ program: s.program, document: s.document, boundary: boundary.get(s.program) ?? 'no-row', verdict: verdictOf(s.document), argued: s.defaultKind, run: kindsOf(s.document), strict: s.strict, form, how })
    }
    witnessesOf.set(p.id, ws)
  }
  // A witness's default end is a decided end and kore.k's run meets it: finals, or a refusal (an
  // entry's ruling that the request has no end; a8 2026-12-10, N1C2). A ticket, an open set or a nomodel
  // beside its P3 record holds without kore.k computing the end; an undetermined end is not ruled a
  // decided end (reported apart, `undeterminedOnly`).
  const DECIDED_ENDS = ['finals', 'refused']
  const counts = (w: Witness) => w.boundary === 'inside' && w.verdict === 'holds' && w.argued !== null && DECIDED_ENDS.includes(w.argued) && w.run === w.argued
  // An inert point owes no witness. At a no-end-moves point a would-be witness inside the boundary
  // contradicts its claim. At a p3-only point an inside program may rest on the decision only where the
  // text has no model under each other reading of the point, a [[p3]] under = "reading" record of that
  // program's: then in every model the end is the default's, and nothing kore.k computes turns on the
  // point (T3: a value claim holds in models only). A missing record is two readings that may both
  // have models and part the end.
  // At a default-adds-nothing point the default end is the strict end everywhere, so a program that
  // names the entry and rests on the decision is no contradiction (its strict end is open on the point
  // where another reading moves it or leaves no model); the point owes instead a mutation taking another
  // reading, killed at the program the row names, whose strict end names the entry. Until kink.lock
  // records that kill the point is unmet, the kill owed.
  const strictByProgram = new Map(strictOpen.map(s => [s.program, s]))
  const kills = lockKills()
  const mutationIds = new Set((readToml<{ mutation?: { id: string }[] }>(join(NATIVE, 'MUTATIONS.toml')).mutation ?? []).map(m => m.id))
  const killOwed = new Map<string, string>()
  for (const p of points) {
    const it = inert.get(p.id)
    if (it === undefined) continue
    const inside = (witnessesOf.get(p.id) ?? []).filter(w => w.boundary === 'inside')
    if (it.kind === 'default-adds-nothing') {
      if (p.allReadingIds.every(r => p.readingIds.includes(r))) throw new Error(`INERT.toml: ${p.id} is listed default-adds-nothing, but it has no reading beside its decision`)
      const k = strictByProgram.get(it.killer!)
      // The killer's strict open set names the entry: an exact strict end names no point, so it is no killer's.
      if (k === undefined || !entriesOf(p).some(e => k.strict.includes(e))) throw new Error(`INERT.toml: ${p.id}'s killer ${it.killer} is no program whose strict open set names the entry`)
      if (it.mutation === undefined) { killOwed.set(p.id, `default-adds-nothing: another reading's move is owed a mutation killed at ${it.killer} (INERT.toml names no mutation)`); continue }
      if (!mutationIds.has(it.mutation)) throw new Error(`INERT.toml: ${p.id}'s mutation ${it.mutation} is no mutation of native/MUTATIONS.toml`)
      const v = kills.get(it.mutation)
      if (v === undefined || v.status !== 'killed' || !v.killers.includes(k.document)) killOwed.set(p.id, `default-adds-nothing: kink.lock records no kill of ${it.mutation} at ${k.document} (${v === undefined ? 'no verdict' : `${v.status}${v.killers.length > 0 ? ` by ${v.killers.join(', ')}` : ''}`})`)
      continue
    }
    if (it.kind === 'no-end-moves') {
      if (inside.length > 0) throw new Error(`INERT.toml: ${p.id} is listed inert, but ${inside.map(w => w.program).join(', ')} inside the boundary name its entry and rest on its decision`)
      continue
    }
    const others = p.allReadingIds.filter(r => !p.readingIds.includes(r))
    if (others.length === 0) throw new Error(`INERT.toml: ${p.id} is listed p3-only, but it has no reading beside its decision`)
    for (const w of inside) {
      const recorded = strictByProgram.get(w.program)?.p3Readings ?? []
      const missing = others.filter(r => !recorded.includes(r))
      if (missing.length > 0) throw new Error(`INERT.toml: ${p.id} is listed p3-only, but ${w.program} inside the boundary rests on its decision and has no [[p3]] under = "reading" record for ${missing.join(', ')}`)
    }
  }
  const firedAt = (p: Point, w: Witness): boolean | null => {
    if (cov === null || p.parameter === null) return null
    if (!cov.programs.has(w.document)) return null
    const labels = labelsOf.get(p.parameter) ?? []
    if (labels.length === 0) return null
    return labels.some(l => cov.fired.get(l)?.has(w.document) ?? false)
  }

  // Each point's row.
  type Row = Obj & { id: string; reach: Reach; inDenominator: boolean; decided: boolean; taken: string | null; witnessed: number; met: boolean; unmet: string[] }
  const rows: Row[] = points.map(p => {
    const r = reach(reachEntriesOf(p))
    const decided = p.status === 'decided'
    const taken = p.parameter === null ? null : labelsOf.has(p.parameter) ? 'defaults' : exempt.has(p.parameter) ? `exempt:${exempt.get(p.parameter)}` : null
    const ws = witnessesOf.get(p.id) ?? []
    const good = ws.filter(counts)
    const needsWitness = taken === 'defaults' && !inert.has(p.id)
    const p3Only = inert.get(p.id)?.kind === 'p3-only'
    const addsNothing = inert.get(p.id)?.kind === 'default-adds-nothing'
    const unmet: string[] = []
    if (!decided) unmet.push(p.status === 'no-row' ? 'no registry row (undecided)' : `registry row ${p.status}`)
    // A p3-only point is no choice of kore.k's: decided suffices. A default-adds-nothing point's default
    // is no sentence for a rule to take: decided, and the kill of another reading, suffice.
    if (decided && taken === null && !p3Only && !addsNothing) unmet.push('decided, but neither DEFAULTS.toml nor DEFAULTS-EXEMPT.toml names its parameter')
    if (killOwed.has(p.id)) unmet.push(killOwed.get(p.id)!)
    if (needsWitness && good.length === 0) unmet.push(ws.length === 0 ? 'no program whose default end rests on the decision and differs by meaning from its strict end (a strict open set naming the entry, an exact strict end, or a naming-only point\'s parameter in a control\'s [default_end])' : 'no witness inside the boundary whose decided default end (finals or refused) kore.k meets')
    const fired = good.map(w => firedAt(p, w))
    return {
      id: p.id, entry: p.entry, point: p.point, parameter: p.parameter, status: p.status, decision: p.decision, aliases: p.aliases,
      ...(twins.has(p.entry) ? { koreLevel: twins.get(p.entry)! } : {}),
      reach: r, inDenominator: r === 'claims-inside' || r === 'unmapped', realConstructs: constructsOf(reachEntriesOf(p)).slice(0, 5),
      ...(r === 'no-construct' ? { noConstruct: listed.get(p.entry)!, claimsReach: claimsReach(reachEntriesOf(p)) } : {}),
      ...(inert.get(p.id)?.kind === 'no-end-moves' ? { inert: inert.get(p.id)!.reason } : {}),
      ...(p3Only ? { p3Only: inert.get(p.id)!.reason } : {}),
      ...(addsNothing ? { defaultAddsNothing: { reason: inert.get(p.id)!.reason, killer: inert.get(p.id)!.killer!, mutation: inert.get(p.id)!.mutation ?? null, killShown: !killOwed.has(p.id) } } : {}),
      decided, taken, witnessed: good.length, witnessesAnywhere: ws.length,
      witnessesBy: Object.fromEntries([...new Set(ws.map(w => `${w.boundary}:${w.verdict}:${w.argued ?? 'none'}`))].sort().map(k => [k, ws.filter(w => `${w.boundary}:${w.verdict}:${w.argued ?? 'none'}` === k).length])),
      // Inside programs that hold, none of them at a decided end (finals or refused) kore.k computes.
      witnessedUndecidedOnly: good.length === 0 && ws.some(w => w.boundary === 'inside' && w.verdict === 'holds'),
      witnessExamples: good.slice(0, 3).map(w => w.program),
      // Counting witnesses by the strict end's form: a point met only through exact strict ends
      // (EXACT_STRICT_DEFAULT) is listed apart in the report.
      witnessedByForm: { open: good.filter(w => w.form === 'open').length, exact: good.filter(w => w.form === 'exact').length, naming: good.filter(w => w.form === 'naming').length },
      witnessesAnywhereNaming: ws.filter(w => w.form === 'naming').length,
      undeterminedOnly: needsWitness && good.length === 0 && ws.some(w => w.boundary === 'inside' && w.verdict === 'holds' && w.argued === 'undetermined' && w.run === 'undetermined'),
      // Where a witness is owed and none counts: every program whose strict open set names the point or
      // whose default end rests on its decision, with the clauses it fails (none: it is a witness that
      // does not count, by its boundary, its run or its argued kind).
      ...(needsWitness && good.length === 0 ? { near: strictOpen.flatMap(s => {
        const names = differsAt(p, s) || namesBeside(p, s)
        const rests = (p.parameter !== null && s.defaults.includes(p.parameter)) || restsByReadings(p, s)
        if (!names && !rests) return []
        const w = { boundary: boundary.get(s.program) ?? 'no-row', verdict: verdictOf(s.document), argued: s.defaultKind, run: kindsOf(s.document) }
        const fails = [...(names ? [] : ['strict open set lacks the entry, the strict end is not exact, and the point is not naming-only']), ...(rests ? [] : ['default end does not rest on the decision']),
          ...(w.boundary === 'inside' ? [] : [`boundary ${w.boundary}`]), ...(w.argued !== null && DECIDED_ENDS.includes(w.argued) ? [] : [`argued ${w.argued ?? 'none'}`]),
          ...(w.run === w.argued ? [] : [`run ${w.run}`]), ...(w.verdict === 'holds' ? [] : [`verdict ${w.verdict}`])]
        return [{ program: s.program, form: s.form, fails }]
      }) } : {}),
      firedChecked: fired.filter(f => f !== null).length, firedYes: fired.filter(f => f === true).length,
      runReadingDocuments: p.readingIds.reduce((a, i) => a + (recorded.get(i) ?? 0), 0),
      met: unmet.length === 0, unmet,
    }
  })
  const den = rows.filter(r => r.inDenominator)
  const tier = (rs: Row[]) => ({
    points: rs.length, decided: rs.filter(r => r.decided).length,
    taken: rs.filter(r => r.decided && r.taken !== null).length,
    met: rs.filter(r => r.met).length,
    inert: rs.filter(r => r.met && typeof r.inert === 'string').length,
    p3Only: rs.filter(r => r.met && typeof r.p3Only === 'string').length,
    addsNothing: rs.filter(r => r.met && isObj(r.defaultAddsNothing)).length,
  })
  const byReach: Obj = {}
  for (const k of REACHES) byReach[k] = tier(rows.filter(r => r.reach === k)) as unknown as Json

  // Consistency of strict sets with default ends: a parameter a default end rests on whose entry the
  // strict open set does not name (the full dependency set, DECISIONS 12-10), and an id of a strict
  // open set that is no open point's entry.
  const byParameter = new Map(points.filter(p => p.parameter !== null).map(p => [p.parameter!, p]))
  const openEntries = new Set(points.flatMap(entriesOf))
  const defaultsNotInStrict: Obj[] = []
  const strictNotOpen: Obj[] = []
  for (const s of strictOpen) {
    if (s.form === 'exact') continue
    // A naming-only point's parameter beside a strict set that does not name it is consistent (namingOnly).
    const missing = s.defaults.filter(d => { const p = byParameter.get(d); return p !== undefined && !entriesOf(p).some(e => s.strict.includes(e)) && !naming.has(p.id) })
    if (missing.length > 0) defaultsNotInStrict.push({ program: s.program, boundary: boundary.get(s.program) ?? 'no-row', parameters: missing, strict: s.strict })
    const unknownParams = s.defaults.filter(d => !byParameter.has(d))
    const notOpen = s.strict.filter(i => !openEntries.has(i))
    if (notOpen.length > 0 || unknownParams.length > 0) strictNotOpen.push({ program: s.program, idsNotOpenPoints: notOpen, defaultsNotRegistryRows: unknownParams })
  }

  // The strict-end question: what kore.k's no-hypothesis run answers on every program whose strict
  // end is open. Where the program states a default end, its no-hypothesis document is that end's.
  const exactPrograms = strictOpen.filter(s => s.form === 'exact')
  const strictRows = strictOpen.filter(s => s.form === 'open').map(s => ({ program: s.program, boundary: boundary.get(s.program) ?? 'no-row', hasDefaultEnd: s.defaultKind !== null, documentEnd: s.defaultKind ?? 'open', run: kindsOf(s.document), verdict: verdictOf(s.document) }))
  const tally = (f: (x: (typeof strictRows)[number]) => string) => { const o: Record<string, number> = {}; for (const x of strictRows) o[f(x)] = (o[f(x)] ?? 0) + 1; return o }
  const openAnswers = [...runPrograms.values()].filter(p => (p.ends ?? []).some(e => e.facts?.kind === 'open-point')).map(p => p.id)

  // Fired against named, per program the coverage document ran: the points whose choice rule fired
  // beside the entries the strict set names.
  // The entries whose choice rule fired in every program the coverage document ran: their firing says
  // nothing about one program (a decided default kore.k computes wherever the form is read).
  const firedVsNamed: Obj[] = []
  const firedEverywhere: string[] = []
  if (cov !== null) {
    // A point's own entry stands for it in `firedEverywhere` and `firedNotNamed`; an aliasing entry a
    // strict set names counts as naming its point, fired where the point's rule fired.
    const firedEntriesAt = (doc: string) => [...new Set(points.filter(p => p.parameter !== null && (labelsOf.get(p.parameter) ?? []).some(l => cov.fired.get(l)?.has(doc) ?? false)).map(p => p.entry))].sort()
    const aliasesOfEntry = new Map<string, string[]>()
    for (const p of points) aliasesOfEntry.set(p.entry, [...(aliasesOfEntry.get(p.entry) ?? []), ...p.aliases])
    const all = [...cov.programs].map(firedEntriesAt)
    if (all.length > 0) for (const e of all[0]) if (all.every(a => a.includes(e))) firedEverywhere.push(e)
    for (const s of strictOpen) {
      if (s.form === 'exact' || !cov.programs.has(s.document)) continue
      const firedEntries = firedEntriesAt(s.document)
      const fired = new Set(firedEntries.flatMap(e => [e, ...(aliasesOfEntry.get(e) ?? [])]))
      const names = (e: string) => [e, ...(aliasesOfEntry.get(e) ?? [])].some(i => s.strict.includes(i))
      firedVsNamed.push({
        program: s.program, strict: s.strict, defaults: s.defaults,
        namedFired: s.strict.filter(i => fired.has(i)),
        namedNotFired: s.strict.filter(i => !fired.has(i)),
        firedNotNamed: firedEntries.filter(i => !names(i) && !firedEverywhere.includes(i)),
      })
    }
  }

  const n1 = tier(den)
  const report: Obj = {
    n1met: 'N1, open meaning decisions met by real compiler output (n1/README.md, "N1: open points met")',
    source: {
      run: { file: basename(runFile), k_rust_revision: (run.k_rust_revision ?? null) as Json },
      coverage: cov === null ? null : cov.source, reach: reachSource,
    },
    definition: {
      openPoint: 'a registry row of kcore/open-points.toml, or a point of an unsettled entry with readings and no row; an unsettled entry whose readings all alias (same_as) one row\'s point states that point and is no point of its own',
      denominator: 'open points whose entry claims a construct some inside reference output uses (claims-inside), plus those whose entry claims no construct (unmapped: reach unknown, counted); an entry n1/NO-CONSTRUCT.toml lists is out of it (no-construct: no construct of a kompiled text carries its point, for the reason the table states)',
      met: 'decided (registry row decided) and taken (DEFAULTS.toml cites its parameter, or DEFAULTS-EXEMPT.toml exempts it; a point INERT.toml lists p3-only is no choice of kore.k\'s and needs neither taken nor witnessed; a point it lists default-adds-nothing needs neither, and instead kink.lock\'s record of the mutation the row names, taking another reading, killed at the program the row names, whose strict end names the entry) and, where DEFAULTS.toml cites it, witnessed: a program inside the boundary whose default end rests on the decision (defaults names the parameter, or readings a decided reading id) and differs by meaning from its strict end (its strict open set names the entry, or its strict end is exact finals beside the default end, which expect.ts admits only where the two differ by meaning: DEEPREVIEW Q23 (a); or the point is naming-only, every reading only naming the value or saying there is none, one of them unnamed, and a control\'s [default_end] names its parameter beside a strict open set that does not name the entry, or beside an exact strict end it agrees with where every parameter it records is such a point\'s at its unnamed decided reading: a8 2026-12-12, "Q23 (a) and N1", Q23FIN), and whose default document holds, at a decided end kore.k computes (finals or refused); a point n1/INERT.toml lists (no reading moves an end on any text inside the boundary, argued per point) owes no witness and is counted met, apart as inert',
    },
    openPoints: {
      total: rows.length, byStatus: Object.fromEntries([...new Set(rows.map(r => r.status))].map(s => [s, rows.filter(r => r.status === s).length])),
      aliasingEntries: Object.fromEntries(points.flatMap(p => p.aliases.map(a => [a, p.id]))),
    },
    byReach,
    n1: { ...n1, unmet: n1.points - n1.met },
    metOnlyByNaming: rows.filter(r => r.met && (r.witnessedByForm as { open: number }).open === 0 && (r.witnessedByForm as { exact: number }).exact === 0 && (r.witnessedByForm as { naming: number }).naming > 0).map(r => ({ id: r.id, parameter: r.parameter, witnesses: r.witnessExamples as Json })) as unknown as Json,
    namingOnlyPoints: [...naming].sort(),
    metOnlyByExact: rows.filter(r => r.met && (r.witnessedByForm as { open: number }).open === 0 && (r.witnessedByForm as { exact: number }).exact > 0).map(r => ({ id: r.id, parameter: r.parameter, witnesses: r.witnessExamples as Json })) as unknown as Json,
    unmet: den.filter(r => !r.met).map(r => ({ id: r.id, parameter: r.parameter, reach: r.reach, unmet: r.unmet, witnessesBy: r.witnessesBy as Json })) as unknown as Json,
    unmetOutsideDenominator: rows.filter(r => !r.inDenominator && !r.met).map(r => ({ id: r.id, reach: r.reach, unmet: r.unmet })) as unknown as Json,
    consistency: { defaultsNotInStrict: defaultsNotInStrict as unknown as Json, strictNotOpen: strictNotOpen as unknown as Json },
    strictEnd: {
      note: 'kore.k has no run that withholds a decided default: the no-hypothesis run computes each one (native/README.md (d), KDEFAULTS), so a program with a default end runs only that end, and no run compares a strict open set',
      programs: strictRows.length, withDefaultEnd: strictRows.filter(x => x.hasDefaultEnd).length,
      exactBesideDefault: exactPrograms.map(s => s.program),
      byRunKind: tally(x => x.run), byVerdict: tally(x => x.verdict), byBoundary: tally(x => x.boundary),
      openAnswersInRun: openAnswers,
    },
    firedEverywhere,
    firedVsNamed: firedVsNamed as unknown as Json,
    rows: rows as unknown as Json,
  }
  if (outFile !== null) writeFileSync(outFile, layout(report))

  const t = (o: { points: number; decided: number; taken: number; met: number; inert: number; p3Only: number; addsNothing: number }) => `${o.points} points, ${o.decided} decided, ${o.taken} taken, ${o.met} met (${o.inert} inert, ${o.p3Only} p3-only, ${o.addsNothing} default-adds-nothing)`
  const lines = [
    `n1met: run ${basename(runFile)} (k-rust ${String(run.k_rust_revision ?? '?')})${cov === null ? '' : `; coverage ${cov.source.file} (${cov.programs.size} comparable programs)`}`,
    `open points: ${rows.length} (` + Object.entries((report.openPoints as Obj).byStatus as Obj).map(([k, v]) => `${k} ${v}`).join(', ') + `); aliasing entries folded into their target's point: ${points.reduce((a, p) => a + p.aliases.length, 0)}`
      + (points.some(p => p.aliases.length > 0) ? ` (${points.filter(p => p.aliases.length > 0).map(p => `${p.aliases.join(', ')} -> ${p.id}`).join('; ')})` : ''),
    ...REACHES.map(k => `  ${k}: ${t(byReach[k] as never)}`),
    `N1: ${n1.points - n1.met} unmet of ${n1.points} in the denominator (claims-inside + unmapped): ${t(n1)}`,
    ...den.filter(r => !r.met).map(r => `  ${r.id}${r.parameter === null ? '' : ` (${r.parameter})`} [${r.reach}]: ${r.unmet.join('; ')}`
      + (r.witnessesAnywhere > 0 ? ` (witnesses elsewhere: ${Object.entries(r.witnessesBy as Obj).map(([k, v]) => `${k} ${String(v)}`).join(', ')})` : '')),
    `exact strict ends beside a default end (EXACT_STRICT_DEFAULT): ${exactPrograms.length} programs; points met only through them: ${rows.filter(r => r.met && (r.witnessedByForm as { open: number }).open === 0 && (r.witnessedByForm as { exact: number }).exact > 0).map(r => r.id).join(', ') || 'none'}`,
    `naming-only points (Q23 (a)): ${naming.size}; programs witnessing them through a control's [default_end] beside a strict set that does not name the entry: ${new Set(rows.flatMap(r => (witnessesOf.get(r.id) ?? []).filter(w => w.form === 'naming').map(w => w.program))).size}; points met only through them: ${rows.filter(r => r.met && (r.witnessedByForm as { open: number }).open === 0 && (r.witnessedByForm as { exact: number }).exact === 0 && (r.witnessedByForm as { naming: number }).naming > 0).map(r => r.id).join(', ') || 'none'}`,
    `strict ends: ${strictRows.length} programs state a strict open end, ${strictRows.filter(x => x.hasDefaultEnd).length} with a default end; no-hypothesis runs: ` + Object.entries(tally(x => x.run)).map(([k, v]) => `${k} ${v}`).join(', ') + `; open answers anywhere in the run: ${openAnswers.length}`,
    `undetermined: ${den.filter(r => r.undeterminedOnly === true).length} unmet points whose only inside holding program argues an undetermined end${den.some(r => r.undeterminedOnly === true) ? ` (${den.filter(r => r.undeterminedOnly === true).map(r => r.id).join(', ')})` : ''}`,
    `consistency: ${defaultsNotInStrict.length} programs whose default end rests on a parameter whose entry the strict open set does not name; ${strictNotOpen.length} with a strict id or a defaults key that is no open point`,
    ...(cov === null ? [] : [
      `fired (coverage): witnesses checked ${rows.reduce((a, r) => a + (r.firedChecked as number), 0)}, whose choice rule fired ${rows.reduce((a, r) => a + (r.firedYes as number), 0)} (points with a checked witness ${rows.filter(r => (r.firedChecked as number) > 0).length}, with a fired one ${rows.filter(r => (r.firedYes as number) > 0).length})`,
      `  fired in every program ran (no evidence of one program's reach): ${firedEverywhere.join(', ') || 'none'}`,
      `  per strict-open program: ${firedVsNamed.length} ran; named and fired ${firedVsNamed.reduce((a, x) => a + (x.namedFired as string[]).length, 0)}, named not fired ${firedVsNamed.reduce((a, x) => a + (x.namedNotFired as string[]).length, 0)}, fired not named (apart from those) ${firedVsNamed.reduce((a, x) => a + (x.firedNotNamed as string[]).length, 0)}`,
    ]),
  ]
  process.stdout.write(lines.join('\n') + '\n')
}

if (isEntry(import.meta)) main()
