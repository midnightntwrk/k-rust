// The excerpt of a kompiled entry, its `kore.txt` (SCHEMA.md, the `kompile.txt`, `kore.txt` row),
// computed from the cached `definition.kore` through the k-rust napi binding. No KORE text is
// parsed, printed, compared or rewritten here: the binding reads every text, prints every
// sentence and decides every equality, and this script selects and routes its answers.
//
//   bun tools/excerpt.ts check [ENTRY...]   every committed kore.txt, or the named entries'
//   bun tools/excerpt.ts write ENTRY...     an entry with no kore.txt; writes ENTRY's kore.txt
//
// ENTRY is an entry id (`t409-priority-not-numeral`, `kk:` allowed). The binding is the
// directory `K_RUST_NAPI` names (crates/k-rust-napi of a checkout whose `dist/` and native
// module are built), else this checkout's crates/k-rust-napi. It never kompiles.
//
// Inputs. An entry's row of kompiled.toml gives its cache key; its definition is
// /artifacts/kk-kompiled/<pin>/<key>/definition.kore (`KK_KOMPILED` moves the root), checked
// against the row's definition_kore_sha256 before it is read. The empty module is the row
// `empty-module`, located the same way; its row also carries the module's text, so its
// file_sha256 and key are checked here. A missing row or cache entry is an error naming it.
//
// The excerpt. The main module of a kompiled text is its last module. A sentence of it is in
// the excerpt when
//   (1) its Source attribute's string does not hold the path `/include/kframework/builtin/`,
//       K's builtin include directory (the binding gives the attribute's string as kompile
//       writes it, `Source(PATH)`; a sentence with no Source passes (1)), and
//   (2) no sentence of the empty module's main module is equal to it, by koreSentencesEqual
//       with the Source and Location attributes dropped (generated variables renumbered).
// Each selected sentence follows a line `//@ N`, where N is the sentence's index among the
// main module's sentences as the binding lists them, plus one: tools/case.py, which wrote the
// frozen files, counted the module's lines grouped into sentences with the `module` line as
// group 0 (and `endmodule` last), so its index of a sentence is the binding's `index` + 1.
// So `//@ 298` marks the sentence a k-rust-kore listing numbers #297.
//
// Write mode prints each selected sentence with printKoreSentence, Source and Location
// dropped and generated variables renumbered, after its `//@ N` line. It writes only where the
// entry has no kore.txt and its row says `excerpt = "tools/excerpt.ts"`: that field is what
// tells a file this script wrote from a frozen one.
//
// Check mode, per committed kore.txt:
//   - a row with `excerpt = "tools/excerpt.ts"`: the file must equal, byte for byte, what
//     write mode prints now;
//   - any other (a frozen file tools/case.py wrote, which is never rewritten): the file is read
//     with parseKoreSentences. A file the binding does not read is `refused`. Its comments
//     classify it: a `//@ N` line (N decimal) is an index marker, a `//@ definition.kore:L` or
//     `//@ definition.kore:L-M` line is a line quote; `// rule` and `// claim` lines, and the
//     comments kompile writes after a sentence on its last line (`// subsort`), are ignored,
//     and any other comment fails the file. A file with line quotes is `quote-form`, and one
//     with no marker at all is `unmarked` (both made by hand): neither is an excerpt, and
//     neither is checked. An index-form file passes when each sentence follows exactly one
//     index marker, and its sentences, in order, are the selection's: the same number, each N
//     the selected sentence's, each koreSentencesEqual to it. The form is read before the cache
//     is, so a hand-made file needs no row.
// kompile orders the disjuncts of an [owise] premise by the absolute path of the text it kompiles
// (SCHEMA.md, kore.txt), so a frozen file written from a kompile in another directory than the
// cache's differs there in operand order only. A frozen file's sentence is therefore compared
// after orderConnectiveOperands on both sides (KB-6): \and and \or are associative and
// commutative, so ordering their operands keeps each sentence's theory, and the comparison
// identifies only sentences with the same theory. The files are never rewritten. The selection
// and the files this script writes compare by koreSentencesEqual alone.
// The status is 1 when an entry fails or its row or cache entry is missing, else 0; `refused`,
// `quote-form` and `unmarked` entries are reported as such and never counted as passed.
import { createHash } from 'node:crypto'
import { createRequire } from 'node:module'
import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import type {
  KoreSentence,
  KoreSentenceSequence,
  KoreSentencePrintOptions,
  LocatedKoreSentence,
} from '../../../../crates/k-rust-napi/typescript/index.ts'

export const SOURCE = "org'Stop'kframework'Stop'attributes'Stop'Source"
export const LOCATION = "org'Stop'kframework'Stop'attributes'Stop'Location"
export const DROP = [SOURCE, LOCATION]
export const BUILTIN = '/include/kframework/builtin/'
export const WRITER = 'tools/excerpt.ts'
const EMPTY_MODULE = 'empty-module'

export const PACKAGE = dirname(dirname(fileURLToPath(import.meta.url)))

type Binding = {
  KoreDefinition: {
    parse(source: string): { moduleNames(): string[]; sentences(filter?: { module?: string; kind?: string }): LocatedKoreSentence[] }
  }
  parseKoreSentences(source: string): KoreSentenceSequence
  koreSentenceAttributeString(sentence: KoreSentence, key: string): string | null
  printKoreSentence(sentence: KoreSentence, options?: KoreSentencePrintOptions): string
  koreSentencesEqual(left: KoreSentence, right: KoreSentence, dropAttributes?: string[]): boolean
  orderConnectiveOperands(sentence: KoreSentence): KoreSentence
}

export function loadBinding(): Binding {
  const dir = process.env.K_RUST_NAPI ?? join(PACKAGE, '..', '..', '..', 'crates', 'k-rust-napi')
  const index = join(dir, 'dist', 'index.js')
  if (!existsSync(index)) throw new Error(`no built binding at ${index} (set K_RUST_NAPI to a built crates/k-rust-napi)`)
  const b = createRequire(import.meta.url)(index) as Partial<Binding>
  for (const name of ['KoreDefinition', 'parseKoreSentences', 'koreSentenceAttributeString', 'printKoreSentence', 'koreSentencesEqual', 'orderConnectiveOperands'] as const) {
    if (b[name] === undefined) throw new Error(`the binding at ${dir} lacks ${name} (KB-1 to KB-6)`)
  }
  return b as Binding
}

export type Row = {
  id: string
  dir?: string
  key: string
  command: string
  files: string[]
  file_sha256: string[]
  exit: number
  definition_kore_sha256: string
  backend: string
  text?: string
  excerpt?: string
}

/** `rows` holds each id's row by id alone (kompiled.toml's header): its one row, or its haskell row where it has two. */
export type Manifest = { pin: string; rows: Map<string, Row>; byBackend: Map<string, Row> }

export function readManifest(path = join(PACKAGE, 'kompiled.toml')): Manifest {
  const doc = Bun.TOML.parse(readFileSync(path, 'utf8')) as { pin: string; entry: Row[] }
  const byBackend = new Map<string, Row>()
  for (const row of doc.entry) {
    // The row's backend is its command's --backend (plumbing over the command line, a TOML string).
    const args = row.command.split(' ')
    const stated = args[args.indexOf('--backend') + 1]
    if (args.indexOf('--backend') < 0 || row.backend !== stated) throw new Error(`kompiled.toml row ${row.id}: backend ${JSON.stringify(row.backend)} is not its command's --backend`)
    const key = `${row.id}\u0000${row.backend}`
    if (byBackend.has(key)) throw new Error(`kompiled.toml: two rows for ${row.id} at backend ${row.backend}`)
    byBackend.set(key, row)
  }
  const rows = new Map<string, Row>()
  for (const row of doc.entry) {
    const other = rows.get(row.id)
    if (other === undefined || row.backend === 'haskell') rows.set(row.id, row)
    else if (other.backend !== 'haskell') throw new Error(`kompiled.toml: ${row.id} has two rows and no haskell row`)
  }
  return { pin: doc.pin, rows, byBackend }
}

/** An entry's row at a backend, by (id, backend). */
export function backendRow(manifest: Manifest, id: string, backend: string): Row | undefined {
  return manifest.byBackend.get(`${id}\u0000${backend}`)
}

const sha256 = (data: string | Buffer) => createHash('sha256').update(data).digest('hex')

/** The cache key rule of kompiled.toml's header: the command line, then each file's hash, one per line. */
export function cacheKey(row: Row): string {
  return sha256([row.command, ...row.file_sha256].map(line => line + '\n').join(''))
}

export class MissingCache extends Error {}

export function definitionPath(manifest: Manifest, row: Row): string {
  const root = process.env.KK_KOMPILED ?? '/artifacts/kk-kompiled'
  return join(root, manifest.pin, row.key, 'definition.kore')
}

/** The row's definition.kore, after checking its hash (and, for the empty module, its key). */
export function readDefinition(manifest: Manifest, row: Row): string {
  if (row.exit !== 0) throw new Error(`kompiled.toml row ${row.id}: exit ${row.exit}, no definition`)
  if (row.text !== undefined) {
    if (row.files.length !== 1 || sha256(row.text) !== row.file_sha256[0]) throw new Error(`kompiled.toml row ${row.id}: text is not file_sha256`)
    if (cacheKey(row) !== row.key) throw new Error(`kompiled.toml row ${row.id}: key is not the key rule's`)
  }
  const path = definitionPath(manifest, row)
  if (!existsSync(path)) throw new MissingCache(`kompiled.toml row ${row.id}: no cache entry ${path}`)
  const text = readFileSync(path)
  if (sha256(text) !== row.definition_kore_sha256) throw new Error(`kompiled.toml row ${row.id}: ${path} is not definition_kore_sha256`)
  return text.toString('utf8')
}

function mainModuleSentences(b: Binding, text: string): LocatedKoreSentence[] {
  const definition = b.KoreDefinition.parse(text)
  const modules = definition.moduleNames()
  const located = definition.sentences({ module: modules[modules.length - 1] })
  located.forEach((s, i) => {
    if (s.index !== i) throw new Error(`the binding listed the main module's sentence ${i} with index ${s.index}`)
  })
  return located
}

export type Selected = { n: number; sentence: KoreSentence }

/** The empty module's main-module sentences, by kind (equal sentences have one kind). */
export type Base = Map<string, KoreSentence[]>

export function emptyBase(b: Binding, manifest: Manifest): Base {
  const row = manifest.rows.get(EMPTY_MODULE)
  if (!row) throw new MissingCache(`kompiled.toml has no row ${EMPTY_MODULE}`)
  const base: Base = new Map()
  for (const s of mainModuleSentences(b, readDefinition(manifest, row))) {
    const list = base.get(s.sentence.tag) ?? []
    list.push(s.sentence)
    base.set(s.sentence.tag, list)
  }
  return base
}

export function fromBuiltin(b: Binding, sentence: KoreSentence): boolean {
  const source = b.koreSentenceAttributeString(sentence, SOURCE)
  return source !== null && source.includes(BUILTIN)
}

export function select(b: Binding, definition: string, base: Base): Selected[] {
  const out: Selected[] = []
  for (const s of mainModuleSentences(b, definition)) {
    if (fromBuiltin(b, s.sentence)) continue
    if ((base.get(s.sentence.tag) ?? []).some(e => b.koreSentencesEqual(s.sentence, e, DROP))) continue
    out.push({ n: s.index + 1, sentence: s.sentence })
  }
  return out
}

export function render(b: Binding, selected: Selected[]): string {
  return selected.map(s => `//@ ${s.n}\n${b.printKoreSentence(s.sentence, { dropAttributes: DROP, renumberGenerated: true })}\n`).join('')
}

export type Verdict =
  | { status: 'pass'; sentences: number }
  | { status: 'fail'; reason: string }
  | { status: 'quote-form'; quotes: number }
  | { status: 'unmarked'; sentences: number }
  | { status: 'refused'; reason: string }
  | { status: 'missing-cache'; reason: string }

const isDecimal = (s: string) => s.length > 0 && [...s].every(c => c >= '0' && c <= '9')

/** A comment the binding hands back, by its exact text. */
function commentKind(text: string): 'index' | 'quote' | 'ignored' | 'other' {
  if (text.startsWith('//@ ')) {
    const rest = text.slice(4)
    if (isDecimal(rest)) return 'index'
    if (rest.startsWith('definition.kore:')) return 'quote'
    return 'other'
  }
  if (text.startsWith('// rule ') || text.startsWith('// claim ')) return 'ignored'
  return 'other'
}

/** A frozen kore.txt's form: an excerpt (its sentences and their `//@ N`) or a verdict. */
export function classify(b: Binding, file: string): { seq: KoreSentenceSequence; ns: number[] } | Verdict {
  let seq: KoreSentenceSequence
  try {
    seq = b.parseKoreSentences(file)
  } catch (e) {
    return { status: 'refused', reason: String((e as Error).message ?? e).split('\n')[0] }
  }
  const markers: { line: number; n: number }[] = []
  let quotes = 0
  const lastLines = new Set(seq.sentences.map(s => s.span.endLine))
  for (const c of seq.comments) {
    const kind = commentKind(c.text)
    if (lastLines.has(c.startLine)) {
      if (kind === 'index' || kind === 'quote') return { status: 'fail', reason: `line ${c.startLine}: a marker after a sentence on its line` }
      continue
    }
    if (kind === 'quote') quotes++
    else if (kind === 'index') markers.push({ line: c.startLine, n: Number(c.text.slice(4)) })
    else if (kind === 'other') return { status: 'fail', reason: `line ${c.startLine}: a comment that is no marker and no \`// rule\` or \`// claim\` line` }
  }
  if (quotes > 0) {
    if (markers.length > 0) return { status: 'refused', reason: `${quotes} line quotes beside ${markers.length} index markers` }
    return { status: 'quote-form', quotes }
  }
  if (markers.length === 0) return { status: 'unmarked', sentences: seq.sentences.length }
  let m = 0
  let previousEnd = 0
  const ns: number[] = []
  for (const [k, s] of seq.sentences.entries()) {
    const before = []
    while (m < markers.length && markers[m].line < s.span.startLine) {
      if (markers[m].line <= previousEnd) return { status: 'fail', reason: `line ${markers[m].line}: a marker inside sentence ${k - 1}` }
      before.push(markers[m++])
    }
    if (before.length !== 1) return { status: 'fail', reason: `sentence ${k} (line ${s.span.startLine}) follows ${before.length} markers, not one` }
    ns.push(before[0].n)
    previousEnd = s.span.endLine
  }
  if (m < markers.length) return { status: 'fail', reason: `line ${markers[m].line}: a marker after the last sentence` }
  return { seq, ns }
}

/** An index-form frozen kore.txt against the selection. */
export function checkFrozen(b: Binding, seq: KoreSentenceSequence, ns: number[], selected: Selected[]): Verdict {
  if (seq.sentences.length !== selected.length) {
    const k = Math.min(seq.sentences.length, selected.length)
    return { status: 'fail', reason: `${seq.sentences.length} sentences, the selection has ${selected.length}${firstDifference(b, seq, ns, selected, k)}` }
  }
  const diff = firstDifference(b, seq, ns, selected, seq.sentences.length)
  if (diff) return { status: 'fail', reason: diff.slice(2) }
  return { status: 'pass', sentences: seq.sentences.length }
}

function firstDifference(b: Binding, seq: KoreSentenceSequence, ns: number[], selected: Selected[], upTo: number): string {
  for (let k = 0; k < upTo; k++) {
    const line = seq.sentences[k].span.startLine
    if (ns[k] !== selected[k].n) return `; sentence ${k} (line ${line}) is marked //@ ${ns[k]}, the selection's is //@ ${selected[k].n}`
    const frozen = b.orderConnectiveOperands(seq.sentences[k].sentence)
    const chosen = b.orderConnectiveOperands(selected[k].sentence)
    if (!b.koreSentencesEqual(frozen, chosen, DROP)) return `; sentence ${k} (line ${line}, //@ ${ns[k]}) is not the selection's, even with connective operands ordered`
  }
  return ''
}

export function entryRow(manifest: Manifest, id: string): Row {
  const row = manifest.rows.get(id.startsWith('kk:') ? id.slice(3) : id)
  if (!row || row.dir === undefined) throw new MissingCache(`kompiled.toml has no row ${id}`)
  return row
}

/** The committed kore.txt of the entry directory `dir` (cases/<id> or texts/<id>), whose row is `row`. */
export function checkEntry(b: Binding, manifest: Manifest, base: Base, dir: string, row: Row | undefined): Verdict {
  const file = readFileSync(join(PACKAGE, dir, 'kore.txt'), 'utf8')
  const written = row?.excerpt === WRITER
  if (row?.excerpt !== undefined && !written) return { status: 'fail', reason: `kompiled.toml row ${row.id}: excerpt = ${JSON.stringify(row.excerpt)} names no writer this script knows` }
  const form = written ? undefined : classify(b, file)
  if (form !== undefined && 'status' in form) return form
  let selected: Selected[]
  try {
    if (!row) throw new MissingCache(`kompiled.toml has no row for ${dir}`)
    selected = select(b, readDefinition(manifest, row), base)
  } catch (e) {
    if (e instanceof MissingCache) return { status: 'missing-cache', reason: e.message }
    throw e
  }
  if (form === undefined) {
    if (render(b, selected) === file) return { status: 'pass', sentences: selected.length }
    return { status: 'fail', reason: `the file is not what ${WRITER} writes now (byte comparison)` }
  }
  return checkFrozen(b, form.seq, form.ns, selected)
}

/** Every entry directory holding a kore.txt, as cases/<id> and texts/<id>. */
export function committedExcerpts(): string[] {
  const out: string[] = []
  for (const group of ['cases', 'texts']) {
    for (const id of readdirSync(join(PACKAGE, group)).sort()) {
      if (existsSync(join(PACKAGE, group, id, 'kore.txt'))) out.push(`${group}/${id}`)
    }
  }
  return out
}

function main(argv: string[]): number {
  const [mode, ...ids] = argv
  const b = loadBinding()
  const manifest = readManifest()
  const base = emptyBase(b, manifest)
  if (mode === 'write') {
    if (ids.length === 0) throw new Error('write needs an entry id')
    for (const id of ids) {
      const row = entryRow(manifest, id)
      const path = join(PACKAGE, row.dir!, 'kore.txt')
      if (existsSync(path)) throw new Error(`${row.dir}/kore.txt exists: write mode never rewrites a kore.txt`)
      if (row.excerpt !== WRITER) throw new Error(`kompiled.toml row ${row.id} does not say excerpt = "${WRITER}"`)
      const text = render(b, select(b, readDefinition(manifest, row), base))
      writeFileSync(path, text)
      console.log(`${row.id}: wrote ${row.dir}/kore.txt, sha256 ${sha256(text)}`)
    }
    return 0
  }
  if (mode !== 'check') throw new Error('usage: excerpt.ts check [ENTRY...] | write ENTRY...')
  const byDir = new Map([...manifest.rows.values()].filter(r => r.dir !== undefined).map(r => [r.dir!, r]))
  const dirs = ids.length > 0 ? ids.map(id => entryRow(manifest, id).dir!) : committedExcerpts()
  const counts: Record<Verdict['status'], number> = { pass: 0, fail: 0, 'missing-cache': 0, 'quote-form': 0, unmarked: 0, refused: 0 }
  for (const dir of dirs) {
    const v = checkEntry(b, manifest, base, dir, byDir.get(dir))
    counts[v.status]++
    const detail =
      v.status === 'pass' ? `${v.sentences} sentences`
      : v.status === 'quote-form' ? `${v.quotes} line quotes, not checked`
      : v.status === 'unmarked' ? `${v.sentences} sentences and no marker, not checked`
      : v.reason
    console.log(`${v.status.toUpperCase()} ${dir}: ${detail}`)
  }
  console.log(`excerpt check: ${dirs.length} kore.txt; ${Object.entries(counts).map(([k, n]) => `${k} ${n}`).join(', ')}`)
  return counts.fail > 0 || counts['missing-cache'] > 0 ? 1 : 0
}

if (import.meta.main) {
  try {
    process.exit(main(process.argv.slice(2)))
  } catch (e) {
    console.error(`excerpt.ts: ${(e as Error).message}`)
    process.exit(2)
  }
}
