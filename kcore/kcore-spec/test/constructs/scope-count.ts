// Usage from kcore-spec: bun test/constructs/scope-count.ts [KCORE]
// Measure the specified kcore binary. It parses the definitions and reports the counts.
import { createReadStream, existsSync, mkdirSync, readdirSync, renameSync, rmSync } from 'node:fs'
import { homedir } from 'node:os'
import { join, resolve } from 'node:path'
import { createInterface } from 'node:readline'

const root = resolve(import.meta.dir, '../..')
const fixtures = join(root, 'test/constructs/fixtures')
const work = join(root, '.lake/kfix')
const cache = process.env.KCORE_KFIX_CACHE || join(process.env.XDG_CACHE_HOME || join(homedir(), '.cache'), 'kcore-kfix')
const corpus = join(root, '.lake/corpus')
const defs = join(corpus, 'defs')
const executable = process.argv[2] ?? join(root, '.lake/build/bin/kcore')
const keys = ['iff', 'mu', 'nu', 'next', 'leftAssoc', 'rightAssoc', 'string', 'alias',
  'svarEqn', 'ctorEqn', 'existEqn', 'smtRewrites'] as const

type Input = [name: string, path: string]
type Member = { entry: string, label: string | null, member: string, size: number, tool: string | null }
type CacheResult = { archive?: string, changed?: Record<string, string[]> }

function sha(bytes: Uint8Array) {
  return new Bun.CryptoHasher('sha256').update(bytes).digest('hex')
}

async function recordedSha(record: string) {
  if (!existsSync(record)) return
  const stream = createReadStream(record)
  try {
    let digest: string | undefined
    for await (const field of createInterface({ input: stream, crlfDelay: Infinity })) {
      if (field === 'output:') return
      if (field.startsWith('definition.kore sha256: ')) digest = field.substring('definition.kore sha256: '.length)
      if (field.startsWith('stripped sha256: ')) return digest
    }
  } finally {
    stream.destroy()
  }
}

async function fixtureGroups() {
  const kompiled: Input[] = [], hand: Input[] = []
  for (const name of readdirSync(fixtures).sort()) {
    const dir = join(fixtures, name)
    const config = Bun.file(join(dir, 'fixture.toml'))
    const kore = await config.exists() && Bun.TOML.parse(await config.text()).kore
    if (typeof kore === 'string') {
      hand.push([name, resolve(root, kore)])
      continue
    }
    const raw = join(work, name, 'src/out/definition.kore')
    if (existsSync(raw)) {
      kompiled.push([name, raw])
      continue
    }
    const digest = await recordedSha(join(dir, 'kompile.txt'))
    if (!digest) continue
    const cached = join(cache, digest + '.kore')
    // recorded_text validates the checkout's normalized file first, then the shared cache.
    // scope-count passes the cache path to kcore in either case.
    for (const path of [join(work, name, 'definition.norm.kore'), cached]) {
      const file = Bun.file(path)
      if (await file.exists() && sha(await file.bytes()) === digest) {
        kompiled.push([name, cached])
        break
      }
    }
  }
  return { kompiled, hand }
}

// Match corpus.py's cold-cache extraction, including the index used by its other callers.
async function unpackCorpus() {
  const entries = join(process.env.KCORE_REFERENCE_CACHE ?? join(homedir(), '.cache/k-rust/reference-outputs/v1'), 'entries')
  const indexFile = Bun.file(join(corpus, 'index.json'))
  const index: Record<string, Member[]> = await indexFile.exists() ? await indexFile.json() : {}
  const known = new Set(Object.values(index).flat().map(m => m.entry))
  mkdirSync(corpus, { recursive: true })
  const staging = join(corpus, `defs.${process.pid}`)
  mkdirSync(staging)
  const tmpIndex = join(corpus, `index.${process.pid}.json`)
  try {
    for (const bucket of readdirSync(entries).sort()) {
      for (const entry of readdirSync(join(entries, bucket)).sort()) {
        if (known.has(entry)) continue
        const dir = join(entries, bucket, entry)
        let result: CacheResult
        try {
          result = await Bun.file(join(dir, 'result.json')).json()
        } catch {
          continue
        }
        if (!result.archive || !Object.values(result.changed ?? {}).flat().some(f => f.endsWith('definition.kore'))) continue
        const meta = await Bun.file(join(dir, 'meta.json')).json()
        const archive = new Bun.Archive(Bun.zstdDecompressSync(await Bun.file(join(dir, result.archive)).bytes()))
        for (const [member, file] of await archive.files('**/definition.kore')) {
          if (!member.endsWith('/definition.kore')) continue
          const bytes = await file.bytes()
          const id = sha(bytes).slice(0, 16)
          await Bun.write(join(staging, id + '.kore'), bytes)
          const members = index[id] ??= []
          members.push({ entry, label: meta.label ?? null, member, size: bytes.length, tool: meta.tool ?? null })
        }
      }
    }
    const sorted = Object.fromEntries(Object.keys(index).sort().map(id => [id, index[id]]))
    // corpus.py uses json.dump(sort_keys=True) and the default ASCII escaping.
    const json = JSON.stringify(sorted, null, 1).replace(/[\u007f-\uffff]/g,
      ch => '\\u' + ch.charCodeAt(0).toString(16).padStart(4, '0'))
    await Bun.write(tmpIndex, json)
    try {
      renameSync(staging, defs)
    } catch (error) {
      // Another cold run can publish the same complete corpus first.
      if ((error as NodeJS.ErrnoException).code === 'ENOTEMPTY' && existsSync(defs)) return
      throw error
    }
    renameSync(tmpIndex, join(corpus, 'index.json'))
  } finally {
    rmSync(staging, { force: true, recursive: true })
    rmSync(tmpIndex, { force: true })
  }
}

function report(group: string, inputs: Input[]) {
  const totals = keys.map(() => 0)
  const hits: string[] = [], failures: string[] = []
  for (const [name, path] of inputs) {
    const p = Bun.spawnSync([
      'systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=12G', '-p', 'MemorySwapMax=0',
      'timeout', '600', executable, 'scope-count', path,
    ], { cwd: root, env: { ...process.env, LEAN_NUM_THREADS: '1' } })
    if (p.exitCode !== 0) {
      const reason = (p.stdout.toString() + p.stderr.toString()).trim()
      failures.push(`  UNREADABLE ${name}: ${Array.from(reason).slice(0, 200).join('')}`)
      continue
    }
    const fields = Object.fromEntries(p.stdout.toString().trim().split('\t').map(field => field.split('=')))
    const counts: string[] = []
    for (const [i, key] of keys.entries()) {
      const field = fields[key]
      if (!/^\d+$/.test(field ?? '')) throw new Error(`kcore scope-count: invalid ${key} count for ${name}`)
      const n = Number(field)
      totals[i] += n
      if (n) counts.push(`${key} ${n}`)
    }
    if (counts.length) hits.push(`  ${name}: ${counts.join(', ')}`)
  }
  console.log(`${group}: ${inputs.length} texts, ${failures.length} unreadable; ${keys.map((key, i) => key + ' ' + totals[i]).join(', ')}`)
  for (const line of [...hits, ...failures]) console.log(line)
}

const { kompiled, hand } = await fixtureGroups()
if (!existsSync(defs)) await unpackCorpus()
report('kompiled', kompiled)
report('hand', hand)
report('corpus', readdirSync(defs).sort().filter(f => f.endsWith('.kore')).map(f => [f.slice(0, -5), join(defs, f)]))
