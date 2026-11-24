// Compares the GLR parser's and Earley kast's KORE outputs as terms, through the k-rust napi
// binding: each output is read by parseKoreNative, and two outputs are the same term when the
// binding's KORE JSON of both is equal. No KORE text is read or compared here.
//
//   bun compare.ts BINDING SCRATCH_OUT CASE...      (or: node compare.ts ...)
//
// BINDING is the path of crates/k-rust-napi/k-rust.linux-x64-gnu.node. SCRATCH_OUT is the
// directory run.sh keeps full stdouts in (NAME.stdout). Each CASE is SORT-NAME: the outputs
// glr-CASE and earley-CASE are compared; an empty pair (both refused) is reported as such.
// `--only RUN` reads the output of run RUN alone (RefPeano), `--same RUN RUN` compares the outputs
// of two runs (krun's final configurations), and `--differ A B` is a negative control: the GLR
// outputs of cases A and B must be different terms.
// `--structure CASE INPUT` checks the shape of glr-CASE against the binding's own reading of
// the input text (parseKoreDefinitionNative): the number of modules, and of sentences of each
// kind, must agree. kore-syntax.k's sentence constructors are named by their KORE symbols, as the
// parser writes them (`symbol(kore'Axiom)` is `Lblkore'Apos'Axiom`).
// For every output it also reports whether the term holds an application of `amb` or `Lblamb`,
// K-AMBIGUITIES' symbol, by which a GLR parse marks an ambiguity.
// Prints one JSON object per line.
import { createRequire } from 'node:module'
import { readFileSync, statSync } from 'node:fs'

const [bindingPath, outDir, ...rest] = process.argv.slice(2)
const binding = createRequire(import.meta.url)(bindingPath) as {
  parseKoreNative(source: string, width?: number): { text: string; json: string }
  parseKoreDefinitionNative(source: string): { toJson(pretty?: boolean): string }
}
const runtime = typeof (globalThis as { Bun?: unknown }).Bun === 'undefined' ? `node ${process.version}` : `bun ${(globalThis as unknown as { Bun: { version: string } }).Bun.version}`

type Read = { bytes: number; ok: boolean; error?: string; json?: string; amb?: boolean; nodes?: number }

function read(name: string): Read {
  const path = `${outDir}/${name}.stdout`
  const bytes = statSync(path).size
  if (bytes === 0) return { bytes, ok: false, error: 'empty' }
  try {
    const parsed = binding.parseKoreNative(readFileSync(path, 'utf8'))
    const [amb, nodes] = walk(JSON.parse(parsed.json).term)
    return { bytes, ok: true, json: parsed.json, amb, nodes }
  } catch (e) {
    return { bytes, ok: false, error: String(e) }
  }
}

// Counts the term's nodes and finds any `amb` application, without recursion.
function walk(term: unknown): [boolean, number] {
  const stack: unknown[] = [term]
  let amb = false
  let nodes = 0
  while (stack.length > 0) {
    const node = stack.pop()
    if (Array.isArray(node)) { for (const item of node) stack.push(item); continue }
    if (node === null || typeof node !== 'object') continue
    const record = node as Record<string, unknown>
    if ('tag' in record) nodes++
    if (record.tag === 'App' && (record.name === 'amb' || record.name === 'Lblamb')) amb = true
    for (const value of Object.values(record)) if (typeof value === 'object') stack.push(value)
  }
  return [amb, nodes]
}

// kore-syntax.k's constructor symbol, as KORE writes it, to the definition JSON's sentence kind.
const sentenceKinds: Record<string, string> = {
  "Lblkore'Apos'Import": 'Import', "Lblkore'Apos'SortDecl": 'Sort', "Lblkore'Apos'HookedSortDecl": 'Sort/hooked',
  "Lblkore'Apos'SymbolDecl": 'Symbol', "Lblkore'Apos'HookedSymbolDecl": 'Symbol/hooked', "Lblkore'Apos'AliasDecl": 'Alias',
  "Lblkore'Apos'Axiom": 'Axiom', "Lblkore'Apos'Claim": 'Claim', "Lblkore'Apos'Module": 'modules',
}

function countGlr(term: unknown): Record<string, number> {
  const counts: Record<string, number> = {}
  const stack: unknown[] = [term]
  while (stack.length > 0) {
    const node = stack.pop()
    if (Array.isArray(node)) { for (const item of node) stack.push(item); continue }
    if (node === null || typeof node !== 'object') continue
    const record = node as Record<string, unknown>
    if (record.tag === 'App' && typeof record.name === 'string' && record.name in sentenceKinds) {
      const kind = sentenceKinds[record.name]
      counts[kind] = (counts[kind] ?? 0) + 1
    }
    for (const value of Object.values(record)) if (typeof value === 'object') stack.push(value)
  }
  return counts
}

function countInput(path: string): Record<string, number> {
  type Sentence = { tag: string; hooked?: boolean }
  const definition = JSON.parse(binding.parseKoreDefinitionNative(readFileSync(path, 'utf8')).toJson()).definition as { modules: { sentences: Sentence[] }[] }
  const counts: Record<string, number> = { modules: definition.modules.length }
  for (const module of definition.modules) {
    for (const sentence of module.sentences) {
      const kind = sentence.tag + (sentence.hooked ? '/hooked' : '')
      counts[kind] = (counts[kind] ?? 0) + 1
    }
  }
  return counts
}

const sameCounts = (a: Record<string, number>, b: Record<string, number>) =>
  Object.keys({ ...a, ...b }).every((k) => (a[k] ?? 0) === (b[k] ?? 0))

const summary = (r: Read) => ({ bytes: r.bytes, read: r.ok, ...(r.ok ? { amb: r.amb, nodes: r.nodes } : { error: r.error }) })

for (let i = 0; i < rest.length; i++) {
  const arg = rest[i]
  if (arg === '--only') {
    const name = rest[++i]
    console.log(JSON.stringify({ runtime, run: name, output: summary(read(name)) }))
  } else if (arg === '--same') {
    const [a, b] = [rest[++i], rest[++i]]
    const [ra, rb] = [read(a), read(b)]
    console.log(JSON.stringify({ runtime, runs: [a, b], outputs: [summary(ra), summary(rb)], verdict: ra.ok && rb.ok ? (ra.json === rb.json ? 'same-term' : 'different-terms') : 'one-side-unread' }))
  } else if (arg === '--structure') {
    const name = rest[++i]
    const input = rest[++i]
    const glr = read(`glr-${name}`)
    const fromGlr = glr.ok ? countGlr(JSON.parse(glr.json!).term) : {}
    const fromInput = countInput(input)
    console.log(JSON.stringify({ runtime, structure: name, glr: fromGlr, input: fromInput, agree: glr.ok && sameCounts(fromGlr, fromInput) }))
  } else if (arg === '--differ') {
    const a = read(`glr-${rest[++i]}`)
    const b = read(`glr-${rest[++i]}`)
    console.log(JSON.stringify({ runtime, control: `${rest[i - 1]} vs ${rest[i]}`, both_read: a.ok && b.ok, same_term: a.ok && b.ok && a.json === b.json }))
  } else {
    const glr = read(`glr-${arg}`)
    const earley = read(`earley-${arg}`)
    const bothRefused = glr.bytes === 0 && earley.bytes === 0
    console.log(JSON.stringify({
      runtime, case: arg, glr: summary(glr), earley: summary(earley),
      verdict: bothRefused ? 'both-refused' : glr.ok && earley.ok ? (glr.json === earley.json ? 'same-term' : 'different-terms') : 'one-side-unread',
    }))
  }
}
