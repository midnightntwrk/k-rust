// Usage: bun test/place/flip.mts TEXT OUTDIR
// Restore cached Source paths throughout the definition. Only the last (user) module
// and its sentences change places in the strip, swap and kinst variants.
// 2026-11-27: flip.py mistook symbol'Kywd' and alias'Kywd' inside multiline attribute lists for sentence starts.
// The binding identifies every sentence in the last module so each receives the requested place edit.
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { join, resolve } from 'node:path'
import type { KoreAttributeEdit, KorePattern } from '../../../../crates/k-rust-napi/typescript/index.ts'

const bindingDir = process.env.K_RUST_NAPI ?? resolve(import.meta.dir, '../../../../crates/k-rust-napi')
const { KoreDefinition, replaceKoreAttributes } = createRequire(import.meta.url)(
  resolve(bindingDir, 'dist/index.js'),
) as typeof import('../../../../crates/k-rust-napi/typescript/index.ts')

const SOURCE = "org'Stop'kframework'Stop'attributes'Stop'Source"
const LOCATION = "org'Stop'kframework'Stop'attributes'Stop'Location"
const KINST = '/flip/k/include/kframework/builtin/'
const USER = '/flip/user/'

type Variant = 'asis' | 'strip' | 'swap' | 'kinst'

function named(attr: KorePattern, name: string) {
  return attr.tag === 'App' && attr.name === name
}

function stringValue(attr: KorePattern): string | undefined {
  if (attr.tag !== 'App' || attr.sorts.length !== 0 || attr.args.length !== 1) return
  const arg = attr.args[0]
  return arg.tag === 'String' ? arg.value : undefined
}

function stringAttribute(name: string, value: string): KorePattern {
  return { tag: 'App', name, sorts: [], args: [{ tag: 'String', value }] }
}

function restoreSource(attr: KorePattern): KorePattern {
  if (!named(attr, SOURCE)) return attr
  const value = stringValue(attr)
  for (const [prefix, dir] of [['Source(BUILTIN/', KINST], ['Source(FIXTURE/', USER]]) {
    if (value?.startsWith(prefix)) return stringAttribute(SOURCE, 'Source(' + dir + value.slice(prefix.length))
  }
  return attr
}

function swappedSource(value: string | undefined): string {
  if (!value?.startsWith('Source(') || !value.endsWith(')')) return USER + 'flip.k'
  const path = value.slice('Source('.length, -1)
  if (path.startsWith('krust-builtin://')) return USER + path.slice(path.lastIndexOf('/') + 1)
  if (path.includes('/include/kframework/builtin/')) return 'krust-builtin://domains.md'
  return KINST + 'domains.md'
}

function movedLocation(value: string | undefined): string {
  const loc = /^Location\((\d+),(\d+),(\d+),(\d+)\)$/.exec(value ?? '')
  if (!loc) return 'Location(7001,1,7001,2)'
  const [, start, left, end, right] = loc
  return `Location(${BigInt(start) + 7000n},${BigInt(left)},${BigInt(end) + 7000n},${BigInt(right)})`
}

function attributesFor(attributes: KorePattern[], variant: Variant): KorePattern[] {
  const restored = attributes.map(restoreSource)
  if (variant === 'asis') return restored
  const rest = restored.filter(attr => !named(attr, LOCATION) && !named(attr, SOURCE))
  if (variant === 'strip') return rest

  const value = (name: string) => {
    const attr = restored.find(attr => named(attr, name))
    return attr && stringValue(attr)
  }
  const source = variant === 'swap' ? swappedSource(value(SOURCE)) : KINST + 'domains.md'
  const location = variant === 'swap' ? movedLocation(value(LOCATION)) : 'Location(1,1,1,2)'
  return [...rest, stringAttribute(LOCATION, location), stringAttribute(SOURCE, `Source(${source})`)]
}

const [input, outDir] = process.argv.slice(2)
if (!input || !outDir) throw new Error('usage: bun test/place/flip.mts TEXT OUTDIR')
const text = readFileSync(input, 'utf8')
const definition = KoreDefinition.parse(text).toJson().definition
const userModule = definition.modules.at(-1)
if (!userModule) throw new Error('place-flip: no user module')
mkdirSync(outDir, { recursive: true })

for (const variant of ['asis', 'strip', 'swap', 'kinst'] as const) {
  const edits: KoreAttributeEdit[] = []
  function edit(target: KoreAttributeEdit, how: Variant) {
    const attrs = target.attributes
    const updated = attributesFor(attrs, how)
    // Preserve comments and layout in every list whose members are unchanged.
    if (updated.length !== attrs.length || updated.some((attr, i) => attr !== attrs[i])) {
      edits.push({ ...target, attributes: updated })
    }
  }
  edit({ attributes: definition.attributes }, 'asis')
  for (const mod of definition.modules) {
    const how = mod === userModule ? variant : 'asis'
    edit({ module: mod.name, attributes: mod.attributes }, how)
    mod.sentences.forEach(({ attributes }, index) => edit({ module: mod.name, index, attributes }, how))
  }
  writeFileSync(join(outDir, variant + '.kore'), replaceKoreAttributes(text, edits))
}
