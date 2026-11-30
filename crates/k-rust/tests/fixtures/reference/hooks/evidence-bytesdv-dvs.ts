// Lists the \dv patterns at a given sort in a kompiled definition, read through the napi binding:
// the binding parses the KORE text and returns KORE JSON v1, which this script walks as JSON.
// Usage: bun dvs.ts BINDING_INDEX_JS DEFINITION_KORE SORT_NAME
import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'

const [bindingPath, definitionPath, sortName] = process.argv.slice(2)
const require = createRequire(import.meta.url)
const binding = require(bindingPath)
const definition = binding.parseKoreDefinitionNative(readFileSync(definitionPath, 'utf8'))
const sentences = JSON.parse(definition.sentences())

const found = new Map<string, number>()
function walk(node: unknown): void {
  if (Array.isArray(node)) { node.forEach(walk); return }
  if (node === null || typeof node !== 'object') return
  const o = node as Record<string, unknown>
  if (o.tag === 'DV') {
    const sort = o.sort as Record<string, unknown> | undefined
    if (sort && sort.name === sortName && typeof o.value === 'string') {
      found.set(o.value, (found.get(o.value) ?? 0) + 1)
    }
  }
  for (const v of Object.values(o)) walk(v)
}
walk(sentences)
for (const [value, count] of found) {
  const codes = [...value].map(c => c.codePointAt(0)!)
  console.log(JSON.stringify({ decoded: value, codePoints: codes, count }))
}
if (found.size === 0) console.log(`no \\dv at ${sortName}; top-level keys: ${Object.keys(sentences).join(', ')}`)
