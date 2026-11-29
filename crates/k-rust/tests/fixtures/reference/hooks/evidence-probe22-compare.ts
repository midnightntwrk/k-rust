import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import type { KoreDefinitionDocument } from '../../../../../k-rust-napi/typescript/index'

const binding = Bun.env.PROBE22_NAPI
if (!binding) throw new Error('Set PROBE22_NAPI to the native binding.')
const { parseKoreDefinitionNative, printKoreSentenceNative, replaceKoreAttributesNative } = require(binding)
const moduleName = 'EVIDENCE-PROBE22'
const name = 'Lblf'
const variants = ['function', 'injective']

for (const backend of ['llvm', 'haskell', 'krust']) {
  const texts = await Promise.all(variants.map(v => Bun.file(`${v}/${backend}/definition.kore`).text()))
  const declarations = texts.map(text => {
    const document: KoreDefinitionDocument = JSON.parse(parseKoreDefinitionNative(text).toJson())
    const symbols = document.definition.modules.flatMap(m => m.name === moduleName
      ? m.sentences.filter(s => s.tag === 'Symbol' && s.name === name) : [])
    assert.equal(symbols.length, 1)
    return symbols[0]
  })
  const [plain, marked] = declarations
  const extra = marked.attributes.filter(a => a.tag === 'App' && a.name === 'injective')
  assert.deepEqual(extra, [{ tag: 'App', name: 'injective', sorts: [], args: [] }])
  assert.deepEqual({ ...marked, attributes: marked.attributes.filter(a => a !== extra[0]) }, plain)

  // The splice preserves every byte outside this attribute list, including comments and Source.
  const emptyList = [{ module: moduleName, kind: 'Symbol', name, attributes: '[]' }]
  assert.ok(replaceKoreAttributesNative(texts[0], emptyList) === replaceKoreAttributesNative(texts[1], emptyList))
  console.log(`${backend}: only f's attribute list differs`)
  for (const [i, sentence] of declarations.entries()) {
    // Abbreviate the common Source directory only on the copy printed for the capture.
    const declaration = structuredClone(sentence)
    const source = declaration.attributes.find(a => a.tag === 'App' && a.name === "org'Stop'kframework'Stop'attributes'Stop'Source")
    assert.ok(source?.tag === 'App')
    assert.deepEqual(source.args, [{ tag: 'String', value: `Source(${resolve('probe22.k')})` }])
    source.args = [{ tag: 'String', value: 'Source(probe22.k)' }]
    console.log(variants[i], printKoreSentenceNative(JSON.stringify(declaration), {}))
  }
}
