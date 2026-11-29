import assert from "node:assert/strict"
import type { KoreDefinitionDocument } from "../../../../../k-rust-napi/typescript/index"

const [dir] = Bun.argv.slice(2)
const binding = Bun.env.PROBE20_NAPI
if (!binding || !dir) throw new Error("Set PROBE20_NAPI and pass a kompiled directory.")
const { parseKoreDefinitionNative, koreDefinitionFromJsonNative, replaceKoreAttributesNative,
        printKoreSentenceNative } = require(binding)
const source = await Bun.file(`${dir}/definition.kore`).text()
const original = parseKoreDefinitionNative(source).toJson()

for (const variant of ["a", "b", "c"]) {
  let occurrences = 0
  const document: KoreDefinitionDocument = JSON.parse(original, (_key, node) => {
    if (variant === "c" && node?.tag === "SortApp" && node.name === "Sort64") {
      node.name = "SortW"
      occurrences++
    }
    return node
  })
  const declarations = document.definition.modules.flatMap(module =>
    module.sentences.flatMap(sentence => sentence.tag === "Sort" && sentence.name === "Sort64"
      ? [{ module: module.name, sentence }] : []))
  assert.equal(declarations.length, 1)
  const [{ module, sentence }] = declarations
  const show = () => printKoreSentenceNative(JSON.stringify(sentence), {})
  const before = show()
  // The declaration's form, read from the binding's tree (no KORE text is compared here).
  assert.equal(sentence.attributes.length, 1)
  const [mark] = sentence.attributes
  assert.ok(mark.tag === "App" && mark.name === "nat" && mark.sorts.length === 0 && mark.args.length === 1
    && mark.args[0].tag === "String" && mark.args[0].value === "64")
  let edited: string
  if (variant === "c") {
    assert.ok(occurrences > 0)
    sentence.name = "SortW"
    edited = koreDefinitionFromJsonNative(JSON.stringify(document)).print()
  } else {
    if (variant === "a") {
      const [nat] = sentence.attributes
      assert.ok(nat.tag === "App" && nat.args[0].tag === "String")
      nat.args[0].value = "8"
    } else {
      sentence.attributes = []
    }
    edited = replaceKoreAttributesNative(source, [{
      module, kind: "Sort", name: sentence.name, attributes: JSON.stringify(sentence.attributes),
    }])
  }
  assert.deepEqual(JSON.parse(parseKoreDefinitionNative(edited).toJson()), document)
  await Bun.write(`${dir}/${variant}.kore`, edited)
  const count = variant === "c" ? ` (+ ${occurrences} sort applications renamed)` : ""
  console.log(`${dir}/${variant}: ${before} -> ${show()}${count}`)
}
