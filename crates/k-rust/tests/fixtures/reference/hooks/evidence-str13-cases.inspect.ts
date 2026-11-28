// Run with Bun. PROBE13_NAPI is the absolute path of the built k-rust-napi .node file.
import { basename } from "node:path"
import { strictEqual } from "node:assert"
import type { KorePattern } from "../../../../../k-rust-napi/typescript/index"

const { parseKoreDefinitionNative, parseKoreNative } = require(Bun.env.PROBE13_NAPI!)

function stringOperands(node: unknown): number[][] {
  if (node === null || typeof node !== "object") return []
  const pattern = node as KorePattern
  if (pattern.tag === "DV" && pattern.sort.name === "SortString") {
    return [Array.from(pattern.value, c => c.codePointAt(0)!)]
  }
  return Object.values(node).flatMap(stringOperands)
}

const [mode, ...files] = Bun.argv.slice(2)
if (mode === "definition") {
  const [source, capture] = files
  const text = await Bun.file(source).text()
  const definition = parseKoreDefinitionNative(text)
  const lines = text.split("\n")
  const excerpts: string[] = []
  for (const label of ["escaped", "verbatim", "mixed"]) {
    const matches = JSON.parse(definition.sentences(JSON.stringify({
      kind: "Axiom", module: "EVIDENCE-STR13-CASES", label,
    })))
    strictEqual(matches.length, 1)
    const { span, sentence } = matches[0]
    excerpts.push(...lines.slice(span.startLine - 1, span.endLine))
    console.log(basename(capture), label, JSON.stringify(stringOperands(sentence.pattern)))
  }
  await Bun.write(capture, excerpts.join("\n") + "\n")
} else if (mode === "patterns") {
  for (const path of files) {
    const { term } = JSON.parse(parseKoreNative(await Bun.file(path).text()).json)
    console.log(basename(path), JSON.stringify(stringOperands(term)))
  }
} else {
  throw new Error("use definition SOURCE CAPTURE or patterns FILE...")
}
