import { deepStrictEqual, strictEqual } from "node:assert"
import { basename } from "node:path"
import type { KorePattern } from "../../../../../k-rust-napi/typescript/index"

const { parseKoreDefinitionNative, printKoreNative } = require(Bun.env.PROBE14_NAPI!)

function* nodes(node: unknown): Generator<KorePattern> {
  if (node === null || typeof node !== "object") return
  if ("tag" in node) yield node as KorePattern
  for (const child of Object.values(node)) yield* nodes(child)
}

const [source, capture] = Bun.argv.slice(2)
const text = await Bun.file(source).text()
const definition = parseKoreDefinitionNative(text)
const lines = text.split("\n")
const excerpts: string[] = []
for (const label of ["eq-default", "eq-single", "eq-double", "eq-cross", "sign-neg-quotient"]) {
  const matches = JSON.parse(definition.sentences(JSON.stringify({
    kind: "Axiom", module: "EVIDENCE-NAN14-CASES", label,
  })))
  strictEqual(matches.length, 1)
  const { sentence, span } = matches[0]
  excerpts.push(...lines.slice(span.startLine - 1, span.endLine))
  const terms = [...nodes(sentence.pattern)]
  if (label === "sign-neg-quotient") {
    const symbols = JSON.parse(definition.sentences(JSON.stringify({ kind: "Symbol", attribute: "hook" })))
    const byName = new Map<string, string>()
    for (const { sentence, hook } of symbols) byName.set(sentence.name, hook)
    const hooks = terms.flatMap(p => p.tag === "App" ? [byName.get(p.name)] : [])
      .filter(hook => hook?.startsWith("FLOAT."))
    deepStrictEqual(hooks, ["FLOAT.sign", "FLOAT.neg", "FLOAT.div"])
    console.log(basename(capture), label, ...hooks)
    continue
  }
  const operands = terms.filter(p => p.tag === "DV" && p.sort.name === "SortFloat")
  strictEqual(operands.length, 2)
  console.log(basename(capture), label, ...operands.map(term =>
    printKoreNative(JSON.stringify({ format: "KORE", version: 1, term }), 80)))
}
await Bun.write(capture, excerpts.join("\n") + "\n")
