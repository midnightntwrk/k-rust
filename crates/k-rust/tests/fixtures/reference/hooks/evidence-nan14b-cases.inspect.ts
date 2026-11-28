import { strictEqual } from "node:assert"
import { basename } from "node:path"
import type { KorePattern } from "../../../../../k-rust-napi/typescript/index"

const { parseKoreDefinitionNative, printKoreNative } = require(Bun.env.PROBE14B_NAPI!)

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
const labels = [
  "eq-default-d", "eq-default-p53", "eq-d-upper", "eq-f-p24", "eq-f-upper", "eq-control",
  "default-precision", "default-exponent-bits",
]
for (const label of labels) {
  const matches = JSON.parse(definition.sentences(JSON.stringify({
    kind: "Axiom", module: "EVIDENCE-NAN14B-CASES", label,
  })))
  strictEqual(matches.length, 1, label)
  const { sentence, span } = matches[0]
  excerpts.push(...lines.slice(span.startLine - 1, span.endLine))
  strictEqual(sentence.pattern.tag, "Rewrites", label)
  const equality = label.startsWith("eq-")
  const values = [...nodes(sentence.pattern.dest)].filter(p =>
    p.tag === "DV" && p.sort.name === (equality ? "SortFloat" : "SortInt"))
  strictEqual(values.length, equality ? 2 : 1, label)
  console.log(basename(capture), label, ...values.map(term =>
    printKoreNative(JSON.stringify({ format: "KORE", version: 1, term }), 80)))
}
await Bun.write(capture, excerpts.join("\n") + "\n")
