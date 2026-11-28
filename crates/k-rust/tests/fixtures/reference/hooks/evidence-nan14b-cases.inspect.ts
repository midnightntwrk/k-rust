import { deepStrictEqual, strictEqual } from "node:assert"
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
const cases = [
  ["eq-default-d", "NaN", "NaNd"],
  ["eq-default-p53", "NaN", "NaNp53x11"],
  ["eq-d-upper", "NaNd", "NaND"],
  ["eq-f-p24", "NaNf", "NaNp24x8"],
  ["eq-f-upper", "NaNf", "NaNF"],
  ["eq-control", "NaN", "NaN"],
  ["default-precision", "53"],
  ["default-exponent-bits", "11"],
  ["eq-one-default-d", "1.0", "1.0d"],
  ["eq-one-default-p53", "1.0", "1.0p53x11"],
  ["eq-one-d-upper", "1.0d", "1.0D"],
  ["eq-one-f-p24", "1.0f", "1.0p24x8"],
  ["eq-inf-default-d", "Infinity", "Infinityd"],
  ["eq-inf-f-p24", "Infinityf", "Infinityp24x8"],
  ["eq-one-control", "1.0", "1.0"],
  ["eq-one-mantissa", "1.0", "1.00"],
]
for (const [label, ...expected] of cases) {
  const matches = JSON.parse(definition.sentences(JSON.stringify({
    kind: "Axiom", module: "EVIDENCE-NAN14B-CASES", label,
  })))
  strictEqual(matches.length, 1, label)
  const { sentence, span } = matches[0]
  excerpts.push(...lines.slice(span.startLine - 1, span.endLine))
  strictEqual(sentence.pattern.tag, "Rewrites", label)
  const sort = label.startsWith("eq-") ? "SortFloat" : "SortInt"
  const values = [...nodes(sentence.pattern.dest)].flatMap(p =>
    p.tag === "DV" && p.sort.name === sort ? [p] : [])
  deepStrictEqual(values.map(p => p.value), expected, label)
  console.log(basename(capture), label, ...values.map(term =>
    printKoreNative(JSON.stringify({ format: "KORE", version: 1, term }), 80)))
}
await Bun.write(capture, excerpts.join("\n") + "\n")
