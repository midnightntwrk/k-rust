import { basename } from "node:path"
import type { LocatedKoreSentence } from "../../../../../k-rust-napi/typescript/index"

const sources = Bun.argv.slice(2)
if (!Bun.env.PROBE18_NAPI || !sources.length) {
  console.error("Set PROBE18_NAPI and pass the variant definitions in report order.")
  process.exit(1)
}

const keyword = "symbol'Kywd'"
const query = JSON.stringify({ kind: "Symbol", attribute: keyword })
let reading = "PROBE18_NAPI"
try {
  const { parseKoreDefinitionNative, koreSentenceAttributeStringNative } = require(Bun.env.PROBE18_NAPI)
  for (const source of sources) {
    reading = basename(source)
    const definition = parseKoreDefinitionNative(await Bun.file(source).text())
    const symbols: LocatedKoreSentence[] = JSON.parse(definition.sentences(query))
    const rows: string[] = []
    for (const { sentence } of symbols) {
      if (sentence.tag !== "Symbol") continue
      const sort = sentence.resultSort.name
      if (sort !== "SortEndianness" && sort !== "SortSignedness") continue
      const value = koreSentenceAttributeStringNative(JSON.stringify(sentence), keyword)
      if (typeof value !== "string") throw new Error("missing keyword")
      rows.push(`  ${sort}  ${sentence.name}  ${JSON.stringify(value)}`)
    }
    if (rows.length !== 4) throw new Error("expected four BYTES constants")
    console.log([reading, ...rows].join("\n"))
  }
} catch {
  console.error(`Could not inspect the four BYTES constants (${reading}).`)
  process.exit(1)
}
