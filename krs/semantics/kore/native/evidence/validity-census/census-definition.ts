// Census over the cached kompiled texts: Validity 3, 5, 6a, 6b of kore-syntax.md, read from the
// binding's KORE definition JSON (fields tag/name/module only).
//   bun census-definition.ts BINDING DIR    (DIR/*/definition.kore)
const napi = require(process.argv[2]);
const fs = require("fs");
const path = require("path");
const root = process.argv[3];
const tags = new Map<string, number>();
const totals = { files: 0, parseFail: 0, v3dup: 0, v3shared: 0, v5: 0, v6aUndefined: 0, v6aLater: 0, v6b: 0 };
const examples: string[] = [];
for (const key of fs.readdirSync(root).sort()) {
  const f = path.join(root, key, "definition.kore");
  if (!fs.existsSync(f)) continue;
  totals.files++;
  let j: any;
  try { j = JSON.parse(napi.parseKoreDefinitionNative(fs.readFileSync(f, "utf8")).toJson(false)); }
  catch (e) { totals.parseFail++; examples.push(`${key}: parse failed ${e}`); continue; }
  const mods = j.definition.modules;
  const all = new Set(mods.map((m: any) => m.name));
  const seenMods = new Set<string>();
  const names = new Map<string, string>(); // name -> category
  let fileFlags = { v3dup: 0, v3shared: 0, v5: 0, v6aUndefined: 0, v6aLater: 0, v6b: 0 };
  for (const m of mods) {
    if (seenMods.has(m.name)) fileFlags.v5++;
    let nonImportSeen = false;
    for (const s of m.sentences) {
      tags.set(s.tag, (tags.get(s.tag) ?? 0) + 1);
      if (s.tag === "Import") {
        const target = s.module ?? s.name;
        if (nonImportSeen) fileFlags.v6b++;
        if (!all.has(target)) fileFlags.v6aUndefined++;
        else if (!seenMods.has(target)) fileFlags.v6aLater++;
        continue;
      }
      nonImportSeen = true;
      let cat: string | null = null;
      if (s.tag === "Sort") cat = "sort";
      else if (s.tag === "Symbol") cat = "symbol";
      else if (s.tag === "Alias") cat = "alias";
      if (cat) {
        const prev = names.get(s.name);
        if (prev === undefined) names.set(s.name, cat);
        else if (prev === cat) { fileFlags.v3dup++; if (examples.length < 20) examples.push(`${key}: ${cat} ${s.name} declared twice`); }
        else { fileFlags.v3shared++; if (examples.length < 20) examples.push(`${key}: ${s.name} is ${prev} and ${cat}`); }
      }
    }
    seenMods.add(m.name);
  }
  for (const k of Object.keys(fileFlags) as (keyof typeof fileFlags)[]) {
    if (fileFlags[k] > 0) { (totals as any)[k]++; if (examples.length < 40) examples.push(`${key}: ${k} x${fileFlags[k]}`); }
  }
}
console.log(JSON.stringify({ totals, tags: Object.fromEntries(tags), examples }, null, 1));
