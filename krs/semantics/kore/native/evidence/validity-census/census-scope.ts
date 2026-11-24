// Census over the cached kompiled texts: declarations in scope (kore-syntax.md:320).
// Definition condition 2b: a symbol or alias sentence's argument and result sorts (every sort name
// in them, sort variables aside) declared in the module's scope. Pattern level: a symbol or alias
// applied, or a sort named, in an axiom, a claim or an alias's two sides, declared in scope.
// Each use not in scope is counted as declared elsewhere in the text (out of scope) or nowhere.
// Reads only the binding's KORE definition JSON (tags, names, fields), never KORE text.
//   bun census-scope.ts BINDING DIR    (DIR/*/definition.kore)
const napi = require(process.argv[2]);
const fs = require("fs");
const path = require("path");
const root = process.argv[3];
type Counts = { declOutOfScope: number; declNowhere: number; declArity: number; patSymOutOfScope: number; patSymNowhere: number; patSortOutOfScope: number; patSortNowhere: number };
const zero = (): Counts => ({ declOutOfScope: 0, declNowhere: 0, declArity: 0, patSymOutOfScope: 0, patSymNowhere: 0, patSortOutOfScope: 0, patSortNowhere: 0 });
const files: Counts = zero(), uses: Counts = zero();
let nfiles = 0, nmods = 0, nDeclSorts = 0, nPatSyms = 0, nPatSorts = 0;
const examples: string[] = [];
function sortNames(s: any, out: string[]) {
  if (s && s.tag === "SortApp") { out.push(s.name); for (const a of s.args) sortNames(a, out); }
}
// every App name and every SortApp name under a pattern JSON value
function walk(v: any, syms: string[], sorts: string[]) {
  if (Array.isArray(v)) { for (const x of v) walk(x, syms, sorts); return; }
  if (v === null || typeof v !== "object") return;
  if (v.tag === "SortApp") { sortNames(v, sorts); return; }
  if (v.tag === "App") syms.push(v.name);
  for (const k of Object.keys(v)) if (k !== "tag" && k !== "name" && k !== "value") walk(v[k], syms, sorts);
}
for (const key of fs.readdirSync(root).sort()) {
  const f = path.join(root, key, "definition.kore");
  if (!fs.existsSync(f)) continue;
  nfiles++;
  const j = JSON.parse(napi.parseKoreDefinitionNative(fs.readFileSync(f, "utf8")).toJson(false));
  const mods = j.definition.modules;
  const byName = new Map<string, any>(mods.map((m: any) => [m.name, m]));
  const allSorts = new Set<string>(), allSyms = new Set<string>();
  const arityOf = new Map<string, number>();
  for (const m of mods) for (const s of m.sentences) {
    if (s.tag === "Sort") { allSorts.add(s.name); arityOf.set(s.name, s.parameters.length); }
    if (s.tag === "Symbol" || s.tag === "Alias") allSyms.add(s.name);
  }
  const fc: Counts = zero();
  for (const m of mods) {
    nmods++;
    const seen = new Set<string>(), queue = [m.name];
    while (queue.length) {
      const n = queue.pop()!;
      if (seen.has(n) || !byName.has(n)) continue;
      seen.add(n);
      for (const s of byName.get(n).sentences) if (s.tag === "Import") queue.push(s.module);
    }
    const sorts = new Set<string>(), syms = new Set<string>();
    for (const n of seen) for (const s of byName.get(n).sentences) {
      if (s.tag === "Sort") sorts.add(s.name);
      if (s.tag === "Symbol" || s.tag === "Alias") syms.add(s.name);
    }
    const bump = (k: keyof Counts, what: string) => { fc[k]++; uses[k]++; if (examples.length < 30) examples.push(`${key} ${m.name}: ${k} ${what}`); };
    for (const s of m.sentences) {
      if (s.tag === "Symbol" || s.tag === "Alias") {
        const ns: string[] = [];
        for (const a of s.argumentSorts) sortNames(a, ns);
        sortNames(s.resultSort, ns);
        for (const n of ns) { nDeclSorts++; if (!sorts.has(n)) bump(allSorts.has(n) ? "declOutOfScope" : "declNowhere", `${s.name}: ${n}`); }
        // a declared sort named with another number of parameters than its declaration has
        const arity = (o: any) => {
          if (!o || o.tag !== "SortApp") return;
          if (arityOf.has(o.name) && arityOf.get(o.name) !== o.args.length) bump("declArity", `${s.name}: ${o.name}/${o.args.length}`);
          for (const a of o.args) arity(a);
        };
        for (const a of s.argumentSorts) arity(a);
        arity(s.resultSort);
      }
      const parts: any[] = s.tag === "Axiom" || s.tag === "Claim" ? [s.pattern] : s.tag === "Alias" ? [s.left, s.right] : [];
      const ps: string[] = [], pr: string[] = [];
      walk(parts, ps, pr);
      for (const n of ps) { nPatSyms++; if (!syms.has(n)) bump(allSyms.has(n) ? "patSymOutOfScope" : "patSymNowhere", n); }
      for (const n of pr) { nPatSorts++; if (!sorts.has(n)) bump(allSorts.has(n) ? "patSortOutOfScope" : "patSortNowhere", n); }
    }
  }
  for (const k of Object.keys(fc) as (keyof Counts)[]) if (fc[k] > 0) files[k]++;
}
console.log(JSON.stringify({ nfiles, nmods, checked: { declSortNames: nDeclSorts, patternSymbolUses: nPatSyms, patternSortUses: nPatSorts }, filesWith: files, uses, examples }, null, 1));
