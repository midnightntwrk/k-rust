// Census over kompiled texts, per sentence, of kore-syntax.md's Validity conditions that read one
// sentence: definition 1a (every sort variable used is in the sentence's list), 1b and 2a (the list
// is of distinct names), 4a-4d (an alias sentence), and pattern 2 (a sort's number of parameters)
// and 5 (a binder's variable at the sort of its free occurrences).
// Reads only the binding's KORE definition JSON (tags, names, fields), never KORE text.
//   bun census-sentences.ts BINDING DIR    (DIR/*/definition.kore)
const napi = require(process.argv[2]);
const fs = require("fs");
const path = require("path");
const root = process.argv[3];
const keys = ["d1aUnlisted", "d1bRepeated", "d2aRepeated", "d4aRepeated", "d4bArity", "d4bSort", "d4cSort", "d4cUnread", "d4dFree", "p2Arity", "p5Sort"] as const;
type K = typeof keys[number];
const files: Record<string, number> = {}, uses: Record<string, number> = {};
for (const k of keys) { files[k] = 0; uses[k] = 0; }
const examples: string[] = [];
let nfiles = 0, nsent = 0, nalias = 0, nbind = 0, nsortocc = 0;
const same = (a: any, b: any) => JSON.stringify(a) === JSON.stringify(b);
const varName = (v: any) => (typeof v === "string" ? v : v.name);
function sortVars(s: any, out: string[]) {
  if (!s || typeof s !== "object") return;
  if (s.tag === "SortVar") { out.push(s.name); return; }
  if (s.tag === "SortApp") for (const a of s.args) sortVars(a, out);
}
// every sort object under v (attributes are not walked by callers)
function sortsUnder(v: any, out: any[]) {
  if (Array.isArray(v)) { for (const x of v) sortsUnder(x, out); return; }
  if (!v || typeof v !== "object") return;
  if (v.tag === "SortApp" || v.tag === "SortVar") { out.push(v); return; }
  for (const k of Object.keys(v)) sortsUnder(v[k], out);
}
function subst(s: any, th: Map<string, any>): any {
  if (s.tag === "SortVar") return th.has(s.name) ? th.get(s.name) : s;
  return { ...s, args: s.args.map((a: any) => subst(a, th)) };
}
// free element and set variables of a pattern, as name -> list of sorts
function free(p: any, bound: Set<string>, out: Map<string, any[]>) {
  if (Array.isArray(p)) { for (const x of p) free(x, bound, out); return; }
  if (!p || typeof p !== "object") return;
  if (p.tag === "EVar" || p.tag === "SVar") {
    if (!bound.has(p.name)) { if (!out.has(p.name)) out.set(p.name, []); out.get(p.name)!.push(p.sort); }
    return;
  }
  if (p.tag === "SortApp" || p.tag === "SortVar") return;
  if (["Exists", "Forall", "Mu", "Nu"].includes(p.tag)) { free(p.arg, new Set([...bound, p.var]), out); return; }
  for (const k of Object.keys(p)) if (k !== "tag") free(p[k], bound, out);
}
function binders(p: any, f: (b: any) => void) {
  if (Array.isArray(p)) { for (const x of p) binders(x, f); return; }
  if (!p || typeof p !== "object") return;
  if (["Exists", "Forall", "Mu", "Nu"].includes(p.tag)) f(p);
  for (const k of Object.keys(p)) if (k !== "tag") binders(p[k], f);
}
for (const key of fs.readdirSync(root).sort()) {
  const f = path.join(root, key, "definition.kore");
  if (!fs.existsSync(f)) continue;
  nfiles++;
  const j = JSON.parse(napi.parseKoreDefinitionNative(fs.readFileSync(f, "utf8")).toJson(false));
  const mods = j.definition.modules;
  const sortArity = new Map<string, number>(), decls = new Map<string, any>();
  for (const m of mods) for (const s of m.sentences) {
    if (s.tag === "Sort") sortArity.set(s.name, s.parameters.length);
    if (s.tag === "Symbol" || s.tag === "Alias") decls.set(s.name, s);
  }
  const sortOf = (p: any): any => {
    if (p.tag === "App") {
      const d = decls.get(p.name);
      if (!d || d.sortParameters.length !== p.sorts.length) return null;
      const th = new Map<string, any>();
      d.sortParameters.forEach((v: any, i: number) => th.set(varName(v), p.sorts[i]));
      return subst(d.resultSort, th);
    }
    if (p.tag === "Mu" || p.tag === "Nu") return p.varSort;
    return p.sort ?? null;
  };
  const fc: Record<string, number> = {};
  for (const k of keys) fc[k] = 0;
  const bump = (k: K, what: string) => { fc[k]++; uses[k]++; if (examples.length < 40) examples.push(`${key}: ${k} ${what}`); };
  for (const m of mods) for (const s of m.sentences) {
    nsent++;
    let list: string[] = [];
    let body: any[] = [];
    if (s.tag === "Sort") list = s.parameters.map(varName);
    else if (s.tag === "Symbol") { list = s.sortParameters.map(varName); body = [s.argumentSorts, s.resultSort]; }
    else if (s.tag === "Alias") { list = s.sortParameters.map(varName); body = [s.argumentSorts, s.resultSort, s.left, s.right]; }
    else if (s.tag === "Axiom" || s.tag === "Claim") { list = s.parameters.map(varName); body = [s.pattern]; }
    if (new Set(list).size !== list.length) bump(s.tag === "Symbol" || s.tag === "Alias" ? "d2aRepeated" : "d1bRepeated", `${s.tag} ${s.name ?? ""} {${list}}`);
    if ((s.tag === "Symbol" || s.tag === "Alias") && new Set(list).size !== list.length) bump("d1bRepeated", `${s.tag} ${s.name}`);
    const os: any[] = [];
    sortsUnder(body, os);
    for (const o of os) {
      const vs: string[] = [];
      sortVars(o, vs);
      for (const v of vs) if (!list.includes(v)) bump("d1aUnlisted", `${s.tag} ${s.name ?? ""}: ${v}`);
    }
    // pattern 2: in the patterns of the sentence (axiom, claim, alias sides)
    const pats = s.tag === "Axiom" || s.tag === "Claim" ? [s.pattern] : s.tag === "Alias" ? [s.left, s.right] : [];
    const ps: any[] = [];
    sortsUnder(pats, ps);
    const visit = (o: any) => {
      if (o.tag !== "SortApp") return;
      nsortocc++;
      if (sortArity.has(o.name) && sortArity.get(o.name) !== o.args.length) bump("p2Arity", `${o.name}/${o.args.length}`);
      for (const a of o.args) visit(a);
    };
    for (const o of ps) visit(o);
    binders(pats, (b) => {
      nbind++;
      const fv = new Map<string, any[]>();
      free(b.arg, new Set(), fv);
      for (const so of fv.get(b.var) ?? []) if (!same(so, b.varSort)) bump("p5Sort", `${b.tag} ${b.var}`);
    });
    if (s.tag === "Alias") {
      nalias++;
      const lv = s.left.args;
      const names = lv.map((a: any) => a.name);
      if (new Set(names).size !== names.length) bump("d4aRepeated", s.name);
      if (lv.length !== s.argumentSorts.length) bump("d4bArity", s.name);
      else lv.forEach((a: any, i: number) => { if ((a.tag !== "EVar" && a.tag !== "SVar") || !same(a.sort, s.argumentSorts[i])) bump("d4bSort", `${s.name} #${i}`); });
      const rs = sortOf(s.right);
      if (rs === null) bump("d4cUnread", `${s.name} ${s.right.tag}`);
      else if (!same(rs, s.resultSort)) bump("d4cSort", s.name);
      const fv = new Map<string, any[]>();
      free(s.right, new Set(), fv);
      for (const [n, sorts] of fv) for (const so of sorts)
        if (!lv.some((a: any) => a.name === n && same(a.sort, so))) bump("d4dFree", `${s.name}: ${n}`);
    }
  }
  for (const k of keys) if (fc[k] > 0) files[k]++;
}
console.log(JSON.stringify({ nfiles, checked: { sentences: nsent, aliases: nalias, binders: nbind, patternSortOccurrences: nsortocc }, filesWith: files, uses, examples }, null, 1));
