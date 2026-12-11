// The check that kore.k applies no open-order hook (KEYSORDER2, made mechanical by C11LAND, a8 2026-12-11).
//
//   bun  native/tools/keysorder.ts --binding BINDING --definition DIR
//   node native/tools/keysorder.ts --binding BINDING --definition DIR
//
// BINDING is the napi binding's entry (crates/k-rust-napi/dist/index.js of a checkout that holds the
// built binding); DIR is `krust kcompile native/kore.k --main-module KORE-NATIVE --syntax-module
// KORE-NATIVE-SYNTAX -o DIR`, as for native/tools/expect.ts.
//
// The convention (kore.k section 2, "The symbols in scope in the text's order"): no rule of kore.k's
// own applies a hook whose result is an order or a member the catalogue leaves open at a collection of
// two or more, since the backend leaves such an application unevaluated there and whatever reads it
// stays stuck. C11WHICH's defect (linkCx's roots read keys_list(E)) got in while the convention was
// prose only. The hooks, each with the entry that leaves its point open:
//   MAP.keys_list, MAP.values, SET.set2list, MAP.choice, SET.choice:
//     kk:t451-collection-member-order (2), kk:t206-collection-order-choice;
//   RANGEMAP.keys_list, RANGEMAP.values: kk:t566-rangemap-keys-list-values;
//   RANGEMAP.choice: kk:t469-rangemap-element-choice-writings, kk:t716-rangemap-choice-which-key.
// A fold whose result is the same for every order visits a List kore.k keeps of the text's order
// instead (symIds, attrIds, keysAmong).
//
// It reads the compiled definition through the binding alone (`KoreDefinition.parse`, `sentences`):
// the symbols that carry one of the hooks above, by their `hook` attribute, and every axiom of the
// definition whose source (the located sentence's `location.source`, from kompile's Source attribute)
// is native/kore.k or native/kore-syntax.k, walked as typed
// KORE JSON (its `App` nodes' symbol names). An axiom that applies one of those symbols anywhere (left
// side, right side, requires) is a violation, named with its source location and label. So is an axiom
// that folds a Map, Set or RangeMap by its left side: a concatenation of the collection with an element
// operand (an item and a rest) in a pattern it matches against (a rewrite axiom's source; an
// equation's left side and the patterns its premise's \in conjuncts bind), since which item such a
// match takes first is the same open order (a8, 2026-12-11; ported from lane CORPUSGAP's static audit,
// measure/data/corpusgap/collaudit.mjs). The library's own axioms (domains.md) are not kore.k's and are
// not read. Nothing here reads K or KORE text.
//
// Exit 0 when no kore.k axiom does either, 1 when one does (each named on stdout), 2 on a
// usage error or a definition that declares none of the hooks (a definition read wrong).
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const OPEN_ORDER_HOOKS = [
  "MAP.keys_list", "MAP.values", "SET.set2list", "MAP.choice", "SET.choice",
  "RANGEMAP.keys_list", "RANGEMAP.values", "RANGEMAP.choice",
];
// The unordered collections, each concatenation hook with its element hook.
const UNORDERED_COLLECTIONS: [string, string][] = [
  ["MAP.concat", "MAP.element"], ["SET.concat", "SET.element"], ["RANGEMAP.concat", "RANGEMAP.element"],
];
const KORE_K_SOURCES = ["native/kore.k", "native/kore-syntax.k"];

function usage(why: string): never {
  console.error(`keysorder.ts: ${why}\nusage: keysorder.ts --binding BINDING --definition DIR`);
  process.exit(2);
}
const argv = process.argv.slice(2);
const opt = (name: string): string => {
  const i = argv.indexOf(name);
  if (i < 0 || i + 1 >= argv.length) usage(`missing ${name}`);
  return argv[i + 1];
};
const binding = createRequire(import.meta.url)(opt("--binding"));
const definition = binding.KoreDefinition.parse(readFileSync(`${opt("--definition")}/definition.kore`, "utf8"));

// The symbols of each hook, by the definition's own declarations.
const hookOf = new Map<string, string>();
for (const h of OPEN_ORDER_HOOKS) {
  for (const s of definition.sentences({ hook: h })) {
    if (s.sentence.tag === "Symbol") hookOf.set(s.sentence.name, h);
  }
}
if (hookOf.size === 0) usage("the definition declares no symbol with an open-order hook (not kore.k's kcompile?)");
// The unordered collections' concatenation and element symbols, for the fold shape below.
const concatOf = new Map<string, string>(), elementOf = new Map<string, string>();
for (const [c, e] of UNORDERED_COLLECTIONS) {
  for (const s of definition.sentences({ hook: c })) if (s.sentence.tag === "Symbol") concatOf.set(s.sentence.name, c);
  for (const s of definition.sentences({ hook: e })) if (s.sentence.tag === "Symbol") elementOf.set(s.sentence.name, e);
}

// An attribute's string argument, where the attribute is an application of that name to one string.
type Node = { tag?: string; name?: string; args?: Node[]; value?: string; [k: string]: unknown };
function attrString(attrs: Node[] | undefined, name: string): string | null {
  for (const a of attrs ?? []) {
    if (a.tag === "App" && a.name === name && a.args?.length === 1) {
      const v = a.args[0];
      if (v.tag === "String" && typeof v.value === "string") return v.value;
    }
  }
  return null;
}
// Every App node under a typed KORE JSON value (attributes left out).
function apps(node: unknown, out: Node[]): void {
  if (Array.isArray(node)) { for (const n of node) apps(n, out); return; }
  if (node === null || typeof node !== "object") return;
  const n = node as Node;
  if (n.tag === "App" && typeof n.name === "string") out.push(n);
  for (const [k, v] of Object.entries(n)) if (k !== "attributes") apps(v, out);
}
// The patterns an axiom matches against (its left sides): a rewrite axiom's source, the first
// conjunct where the source is a conjunction; an equation's \equals's first operand, with the second
// operand of each \in conjunct of its premise (a kompiled equation binds its arguments there).
function leftSides(ax: Node): Node[] {
  const out: Node[] = [];
  const conds = (p: Node): void => {
    if (p.tag === "And") for (const q of (p.patterns as Node[])) conds(q);
    else if (p.tag === "In") out.push(p.second as Node);
  };
  if (ax.tag === "Rewrites") {
    const src = ax.source as Node;
    out.push(src.tag === "And" ? (src.patterns as Node[])[0] : src);
  } else if (ax.tag === "Implies" && (ax.second as Node).tag === "Equals") {
    conds(ax.first as Node);
    out.push((ax.second as Node).first as Node);
  }
  return out;
}

let read = 0, violations = 0;
for (const s of definition.sentences({})) {
  if (s.sentence.tag !== "Axiom") continue;
  const loc = s.location as { source?: string; startLine?: number; startColumn?: number } | undefined;
  const source = loc?.source;
  if (source === undefined || !KORE_K_SOURCES.some((k) => source.endsWith(k))) continue;
  read++;
  const where = `${source}:${loc?.startLine}:${loc?.startColumn} (label ${s.label ?? attrString(s.sentence.attributes, "label") ?? "-"})`;
  const all: Node[] = [];
  apps(s.sentence.pattern, all);
  for (const n of new Set(all.map((a) => a.name as string))) {
    const h = hookOf.get(n);
    if (h === undefined) continue;
    violations++;
    console.log(`violation: ${where} applies ${h} (symbol ${n})`);
  }
  const left: Node[] = [];
  apps(leftSides(s.sentence.pattern as Node), left);
  for (const a of left) {
    const c = concatOf.get(a.name as string);
    if (c === undefined || !(a.args ?? []).some((x) => x.tag === "App" && elementOf.has(x.name as string))) continue;
    violations++;
    console.log(`violation: ${where} folds by its left side: ${c} with an element operand (symbol ${a.name})`);
  }
}
console.log(`keysorder.ts: ${read} axioms of kore.k read, ${hookOf.size} open-order symbols (${OPEN_ORDER_HOOKS.length} hooks), ${concatOf.size} unordered concatenations, ${violations} violations`);
process.exit(violations === 0 ? 0 : 1);
