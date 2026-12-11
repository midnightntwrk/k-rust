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
// side, right side, requires) is a violation, named with its source location and label. The library's
// own axioms (domains.md) are not kore.k's and are not read. Nothing here reads K or KORE text.
//
// Exit 0 when no kore.k axiom applies such a symbol, 1 when one does (each named on stdout), 2 on a
// usage error or a definition that declares none of the hooks (a definition read wrong).
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const OPEN_ORDER_HOOKS = [
  "MAP.keys_list", "MAP.values", "SET.set2list", "MAP.choice", "SET.choice",
  "RANGEMAP.keys_list", "RANGEMAP.values", "RANGEMAP.choice",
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

// An attribute's string argument, where the attribute is an application of that name to one string.
type Node = { tag?: string; name?: string; args?: unknown[]; value?: string; [k: string]: unknown };
function attrString(attrs: Node[] | undefined, name: string): string | null {
  for (const a of attrs ?? []) {
    if (a.tag === "App" && a.name === name && a.args?.length === 1) {
      const v = a.args[0] as Node;
      if (v.tag === "String" && typeof v.value === "string") return v.value;
    }
  }
  return null;
}
// Every App node's symbol name under a typed KORE JSON value.
function applied(node: unknown, out: Set<string>): void {
  if (Array.isArray(node)) { for (const n of node) applied(n, out); return; }
  if (node === null || typeof node !== "object") return;
  const n = node as Node;
  if (n.tag === "App" && typeof n.name === "string") out.add(n.name);
  for (const [k, v] of Object.entries(n)) if (k !== "attributes") applied(v, out);
}

let read = 0, violations = 0;
for (const s of definition.sentences({})) {
  if (s.sentence.tag !== "Axiom") continue;
  const loc = s.location as { source?: string; startLine?: number; startColumn?: number } | undefined;
  const source = loc?.source;
  if (source === undefined || !KORE_K_SOURCES.some((k) => source.endsWith(k))) continue;
  read++;
  const names = new Set<string>();
  applied(s.sentence.pattern, names);
  for (const n of names) {
    const h = hookOf.get(n);
    if (h === undefined) continue;
    violations++;
    const label = s.label ?? attrString(s.sentence.attributes, "label") ?? "-";
    console.log(`violation: ${source}:${loc?.startLine}:${loc?.startColumn} (label ${label}) applies ${h} (symbol ${n})`);
  }
}
console.log(`keysorder.ts: ${read} axioms of kore.k read, ${hookOf.size} open-order symbols (${OPEN_ORDER_HOOKS.length} hooks), ${violations} violations`);
process.exit(violations === 0 ? 0 : 1);
