// The Set and Map concatenations kore.k's rules build whose operands nothing shows apart (SETAUDIT,
// a soundness audit of kore.k's own definition): a report over the binding.
//
//   bun  native/tools/setaudit.ts --binding BINDING [--definition DIR | --kore-k FILE] [--all] [--terms]
//
// BINDING, --definition and --kore-k are read as tools/where.ts reads them: without --definition the
// binding compiles kore.k (compileDefinition, main module KORE-NATIVE, kore-syntax.k beside it;
// FILE defaults to native/kore.k); with it, DIR/definition.kore, a `krust kcompile` of kore.k. The
// definition is read by KoreDefinition.parse and every question below is put to its structured
// sentences; no K or KORE text is read, split, searched or compared here.
//
// Why: a concatenation of two Sets that share an item, or of two Maps that share a key, has no
// value (kk:t35-set-concat-overlap; K's SET.concat and MAP.concat). A rule whose right side, requires
// or ensures builds one where its operands overlap states that the term it rewrites, or the function
// application it equates, has no value there: for a function declared total, or for a configuration
// a rewrite rule steps from, kore.k's own definition then has no model.
//
// The concatenation symbols are the ones the definition hooks to SET.concat and MAP.concat. A
// building place is a rule's right side, a requires, or an ensures; a left side matches and builds
// nothing (a function equation's argument patterns and its premise's \in operands, a rewrite rule's
// source term), and an owise premise's \not restates other rules' left sides and is skipped. Each
// concatenation's operands are its nest flattened; a pair of them is shown apart when
//   - both are elements (SetItem(X), K |-> V) whose items are apart: domain values of one sort with
//     different values, or constructor terms (constructor{}() or sortInjection{}() symbols) whose
//     heads differ or some argument pair is apart; a nullary function whose one equation's right
//     side is a domain value is read as that value;
//   - one is an element whose item a requires conjunct shows absent from the other:
//     notBool X in S, notBool K in_keys(M), notBool X in keys(M) (a conjunct of andBool, or the
//     condition equated to false), or both are elements and a conjunct is X =/=K Y of their items;
//   - one is S2 -Set S1 and the other is S1;
//   - both are operands of one concatenation of the same symbol on the rule's left side (the right
//     side reassembles what the match took apart; elements compared by item).
// Every other pair is a site, printed one line each:
//
//   SITE <file>:<line> <kind> <head> total=<bool> <place> <Set|Map> pairs=<i~j,...> label=<label>
//
// kind `equation` (head the function symbol), `rewrite` or `simplification`; total is whether the
// head carries total{}() or functional{}(). --all prints the concatenations shown apart too (as
// `safe`); --terms prints each concatenation and the requires conjuncts read (as the binding prints
// them). A site is no verdict: an invariant of the callers may keep its operands apart, which the
// report leaves to an argument. A \left-assoc or \right-assoc over a concatenation symbol is
// counted on stderr, never audited (a kcompile writes none).
//
// Exit 0 with the report, 2 on a usage error, a file it cannot read, or a definition the binding
// does not read.

import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const nativeDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const MAIN_MODULE = "KORE-NATIVE";
const SYNTAX_FILE = "kore-syntax.k";

type P = any;

function usage(message: string): never {
  process.stderr.write(`setaudit.ts: ${message}\n`);
  process.stderr.write("usage: setaudit.ts --binding BINDING [--definition DIR | --kore-k FILE] [--all] [--terms]\n");
  process.exit(2);
}

function readText(file: string): string {
  try {
    return fs.readFileSync(file, "utf8");
  } catch (e) {
    process.stderr.write(`setaudit.ts: cannot read ${file}: ${e}\n`);
    process.exit(2);
  }
}

const args = process.argv.slice(2);
let bindingPath: string | undefined;
let definitionDir: string | undefined;
let koreK = path.join(nativeDir, "kore.k");
let all = false;
let terms = false;
for (let i = 0; i < args.length; i++) {
  if (args[i] === "--binding" && i + 1 < args.length) bindingPath = args[++i];
  else if (args[i] === "--definition" && i + 1 < args.length) definitionDir = args[++i];
  else if (args[i] === "--kore-k" && i + 1 < args.length) koreK = args[++i];
  else if (args[i] === "--all") all = true;
  else if (args[i] === "--terms") terms = true;
  else usage(`unknown argument ${args[i]}`);
}
if (bindingPath === undefined) usage("--binding is required");

const binding = createRequire(import.meta.url)(path.resolve(bindingPath));
let d: P;
try {
  const kore =
    definitionDir !== undefined
      ? readText(path.join(definitionDir, "definition.kore"))
      : binding.compileDefinition({
          definition: readText(koreK),
          moduleName: MAIN_MODULE,
          sourceName: path.resolve(koreK),
          sources: [{ name: SYNTAX_FILE, text: readText(path.join(path.dirname(koreK), SYNTAX_FILE)) }],
        }).definitionKore;
  d = binding.KoreDefinition.parse(kore);
} catch (e) {
  process.stderr.write(`setaudit.ts: the binding does not read the definition: ${e}\n`);
  process.exit(2);
}

// The symbols hooked to `h`.
const hooked = (...hs: string[]) => new Set<string>(hs.flatMap((h) => d.sentences({ kind: "Symbol", hook: h }).map((s: P) => s.sentence.name)));
const SETC = hooked("SET.concat"), MAPC = hooked("MAP.concat");
const ELEM = hooked("SET.element", "MAP.element");
const SETIN = hooked("SET.in"), INKEYS = hooked("MAP.in_keys"), KEYS = hooked("MAP.keys"), SETDIFF = hooked("SET.difference");
const NOT = hooked("BOOL.not"), AND = hooked("BOOL.and", "BOOL.andThen"), EQB = hooked("BOOL.eq"), NEK = hooked("KEQUAL.ne");
const ctor = new Set<string>(), total = new Set<string>(), fn = new Set<string>();
for (const s of d.sentences({ kind: "Symbol" })) {
  const ks = s.sentence.attributes.map((a: P) => a.name);
  if (ks.includes("constructor") || ks.includes("sortInjection")) ctor.add(s.sentence.name);
  if (ks.includes("total") || ks.includes("functional")) total.add(s.sentence.name);
  if (ks.includes("function")) fn.add(s.sentence.name);
}

// Structural equality of two KORE JSON values, whatever their keys' order.
const canon = (x: P): string =>
  Array.isArray(x)
    ? "[" + x.map(canon).join(",") + "]"
    : x && typeof x === "object"
      ? "{" + Object.keys(x).sort().map((k) => JSON.stringify(k) + ":" + canon(x[k])).join(",") + "}"
      : JSON.stringify(x);
const eq = (a: P, b: P) => canon(a) === canon(b);
const app = (name: string, args: P[]): P => ({ tag: "App", name, sorts: [], args });

const children = (p: P): P[] => {
  switch (p?.tag) {
    case "App": return p.args;
    case "And": case "Or": return p.patterns;
    case "Not": case "Exists": case "Forall": case "Mu": case "Nu": case "Ceil": case "Floor": return [p.arg];
    case "Next": return [p.dest];
    case "Implies": case "Iff": case "Equals": case "In": return [p.first, p.second];
    case "Rewrites": return [p.source, p.dest];
    case "LeftAssoc": case "RightAssoc": return p.argss;
    default: return [];
  }
};
const isCat = (p: P) => p?.tag === "App" && (SETC.has(p.name) || MAPC.has(p.name));
const flat = (p: P, name: string): P[] => (p?.tag === "App" && p.name === name ? p.args.flatMap((x: P) => flat(x, name)) : [p]);
// The concatenations in p, outermost first, each nest once.
const cats = (p: P, out: P[] = []): P[] => {
  if (isCat(p)) {
    out.push(p);
    flat(p, p.name).forEach((x) => cats(x, out));
  } else children(p).forEach((x) => cats(x, out));
  return out;
};
// The item an element inserts (SetItem(X): X; K |-> V: K), else null.
const item = (p: P) => (p?.tag === "App" && ELEM.has(p.name) ? p.args[0] : null);

// A nullary function whose one equation's right side is a domain value stands for that value.
const constVal = new Map<string, P>();
{
  const rhs = new Map<string, P[]>();
  for (const s of d.sentences({ kind: "Axiom" })) {
    const p = s.sentence.pattern;
    const head = p.tag === "Implies" && p.second?.tag === "Equals" ? p.second.first : null;
    if (head?.tag !== "App" || head.args.length !== 0 || !fn.has(head.name)) continue;
    const r = p.second.second?.tag === "And" ? p.second.second.patterns.find((x: P) => x.tag !== "Top") : p.second.second;
    rhs.set(head.name, [...(rhs.get(head.name) ?? []), r]);
  }
  for (const [f, rs] of rhs) if (rs.length === 1 && rs[0]?.tag === "DV") constVal.set(f, rs[0]);
}
const value = (p: P): P => (p?.tag === "App" && p.args.length === 0 && constVal.has(p.name) ? constVal.get(p.name) : p);
// No valuation makes a and b one element: free constructors, domain values of one sort, one injection.
const apart = (a: P, b: P): boolean => {
  a = value(a);
  b = value(b);
  if (a.tag === "DV" && b.tag === "DV") return eq(a.sort, b.sort) && a.value !== b.value;
  if (a.tag !== "App" || b.tag !== "App") return false;
  if (a.name === "inj" && b.name === "inj") return eq(a.sorts, b.sorts) && apart(a.args[0], b.args[0]);
  if (a.name === "inj" || b.name === "inj" || !ctor.has(a.name) || !ctor.has(b.name)) return false;
  return a.name !== b.name || a.args.some((x: P, i: number) => apart(x, b.args[i]));
};

// A requires' conjuncts: {neg: c} for a conjunct c that is false, {pos: c} for one that is true.
type Conj = { neg?: P; pos?: P };
const boolConj = (c: P, out: Conj[]) => {
  if (c?.tag === "App" && AND.has(c.name)) c.args.forEach((x: P) => boolConj(x, out));
  else if (c?.tag === "App" && NOT.has(c.name)) out.push({ neg: c.args[0] });
  else if (c?.tag === "App" && EQB.has(c.name) && c.args[1]?.tag === "DV" && c.args[1].value === "false") out.push({ neg: c.args[0] });
  else out.push({ pos: c });
};
const conj = (p: P, out: Conj[] = []): Conj[] => {
  const isDv = (x: P, v: string) => x?.tag === "DV" && x.value === v;
  if (p?.tag === "And") p.patterns.forEach((x: P) => conj(x, out));
  else if (p?.tag === "Equals" && isDv(p.second, "true")) boolConj(p.first, out);
  else if (p?.tag === "Equals" && isDv(p.first, "true")) boolConj(p.second, out);
  else if (p?.tag === "Equals" && isDv(p.second, "false")) out.push({ neg: p.first });
  return out;
};
// A conjunct shows the item x absent from the operand o.
const absent = (reqs: Conj[], x: P, o: P) =>
  reqs.some(({ neg: n }) => n?.tag === "App" && eq(n.args[0], x) && (
    ((SETIN.has(n.name) || INKEYS.has(n.name)) && eq(n.args[1], o)) ||
    (SETIN.has(n.name) && n.args[1]?.tag === "App" && KEYS.has(n.args[1].name) && eq(n.args[1].args[0], o))));
// A conjunct X =/=K Y of two items (=/=K compares K sequences: kseq(inj{S,KItem}(X), dotk())).
const kitem = (x: P) => app("kseq", [x, app("dotk", [])]);
const distinct = (reqs: Conj[], x: P, y: P) =>
  reqs.some(({ pos: c }) => c?.tag === "App" && NEK.has(c.name) && [[x, y], [y, x]].some(([u, v]) => eq(c.args[0], kitem(u)) && eq(c.args[1], kitem(v))));

// An axiom's left side (matching), requires and building places.
function parts(pat: P): { kind: string; head: string; left: P[]; req: P[]; build: P[] } | null {
  if (pat.tag === "Implies" && pat.second?.tag === "Equals" && pat.second.first?.tag === "App") {
    const left: P[] = [], req: P[] = [];
    const walk = (p: P) => {
      if (p.tag === "And") p.patterns.forEach(walk);
      else if (p.tag === "In") left.push(p.second);
      else if (p.tag !== "Not" && p.tag !== "Top") req.push(p);
    };
    walk(pat.first);
    const head = pat.second.first;
    const kind = fn.has(head.name) || total.has(head.name) ? "equation" : "simplification";
    return { kind, head: head.name, left: [...left, ...head.args], req, build: [pat.second.second] };
  }
  if (pat.tag === "Rewrites") {
    const src = pat.source.tag === "And" ? pat.source.patterns : [pat.source];
    const cond = (p: P) => ["Equals", "Ceil", "In", "Top", "Not"].includes(p.tag);
    return { kind: "rewrite", head: "rewrite", left: src.filter((p: P) => !cond(p)), req: src.filter(cond), build: [pat.dest] };
  }
  if (pat.tag === "Implies") return { kind: "simplification", head: pat.second?.first?.name ?? "-", left: [pat.second?.first], req: [pat.first], build: [pat.second?.second] };
  return null; // the collection laws (assoc, unit, comm, idem) and other axioms build nothing
}

const print = (p: P) => binding.printKore({ format: "KORE", version: 1, term: p }, 100000);
let sites = 0, shown = 0, assoc = 0;
for (const s of d.sentences({ kind: "Axiom" })) {
  const countAssoc = (p: P) => {
    if ((p?.tag === "LeftAssoc" || p?.tag === "RightAssoc") && (SETC.has(p.symbol) || MAPC.has(p.symbol))) assoc++;
    children(p).forEach(countAssoc);
  };
  countAssoc(s.sentence.pattern);
  const r = parts(s.sentence.pattern);
  if (r === null) continue;
  const reqs = r.req.flatMap((x) => conj(x));
  const leftCats = r.left.flatMap((l) => cats(l));
  const key = (o: P) => canon(item(o) ?? o);
  const found = [
    ...r.build.flatMap((x) => cats(x)).map((c) => ({ c, place: "right" })),
    ...r.req.flatMap((x) => cats(x)).map((c) => ({ c, place: "requires" })),
  ];
  for (const { c, place } of found) {
    const ops = flat(c, c.name);
    const open: string[] = [];
    for (let i = 0; i < ops.length; i++)
      for (let j = i + 1; j < ops.length; j++) {
        const a = ops[i], b = ops[j], ia = item(a), ib = item(b);
        if (ia && ib && (apart(ia, ib) || distinct(reqs, ia, ib))) continue;
        if ((ia && absent(reqs, ia, b)) || (ib && absent(reqs, ib, a))) continue;
        if ([[a, b], [b, a]].some(([x, y]) => y?.tag === "App" && SETDIFF.has(y.name) && eq(y.args[1], x))) continue;
        if (key(a) !== key(b) && leftCats.some((l) => l.name === c.name && [a, b].every((o) => flat(l, l.name).map(key).includes(key(o))))) continue;
        open.push(`${i}~${j}`);
      }
    if (open.length) sites++;
    else shown++;
    if (!open.length && !all) continue;
    const loc = s.location ? `${path.basename(s.location.source ?? "(no Source)")}:${s.location.startLine}` : "(no location)";
    console.log(`${open.length ? "SITE" : "safe"} ${loc} ${r.kind} ${r.head} total=${total.has(r.head)} ${place} ${SETC.has(c.name) ? "Set" : "Map"} pairs=${open.join(",") || "-"} label=${s.label ?? "-"}`);
    if (terms) {
      console.log(`    ${print(c)}`);
      if (reqs.length) console.log(`    requires: ${reqs.map((q) => (q.neg ? "not " : "") + print(q.neg ?? q.pos)).join(" ; ")}`);
    }
  }
}
process.stderr.write(`${sites} sites, ${shown} concatenations shown apart; ${assoc} \\left-assoc/\\right-assoc nodes over a concatenation symbol (not audited)\n`);
