// Where native/kore.k declares or applies a symbol, or writes a labelled rule: a locator over the
// binding, so that no one pages through kore.k or searches its text.
//
//   bun  native/tools/where.ts --binding BINDING [--definition DIR | --kore-k FILE] NAME...
//   node native/tools/where.ts --binding BINDING [--definition DIR | --kore-k FILE] NAME...
//
// BINDING is the napi binding's entry, crates/k-rust-napi/dist/index.js of a checkout that holds the
// built binding. Without --definition the binding compiles kore.k as tools/defaults.ts does
// (compileDefinition, main module KORE-NATIVE, kore-syntax.k served from beside it; FILE defaults
// to native/kore.k; some 15 s); with --definition it reads DIR/definition.kore, a `krust kcompile`
// of kore.k (under a second), whose locations are those of the kore.k it was compiled from.
// Either way the KORE definition is read by KoreDefinition.parse, and every question below is put
// to the binding's structured sentences. No K or KORE text is read, split, searched or compared
// here.
//
// NAME is one of
//   - a symbol as K writes it (`ticketClaim`, `findDom`): the Symbol sentences whose `symbol`
//     attribute (KORE `symbol'Kywd'{}("…")`) holds NAME, or whose KORE name the binding decodes to
//     NAME (decodeKoreLabel), or whose KORE name is NAME (`LblticketClaim`);
//   - a rule label (`t13-rest`), selected by the binding's label filter (sentences({label})),
//     whole, or as written under one of the definition's modules (`KORE-NATIVE.t13-rest`: kompile
//     writes a rule's label qualified by its module's name).
//
// For a symbol it prints its declaration and every axiom whose pattern applies it, one line each:
//
//   <role>[,<role>…]  <Source attribute>  <Location attribute>  [label <label>]  (<KORE name>)
//
// a role being `declared`, `left` (the rule's left side, a function equation's argument patterns
// included), `right`, `requires` or `ensures`, read off the rule's KORE form as kompile writes it:
// \rewrites(\and(L, R), \and(T, E)) and \implies(C, \equals(L, \and(T, E))), the `\in` operands
// of C left and its other conjuncts requires. An axiom of another form is `other`. The Source and
// Location attributes are printed as the binding gives their strings (koreSentenceAttributeString),
// `Location(line,column,endLine,endColumn)` of kore.k, not read further: the binding does not yet
// answer a sentence's location as numbers. Axioms the compiler generates carry neither attribute
// (no-confusion, functionality); they are counted, not listed. For a label it prints each sentence
// carrying it, its role `labelled`.
//
// Exit 0 when every NAME is found, 1 when one is not (named on stderr), 2 on a usage error, a file
// it cannot read, or a kore.k the binding does not compile.

import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const nativeDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const MAIN_MODULE = "KORE-NATIVE";
const SYNTAX_FILE = "kore-syntax.k";
// The KORE names of the K attributes read here, as kompile writes them.
const SYMBOL_ATTRIBUTE = "symbol'Kywd'";
const SOURCE_ATTRIBUTE = "org'Stop'kframework'Stop'attributes'Stop'Source";
const LOCATION_ATTRIBUTE = "org'Stop'kframework'Stop'attributes'Stop'Location";

type KorePattern = { tag: string; name?: string; [k: string]: unknown };
type KoreSentence = { tag: string; name?: string; pattern?: KorePattern; attributes: KorePattern[] };
interface LocatedKoreSentence {
  module: string;
  index: number;
  sentence: KoreSentence;
  label?: string;
  span?: { startLine: number; endLine: number };
}
interface KoreDefinition {
  moduleNames(): string[];
  sentences(filter?: { kind?: string; label?: string }): LocatedKoreSentence[];
}
interface Binding {
  compileDefinition(options: {
    definition: string;
    moduleName: string;
    sourceName?: string;
    sources?: { name: string; text: string }[];
  }): { definitionKore: string };
  KoreDefinition: { parse(source: string): KoreDefinition };
  koreSentenceAttributeString(sentence: KoreSentence, key: string): string | null;
  decodeKoreLabel(symbol: string): string;
}

function usage(message: string): never {
  process.stderr.write(`where.ts: ${message}\n`);
  process.stderr.write("usage: where.ts --binding BINDING [--definition DIR | --kore-k FILE] NAME...\n");
  process.exit(2);
}

function readText(file: string): string {
  try {
    return fs.readFileSync(file, "utf8");
  } catch (e) {
    process.stderr.write(`where.ts: cannot read ${file}: ${e}\n`);
    process.exit(2);
  }
}

// The direct subpatterns of a KORE JSON v1 pattern, in written order.
function children(p: KorePattern): KorePattern[] {
  switch (p.tag) {
    case "App":
      return p.args as KorePattern[];
    case "And":
    case "Or":
      return p.patterns as KorePattern[];
    case "Not":
    case "Exists":
    case "Forall":
    case "Mu":
    case "Nu":
    case "Ceil":
    case "Floor":
      return [p.arg as KorePattern];
    case "Next":
      return [p.dest as KorePattern];
    case "Implies":
    case "Iff":
    case "Equals":
    case "In":
      return [p.first as KorePattern, p.second as KorePattern];
    case "Rewrites":
      return [p.source as KorePattern, p.dest as KorePattern];
    case "LeftAssoc":
    case "RightAssoc":
      return p.argss as KorePattern[];
    default:
      return [];
  }
}

function applies(p: KorePattern, names: Set<string>): boolean {
  if (p.tag === "App" && names.has(p.name as string)) return true;
  if ((p.tag === "LeftAssoc" || p.tag === "RightAssoc") && names.has(p.symbol as string)) return true;
  return children(p).some((c) => applies(c, names));
}

// The roles of an axiom's parts that apply one of `names`.
function roles(axiom: KorePattern, names: Set<string>): Set<string> {
  const found = new Set<string>();
  const mark = (p: KorePattern, role: string) => {
    if (applies(p, names)) found.add(role);
  };
  // A conclusion's result \and(T, E): T the right side, the rest ensures.
  const result = (p: KorePattern) => {
    if (p.tag === "And") {
      const [t, ...e] = p.patterns as KorePattern[];
      mark(t, "right");
      for (const x of e) mark(x, "ensures");
    } else mark(p, "right");
  };
  // A function equation's condition: its \in operands match the arguments, the rest requires.
  const condition = (p: KorePattern) => {
    if (p.tag === "And") for (const x of p.patterns as KorePattern[]) condition(x);
    else if (p.tag === "In") mark(p.second as KorePattern, "left");
    else mark(p, "requires");
  };
  if (axiom.tag === "Rewrites") {
    const source = axiom.source as KorePattern;
    if (source.tag === "And") {
      const [l, ...r] = source.patterns as KorePattern[];
      mark(l, "left");
      for (const x of r) mark(x, "requires");
    } else mark(source, "left");
    result(axiom.dest as KorePattern);
  } else if (axiom.tag === "Implies" && (axiom.second as KorePattern).tag === "Equals") {
    condition(axiom.first as KorePattern);
    const eq = axiom.second as KorePattern;
    mark(eq.first as KorePattern, "left");
    result(eq.second as KorePattern);
  } else mark(axiom, "other");
  return found;
}

function main(): number {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let definitionDir: string | undefined;
  let koreK = path.join(nativeDir, "kore.k");
  const names: string[] = [];
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding" && i + 1 < args.length) bindingPath = args[++i];
    else if (args[i] === "--definition" && i + 1 < args.length) definitionDir = args[++i];
    else if (args[i] === "--kore-k" && i + 1 < args.length) koreK = args[++i];
    else if (args[i].startsWith("--")) usage(`unknown argument ${args[i]}`);
    else names.push(args[i]);
  }
  if (bindingPath === undefined) usage("--binding is required");
  if (names.length === 0) usage("no NAME given");

  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  let definition: KoreDefinition;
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
    definition = binding.KoreDefinition.parse(kore);
  } catch (e) {
    process.stderr.write(`where.ts: the binding does not read the definition: ${e}\n`);
    process.exit(2);
  }

  const attr = (s: KoreSentence, key: string) => binding.koreSentenceAttributeString(s, key);
  const line = (ls: LocatedKoreSentence, role: string) => {
    const s = ls.sentence;
    const parts = [role, attr(s, SOURCE_ATTRIBUTE) ?? "(no Source)", attr(s, LOCATION_ATTRIBUTE) ?? "(no Location)"];
    if (ls.label !== undefined) parts.push(`label ${ls.label}`);
    if (s.tag === "Symbol") parts.push(`(${s.name})`);
    process.stdout.write(`${parts.join("  ")}\n`);
  };

  const symbols = definition.sentences({ kind: "Symbol" });
  const axioms = definition.sentences({ kind: "Axiom" });
  let missing = 0;
  for (const name of names) {
    process.stdout.write(`== ${name}\n`);
    const declared = symbols.filter(
      (ls) =>
        ls.sentence.name === name ||
        attr(ls.sentence, SYMBOL_ATTRIBUTE) === name ||
        binding.decodeKoreLabel(ls.sentence.name as string) === name,
    );
    const labelled = [name, ...definition.moduleNames().map((m) => `${m}.${name}`)].flatMap((label) =>
      definition.sentences({ label }),
    );
    if (declared.length === 0 && labelled.length === 0) {
      process.stderr.write(`where.ts: ${name} is no symbol and no label of the definition\n`);
      missing++;
      continue;
    }
    for (const ls of labelled) line(ls, "labelled");
    if (declared.length === 0) continue;
    const koreNames = new Set(declared.map((ls) => ls.sentence.name as string));
    for (const ls of declared) line(ls, "declared");
    let generated = 0;
    for (const ls of axioms) {
      const pattern = ls.sentence.pattern as KorePattern;
      if (!applies(pattern, koreNames)) continue;
      if (attr(ls.sentence, SOURCE_ATTRIBUTE) === null) {
        generated++;
        continue;
      }
      line(ls, [...roles(pattern, koreNames)].join(","));
    }
    process.stdout.write(`(${generated} generated axioms without a Source attribute also apply ${[...koreNames].join(", ")})\n`);
  }
  return missing === 0 ? 0 : 1;
}

process.exit(main());
