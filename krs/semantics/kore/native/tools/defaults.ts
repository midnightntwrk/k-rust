// The binding half of PREMCHECK (k-rust-a8, graph v75): every rule label native/DEFAULTS.toml names
// is the label of a sentence of the native kore.k.
//
//   bun  native/tools/defaults.ts --binding BINDING [--defaults FILE] [--kore-k FILE]
//   node native/tools/defaults.ts --binding BINDING [--defaults FILE] [--kore-k FILE]
//
// BINDING is the napi binding's entry, crates/k-rust-napi/dist/index.js of a checkout that holds the
// built binding. FILE defaults to native/DEFAULTS.toml and native/kore.k; kore.k's `requires` is
// served kore-syntax.k from beside it. The binding compiles kore.k as krust kcompile does
// (compileDefinition, main module KORE-NATIVE), reads the KORE definition it gives
// (KoreDefinition.parse) and selects every sentence by its `label` attribute (sentences({label})):
// a label of a row is kore.k's where at least one sentence carries it, compared whole by the
// binding. No K or KORE text is read, split or compared here.
//
// The rest of PREMCHECK, the row's form, its reading id against the registry's default and the
// entry's [default], is tools/check.py's, over TOML alone; this script reads of each [[default]]
// row only its `labels`, and its `entry` and `reading` to name it.
// Exit 0 when every label is kore.k's, 1 when one is not (each named on stdout), 2 on a usage error,
// a file it cannot read, or a kore.k the binding does not compile.
//
// TOML is read by Python's tomllib (`python3 -I`), plumbing over structured data, as
// native/tools/premises.ts reads it.

import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const nativeDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const MAIN_MODULE = "KORE-NATIVE";
const SYNTAX_FILE = "kore-syntax.k";

interface Binding {
  compileDefinition(options: {
    definition: string;
    moduleName: string;
    sourceName?: string;
    sources?: { name: string; text: string }[];
  }): { definitionKore: string };
  KoreDefinition: { parse(source: string): { sentences(filter?: { label?: string }): unknown[] } };
}

function usage(message: string): never {
  process.stderr.write(`defaults.ts: ${message}\n`);
  process.stderr.write("usage: defaults.ts --binding BINDING [--defaults FILE] [--kore-k FILE]\n");
  process.exit(2);
}

function readText(file: string): string {
  try {
    return fs.readFileSync(file, "utf8");
  } catch (e) {
    process.stderr.write(`defaults.ts: cannot read ${file}: ${e}\n`);
    process.exit(2);
  }
}

// Of DEFAULTS.toml, each [[default]] row's entry, reading and labels, in order.
function rows(file: string): unknown {
  const script =
    "import json, sys, tomllib\nwith open(sys.argv[1], 'rb') as f:\n    d = tomllib.load(f)\n" +
    "r = d.get('default', [])\n" +
    "json.dump([{k: e.get(k) for k in ('entry', 'reading', 'labels')} if isinstance(e, dict) else None for e in r] if isinstance(r, list) else None, sys.stdout)\n";
  try {
    return JSON.parse(execFileSync("python3", ["-I", "-c", script, file], { encoding: "utf8" }));
  } catch (e) {
    process.stderr.write(`defaults.ts: cannot read ${file}: ${e}\n`);
    process.exit(2);
  }
}

function main(): number {
  const args = process.argv.slice(2);
  let bindingPath: string | undefined;
  let defaultsFile = path.join(nativeDir, "DEFAULTS.toml");
  let koreK = path.join(nativeDir, "kore.k");
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--binding" && i + 1 < args.length) bindingPath = args[++i];
    else if (args[i] === "--defaults" && i + 1 < args.length) defaultsFile = args[++i];
    else if (args[i] === "--kore-k" && i + 1 < args.length) koreK = args[++i];
    else usage(`unknown argument ${args[i]}`);
  }
  if (bindingPath === undefined) usage("--binding is required");
  const table = rows(defaultsFile);
  if (!Array.isArray(table)) usage(`${defaultsFile}: default is not an array of tables`);

  const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
  let definition: ReturnType<Binding["KoreDefinition"]["parse"]>;
  try {
    const compiled = binding.compileDefinition({
      definition: readText(koreK),
      moduleName: MAIN_MODULE,
      sourceName: path.basename(koreK),
      sources: [{ name: SYNTAX_FILE, text: readText(path.join(path.dirname(koreK), SYNTAX_FILE)) }],
    });
    definition = binding.KoreDefinition.parse(compiled.definitionKore);
  } catch (e) {
    process.stderr.write(`defaults.ts: the binding does not compile ${koreK}: ${e}\n`);
    process.exit(2);
  }

  const violations: string[] = [];
  let labels = 0;
  table.forEach((row, i) => {
    const where = `[[default]] ${i + 1}`;
    if (row === null || typeof row !== "object") {
      violations.push(`${where}: not a table`);
      return;
    }
    const r = row as { entry: unknown; reading: unknown; labels: unknown };
    const name = typeof r.reading === "string" ? r.reading : String(r.entry);
    if (!Array.isArray(r.labels) || r.labels.length === 0) {
      violations.push(`${where} (${name}): labels is no non-empty list (tools/check.py names the fault)`);
      return;
    }
    for (const label of r.labels) {
      if (typeof label !== "string" || label === "") {
        violations.push(`${where} (${name}): a label is no non-empty string`);
        continue;
      }
      labels++;
      if (definition.sentences({ label }).length === 0) {
        violations.push(`${where} (${name}): no sentence of ${path.basename(koreK)} carries the label ${label}`);
      }
    }
  });
  for (const s of violations) process.stdout.write(`violation: ${s}\n`);
  process.stdout.write(`${table.length} rows, ${labels} labels, ${violations.length} violations\n`);
  return violations.length === 0 ? 0 : 1;
}

process.exit(main());
