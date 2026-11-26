// The premise check of the native kore.k's mutations (k-rust-a8's ruling, 2026-11-27).
//
//   bun  native/tools/premises.ts [--premises FILE] [--mutations FILE]
//   node native/tools/premises.ts [--premises FILE] [--mutations FILE]
//
// FILE defaults to native/PREMISES.toml and native/MUTATIONS.toml. A premise is a ruling kore.k
// reads (README.md), named once; a mutation breaks one or more of them. PREMISES.toml holds that as
// data, beside MUTATIONS.toml, because kink-flow's reader of MUTATIONS.toml admits no other key
// (kink/crates/kink-flow/src/mutation.rs, `known_keys` at the top level and per mutation):
//   premises = [NAME, ...]           the declared premises
//   [exempt]    NAME = "REASON"      a premise no mutation breaks, with the reason it is exempt
//   [mutations] ID = [NAME, ...]     each mutation of MUTATIONS.toml, by id, and what it breaks
// It checks three things, and that the side file and the list name the same mutations:
//   (i)   the premises are a declared list, each a non-empty name, none twice;
//   (ii)  every mutation names only listed premises, at least one, none twice; every mutation of
//         MUTATIONS.toml has an entry, and every entry names a mutation of it;
//   (iii) every premise is broken by some mutation, or exempted with a reason; an exemption names
//         a listed premise that no mutation breaks.
// Names and ids are compared by whole-value equality only. It reads TOML fields only: the
// premises, the exemptions, the entries, and of MUTATIONS.toml the `id` of each `[[mutation]]`. No
// comment and no description string (`misunderstanding` included) is read, and no K or KORE.
// Exit 0 when every check holds, 1 on a violation (each named on stdout), 2 on a usage error or a
// file it cannot read.
//
// TOML is read by Python's tomllib (`python3 -I`), plumbing over structured data, as
// native/tools/expect.ts reads it; both runtimes read it the same way.

import { execFileSync } from "node:child_process";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

const nativeDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

function usage(message: string): never {
  process.stderr.write(`premises.ts: ${message}\n`);
  process.stderr.write("usage: premises.ts [--premises FILE] [--mutations FILE]\n");
  process.exit(2);
}

function python(script: string, file: string): unknown {
  try {
    return JSON.parse(execFileSync("python3", ["-I", "-c", script, file], { encoding: "utf8" }));
  } catch (e) {
    process.stderr.write(`premises.ts: cannot read ${file}: ${e}\n`);
    process.exit(2);
  }
}

// The whole of PREMISES.toml, as JSON.
function readToml(file: string): unknown {
  return python("import json, sys, tomllib\nwith open(sys.argv[1], 'rb') as f:\n    json.dump(tomllib.load(f), sys.stdout)\n", file);
}

// Of MUTATIONS.toml, only the `id` field of each `[[mutation]]`, in list order (null where absent).
function mutationIds(file: string): unknown {
  return python("import json, sys, tomllib\nwith open(sys.argv[1], 'rb') as f:\n    d = tomllib.load(f)\nm = d.get('mutation', [])\njson.dump([e.get('id') if isinstance(e, dict) else None for e in m] if isinstance(m, list) else None, sys.stdout)\n", file);
}

const isTable = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v);
const isName = (v: unknown): v is string => typeof v === "string" && v !== "";

function main(): number {
  const args = process.argv.slice(2);
  let premisesFile = path.join(nativeDir, "PREMISES.toml");
  let mutationsFile = path.join(nativeDir, "MUTATIONS.toml");
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--premises" && i + 1 < args.length) premisesFile = args[++i];
    else if (args[i] === "--mutations" && i + 1 < args.length) mutationsFile = args[++i];
    else usage(`unknown argument ${args[i]}`);
  }
  const doc = readToml(premisesFile);
  const ids = mutationIds(mutationsFile);
  const violations: string[] = [];
  const v = (s: string) => violations.push(s);
  if (!isTable(doc)) usage(`${premisesFile} is not a table`);
  for (const key of Object.keys(doc)) {
    if (key !== "premises" && key !== "exempt" && key !== "mutations") v(`unknown key ${key}: the keys are premises, exempt and mutations`);
  }

  // (i) the premises, a declared list.
  const premises = new Set<string>();
  if (!Array.isArray(doc.premises) || doc.premises.length === 0) {
    v("premises: not a non-empty list");
  } else {
    doc.premises.forEach((p, i) => {
      if (!isName(p)) v(`premises[${i}]: not a non-empty name`);
      else if (premises.has(p)) v(`premises: ${p} listed twice`);
      else premises.add(p);
    });
  }

  // (ii) every mutation names only listed premises; the side file and the list agree on the ids.
  const broken = new Set<string>();
  const entries = doc.mutations ?? {};
  if (!isTable(entries)) v("mutations: not a table");
  const listed = new Set<string>();
  if (!Array.isArray(ids)) {
    v("MUTATIONS.toml: no [[mutation]] list");
  } else {
    ids.forEach((id, i) => {
      if (!isName(id)) v(`MUTATIONS.toml mutation[${i}]: no id`);
      else listed.add(id);
    });
  }
  if (isTable(entries)) {
    for (const [id, names] of Object.entries(entries)) {
      if (!listed.has(id)) v(`mutations.${id}: no mutation of MUTATIONS.toml has this id`);
      if (!Array.isArray(names) || names.length === 0) {
        v(`mutations.${id}: not a non-empty list of premises`);
        continue;
      }
      const seen = new Set<string>();
      names.forEach((n, i) => {
        if (!isName(n)) v(`mutations.${id}[${i}]: not a non-empty name`);
        else if (seen.has(n)) v(`mutations.${id}: ${n} named twice`);
        else if (!premises.has(n)) v(`mutations.${id}: ${n} is no listed premise`);
        else {
          seen.add(n);
          broken.add(n);
        }
      });
    }
    for (const id of listed) {
      if (!Object.hasOwn(entries, id)) v(`mutation ${id}: no entry in mutations`);
    }
  }

  // (iii) every premise broken by some mutation, or exempted with a reason.
  const exempt = doc.exempt ?? {};
  const exempted = new Set<string>();
  if (!isTable(exempt)) {
    v("exempt: not a table");
  } else {
    for (const [name, reason] of Object.entries(exempt)) {
      if (!premises.has(name)) v(`exempt.${name}: no listed premise`);
      else if (typeof reason !== "string" || reason.trim() === "") v(`exempt.${name}: no reason`);
      else if (broken.has(name)) v(`exempt.${name}: exempted, but a mutation breaks it`);
      exempted.add(name);
    }
  }
  for (const p of premises) {
    if (!broken.has(p) && !exempted.has(p)) v(`premise ${p}: no mutation breaks it, and it is not exempted`);
  }

  for (const s of violations) process.stdout.write(`violation: ${s}\n`);
  process.stdout.write(`${premises.size} premises, ${listed.size} mutations, ${exempted.size} exempt, ${violations.length} violations\n`);
  return violations.length === 0 ? 0 : 1;
}

process.exit(main());
