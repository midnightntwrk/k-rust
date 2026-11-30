// bun test adapters/finals-answer.test.mts (in native/; KORE_K_BINDING: the binding's .node file;
// KORE_K_KRUST_DEFINITION: krust's kcompile of kore.k, as krust-direct.mts reads them).
// The object definition is k-rust-kore's canonical-collections fixture, whose SET sort is hooked
// SET.Set; the finals are the KORE texts in finals-answer.fixtures/, ends at that sort of its module
// COLLECTIONS. Every term is read, built and compared by the binding.
import { describe, expect, test } from "bun:test";
import { createRequire } from "node:module";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { doneAnswer, FinalUnread, type FinalsBinding, type KoreKDefinition, type ObjectDefinition } from "./finals-answer.mts";

const here = path.dirname(fileURLToPath(import.meta.url));
const repository = path.resolve(here, "../../../../..");
const bindingPath = process.env.KORE_K_BINDING;
const krust = process.env.KORE_K_KRUST_DEFINITION;
if (!bindingPath || !krust) throw new Error("set KORE_K_BINDING and KORE_K_KRUST_DEFINITION (see the header)");

type Binding = FinalsBinding & {
  openRunnableDefinitionNative(directory: string): KoreKDefinition;
  parseKoreDefinitionNative(source: string): ObjectDefinition;
};
const binding = createRequire(import.meta.url)(path.resolve(bindingPath)) as Binding;
const koreK = binding.openRunnableDefinitionNative(krust);
const object = binding.parseKoreDefinitionNative(
  fs.readFileSync(path.join(repository, "crates/k-rust-kore/tests/fixtures/canonical-collections.kore"), "utf8"),
);
const final = (name: string) => ({ text: fs.readFileSync(path.join(here, "finals-answer.fixtures", `${name}.kore`), "utf8") });
// No program is run here, so no start is in reach: the frame's start is the ground fixture set-1-2
// itself, which only says the start has no free variable (finals-answer.mts, `end`), as every
// fixture final is ground; a fixture with a free variable would be an unbound name.
const START = binding.parseKoreNative(final("set-1-2").text).json;
const SET = { module: "COLLECTIONS", sort: JSON.stringify({ tag: "SortApp", name: "SortSet", args: [] }), start: START };
const done = (...names: string[]) => doneAnswer(binding, koreK, object, SET, names.map(final)).kast;
const same = (left: string, right: string) => binding.kastFirstDifferenceNative(left, right) === null;

describe("finals that differ only in a collection's order", () => {
  test("are one final once canonical: one SetItem", () => {
    // Read as written, the two are two terms of kore.k's grammar: the order is the only cause.
    const written = (name: string) => koreK.parseProgram(final(name).text, "KorePattern").json;
    expect(same(written("set-1-2"), written("set-2-1"))).toBe(false);
    expect(same(done("set-1-2", "set-2-1"), done("set-1-2"))).toBe(true);
    expect(same(done("set-2-1", "set-1-2"), done("set-1-2"))).toBe(true);
  });

  test("two different finals stay two", () => {
    const both = done("set-1-2", "set-1-3");
    expect(same(both, done("set-1-2"))).toBe(false);
    expect(same(both, done("set-1-3"))).toBe(false);
    expect(same(both, done("set-2-1", "set-1-3"))).toBe(true);
  });

  test("no final is .Set", () => {
    const empty = binding.kastApplyNative("done", [binding.kastApplyNative(".Set", [])]);
    expect(same(doneAnswer(binding, koreK, object, SET, []).kast, empty)).toBe(true);
  });

  test("a final given twice is held once", () => {
    expect(same(done("set-1-2", "set-1-2"), done("set-1-2"))).toBe(true);
  });
});

describe("the sort check comes before the normal form", () => {
  test("a final of another sort than the end's is refused", () => {
    const other = { module: "COLLECTIONS", sort: JSON.stringify({ tag: "SortApp", name: "SortMap", args: [] }), start: START };
    expect(() => doneAnswer(binding, koreK, object, other, [final("set-1-2")])).toThrow(FinalUnread);
  });

  test("a final that does not read against the module is refused", () => {
    const absent = { module: "NO-SUCH-MODULE", sort: SET.sort, start: START };
    expect(() => doneAnswer(binding, koreK, object, absent, [final("set-1-2")])).toThrow(FinalUnread);
  });
});
