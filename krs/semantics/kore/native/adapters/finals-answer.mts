// finals-answer: the answer cell `done(..)` of a native case whose final configurations an
// implementation computed outside kore.k, in kore.k's own vocabulary (README.md, "The interface",
// (c) and (e)), so that kink compares it with kore.k's answer as a term. Shared by every adapter
// that answers with finals: krust run directly (krust-direct.mts) and the reference-K carrier.
// It reads nothing of any one implementation.
//
//   import { doneAnswer, type Final } from "./finals-answer.mts";
//
//   doneAnswer(binding: FinalsBinding, koreK: KoreKDefinition, object: ObjectDefinition,
//              finals: Final[]): DoneAnswer
//
// - `binding`: the k-rust napi binding's native module (KORE_K_BINDING, the
//   k-rust.linux-x64-gnu.node file loaded with `require`), of which it calls printKoreNative,
//   kastApplyNative, kastFirstDifferenceNative and printKastNative.
// - `koreK`: krust's kcompile of kore.k opened by the binding,
//   `binding.openRunnableDefinitionNative(dir)` (dir from `krust kcompile kore.k --main-module
//   KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`), of which it calls parseProgram.
// - `object`: the case's own KORE text (its DEF input) read by the binding,
//   `binding.parseKoreDefinitionNative(DEF)`, of which it calls orderCollections: the object
//   definition whose LIST, SET and MAP hook attributes say which applications are collections.
// - `finals`: the final configurations, each `{ json }`, a KORE JSON v1 document as the binding
//   writes one (`{"format":"KORE","version":1,"term":..}`, the form a backend's search response
//   holds once wrapped), or `{ text }`, a KORE pattern's text.
// - The result: `{ kast, text }`, the term `done(S)` as a KAST JSON v4 document and as K text
//   (printKastNative), S the K Set of the finals: `.Set` for none, `SetItem(P)` for one, `_Set_`
//   of the items for several, in the order given (kink reads a Set up to its structure, so the
//   order decides nothing). A final given twice is held once, its first place kept: a Set holds an
//   element once, as kore.k's `done` does ("Stability": "a final reached twice is held once").
//
// Two finals are one where their canonical forms are one term. Each final is first written in
// the canonical form of its object-level collections, `object.orderCollections`
// (`kore::canonical::order_collections`, the unit, associativity and SET/MAP commutativity laws of
// kk:t34-collection-values [ruling.kore] (2)(b), keyed on the object definition's hook attributes
// per kk:t405-hook-attribute [ruling.kore] (2), (3) and (5)): two solutions that differ only in
// the order of a Set's or a Map's elements denote one configuration, and kink judges ends by that
// same canonical form. Only then is it compared with the earlier ones (kastFirstDifferenceNative
// null over their kore.k terms), and the canonical form is what enters the Set.
//
// Each final is printed as KORE text (printKoreNative, a JSON one), put in canonical form, then
// read at sort KorePattern by kore-syntax.k's grammar through krust's kcompile of kore.k
// (parseProgram): the term of
// kore.k's grammar that the text is, the term kore.k would hold for the same pattern (README.md,
// "The interface", (a): "a text has the same term on both sides"). A final the grammar does not
// read throws, naming its position in the list; the caller decides what that answers.
//
// Nothing here reads, composes or compares KORE or K as text: the binding parses, builds and
// prints every term.

export interface FinalsBinding {
  printKoreNative(json: string, width?: number): string;
  kastApplyNative(label: string, args: string[]): string;
  kastFirstDifferenceNative(left: string, right: string): number[] | null;
  printKastNative(json: string): string;
}

export interface KoreKDefinition {
  readonly mainModule: string;
  readonly syntaxModule: string;
  parseProgram(text: string, sort: string, sourceName?: string): { text?: string; json: string };
}

export interface ObjectDefinition {
  orderCollections(pattern: string, width?: number): string;
}

export type Final = { json: string } | { text: string };

export interface DoneAnswer {
  kast: string;
  text: string;
}

export class FinalUnread extends Error {}

// The labels of kore.k's answer and of K's Set (kore.k, `syntax Answer ::= done(Set)`; SET).
const DONE = "done";
const SET_ITEM = "SetItem";
const SET_CONCAT = "_Set_";
const SET_UNIT = ".Set";

export function doneAnswer(
  binding: FinalsBinding,
  koreK: KoreKDefinition,
  object: ObjectDefinition,
  finals: Final[],
): DoneAnswer {
  if (koreK.mainModule !== "KORE-NATIVE" || koreK.syntaxModule !== "KORE-NATIVE-SYNTAX") {
    throw new Error(`the kcompiled definition is ${koreK.mainModule} over ${koreK.syntaxModule}, not kore.k`);
  }
  const patterns: string[] = [];
  finals.forEach((final, index) => {
    const written = "json" in final ? binding.printKoreNative(final.json) : final.text;
    let pattern: string;
    try {
      const canonical = object.orderCollections(written);
      pattern = koreK.parseProgram(canonical, "KorePattern", `final-${index}.kore`).json;
    } catch (e) {
      throw new FinalUnread(`final ${index} is no KorePattern of kore.k's grammar: ${e instanceof Error ? e.message : e}`);
    }
    if (!patterns.some((earlier) => binding.kastFirstDifferenceNative(earlier, pattern) === null)) patterns.push(pattern);
  });
  const items = patterns.map((pattern) => binding.kastApplyNative(SET_ITEM, [pattern]));
  let set = items.length === 0 ? binding.kastApplyNative(SET_UNIT, []) : items[items.length - 1];
  for (let i = items.length - 2; i >= 0; i--) set = binding.kastApplyNative(SET_CONCAT, [items[i], set]);
  const kast = binding.kastApplyNative(DONE, [set]);
  return { kast, text: binding.printKastNative(kast) };
}
