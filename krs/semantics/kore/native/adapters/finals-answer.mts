// finals-answer: the answer cell `done(..)` of a native case whose final configurations an
// implementation computed outside kore.k, in kore.k's own vocabulary (README.md, "The interface",
// (c) and (e)), so that kink compares it with kore.k's answer as a term. Shared by every adapter
// that answers with finals: krust run directly (krust-direct.mts) and the reference-K carrier.
// It reads nothing of any one implementation.
//
//   import { doneAnswer, type Final } from "./finals-answer.mts";
//
//   doneAnswer(binding: FinalsBinding, koreK: KoreKDefinition, object: ObjectDefinition,
//              end: EndFrame, finals: Final[]): DoneAnswer
//
// - `binding`: the k-rust napi binding's native module (KORE_K_BINDING, the
//   k-rust.linux-x64-gnu.node file loaded with `require`), of which it calls parseKoreNative,
//   printKoreNative, endShapeViolationNative, kastApplyNative and printKastNative.
// - `koreK`: krust's kcompile of kore.k opened by the binding,
//   `binding.openRunnableDefinitionNative(dir)` (dir from `krust kcompile kore.k --main-module
//   KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX -o DIR`), of which it calls parseProgram.
// - `object`: the case's own KORE text (its DEF input) read by the binding,
//   `binding.parseKoreDefinitionNative(DEF)`, of which it calls patternViolation and normalizeEnd:
//   the object definition whose declarations the finals are read against, and whose LIST, SET and
//   MAP hook attributes say which applications are collections.
// - `end`: `{ module, sort, start }`, the module whose theory was run (MODULE), the end's sort, as
//   a KORE JSON v1 sort: the start's sort, since a rewrite axiom `\rewrites{S}(L, R)` keeps its
//   sort, so that every state the start reaches is of it; and the start, as a KORE JSON v1
//   document (the program's PGM as the binding reads it): an end is read at each valuation of the
//   start's free variables (../../SCHEMA.md 2.3, the finals row), so the normal form keeps them.
// - `finals`: the final configurations, each `{ json }`, a KORE JSON v1 document as the binding
//   writes one (`{"format":"KORE","version":1,"term":..}`, the form a backend's search response
//   holds once wrapped), or `{ text }`, a KORE pattern's text.
// - The result: `{ kast, text }`, the term `done(S)` as a KAST JSON v4 document and as K text
//   (printKastNative), S the K Set of the finals in normal form: `.Set` for none, `SetItem(P)` for
//   one, `_Set_` of the items for several, in the normal form's order (kink reads a Set up to its
//   structure, so the order decides nothing).
//
// The finals are compared by their end's normal form (../../SCHEMA.md 2.3, "The normal form of a
// conditioned end", CONDNF), in this order:
//   1. The sort check. Each final reads against `end.module` at `end.sort`
//      (`object.patternViolation`: no violation, and `sortMatches`). It comes before the normal
//      form, since absorption, E1 and A3 may drop an ill-sorted subpattern, which the check would
//      then never see. A final that fails is no final of the text, and throws FinalUnread.
//   2. The normal form of the end, `object.normalizeEnd(end.sort, finals, end.start)`
//      (`kore::end_form::normalize_end`): each final's collection laws (C: the unit, associativity
//      and SET/MAP commutativity laws of kk:t34-collection-values [ruling.kore] (2)(b), keyed on
//      the object definition's hook attributes per kk:t405-hook-attribute [ruling.kore] (2), (3)
//      and (5)), then the connective laws, and the list stage: an `\or` at the end's sort split into
//      finals, `\bottom` at it dropped, each final's bound variables renamed (`VarAlpha<n>`, in
//      order of first binder) with the start's free variables kept as written (a final with a free
//      variable the start lacks is an unbound name: the binding throws, and this step throws
//      FinalUnread), and finals that are one pattern merged, as a Set holds an element once (kore.k's `done`,
//      "Stability": "a final reached twice is held once"). Two solutions that differ only in the
//      order of a Set's or a Map's elements, or in the spelling of one condition, denote one
//      configuration and are one final; every written end is its own normal form
//      (tools/expect.ts, WRITTEN_END), so kink compares like with like.
//   3. The shape of an end, read after the normal form (`endShapeViolationNative`): a final that is
//      neither a term nor one term under conditions is no end the schema states, and throws
//      FinalUnread.
// Each final of the normal form is printed as KORE text (printKoreNative) and read at sort
// KorePattern by kore-syntax.k's grammar through krust's kcompile of kore.k (parseProgram): the
// term of kore.k's grammar that the text is, the term kore.k would hold for the same pattern
// (README.md, "The interface", (a): "a text has the same term on both sides"). A final the grammar
// does not read throws FinalUnread, naming its position in the normal form; the caller decides
// what that answers.
//
// Nothing here reads, composes or compares KORE or K as text: the binding parses, builds and
// prints every term.

export interface FinalsBinding {
  parseKoreNative(source: string): { text: string; json: string };
  printKoreNative(json: string, width?: number): string;
  endShapeViolationNative(sortJson: string, finalsJson: string[]): string | null;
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
  patternViolation(module: string, patternJson: string, expectedSortJson?: string): string;
  normalizeEnd(sortJson: string, finalsJson: string[], startJson: string): string[];
}

// The module whose theory was run, the end's sort as a KORE JSON v1 sort (the start's), and the
// start itself as a KORE JSON v1 document, the one whose free variables the end is read under.
export interface EndFrame {
  module: string;
  sort: string;
  start: string;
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
  end: EndFrame,
  finals: Final[],
): DoneAnswer {
  if (koreK.mainModule !== "KORE-NATIVE" || koreK.syntaxModule !== "KORE-NATIVE-SYNTAX") {
    throw new Error(`the kcompiled definition is ${koreK.mainModule} over ${koreK.syntaxModule}, not kore.k`);
  }
  const message = (e: unknown) => (e instanceof Error ? e.message : String(e));
  // 1. The sort check, before any normal form.
  const written = finals.map((final, index) => {
    let json: string;
    let reading: { violation: unknown; sortMatches: boolean | null; sort: unknown };
    try {
      json = "json" in final ? final.json : binding.parseKoreNative(final.text).json;
      reading = JSON.parse(object.patternViolation(end.module, json, end.sort));
    } catch (e) {
      throw new FinalUnread(`final ${index} cannot be read against module ${end.module}: ${message(e)}`);
    }
    if (reading.violation !== null || reading.sortMatches !== true) {
      throw new FinalUnread(`final ${index} does not read against module ${end.module} at the end's sort: ${JSON.stringify(reading.violation ?? { sort: reading.sort })}`);
    }
    return json;
  });
  // 2. The normal form of the end; 3. its shape.
  let normal: string[];
  let shape: string | null;
  try {
    normal = object.normalizeEnd(end.sort, written, end.start);
    shape = binding.endShapeViolationNative(end.sort, normal);
  } catch (e) {
    throw new FinalUnread(`the finals have no normal form: ${message(e)}`);
  }
  if (shape !== null) throw new FinalUnread(`the normal form's final ${JSON.parse(shape).index} has no end's shape: ${JSON.parse(shape).message}`);
  const patterns = normal.map((json, index) => {
    try {
      return koreK.parseProgram(binding.printKoreNative(json), "KorePattern", `final-${index}.kore`).json;
    } catch (e) {
      throw new FinalUnread(`final ${index} of the normal form is no KorePattern of kore.k's grammar: ${message(e)}`);
    }
  });
  const items = patterns.map((pattern) => binding.kastApplyNative(SET_ITEM, [pattern]));
  let set = items.length === 0 ? binding.kastApplyNative(SET_UNIT, []) : items[items.length - 1];
  for (let i = items.length - 2; i >= 0; i--) set = binding.kastApplyNative(SET_CONCAT, [items[i], set]);
  const kast = binding.kastApplyNative(DONE, [set]);
  return { kast, text: binding.printKastNative(kast) };
}
