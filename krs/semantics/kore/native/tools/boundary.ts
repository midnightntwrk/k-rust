// BOUNDARY: where kore.k owes a value, as the harness applies it (DECISIONS.md, 2026-12-09, "Where
// kore.k owes values: the boundary" and "Outside the boundary"; tracker 3.11 Q12). kore.k is written in
// K and cannot call the boundary checker, so the harness applies it: native/tools/expect.ts asks
// `boundaryOf` of every program's text and start, and widens the expectation of a document outside.
//
// The boundary is a property of the text and its start: every fact a ground step relies on (one value,
// no confusion, no junk, injection facts, overload links) is written as a sentence or stated by an
// attribute under its decided default; the attributes agree with the written sentences; no two written
// sentences contradict unless a registered repair resolves it; and the start is ground. The checker
// computes it. Today's checker is B0 (OBLIGATIONS.md T4, "Today's checker B0"): the binding's
// `kompileShape` and the start's `freeVariables`. `boundaryOf` is the one place a checker is called, so
// the multi-module checker (tracker Q7) replaces B0 here and nowhere else.
//
// The verdict has three values, and only `outside` changes what the harness accepts:
//   - inside: B0 holds: kompileShape adds nothing and reports no contradiction, and the start is ground.
//   - outside: some reason maps to a clause of the boundary (`clause` below). The harness accepts
//     `unsupported` or `open` there, and a value only where it is the recorded end.
//   - unjudged: B0 does not hold, but no reason it gives maps to a clause of the boundary: a text
//     kompileShape refuses (several modules, a symbol class it does not shape, an extra mark on inj,
//     ...), or one to which it adds only facts an attribute already states under its decided default.
//     B0 is stricter than the boundary there (OBLIGATIONS.md T4), so the text may be inside, and the
//     harness compares it exactly, as inside (k-rust-a8's amendment 1 to Q12, 2026-12-09: widening a
//     text that is inside would hide an owed value).
//
// What maps to a clause (BOUNDARY_CLAUSES), each from the catalogue's rulings:
//   - unwritten-fact, `no-junk-axiom` added: no attribute states no junk (kk:t396-ctor-attribute-alone
//     (9) and its "What stands": "no junk open everywhere"; a sort's no junk "stays with the written
//     axioms"), so a sort whose no-junk axiom kompileShape adds has that fact neither written nor
//     stated.
//   - unwritten-fact, `no-confusion-axiom` added where kompileShape also adds `constructor{}()`
//     (`constructor-mark`) to one of its two symbols: that symbol carries no constructor mark, so no
//     attribute states the pair's distinctness (t396 states it of symbols carrying the attribute, (4)),
//     and the sentence is not written.
//   - unwritten-fact, `injectivity-axiom` added at a symbol to which kompileShape also adds both
//     `constructor{}()` and `injective{}()`: neither t396 (constructor) nor
//     kk:t493 (injective) states its injectivity, and the sentence is not written.
//   - contradiction, a `contradictions` entry whose no-confusion axiom the text writes (kompileShape
//     does not add it): two written sentences deny each other, and no registered repair covers an
//     overload (DECISIONS.md, 2026-12-09, "No overload repair").
//   - non-ground-start: the start has a free variable.
// Every other addition is no clause: a mark or axiom stated by an attribute already present
// (t396 for a marked constructor's injectivity and distinctness, t400's one value, t397's
// functional{}(), t465's total{}(), assoc{}(), idem{}(), unit{}()), an attribute added to a sentence the
// text writes, and the injection's composition axiom (kk:t399-inj-coherence-convention).
//
// Unmarked symbols at a hooked sort count as inside (DECISIONS.md, 2026-12-09): kompileShape leaves
// them in `left`, never in `applied`, so they give no reason.

export const BOUNDARY_CHECKER = "B0: kompileShape and the start's free variables (OBLIGATIONS.md T4)";

export type BoundaryClause = "unwritten-fact" | "contradiction" | "non-ground-start";

// One reason B0 gives against inside. `clause` is the boundary's clause it maps to, or null where it
// maps to none (BOUNDARY_CLAUSES above).
export interface BoundaryReason {
  clause: BoundaryClause | null;
  kind: string;     // kompileShape's `added` or `kind`, `kompile-shape-refused`, `free-variable`, `start-unread`
  module?: string;
  symbol?: string;  // a symbol, or `S` for a sort's no junk
  detail: string;   // in words, for a reader; nothing reads inside it
}

export interface Boundary {
  verdict: "inside" | "outside" | "unjudged";
  checker: string;
  reasons: BoundaryReason[];
}

type ShapeAdded = { module: string; sentence: number; symbol: string | null; other: string | null; sort: string; added: string };
type ShapeContradiction = { module: string; sentence: number; symbol: string; other: string; sort: string; kind: string };
type ShapeConversion = { applied: ShapeAdded[]; contradictions: ShapeContradiction[] };

// The part of the binding the checker uses.
export interface BoundaryBinding {
  kompileShape(definitionText: string): ShapeConversion;
  parseKore(source: string): { kore: unknown };
  freeVariables(pattern: unknown): unknown[];
}

// The verdict on the text `text` and the start `start` (each a KORE text).
export function boundaryOf(binding: BoundaryBinding, text: string, start: string): Boundary {
  const reasons: BoundaryReason[] = [];
  let shapeHolds = false;
  try {
    const shaped = binding.kompileShape(text);
    // The symbols to which kompileShape adds a mark: the text's declaration does not carry it.
    const marked = (mark: string): Set<string> => new Set(shaped.applied.filter((a) => a.added === mark && a.symbol !== null).map((a) => `${a.module}\u0000${a.symbol}`));
    const noConstructor = marked("constructor-mark"), noInjective = marked("injective-mark");
    const lacks = (set: Set<string>, module: string, symbol: string | null): boolean => symbol !== null && set.has(`${module}\u0000${symbol}`);
    const unwritten = (a: ShapeAdded): boolean =>
      a.added === "no-confusion-axiom" ? lacks(noConstructor, a.module, a.symbol) || lacks(noConstructor, a.module, a.other)
      : a.added === "injectivity-axiom" ? lacks(noConstructor, a.module, a.symbol) && lacks(noInjective, a.module, a.symbol)
      : false;
    for (const a of shaped.applied) {
      if (a.added === "no-junk-axiom") {
        reasons.push({ clause: "unwritten-fact", kind: a.added, module: a.module, symbol: a.sort, detail: `no junk of ${a.sort}: no attribute states it, and no sentence writes it` });
      } else if (unwritten(a)) {
        const who = a.other === null ? `${a.symbol}` : `${a.symbol} and ${a.other}`;
        reasons.push({ clause: "unwritten-fact", kind: a.added, module: a.module, symbol: a.symbol ?? undefined, detail: `${a.added} of ${who}: no mark of the text states it, and no sentence writes it` });
      } else {
        const who = a.symbol === null ? a.sort : a.other === null ? a.symbol : `${a.symbol} and ${a.other}`;
        reasons.push({ clause: null, kind: a.added, module: a.module, symbol: a.symbol ?? undefined, detail: `${a.added} of ${who}: stated by an attribute already present, or written` });
      }
    }
    for (const c of shaped.contradictions) {
      const added = shaped.applied.some((a) => a.added === "no-confusion-axiom" && a.module === c.module
        && ((a.symbol === c.symbol && a.other === c.other) || (a.symbol === c.other && a.other === c.symbol)));
      reasons.push(added
        ? { clause: null, kind: c.kind, module: c.module, symbol: c.symbol, detail: `${c.kind} of ${c.symbol} and ${c.other}: the no-confusion axiom is kompileShape's, not the text's` }
        : { clause: "contradiction", kind: c.kind, module: c.module, symbol: c.symbol, detail: `${c.kind} of ${c.symbol} and ${c.other}: both sentences are written, and no registered repair covers an overload` });
    }
    shapeHolds = shaped.applied.length === 0 && shaped.contradictions.length === 0;
  } catch (e) {
    reasons.push({ clause: null, kind: "kompile-shape-refused", detail: String(e instanceof Error ? e.message : e) });
  }
  let ground = false;
  try {
    const free = binding.freeVariables(binding.parseKore(start).kore);
    ground = free.length === 0;
    if (!ground) reasons.push({ clause: "non-ground-start", kind: "free-variable", detail: `the start has ${free.length} free variable(s)` });
  } catch (e) {
    reasons.push({ clause: null, kind: "start-unread", detail: String(e instanceof Error ? e.message : e) });
  }
  const verdict = reasons.some((r) => r.clause !== null) ? "outside" : shapeHolds && ground ? "inside" : "unjudged";
  return { verdict, checker: BOUNDARY_CHECKER, reasons };
}
