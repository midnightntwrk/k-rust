// BOUNDARY: where kore.k owes a value, as the harness applies it (DECISIONS.md, 2026-12-09, "Where
// kore.k owes values: the boundary" and "Outside the boundary"; tracker 3.11 Q12). kore.k is written in
// K and cannot call the boundary checker, so the harness applies it: native/tools/expect.ts asks
// `boundaryOf` of every program's text, module and start, and widens the expectation of a document outside.
//
// The boundary is a property of the text and its start: every fact a ground step relies on (one value,
// no confusion, no junk, injection facts, overload links) is written as a sentence or stated by an
// attribute under its decided default; the attributes agree with the written sentences; no two written
// sentences contradict unless a registered repair resolves it; and the start is ground. Two checkers
// compute it here, and `boundaryOf` is the one place either is called, so a later slice replaces them
// here and nowhere else:
//   - the text's clauses: k-rust-kore's `kore::boundary`, the binding's `kompileBoundary(text, module)`
//     (tracker Q7), over the modules the main module reaches by its imports;
//   - the start's clause (tracker Q19): the binding's `freeVariables` of the start, which must be empty.
//
// The verdict has three values, and only `outside` changes what the harness accepts:
//   - outside: some reason is a failed clause of the boundary: one of `kompileBoundary`'s `outside`
//     reasons (`unstated-fact`, `equated-constructor`, `overload-vs-no-confusion`, each a clause by
//     construction), or a free variable in the start (`non-ground-start`). The harness accepts
//     `unsupported` or `open` there, and a value only where it is the recorded end.
//   - inside: `kompileBoundary` answers inside and the start is ground. The checker's slices do not yet
//     read every clause, so inside is an upper bound ("inside per" the slice BOUNDARY_CHECKER names).
//   - unjudged: neither: the checker does not read the whole scope (its `unjudged` reasons), refuses the
//     text, or the start is not read. The harness compares such a program exactly, as inside: widening a
//     text that may be inside would hide an owed value (k-rust-a8's amendment 1 to Q12, 2026-12-09).

// The checker named by what it reads, never by a commit (DEEPREVIEW K002: a commit named here went
// stale when a later commit rewrote the checker without renaming it). A change of what it reads
// changes this string, so every BOUNDARY row and OWED's source say which checker gave them.
export const BOUNDARY_CHECKER =
  "kompileBoundary slice 3 (k-rust-kore kore::boundary) as BOUNDALIAS2 reads: errata and t207 (3)'s held-open sentence matched as their aliases expand them, t100 (4)'s errata at no (2) (i) unit shape, t100 (2)'s other shapes open, t833's variant read as its fact, no t396 facts at overload members, t396's facts at evaluated anywhere constructors, t493 (b) at a bare-variable right side, t493 (b) at a function+anywhere symbol (K225), t831 (2) at a function's values, a \\top overload axiom read as stating nothing, every overload member's unwritten facts that t407's overload-equal states stated at a family its policy's closure test reads as closed under meets and unjudged elsewhere (K233, K233B), the overload equation up to its variables' names; inside is an upper bound until the checker is complete; and the start's freeVariables";

// One reason against inside. `clause` is the boundary's clause it is a failure of, or null for a limit of
// the checker; `kind` is the checker's own name for it.
export interface BoundaryReason {
  clause: string | null;
  kind: string;
  detail: string;   // in words, for a reader; nothing reads inside it
}

export interface Boundary {
  verdict: "inside" | "outside" | "unjudged";
  checker: string;
  reasons: BoundaryReason[];
}

type CheckerReason = { module: string; sentence: number | null; clause: string; fact: string | null; form: string | null; symbols: string[] };
type CheckerVerdict = { verdict: "inside" | "outside" | "unjudged"; outside: CheckerReason[]; unjudged: CheckerReason[] };

// The part of the binding the checkers use.
export interface BoundaryBinding {
  kompileBoundary(definitionText: string, mainModule: string): CheckerVerdict;
  parseKore(source: string): { kore: unknown };
  freeVariables(pattern: unknown): unknown[];
}

// Names the checker functions a binding lacks; empty where it has them all. A caller refuses to write
// verdicts with a binding that lacks one: every program would come out unjudged.
export function missingCheckers(binding: Partial<Record<keyof BoundaryBinding, unknown>>): string[] {
  return (["kompileBoundary", "parseKore", "freeVariables"] as const).filter((f) => typeof binding[f] !== "function");
}

const detailOf = (r: CheckerReason): string =>
  `${r.clause}${r.fact === null ? "" : ` (${r.fact})`}${r.form === null ? "" : ` (${r.form})`} at ${r.module}${r.sentence === null ? "" : `#${r.sentence}`}${r.symbols.length === 0 ? "" : `: ${r.symbols.join(", ")}`}`;

// The verdict on the text `text` read at its module `module`, and the start `start` (each a KORE text).
export function boundaryOf(binding: BoundaryBinding, text: string, module: string, start: string): Boundary {
  const reasons: BoundaryReason[] = [];
  let textInside = false;
  let checked: CheckerVerdict | undefined;
  try {
    checked = binding.kompileBoundary(text, module);
  } catch (e) {
    reasons.push({ clause: null, kind: "checker-refused", detail: String(e instanceof Error ? e.message : e) });
  }
  if (checked !== undefined) {
    for (const r of checked.outside) reasons.push({ clause: r.clause, kind: r.clause, detail: detailOf(r) });
    for (const r of checked.unjudged) reasons.push({ clause: null, kind: r.clause, detail: detailOf(r) });
    textInside = checked.verdict === "inside";
  }
  let ground = false;
  try {
    const free = binding.freeVariables(binding.parseKore(start).kore);
    ground = free.length === 0;
    if (!ground) reasons.push({ clause: "non-ground-start", kind: "non-ground-start", detail: `the start has ${free.length} free variable(s)` });
  } catch (e) {
    reasons.push({ clause: null, kind: "start-unread", detail: String(e instanceof Error ? e.message : e) });
  }
  const verdict = reasons.some((r) => r.clause !== null) ? "outside" : textInside && ground ? "inside" : "unjudged";
  return { verdict, checker: BOUNDARY_CHECKER, reasons };
}
