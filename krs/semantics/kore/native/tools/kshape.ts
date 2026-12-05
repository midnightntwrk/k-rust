// The K-shape conversion of the hand-written controls (KK-KSHAPE, TICKETS.toml; DECISIONS.md "Hand-written
// controls become K-shaped"), its mechanical part.
//
//   bun native/tools/kshape.ts plan    --binding BINDING --out DIR [ID...]
//   bun native/tools/kshape.ts compare --binding BINDING --definition DEF --orig DIR1 --shaped DIR2 [ID...]
//   bun native/tools/kshape.ts apply   --binding BINDING ID...
//
// Run from native/. BINDING is the napi binding's entry (dist/index.js) of a build that has
// `kompileShape` with its `left` and `readings` (main at FORMRW-5, 1f32d17cef, or later); DEF is `krust kcompile native/kore.k ...` as for native/tools/expect.ts.
//
// A control's text is controls/<id>/<id>.kore (README.md, "Controls"). `kompileShape` writes the control
// kompile writes for the same declarations: each constructor's marks (constructor, functional, injective)
// and kompile's functional, injectivity, no-confusion and no-junk axioms, every input byte kept. This tool
// never reads or writes KORE itself: it passes a text's bytes to the binding and writes the bytes the
// binding returns.
//
// plan: classifies every control (or the IDs named) and writes DIR/<id>.kore, the shaped text, for each
// candidate, and DIR/plan.json, one row per control. A control is NOT a candidate (left unconverted, and
// listed with the reason) where:
//   - `starting-list`: it is on KK-KSHAPE's starting list of 33 (c113, which markFreeConstructors refuses,
//     and the 32 controls whose symbols it keeps from the hypothesis): converted by hand;
//   - `kept-by-hand`: KEPT_BY_HAND below names it, with the reason;
//   - `cites-t396-t397`: its end.toml argument cites kk:t396-ctor-attribute-alone or
//     kk:t397-functional-attribute-alone, entries about unmarked symbols: converted by hand or kept
//     unmarked on purpose;
//   - `refused`: kompileShape throws (the message is kept);
//   - `contradictions`: kompileShape reports contradicting axiom pairs, which must be ruled on first;
//   - `shaped`: kompileShape adds nothing; the text is already K-shaped;
//   - `invalid`, `not-fixed-point`, `hypothesis-left`: the shaped text breaks validity(), gains more
//     from a second kompileShape, or still takes a mark or leaves a symbol at the reference legs' step 0
//     (beyond the symbols at a hooked sort kompileShape itself leaves, its `left`);
//   - `takes-reading`: kompileShape's `readings` is not empty (the row lists them by catalogue
//     id): the shaped text writes as a sentence what the text states only under a reading of its
//     attributes (kk:t397-functional-attribute-alone#functional-axiom, the functional axiom of a
//     symbol it leaves at a hooked sort), so it means the original only under that reading;
//   - `multi-block`: end.toml has several [[end]] blocks (documents under other READINGS), which
//     compare does not run.
// compare: DIR1/<id>.out and DIR2/<id>.out are krust krun outputs (`--sort KorePattern`) of the control's
// original and shaped texts under DEF. For each it reads the answer cell's items through the binding and
// says whether the shaped answer equals the original one and the control's kore-k.toml end
// (kastFirstDifference), printing both answers where they differ. A control is converted only where its
// answer is unchanged.
// apply: writes kompileShape's text over controls/<id>/<id>.kore for each ID, refusing any ID plan would
// not make a candidate.
import { readFileSync, writeFileSync, existsSync, readdirSync, mkdirSync } from "fs";

// KK-KSHAPE's starting list (TICKETS.toml, measured 2026-11-29 at main b4d808381d).
const STARTING_LIST = new Set([
  "c113-t407-not-meet-closed",
  "c97-kerr-t100-unit", "c98-kerr-t100-unit-step", "c99-kerr-t100-unit-unruled", "c103-kerr-t100-parametric",
  "c104-kerr-unit-undeclared", "c106-kerr-t100-b-swapped", "c107-kerr-t100-a-parametric",
  "c108-kerr-unit-undeclared-step", "c112-judge-t100-a-alias",
  "c131-kd400-t397-functional-unselected", "c132-kd400-t493-injective-unselected",
  "c134-kd400-t464-total-unselected", "c135-kd400-one-value-unselected", "c173-nomodel-unit-c-unvalued",
  "c380-ovl-covered-lower", "c381-ovl-uncovered-ticket", "c640-ovl-not-meet-closed", "c641-ovl-covered-down",
  "c440-param-inj-step", "c442-param-inj-unwritten-pair", "c443-param-inj-triangle", "c444-inj-ctor-apart",
  "c445-inj-ctor-cycle", "c446-inj-ctor-overload", "c448-inj-ctor-chain", "c470-inj-same-sort-not-identity",
  "c700-inj-closure-pair", "c701-inj-inj-apart", "c702-inj-inj-common-lower",
  "c780-nd-t451-choice-int-injections", "c781-nd-choice-inj-source-below", "c447-inj-ctor-idem",
]);
if (STARTING_LIST.size !== 33) throw new Error(`starting list holds ${STARTING_LIST.size}, not 33`);

// Controls deliberately unmarked (KSHAPE1, KSHAPE2, 2026-11-29): kept from the conversion on purpose,
// whatever kore.k answers on the shaped text, because the added sentences remove the point the argument
// derives the end from, contradict what it says the text is, or the unmarked text is a fixture. Each
// end.toml argument opens with the same reason ("Deliberately unmarked (KK-KSHAPE; ...)").
const KEPT_BY_HAND: Record<string, string> = {
  "c27-and-silent-first": "h's added one-value axiom states what kk:t465-total-with-function reads from h's attributes, the conjunct c27 and c28 order (KK-EQ-TOTAL-ATTR's until T465)",
  "c28-and-total-first": "as c27",
  "c63-c1-set-concat-common": "SET.concat's added idem law states a value at a shared item; the argument says no axiom states one",
  "c931-kdnank-nan-spelling-set": "as c63: SET.concat's idem law added",
  "c102-kerr-t35-implies-kept": "the added idem law is t35's unconditional form, which c102 is written not to hold",
  "c20-ends-undecided": "the added no-confusion axiom states that b and c are apart, the fact c20's end rests on missing",
  "c100-kerr-t100-no-unit": "the argument says no symbol carries constructor{}(); c98's near miss, shaped by hand with c98",
  "c60-c1-map-lookup-present": "the argument says no sentence of the text applies unit, elem, concat or lookup; the added one-value axioms of unit and elem apply them",
  "c61-c1-map-lookup-missing": "the argument says the text has no axiom",
  "c62-c1-map-concat-shared": "the argument says the text has no axiom",
  "c932-kdnank-nan-spelling-map": "the argument says the text has no axiom",
  "c421-nd-t206-choice-empty": "the argument says the text has no axiom",
  "c1-t409-alone": "adapters/reference-k-direct.test.mts runs its unmarked text as the free-constructors fixture (step 0c, 'marked')",
  "c703-rhs-bottom-blocks": "adapters/reference-k-direct.test.mts runs its unmarked text as a free-constructors fixture ('marked')",
  "c82-mainmod-t462-module-absent": "the argument says the text is kk:t462-requested-module-absent's .kore file byte for byte, copied; the shaped text is not",
  "c900-cases3-t34-list-order": "the added unit laws and one-value axiom of cat state no value LIST.concat's hook does not, so the four finals stand by meaning on either text; kore.k reads no equation of a hooked symbol (KK-WAVE0-S2-HOOK-EQ), and the text exists to kill two t34 mutations",
  // KSHAPE3a (2026-11-29): a total hook's added one-value axiom at element arguments removes a no-value
  // reading the argument holds open; or the added axioms state what the argument says the text is silent on.
  "c205-strslice-t171-substr-empty": "sub's added one-value axiom gives sub(\"abc\", 1, 1) a value, which t171's reading prose-holds denies; the argument holds that reading open",
  "c207-strslice-t176-count-empty": "cnt's added one-value axiom gives cnt(\"ab\", \"\") a value, which t176's reading 1898-holds denies; the argument holds that reading open",
  "c264-strslice-t176-replaceall-empty": "as c207: rpa's added one-value axiom gives rpa(\"ab\", \"\", \"x\") a value, which t176's reading 1898-holds denies",
  "c402-setvar-rhs-both-sides": "the added injectivity axioms and the no-junk axiom of SortS{} state what the argument says the text says nothing of: whether b is injective and what else SortS{} holds",
  // KSHAPE5 (2026-11-29), the test stated: a reading of a point the end rests on gives no value at
  // element arguments of a symbol whose one-value axiom the shaped text adds.
  "c796-kd790-t790-endian-swapped": "i2b's added one-value axiom gives i2b(2, 258, LblbigEndianBytes) a value, which t790's reading rest (some-or-none, the mutant t790-rest-taken this control kills) leaves possibly none at those element arguments",
  "c797-kd790-t790-sign-swapped": "as c796: b2i's added one-value axiom gives b2i(<FF FE>, BE, LblsignedBytes) a value, which t790's reading rest leaves possibly none",
  "c798-kd790-t790-id-renamed": "as c796: i2b's added one-value axiom gives i2b(2, 258, le) a value, which t790's reading rest leaves possibly none",
  "c799-kd790-t790-kywd-renamed": "as c796: i2b's added one-value axiom gives i2b(2, 258, LbllittleEndianBytes) a value, which t790's reading rest leaves possibly none",
  "c1338-t495-described-defined": "as c796: i2b's added one-value axiom gives i2b(2, 257, le) a value, which t790's reading rest leaves possibly none",
  // FNARGS, FNREAD (2026-11-30): h carries a function attribute written with an argument (by-name,
  // kk:t811-function-attribute-arguments) beside total{}(); as c27 and c28, the added one-value axiom
  // removes the point their interim end names (KK-EQ-TOTAL-ATTR, kk:t465-total-with-function's reader).
  "c2200-fnargs-string-total": "as c27: kompileShape adds h's functional mark and one-value axiom, which states what kk:t465-total-with-function reads from h's attributes and removes the point the interim end names",
  "c2202-fnargs-bare-beside": "as c2200: kompileShape adds h's functional mark and one-value axiom",
  // T465 (2026-12-01): h carries function{}() and total{}() alone, the case kk:t465-total-with-function
  // rules; the added one-value axiom would state h's one value and remove the point the control shows.
  "c4070-t465-total-uninspected": "as c2200: kompileShape adds h's functional mark and one-value axiom, which states what kk:t465-total-with-function reads from h's attributes",
  // KDHOOKTOTAL2 (2026-12-05): the end's id is t465 because no one-value sentence of f is written;
  // the added one-value axiom would be one, and would add kk:t836-written-facts-no-denotation's route.
  "c5441-kdhooktotal2-t465-ceil-domain-total-head": "as c4070: kompileShape adds f's functional mark and one-value axiom, a written one-value sentence the no model's ids turn on",
  // KDITEPROBE (2026-12-05): c623's text with pick's one-value sentence not written, so that the no model
  // at the failing KEQUAL.ite instance rests on pick's function{}() and total{}() alone (t465).
  "c5444-kditeprobe-keqite-instance-total-unwritten": "as c5441: kompileShape adds pick's functional mark and one-value axiom, a written one-value sentence the no model's ids turn on",
  "c5445-kditeprobe-keqite-instance-total-unjunked": "as c5444, and S's no-junk sentence, which the control leaves out so that the no-junk count does not stand before the no model",
  "c5446-kditeprobe-keqite-mirror-instance-total-unjunked": "as c5445, at the mirror declaration (pick's result its second sort variable)",
  // KDITEFIX (2026-12-05, a8 and e1): c5445's text with pick declared functional{}() in place of total{}().
  "c5447-kditefix-keqite-instance-functional-unjunked": "as c5445: kompileShape adds pick's one-value axiom, a written one-value sentence the no model's ids turn on, and S's no-junk sentence",
};

const args = process.argv.slice(2);
const mode = args.shift();
const opt = (name: string): string | undefined => {
  const i = args.indexOf(name);
  if (i < 0) return undefined;
  const v = args[i + 1];
  args.splice(i, 2);
  return v;
};
const bindingPath = opt("--binding");
if (!bindingPath || !mode) { console.error("usage: see the header of native/tools/kshape.ts"); process.exit(2); }
const b = require(bindingPath);
const CONTROLS = "controls";
const textOf = (id: string) => `${CONTROLS}/${id}/${id}.kore`;
const allIds = () => readdirSync(CONTROLS).filter((d) => existsSync(textOf(d))).sort();

type Row = { id: string; status: string; reason?: string; added?: Record<string, number>; skipped?: unknown[]; readings?: string[] };

function classify(id: string): { row: Row; text?: string } {
  if (STARTING_LIST.has(id)) return { row: { id, status: "starting-list" } };
  if (id in KEPT_BY_HAND) return { row: { id, status: "kept-by-hand", reason: KEPT_BY_HAND[id] } };
  const end = Bun.TOML.parse(readFileSync(`${CONTROLS}/${id}/end.toml`, "utf8")) as any;
  const arg: string = end.argument ?? "";
  if (arg.includes("t396") || arg.includes("t397")) return { row: { id, status: "cites-t396-t397" } };
  let conv: any;
  try {
    conv = b.kompileShape(readFileSync(textOf(id), "utf8"));
  } catch (e) {
    return { row: { id, status: "refused", reason: (e as Error).message } };
  }
  if (conv.contradictions.length > 0) {
    return { row: { id, status: "contradictions", reason: JSON.stringify(conv.contradictions) } };
  }
  if (conv.applied.length === 0) return { row: { id, status: "shaped" } };
  // The shaped text must be valid, a fixed point of kompileShape, and need no hypothesis at the
  // reference legs' step 0 (adapters/reference-k-direct.mts: addHasDomainValues, wrapRewriteSides,
  // then markFreeConstructors marks nothing and leaves no symbol but those kompileShape itself
  // leaves). kompileShape's `left` (FORMRW-3) is a symbol marked neither way at a sort carrying a
  // hook, no constructor since the hook fixes the sort's elements (kk:t405-hook-attribute D, (6),
  // (12); kk:t396-ctor-attribute-alone (13)): the shaped text gives it no mark and no axiom, and
  // step 0c leaves it for the same reason, taking no hypothesis. Any other symbol step 0c leaves
  // (sortInjection, anywhere, ..) keeps the control unconverted, as before.
  const violation = b.KoreDefinition.parse(conv.text).validity();
  if (violation) return { row: { id, status: "invalid", reason: JSON.stringify(violation) } };
  if (b.kompileShape(conv.text).applied.length !== 0) return { row: { id, status: "not-fixed-point" } };
  const marked = b.markFreeConstructors(b.wrapRewriteSides(b.addHasDomainValues(conv.text).text).text);
  if (!Array.isArray(conv.left)) throw new Error("the binding's kompileShape reports no `left`: use a build from main at FORMRW-3 (8dc4114cc6) or later");
  const leftByShape = new Set(conv.left.map((l: any) => `${l.module}\u0000${l.symbol}\u0000${l.mark}`));
  const left = marked.left.filter((l: any) => !leftByShape.has(`${l.module}\u0000${l.symbol}\u0000${l.mark}`));
  if (marked.applied.length || left.length) {
    return { row: { id, status: "hypothesis-left", reason: JSON.stringify({ applied: marked.applied, left }) } };
  }
  // kompileShape's `readings` (FORMRW-5) are the readings of the text's attributes its additions
  // take, by catalogue id: a symbol it leaves at a hooked sort gets the functional axiom its own
  // functional{}() states only under kk:t397-functional-attribute-alone's default reading
  // functional-axiom. The shaped text writes that reading as a sentence, so under t397's other
  // reading it states an at-most the original text does not, and the control's strict end would
  // lose t397's point; the conversion is a by-hand decision, as for `cites-t396-t397`.
  if (!Array.isArray(conv.readings)) throw new Error("the binding's kompileShape reports no `readings`: use a build from main at FORMRW-5 (1f32d17cef) or later");
  if (conv.readings.length > 0) return { row: { id, status: "takes-reading", readings: conv.readings } };
  // A control with several [[end]] blocks is several documents, some under READINGS other than
  // readings{}(); compare only checks the strict one, so it is left for a later pass.
  if ((end.end ?? []).length !== 1) return { row: { id, status: "multi-block" } };
  const added: Record<string, number> = {};
  for (const a of conv.applied) added[a.added] = (added[a.added] ?? 0) + 1;
  // A total function given its functional axiom, and a function given the law its assoc, idem or unit
  // mark states: facts about functions, which a control may have left unwritten on purpose
  // (KK-EQ-TOTAL-ATTR's controls), so plan lists them for the argument's check. It over-lists: a
  // symbol the text already marks constructor{}() is listed too, since only added marks are seen.
  // A candidate takes no reading (above), so no functional axiom of a symbol kompileShape leaves
  // at a hooked sort reaches this list.
  const ctors = new Set(conv.applied.filter((a: any) => a.added === "constructor-mark").map((a: any) => a.symbol));
  const functionFacts = [...new Set(conv.applied
    .filter((a: any) => (a.added === "functional-axiom" && !ctors.has(a.symbol)) || /^(assoc|idem|unit)-axiom$/.test(a.added))
    .map((a: any) => `${a.symbol}:${a.added}`))];
  return { row: { id, status: "candidate", added, functionFacts, skipped: conv.skipped }, text: conv.text };
}

function answerItems(rd: any, file: string): any[] {
  const kast = rd.koreToKast(b.parseKore(readFileSync(file, "utf8")).kore).kast;
  const cell = rd.cells(kast, "answer")[0].term;
  return b.kastSequenceItems({ ...cell, term: cell.term.args[0] }).map((i: any) => i.term);
}

const sameItems = (x: any[], y: any[]) =>
  x.length === y.length && x.every((t, i) => b.kastFirstDifference(t, y[i]) === null);

if (mode === "plan") {
  const out = opt("--out");
  if (!out) { console.error("plan needs --out DIR"); process.exit(2); }
  mkdirSync(out, { recursive: true });
  const ids = args.length ? args : allIds();
  const rows: Row[] = [];
  for (const id of ids) {
    const { row, text } = classify(id);
    if (text !== undefined) writeFileSync(`${out}/${id}.kore`, text);
    rows.push(row);
  }
  writeFileSync(`${out}/plan.json`, JSON.stringify(rows, null, 1) + "\n");
  const count: Record<string, number> = {};
  for (const r of rows) count[r.status] = (count[r.status] ?? 0) + 1;
  console.log(JSON.stringify(count));
} else if (mode === "compare") {
  const def = opt("--definition"), orig = opt("--orig"), shaped = opt("--shaped");
  if (!def || !orig || !shaped) { console.error("compare needs --definition, --orig, --shaped"); process.exit(2); }
  const rd = b.RunnableDefinition.open(def);
  const ids = args.length ? args : readdirSync(shaped).filter((f) => f.endsWith(".out")).map((f) => f.slice(0, -4)).sort();
  let changed = 0;
  for (const id of ids) {
    const toml = Bun.TOML.parse(readFileSync(`${CONTROLS}/${id}/kore-k.toml`, "utf8")) as any;
    const want = toml.expect.ends.map((e: any) => b.parseKast(e.cells.answer).kast);
    let o: any[], s: any[];
    try {
      o = answerItems(rd, `${orig}/${id}.out`);
      s = answerItems(rd, `${shaped}/${id}.out`);
    } catch (e) {
      console.log(`${id}: unreadable (${(e as Error).message})`);
      changed++;
      continue;
    }
    const meets = s.length === 1 && want.some((w: any) => b.kastFirstDifference(s[0], w) === null);
    const same = sameItems(o, s);
    const print = (xs: any[]) => xs.map((t) => b.printKast(t)).join(" | ");
    if (same) console.log(`${id}: unchanged ${meets ? "meets-end" : "misses-end"}`);
    else {
      changed++;
      console.log(`${id}: changed ${meets ? "meets-end" : "misses-end"}\n  orig:   ${print(o)}\n  shaped: ${print(s)}`);
    }
  }
  process.exit(changed ? 1 : 0);
} else if (mode === "apply") {
  if (!args.length) { console.error("apply needs IDs"); process.exit(2); }
  for (const id of args) {
    const { row, text } = classify(id);
    if (text === undefined) { console.error(`${id}: not a candidate (${row.status})`); process.exit(1); }
    writeFileSync(textOf(id), text);
  }
} else {
  console.error(`unknown mode ${mode}`);
  process.exit(2);
}
