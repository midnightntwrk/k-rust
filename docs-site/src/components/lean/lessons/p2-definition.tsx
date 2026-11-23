'use client'

// Lesson 2: the running example from KRS to KORE to the Lean value c, one sentence of each kind.
// The KORE and Lean panes are generated (data.ts, "the running example, native"); a slide uses
// only what lesson 1 and the overview introduced, or introduces it with a note where it appears.

import { fmt, lineOf, native, nativeKore, nativeLean, nativeOrigins, peanoKrs, pieces, span } from '../data'
import { type Lesson, note } from '../lesson'
import { A, Arrow, Box, Label, Svg } from '../viz'

const k = peanoKrs

const sortNat = nativeKore('sortNat')
const symS = nativeKore('symS')
const symPred = nativeKore('symPred')
const predS = nativeKore('predS')
const predOther = nativeKore('predOther')

// The scene "An equation in KORE, piece by piece": on the left the axiom of pred_s is built from
// its pieces, smallest first; on the right the whole axiom shows where each piece sits. `pieces`
// checks that each piece is in the generated text, so a regeneration that changes one breaks the
// lesson check.
const piece = {
  every: ['every Nat', '\\top{SortNat{}}()'],
  always: ['always holds, at any sort R', '\\top{R}()'],
  ens: ['no ensures', '\\top{SortNat{}}()'],
  req: ['no requires', '\\top{R}()'],
  n: ['n', 'VarN:SortNat{}'],
  sn: ['S(n)', 'LblnatSyntaxS{}(VarN:SortNat{})'],
  app: ['pred(X0)', 'Lblpred{}(X0:SortNat{})'],
  res: ['the result: n, with no ensures', '\\and{SortNat{}}(VarN:SortNat{}, \\top{SortNat{}}())'],
  eq: ['pred(X0) equals the result', '\\equals{SortNat{}, R}(\n  Lblpred{}(X0:SortNat{}),\n  \\and{SortNat{}}(VarN:SortNat{}, \\top{SortNat{}}())\n)'],
  match: ['X0 matches S(n)', '\\in{SortNat{}, R}(X0:SortNat{}, LblnatSyntaxS{}(VarN:SortNat{}))'],
  conds: ['the conditions: no requires, and X0 matches S(n)', '\\and{R}(\n  \\top{R}(),\n  \\and{R}(\\in{SortNat{}, R}(X0:SortNat{}, LblnatSyntaxS{}(VarN:SortNat{})), \\top{R}())\n)'],
} as const
const intro = 'pred_s:  (S(n)) => n;  a row of the table for Pred, so: pred(S(n)) = n'
const view = (...ps: (readonly [string, string])[]) => pieces(predS, ps, intro)
const b0 = view()
const bEvery = view(piece.every)
const bAlways = view(piece.every, piece.always)
const order = [piece.ens, piece.req, piece.n, piece.sn, piece.app, piece.res, piece.eq, piece.match, piece.conds]
/** The pieces up to and including the `count`-th. */
const built = (count: number) => view(...order.slice(0, count))
const b2 = built(2)
const b3 = built(3)
const b4 = built(4)
const b5 = built(5)
const b6 = built(6)
const b7 = built(7)
const b8 = built(8)
const b9 = built(9)
/** The `count` lines of a piece. */
const lines = (v: typeof b0, p: readonly [string, string], count: number) => [...Array(count).keys()].map((d) => at(v, p) + d)
/** The line under a piece's comment. */
const at = (v: typeof b0, p: readonly [string, string]) => lineOf(v, `/* ${p[0]} */`) + 1
/** The lines of the axiom, by what is on them. */
const ax = {
  top: lineOf(predS, 'axiom{R}'),
  implies: lineOf(predS, '\\implies{R}('),
  conds: lineOf(predS, '\\and{R}('),
  req: lineOf(predS, '\\top{R}(),'),
  match: lineOf(predS, '\\in{SortNat{}, R}'),
  eq: lineOf(predS, '\\equals{SortNat{}, R}('),
  app: lineOf(predS, 'Lblpred{}(X0'),
  res: lineOf(predS, '\\and{SortNat{}}(VarN'),
}
const countDown = nativeKore('countDown')
// The scene "A rule in KORE, piece by piece", built as the equation's is. From `Run` up, only the
// side after the step is built; the side before it is wrapped the same way, shown in the axiom.
const cp = {
  sn: ['S(n), as in pred_s', 'LblnatSyntaxS{}(VarN:SortNat{})'],
  gen: ['_Gen4', "Var'Unds'Gen4:SortNat{}"],
  named: ['S(n), also named _Gen4', "\\and{SortNat{}}(LblnatSyntaxS{}(VarN:SortNat{}), Var'Unds'Gen4:SortNat{})"],
  pred: ['Pred(S(n)), written pred(_Gen4)', "Lblpred{}(Var'Unds'Gen4:SortNat{})"],
  runL: ['before the step: Run(S(n))', "LblstateSyntaxRun{}(\n  \\and{SortNat{}}(LblnatSyntaxS{}(VarN:SortNat{}), Var'Unds'Gen4:SortNat{})\n)"],
  runR: ['after the step: Run(Pred(S(n)))', "LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))"],
  inj: ['Run(Pred(S(n))), as a KItem', "inj{SortState{}, SortKItem{}}(LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{})))"],
  seq: ['[Run(Pred(S(n)))]: a sequence of one item', "kseq{}(\n  inj{SortState{}, SortKItem{}}(LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))),\n  dotk{}()\n)"],
  cell: ['the k cell, holding [Run(Pred(S(n)))]', "Lbl'-LT-'k'-GT-'{}(\n  kseq{}(\n    inj{SortState{}, SortKItem{}}(LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))),\n    dotk{}()\n  )\n)"],
  dot: ['_DotVar0: the counter cell, whatever it holds', "Var'Unds'DotVar0:SortGeneratedCounterCell{}"],
  top: ['the configuration after the step', "Lbl'-LT-'generatedTop'-GT-'{}(\n  Lbl'-LT-'k'-GT-'{}(\n    kseq{}(\n      inj{SortState{}, SortKItem{}}(LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))),\n      dotk{}()\n    )\n  ),\n  Var'Unds'DotVar0:SortGeneratedCounterCell{}\n)"],
} as const
const cIntro = 'count_down:  k: [Run(S(n))]  =>  k: [Run(Pred(S(n)))];  a row of the table for Machine'
const cOrder = [cp.sn, cp.gen, cp.named, cp.pred, cp.runL, cp.runR, cp.inj, cp.seq, cp.cell, cp.dot, cp.top]
/** The rule's pieces up to and including the `count`-th. */
const cBuilt = (count: number) => pieces(countDown, cOrder.slice(0, count), cIntro)
const c0 = cBuilt(0)
const c1 = cBuilt(1)
const c2 = cBuilt(2)
const c3 = cBuilt(3)
const c4 = cBuilt(4)
const c6 = cBuilt(6)
const c7 = cBuilt(7)
const c8 = cBuilt(8)
const c9 = cBuilt(9)
const c10 = cBuilt(10)
const c11 = cBuilt(11)
const range = (first: number, last: number) => Array.from({ length: last - first + 1 }, (_, i) => first + i)
/** The lines of the rule's axiom, by what is on them; `L` before the step, `R` after it. */
const cd = (() => {
  const at2 = (needle: string) => {
    const first = lineOf(countDown, needle)
    return [first, lineOf(countDown, needle, first)] as const
  }
  const [andL, andR] = at2('\\and{SortGeneratedTopCell{}}(')
  const [topL, topR] = at2("Lbl'-LT-'generatedTop'-GT-'{}(")
  const [kL, kR] = at2("Lbl'-LT-'k'-GT-'{}(")
  const [seqL, seqR] = at2('kseq{}(')
  const [injL, injR] = at2('inj{SortState{}, SortKItem{}}(')
  const [dotkL, dotkR] = at2('dotk{}()')
  const [dotL, dotR] = at2("Var'Unds'DotVar0")
  const [condL, condR] = at2('\\top{SortGeneratedTopCell{}}()')
  const runL = lineOf(countDown, 'LblstateSyntaxRun{}(')
  return {
    axiom: lineOf(countDown, 'axiom{}'),
    rewrites: lineOf(countDown, '\\rewrites{'),
    andL, andR, condL, condR, dotL, dotR, injR,
    named: lineOf(countDown, '\\and{SortNat{}}(LblnatSyntaxS'),
    runL: range(runL, runL + 2),
    injL: range(injL, runL + 3),
    seqL: range(seqL, dotkL + 1),
    seqR: range(seqR, dotkR + 1),
    kL: range(kL, dotkL + 2),
    kR: range(kR, dotkR + 2),
    topL: range(topL, condL - 1),
    topR: range(topR, condR - 1),
  }
})()

const core = nativeLean('core')
const srtNames = nativeLean('srtNames')
const ctorS = nativeLean('ctorS')
const fn0 = nativeLean('fn0')
const fn1 = nativeLean('fn1')
const rule0 = nativeLean('rule0')

// The scene "Three texts of one definition": KRS, compiled to KORE, read into c.
const pipeline = (f: number) => (
  <Svg viewBox="0 0 460 380" label="The KRS text is compiled to a KORE text by krs build; Lean reads the KORE text and builds the value c">
    <Box x={200} y={60} w={280} text="src/lib.rs" sub="KRS: what you write" tone={f === 0 ? 'on' : 'plain'} />
    <Arrow x1={200} y1={86} x2={200} y2={152} label="krs build" on={f === 1} />
    <Box x={200} y={180} w={280} text="definition.kore" sub="KORE: what it compiles to" tone={f === 1 ? 'on' : 'plain'} />
    <A show={f >= 1}>
      <Label x={350} y={176} text={`${fmt(native.koreLines)} lines`} tone="var(--muted)" size={12} />
      <Label x={350} y={192} text="for peano" tone="var(--muted)" size={12} />
    </A>
    <Arrow x1={200} y1={206} x2={200} y2={272} label="Lean reads it" on={f === 2} />
    <Box x={200} y={300} w={280} text="c : Semantics" sub="Lean: the value the theorems are about" tone={f === 2 ? 'on' : 'plain'} />
  </Svg>
)

export const definition2: Lesson = {
  id: 'definition',
  title: 'One definition, end to end',
  number: 2,
  // the commit its generated panes were read at
  against: native.provenance.kcoreCommit.slice(0, 9),
  scenes: [
    {
      id: 'texts',
      title: 'Three texts of one definition',
      visual: pipeline,
      frames: [
        { say: 'Lesson 1 followed a definition from KRS to KORE to a Lean value `c`. This lesson does it for the running example, peano, one sentence at a time.' },
        { say: '`krs build` compiles the KRS text to a KORE file, `definition.kore`.' },
        { say: 'Lean reads that file and builds `c` from it.' },
      ],
    },
    {
      id: 'kore',
      title: 'From KRS to KORE',
      panes: [
        { id: 'k', label: 'The running example', source: k, lang: 'krs' },
        { id: 'o', label: 'Its KORE', source: sortNat, lang: 'kore' },
      ],
      frames: [
        {
          say: 'A ==sort==, a type of the definition, becomes a `sort` sentence.',
          hl: { k: [lineOf(k, 'Nat;')], o: span(sortNat, 'sort SortNat{}', 'Source(') },
          notes: [
            note('o', lineOf(sortNat, 'sort SortNat{}'), 'KORE names a sort with the prefix `Sort`', 'SortNat'),
            note('o', lineOf(sortNat, 'Source('), 'the attribute `org.kframework.attributes.Source`: uses `\'Stop\'` in place of `.` (KORE names cannot contain `.`)', "org'Stop'kframework'Stop'attributes'Stop'Source"),
            note('o', lineOf(sortNat, 'Source('), 'where it was written: the package’s `src/lib.rs`', 'Source(lean-course-peano/src/lib.rs)'),
          ],
        },
        {
          text: { o: symS },
          say: 'A constructor becomes a ==symbol==: a name, the sorts of its arguments, and the sort of its result.',
          hl: { k: [lineOf(k, '#[k::constructors(sort = Nat'), ...span(k, '#[k::syntax("s({n})")]', 'S { n: Nat },')], o: [lineOf(symS, 'symbol LblnatSyntaxS')] },
          notes: [
            note('o', lineOf(symS, 'symbol LblnatSyntaxS'), 'KORE names a symbol with `Lbl` (short for `Label`), then the enum `NatSyntax` and the variant `S`', 'LblnatSyntaxS'),
            note('o', lineOf(symS, 'symbol LblnatSyntaxS'), 'the sort of its one argument, `n: Nat`', '(SortNat{})'),
            note('o', lineOf(symS, 'symbol LblnatSyntaxS'), 'the sort of its result, `sort = Nat`', ': SortNat{}'),
          ],
        },
        {
          say: 'Its attributes say what kind of symbol it is.',
          hl: { k: [lineOf(k, '#[k::constructors(sort = Nat')], o: span(symS, 'constructor{}()', 'injective{}()') },
          notes: [
            note('o', lineOf(symS, 'constructor{}()'), 'a constructor: every `Nat` is built by `Z` or `S`', 'constructor{}()'),
            note('o', lineOf(symS, 'functional{}()'), 'for any argument, it gives exactly one value', 'functional{}()'),
            note('o', lineOf(symS, 'injective{}()'), 'different arguments give different values', 'injective{}()'),
          ],
        },
        {
          text: { o: symPred },
          say: 'A function is a symbol too.',
          hl: { k: span(k, '#[k::function', 'pub fn Pred'), o: span(symPred, 'symbol Lblpred', 'function{}()') },
          notes: [note('o', lineOf(symPred, 'function{}()'), 'a function: its value is given by equations', 'function{}()')],
        },
        {
          text: { o: pieces(predS, [], 'pred_s becomes one axiom, built piece by piece in the next scene') },
          say: 'Next, an equation of `pred`. `k::equations!` is a table of equations for the function named at its top, `for Pred`. Each row gives the arguments and the result, so the row `pred_s` is the equation `pred(S(n)) = n`. In KORE every equation becomes an ==axiom==: a formula of the theory, true for every value of its variables. It uses more of KORE than a sort or a symbol, so the next scene builds it one piece at a time.',
          hl: { k: [lineOf(k, 'for Pred;'), lineOf(k, 'pred_s:')] },
          notes: [
            note('k', lineOf(k, 'for Pred;'), 'the function every row is about', 'Pred'),
            note('k', lineOf(k, 'pred_s:'), 'the argument of `pred`', '(S(n))'),
            note('k', lineOf(k, 'pred_s:'), 'what `pred` gives', '=> n'),
          ],
        },
      ],
    },
    {
      id: 'equation',
      title: 'An equation in KORE, piece by piece',
      panes: [
        { id: 'p', label: 'Its pieces', source: b0, lang: 'kore' },
        { id: 'o', label: 'The axiom', source: predS, lang: 'kore' },
      ],
      frames: [
        {
          say: 'On the right is the KORE of `pred_s`: one axiom. On the left we build it from KORE’s pieces, one at a time: first what a piece means on its own, then where it sits in the axiom.',
        },
        {
          text: { p: bEvery },
          say: 'In KORE a formula is a ==pattern==: it stands for a set of values, all of one sort. The simplest is `\\top`, which stands for every value. Its sort goes in the braces.',
          hl: { p: [at(bEvery, piece.every)] },
          notes: [note('p', at(bEvery, piece.every), '`\\top` at sort `Nat`: every `Nat`', '\\top{SortNat{}}()')],
        },
        {
          text: { p: bAlways },
          say: 'A pattern can also serve as a condition: it holds where it stands for every value, and fails where it stands for none. So `\\top` is the condition that always holds. A condition reads the same at every sort, so KORE often leaves its sort open, as a sort variable `R`.',
          hl: { p: [at(bAlways, piece.always)] },
          notes: [
            note('p', at(bAlways, piece.every), '`SortNat{}`: a sort with nothing left open, so its own braces are empty', 'SortNat{}'),
            note('p', at(bAlways, piece.always), 'any sort', 'R'),
          ],
        },
        {
          text: { p: b2 },
          say: 'An equation can carry two conditions. Its ==requires== says when it applies: an equation for halving might apply only where the number is even. Its ==ensures== is a promise about its result. KORE gives every equation a place for each and fills an empty one with `\\top`. `pred_s` has no requires, and KRS equations never write an ensures.',
          hl: { p: [at(b2, piece.ens), at(b2, piece.req)] },
          notes: [
            note('p', at(b2, piece.ens), 'no ensures: it promises nothing. At sort `Nat`, the sort of the result', '\\top{SortNat{}}()'),
            note('p', at(b2, piece.req), 'no requires: it always applies', '\\top{R}()'),
          ],
        },
        {
          say: 'Here are those two places in the axiom.',
          hl: { p: [at(b2, piece.ens), at(b2, piece.req)], o: [ax.req, ax.res] },
          notes: [
            note('o', ax.req, 'the requires', '\\top{R}()'),
            note('o', ax.res, 'the ensures', '\\top{SortNat{}}()'),
          ],
        },
        {
          text: { p: b3 },
          say: 'A ==variable== is a pattern that stands for one value of its sort, any one. KORE writes its name, a colon and its sort, and starts the name with `Var`: the `n` of `pred_s` is `VarN`.',
          hl: { p: [at(b3, piece.n)] },
          notes: [note('p', at(b3, piece.n), 'the name, then the sort', 'VarN:SortNat{}')],
        },
        {
          say: '`n` appears twice in the axiom.',
          hl: { p: [at(b3, piece.n)], o: [ax.match, ax.res] },
          notes: [
            note('o', ax.match, '`n`', 'VarN:SortNat{}'),
            note('o', ax.res, '`n`', 'VarN:SortNat{}'),
          ],
        },
        {
          text: { p: b4 },
          say: 'A symbol applied to patterns is written like a call. `S` applied to the `n` piece stands for the successor of `n`.',
          hl: { p: [at(b4, piece.n), at(b4, piece.sn)] },
          notes: [
            note('p', at(b4, piece.sn), 'the symbol `S`', 'LblnatSyntaxS{}'),
            note('p', at(b4, piece.sn), 'the `n` piece', '(VarN:SortNat{})'),
          ],
        },
        {
          say: '`S(n)` appears once in the axiom.',
          hl: { p: [at(b4, piece.sn)], o: [ax.match] },
          notes: [note('o', ax.match, '`S(n)`', 'LblnatSyntaxS{}(VarN:SortNat{})')],
        },
        {
          say: 'Step back to the equation, `pred(S(n)) = n`. Its left side is `pred(S(n))`, but KORE does not write `S(n)` inside `pred`. It splits the left side in two: `pred` applied to a plain variable for its argument, and a separate condition that the argument matches `S(n)`. KORE names a function’s arguments `X0`, `X1`, …; `pred` has one, `X0`.',
          hl: { p: [lineOf(b4, intro)], o: [ax.app, ax.match] },
          notes: [
            note('p', lineOf(b4, intro), 'the left side', 'pred(S(n))'),
            note('o', ax.app, '`pred` of its argument `X0`', 'Lblpred{}(X0:SortNat{})'),
            note('o', ax.match, 'and a condition: `X0` matches `S(n)`', '\\in{SortNat{}, R}(X0:SortNat{}, LblnatSyntaxS{}(VarN:SortNat{}))'),
          ],
        },
        {
          text: { p: b5 },
          say: 'First the call. A function is applied like a symbol: `pred` applied to the variable `X0`.',
          hl: { p: [at(b5, piece.app)] },
          notes: [
            note('p', at(b5, piece.app), 'the function `pred`', 'Lblpred{}'),
            note('p', at(b5, piece.app), 'the argument: a variable named `X0`, of sort `Nat`', 'X0:SortNat{}'),
          ],
        },
        {
          say: '`pred(X0)` in the axiom. The condition on `X0` comes later.',
          hl: { p: [at(b5, piece.app)], o: [ax.app] },
          notes: [note('o', ax.app, '`pred(X0)`', 'Lblpred{}(X0:SortNat{})')],
        },
        {
          text: { p: b6 },
          say: '`\\and` of two patterns stands for the values in both. The result of `pred_s` is `n` `\\and` the empty ensures: what is `n` and also anything, so just `n`.',
          hl: { p: [at(b6, piece.ens), at(b6, piece.n), at(b6, piece.res)] },
          notes: [
            note('p', at(b6, piece.res), 'the `n` piece', 'VarN:SortNat{}'),
            note('p', at(b6, piece.res), 'the no-ensures piece', '\\top{SortNat{}}()'),
          ],
        },
        {
          say: 'The result in the axiom.',
          hl: { p: [at(b6, piece.res)], o: [ax.res] },
          notes: [note('o', ax.res, 'the result', '\\and{SortNat{}}(VarN:SortNat{}, \\top{SortNat{}}())')],
        },
        {
          text: { p: b7 },
          say: '`\\equals` is a condition: it holds when its two sides stand for the same values. Its braces give two sorts: the sort of the two sides, then the sort of the condition, left open as `R`. Here it says `pred(X0)` equals the result. On its own this does not say when that is true: it is what must be true when the axiom’s conditions hold. The conditions, and `\\implies`, which joins them to it, come after.',
          hl: { p: [at(b7, piece.app), at(b7, piece.res), ...[0, 1, 2, 3].map((d) => at(b7, piece.eq) + d)] },
          notes: [
            note('p', at(b7, piece.eq), 'the sides are `Nat`s; the condition is at sort `R`', '{SortNat{}, R}'),
            note('p', at(b7, piece.eq) + 1, 'the `pred(X0)` piece', 'Lblpred{}(X0:SortNat{})'),
            note('p', at(b7, piece.eq) + 2, 'the result piece', '\\and{SortNat{}}(VarN:SortNat{}, \\top{SortNat{}}())'),
          ],
        },
        {
          say: '`pred(X0)` equals the result, in the axiom.',
          hl: { p: [0, 1, 2, 3].map((d) => at(b7, piece.eq) + d), o: [ax.eq, ax.app, ax.res, ax.res + 1] },
          notes: [note('o', ax.eq, 'what must be true when the conditions hold', '\\equals')],
        },
        {
          text: { p: b8 },
          say: '`\\in` is a condition too: it holds when the value of a variable is one of the values its other side stands for, that is, when the variable matches it. Here `X0` matches `S(n)`.',
          hl: { p: [at(b8, piece.sn), at(b8, piece.match)] },
          notes: [
            note('p', at(b8, piece.match), 'the variable `X0`', 'X0:SortNat{}'),
            note('p', at(b8, piece.match), 'the `S(n)` piece', 'LblnatSyntaxS{}(VarN:SortNat{})'),
          ],
        },
        {
          say: 'In the axiom, it uses the same variable `VarN` as the result, so the `n` that `pred` gives is the `n` inside its argument.',
          hl: { p: [at(b8, piece.match)], o: [ax.match, ax.res] },
          notes: [
            note('o', ax.match, 'this `n` …', 'VarN:SortNat{}'),
            note('o', ax.res, '… is this `n`', 'VarN:SortNat{}'),
          ],
        },
        {
          text: { p: b9 },
          say: '`\\and` joins conditions too: the joined condition holds where both hold. An equation’s conditions are its requires and, for each argument, that it matches its pattern; `\\top` ends that list. `pred` has one argument, so the list has one `\\in`.',
          hl: { p: lines(b9, piece.conds, 4) },
          notes: [
            note('p', at(b9, piece.conds), 'both must hold', '\\and{R}('),
            note('p', at(b9, piece.conds) + 1, 'the no-requires piece', '\\top{R}()'),
            note('p', at(b9, piece.conds) + 2, 'the `X0` matches `S(n)` piece', '\\in{SortNat{}, R}(X0:SortNat{}, LblnatSyntaxS{}(VarN:SortNat{}))'),
            note('p', at(b9, piece.conds) + 2, 'ends the list of argument matches', '\\top{R}()'),
          ],
        },
        {
          say: 'The conditions in the axiom.',
          hl: { p: lines(b9, piece.conds, 4), o: [ax.conds, ax.req, ax.match, ax.match + 1] },
          notes: [note('o', ax.conds, 'the conditions', '\\and{R}(')],
        },
        {
          say: '`\\implies` joins a condition to a conclusion: if the condition holds, then the conclusion does. Here: if the conditions hold, then `pred(X0)` equals the result.',
          hl: { p: [...lines(b9, piece.conds, 4), ...lines(b9, piece.eq, 4)], o: [ax.implies, ax.conds, ax.req, ax.match, ax.match + 1, ax.eq, ax.app, ax.res, ax.res + 1] },
          notes: [
            note('o', ax.implies, 'if …, then …', '\\implies'),
            note('o', ax.conds, 'if: the conditions', '\\and{R}('),
            note('o', ax.eq, 'then: `pred(X0)` equals the result', '\\equals'),
          ],
        },
        {
          say: '`axiom` makes the whole a sentence of the theory. `axiom{R}` states the axiom whichever sort the open sort `R` is. `R` is the sort of its conditions, not of `n`, which is always a `Nat`. In all: for every `X0` and `n`, if `X0` matches `S(n)`, then `pred(X0)` equals `n`.',
          hl: { o: [ax.top] },
          notes: [note('o', ax.top, 'whichever sort `R` is', 'axiom{R}')],
        },
        {
          say: 'Its attributes name it. They do not change what it says.',
          hl: { o: span(predS, "UNIQUE'Unds'ID", 'label{}(') },
          notes: [
            note('o', lineOf(predS, "UNIQUE'Unds'ID"), 'a fingerprint of its content', "UNIQUE'Unds'ID"),
            note('o', lineOf(predS, 'label{}('), 'the equation’s name, `pred_s`', 'label{}("peano--pred_s")'),
          ],
        },
      ],
    },
    {
      id: 'rule',
      title: 'A rule',
      panes: [
        { id: 'k', label: 'The running example', source: k, lang: 'krs' },
        { id: 'o', label: 'Its KORE', source: pieces(countDown, [], 'count_down becomes one axiom, built piece by piece in the next scene'), lang: 'kore' },
      ],
      frames: [
        {
          say: 'Next, a rule. `k::rules!` is a table of rules for the configuration named at its top, `for Machine`. The ==configuration== is the state of the machine, made of ==cells==. `Machine` has one cell, `k`, which holds a sequence of items.',
          hl: { k: [lineOf(k, 'for Machine;'), ...span(k, '#[k::configuration]', 'pub k: KSequence')] },
          notes: [
            note('k', lineOf(k, 'for Machine;'), 'the configuration every row is about', 'Machine'),
            note('k', lineOf(k, 'pub k: KSequence'), 'its one cell, `k`: a sequence', 'pub k: KSequence'),
          ],
        },
        {
          say: 'Each row gives the cells before a step, then `=>`, then the cells after it. So `count_down` says: when the `k` cell holds the one item `Run(S(n))`, the machine can take one step to where it holds `Run(Pred(S(n)))`. Like an equation, a rule becomes one axiom, and the next scene builds it one piece at a time.',
          hl: { k: span(k, 'count_down: {', '};') },
          notes: [
            note('k', lineOf(k, 'k: [Run(S(n))],'), 'before the step', '[Run(S(n))]'),
            note('k', lineOf(k, 'k: [Run(Pred(S(n)))],'), 'after it', '[Run(Pred(S(n)))]'),
          ],
        },
      ],
    },
    {
      id: 'rule-pieces',
      title: 'A rule in KORE, piece by piece',
      panes: [
        { id: 'p', label: 'Its pieces', source: c0, lang: 'kore' },
        { id: 'o', label: 'The axiom', source: countDown, lang: 'kore' },
      ],
      frames: [
        {
          say: 'On the right is the KORE of `count_down`: one axiom. As for `pred_s`, we build it on the left one piece at a time. Some pieces you have seen; the new ones are how KORE writes a configuration and a step.',
        },
        {
          text: { p: c1 },
          say: '`S(n)`, as in `pred_s`: the symbol `S` applied to the variable `n`. In the axiom it is inside `Run(S(n))`, before the step.',
          hl: { p: [at(c1, cp.sn)], o: [cd.named] },
          notes: [note('o', cd.named, '`S(n)`', 'LblnatSyntaxS{}(VarN:SortNat{})')],
        },
        {
          say: 'Step back to the rule. It writes `S(n)` twice: in `Run(S(n))` before the step, and in `Pred(S(n))` after it. Both are the same value: the number inside `Run` before the step. `krs build` writes `S(n)` once: it gives that value a second name, `_Gen4`, and after the step writes `_Gen4` where the rule wrote `S(n)`.',
          hl: { p: [lineOf(c1, cIntro)], o: [cd.named, cd.injR] },
          notes: [
            note('p', lineOf(c1, cIntro), 'before the step', 'Run(S(n))'),
            note('p', lineOf(c1, cIntro), 'after it', 'Pred(S(n))'),
            note('o', cd.named, '`S(n)`, also named `_Gen4`', "Var'Unds'Gen4:SortNat{}"),
            note('o', cd.injR, '`_Gen4` where the rule wrote `S(n)`', "Lblpred{}(Var'Unds'Gen4:SortNat{})"),
          ],
        },
        {
          text: { p: c2 },
          say: 'First the name: a variable, like `VarN`. KORE names cannot contain `_`, so KORE writes it as `\'Unds\'`: this is `Var`, then the name `_Gen4`. `krs build` made the name up; the author never wrote it.',
          hl: { p: [at(c2, cp.gen)] },
          notes: [note('p', at(c2, cp.gen), '`_`, written `\'Unds\'`', "'Unds'")],
        },
        {
          text: { p: c3 },
          say: '`\\and`, as in the result of `pred_s`, stands for the values both of its sides stand for. `S(n)` stands for every successor, and `_Gen4` for one value. Together: `_Gen4` is a value that is `S(n)`.',
          hl: { p: [at(c3, cp.sn), at(c3, cp.gen), at(c3, cp.named)] },
          notes: [
            note('p', at(c3, cp.named), 'the `S(n)` piece', 'LblnatSyntaxS{}(VarN:SortNat{})'),
            note('p', at(c3, cp.named), 'the `_Gen4` piece', "Var'Unds'Gen4:SortNat{}"),
          ],
        },
        {
          say: 'In the axiom, it stands where the rule wrote `S(n)` before the step.',
          hl: { p: [at(c3, cp.named)], o: [cd.named] },
          notes: [note('o', cd.named, '`S(n)`, also named `_Gen4`', "\\and{SortNat{}}(LblnatSyntaxS{}(VarN:SortNat{}), Var'Unds'Gen4:SortNat{})")],
        },
        {
          text: { p: c4 },
          say: 'The function `pred` applied to `_Gen4`, as it was applied to `X0` in `pred_s`. This is the rule’s `Pred(S(n))`, with `S(n)` written by its name. It stands after the step.',
          hl: { p: [at(c4, cp.pred)], o: [cd.injR] },
          notes: [note('o', cd.injR, '`Pred(S(n))`', "Lblpred{}(Var'Unds'Gen4:SortNat{})")],
        },
        {
          text: { p: c6 },
          say: '`Run` is a constructor of `State`, applied as `S` is. Before the step it is applied to `S(n)` named `_Gen4`, and after it to `pred(_Gen4)`.',
          hl: { p: [...range(at(c6, cp.runL), at(c6, cp.runL) + 2), at(c6, cp.runR)], o: [...cd.runL, cd.injR] },
          notes: [
            note('p', at(c6, cp.runL), 'the symbol `Run`', 'LblstateSyntaxRun{}'),
            note('o', cd.runL[0], '`Run(S(n))`', 'LblstateSyntaxRun{}('),
            note('o', cd.injR, '`Run(Pred(S(n)))`', "LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))"),
          ],
        },
        {
          text: { p: c7 },
          say: 'The `k` cell holds a sequence of items, and an item has the sort `KItem`. In KORE an argument must have exactly the sort its symbol declares, so a `State` cannot stand where a `KItem` must. The KORE file declares that a `State` is a `KItem` too, and `inj` writes that: the same value, at sort `KItem`. From here we build only the side after the step.',
          hl: { p: [at(c7, cp.inj)] },
          notes: [
            note('p', at(c7, cp.inj), 'from the sort `State` to the sort `KItem`', '{SortState{}, SortKItem{}}'),
            note('p', at(c7, cp.inj), 'the `Run(Pred(S(n)))` piece', "LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))"),
          ],
        },
        {
          say: 'In the axiom, `inj` wraps `Run` on both sides.',
          hl: { p: [at(c7, cp.inj)], o: [...cd.injL, cd.injR] },
          notes: [
            note('o', cd.injL[0], 'before the step', 'inj{SortState{}, SortKItem{}}'),
            note('o', cd.injR, 'after it', 'inj{SortState{}, SortKItem{}}'),
          ],
        },
        {
          text: { p: c8 },
          say: 'KORE builds a sequence from two symbols: `dotk`, the empty sequence, and `kseq`, which puts an item in front of a sequence. So `[Run(Pred(S(n)))]`, a sequence of one item, is `kseq` of that item and `dotk`.',
          hl: { p: range(at(c8, cp.seq), at(c8, cp.seq) + 3) },
          notes: [
            note('p', at(c8, cp.seq), 'puts an item in front of a sequence', 'kseq{}'),
            note('p', at(c8, cp.seq) + 1, 'the item: the `inj` piece', 'inj{SortState{}, SortKItem{}}'),
            note('p', at(c8, cp.seq) + 2, 'the empty sequence', 'dotk{}()'),
          ],
        },
        {
          say: 'The sequences in the axiom, before the step and after it.',
          hl: { p: range(at(c8, cp.seq), at(c8, cp.seq) + 3), o: [...cd.seqL, ...cd.seqR] },
          notes: [
            note('o', cd.seqL[0], 'before the step', 'kseq{}'),
            note('o', cd.seqR[0], 'after it', 'kseq{}'),
          ],
        },
        {
          text: { p: c9 },
          say: 'A cell is a symbol too, applied to what the cell holds. Its name is the cell’s tag, `<k>`. KORE names cannot contain `<` or `>`, so KORE writes them as `\'-LT-\'` and `\'-GT-\'`.',
          hl: { p: range(at(c9, cp.cell), at(c9, cp.cell) + 5) },
          notes: [
            note('p', at(c9, cp.cell), 'the cell `<k>`', "Lbl'-LT-'k'-GT-'{}"),
            note('p', at(c9, cp.cell) + 1, 'the sequence piece', 'kseq{}('),
          ],
        },
        {
          say: 'The `k` cell in the axiom, before the step and after it.',
          hl: { p: range(at(c9, cp.cell), at(c9, cp.cell) + 5), o: [...cd.kL, ...cd.kR] },
          notes: [
            note('o', cd.kL[0], 'before the step', "Lbl'-LT-'k'-GT-'{}"),
            note('o', cd.kR[0], 'after it', "Lbl'-LT-'k'-GT-'{}"),
          ],
        },
        {
          say: 'Step back to the configuration. The rule wrote only the `k` cell, but the configuration has a second cell the author never declared: `<generatedCounter>`. `krs build` adds it to every configuration, to count the fresh values that rules create (a rule may ask for a value not used before). `count_down` creates none, so it leaves that cell as it is.',
          hl: { o: [cd.dotL, cd.dotR] },
          notes: [
            note('o', cd.dotL, 'the counter cell, before the step', "Var'Unds'DotVar0"),
            note('o', cd.dotR, 'and after it', "Var'Unds'DotVar0"),
          ],
        },
        {
          text: { p: c10 },
          say: 'For a cell the rule does not mention, KORE writes a variable of the cell’s sort, here `_DotVar0`. It is the same variable before and after the step, so the cell after the step holds what it held before.',
          hl: { p: [at(c10, cp.dot)], o: [cd.dotL, cd.dotR] },
          notes: [
            note('p', at(c10, cp.dot), 'the sort of the counter cell', 'SortGeneratedCounterCell{}'),
            note('o', cd.dotL, 'this `_DotVar0` …', "Var'Unds'DotVar0"),
            note('o', cd.dotR, '… is this one', "Var'Unds'DotVar0"),
          ],
        },
        {
          text: { p: c11 },
          say: 'The configuration is one more symbol: the top cell `<generatedTop>`, applied to every cell, here the `k` cell and the counter cell. This is the configuration after the step.',
          hl: { p: range(at(c11, cp.top), at(c11, cp.top) + 8) },
          notes: [
            note('p', at(c11, cp.top), 'the top cell `<generatedTop>`', "Lbl'-LT-'generatedTop'-GT-'{}"),
            note('p', at(c11, cp.top) + 1, 'the `k` cell piece', "Lbl'-LT-'k'-GT-'{}("),
            note('p', at(c11, cp.top) + 7, 'the `_DotVar0` piece', "Var'Unds'DotVar0:SortGeneratedCounterCell{}"),
          ],
        },
        {
          say: 'Both configurations in the axiom: before the step, and after it.',
          hl: { p: range(at(c11, cp.top), at(c11, cp.top) + 8), o: [...cd.topL, ...cd.topR] },
          notes: [
            note('o', cd.topL[0], 'before the step', "Lbl'-LT-'generatedTop'-GT-'{}"),
            note('o', cd.topR[0], 'after it', "Lbl'-LT-'generatedTop'-GT-'{}"),
          ],
        },
        {
          say: 'A rule has a requires and an ensures, as an equation does. Each side joins its configuration with `\\and` to a condition. Before the step, the condition is the requires. `count_down` has none, so it is `\\top`. Here `\\top` has the configuration’s sort, not an open `R`, because `\\and` joins two patterns of one sort.',
          hl: { o: [cd.andL, cd.condL] },
          notes: [
            note('o', cd.andL, 'before the step: the configuration, and …', '\\and{SortGeneratedTopCell{}}'),
            note('o', cd.condL, '… no requires', '\\top{SortGeneratedTopCell{}}()'),
          ],
        },
        {
          say: 'After the step, the condition is the ensures: a promise about the configuration the step reaches. `count_down` has none, so it is `\\top` too.',
          hl: { o: [cd.andR, cd.condR] },
          notes: [
            note('o', cd.andR, 'after it: the configuration, and …', '\\and{SortGeneratedTopCell{}}'),
            note('o', cd.condR, '… no ensures', '\\top{SortGeneratedTopCell{}}()'),
          ],
        },
        {
          say: 'The `=>` of a rule, unlike that of an equation, is one construct of KORE: `\\rewrites`. `\\rewrites{S}(before, after)` says that from a value the first side stands for, the machine can take one step to a value the second side stands for. Its sort is the sort of both sides, here the configuration’s.',
          hl: { o: [cd.rewrites, cd.andL, cd.andR] },
          notes: [
            note('o', cd.rewrites, 'one step, between configurations', '\\rewrites{SortGeneratedTopCell{}}'),
            note('o', cd.andL, 'from here …', '\\and{SortGeneratedTopCell{}}'),
            note('o', cd.andR, '… to here', '\\and{SortGeneratedTopCell{}}'),
          ],
        },
        {
          say: '`axiom` makes the whole a sentence of the theory. Its braces are empty: every sort in it is fixed, so none is left open, unlike the `R` of `axiom{R}`. In all: for every `n`, `_Gen4` and `_DotVar0`, from a configuration whose `k` cell holds `Run(S(n))`, with `_Gen4` that `S(n)`, the machine can take one step to one whose `k` cell holds `Run(pred(_Gen4))`, the counter cell unchanged.',
          hl: { o: [cd.axiom] },
          notes: [note('o', cd.axiom, 'no sort left open', 'axiom{}')],
        },
        { say: `The KORE module has ${fmt(nativeOrigins.all)} sentences. ${nativeOrigins.user} come from the KRS text; the others come from KRS’s built-in modules, or are generated from the declarations.` },
      ],
    },
    {
      id: 'lean',
      title: 'From KORE to c',
      panes: [
        { id: 'o', label: 'The KORE', source: sortNat, lang: 'kore' },
        { id: 'l', label: 'In Lean', source: core, lang: 'lean' },
      ],
      frames: [
        {
          say: 'Lean reads the KORE file with KCore’s reader, and `c` is the semantics it builds.',
          notes: [
            note('l', lineOf(core, 'definition_of'), 'Lean reads the KORE file itself', 'definition_of defn from "Peano/definition.kore"'),
            note('l', lineOf(core, 'abbrev c'), '`c`, the value lesson 1’s theorems are about', 'c : Semantics'),
          ],
        },
        {
          text: { l: srtNames },
          say: 'In `c`, a sort is a number. Lean gives each a readable name.',
          hl: { o: [lineOf(sortNat, 'sort SortNat{}')], l: [lineOf(srtNames, '«Nat»')] },
          notes: [note('l', lineOf(srtNames, '«Nat»'), '`Nat` is sort 32 of `c`', '«Nat» : KCore.Srt := 32')],
        },
        {
          text: { o: symS, l: ctorS },
          say: 'A constructor builds a term: a tree with a symbol at the top and the arguments below it.',
          hl: { o: [lineOf(symS, 'symbol LblnatSyntaxS')], l: [lineOf(ctorS, 'def «natSyntaxS»')] },
          notes: [note('l', lineOf(ctorS, 'def «natSyntaxS»'), 'the symbol `natSyntaxS`, then its one argument', '.ctor Peano.Sym.«natSyntaxS» [x0.val]')],
        },
        {
          text: { o: predS, l: fn0 },
          say: 'An equation becomes a ==clause== of its function: the patterns its arguments must match, and its result. This one has no conditions (`req` and `ens` are `none`).',
          hl: { o: span(predS, '\\in{SortNat{}, R}', 'VarN:SortNat{}, \\top'), l: span(fn0, 'pats :=', 'rhs :=') },
          notes: [
            note('l', lineOf(fn0, 'pats :='), 'the argument matches `s(N)`; `N` is variable 0', '(.app Peano.Sym.«natSyntaxS» [(.var 0)])'),
            note('l', lineOf(fn0, 'rhs :='), 'the result: `N`', '(.var 0)'),
          ],
        },
        {
          say: 'This form is a statement Lean proves: `fn_pred_0` says that the first clause of `pred` in `c` is exactly this one. So the readable form is checked against `c`, not copied beside it.',
          hl: { l: [lineOf(fn0, 'kernel_rfl')] },
          notes: [note('l', lineOf(fn0, 'kernel_rfl'), 'Lean checks it by computing `c`', '= some')],
        },
        {
          text: { o: predOther, l: fn1 },
          say: 'The `owise` equation becomes a clause with a larger priority number. A clause applies only where no clause with a smaller number does.',
          hl: { o: [lineOf(predOther, '\\not{R}('), lineOf(predOther, 'owise{}()')], l: [lineOf(fn1, 'prio :=')] },
          notes: [
            note('o', lineOf(predOther, '\\not{R}('), 'KORE spells “otherwise” out: where the first case does not apply', '\\not'),
            note('l', lineOf(fn1, 'prio :='), 'tried after the clause of priority 50', 'prio := 200'),
          ],
        },
        {
          text: { o: countDown, l: rule0 },
          say: 'A rule becomes an entry of `c.rules`: its variables, its left side, its right side, and a priority.',
          hl: { l: span(rule0, 'vars :=', 'rhs :=') },
          notes: [
            note('l', lineOf(rule0, 'vars :='), 'three variables: `N`, `Gen4` and the counter cell', 'vars'),
            note('l', lineOf(rule0, 'lhs :='), 'left: `s(N)`, also named variable 1', '.as'),
            note('l', lineOf(rule0, 'rhs :='), 'right: `pred` of variable 1', 'Peano.Sym.«pred»'),
          ],
        },
      ],
    },
  ],
  quiz: [
    {
      q: 'In the KORE text, what does the KRS constructor `S { n: Nat }` become?',
      options: ['a symbol, LblnatSyntaxS', 'an axiom built with \\rewrites', 'a sort, SortNat'],
      answer: 0,
      why: 'A constructor becomes a symbol: its name, the sorts of its arguments and the sort of its result. Axioms are for equations and rules.',
    },
    {
      q: '`pred_other` is marked `owise` in KRS. How does `c` keep that?',
      options: ['as a clause of priority 200, tried after the clause of priority 50', 'as a rule of c.rules', 'it is left out of c'],
      answer: 0,
      why: 'A clause applies only where no clause with a smaller priority number does, so the clause of priority 200 is the “otherwise”.',
    },
    {
      q: 'What is `fn_pred_0` in the Lean package?',
      options: ['a statement Lean proves: the first clause of pred in c is this one', 'a copy of the clause written by hand', 'the KRS equation, unchanged'],
      answer: 0,
      why: 'Each readable form is a statement about `c` that Lean checks by computing `c`.',
    },
  ],
  checked: [
    `The KORE and Lean panes are generated, not written by hand: \`krs build\` on lean-examples/peano (KRS at ${native.provenance.krsCommit.slice(0, 12)}), then \`kcore gen\` on its KORE (KCore at ${native.provenance.kcoreCommit.slice(0, 12)}).${native.provenance.leanBuilt ? ' The generated package was built, so Lean checked every statement shown.' : ''}`,
  ],
}
