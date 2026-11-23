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
      title: 'A rule in KORE',
      panes: [
        { id: 'k', label: 'The running example', source: k, lang: 'krs' },
        { id: 'o', label: 'Its KORE', source: countDown, lang: 'kore' },
      ],
      frames: [
        {
          say: 'A rule becomes an axiom too, built with `\\rewrites`.',
          hl: { k: span(k, 'count_down: {', '};') },
          notes: [note('o', lineOf(countDown, '\\rewrites{'), 'the left side, then the right side it steps to', '\\rewrites')],
        },
        {
          say: 'KRS wrote only the `k` cell. KORE writes the whole configuration around it.',
          hl: { k: span(k, 'count_down: {', '};'), o: span(countDown, "Lbl'-LT-'generatedTop'-GT-'{}(", "Var'Unds'DotVar0") },
          notes: [
            note('o', lineOf(countDown, "Lbl'-LT-'generatedTop'-GT-'{}("), 'the top cell `<generatedTop>`, which holds every cell. KORE writes `<`, `>` and `_` in names as `\'-LT-\'`, `\'-GT-\'` and `\'Unds\'`', "Lbl'-LT-'generatedTop'-GT-'"),
            note('o', lineOf(countDown, 'inj{SortState{}, SortKItem{}}('), 'the `k` cell holds a sequence (`kseq`) of one item; `inj` lets a `State` be that item', 'inj{SortState{}, SortKItem{}}'),
            note('o', lineOf(countDown, "Var'Unds'DotVar0"), 'a counter cell the compiler adds; the rule leaves it as it is', "Var'Unds'DotVar0"),
          ],
        },
        {
          say: 'The rule’s own content is in the middle.',
          hl: { k: span(k, 'count_down: {', '};'), o: [lineOf(countDown, "\\and{SortNat{}}(LblnatSyntaxS"), lineOf(countDown, 'Lblpred{}(')] },
          notes: [
            note('o', lineOf(countDown, "\\and{SortNat{}}(LblnatSyntaxS"), 'left: `run(s(N))`, its `s(N)` also named `Gen4`', "\\and{SortNat{}}(LblnatSyntaxS{}(VarN:SortNat{}), Var'Unds'Gen4:SortNat{})"),
            note('o', lineOf(countDown, 'Lblpred{}('), 'right: `run(pred(Gen4))`', "LblstateSyntaxRun{}(Lblpred{}(Var'Unds'Gen4:SortNat{}))"),
          ],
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
