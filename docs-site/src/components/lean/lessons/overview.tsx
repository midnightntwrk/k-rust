'use client'

// The overview: the running example and one run of it.

import { coreCommit, lineOf, peanoKrs, span } from '../data'
import { type Lesson, note } from '../lesson'
import { A, Arrow, Box, Label, Svg } from '../viz'

const k = peanoKrs

const countDown = lineOf(k, 'k: [Run(S(n))],')
const countDownTo = lineOf(k, 'k: [Run(Pred(S(n)))],')
const finish = lineOf(k, 'k: [Run(Z())],')
const predS = lineOf(k, 'pred_s:')
const predFn = lineOf(k, 'pub fn Pred')

// The scene "Numbers as terms": how 0, 1 and 2 are written.
const numerals = [
  { n: '0', term: 'z' },
  { n: '1', term: 's(z)' },
  { n: '2', term: 's(s(z))' },
] as const

const numberRows = (at: number) => (
  <Svg viewBox="0 0 460 300" label="0 is z, 1 is s(z), 2 is s(s(z))">
    {numerals.map((row, i) => (
      <A key={row.n} show={i <= at}>
        <Label x={130} y={70 + i * 80} anchor="end" text={row.n} size={30} weight={600} />
        <Label x={165} y={68 + i * 80} anchor="middle" text="=" size={24} tone="var(--muted)" />
        <Box x={290} y={60 + i * 80} w={180} h={44} text={row.term} size={18} tone={i === at ? 'on' : 'plain'} />
      </A>
    ))}
  </Svg>
)

// The scene "One run": one rewrite per sub-step. A rule is a step; evaluating the function it
// wrote (dashed) belongs to the same step, which the brackets on the right group.
const runTerms = [
  { term: 'run(s(s(z)))', eq: false },
  { term: 'run(pred(s(s(z))))', eq: true },
  { term: 'run(s(z))', eq: false },
  { term: 'run(pred(s(z)))', eq: true },
  { term: 'run(z)', eq: false },
  { term: 'done(z)', eq: false },
] as const
const runStepSpans = [[0, 2], [2, 4], [4, 5]] as const
const ty = (i: number) => 40 + i * 78

const oneRun = (at: number) => {
  const last = runTerms.length - 1
  const reached = Math.min(at, last)
  const running = at <= last
  return (
    <Svg viewBox="0 0 460 560" label="One run of peano: run(s(s(z))) is rewritten to run(pred(s(s(z)))), pred evaluates to give run(s(z)), and so on to done(z), where no rule applies">
      {runTerms.map((t, i) => (
        <A key={t.term} show={i <= reached}>
          {i > 0 && <Arrow x1={150} y1={ty(i - 1) + 17} x2={150} y2={ty(i) - 19} on={running && i === reached} dash={runTerms[i - 1].eq} />}
          <Box x={150} y={ty(i)} w={210} text={t.term} tone={running && i === reached ? 'on' : 'plain'} dash={t.eq} />
        </A>
      ))}
      {runStepSpans.map(([from, to], n) => (
        <A key={n} show={reached >= to}>
          <path d={`M272 ${ty(from) + 6}h8V${ty(to) - 6}h-8`} fill="none" stroke="var(--faint)" strokeWidth={1.4} />
          <Label x={290} y={(ty(from) + ty(to)) / 2 + 4} text={`step ${n + 1}`} tone="var(--muted)" size={12} />
        </A>
      ))}
      <A show={at > last}>
        <Label x={150} y={ty(last) + 50} anchor="middle" text="no rule applies: the run stops" tone="var(--bad)" weight={600} />
      </A>
      <A show={at > last + 1}>
        <Label x={150} y={ty(last) + 90} anchor="middle" text="and started on 0, 1, 3, 1000, …?" tone="var(--ink)" weight={600} />
      </A>
    </Svg>
  )
}

export const overview: Lesson = {
  id: 'overview',
  title: 'Overview: why a run is not enough',
  against: coreCommit,
  scenes: [
    {
      id: 'o1',
      title: 'One definition, every lesson',
      panes: [{ id: 'k', label: 'The running example', source: k, lang: 'krs' }],
      frames: [
        { notes: [note('k', lineOf(k, '//! Peano numbers'), "As the common example for this guide, we use a specification of the natural numbers in the style of the [Peano axioms](https://mathworld.wolfram.com/PeanosAxioms.html), zero and successor, for its simplicity. It is written in KRS, a Rust-shaped language for definitions.")] },
        { hl: { k: span(k, 'k::sorts! {', 'S { n: Nat },') }, notes: [note('k', lineOf(k, 'Nat;'), "`Nat`, a sort: a type of the definition", 'Nat;'), note('k', lineOf(k, 'pub enum NatSyntax'), "The datatype: numbers built from `z` (zero) and `s` (successor).", 'NatSyntax')] },
      ],
    },
    {
      id: 'nums',
      title: 'Numbers as terms',
      panes: [{ id: 'k', label: 'The running example', source: k, lang: 'krs' }],
      visual: numberRows,
      frames: [
        { hl: { k: span(k, '#[k::syntax("z")]', 'Z(),') }, notes: [note('k', lineOf(k, '#[k::syntax("z")]'), "zero", '"z"')] },
        { hl: { k: span(k, '#[k::syntax("s({n})")]', 'S { n: Nat },') }, notes: [note('k', lineOf(k, '#[k::syntax("s({n})")]'), "`s(n)` is one more than `n`", 's({n})')] },
        { hl: { k: span(k, '#[k::syntax("s({n})")]', 'S { n: Nat },') }, notes: [note('k', lineOf(k, '#[k::syntax("s({n})")]'), "applied twice to `z`: 2", 's({n})')] },
      ],
    },
    {
      id: 'rules',
      title: 'A function and two rules',
      panes: [{ id: 'k', label: 'The running example', source: k, lang: 'krs' }],
      frames: [
        { hl: { k: span(k, '#[k::function', 'pub fn Pred') }, notes: [note('k', predFn, "`pred` (predecessor) takes a `Nat` and returns a `Nat`.", 'Pred(n: Term<Nat>) -> Term<Nat>')] },
        { hl: { k: [predS] }, notes: [note('k', predS, "Its first case: the predecessor of `s(n)` is `n`.", '(S(n)) => n')] },
        { hl: { k: span(k, '#[k::equation(owise)]', 'pred_other:') }, notes: [note('k', lineOf(k, '#[k::equation(owise)]'), "Its other case applies when the first does not: here, to `z`, whose predecessor is taken to be `z`.", 'owise')] },
        { hl: { k: span(k, 'k::sorts! {', 'Done { v: Val },', predFn) }, notes: [note('k', lineOf(k, 'impl Val for Nat;'), "`Val`, what a run finishes with; every `Nat` is a `Val`", 'impl Val for Nat;'), note('k', lineOf(k, 'pub enum StateSyntax'), "The machine's two states: `run(n)` while it counts down, `done(v)` when it has finished.", 'StateSyntax')] },
        { hl: { k: span(k, '#[k::configuration]', 'pub k: KSequence') }, notes: [note('k', lineOf(k, 'pub k: KSequence'), "The `k` cell is the instruction tape. In this definition it holds the whole machine state.")] },
        { hl: { k: [...span(k, 'count_down: {', '};'), ...span(k, 'finish: {', '};', countDown)] }, notes: [note('k', countDownTo, "While there is an `s`, count down.", 'Run(Pred(S(n)))'), note('k', lineOf(k, 'k: [Done(Z())],'), "At `z`, finish.", 'Done(Z())')] },
      ],
    },
    {
      id: 'run',
      title: 'One run',
      panes: [{ id: 'k', label: 'The running example', source: k, lang: 'krs' }],
      visual: oneRun,
      frames: [
        { hl: { k: [lineOf(k, 'Self { k: k::k![pgm] }')] }, notes: [note('k', lineOf(k, 'Self { k: k::k![pgm] }'), "Start the machine on 2: the `k` cell holds `run(s(s(z)))`.", 'pgm')] },
        { hl: { k: [countDown, countDownTo] }, notes: [note('k', countDown, "`run(s(s(z)))` matches, with `n` = `s(z)`", 'Run(S(n))'), note('k', countDownTo, "and is rewritten to `run(pred(s(s(z))))`", 'Run(Pred(S(n)))')] },
        { hl: { k: [predS] }, notes: [note('k', predS, "`pred(s(s(z)))` is `s(z)`"), note('k', lineOf(k, '#[k::function'), "A function is evaluated within the step that wrote it, so this is still step 1.", 'k::function')] },
        { hl: { k: [countDown] }, notes: [note('k', countDown, "`run(s(z))` matches, with `n` = `z`", 'Run(S(n))')] },
        { hl: { k: [predS] }, notes: [note('k', predS, "`pred(s(z))` is `z`")] },
        { hl: { k: [finish] }, notes: [note('k', finish, "`run(z)` matches", 'Run(Z())')] },
        { say: 'This run establishes one fact: started on 2, the machine stops at `done(z)` after three steps.' },
        { say: 'How can we prove something holds for ==every== run?' },
      ],
    },
  ],
}
