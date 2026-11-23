'use client'

// Lesson 3: the running example's KORE, from lesson 2, read by Lean into the value c, one sentence
// of each kind. The KORE and Lean panes are generated (data.ts, "the running example, native").

import { lineOf, native, nativeKore, nativeLean, span } from '../data'
import { type Lesson, note } from '../lesson'
import { pipeline } from './p2-definition'

const sortNat = nativeKore('sortNat')
const symS = nativeKore('symS')
const predS = nativeKore('predS')
const predOther = nativeKore('predOther')
const countDown = nativeKore('countDown')

const core = nativeLean('core')
const srtNames = nativeLean('srtNames')
const ctorS = nativeLean('ctorS')
const fn0 = nativeLean('fn0')
const fn1 = nativeLean('fn1')
const rule0 = nativeLean('rule0')

export const koreToLean3: Lesson = {
  id: 'kore-to-lean',
  title: 'From KORE to Lean',
  number: 3,
  // the commit its generated panes were read at
  against: native.provenance.kcoreCommit.slice(0, 9),
  scenes: [
    {
      id: 'texts',
      title: 'The second part',
      visual: () => pipeline(2),
      frames: [
        { say: '[Lesson 2](/lean/definition) took the running example, peano, from KRS to a KORE file, `definition.kore`. This lesson does the second part: Lean reads that file and builds `c` from it, one sentence at a time.' },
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
