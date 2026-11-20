'use client'

// Three scenes on what a corpus is asked: projections (one corpus x, several f(x)), fuzzing an
// implementation and admitting what it finds, and negative cases that catch a grammar mutant.
// The projection table's programs and results are the story corpus's (data.ts); its memory
// column, the implementation fuzzer's numbers and the grammar example are illustrative.

import { Expansion } from './CorpusExpansion'
import { corpus, result } from './data'
import { Stage, Status, usePlayer } from './player'
import shared from './MutateTheSpec.module.css'
import expansion from './CorpusExpansion.module.css'
import styles from './Story.module.css'
import { TestLabel } from './TestLabel'

// Illustrative peak allocation of an implementation on each test of the story corpus.
const peaks: Readonly<Record<string, string>> = { t1: '0.2 MB', t2: '0.2 MB', t3: '0.3 MB' }
const peak = (id: string) => {
  const value = peaks[id]
  if (value === undefined) throw new Error(`Projections: no illustrative peak for story test ${id}`)
  return value
}

const projectionPhases = [
  { caption: <>The corpus <em>x</em> is the programs you keep. On its own it does not say what to compare.</> },
  { caption: <><em>f</em>₁ is the result the specification computes. An implementation must give the same value, and an edit of the specification that changes it is caught under <em>f</em>₁.</> },
  { caption: <><em>f</em>₂ asks only whether the program is accepted. It is a coarser question: an answer that differs but is still accepted agrees under <em>f</em>₂.</> },
  { caption: <><em>f</em>₃ is the implementation’s peak memory, a metric with a direction. The specification says nothing about it, yet the same corpus measures it.</> },
]

export function Projections() {
  const player = usePlayer(projectionPhases.length, 2200)
  const shown = player.at
  return (
    <Stage player={player} caption={projectionPhases[player.at].caption}>
      <div className={styles.tableWrap}>
        <table className={styles.table} style={{ minWidth: '30rem' }}>
          <thead>
            <tr>
              <th>corpus <em>x</em></th>
              {shown >= 1 && <th><em>f</em>₁ · result</th>}
              {shown >= 2 && <th><em>f</em>₂ · accepted</th>}
              {shown >= 3 && <th><em>f</em>₃ · peak memory <Status kind="illustrative" /></th>}
            </tr>
          </thead>
          <tbody>
            {corpus.map((test) => (
              <tr key={test.id}>
                <td><TestLabel test={test} /></td>
                {shown >= 1 && <td>{result('base', test.id)}</td>}
                {shown >= 2 && <td><span className={`${styles.pill} ${styles.pass}`}>accepted</span></td>}
                {shown >= 3 && <td>{peak(test.id)}</td>}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
    </Stage>
  )
}

const depths = [
  { depth: '1', peak: '0.3 MB' },
  { depth: '100', peak: '2 MB' },
  { depth: '100 000', peak: '410 MB' },
]

const implementationPhases = [
  { activity: 'Targets the implementation’s peak memory.', caption: 'The specification says what plus computes, not how much memory an implementation spends computing it. Point an existing fuzzer, such as cargo-fuzz or LibAFL, at the implementation with peak allocation as its objective.' },
  { activity: 'Climbs: keeps each input that raises the peak.', caption: 'The fuzzer keeps mutating the inputs that allocate the most. Deeper nesting of s(…) drives this implementation’s peak from 0.3 MB to 410 MB.' },
  { activity: 'Asks krs kink admit what the specification says of it.', caption: 'admit runs the found input through the specification: it is a valid program, its expected result is the specification’s, and admit reports what the case would add to the corpus.' },
  { activity: 'Saves the input as a test.', caption: 'Saved as a case, the input is graded like every other test: its result against the specification, and its peak memory under a memory projection, so a regression shows up in review.' },
]

export function ImplementationFuzzing() {
  const player = usePlayer(implementationPhases.length, 2000)
  const climbing = player.at >= 1
  const admitted = player.at >= 2
  const saved = player.at >= 3
  return (
    <Expansion player={player} actor="Implementation fuzzer" activity={implementationPhases[player.at].activity} title="Implementation · objective: peak memory" verdict={saved ? '✓ Kept: highest peak, the specification’s result' : admitted ? 'Highest peak found: depth 100 000' : climbing ? 'Keep inputs that raise the peak' : 'Objective: the largest allocation peak'} caption={implementationPhases[player.at].caption} count={4} added={admitted} confirmed={saved} checking={admitted} mode="admit" result="admitted" footer={
      <div className={shared.legend}><span>Illustrative implementation and numbers</span><span>Existing fuzzer · krs kink admit · saved case</span></div>
    }>
      <pre><code>{'plus(s(s(…s(zero)…)), zero)'}</code></pre>
      <div className={expansion.candidates}>
        <span>depth</span>
        {depths.map((entry, index) => (
          <code key={entry.depth} className={climbing ? (index < depths.length - 1 ? expansion.tried : expansion.hit) : undefined}>
            {entry.depth}{climbing ? ` · ${entry.peak}` : ''}
          </code>
        ))}
      </div>
      <div className={expansion.note}>Illustrative implementation of plus whose memory grows with nesting depth.</div>
    </Expansion>
  )
}

const negativePhases = [
  { activity: 'Starts from the specification’s grammar.', caption: 'An argument list is one or more expressions separated by commas. Play mutates it in place.' },
  { activity: 'Mutates the grammar: an argument list may end with a comma.', caption: 'A grammar mutant widens the language, so f(1, 2,) now parses. It adds programs and changes none, so every valid test parses to the same term as before.' },
  { activity: 'Parses every test again under the mutant’s grammar.', caption: 'Each valid test parses alike and runs alike, so the mutant survives. Tests of valid programs cannot see a grammar that only accepts more.' },
  { activity: 'Adds a negative case: f(1, 2,) must be rejected.', caption: 'The case states that the program is rejected at parse, and KRS checks that the specification does reject it there.' },
  { activity: 'The mutant accepts the negative case: caught.', caption: 'The mutant parses and runs f(1, 2,), so the negative case catches it. The same case asks every implementation to reject the program too.' },
]

export function NegativeCases() {
  const player = usePlayer(negativePhases.length, 2000)
  const mutated = player.at >= 1
  const parsing = player.at >= 2
  const added = player.at >= 3
  const caught = player.at >= 4
  return (
    <Expansion player={player} actor="KRS" activity={negativePhases[player.at].activity} title={mutated ? 'Grammar mutant · trailing comma' : 'Grammar · argument list'} verdict={caught ? '✓ Negative case catches the mutant' : added ? 'Negative case: f(1, 2,) is rejected at parse' : parsing ? 'Every valid test parses alike: survived' : mutated ? 'Mutant accepts every program the specification does, and more' : 'The specification’s grammar'} caption={negativePhases[player.at].caption} count={4} added={added} confirmed={caught} checking={parsing} mode="reparse" result="entry catches the mutant" footer={
      <div className={shared.legend}><span>Illustrative grammar</span><span>Mutate the syntax · state what must be rejected</span></div>
    }>
      <pre><code>{'args ::= expr ("," expr)*'}{mutated && <> <span className={shared.changed}>{'","?'}</span></>}</code></pre>
      <div className={expansion.note}>Illustrative grammar: the mutant lets an argument list end with a comma.</div>
    </Expansion>
  )
}
