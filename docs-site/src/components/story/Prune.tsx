'use client'

// Scene: prune. The story corpus grown by the climb (tests 1 to 4), each test's rules and the
// edits it catches (the recorded coverage and kills, data.ts), and prune's walk: the latest test
// first, a test removable when every rule it fires and every edit it catches has another kept test.
// `krs kink prune` on story/plus/kink (2026-11-21) removes t1, t2 and t3 together and keeps t4,
// the only test that catches edit c; the walk below must reach that answer, or the build fails.
// (prune also counts the constructors each test parses, which change no decision here.)

import { caught, mutations, ruleNames, tests, testName, type Test } from './data'
import { Stage, usePlayer } from './player'
import styles from './Story.module.css'
import { TestLabel } from './TestLabel'

const pruneRemoves = ['t1', 't2', 't3']

type Obligation = { name: string; detail: string; holds: (test: Test) => boolean }
const obligations: Obligation[] = [
  ...ruleNames.map((rule) => ({ name: rule, detail: 'rule fires', holds: (test: Test) => (test.rules as readonly string[]).includes(rule) })),
  ...mutations.map((mutation) => ({ name: `edit ${mutation.id.toUpperCase()}`, detail: mutation.label, holds: (test: Test) => caught(mutation, test) })),
]

// The walk, latest test first: keep a test that is some obligation's only discharger among the
// tests still kept.
const kept = new Set(tests.map((test) => test.id))
const steps = [...tests].reverse().map((test) => {
  const others = tests.filter((other) => other.id !== test.id && kept.has(other.id))
  const only = obligations.filter((obligation) => obligation.holds(test) && !others.some(obligation.holds))
  if (only.length === 0) kept.delete(test.id)
  return { id: test.id, only }
})
const removed = steps.filter((step) => step.only.length === 0).map((step) => step.id).sort()
if (removed.join() !== pruneRemoves.join()) {
  throw new Error(`story scene: prune removes ${pruneRemoves.join(', ')}, the scene's walk removes ${removed.join(', ')}`)
}

const keptNames = tests.filter((test) => kept.has(test.id)).map((test) => testName(test.id))
const phases = [
  { decided: 0, caption: 'The corpus after the climb: four tests. Each one fires rules and catches edits, and some of that work is done twice.' },
  ...steps.map((step, index) => ({
    decided: index + 1,
    caption: step.only.length
      ? `${capital(testName(step.id))} is the only test that catches ${step.only.map((obligation) => obligation.name).join(', ')}: kept.`
      : `Everything ${testName(step.id)} does, a kept test also does: removable.`,
  })),
  { decided: steps.length, caption: `${keptNames.join(', ')} alone fires every rule and catches every edit. krs kink prune lists the rest; you decide what to remove.` },
]

function capital(text: string) {
  return text.charAt(0).toUpperCase() + text.slice(1)
}

export function Prune() {
  const player = usePlayer(phases.length, 1800)
  const phase = phases[player.at]
  const decided = new Map(steps.slice(0, phase.decided).map((step) => [step.id, step]))
  const current = steps[phase.decided - 1]?.id
  return (
    <Stage player={player} caption={phase.caption}>
      <div className={styles.tableWrap}>
        <table className={styles.table} style={{ minWidth: '36rem' }}>
          <thead>
            <tr>
              <th>test</th>
              {obligations.map((obligation) => (
                <th key={obligation.name}>
                  {obligation.name}
                  <span className={styles.mono}>{obligation.detail}</span>
                </th>
              ))}
              <th>prune</th>
            </tr>
          </thead>
          <tbody>
            {tests.map((test) => {
              const step = decided.get(test.id)
              const removable = step !== undefined && step.only.length === 0
              return (
                <tr key={test.id} className={current === test.id && player.at <= steps.length ? styles.fresh : removable ? styles.unused : undefined}>
                  <td><TestLabel test={test} /></td>
                  {obligations.map((obligation) => (
                    <td key={obligation.name}>
                      {obligation.holds(test) ? <span className={`${styles.pill} ${removable ? styles.idle : styles.pass}`}>✓</span> : null}
                    </td>
                  ))}
                  <td>
                    {step === undefined
                      ? <span className={`${styles.pill} ${styles.idle}`}>not checked</span>
                      : removable
                        ? <span className={`${styles.pill} ${styles.missed}`}>removable</span>
                        : <span className={`${styles.pill} ${styles.pass}`}>kept</span>}
                  </td>
                </tr>
              )
            })}
          </tbody>
        </table>
      </div>
    </Stage>
  )
}
