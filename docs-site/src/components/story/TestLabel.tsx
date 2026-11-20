// A test's name over its program, in a table cell: the name in small sans-serif, the program
// below it in monospace, so the two do not read as one string.

import { testName, type Test } from './data'
import styles from './Story.module.css'

export function TestLabel({ test }: { test: Test }) {
  return (
    <>
      <span className={styles.testName}>{testName(test.id)}</span>
      <span className={styles.testProgram}>{test.program}</span>
    </>
  )
}
