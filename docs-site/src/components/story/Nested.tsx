// Wraps a Markdown list whose nested lists should be visibly indented under their parent item.

import type { ReactNode } from 'react'
import styles from './Nested.module.css'

export function Nested({ children }: { children: ReactNode }) {
  return <div className={styles.nested}>{children}</div>
}
