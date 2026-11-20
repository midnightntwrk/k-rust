// A labelled rule that opens a part of the introduction, in place of the plain rule above its h2.

import type { ReactNode } from 'react'
import styles from './SectionBreak.module.css'

export function SectionBreak({ label, children }: { label: string; children: ReactNode }) {
  return (
    <div className={styles.break} role="separator">
      <span>
        <strong>{label}:</strong> {children}
      </span>
    </div>
  )
}
