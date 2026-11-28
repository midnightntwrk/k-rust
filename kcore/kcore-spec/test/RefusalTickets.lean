/-
  The refusal tickets (KcoreSpec/RefusalKind.lean), checked over every reason
  (`RefusalReason.all`, complete by `RefusalReason.mem_all`):
  - a ticket cites a ruling exactly where the kind claims one (`ticketCites`);
  - every `kk:` id a ticket or an open kind names is a directory of the catalogue, under
    `krs/semantics/kore/texts` or `cases` (directory names, no KORE read);
  - `--run` prints each open kind's entry, one per line, for test/refusal-tickets.sh, which checks
    that each entry's ruling is unsettled.
  Run from kcore/kcore-spec: `lake env lean -j1 test/RefusalTickets.lean`, or test/refusal-tickets.sh.
-/
import KcoreSpec.RefusalKind

open KCore.Parse

/-- The catalogue's root, from kcore/kcore-spec. -/
def catalogue : System.FilePath := "../../krs/semantics/kore"

/-- The entries an open kind names. -/
def openEntries : List String :=
  RefusalReason.all.filterMap fun r => match r.kind with
    | .openPoint e => some e
    | _ => none

/-- Every catalogue id a ticket or an open kind names, without `kk:`. -/
def citedIds : List String :=
  (RefusalReason.all.filterMap fun r => (r.ticket.dropPrefix? "kk:").map (·.toString)) ++ openEntries

#guard RefusalReason.all.all RefusalReason.ticketCites
#guard RefusalReason.all.length == 84
#guard RefusalReason.functionBoundConflict.kind == .unsupported
#guard RefusalReason.functionBoundConflict.ticket == "specFull"
#guard RefusalReason.overloadMeetMissing.kind == .unsupported
#guard RefusalReason.overloadMeetMissing.ticket == "overload-uncovered-arguments"
#guard RefusalReason.all.all fun r => !r.ticket.isEmpty

#eval show IO Unit from do
  for i in citedIds do
    let ok ← (catalogue / "texts" / i).isDir <||> (catalogue / "cases" / i).isDir
    unless ok do throw (IO.userError s!"kk:{i} names no directory under {catalogue}/texts or cases")

def main : IO UInt32 := do
  for e in openEntries do IO.println e
  return 0
