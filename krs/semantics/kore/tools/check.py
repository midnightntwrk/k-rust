#!/usr/bin/env python3
"""Check that the record of every entry (or of the named ones) is consistent with itself.

  check.py [--no-run] [cases/<id> | texts/<id> ...]
                                         (relative to the package directory, or absolute)
  check.py --ruling-sha ID...            print `ID SHA` per entry id (kk:ID or ID): the SHA-256 of
                                         its ruling (SCHEMA.md, "The ruling hash"); writes nothing
  check.py --reading-ids ID...           print `HYPOTHESIS POINT` per reading id of each entry: the
                                         ids its readings take, kk:<id>#<reading> at an entry of one
                                         point, kk:<id>/<point>#<reading> per point a reading's
                                         `points` names at an entry of several (SCHEMA.md 2.4,
                                         "Reading ids"); writes nothing
  check.py --mutant-name ID...           print `ID NAME` per reading id: the name of the mutant that
                                         takes it (kk:<entry>#<reading> -> <tNNN>-<reading>-taken,
                                         kk:<entry>/<point>#<reading> -> <tNNN>-<point>-<reading>-taken);
                                         exit 1 for an id that is no reading id of the catalogue
  check.py --readings-report             print, as JSON, the coverage of every reading id: its status
                                         covered-by-default, covered-with-recorded (its recorded
                                         alternatives listed), covered-by-mutant(<names>),
                                         recorded-no-mutation, covered-by-krs-case(<test>),
                                         distinguishing-control(<tests>) (a frontend id;
                                         a family's names its members' tests) or
                                         uncovered(<why>), an uncovered
                                         id's family (its entry's
                                         `family`, else unclassified) and its premise families (of
                                         native/PREMISES.toml, of the mutants at its point, else
                                         unclassified), the counts per family and per premise
                                         families, the
                                         mutant names off the rule above and the ratchet's verdict
  check.py --readings-baseline           write native/READINGS-BASELINE.toml for the present tree,
                                         keeping `strict`, each behind-ticket and point-ticket
                                         row, each [code_mutant] row that holds (below:
                                         "code-mutant") and each regression's covered row; every other
                                         uncovered id is written with its gaps (`gap`, below:
                                         "ratchet"), derived, never by hand

An entry is a directory with a hand-written entry.toml (SCHEMA.md) and tool-written evidence.
This script writes neither. An entry fails for one of four causes, and for nothing else:

  schema   entry.toml does not parse or does not have the form SCHEMA.md states;
  stale    a hash the evidence records is not the present one (the answer fields of entry.toml,
           the K text, kore.txt), or the entry has no evidence;
  differs  an implementation's result is not the ruling (or, at an unsettled entry, no reading)
           and no disposition names the implementation; or a disposition names one whose result
           is the ruling (a disposition does not outlive its difference);
  registry its [default], or a table of its [[default]], disagrees with KCore's open-point
           registry (SCHEMA.md, section 2.4): the registry's parameter for the entry (for a
           [[default]] table, the entry's row of the table's point) names another parameter,
           point, reading, policy or picks, the registry decides a default for the entry (or for
           one of its points) and the entry has no [default] (or no [[default]] table of that
           point), or the entry has a [default] (or a [[default]] table) and the registry decides
           none for it; or a name of a [[reading]]'s `points` is the point of no [[default]]
           table and of no registry row of the entry; or a reading of its
           [ruling.kore.default_end] is not the default of a decided parameter. Checked after
           schema.

Beside the four causes, every run reports the coverage of the readings (k-rust-a8, graph v75),
from TOML alone. A default reading (its point's [default] reading; a policy default's picks are no
one reading's default) is covered-by-default iff (i) a row of native/DEFAULTS.toml, the kore.k
choice rule that implements it, cites it: its entry, parameter, point and reading id, agreeing with
the registry's decided row and the entry's [default] (PREMCHECK; native/tools/defaults.ts checks
through the napi binding that the row's rule labels are kore.k's), and (ii) every other reading of
its point has a mutant of native/MUTATIONS.toml that takes it and that native/kink.lock records
killed, with a killer. A policy default (a8, graph v79) covers its picks together iff a policy row
of DEFAULTS.toml cites it (its policy and picks the registry row's and the entry's [default]'s),
every reading of its point the policy never picks has such a killed mutant, and each pick has at
least one control the row names (`controls`, pick -> native/controls dirs, which must exist) where
the pick's condition holds; a pick with none leaves it uncovered(pick-without-control). Neither a
default nor a pick is covered by a mutant of its own. Any other reading id is covered-by-mutant
where such a killed mutant takes it; else it is uncovered, with why. A mutant that a FLOW.toml
`[[waiver]] check = "mutation"` carries kills nothing, whatever kink.lock records: the reading it
takes stays uncovered, its why `waived (ticket <the waiver's ticket>)` (a8). A reading of a point
kore.k speaks to, which no in-place edit of kore.k can express, is recorded-no-mutation, neither
covered nor uncovered, where a row of native/UNMUTATED.toml records it (`reading`, its full reading
id; `argument`, why no edit expresses it; `reopens_if`, what would make one): a record whose
reading is no reading id of the catalogue, is recorded twice, is its point's default or a policy
pick, is taken by a mutant, or is a frontend id (below) is a fault, and fails the run. A point
kore.k cannot speak to at all is no such reading: a point whose text kompile rejects has no KORE,
so there is nothing for an edit of kore.k to express or fail to express (a8, FRONTCOV, graph v104;
corrected 2026-11-28). Its readings are frontend ids, outside kore.k's coverage and outside
UNMUTATED.toml. Membership is by FRONTEND-TESTS.toml at the package's root: every reading id of an
entry a row names is a frontend id, and such an entry is frontend-only, every text of it rejected
by kompile, which its evidence.json records (`kompile.exit` nonzero; an entry with no such record,
or with exit 0, is a fault). A [[control]] row (`reading`, its full reading id; `test`,
`<path from the checkout's root>.rs::<test name>`) names a krs test that shows an input whose
outcome under the reading is no other reading's and asserts what krs does there:
distinguishing-control(<test>), which covers nothing. A [[family]] row (`reading`, `members`,
`argument`, `test`; a8, FRONTCOV-4, 2026-11-28) records a reading whose open choice is one of its
members', its behaviours exactly theirs: its hypotheses are its members,
kk:<entry>#<reading>[<member>], and a [[control]] row names one with `member`; one naming the family
alone is a fault. A [[not_distinguishable]] row (`reading`, `family`, `member`, `test`,
`argument`) is a relation, no status: the reading's behaviours are exactly the member's, so the
two are one hypothesis, the member: a control names the member, never the reading, and the
reading has the member's status. A family's status is its members':
distinguishing-control(<their tests>) where each has a control, else uncovered naming those with
none. not-distinguishable is no status any row is given. A frontend id is covered-by-krs-case only where KCore's registry decides
its point and a test asserts that krs computes the decided reading's outcome on its control; at a
text kompile rejects no row form records that yet. A [[control]] row with `subject = "start-builder"`
(a8, option A, 2026-11-30) records a kill at a point k-rust's start builder decides: the registry
decides the point by a default that native/DEFAULTS-EXEMPT.toml classes frontend, and the row's
reading is an alternative (never the default, never with `member`). The mutant that takes it is a
variant of the builder (the reading's --mutant-name; no mutant of native/MUTATIONS.toml, which
edits kore.k), and the row is the record of its kill, as native/kink.lock is of a kore.k mutant's:
its test, the killer, runs the builder on a text of the entry, pins the start it writes under the
default, and fails under the variant, whose start differs there. The test's pass is the kill; the
Rust index test beside it holds the row to a test that exists, and check.py runs neither, so it
reads the row as it reads kink.lock. The reading is covered-by-krs-case(<test>). The default is
covered as any default is, where every other reading of its point is killed: here by those tests,
the DEFAULTS-EXEMPT.toml row standing for the citing rule, covered-by-krs-case(<the tests>); else
it is uncovered, naming the alternatives without a killed builder variant. A start-builder row is
of its point (a8, 2026-11-30): every reading id of that point is a frontend id, held to no
kompile rejection, and holds no row of another form or subject; the entry's other points stay
kore.k's. A frontend id no row names is uncovered (no krs control). An [[evidence]] row (`mutant`, `kompile_exit`, `test`, `argument`; a8, 2026-11-28) records
an evidence mutant of a frontend entry, kompile's rejection where the entry rules the text a
definition: named <tNNN>-<what>-evidence of one entry, no mutant of native/MUTATIONS.toml (kink
edits kore.k, which has no KORE of the text), its `kompile_exit` the exit evidence.json records. It
is listed with the evidence mutants, uncovered until a test asserts that krs compiles the text (no
row form records that yet). A row of the wrong form, naming no reading id of the catalogue, naming one twice, or
naming one a mutant takes, is a fault, and fails the run. A default (or a policy's picks) whose conditions hold with every
alternative killed or recorded-no-mutation, at least one recorded, is covered-with-recorded (a8), a
status of its own that lists the recorded alternatives. A mutant takes a reading
where its id is the reading's mutant name (--mutant-name), or that name and `-<site>`, one
hyphen-free word (a8, KDINTEG Q1); a reading so taken is killed, for every rule above, only where
every mutant that takes it is killed. The mutants PROSE_ROUTE names alone take a reading by their
misunderstanding, each the one id it names (the restricted prose route): eq-nonexec-in-order,
kk:t214-eq-nonexec-owise#in-order, which the DECIDE4 slice deletes; t13-closure-none-taken,
kk:c11-fn-no-equation#closure-none+applied-blocks (a8, NOMUT, option (b): c11's reading is t13's
closure-none with t03's default applied-blocks kept, which that mutant's edit is). An evidence mutant, `<tNNN>-<what>-evidence`, takes no reading and is listed
apart, covered iff killed. A READINGS.toml row covers nothing. A reading alias (`same_as`, a8,
2026-11-28) keeps its own id, and its status is exactly its target's, passed through from the
report; no record or behind-ticket row is of an alias.
  premcheck  a DEFAULTS.toml row of the wrong form, disagreeing with the registry or the entry, or
             naming a control directory that does not exist, fails the run; a decided registry row
             (of a default or a policy) that no row cites is reported. A row whose parameter no
             registry row has and krust's PENDING_ROWS lists (read from the registry cause's source
             below) is reported as pending: not a fault, and no citation, so its default stays
             uncovered; its form and its agreement with the entry are checked. A parameter that is
             neither a registry row nor pending is a fault (a8, 2026-11-28). A decided row that is
             not kore.k's to take is exempted by a row of native/DEFAULTS-EXEMPT.toml (a8,
             2026-11-28: `parameter`, `class`, `reason`), counted apart from the rows with no
             citation; an exemption of a row a DEFAULTS.toml row cites, of a row that is not
             decided, or, of class equivalence (no-instance), of a point whose other readings
             native/EQUIVALENT.toml (UNMUTATED.toml) does not record, is a fault.
  ratchet   native/READINGS-BASELINE.toml holds each reading id's status class (and each
             evidence mutant's), an uncovered one with its gap (a8, RBSTATUS, 2026-11-30), what it
             is missing, as the writer derives it from the facts the coverage is computed from:
             `{ status = "uncovered", gap = "<gap>" }`, the gap one of no-mutant (no mutant of
             MUTATIONS.toml takes the reading: write one), kill-unrecorded (a mutant takes it and
             kink.lock records no kill of it: the next record), waived (every unkilled mutant
             that takes it is carried by a FLOW.toml mutation waiver: the waiver's ticket),
             no-citing-rule (a default or policy no DEFAULTS.toml row cites),
             pick-without-control, no-krs-control (a frontend id) or alias-without-target; at a
             default or policy pick, which no mutant of its own covers, no-mutant and
             kill-unrecorded are its uncovered alternatives'. A reading missing several has them
             all, so that none masks another (a8, RBSTATUS2): `gap = ["<gap>", "<gap>", ...]`,
             distinct and in that order. Each run counts the uncovered ids by gap (`readings
             gaps of the uncovered ids`), an id with several under each, those behind or at a
             ticket apart, as the file holds them (their node, no gap). A gap the baseline holds
             that differs from the present one is a stale row, and one of neither form a fault;
             a row that holds a node (`waits_on`, the form before the gaps) in
             its place is held as one with a gap, until the writer rewrites it; a behind-ticket or
             point-ticket row holds a node, never a gap. An uncovered id the baseline does not
             hold or holds with neither a gap nor a node is a fault. A covered id (or evidence
             mutant) that is uncovered now is a regression, a check of its own (`readings
             regressions`) that reads no gap, ticket or node: a fault whatever the gap, and the
             writer keeps its covered row, so the ratchet only shrinks. The faults and the
             regressions fail the run only where the baseline's `strict`
             is true, and are printed otherwise. recorded-no-mutation is a status class of its own:
             a change to it (or a recorded id the baseline does not hold) is a fault, and so is a
             change from it to anything but covered-by-mutant: its record dropped with its reading
             not killed, or a mutant that takes it surviving. covered-with-recorded is a covered
             class like covered-by-default, and so is covered-by-krs-case; distinguishing-control
             is not: a covered id that is a distinguishing control now is a fault. A baseline's
             not-distinguishable (a class no row is given since FRONTCOV-4) is held like any
             other: uncovered now is a fault, another class a stale row.
             --readings-baseline rewrites the file, keeping `strict`, every behind-ticket and
             point-ticket row and every regression's covered row, and writing each other uncovered
             id's gaps.
  unmutated  a row of native/UNMUTATED.toml of the wrong form, or naming no reading it may record,
             fails the run.
  behind-ticket
             a reading kore.k never reaches, a construct ticket answering before its point is met
             (a8, 2026-11-28), is uncovered, counted apart inside the uncovered ids by its node
             (`N uncovered, of which M behind NODE`). Its baseline row carries `behind_ticket`, the
             ticket names, and `reason` beside status "uncovered" and `waits_on`, the node; the
             writer keeps both. It is covered only as any reading is, by a killed mutant or a
             covered default: a native/UNMUTATED.toml record of it is a fault, and an alternative
             behind a ticket counts as no recorded one at a default. A behind-ticket row of another
             form, or naming no reading id, fails the run.
  code-mutant
             a code mutant, a mutation of native/MUTATIONS.toml that takes no reading (its entry is
             settled) and is no evidence mutant, whose only kill today would be a ticket answer,
             no kill by meaning (a8, OVERASK; a8, 2026-12-01), has a row of the baseline's
             [code_mutant] table keyed by its id: status "uncovered", `behind_ticket`, `reason`
             and, optionally, `ticket_killers` (the programs, as kink.lock spells a killer, at
             which it was measured to answer one of those tickets); the writer keeps them. A
             killer kink.lock records of it (`killer`, and each projection's) that is in
             ticket_killers, or whose FLOW.toml expectation waiver names one of the tickets, is a
             ticket kill; any other may be a value kill, and the row is reported droppable, a
             stale row the writer keeps: kink.lock records one killer, the first it finds, which
             may be another program where the mutant answers a ticket, so the answer there is
             read and the row dropped, or the program added to ticket_killers, by hand. A row of
             another form, of no mutation of MUTATIONS.toml, of a mutant
             that takes a reading or of an evidence mutant, or with a ticket killer that is no
             file, fails the run, and --readings-baseline refuses to write while one does.
  frontend   a row of FRONTEND-TESTS.toml of the wrong form, naming no reading it may name, or of
             an entry whose text kompile accepted (a start-builder row's point excepted, not its
             entry's other points), fails the run; so does a start-builder row at a point the
             registry does not decide by a default that DEFAULTS-EXEMPT.toml classes frontend,
             naming the default, or beside a row of another kind at its point; the frontend ids
             are counted on a
             line of their own, `N frontend ids: C covered, D with a distinguishing control, U
             with no control; F families of M members, R of them a reading; V evidence mutants`,
             and out of the readings line's counts; an [[evidence]] row's exit that is not
             evidence.json's fails the run.

The registry is $KORE_IN_K_OPEN_POINTS, else kcore/open-points.toml at the root of the checkout
that holds the package. Where that file is absent the registry rule is skipped, and one line says
so; a registry that does not parse, or whose rows are not of its form, fails the run.

A [default] (or a [[default]] table) that no registry row pairs with passes the registry rule
where its parameter waits on a pending row: krust's PENDING_ROWS lists the name and no registry row
has it. Each such default is reported on a line `pending registry row <name> (krust's PENDING_ROWS)`
and counted in the summary; a name that is neither a registry row nor pending fails. The pending
rows are $KORE_IN_K_PENDING_ROWS, else crates/k-rust-backend/registry-pending-rows.json at the root
of the checkout (a JSON array of {"name", "point"}, in PENDING_ROWS' order). Where that file is
absent there is no pending state, and one line says so; a file that does not decode, or is not of
that form, fails the run.

Every [[reading]] of an entry a registry row names carries `value` (some, none, some-or-none,
not-a-value or nomodel: SCHEMA.md 2.4, "A reading's value"). A reading of such an entry without it
fails the registry rule, whether or not another of its readings has one (k-rust-a8, 2026-11-28: no
entry is pending any more), and a value outside the five is a schema fault.

Every run checks the id numbers (a8, 2026-11-30): within each of cases/ (cNN), texts/ (tNN) and
native/controls/ (cNNNN), no two directories carry the same number (compared as integers, so c0258
and c258 clash), since a number names one entry or control (a mutant's name takes a text's tNNN).
A clash fails the run and names every directory of the number; a clash between two branches thus
fails at whichever lands second. The spaces are separate (case c60 and control c60 are no clash),
and malformed/ is outside the check: its programs share a number by design (n23-dup-module,
n23-dup-sort, ...).

An implementation that differs from the ruling under a disposition is not a failure, whichever
implementation it is. The implementations are the rows of evidence.json and, for a case, kore.k
as krust runs it now: kore.k is kompiled once with `krust kcompile` (cached in the build directory
by the SHA-256 of kore.k and of the krust executable), the case's kore.pgm is run with
`krust krun --sort Pgm`, and the result is decoded with the case's symbols.json
(tools/korek.py korek): its final configurations, or its refusal and the reason it names. No K
reference tool runs.

--no-run         does not run kore.k: the schema, the hashes and the stored results only. Needs
                 nothing but Python.

One line per entry: its status and, per implementation, `=` (the ruling), `reading:<name>`,
`coincides:<name>`, `refused:<reason>` (kore.k, at an unsettled case whose interpreter is
"refused"), `unsupported:<ticket>` (kore.k, at an unsettled case whose interpreter is "unsupported":
kore.k is neither run nor compared there), `not-run` (kore.k, at an unsettled case whose interpreter
is "not-run": kore.k has not been run on the case, so it is neither run nor compared there either), or
`differs`. The summary counts the entries, settled and unsettled, and per
implementation the recorded differences, kore.k's apart. Exit 0 when no entry fails, 1 otherwise, 2 when
kore.k is to be run and no krust executable is found.

krust is $KRUST, else release/krust under $CARGO_TARGET_DIR, else the repository's
target/release/krust. Each krust run has a 60 s timeout. The build directory is
$KORE_IN_K_BUILD, by default kore-in-k under the system temporary directory.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib

PACKAGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def repository_of(package):
    """The root of the checkout that holds the package (krs/semantics/kore)."""
    return os.path.dirname(os.path.dirname(os.path.dirname(package)))


REPOSITORY = repository_of(PACKAGE)
sys.path.insert(0, os.path.join(PACKAGE, 'tools'))
import korek  # noqa: E402

BUILD = os.environ.get('KORE_IN_K_BUILD', os.path.join(tempfile.gettempdir(), 'kore-in-k'))
TIMEOUT_S = 60

KIND_DIR = {'case': 'cases', 'text': 'texts'}
ID_FORM = {'case': re.compile(r'c\d\d+-[a-z0-9-]+\Z'), 'text': re.compile(r't\d\d+-[a-z0-9-]+\Z')}
STATUSES = ('settled', 'unsettled')
KOMPILE = ('accepts', 'rejects', 'not-run')
SOURCES = ('manual', 'tutorial', 'domains', 'builtin-module', 'kore-syntax', 'kore-implicits', 'prelude', 'kompiled', 'matching-logic')
FRONTEND = ('as-ruled', 'differs', 'manual-silent')
# form -> the further fields a text ruling of that form carries
FORMS = {'means': (), 'same-text': ('other',), 'differs-in': ('other', 'sentences'), 'no-sentence': (),
         'rejected': (), 'no-model': (), 'hook-value': ('hook', 'points'), 'invalid': ()}
OBSERVED = ('kore.txt', 'kompile.txt')
INTERPRETER = 'kore.k'
# the interpreter of an unsettled case that kore.k refuses: the text leaves the point open
REFUSED = 'refused'
# the interpreter of an unsettled case whose text holds a construct kore.k does not cover: kore.k's
# result, if any, is no evidence on the case's point; ruling.unsupported_ticket names the ticket
UNSUPPORTED = 'unsupported'
# the interpreter of an unsettled case on which kore.k has not been run (KRS, 2026-11-29; SCHEMA.md
# 2.2): it names no reading and claims nothing of what kore.k would compute; a [[note]] of
# implementation kore.k says why the run was not made, and no disposition names kore.k
NOT_RUN = 'not-run'
# the interpreters at which kore.k's result is neither computed nor compared
UNCOMPARED = (UNSUPPORTED, NOT_RUN)

TOP_KEYS = {'id', 'kind', 'family', 'subject', 'retro', 'rests_on', 'holds_under', 'origin', 'text',
            'ruling', 'reading', 'default', 'disposition', 'observe', 'note', 'rules'}
# an entry's family (a8, graph v81; SCHEMA.md 2.1, "The families"): the subject matter its point is
# of, one value of this closed list, written by hand. Outside the ruling hash (ruling_hash reads
# [ruling] and [[reading]] only) and outside the answer hash. A value outside the list is a schema
# fault wherever the key stands; a missing key is one wherever some entry of the package carries the
# key (families_required), so that a package of hand-built entries none of which has one is checked
# without it, and the run says so
FAMILY = 'family'
FAMILIES = ('steps', 'priority', 'equations', 'connectives', 'sorts', 'attributes', 'tokens',
            'frontend', 'validity', 'integers', 'float', 'strings', 'collections', 'kequal')
# [[ruling.external_quote]], a passage of a pinned specification an entry relies on (SCHEMA.md 2.2,
# "A value stated by reference"), inside [ruling] and so inside the ruling hash, but for `verified`,
# which records a tool's check (ruling_hash): every key is required; `verified` is a bool, the other
# three are text
EXTERNAL_QUOTE_KEYS = ('pin', 'locator', 'text', 'verified')
# a citation of one in [ruling].reason, [ruling].statement, [ruling.kore].statement or a [[reading]]'s
# statement, answer or consequence, by its index in the array from 0
EXTERNAL_QUOTE_CITE = re.compile(r'external_quote\[(\d+)\]')
# the manifest of the pins, relative to the package: check.py reads the names of its [[spec]] rows,
# and never a pinned copy
SPECS = os.path.join('specs', 'SPECS.toml')
TEXT_KEYS = {'files', 'declaration', 'kompile', 'frontend', 'frontend_difference'}
RULING_KEYS = {'status', 'reason', 'basis', 'kore', 'finals', 'finals_canonical', 'statement', 'form',
               'other', 'sentences', 'hook', 'points', 'interpreter', 'unsupported_ticket', 'separates',
               'refuses', 'external_quote'}
# [ruling].refuses: a settled text entry of form means that rules a request on a valid text to have no
# answer carries refuses = true, and only then may its refused end name the entry itself (SCHEMA.md
# 2.1, 2.3 and 3). The field is read as written, never inferred from the statement or the reason.
REFUSES = 'refuses'
READING_KEYS = {'name', 'statement', 'finals', 'finals_canonical', 'answer', 'consequence', 'points',
                'kore', 'value', 'same_as'}
# a [[reading]]'s same_as, the reading alias (k-rust-a8, 2026-11-28; SCHEMA.md 2.4, "A reading
# alias"): the reading is another entry's reading, named by its reading id kk:<id>[/<point>]#<reading>,
# and holds `name` beside it and nothing else (a case alias its finals too, below), its statement,
# answer and consequence being the target's, so that one decision has one place. Inside the ruling
# hash, as every [[reading]] key is
SAME_AS = 'same_as'
ALIAS_KEYS = {'name', SAME_AS}
# a case alias (k-rust-a8, COVSPLIT ruling 1, 2026-11-28; SCHEMA.md 2.4, "A reading alias"): at a
# case the alias also holds its finals, `finals` or `finals_canonical` (one or both, as a reading's):
# the final configurations of this case's program under the target's reading, which the target, a
# reading of another text, cannot state. tools/case.py writes them into ruling_canonical by the
# alias's name, and compare matches the implementations' results against them as against any
# reading's finals. An alias at a text entry holds none: there its answer is its target's (ALIAS_KEYS)
ALIAS_FINALS = ('finals', 'finals_canonical')
# or, in their place, `kore` (k-rust-a8, 2026-11-29): [reading.kore.end] nomodel = "kk:<target entry>",
# or the target's reading id itself (k-rust-a8, 2026-11-30), where the target's reading leaves the
# case's text no model (alias_faults, reading_end_faults)
CASE_ALIAS_KEYS = ALIAS_KEYS | set(ALIAS_FINALS) | {'kore'}
ALIAS_FORM = re.compile(r'kk:([^/#\s]+)(?:/([^/#\s]+))?#([^/#\s]+)\Z')
# a [[reading]]'s value (SCHEMA.md 2.4, "A reading's value"; k-rust-a8, READVALUE): the reading's own
# claim on whether the application its point is about has a value, judged by hand and read as
# written, one of this closed set; at an entry of several points a table keyed by exactly the
# reading's points, each value one of the set (value_form_faults; k-rust-a8, Q1). Every reading of an
# entry a registry row names carries it, a fault at each that does not (reading_value_faults).
# nomodel (k-rust-a8, 2026-11-29): under the reading the text has no model, so it gives no finals
# and its end is no model, whatever the application; no application is asked for a value there
VALUE = 'value'
READING_VALUES = ('some', 'none', 'some-or-none', 'not-a-value', 'nomodel')
# a [[reading]]'s kore holds end alone, [reading.kore.end]: the end of the written KORE under the
# reading, of the forms of [ruling.kore].end (SCHEMA.md, section 2.3, "The end under a reading")
READING_KORE_KEYS = {'end'}
# beside an open [reading.kore.end], a reading's kore may also hold default_end: the end under the
# reading and the decided defaults of the ids its end leaves open, of [ruling.kore.default_end]'s
# form, read against the reading's open end (SCHEMA.md 2.3, "The default-mode end under a reading";
# k-rust-a8's ruling, 2026-11-30). A case alias's kore stays end alone (alias_nomodel_end).
READING_KORE_DEFAULT_KEYS = READING_KORE_KEYS | {'default_end'}
KORE_KEYS = {'statement', 'basis', 'end', 'default_end', 'open', 'rests_on'}
# [ruling.kore].end holds exactly one of these (SCHEMA.md, section 2.3); `undetermined` (k-rust-a8's
# ruling, 2026-11-30) is the terminal end where the text's models disagree on the finals
END_KEYS = ('finals', 'open', 'nomodel', 'refused', 'unsupported', 'unwritable', 'undetermined')
# the one entry an undetermined end names: the part ruling that no other form holds there, the
# full id, a space and the part in parentheses, as an unwritable end's entry (k-rust-a8's ruling)
UNDETERMINED_ENTRY = 'kk:t423-unstated-fact-conditional-end (7)'
# [ruling.kore.default_end], the end under the registry's default readings, beside an open end: one
# of END_KEYS and this table of parameter = reading (SCHEMA.md, section 2.3, "The default-mode end")
READINGS = 'readings'
# the start of the run an end is of, beside a hand-written KORE text
START = 'start.kore'
# [default], KCore's default for an unsettled entry's open point (SCHEMA.md, section 2.4): execution's
# choice, never the ruling, so it stands outside [ruling] and outside the ruling hash
DEFAULT_KEYS = {'parameter', 'reading', 'policy', 'picks', 'decided_by', 'reason'}
# [[default]], the form of an entry of several open points: one table per point the registry decides,
# each with the keys of [default] and the point's name, which the registry row of that parameter
# carries too (SCHEMA.md, section 2.4, "Several points")
POINT = 'point'
POINT_DEFAULT_KEYS = DEFAULT_KEYS | {POINT}
# a [[reading]]'s points, at an entry of several open points: the names of the points the reading is
# a reading of, so that a point's readings are those whose points name it (SCHEMA.md, section 2.4,
# "Several points")
POINTS = 'points'
DECIDED_BY = 'KCore'
# a parameter's name is descriptive: lower-case words joined by hyphens, none a catalogue id
PARAMETER_FORM = re.compile(r'[a-z][a-z0-9]*(?:-[a-z0-9]+)*\Z')
CATALOGUE_ID_WORD = re.compile(r'(?:\A|-)(?:kk|[tc]\d+)(?=-|\Z)')
# KCore's open-point registry: this variable, else kcore/open-points.toml at the checkout's root
OPEN_POINTS_ENV = 'KORE_IN_K_OPEN_POINTS'
OPEN_POINTS = os.path.join('kcore', 'open-points.toml')
# krust's pending registry rows (PENDING_ROWS, read as data): this variable, else this file at the
# checkout's root, a JSON array of {"name", "point"} objects
PENDING_ROWS_ENV = 'KORE_IN_K_PENDING_ROWS'
PENDING_ROWS = os.path.join('crates', 'k-rust-backend', 'registry-pending-rows.json')
# the line and the count of a default whose parameter waits on a pending row
PENDING_SOURCE = "krust's PENDING_ROWS"
# the status of a registry row: only a decided one has a default or a policy
OPEN_POINT_STATUSES = ('decided', 'undecided')
# a departure row (kind = "depart", a8, 2026-11-28): the decision departs from the text. Its default
# or picks are readings of the entry as at any row, rest included (READNAME, a8, 2026-11-30,
# registry_reading_faults). Its columns are the registry's form, checked by KCore's kkids
# (reg-columns, reg-source, reg-relation, reg-mutant and the rest), not here. A departure decides
# an unsettled entry only, as every row does: a settled entry is the judgement that its construct
# has one meaning, and a row departing from it would be the decision contradicting itself (a8,
# 2026-11-30, which removed the settled departure of 2026-11-28).
DEPART = 'depart'


def sha(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def answer_hash(entry):
    """The SHA-256 of the answer fields of an entry (SCHEMA.md, "evidence.json"): a change of any
    other field leaves the evidence current."""
    ruling = entry.get('ruling', {})
    answer = {'kompile': entry.get('text', {}).get('kompile'),
              'finals': ruling.get('finals'),
              'finals_canonical': ruling.get('finals_canonical'),
              'readings': [{'name': r.get('name'), 'finals': r.get('finals'),
                            'finals_canonical': r.get('finals_canonical')}
                           for r in entry.get('reading', [])]}
    text = json.dumps(answer, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
    return hashlib.sha256(text.encode()).hexdigest()


def ruling_hash(entry):
    """The SHA-256 of an entry's ruling (SCHEMA.md, "The ruling hash"): its [ruling] table, which
    holds [ruling.kore], [[ruling.basis]] and [[ruling.external_quote]], and its [[reading]] blocks,
    serialized as answer_hash serializes the answer. Dispositions, notes, observe pointers and the
    other fields are outside it, so a row that cites the entry stays current when only they change.
    So is each external quote's `verified`: it records a tool's check of the quote, not the ruling.
    The entry is not changed: the hash is taken of a copy."""
    ruling = entry.get('ruling', {})
    quotes = ruling.get('external_quote') if isinstance(ruling, dict) else None
    if isinstance(quotes, list):
        ruling = dict(ruling)
        ruling['external_quote'] = [{k: v for k, v in q.items() if k != 'verified'}
                                    if isinstance(q, dict) else q for q in quotes]
    ruling = {'ruling': ruling, 'reading': entry.get('reading', [])}
    text = json.dumps(ruling, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
    return hashlib.sha256(text.encode()).hexdigest()


def read_json(path):
    with open(path) as f:
        return json.load(f)


def read_text(path):
    with open(path) as f:
        return f.read()


def is_text(v):
    return isinstance(v, str) and v.strip() != ''


def is_texts(v):
    return isinstance(v, list) and all(isinstance(x, str) for x in v)


def basis_faults(basis, where):
    if not isinstance(basis, list) or not basis:
        return [f'{where}: no basis']
    out = []
    for i, b in enumerate(basis):
        if not isinstance(b, dict) or b.get('source') not in SOURCES:
            out.append(f'{where}.basis[{i}]: source is not one of {", ".join(SOURCES)}')
        elif not is_text(b.get('locator')) or not is_text(b.get('quote')):
            out.append(f'{where}.basis[{i}]: no locator or no quote')
    return out


def schema_faults(entry, directory, index, parameters=None, family_required=False):
    """The schema faults of a parsed entry.toml; `index` gives the status of every entry by id,
    `parameters`, where given, the ids of the entries whose [default] names each parameter, and
    `family_required` whether a missing `family` is a fault (families_required)."""
    out = []
    cid = os.path.basename(directory)
    kind = entry.get('kind')
    for k in sorted(set(entry) - TOP_KEYS):
        out.append(f'unknown field {k}')
    if kind not in KIND_DIR:
        return out + ['kind is not case or text']
    if entry.get('id') != cid:
        out.append(f'id is not the directory name {cid}')
    if not ID_FORM[kind].match(cid):
        out.append(f'the id of a {kind} has the form {"cNN-name" if kind == "case" else "tNN-name"}')
    if os.path.basename(os.path.dirname(directory)) != KIND_DIR[kind]:
        out.append(f'a {kind} entry stands under {KIND_DIR[kind]}/')
    if FAMILY in entry:
        if entry[FAMILY] not in FAMILIES:
            out.append(f'family {entry[FAMILY]!r} is not one of {", ".join(FAMILIES)}')
    elif family_required:
        out.append('no family')
    if not is_text(entry.get('subject')):
        out.append('no subject')
    if 'retro' in entry and not is_texts(entry['retro']):
        out.append('retro is not a list of row ids')
    if 'origin' in entry and not is_text(entry['origin']):
        out.append('origin is not a text')

    text = entry.get('text')
    if not isinstance(text, dict):
        return out + ['no [text]']
    for k in sorted(set(text) - TEXT_KEYS):
        out.append(f'unknown field text.{k}')
    if text.get('kompile') not in KOMPILE:
        out.append(f'text.kompile is not one of {", ".join(KOMPILE)}')
    files, decl = text.get('files'), text.get('declaration')
    if (files is None) == (decl is None):
        out.append('[text] has exactly one of files and declaration')
    elif decl is not None:
        if kind != 'text':
            out.append('only a text entry quotes a declaration')
        if not isinstance(decl, dict) or decl.get('source') not in SOURCES \
                or not is_text(decl.get('locator')) or not is_text(decl.get('quote')):
            out.append('text.declaration needs source, locator and quote')
        if text.get('kompile') in ('accepts', 'rejects'):
            out.append('a declaration quoted alone is not kompiled: text.kompile is not-run')
    elif not is_texts(files) or not files:
        out.append('text.files is not a list of file names')
    else:
        if kind == 'case' and files != ['def.k', 'pgm']:
            out.append('the files of a case are def.k and pgm')
        if kind == 'text' and len(files) != 1:
            out.append('a text entry has one K or KORE file')
        for f in files:
            if os.path.basename(f) != f or not os.path.isfile(os.path.join(directory, f)):
                out.append(f'text.files: no file {f} in the entry')
    if 'frontend' in text and text['frontend'] not in FRONTEND:
        out.append(f'text.frontend is not one of {", ".join(FRONTEND)}')
    if text.get('frontend') == 'differs' and not is_text(text.get('frontend_difference')):
        out.append('text.frontend = "differs" needs frontend_difference')

    ruling = entry.get('ruling')
    if not isinstance(ruling, dict):
        return out + ['no [ruling]']
    for k in sorted(set(ruling) - RULING_KEYS):
        out.append(f'unknown field ruling.{k}')
    status = ruling.get('status')
    if status not in STATUSES:
        return out + [f'ruling.status is not one of {", ".join(STATUSES)}']
    out += refuses_faults(entry)
    readings = entry.get('reading', [])
    dispositions = entry.get('disposition', [])
    if not isinstance(readings, list) or not isinstance(dispositions, list):
        return out + ['reading and disposition are arrays of tables']
    names = [r.get('name') for r in readings]
    if 'default' in entry:
        out += defaults_faults(entry['default'], names, status)
        for default in defaults_of(entry):
            parameter = default.get('parameter')
            others = [i for i in (parameters or {}).get(parameter, []) if i != cid]
            if others:
                out.append(f'default.parameter {parameter} is also the parameter of '
                           + ', '.join(f'kk:{i}' for i in sorted(set(others))) + ': a parameter names one entry')
    out += points_faults(entry)

    seen = set()
    for i, d in enumerate(dispositions):
        impl, how = d.get('implementation'), d.get('is')
        if not is_text(impl) or not is_text(d.get('reason')) or not is_text(how):
            out.append(f'disposition[{i}] needs implementation, is and reason')
            continue
        if impl in seen:
            out.append(f'two dispositions name {impl}')
        seen.add(impl)
        form, _, name = how.partition(':')
        if status == 'unsettled' and form in ('reading', 'coincides'):
            if name not in names:
                out.append(f'disposition[{i}]: is = "{how}" names no reading')
        elif how != 'difference':
            allowed = '"difference", "reading:<name>" or "coincides:<name>"' if status == 'unsettled' \
                else '"difference"'
            out.append(f'disposition[{i}]: at a {status} entry is = {allowed}')
    for i, o in enumerate(entry.get('observe', [])):
        if o.get('file') not in OBSERVED or ('contains' in o) == ('absent' in o) \
                or not is_text(o.get('contains', o.get('absent'))):
            out.append(f'observe[{i}] needs file ({" or ".join(OBSERVED)}) and one of contains and absent')
    for i, n in enumerate(entry.get('note', [])):
        if not is_text(n.get('implementation')) or not is_text(n.get('text')):
            out.append(f'note[{i}] needs implementation and text')

    rests = entry.get('rests_on', [])
    if not is_texts(rests):
        out.append('rests_on is not a list of entries')
        rests = []
    kore = ruling.get('kore')
    # a settled entry whose written KORE turns on an unsettled entry's point rests on that entry at
    # the KORE level only: its open set names it, the open [ruling.kore].end or, at a text with no
    # end, [ruling.kore].open (SCHEMA.md, sections 2.2 and 2.3)
    kore_only = open_ids_of(kore) | kore_open_ids(kore)
    for r in rests:
        if not r.startswith('kk:') or r[3:] not in index:
            out.append(f'rests_on: {r} names no entry')
        elif status == 'settled' and index[r[3:]] != 'settled' and r not in kore_only:
            out.append(f'a settled entry rests on {r}, which is {index[r[3:]]}'
                       + ', and its open set does not name it')
    # holds_under (SCHEMA.md 2.2): unsettled entries under every reading of whose point a settled
    # entry's finals hold; its form only (that they hold is the reason's claim)
    if 'holds_under' in entry:
        holds = entry['holds_under']
        if status != 'settled':
            out.append('holds_under stands at an entry that is not settled')
        if not is_texts(holds) or not holds or len(set(holds)) != len(holds):
            out.append('holds_under is not a non-empty list of entries, each once')
        else:
            for h in holds:
                if not h.startswith('kk:') or h[3:] not in index:
                    out.append(f'holds_under: {h} names no entry')
                elif index[h[3:]] == 'settled':
                    out.append(f'holds_under: {h} is settled')
                elif h in rests:
                    out.append(f'holds_under: {h} is also in rests_on')

    if not is_text(ruling.get('reason')):
        out.append('ruling: no reason')
    out += basis_faults(ruling.get('basis'), 'ruling')
    if kore is not None and not isinstance(kore, dict):
        out.append('ruling.kore: no statement')
    elif kore is not None:
        for k in sorted(set(kore) - KORE_KEYS):
            out.append(f'unknown field ruling.kore.{k}')
        if 'statement' in kore or 'end' not in kore:
            if not is_text(kore.get('statement')):
                out.append('ruling.kore: no statement')
            else:
                out += basis_faults(kore.get('basis'), 'ruling.kore')
        elif 'basis' in kore or not hand_written_kore(entry):
            out.append('ruling.kore holds end alone only at a hand-written KORE text, with no basis')
        if 'end' in kore:
            out += end_faults(entry, directory, index)
        if 'default_end' in kore:
            out += default_end_faults(entry, directory, index)
        if 'open' in kore:
            out += kore_open_faults(entry, index)
        if 'rests_on' in kore:
            # the entries the KORE derivation uses (SCHEMA.md 2.2): full ids, each once, among rests_on
            used = kore['rests_on']
            if not is_texts(used) or len(set(used)) != len(used):
                out.append('ruling.kore.rests_on is a list of ids, each once')
            else:
                for r in used:
                    if not r.startswith('kk:') or r[3:] not in index:
                        out.append(f'ruling.kore.rests_on: {r!r} names no entry by its full id')
                    elif r not in rests:
                        out.append(f'ruling.kore.rests_on: {r} is not one of rests_on')
    out += reading_end_faults(entry, directory, index)
    out += external_quote_faults(entry, os.path.dirname(os.path.dirname(directory)))
    if kind == 'text' and os.path.exists(os.path.join(directory, START)) and not hand_written_kore(entry):
        out.append(f'{START} stands beside a hand-written KORE text only')

    answers = [k for k in ('finals', 'finals_canonical', 'statement') if k in ruling]
    if status == 'settled':
        for k in ('interpreter', 'unsupported_ticket', 'separates'):
            if k in ruling:
                out.append(f'ruling.{k} belongs to an unsettled case')
        if readings:
            out.append('a settled entry has no reading')
        if kind == 'case':
            if 'statement' in ruling or 'form' in ruling:
                out.append('the ruling of a case is its finals, not a statement')
            if not any(is_texts(ruling.get(k)) for k in ('finals', 'finals_canonical')):
                out.append('a settled case needs finals (a list of terms; [] for no final configuration)')
        else:
            if 'finals' in ruling or 'finals_canonical' in ruling:
                out.append('the ruling of a text entry is a statement, not finals')
            if not is_text(ruling.get('statement')):
                out.append('a settled text entry needs a statement')
            form = ruling.get('form')
            if form not in FORMS:
                out.append(f'ruling.form is not one of {", ".join(FORMS)}')
            else:
                for k in FORMS[form]:
                    if k not in ruling:
                        out.append(f'form = "{form}" needs {k}')
                if form == 'invalid' and not (
                        isinstance(text, dict) and text.get('kompile') == 'not-run'
                        and is_texts(text.get('files')) and len(text['files']) == 1
                        and text['files'][0].endswith('.kore')):
                    out.append('form = "invalid" is of a hand-written KORE text only: '
                               'one .kore file in text.files, text.kompile not-run')
                other = ruling.get('other')
                if 'other' in FORMS[form] and is_text(other) \
                        and (not other.startswith('kk:') or other[3:] not in index):
                    out.append(f'ruling.other: {other} names no entry')
    else:
        if answers:
            out.append(f'an unsettled entry has no answer of its own ({", ".join(answers)}): '
                       'its readings carry one each')
        # an alias counts through its target: two aliases of one target are one reading
        targets = {r[SAME_AS] for r in readings if is_alias(r) and isinstance(r[SAME_AS], str)}
        if len([r for r in readings if not is_alias(r)]) + len(targets) < 2:
            out.append('an unsettled entry needs at least two readings')
        if len(set(names)) != len(names):
            out.append('two readings have one name')
        out += alias_faults(entry, os.path.dirname(os.path.dirname(directory)))
        for i, r in enumerate(readings):
            if is_alias(r):
                # its fields are alias_faults' (a case alias's finals included); statement, answer
                # and consequence are its target's
                continue
            for k in sorted(set(r) - READING_KEYS):
                out.append(f'unknown field reading[{i}].{k}')
            if not is_text(r.get('name')) or not is_text(r.get('statement')):
                out.append(f'reading[{i}] needs name and statement')
            has_finals = any(is_texts(r.get(k)) for k in ('finals', 'finals_canonical'))
            if has_finals == is_text(r.get('answer')):
                out.append(f'reading[{i}] needs one answer: finals, or answer in prose')
            if not is_text(r.get('consequence')):
                out.append(f'reading[{i}] needs a consequence')
            out += value_form_faults(entry, i, r)
        if kind == 'case':
            interp = ruling.get('interpreter')
            if interp not in ('outside', REFUSED, UNSUPPORTED, NOT_RUN) and interp not in names:
                out.append('an unsettled case needs interpreter: a reading\'s name, "outside", "refused", '
                           '"unsupported" or "not-run"')
            elif interp == UNSUPPORTED and not is_text(ruling.get('unsupported_ticket')):
                out.append('interpreter = "unsupported" needs unsupported_ticket, the ticket that covers the '
                           'construct')
            elif interp == REFUSED and not refusal_reasons(entry, index):
                out.append('interpreter = "refused" needs an unsettled entry in rests_on whose open point '
                           'a refusal of kore.k names (tools/korek.py, REFUSALS)')
            elif interp == 'outside' and INTERPRETER not in seen:
                out.append(f'interpreter = "outside" needs a disposition for {INTERPRETER}')
            elif interp != 'outside' and INTERPRETER in seen:
                out.append(f'a disposition names {INTERPRETER}, whose reading interpreter gives: '
                           'only interpreter = "outside" has one')
            if interp != UNSUPPORTED and 'unsupported_ticket' in ruling:
                out.append('ruling.unsupported_ticket belongs to interpreter = "unsupported"')
            # its own test, beside the chain above, so that a disposition naming kore.k still faults
            if interp == NOT_RUN and not any(isinstance(n, dict) and n.get('implementation') == INTERPRETER
                                             for n in entry.get('note', [])):
                out.append(f'interpreter = "not-run" needs a [[note]] of implementation {INTERPRETER} '
                           'saying why the run was not made')
            if 'separates' in ruling:
                known = mutation_ids(os.path.dirname(os.path.dirname(directory)))
                if not is_texts(ruling['separates']):
                    out.append('ruling.separates is not a list of mutation ids')
                elif known is not None:
                    for m in ruling['separates']:
                        if m not in known:
                            out.append(f'ruling.separates: no mutation {m} in MUTATIONS.toml')
        else:
            for k in ('interpreter', 'unsupported_ticket', 'separates'):
                if k in ruling:
                    out.append(f'ruling.{k} belongs to an unsettled case')
    return out


def spec_names(package):
    """(the names of the [[spec]] rows of the package's specs/SPECS.toml, None) or (None, the
    fault): only the manifest is read, never a pinned copy it names."""
    path = os.path.join(package, SPECS)
    if not os.path.exists(path):
        return None, f'no {SPECS} in the package, whose [[spec]] rows ruling.external_quote pins name'
    try:
        with open(path, 'rb') as f:
            specs = tomllib.load(f).get('spec', [])
    except tomllib.TOMLDecodeError as err:
        return None, f'{SPECS} does not parse: {err}'
    if not isinstance(specs, list):
        return None, f'{SPECS}: spec is not an array of tables'
    return {s.get('name') for s in specs if isinstance(s, dict)}, None


def external_quote_faults(entry, package):
    """The faults of the entry's [[ruling.external_quote]] tables (SCHEMA.md 2.2, "A value stated
    by reference"): their keys and types, each pin a [[spec]] name of specs/SPECS.toml, and each
    citation external_quote[N] in [ruling].reason, [ruling].statement (a settled text entry's),
    [ruling.kore].statement or a [[reading]]'s statement, answer or consequence an index of the
    array. A quote's text is not compared with its pin: no pinned copy is read."""
    ruling = entry.get('ruling', {})
    quotes = ruling.get('external_quote', [])
    if not isinstance(quotes, list) or not all(isinstance(q, dict) for q in quotes):
        return ['ruling.external_quote is an array of tables']
    out = []
    if quotes:
        names, fault = spec_names(package)
        if fault:
            out.append(fault)
        for i, q in enumerate(quotes):
            where = f'ruling.external_quote[{i}]'
            for k in sorted(set(q) - set(EXTERNAL_QUOTE_KEYS)):
                out.append(f'unknown field {where}.{k}')
            for k in EXTERNAL_QUOTE_KEYS:
                if k not in q:
                    out.append(f'{where} needs {k}')
                elif k == 'verified':
                    if not isinstance(q[k], bool):
                        out.append(f'{where}.verified is not true or false')
                elif not is_text(q[k]):
                    out.append(f'{where}.{k} is not a text')
            if names is not None and is_text(q.get('pin')) and q['pin'] not in names:
                out.append(f'{where}.pin {q["pin"]} names no [[spec]] of {SPECS}')
    kore = ruling.get('kore')
    cited = [('ruling.reason', ruling.get('reason')), ('ruling.statement', ruling.get('statement'))]
    if isinstance(kore, dict):
        cited.append(('ruling.kore.statement', kore.get('statement')))
    readings = entry.get('reading', [])
    if isinstance(readings, list):
        for i, r in enumerate(readings):
            if isinstance(r, dict):
                cited += [(f'reading[{i}].{k}', r.get(k)) for k in ('statement', 'answer', 'consequence')]
    for where, prose in cited:
        if not isinstance(prose, str):
            continue
        missing = sorted({int(m.group(1)) for m in EXTERNAL_QUOTE_CITE.finditer(prose)
                          if int(m.group(1)) >= len(quotes)})
        for n in missing:
            out.append(f'{where} cites external_quote[{n}], and the entry has {len(quotes)} '
                       'ruling.external_quote tables')
    return out


def is_descriptive(name):
    """Whether `name` is a descriptive name: lower-case words joined by hyphens, none a catalogue id."""
    return is_text(name) and bool(PARAMETER_FORM.match(name)) and not CATALOGUE_ID_WORD.search(name)


def defaults_of(entry):
    """The entry's default tables: its one [default], or each table of its [[default]] (SCHEMA.md,
    section 2.4); empty where it has none. A value of neither form gives none (a schema fault)."""
    value = entry.get('default')
    if isinstance(value, dict):
        return [value]
    if isinstance(value, list):
        return [d for d in value if isinstance(d, dict)]
    return []


def several_points(entry):
    """Whether the entry is of several open points (SCHEMA.md, section 2.4, "Several points"): its
    default is [[default]], or a [[reading]] of it has points."""
    readings = entry.get('reading')
    return isinstance(entry.get('default'), list) or (
        isinstance(readings, list) and any(isinstance(r, dict) and POINTS in r for r in readings))


def readings_of_point(entry, point):
    """The names of the entry's readings of `point`, in the entry's order: those whose points name it
    (SCHEMA.md, section 2.4, "Several points")."""
    readings = entry.get('reading')
    if not isinstance(readings, list):
        return []
    return [r.get('name') for r in readings
            if isinstance(r, dict) and is_texts(r.get(POINTS)) and point in r[POINTS]]


def reading_id(eid, reading, point=None):
    """A reading id (SCHEMA.md, section 2.4, "Reading ids"): kk:<eid>#<reading> at an entry of one
    point; kk:<eid>/<point>#<reading>, the reading at that point, at an entry of several."""
    return f'kk:{eid}#{reading}' if point is None else f'kk:{eid}/{point}#{reading}'


def reading_ids(entry):
    """The reading ids of the entry, each with its point's whole name and its reading, in the
    entry's order: at an entry of one point, one per reading, of the point named by the entry's id;
    at an entry of several, one per point each reading's points names, of the point <id>/<point>.
    A reading of an entry of several points whose points is absent is of no point yet, and has no
    id until a point is given it."""
    eid = entry.get('id')
    readings = entry.get('reading')
    if not isinstance(readings, list):
        return []
    several = several_points(entry)
    out = []
    for r in readings:
        if not isinstance(r, dict) or not is_text(r.get('name')):
            continue
        if not several:
            out.append((reading_id(eid, r['name']), eid, r['name']))
        elif is_texts(r.get(POINTS)):
            out += [(reading_id(eid, r['name'], p), f'{eid}/{p}', r['name']) for p in r[POINTS]]
    return out


def is_alias(r):
    """Whether a [[reading]] is a reading alias: it carries same_as (SCHEMA.md 2.4, "A reading alias")."""
    return isinstance(r, dict) and SAME_AS in r


def entry_by_id(package, eid):
    """The parsed entry.toml of the package's entry `eid`, None where there is none or it does not
    parse."""
    for sub in KIND_DIR.values():
        d = os.path.join(package, sub, eid)
        if os.path.isdir(d):
            return load(d)[0]
    return None


def alias_target(package, target, cache, current=None):
    """(the entry, its [[reading]] table) of the reading id `target`, None where it is no reading id
    of the catalogue: one of the ids reading_ids gives the entry, so that its point is of the
    entry's form (none at an entry of one point, one of its points at an entry of several). The
    entry `current`, the one being checked, is read as given, not from its file; `cache` holds the
    entries read."""
    m = ALIAS_FORM.match(target) if isinstance(target, str) else None
    if m is None:
        return None
    eid = m.group(1)
    if current is not None and current.get('id') == eid:
        e = current
    else:
        if eid not in cache:
            cache[eid] = entry_by_id(package, eid)
        e = cache[eid]
    if not isinstance(e, dict):
        return None
    for hypothesis, _, name in reading_ids(e):
        if hypothesis == target:
            return e, next(r for r in e['reading'] if isinstance(r, dict) and r.get('name') == name)
    return None


def alias_nomodel_end(r):
    """Whether the reading's kore is [reading.kore.end] of nomodel alone, the one end a case alias
    states (k-rust-a8, 2026-11-29). Its id, the alias's target entry, is end_form_faults'
    (alias_nomodel)."""
    kore = r.get('kore') if isinstance(r, dict) else None
    return (isinstance(kore, dict) and set(kore) == READING_KORE_KEYS and isinstance(kore['end'], dict)
            and set(kore['end']) == {'nomodel'})


def alias_faults(entry, package):
    """The faults of the entry's reading aliases against the catalogue (SCHEMA.md 2.4, "A reading
    alias"): an alias holds name and same_as only, and at a case its finals beside them, finals or
    finals_canonical (one or both, each a list of texts), which it must hold there (CASE_ALIAS_KEYS:
    the case's final configurations under the target's reading), or in their place, where under the
    target's reading the case's text has no model, a [reading.kore.end] of nomodel alone (k-rust-a8,
    2026-11-29; its id is reading_end_faults'), never both; its target is a reading id of the catalogue,
    kk:<id>[/<point>]#<reading>, whose reading is no alias itself (no chain; a walk that leads back
    to the alias is a cycle, an alias of itself one too); an entry of one point has its own readings
    or aliases, not both, since both would be of its one point, and an entry whose readings are
    aliases carries no [default], its target's registry row deciding the point. An alias carries no
    points, so its point at an entry of several points is not ruled, and it stands at an entry of one
    point only. That the target's parameter has a registry row is cause 4's (alias_registry_faults).
    `rests_on` is not followed: an alias is no rests_on, and a target that rests on the aliasing
    entry is no cycle."""
    readings = entry.get('reading')
    if not isinstance(readings, list):
        return []
    aliases = [(i, r) for i, r in enumerate(readings) if is_alias(r)]
    if not aliases:
        return []
    out = []
    several = several_points(entry)
    if several:
        out.append(f'an alias ({SAME_AS}) stands at an entry of one point only: it carries no '
                   f'{POINTS}, and its point at an entry of several is not ruled')
    elif any(isinstance(r, dict) and not is_alias(r) for r in readings):
        out.append(f'an entry of one point holds its own readings or aliases ({SAME_AS}), not both: '
                   'they would be of its one point')
    if isinstance(entry.get('default'), dict):
        out.append(f'an entry whose readings are aliases ({SAME_AS}) carries no [default] for their '
                   "point: the target's registry row decides it")
    me = entry.get('id')
    case = entry.get('kind') == 'case'
    cache = {}
    for i, r in aliases:
        where = f'reading[{i}]'
        extra = sorted(set(r) - (CASE_ALIAS_KEYS if case else ALIAS_KEYS))
        if case:
            if extra or not is_text(r.get('name')):
                out.append(f'{where}: a case alias holds name, {SAME_AS} and its finals ('
                           + ' or '.join(ALIAS_FINALS) + ') only'
                           + (f', not {", ".join(extra)}: they are read from its target' if extra else ''))
            held = [k for k in ALIAS_FINALS if k in r]
            if 'kore' in r:
                # (k-rust-a8, 2026-11-29) the end of the case under the target's reading may be no
                # model while the case stays open: the alias then states that end, which has no
                # final configuration, in place of its finals
                if not alias_nomodel_end(r):
                    out.append(f'{where}.kore: a case alias\'s kore holds end alone, whose one key is '
                               'nomodel')
                if held:
                    out.append(f'{where}: a case alias whose end is no model holds no finals '
                               f'({", ".join(held)}): under no model the program has no final configuration')
            elif not held:
                out.append(f'{where}: a case alias needs its finals ({" or ".join(ALIAS_FINALS)}), the '
                           "final configurations of the case's program under its target's reading, "
                           'which the target does not state, or, where that reading leaves the case no '
                           'model, a [reading.kore.end] of nomodel')
            for k in held:
                if not is_texts(r[k]):
                    out.append(f'{where}.{k} is a list of texts')
        elif extra or not is_text(r.get('name')):
            out.append(f'{where}: an alias holds name and {SAME_AS} only'
                       + (f', not {", ".join(extra)}: they are read from its target' if extra else ''))
        target = r[SAME_AS]
        if not isinstance(target, str) or ALIAS_FORM.match(target) is None:
            out.append(f'{where}.{SAME_AS} is no reading id kk:<id>[/<point>]#<reading>')
            continue
        found = alias_target(package, target, cache, entry)
        if found is None:
            out.append(f'{where}.{SAME_AS}: {target} is no reading id of the catalogue (check.py --reading-ids)')
            continue
        if not is_alias(found[1]):
            continue
        mine = None if several or not is_text(r.get('name')) else reading_id(me, r['name'])
        cycle, cur, seen = target == mine, found[1], {target}
        while not cycle and is_alias(cur):
            nxt = cur[SAME_AS]
            if nxt == mine:
                cycle = True
            elif not isinstance(nxt, str) or nxt in seen:
                break
            else:
                seen.add(nxt)
                step = alias_target(package, nxt, cache, entry)
                if step is None:
                    break
                cur = step[1]
        if cycle:
            out.append(f'{where}.{SAME_AS}: {target} leads back to this reading: a cycle')
        else:
            out.append(f'{where}.{SAME_AS}: {target} is itself an alias (of {found[1][SAME_AS]}): a '
                       'target is a reading of its own, never a chain')
    return out


def alias_registry_faults(entry, rows):
    """Cause 4 of the entry's reading aliases (SCHEMA.md 2.4, "A reading alias"): each target is a
    reading of a parameter with a registry row, a row whose entry is the target's kk:<id> and whose
    point is the target's (none at an entry of one point), decided or not."""
    readings = entry.get('reading')
    out = []
    for i, r in enumerate(readings if isinstance(readings, list) else []):
        m = ALIAS_FORM.match(r[SAME_AS]) if is_alias(r) and isinstance(r[SAME_AS], str) else None
        if m is None:
            continue
        eid, point = m.group(1), m.group(2)
        if not any(isinstance(row, dict) and row.get('entry') == f'kk:{eid}' and row.get(POINT) == point
                   for row in rows):
            out.append(f'reading[{i}].{SAME_AS}: {r[SAME_AS]} is a reading of no parameter with a registry '
                       f'row (none of entry kk:{eid}' + (f' and point {point}' if point else ' and no point') + ')')
    return out


def points_faults(entry):
    """The faults of the entry's [[reading]] points against the entry alone (SCHEMA.md, section 2.4,
    "Several points"): at an entry of several points every reading has points (k-rust-a8,
    2026-11-28), and each points a non-empty list of descriptive names, each once; none beside a
    [default], the form of an entry of one point; and each [[default]] table's reading, or each of
    its picks, a reading of the table's point, one whose points name it, rest included (READNAME,
    a8, 2026-11-30). That each name of points is a point a [[default]] table or a registry row of the entry declares is
    open_point_faults'."""
    readings = entry.get('reading')
    if not isinstance(readings, list):
        return []
    out = []
    pointed = False
    several = several_points(entry)
    for i, r in enumerate(readings):
        if not isinstance(r, dict):
            continue
        if POINTS not in r:
            if several:
                out.append(f'reading[{i}] has no {POINTS} at an entry of several points, where every '
                           'reading names the non-empty list of the points it is of')
            continue
        pointed = True
        points = r[POINTS]
        if not is_texts(points) or not points or len(set(points)) != len(points) \
                or not all(is_descriptive(p) for p in points):
            out.append(f'reading[{i}].{POINTS} is a non-empty list of the names of the points the '
                       'reading is of, each once, each a descriptive name')
    value = entry.get('default')
    if pointed and isinstance(value, dict):
        out.append(f'a [[reading]] has {POINTS} beside [default], the form of an entry of one point: '
                   'an entry of several points writes [[default]], one table per point')
    if isinstance(value, list):
        for i, default in enumerate(value):
            if not isinstance(default, dict) or not is_text(default.get(POINT)):
                continue
            point = default[POINT]
            own = readings_of_point(entry, point)
            if is_text(default.get('reading')):
                named = [default['reading']]
            else:
                named = default['picks'] if is_texts(default.get('picks')) else []
            for name in named:
                if name not in own:
                    out.append(f'default[{i}]: {name!r} is no reading of point {point}, whose readings '
                               f'are those whose {POINTS} name it: {own!r}')
    return out


def defaults_faults(value, names, status):
    """The faults of the entry's default, of either form (SCHEMA.md, section 2.4): one [default]
    table with no point, or [[default]], a non-empty array of tables, each with a point, no two of
    one point or of one parameter."""
    if isinstance(value, dict):
        return default_faults(value, names, status, 'default', DEFAULT_KEYS)
    if not isinstance(value, list) or not value:
        return ['default is a table, [default], or a non-empty array of tables, [[default]]']
    out = []
    points, parameters = {}, {}
    for i, default in enumerate(value):
        where = f'default[{i}]'
        out += default_faults(default, names, status, where, POINT_DEFAULT_KEYS)
        if not isinstance(default, dict):
            continue
        point = default.get(POINT)
        if not is_descriptive(point):
            out.append(f'{where}.{POINT} is the name of one of the entry\'s open points, a descriptive '
                       'name, lower-case words joined by hyphens, never a catalogue or ticket id')
        else:
            points.setdefault(point, []).append(i)
        if is_text(default.get('parameter')):
            parameters.setdefault(default['parameter'], []).append(i)
    for point, at in sorted(points.items()):
        if len(at) > 1:
            out.append(f'default tables {", ".join(map(str, at))} are of one point, {point}: one table per point')
    for parameter, at in sorted(parameters.items()):
        if len(at) > 1:
            out.append(f'default tables {", ".join(map(str, at))} name one parameter, {parameter}: '
                       'a parameter decides one point')
    return out


def default_faults(default, names, status, where='default', keys=DEFAULT_KEYS):
    """The faults of [default], or of one table of [[default]] at `where` (SCHEMA.md, section 2.4),
    against the entry alone: its fields, exactly one of reading and policy, picks with a policy
    only, every name it gives one of the entry's [[reading]] names, and an unsettled entry. On a
    departure row as on any other, rest included (READNAME, a8, 2026-11-30, which withdrew the
    departure's rest with no reading of 2026-11-28). Agreement with KCore's registry is
    open_point_faults', and the registry's own names registry_reading_faults'. A [[default]]
    table's point is defaults_faults'."""
    if not isinstance(default, dict):
        return [f'{where} is not a table']
    out = [f'unknown field {where}.{k}' for k in sorted(set(default) - keys)]
    if status != 'unsettled':
        out.append(f'{where} stands at an unsettled entry only: a settled entry leaves no point open')
    if not is_descriptive(default.get('parameter')):
        out.append(f'{where}.parameter is a descriptive name, lower-case words joined by hyphens, '
                   'never a catalogue or ticket id')
    if ('reading' in default) == ('policy' in default):
        out.append(f'{where} has exactly one of reading and policy')
    if 'reading' in default:
        if not is_text(default['reading']) or default['reading'] not in names:
            out.append(f'{where}.reading {default["reading"]!r} is no [[reading]] of the entry')
        if 'picks' in default:
            out.append(f'{where}.picks stands with policy only')
    if 'policy' in default:
        picks = default.get('picks')
        if not is_text(default['policy']):
            out.append(f'{where}.policy is not a text')
        if not is_texts(picks) or len(set(picks)) != len(picks) or len(picks) < 2:
            out.append(f'{where}: a policy needs picks, the two or more readings it can pick, each once')
        else:
            for p in picks:
                if p not in names:
                    out.append(f'{where}.picks: {p!r} is no [[reading]] of the entry')
    if default.get('decided_by') != DECIDED_BY:
        out.append(f'{where}.decided_by is "{DECIDED_BY}", who decides a default')
    if not is_text(default.get('reason')):
        out.append(f'{where}: no reason')
    return out


def open_points_path(package):
    """The registry the [default]s are checked against: $KORE_IN_K_OPEN_POINTS, else
    kcore/open-points.toml at the root of the checkout that holds the package."""
    return os.environ.get(OPEN_POINTS_ENV) or os.path.join(repository_of(package), OPEN_POINTS)


def load_open_points(path):
    """(the registry's [[parameter]] rows, None); (None, the fault) where it does not parse or has
    no list of rows; (None, None) where there is no file."""
    if not os.path.exists(path):
        return None, None
    try:
        with open(path, 'rb') as f:
            rows = tomllib.load(f).get('parameter', [])
    except tomllib.TOMLDecodeError as err:
        return None, f'does not parse: {err}'
    if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
        return None, 'parameter is not an array of tables'
    return rows, None


def pending_rows_path(package):
    """krust's pending registry rows: $KORE_IN_K_PENDING_ROWS, else
    crates/k-rust-backend/registry-pending-rows.json at the root of the checkout that holds the package."""
    return os.environ.get(PENDING_ROWS_ENV) or os.path.join(repository_of(package), PENDING_ROWS)


def load_pending_rows(path):
    """(the pending rows' names, None); (None, the fault) where the file does not decode, is not an
    array of objects each with a text name and point, or names one row twice; (None, None) where
    there is no file."""
    if not os.path.exists(path):
        return None, None
    try:
        with open(path, 'rb') as f:
            rows = json.load(f)
    except ValueError as err:
        return None, f'does not decode: {err}'
    if not isinstance(rows, list):
        return None, 'is not an array of pending rows'
    names = []
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or not is_text(row.get('name')) or not is_text(row.get('point')):
            return None, f'row {i} is not an object with a text name and point'
        if row['name'] in names:
            return None, f'row {i} names {row["name"]} a second time'
        names.append(row['name'])
    return names, None


def pending_parameters(entry, rows, pending):
    """The parameters of the entry's default tables that wait on a pending registry row: no row of
    the entry pairs with the table (at [default], a row of no point; at [[default]], the row of the
    table's point), no registry row has the parameter's name, and `pending` (krust's PENDING_ROWS)
    lists it. A name that is a registry row is compared with that row as usual, pending or not."""
    if not pending or rows is None:
        return []
    own = f'kk:{entry.get("id")}'
    keys = {r.get(POINT) if is_text(r.get(POINT)) else None for r in rows if r.get('entry') == own}
    names = {r.get('name') for r in rows if is_text(r.get('name'))}
    several = isinstance(entry.get('default'), list)
    out = []
    for default in defaults_of(entry):
        key = default.get(POINT) if several else None
        parameter = default.get('parameter')
        if several and not is_text(key):
            continue
        if key not in keys and is_text(parameter) and parameter in pending and parameter not in names:
            out.append(parameter)
    return out


def open_point_text(row, key):
    """A registry row's text field, None where absent or empty (an undecided row may write default = "")."""
    value = row.get(key)
    return value if is_text(value) else None


def registry_faults(rows, index):
    """The faults of the registry's rows as the catalogue reads them: a name of the parameter's form,
    an entry of the catalogue, one row per name, one row per entry or, at an entry of several
    points, one row per point, each row of that entry carrying its point (SCHEMA.md 2.4, "Several
    points"), a status, and a decided row with exactly one of default and policy (picks with a
    policy only), an undecided one with neither. Whether a default or a pick is one of the entry's
    [[reading]] names is checked at the entry, whose [default] (or [[default]] table of the row's
    point) must agree with the row and name its own readings."""
    out = []
    names, entries = {}, {}
    for i, row in enumerate(rows):
        name, entry = row.get('name'), row.get('entry')
        where = f'parameter[{i}] ({name})' if is_text(name) else f'parameter[{i}]'
        if not is_descriptive(name):
            out.append(f'{where}: name is not a descriptive name')
        else:
            names.setdefault(name, []).append(i)
        if POINT in row and not is_descriptive(row[POINT]):
            out.append(f'{where}: {POINT} is not a descriptive name')
        if not is_text(entry) or not entry.startswith('kk:') or entry[3:] not in index:
            out.append(f'{where}: entry {entry!r} names no entry of the catalogue by its full id')
        else:
            entries.setdefault(entry, []).append(i)
        status = row.get('status')
        has_default, has_policy = open_point_text(row, 'default'), open_point_text(row, 'policy')
        if status not in OPEN_POINT_STATUSES:
            out.append(f'{where}: status is not one of {", ".join(OPEN_POINT_STATUSES)}')
        elif status == 'decided' and (has_default is None) == (has_policy is None):
            out.append(f'{where}: a decided parameter has exactly one of default and policy')
        elif status == 'undecided' and (has_default or has_policy or 'picks' in row):
            out.append(f'{where}: an undecided parameter has no default, policy or picks')
        if has_policy is not None and not is_texts(row.get('picks')):
            out.append(f'{where}: a policy needs picks, a list of readings')
        if has_policy is None and 'picks' in row:
            out.append(f'{where}: picks stands with policy only')
    for name, at in sorted(names.items()):
        if len(at) > 1:
            out.append(f'parameters {", ".join(map(str, at))} have one name, {name}')
    for entry, at in sorted(entries.items()):
        if len(at) < 2:
            continue
        points = [rows[i].get(POINT) for i in at]
        if not all(is_text(p) for p in points):
            out.append(f'parameters {", ".join(map(str, at))} name one entry, {entry}, and not each '
                       f'with a {POINT} of its own: an entry of several points has one row per point')
            continue
        for point in sorted(set(points)):
            same = [i for i in at if rows[i].get(POINT) == point]
            if len(same) > 1:
                out.append(f'parameters {", ".join(map(str, same))} name one point, {point}, of {entry}')
    return out


def open_point_faults(entry, rows, pending=None):
    """The disagreements of the entry's default with KCore's registry rows (SCHEMA.md, section
    2.4). A [default] is paired with the one row whose entry is this one, and neither has a point;
    a [[default]] table is paired with the row of this entry whose point is the table's. A row
    paired so gives the parameter's name, its point, its default (the reading) or its policy and
    picks; only a decided row gives a default, and every decided row of this entry is paired with
    a table of the entry, a departure row as any other. A table that no row pairs with is no fault where its
    parameter waits on a pending row (pending_parameters; `pending` is krust's PENDING_ROWS names,
    None where not read)."""
    own = f'kk:{entry.get("id")}'
    mine = [r for r in rows if r.get('entry') == own]
    value = entry.get('default')
    several = isinstance(value, list)
    tables = defaults_of(entry)
    # the pairing key: the point at [[default]], none at [default] (registry_faults has checked that
    # no two rows of one entry share a key)
    rows_by = {}
    for r in mine:
        rows_by.setdefault(r.get(POINT) if is_text(r.get(POINT)) else None, []).append(r)
    for key, at in rows_by.items():
        if len(at) > 1:
            return [f'{len(at)} registry parameters name this entry'
                    + (f' at point {key}' if key is not None else ' with no point')]

    def of(key):
        return f' of point {key}' if key is not None else ''

    def form(key):
        return f'[[default]] table of point {key}' if key is not None else '[default]'

    out = []
    waiting = set(pending_parameters(entry, rows, pending))
    names = {r.get('name') for r in rows if is_text(r.get('name'))}
    keys_of_tables = []
    for i, default in enumerate(tables):
        key = default.get(POINT) if several else None
        keys_of_tables.append(key)
        where = f'default[{i}]' if several else 'default'
        row = (rows_by.get(key) or [None])[0]
        if row is None:
            parameter = default.get('parameter')
            if is_text(parameter) and parameter in waiting:
                continue
            out.append(f'{form(key)} stands where no registry parameter names this entry'
                       + (f' with {POINT} = {key!r}' if several else ' without a point')
                       + (f'; its parameter {parameter!r} is not in the registry and not pending '
                          f'({PENDING_SOURCE})' if pending is not None and parameter not in names else ''))
            continue
        if row.get('status') != 'decided':
            out.append(f'{form(key)} stands where the registry\'s parameter {row.get("name")} is undecided')
            continue
        for k, theirs in (('parameter', 'name'), ('reading', 'default'), ('policy', 'policy')):
            if default.get(k) != open_point_text(row, theirs):
                out.append(f'{where}.{k} is {default.get(k)!r} where the registry\'s {theirs} is '
                           f'{open_point_text(row, theirs)!r}')
        picks, their_picks = default.get('picks'), row.get('picks')
        if as_set(picks) != as_set(their_picks):
            out.append(f'{where}.picks is {picks!r} where the registry\'s picks is {their_picks!r}')
    for key, at in sorted(rows_by.items(), key=lambda kv: (kv[0] is not None, kv[0] or '')):
        row = at[0]
        if row.get('status') != 'decided' or key in keys_of_tables:
            continue
        if not tables:
            out.append(f'the registry decides parameter {row.get("name")}{of(key)} of this entry, '
                       'which has no default')
        elif several and key is None:
            out.append(f'the registry decides parameter {row.get("name")} of this entry with no {POINT}, '
                       'where the entry\'s default is [[default]], one table per point')
        elif not several:
            out.append(f'the registry decides parameter {row.get("name")}{of(key)} of this entry, '
                       'whose default is [default], of an entry of one point: an entry of several '
                       'points writes [[default]], one table per point')
        else:
            out.append(f'the registry decides parameter {row.get("name")}{of(key)} of this entry, '
                       f'which has no [[default]] table of that point')
    # each point a reading names is declared: by a [[default]] table, or by a registry row of the
    # entry, decided or not (SCHEMA.md 2.4, "Several points")
    declared = {k for k in keys_of_tables if k is not None} | {k for k in rows_by if k is not None}
    readings = entry.get('reading')
    for i, r in enumerate(readings if isinstance(readings, list) else []):
        if not isinstance(r, dict) or not is_texts(r.get(POINTS)):
            continue
        for p in r[POINTS]:
            if p not in declared:
                out.append(f'reading[{i}].{POINTS} names {p!r}, the point of no [[default]] table and '
                           'of no registry row of this entry')
    return out


def default_end_registry_faults(entry, rows, pending=None):
    """The disagreements of [ruling.kore.default_end]'s readings with KCore's registry rows: each
    parameter is a decided row's name, and its reading the row's default, a pick of its policy, or
    that policy's own name (k-rust-a8, 2026-11-30: the registry decided the policy, not one pick,
    so the end under it is the decided default's, whichever pick each instance takes; at its own
    row only). A parameter that no registry row names and that `pending` (krust's PENDING_ROWS
    names, None where not read) lists waits on its row: which [default] it restates is checked at
    the entry."""
    kore = (entry.get('ruling') or {}).get('kore')
    value = kore.get('default_end') if isinstance(kore, dict) else None
    tables = [('default_end', value)]
    # each [reading.kore.default_end] too (SCHEMA.md 2.3, "The default-mode end under a reading")
    own_readings = entry.get('reading')
    for r in own_readings if isinstance(own_readings, list) else []:
        rkore = r.get('kore') if isinstance(r, dict) else None
        if isinstance(rkore, dict) and 'default_end' in rkore:
            tables.append((f'reading {r.get("name")}.kore.default_end', rkore['default_end']))
    named = {r.get('name'): r for r in rows}
    out = []
    for where, value in tables:
        readings = value.get(READINGS) if isinstance(value, dict) else None
        if isinstance(readings, dict):
            out += registry_readings_faults(readings, named, pending, where)
    return out


def registry_readings_faults(readings, named, pending, where):
    """The disagreements of one default-mode end's `readings` table, at `where`, with the registry
    rows `named` by name (default_end_registry_faults)."""
    out = []
    for parameter, reading in sorted(readings.items()):
        row = named.get(parameter)
        if row is None and pending and parameter in pending:
            continue
        if row is None or row.get('status') != 'decided':
            out.append(f'{where}.{READINGS}: the registry decides no parameter {parameter}'
                       + (f', which is not in the registry and not pending ({PENDING_SOURCE})'
                          if row is None and pending is not None else ''))
            continue
        theirs = open_point_text(row, 'default')
        allowed = [theirs] if theirs is not None else (row.get('picks') if is_texts(row.get('picks')) else [])
        policy = open_point_text(row, 'policy') if theirs is None and allowed else None
        if reading not in allowed and reading != policy:
            out.append(f'{where}.{READINGS}: {parameter} = {reading!r}, where the registry\'s '
                       + (f'default is {theirs!r}' if theirs is not None else f'picks are {allowed!r}')
                       + (f' and its policy {policy!r}' if policy is not None else ''))
    return out


def registry_paired(entry, rows):
    """Whether a registry row names the entry: its `entry` is kk:<id>, decided or not (the pairing
    of [default])."""
    own = f'kk:{entry.get("id")}'
    return any(r.get('entry') == own for r in rows)


def registry_reading_faults(entry, rows):
    """The registry's names that are no reading of the entry (READNAME, a8, 2026-11-30): every
    registry row whose entry is kk:<id>, of any kind and status, gives as its default, and as each
    of its picks, one of the entry's [[reading]] names, an alias's included. A default names a
    meaning the entry writes down, or kore.k would implement one nobody wrote; a departure row
    (kind = "depart") is no exception, rest included, which the entry defines as a reading as it
    defines any other (t13-fn-no-equation's rest). The entry's own [default] is default_faults'.
    A settled entry has no reading, so no row's name is one of its readings. At an entry of several
    points a row of a point names a reading of that point (readings_of_point; an alias stands at an
    entry of one point only, alias_faults), as a [[default]] table does (points_faults)."""
    own = f'kk:{entry.get("id")}'
    readings = entry.get('reading')
    names = {r.get('name') for r in (readings if isinstance(readings, list) else [])
             if isinstance(r, dict) and is_text(r.get('name'))}
    several = several_points(entry)
    out = []
    for row in rows:
        if not isinstance(row, dict) or row.get('entry') != own:
            continue
        point = row.get(POINT) if several and is_text(row.get(POINT)) else None
        own_names = names if point is None else set(readings_of_point(entry, point))
        given = ([('default', row['default'])] if is_text(row.get('default')) else []) \
            + ([('picks', p) for p in row['picks']] if is_texts(row.get('picks')) else [])
        for field, name in given:
            if name not in own_names:
                out.append(f'the registry\'s parameter {row.get("name")} gives {field} {name!r}, '
                           + ('no [[reading]] of this entry' if point is None else
                              f'no [[reading]] of this entry\'s point {point}'))
    return out


def readings_without_value(entry):
    """The indices of the entry's [[reading]]s that carry no value. A reading alias (same_as) is not
    one: it holds name and same_as (at a case its finals too), and its value is its target's, as its
    statement, answer and consequence are (SCHEMA.md 2.4, "A reading alias")."""
    readings = entry.get('reading')
    return [i for i, r in enumerate(readings if isinstance(readings, list) else [])
            if not isinstance(r, dict) or (VALUE not in r and not is_alias(r))]


def value_form_faults(entry, i, r):
    """The faults of the form of reading i's value (SCHEMA.md 2.4, "A reading's value"): at an entry
    of one point one of the five; at an entry of several points a table whose keys are exactly the
    reading's points, each value one of the five. A reading there whose points is absent or not a
    non-empty list is points_faults' fault, found before its value is read, so its value is not
    judged here. Which value a reading claims is judged by hand, and no rule here judges it."""
    if VALUE not in r:
        return []
    value = r[VALUE]
    where = f'reading[{i}].{VALUE}'
    if not several_points(entry):
        if isinstance(value, dict):
            return [f'{where} is a table at an entry of one point, whose value is one of '
                    f'{", ".join(READING_VALUES)}']
        if value not in READING_VALUES:
            return [f'{where} {value!r} is not one of {", ".join(READING_VALUES)}']
        return []
    points = r.get(POINTS)
    if not is_texts(points) or not points:
        return []
    if not isinstance(value, dict):
        return [f'{where} {value!r} is no table at an entry of several points, whose value is a table '
                f'keyed by the reading\'s {POINTS}']
    points = set(points)
    out = []
    missing = sorted(points - set(value))
    extra = sorted(set(value) - points)
    if missing:
        out.append(f'{where} has no key for {", ".join(missing)}, a point of the reading\'s {POINTS}')
    if extra:
        out.append(f'{where} has a key {", ".join(extra)}, which the reading\'s {POINTS} does not name')
    for p in sorted(set(value) & points):
        if value[p] not in READING_VALUES:
            out.append(f'{where}.{p} {value[p]!r} is not one of {", ".join(READING_VALUES)}')
    return out


def reading_value_faults(entry, rows):
    """The readings of an entry a registry row names that carry no value (SCHEMA.md 2.4, "A
    reading's value"); since every such entry carries them (k-rust-a8, 2026-11-28) an entry none of
    whose readings has one is no longer pending but a fault at each. Whether the value is the
    reading's claim is the entry's, judged by hand; its form is schema_faults'."""
    if rows is None or not registry_paired(entry, rows):
        return []
    return [f'reading[{i}] has no {VALUE}, which every reading of an entry the registry names carries '
            f'({", ".join(READING_VALUES)})' for i in readings_without_value(entry)]


def as_set(picks):
    """A list of picks in an order of its own, the order of picks meaning nothing; else as given."""
    return sorted(picks) if is_texts(picks) else picks


def parameters_of(package):
    """The ids of the entries whose [default], or a table of whose [[default]], names each parameter."""
    out = {}
    for d in entries_of(package):
        entry, _ = load(d)
        for default in defaults_of(entry or {}):
            if is_text(default.get('parameter')):
                out.setdefault(default['parameter'], []).append(os.path.basename(d))
    return out


def hand_written_kore(entry):
    """Whether the entry is a text entry whose text is one hand-written KORE file, not kompiled."""
    text = entry.get('text') if isinstance(entry.get('text'), dict) else {}
    files = text.get('files')
    return (entry.get('kind') == 'text' and text.get('kompile') == 'not-run' and is_texts(files)
            and len(files) == 1 and files[0].endswith('.kore'))


def open_ids_of(kore):
    """The ids an open [ruling.kore].end names, as a set; empty where [ruling.kore] has no end, an
    end of another key, or an open end that is no id or list of ids."""
    end = kore.get('end') if isinstance(kore, dict) else None
    if not isinstance(end, dict) or set(end) != {'open'}:
        return set()
    ids = [end['open']] if is_text(end['open']) else end['open']
    return set(ids) if is_texts(ids) else set()


def kore_open_ids(kore):
    """The ids [ruling.kore].open names, as a set; empty where there is none or it is no list of ids."""
    ids = kore.get('open') if isinstance(kore, dict) else None
    return set(ids) if is_texts(ids) else set()


def kore_open_faults(entry, index):
    """The faults of [ruling.kore].open (SCHEMA.md, section 2.3, "The open set of a text with no
    end"), of its form only: it stands at a text entry with no [ruling.kore].end, and is a non-empty
    list of full ids, each once, each of an unsettled entry that is this entry or one of rests_on,
    and each named in [ruling.kore].statement or [ruling].reason. That the readings of each id part
    what the written sentences state, and that no other entry's do, is the reason's claim, which
    this script does not test."""
    ruling = entry['ruling']
    kore = ruling['kore']
    value, where = kore['open'], 'ruling.kore.open'
    out = []
    if entry.get('kind') != 'text':
        out.append(f'{where} stands at a text entry only')
    if 'end' in kore:
        out.append(f'{where} stands at a text with no ruling.kore.end; beside an end, the end states the open set')
    if not is_texts(value) or not value or len(set(value)) != len(value):
        return out + [f'{where} is a non-empty list of ids, each once']
    rests = entry.get('rests_on', [])
    rests = rests if is_texts(rests) else []
    own = f'kk:{entry.get("id")}'
    prose = ' '.join(t for t in (kore.get('statement'), ruling.get('reason')) if is_text(t))
    for one in value:
        if not one.startswith('kk:') or one[3:] not in index:
            out.append(f'{where}: {one!r} names no entry by its full id')
            continue
        if index[one[3:]] != 'unsettled':
            out.append(f'{where}: {one} is settled and has no open point')
        if one != own and one not in rests:
            out.append(f'{where}: {one} is neither this entry nor one of rests_on')
        if not re.search(re.escape(one) + r'(?![a-z0-9-])', prose):
            out.append(f'{where}: {one} is named neither in ruling.kore.statement nor in ruling.reason')
    return out


def refuses_itself(ruling):
    """Whether a refused end may name the entry itself: the entry's form is invalid (the text is no
    valid definition), or it is means and carries refuses = true (a request a valid text cannot
    answer). Read from the two fields alone, never from prose (SCHEMA.md 2.3, the refused row)."""
    form = ruling.get('form')
    return form == 'invalid' or (form == 'means' and ruling.get(REFUSES) is True)


def refuses_faults(entry):
    """The faults of [ruling].refuses: where present it is the boolean true, at a settled text entry
    of form means (SCHEMA.md 2.1 and 3)."""
    ruling = entry['ruling']
    if REFUSES not in ruling:
        return []
    out = []
    if ruling[REFUSES] is not True:
        out.append(f'ruling.{REFUSES} is true where it stands, and is otherwise left out')
    if entry.get('kind') != 'text' or ruling.get('status') != 'settled' or ruling.get('form') != 'means':
        out.append(f'ruling.{REFUSES} stands at a settled text entry of form means only')
    return out


def end_faults(entry, directory, index):
    """The faults of [ruling.kore].end (SCHEMA.md, section 2.3): its one key, the entry an open or
    refused end names, and the start beside a text. A pattern of finals is checked to be a string
    and is not parsed."""
    return end_form_faults(entry, directory, index, entry['ruling']['kore']['end'], 'ruling.kore.end')


def nomodel_id_faults(value, where, index, taken, alias_nomodel, own, rests):
    """The faults of one id of a nomodel end (end_form_faults; NOMODELSET: each id of the set)."""
    out = []
    m = ALIAS_FORM.match(value) if is_text(value) else None
    if m is not None:
        # a taken reading's no model (k-rust-a8, 2026-11-30): under a reading under which the
        # text has no model, the end names that reading's id, kk:<id>[/<point>]#<reading>; only
        # an end under that reading names it (`taken`: at a case alias's end its target, at a
        # reading's end the reading's own ids), never a strict or a default-mode end
        if m.group(1) not in index:
            out.append(f'{where}.nomodel: {value} names no entry by its full id')
        elif not taken or value not in taken:
            out.append(f'{where}.nomodel: {value} is a reading id, and the end is not under that '
                       'reading' + (f' (it is under {", ".join(sorted(taken))})' if taken else
                                    ': a strict or default-mode end names an entry'))
    elif not is_text(value) or not value.startswith('kk:') or value[3:] not in index:
        out.append(f'{where}.nomodel: {value!r} names no entry by its full id')
    elif alias_nomodel is not None:
        # a case alias's end (k-rust-a8, 2026-11-29): a nomodel end names the entry whose ruling
        # yields the no model, here the alias's target entry, under whose reading the case's
        # text has none; settled or not, and no other id, the case's own included
        if value != alias_nomodel:
            out.append(f'{where}.nomodel: {value} is not the alias\'s target entry, {alias_nomodel}, '
                       'the one id a case alias\'s nomodel names')
    elif index[value[3:]] != 'settled':
        out.append(f'{where}.nomodel: {value} is not settled')
    elif value != own and value not in rests:
        out.append(f'{where}.nomodel: {value} is neither this entry nor one of rests_on')
    return out


def end_form_faults(entry, directory, index, end, where, open_at=None, refuse_at=None,
                    open_rule='an id of ruling.kore.end whose entry decides no default',
                    alias_nomodel=None, taken=None):
    """The faults of one end table at `where`, of the forms of [ruling.kore].end. `open_at` is None for
    the strict end. For the default-mode end it is the set of ids an open default end may name: the
    strict end's ids whose entry decides no default; and there finals and nomodel are answers under
    the end's readings, so they stand at an unsettled entry too. At the strict end they stand at an
    unsettled entry whose [ruling.kore].rests_on, or rests_on where that is absent, names no
    unsettled entry.
    `refuse_at` is None for the strict end. For the default-mode end it is the set of unsettled ids a
    refused default end may name besides a settled entry (SCHEMA.md 2.3, the refused row's last case,
    k-rust-a8's ruling, KDRULESITE: a decided default that leaves the request with no end the same in
    every model): the strict end's ids whose entry decides a default, the complement of `open_at`
    there. Such an id's point parts the strict end (its open set names it), and the end is read
    under its default (default_end_faults requires its parameter in `readings`, and
    default_end_registry_faults requires that parameter to be a decided registry row, or one
    pending), so
    under the default its point is met and the run is answered under the registry's reading. That
    this default is one whose interpretations give different ends here (unstated's classes, not
    priority-smaller's one number) is the statement's claim: no TOML field marks a reading that fixes
    no single value, so it is not tested here. Naming that id is no self-refusal of an invalid or
    refusing text, so the self-naming rule does not reach it. A reading's end passes no `refuse_at`
    (its reading fixes its point; `open_rule` names what its open set may name).
    `alias_nomodel` is the alias's target entry's full id at a case alias's end only
    (reading_end_faults): its nomodel names that entry, the one whose ruling yields the no model,
    settled or not, and no other, the case's own included (k-rust-a8, 2026-11-29); every other end
    keeps the settled
    rule.
    `taken` is the set of reading ids the end is under, at a reading's end only (reading_end_faults:
    a case alias's target, a reading's own ids): its nomodel may name one of them, the reading under
    which the text has no model (k-rust-a8, 2026-11-30); an existing reading, since each is the
    alias's target (alias_faults checks it is a reading id of the catalogue) or one of
    reading_ids. A nomodel naming a reading id elsewhere is a fault."""
    ruling = entry['ruling']
    if not isinstance(end, dict) or len(end) != 1 or next(iter(end)) not in END_KEYS:
        return [f'{where} has exactly one of {", ".join(END_KEYS)}']
    (key, value), = end.items()
    out = []
    status = ruling.get('status') if open_at is None else 'settled'
    rests = entry.get('rests_on', [])
    rests = rests if is_texts(rests) else []
    own = f'kk:{entry.get("id")}'
    if key in ('finals', 'nomodel', 'undetermined') and status != 'settled':
        # an answer at an unsettled entry is settled at the KORE level: its one key names no open
        # id, and its derivation uses no reading of an unsettled entry (SCHEMA.md 2.2, 2.3 "Which
        # end"); that no pair of readings parts it is the reason's claim, not tested here. The
        # entries the KORE derivation uses are [ruling.kore].rests_on where stated, else rests_on
        kore_rests = ruling['kore'].get('rests_on') if isinstance(ruling.get('kore'), dict) else None
        used, field = (kore_rests, 'ruling.kore.rests_on') if is_texts(kore_rests) else (rests, 'rests_on')
        for r in used:
            if r.startswith('kk:') and index.get(r[3:]) == 'unsettled':
                out.append(f'{where}.{key} at an unsettled entry is settled at the KORE level, so its '
                           f'{field} names no unsettled entry, and it names {r}')
    if key == 'finals':
        if not isinstance(value, list) or not all(is_text(p) for p in value):
            out.append(f'{where}.finals is not a list of patterns, each a string')
    elif key == 'open':
        # one id, or the set of the ids whose readings part the ends (a list, each once)
        ids = [value] if is_text(value) else value
        if not is_texts(ids) or not ids or len(set(ids)) != len(ids):
            out.append(f'{where}.open is an id, or a non-empty list of ids, each once')
            ids = []
        for one in ids:
            if not one.startswith('kk:') or one[3:] not in index:
                out.append(f'{where}.open: {one!r} names no entry by its full id')
            elif index[one[3:]] != 'unsettled':
                out.append(f'{where}.open: {one} is settled and has no open point')
            elif open_at is not None and one not in open_at:
                out.append(f'{where}.open: {one} is not {open_rule}')
            elif one != own and one not in rests:
                out.append(f'{where}.open: {one} is neither this entry nor one of rests_on')
    elif key == 'nomodel':
        # NOMODELSET (k-rust-a8's ruling of 2026-12-01): a non-empty array of distinct ids, a set,
        # one id included; each id is checked as below. The plain string, the earlier spelling, is
        # a fault
        ids = value
        if not is_texts(ids) or not ids or len(set(ids)) != len(ids):
            out.append(f'{where}.nomodel is a non-empty array of ids, each once')
            ids = []
        for value in ids:
            out.extend(nomodel_id_faults(value, where, index, taken, alias_nomodel, own, rests))
    elif key == 'refused':
        if not is_text(value) or not value.startswith('kk:') or value[3:] not in index:
            out.append(f'{where}.{key}: {value!r} names no entry by its full id')
        elif refuse_at is not None and value in refuse_at and index[value[3:]] == 'unsettled':
            pass  # the default-mode case: an id of the open end whose entry decides a default
        elif index[value[3:]] != 'settled':
            out.append(f'{where}.refused: {value} is not settled'
                       + ('' if refuse_at is None else
                          ', nor an id of ruling.kore.end whose entry decides a default'))
        elif value == own and not refuses_itself(ruling):
            out.append(f'{where}.refused names this entry, whose form is not invalid, '
                       f'nor means with {REFUSES} = true')
    elif key == 'unwritable':
        # a table of exactly sort (a KORE sort, kept as a string, not read here) and entry, the full
        # id of the entry stating the value, alone or with a part " (N)" (SCHEMA.md 2.3)
        if not isinstance(value, dict) or set(value) != {'sort', 'entry'} \
                or not is_text(value.get('sort')) or not is_text(value.get('entry')):
            out.append(f'{where}.unwritable is a table of exactly sort and entry, each a string')
        else:
            named = value['entry'].split(' (', 1)[0]
            if not named.startswith('kk:') or named[3:] not in index:
                out.append(f'{where}.unwritable.entry: {value["entry"]!r} names no entry by its full id')
    elif key == 'undetermined':
        # the text's models disagree on the finals under every reading in play, so the text
        # determines no finals list (k-rust-a8's ruling, 2026-11-30): a table of the one key entry,
        # the entry that rules no other form holds, kk:t423-unstated-fact-conditional-end (7)
        if not isinstance(value, dict) or set(value) != {'entry'} or not is_text(value['entry']):
            out.append(f'{where}.undetermined is a table of the one key entry, a string')
        elif value['entry'] != UNDETERMINED_ENTRY:
            out.append(f'{where}.undetermined.entry is {value["entry"]!r}, not {UNDETERMINED_ENTRY}')
    elif not is_text(value) or value.startswith('kk:'):
        out.append(f'{where}.unsupported is not the name of a ticket')
    if ruling.get('form') == 'invalid' and key != 'refused':
        out.append('the end of a text of form invalid is refused')
    if ruling.get(REFUSES) is True and key != 'refused':
        out.append(f'the end of an entry with {REFUSES} = true is refused')
    if entry.get('kind') == 'text':
        if not hand_written_kore(entry):
            out.append('an end at a text entry is of a hand-written KORE text only')
        elif key in ('finals', 'open', 'nomodel', 'undetermined') and not os.path.isfile(os.path.join(directory, START)):
            out.append(f'an end of {key} needs its start, {START}, in the entry')
    return out


def defaults_of_id(entry, directory, index, eid):
    """The default tables of the entry kk:<eid> (this entry's own, or read from the package): its
    [default], or the tables of its [[default]], each with a parameter; empty where it has none."""
    if eid == f'kk:{entry.get("id")}':
        other = entry
    elif not eid.startswith('kk:') or eid[3:] not in index:
        return []
    else:
        kind = 'case' if eid[3:].startswith('c') else 'text'
        other, _ = load(os.path.join(os.path.dirname(os.path.dirname(directory)), KIND_DIR[kind], eid[3:]))
    return [d for d in defaults_of(other or {}) if is_text(d.get('parameter'))]


def default_end_faults(entry, directory, index):
    """The faults of [ruling.kore.default_end] (SCHEMA.md, section 2.3, "The default-mode end"): it
    stands beside an open end only; its readings name, by parameter, the [default] of an entry the
    open end names or the entry rests on (or of a table of its [[default]]), each with that
    default's reading (or a pick of its policy, or the policy's own name: k-rust-a8, 2026-11-30,
    the end under the decided default, whichever pick each instance takes), and every id of the
    open end whose entry has a
    default (at an entry of several points, at least one of its parameters: which of its points
    the run meets is the statement's claim); its one end key has the forms of ruling.kore.end,
    where refused may also name an id of the open end whose entry has a default (end_form_faults,
    `refuse_at`). That each default is the registry's is checked at its own entry."""
    kore = entry['ruling']['kore']
    value, where = kore['default_end'], 'ruling.kore.default_end'
    if not isinstance(value, dict):
        return [f'{where} is not a table']
    strict = open_ids_of(kore)
    if not strict:
        return [f'{where} stands beside an open ruling.kore.end only: where the end is exact, '
                'the default-mode end is that end and is not repeated']
    return default_end_table_faults(entry, directory, index, value, where, strict, 'ruling.kore.end',
                                    own_admitted=True)


def default_end_table_faults(entry, directory, index, value, where, strict, strict_where, own_admitted):
    """The faults of one default-mode end table `value` at `where` beside the open end at
    `strict_where`, whose ids are `strict`: the entry level's (default_end_faults, `own_admitted`, the
    entry's own default admitted) and a reading's (reading_default_end_faults: the reading fixes the
    entry's own point, so the entry's own default is no parameter there)."""
    rests = entry.get('rests_on', [])
    rests = set(rests) if is_texts(rests) else set()
    own = f'kk:{entry.get("id")}'
    # parameter -> (the entry, its [default]), over the entries the end may be read under
    defaults = {}
    for one in sorted((strict | rests | ({own} if own_admitted else set())) - (set() if own_admitted else {own})):
        for default in defaults_of_id(entry, directory, index, one):
            defaults[default['parameter']] = (one, default)
    out = []
    readings = value.get(READINGS)
    if not isinstance(readings, dict) or not readings or not all(is_text(r) for r in readings.values()):
        out.append(f'{where}.{READINGS} is a non-empty table of parameter = reading')
        readings = {}
    mine = set() if own_admitted else {d['parameter'] for d in defaults_of_id(entry, directory, index, own)}
    for parameter, reading in sorted(readings.items()):
        if parameter in mine:
            out.append(f'{where}.{READINGS}: {parameter} is the entry\'s own default, whose point the '
                       'reading fixes')
            continue
        if parameter not in defaults:
            out.append(f'{where}.{READINGS}: {parameter} is the [default] parameter of no entry the end '
                       'names or the entry rests on')
            continue
        one, default = defaults[parameter]
        allowed = [default['reading']] if 'reading' in default else default.get('picks') or []
        # at a policy, its own name too (k-rust-a8, 2026-11-30): the end under the decided default
        policy = default.get('policy') if 'reading' not in default and is_text(default.get('policy')) else None
        if reading not in allowed and reading != policy:
            out.append(f'{where}.{READINGS}: {parameter} = {reading!r}, where the default of {one} is '
                       + (repr(allowed[0]) if 'reading' in default else f'a pick of {allowed!r}')
                       + (f' or its policy {policy!r}' if policy is not None else ''))
    read = {defaults[p][0] for p in readings if p in defaults}
    with_default = {one for one, _ in defaults.values()}
    for one in sorted((strict & with_default) - read):
        out.append(f'{where}.{READINGS} names no reading for {one}, which {strict_where} names and '
                   'whose [default] decides one')
    end = {k: v for k, v in value.items() if k != READINGS}
    return out + end_form_faults(entry, directory, index, end, where, open_at=strict - with_default,
                                 refuse_at=strict & with_default,
                                 open_rule=f'an id of {strict_where} whose entry decides no default')


def reading_default_end_faults(entry, directory, index, value, where, reading_end):
    """The faults of a [reading.kore.default_end] (SCHEMA.md, section 2.3, "The default-mode end under
    a reading"): the entry-level rule one level down. It stands beside an open [reading.kore.end]
    only, `reading_end`, and has the form and the constraints of [ruling.kore.default_end] read
    against that end's ids (default_end_table_faults), the entry's own default no parameter of it,
    since the reading fixes that point. Which end it is, is the entry's claim: expect.ts compares it
    with the entry's default_end (DEFAULT_END_RESTATES), never here."""
    if not isinstance(value, dict):
        return [f'{where} is not a table']
    ids = open_ids_of({'end': reading_end})
    if not ids:
        return [f'{where} stands beside an open [reading.kore.end] only: where the reading\'s end is '
                'exact, it is the end in default mode as well, and is not repeated']
    return default_end_table_faults(entry, directory, index, value, where, ids,
                                    where.rsplit('.', 1)[0] + '.end', own_admitted=False)


def restated_readings(entry):
    """The names of the readings whose [reading.kore.end] [ruling.kore.default_end] restates, as
    native/tools/expect.ts's DEFAULT_END_RESTATES reads it: where the entry has its own [default]
    (or [[default]]) and
    default_end is under exactly one parameter, one of that default's, the reading readings names
    there; else none (no default, no default_end, a restatement under several readings, where the
    comparand is no reading's [reading.kore.end]: expect.ts compares it with the reading's
    [reading.kore.default_end] where that reading carries one (DEFAULT_END_UNDER_A_READING), and
    carrying none is no fault here, or one under a policy's own name, k-rust-a8, 2026-11-30: the
    end under the policy is the decided default's, which no one pick's end restates where its
    instances pick differently)."""
    kore = entry.get('ruling', {}).get('kore') if isinstance(entry.get('ruling'), dict) else None
    value = kore.get('default_end') if isinstance(kore, dict) else None
    readings = value.get(READINGS) if isinstance(value, dict) else None
    own = {d.get('parameter'): d for d in defaults_of(entry) if is_text(d.get('parameter'))}
    if not isinstance(readings, dict) or len(readings) != 1:
        return []
    (parameter, reading), = readings.items()
    if parameter not in own or not is_text(reading):
        return []
    default = own[parameter]
    if 'reading' not in default and reading == default.get('policy'):
        return []
    return [reading]


def reading_end_faults(entry, directory, index):
    """The faults of each [[reading]]'s kore, [reading.kore.end] (SCHEMA.md, section 2.3, "The end
    under a reading"): a table holding end alone, beside an open [ruling.kore].end that names the
    entry, its one end key of the forms of ruling.kore.end, answered under the reading (so finals
    and nomodel stand at an unsettled entry), an open naming only the strict end's other ids. A case
    alias's end is nomodel naming its target entry, or its target's reading id, beside a strict end
    open on that entry (alias_nomodel; k-rust-a8, 2026-11-29, 2026-11-30); a reading's own end may
    name the reading's own id in nomodel (taken). Beside an open reading end, kore may also hold
    default_end (reading_default_end_faults; SCHEMA.md 2.3, "The default-mode end under a reading",
    k-rust-a8, 2026-11-30); carrying none is no fault. And
    the reading default_end restates (restated_readings) carries one: without it expect.ts's
    DEFAULT_END_RESTATES leaves the restatement unchecked. Which end it is, is the entry's claim,
    compared with default_end by meaning in expect.ts, never here."""
    readings = entry.get('reading', [])
    readings = [r for r in readings if isinstance(r, dict)] if isinstance(readings, list) else []
    ruling = entry.get('ruling') if isinstance(entry.get('ruling'), dict) else {}
    kore = ruling.get('kore') if isinstance(ruling.get('kore'), dict) else {}
    strict = open_ids_of(kore)
    own = f'kk:{entry.get("id")}'
    out = []
    for i, r in enumerate(readings):
        if 'kore' not in r:
            continue
        where = f'reading[{i}].kore'
        value = r['kore']
        if is_alias(r):
            # a case alias's end (k-rust-a8, 2026-11-29): nomodel alone (its form is alias_faults'),
            # the end of the case under its target's reading, which fixes the target entry's point,
            # so the strict end is open on that entry; its id is that entry's (alias_nomodel), or
            # the target's reading id, the reading the alias takes (taken; k-rust-a8, 2026-11-30)
            m = ALIAS_FORM.match(r[SAME_AS]) if isinstance(r[SAME_AS], str) else None
            if entry.get('kind') != 'case' or not alias_nomodel_end(r) or m is None:
                continue
            target = f'kk:{m.group(1)}'
            if target not in strict:
                out.append(f'{where}.end stands beside an open ruling.kore.end that names the alias\'s '
                           f'target entry, {target}, whose point the alias fixes')
                continue
            out += end_form_faults(entry, directory, index, value['end'], f'{where}.end',
                                   open_at=strict - {target}, alias_nomodel=target,
                                   taken={r[SAME_AS]})
            continue
        if not isinstance(value, dict) or set(value) not in (READING_KORE_KEYS, READING_KORE_DEFAULT_KEYS):
            out.append(f'{where} is a table holding end alone, or end and default_end')
            continue
        if own not in strict:
            out.append(f'{where}.end stands beside an open ruling.kore.end that names the entry only')
            continue
        mine = {h for h, _, name in reading_ids(entry) if name == r.get('name')}
        out += end_form_faults(entry, directory, index, value['end'], f'{where}.end',
                               open_at=strict - {own}, taken=mine,
                               open_rule='an id of ruling.kore.end other than the entry, whose point the reading fixes')
        if 'default_end' in value:
            out += reading_default_end_faults(entry, directory, index, value['default_end'],
                                              f'{where}.default_end', value['end'])
    by_name = {r.get('name'): r for r in readings}
    for name in restated_readings(entry):
        if name in by_name and 'kore' not in by_name[name]:
            out.append(f'reading {name}, which ruling.kore.default_end restates, has no [reading.kore.end]: '
                       'the restatement would go unchecked (SCHEMA.md 2.3, "The end under a reading")')
    return out


def default_end_absent(entry):
    """Whether the entry is decided and lacks [ruling.kore.default_end] where it could stand: it has a
    [default] (or [[default]]) and an open [ruling.kore].end, and no default_end (a8's ruling (D), 1:
    every decided entry carries the end under its registry default). The entry's structure only:
    what default_end restates, the end of the reading its default names, is compared by
    native/tools/expect.ts (DEFAULT_END_RESTATES), never here. Reported, not a fault, until the
    entries that lack it gain it (main)."""
    ruling = entry.get('ruling') if isinstance(entry, dict) else None
    kore = ruling.get('kore') if isinstance(ruling, dict) else None
    if not isinstance(kore, dict) or 'default_end' in kore:
        return False
    return bool(defaults_of(entry)) and bool(open_ids_of(kore))


def mutation_ids(package):
    path = os.path.join(package, 'MUTATIONS.toml')
    if not os.path.exists(path):
        return None
    with open(path, 'rb') as f:
        return {m.get('id') for m in tomllib.load(f).get('mutation', [])}


# --- reading coverage (MUTCHECK, MUTCHECK-2, PREMCHECK) ------------------------------------------
# Every reading id (reading_ids) is covered, and the coverage is checked from TOML alone: no KORE or
# K text is read. The sources, relative to the package: native/DEFAULTS.toml (the kore.k choice rules
# that implement a decided default, each by its registry row, its reading id and its rule labels),
# native/READINGS.toml (the hypotheses kore.k reads), native/controls/*/end.toml (the [[end]] blocks
# of a control and the hypotheses each names in `readings`), native/MUTATIONS.toml (each mutant's id
# and misunderstanding) and native/kink.lock (kink's verdict per mutant, [[run.mutation]] `status`
# and `killer`: the record MUTATIONS.toml's header names for its kills; MUTATIONS.toml carries no
# killer field, and kink-flow admits none).
#
# The rule (k-rust-a8, graph v75). A default reading (its point's [default] reading) is
# covered-by-default iff (i) a row of native/DEFAULTS.toml cites it (PREMCHECK: the row names its
# entry, parameter, point and reading id, and agrees with the registry's decided row and the entry's
# [default]) and (ii) every
# other reading of its point has mutants that take it, each of which kink.lock records killed. A
# default is never covered by a mutant of its own. Any other reading id
# is covered-by-mutant where it has mutants and every one is killed (a8, KDINTEG Q1: "any killed"
# before). A policy default (a8, graph v79) covers its picks iff a policy row cites it, every
# reading it never picks has its mutants all killed, and each pick has a control in the row
# (pick-without-control otherwise); a pick's own mutant covers nothing. A mutant takes a reading
# where its id is the reading's mutant name (mutant_name) or that name and one site (takes), or, for
# the ids PROSE_ROUTE keeps, where the restricted prose route says so (prose_route). A READINGS
# row covers nothing: it is reported for the ids a control's hypothesis block names.
# That the labels of a DEFAULTS.toml row are rules of kore.k is checked through the napi binding by
# native/tools/defaults.ts, never here: the coverage is a function of the TOML alone.
NATIVE = 'native'
# the `unsupported` of a control block whose hypotheses are refused together (native/README.md (b)):
# it states no end under them, so it expects nothing of a reading
READINGS_INADMISSIBLE = 'KK-READINGS-INADMISSIBLE'
TAKEN = '-taken'
COVERED_BY_DEFAULT = 'covered-by-default'
COVERED_BY_MUTANT = 'covered-by-mutant'
UNCOVERED = 'uncovered'
# an evidence mutant's status where it is killed (reading_coverage's evidence_mutants)
COVERED = 'covered'
# a reading of a point kore.k speaks to that no in-place edit of kore.k can express, recorded with its
# argument in native/UNMUTATED.toml (a8): neither covered nor uncovered. A point kore.k cannot speak
# to, a lexer point whose text has no KORE, is no such reading: its ids are frontend ids
# (FRONTEND_FILE), never recorded
RECORDED_NO_MUTATION = 'recorded-no-mutation'
# the frontend ids (a8, FRONTCOV; corrected 2026-11-28), outside kore.k's counts. A frontend id is
# covered-by-krs-case(<test>) only where KCore's registry decides its point and a test asserts that
# krs computes the decided reading's outcome on its control; at a text kompile rejects no index form
# records that yet, and a start-builder [[control]] row (SUBJECT, below), the record of a builder
# variant's kill, gives it at a point the start builder decides. A test that shows an input
# whose outcome under the reading is no other reading's, and asserts what krs does there, is
# distinguishing-control(<test>): it shows a distinguishing input exists and covers nothing. A
# reading that is a family (a8, FRONTCOV-4, 2026-11-28), its open choice one of its members', has
# its members as hypotheses: kk:<entry>#<reading>[<member>] (`[`, since `/` names a point). A
# reading whose behaviours are exactly a member's is that member, one hypothesis, a relation
# ([[not_distinguishable]]) that gives no status of its own: the reading is left out of the
# hypotheses and has the member's control and status. It was not-distinguishable(<test>) before, a
# class no row is given now. A family's status is its members': distinguishing-control where each
# has a control, else uncovered
COVERED_BY_KRS_CASE = 'covered-by-krs-case'
DISTINGUISHING_CONTROL = 'distinguishing-control'
# the index of the krs tests of the frontend ids, at the package's root: [[family]] rows (`reading`,
# `members`, `argument`, `test`), [[control]] rows (`reading`, `test` the test's `<path from the
# checkout's root>.rs::<name>`, `member` where the hypothesis is a family's member, and `subject`
# where its test runs another krs component than the frontend: SUBJECT), and
# [[not_distinguishable]] rows (`reading`, `family`, `member`, `test`, `argument`: the reading is the
# family's member); a Rust test beside the named tests checks the rows against the tests that
# exist, and that KCore's registry has no row for their entries
FRONTEND_FILE = 'FRONTEND-TESTS.toml'
# [[evidence]] rows (a8, 2026-11-28): an evidence mutant of a frontend point, kompile's rejection of a
# text a settled entry reads as a definition (`mutant` <tNNN>-<what>-evidence, `kompile_exit` the
# exit evidence.json records, `test`, `argument`). native/MUTATIONS.toml holds kore.k's mutants only,
# and kink mutates kore.k, which has no KORE of such a text to edit, so the mutant is recorded here;
# it is killed only where a test asserts that krs's frontend compiles the text, a form no row
# records yet, so it is uncovered
# in the order the rows are read: a family before the rows that name its members
FRONTEND_FORMS = {'family': ('reading', 'members', 'argument', 'test'),
                  'not_distinguishable': ('reading', 'family', 'member', 'test', 'argument'),
                  'control': ('reading', 'test'),
                  'evidence': ('mutant', 'kompile_exit', 'test', 'argument')}
# the keys a form's row may leave out
FRONTEND_OPTIONAL = {'control': ('member', 'subject')}
# a [[control]] row's `subject` (a8, option A, 2026-11-30): the krs component its test runs, where it
# is not krs's frontend at a text kompile rejects. `start-builder`: k-rust's start builder
# (kompile::program_start, the binding's KoreDefinition.kompiledStart), which writes a run's start, so
# kore.k's input, under the reading its registry row decides. The row's reading is an alternative of a
# point the registry decides with a default that native/DEFAULTS-EXEMPT.toml classes frontend (decided
# where the start is written, not by kore.k). The mutant that takes the row's reading (its
# --mutant-name, no mutant of native/MUTATIONS.toml) is a variant of the builder inside the test,
# whose start differs there, and the row is the record of its kill: its test, the killer, runs the
# builder on a text of the entry, pins what the builder writes under the decided reading, and so
# fails under the variant. The row's reading is then covered-by-krs-case(<test>), and its point's
# default is covered as any default is, where every other reading of its point is killed. The row is
# of its point: only that point's readings are frontend ids, kompile need not reject the entry's
# text, and its other points stay kore.k's
SUBJECT = 'subject'
START_BUILDER = 'start-builder'
SUBJECTS = (START_BUILDER,)
# the why of a frontend evidence mutant: no form records a kill
NO_KRS_KILL = 'no krs test compiles the text'
# the why of a frontend id no row names
NO_KRS_CASE = f'no krs control ({FRONTEND_FILE})'
# a default (or a policy's picks) whose alternatives are each killed or recorded-no-mutation, at least
# one recorded (a8): a status of its own, never plain covered-by-default
COVERED_WITH_RECORDED = 'covered-with-recorded'
# a reading of a point at which kore.k has no choice (native/EQUIVALENT.toml; "equivalent", below)
EQUIVALENT = 'equivalent'
# counted apart from `counts`, in the report's `equivalent` (its ids)
STATUS_CLASSES = (COVERED_BY_DEFAULT, COVERED_WITH_RECORDED, COVERED_BY_MUTANT, RECORDED_NO_MUTATION, UNCOVERED)
# the classes of a frontend id, counted on the frontend line
FRONTEND_CLASSES = (COVERED_BY_KRS_CASE, DISTINGUISHING_CONTROL, UNCOVERED)
# the covered classes of the ratchet: a distinguishing control is none
COVERED_CLASSES = (COVERED_BY_DEFAULT, COVERED_WITH_RECORDED, COVERED_BY_MUTANT, COVERED_BY_KRS_CASE)
# native/UNMUTATED.toml, a file of its own: kink-flow refuses any top-level key of MUTATIONS.toml
# but `mutation` (kink-flow's mutation.rs, MutationList::decode), so the records cannot stand there
UNMUTATED_FILE = 'UNMUTATED.toml'
UNMUTATED_KEYS = ('reading', 'argument', 'reopens_if')
FLOW_FILE = 'FLOW.toml'
DEFAULTS_FILE = 'DEFAULTS.toml'
DEFAULTS_ROW_KEYS = {'entry', 'parameter', POINT, 'reading', 'policy', 'picks', 'labels', 'controls'}
# a policy row's table of the controls that exercise each pick (a8, graph v79): pick -> control dirs
CONTROLS = 'controls'
# the reason a policy default is uncovered where a pick has no control in its row
PICK_WITHOUT_CONTROL = 'pick-without-control'
BASELINE_FILE = 'READINGS-BASELINE.toml'
PREMISES_FILE = 'PREMISES.toml'
# the family of an uncovered id whose entry carries none, and its premise families where no mutant
# at its point gives one
UNCLASSIFIED = 'unclassified'
# a node no row may name: a behind-ticket row's waits_on must be a node of the goal graph (behind_rows)
UNASSIGNED = 'UNASSIGNED'
NO_NODE = 'uncovered with no gap and no node in the baseline'
# the gaps of an uncovered reading (a8, RBSTATUS, 2026-11-30): what is missing, derived from the
# facts the coverage is computed from, never written by hand (reading_coverage gives each uncovered
# row `gap`, the list of every gap that applies to it, distinct and in the order below, so that one
# never masks another, a missing citing rule a missing mutant say (a8, RBSTATUS2); the baseline
# writer writes it in place of a hand node, one gap as a string, several as a list: gap_value):
#   no-mutant             no mutant of native/MUTATIONS.toml takes the reading (at a default or a
#                         policy pick, an alternative of its point that is neither killed nor
#                         recorded): the work is to write one;
#   kill-unrecorded       mutants take it, and native/kink.lock records no kill of one that no
#                         waiver carries: the work is the next record;
#   waived                every mutant that takes it unkilled is carried by a FLOW.toml mutation
#                         waiver, which accepts a survivor: the work is the waiver's ticket;
#   no-citing-rule        a default or policy no native/DEFAULTS.toml row cites (or whose row waits
#                         on a pending registry row): the work is the kore.k choice rule and its row;
#   pick-without-control  a policy pick no control of its row exercises: the work is a control;
#   no-krs-control        a frontend id no krs test controls (FRONTEND-TESTS.toml);
#   alias-without-target  a reading alias whose target is no reading of its own (alias_faults).
GAP = 'gap'
GAP_NO_MUTANT = 'no-mutant'
GAP_KILL_UNRECORDED = 'kill-unrecorded'
GAP_WAIVED = 'waived'
GAP_NO_CITING_RULE = 'no-citing-rule'
GAP_PICK_WITHOUT_CONTROL = PICK_WITHOUT_CONTROL
GAP_NO_KRS_CONTROL = 'no-krs-control'
GAP_ALIAS_WITHOUT_TARGET = 'alias-without-target'
GAPS = (GAP_NO_MUTANT, GAP_KILL_UNRECORDED, GAP_WAIVED, GAP_NO_CITING_RULE, GAP_PICK_WITHOUT_CONTROL,
        GAP_NO_KRS_CONTROL, GAP_ALIAS_WITHOUT_TARGET)


def gap_list(gaps, rid):
    """The distinct gaps of `gaps`, in GAPS's order; an uncovered reading always has one, so none is
    an error of reading_coverage, never a row to write."""
    found = [g for g in GAPS if g in gaps]
    if not found or set(gaps) - set(GAPS):
        raise ValueError(f'{rid}: uncovered with the gaps {gaps!r}, not one or more of {GAPS}')
    return found


def gap_value(gaps):
    """A row's gaps as the baseline holds them: one gap as its string, several as a list."""
    return gaps[0] if len(gaps) == 1 else list(gaps)


def held_gaps(value):
    """The gaps a baseline row's `gap` holds, as a list in GAPS's order, or None where it is no gap
    of GAPS and no list of two or more distinct ones in GAPS's order (the writer's form, gap_value)."""
    if is_text(value):
        return [value] if value in GAPS else None
    if (isinstance(value, list) and len(value) > 1 and all(is_text(g) and g in GAPS for g in value)
            and value == [g for g in GAPS if g in value]):
        return list(value)
    return None
# a reading kore.k never reaches, because a construct ticket answers before its point is met (a8,
# 2026-11-28): uncovered, and counted apart inside the uncovered ids by the node it waits on. Its
# baseline row carries `behind_ticket` (the ticket names) and `reason` beside status "uncovered"
# and `waits_on` (the node). It is covered only as any reading is, by a killed mutant or a covered
# default, never by a record of native/UNMUTATED.toml (a record says kore.k reaches the reading and
# cannot tell it apart, which a ticketed construct refutes).
BEHIND_TICKET = 'behind_ticket'
BEHIND_KEYS = ('status', 'waits_on', BEHIND_TICKET, 'reason')
# a reading of a point KCore decides (a registry row, or krust's pending row) where kore.k answers
# the point itself with a ticket (a8, 2026-11-28): kore.k lagging its decision, not a construct met
# before the point. Uncovered, and counted under the defaults gap, the node DEFAULTS_GAP (the decided
# rows kore.k does not yet answer by default), never as behind-ticket. Its baseline row carries
# `point_ticket` (the tickets kore.k answers at the point) and `reason` (the decided row, by name)
# beside status "uncovered" and waits_on = DEFAULTS_GAP; no row carries both ticket keys
POINT_TICKET = 'point_ticket'
POINT_KEYS = ('status', 'waits_on', POINT_TICKET, 'reason')
DEFAULTS_GAP = 'KDEFAULTS'
# a reading of a point at which kore.k has no choice (a8, 2026-11-28): no reading of the point
# changes what kore.k reads, the written KORE deciding it or the point lying outside the KORE kore.k
# reads, so no case can kill a mutant of it. Recorded with its argument in native/EQUIVALENT.toml
# (one [[equivalent]] row, keys EQUIVALENT_KEYS); neither covered nor uncovered, counted apart, as
# recorded-no-mutation is (the precedent: MUTATIONS.toml's note on priority-duplicate-is-clash, a
# clause that encodes no choice). A point is recorded whole: every reading but its default, which
# then needs no choice rule and takes the class too (`no_choice_default`). The class is EQUIVALENT
EQUIVALENT_FILE = 'EQUIVALENT.toml'
EQUIVALENT_KEYS = ('reading', 'argument')


def behind_text(b):
    """`<node>: <ticket>, ...` of a behind-ticket row."""
    return f'{b["node"]}: {", ".join(b["tickets"])}'


def behind_rows(baseline):
    """(behind, faults): the baseline's well-formed behind-ticket rows, reading id -> {'node',
    'tickets', 'reason'}, and a fault per row that carries `behind_ticket` or `reason` in another
    form: `behind_ticket` a non-empty list of distinct non-empty strings, `reason` a non-empty
    string, status "uncovered", `waits_on` a node (not UNASSIGNED), and no other key."""
    held = (baseline or {}).get('reading')
    behind, faults = {}, []
    if not isinstance(held, dict):
        return behind, faults
    for hid, v in sorted(held.items()):
        if not isinstance(v, dict) or POINT_TICKET in v or not (BEHIND_TICKET in v or 'reason' in v):
            continue
        own = [f'unknown key {k}' for k in sorted(set(v) - set(BEHIND_KEYS))]
        tickets = v.get(BEHIND_TICKET)
        if not (isinstance(tickets, list) and tickets and all(is_text(t) for t in tickets)
                and len(set(tickets)) == len(tickets)):
            own.append(f'{BEHIND_TICKET} is no non-empty list of distinct ticket names')
        if not is_text(v.get('reason')):
            own.append('reason is no non-empty string')
        if v.get('status') != UNCOVERED:
            own.append(f'status is not {UNCOVERED}: a reading behind a ticket is uncovered')
        if not is_text(v.get('waits_on')) or v['waits_on'] == UNASSIGNED:
            own.append('waits_on names no node')
        if own:
            faults += [f'{hid}: behind-ticket row: {f}' for f in own]
        else:
            behind[hid] = {'node': v['waits_on'], 'tickets': list(tickets), 'reason': v['reason']}
    return behind, faults


def point_rows(baseline):
    """(points, faults): the baseline's well-formed point-ticket rows, reading id -> {'node',
    'tickets', 'reason'}, and a fault per row that carries `point_ticket` in another form: a
    non-empty list of distinct non-empty strings, `reason` a non-empty string, status "uncovered",
    waits_on DEFAULTS_GAP, no `behind_ticket` and no other key."""
    held = (baseline or {}).get('reading')
    points, faults = {}, []
    if not isinstance(held, dict):
        return points, faults
    for hid, v in sorted(held.items()):
        if not isinstance(v, dict) or POINT_TICKET not in v:
            continue
        own = [f'unknown key {k}' for k in sorted(set(v) - set(POINT_KEYS)) if k != BEHIND_TICKET]
        if BEHIND_TICKET in v:
            own.append(f'{BEHIND_TICKET} beside {POINT_TICKET}: kore.k meets the point, or a construct '
                       'ticket answers first, not both')
        tickets = v.get(POINT_TICKET)
        if not (isinstance(tickets, list) and tickets and all(is_text(t) for t in tickets)
                and len(set(tickets)) == len(tickets)):
            own.append(f'{POINT_TICKET} is no non-empty list of distinct ticket names')
        if not is_text(v.get('reason')):
            own.append('reason is no non-empty string')
        if v.get('status') != UNCOVERED:
            own.append(f'status is not {UNCOVERED}: a decided point kore.k answers by a ticket is uncovered')
        if v.get('waits_on') != DEFAULTS_GAP:
            own.append(f'waits_on is not {DEFAULTS_GAP}: a decided row kore.k does not yet answer by '
                       'default is the defaults gap')
        if own:
            faults += [f'{hid}: point-ticket row: {f}' for f in own]
        else:
            points[hid] = {'node': v['waits_on'], 'tickets': list(tickets), 'reason': v['reason']}
    return points, faults


# a mutant owed a value killer (a8, 2026-12-01; widened by a8's audit item (C), 2026-12-01): a
# mutant of native/MUTATIONS.toml whose only kill today is a ticket answer, which is no kill by
# meaning (a8's OVERASK and its rule "a ticket answer is never a kill": a kill by a ticket, refused
# against a ticket, or a ticket against another ticket, is none; the killer must give a value, or a
# no-model, that differs by meaning). Mostly a code mutant (no reading taken, no evidence mutant),
# but a mutant that takes a reading, or an evidence mutant, is admitted too: a tabled mutant is out
# of `killed`, as a waived one is, so no recorded kill of it covers its reading or its evidence row
# while it is owed. The baseline's [code_mutant] table holds one row per such mutant, keyed by its
# id: status "uncovered", `behind_ticket` (the tickets) and `reason` (the measured answers and the
# value killer owed), edited by hand and kept by the writer, and `ticket_killers` (optional): a
# program at which the mutant answers one of those tickets, accepted only as a recorded fact, where
# native/kink.lock holds the mutant's own answer there as that ticket (a8's ruling 1, 2026-12-01).
# kink.lock's [[run.mutation]] rows (schema kink-flow-verdicts) record the killers and never the
# mutant's answer at one, so today no entry is backed and each is a fault (code_mutant_check); a
# measured ticket answer is written in `reason`. A recorded killer is a ticket kill where the program
# is expected to answer a ticket of the row (a FLOW.toml expectation waiver of it, whose `ticket` is
# kore.k's own answer there: a difference from a ticket is no kill by meaning). Any other recorded
# killer may be a value kill, the row's first, at which the row leaves the table; since the lock
# does not say what the mutant answered, the row is droppable, a stale row reported and kept by the
# writer, and dropped by hand once the answer at that program is read to be a value.
CODE_MUTANT = 'code_mutant'
TICKET_KILLERS = 'ticket_killers'
CODE_MUTANT_KEYS = ('status', BEHIND_TICKET, 'reason', TICKET_KILLERS)


def distinct_names(value):
    """Whether `value` is a non-empty list of distinct non-empty strings."""
    return (isinstance(value, list) and bool(value) and all(is_text(t) for t in value)
            and len(set(value)) == len(value))


def code_mutant_rows(baseline):
    """(rows, faults): the baseline's well-formed [code_mutant] rows, mutation id -> {'tickets',
    'reason', 'ticket_killers'}, and a fault per row of another form: status "uncovered",
    `behind_ticket` a non-empty list of distinct ticket names, `reason` a non-empty string,
    `ticket_killers` (where present) a non-empty list of distinct program paths, no other key."""
    held = (baseline or {}).get(CODE_MUTANT)
    rows, faults = {}, []
    if held is None:
        return rows, faults
    if not isinstance(held, dict):
        return rows, [f'[{CODE_MUTANT}] is no table']
    for mid, v in sorted(held.items()):
        if not isinstance(v, dict):
            faults.append(f'{mid}: code-mutant row: no table')
            continue
        own = [f'unknown key {k}' for k in sorted(set(v) - set(CODE_MUTANT_KEYS))]
        if not distinct_names(v.get(BEHIND_TICKET)):
            own.append(f'{BEHIND_TICKET} is no non-empty list of distinct ticket names')
        if not is_text(v.get('reason')):
            own.append('reason is no non-empty string')
        if v.get('status') != UNCOVERED:
            own.append(f'status is not {UNCOVERED}: a code mutant whose only kill is a ticket is uncovered')
        if TICKET_KILLERS in v and not distinct_names(v[TICKET_KILLERS]):
            own.append(f'{TICKET_KILLERS} is no non-empty list of distinct program paths')
        if own:
            faults += [f'{mid}: code-mutant row: {f}' for f in own]
        else:
            rows[mid] = {'tickets': list(v[BEHIND_TICKET]), 'reason': v['reason'],
                         TICKET_KILLERS: list(v.get(TICKET_KILLERS, []))}
    return rows, faults


def code_mutant_check(package, rows, mutations, kills, waived, expected):
    """{'rows', 'droppable', 'kept', 'faults'} of the [code_mutant] rows (code_mutant_rows) against the
    tree: a row's id is a mutation of native/MUTATIONS.toml (`mutations`), and each of its
    ticket_killers is a recorded fact, kink.lock holding the mutant's own answer at that program as
    a ticket of the row (a8's ruling 1); kink.lock records no mutant's answer (its [[run.mutation]]
    rows hold killers alone), so every entry is a fault until it does. Of the rest, a row whose
    mutant kink.lock records killed (`kills`, recorded_kills; a waived mutant kills nothing) by a
    program that is no ticket kill of the row is droppable (mutant id -> those killers): not
    expected to answer one of its tickets (`expected`, expectation_tickets). Every other row holds
    (`rows`, each with the ticket kills kink.lock records, `recorded`). `kept` is every row but the
    faulty ones, droppable ones included: what the writer writes."""
    held, droppable, kept, faults = {}, {}, {}, []
    for mid, row in sorted(rows.items()):
        own = []
        if mid not in mutations:
            own.append(f'no mutation of native/MUTATIONS.toml has the id {mid}')
        own += [f'{TICKET_KILLERS}: {k}: native/kink.lock holds no answer of the mutant there (its '
                '[[run.mutation]] rows record killers, never the mutant\'s answer), so the ticket is no '
                'recorded fact (a8\'s ruling 1); write the measured answer in reason'
                for k in row[TICKET_KILLERS]]
        if own:
            faults += [f'{mid}: code-mutant row: {f}' for f in own]
            continue
        kept[mid] = row
        recorded = [] if mid in waived else kills.get(mid, [])
        value = [k for k in recorded if not expected.get(k, set()) & set(row['tickets'])]
        if value:
            droppable[mid] = value
        else:
            held[mid] = {**row, 'recorded': recorded}
    return {'rows': held, 'droppable': droppable, 'kept': kept, 'faults': faults}


def equivalent_rows(package):
    """(rows, fault): native/EQUIVALENT.toml's [[equivalent]] rows, and a fault where the file
    does not decode or holds another top-level key; no file is no rows."""
    path = os.path.join(package, NATIVE, EQUIVALENT_FILE)
    if not os.path.exists(path):
        return [], None
    try:
        data = load_toml_or_none(path)
    except tomllib.TOMLDecodeError as err:
        return [], f'{EQUIVALENT_FILE}: does not decode ({err})'
    rows = data.get('equivalent', [])
    extra = sorted(set(data) - {'equivalent'})
    if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
        return [], f'{EQUIVALENT_FILE}: equivalent is no array of tables'
    return rows, (f'{EQUIVALENT_FILE}: unknown top-level key {", ".join(extra)}' if extra else None)


def equivalent_check(rows, ids, excluded):
    """(records, faults) of EQUIVALENT.toml's rows against the report's `ids`: records, reading id
    -> its row. A row's keys are EQUIVALENT_KEYS, each a non-empty string; its reading is a reading
    id of the catalogue, recorded once, no default (a default takes the class from its point),
    taken by no mutant (an edit that expresses it would be a choice kore.k makes), and in no other
    class of `excluded` (id -> the class it is in: a record of UNMUTATED.toml, behind-ticket,
    point-ticket, an alias or a frontend id). A point is recorded whole: every reading of it but
    its default, else each record of it is a fault."""
    by_id = {r['id']: r for r in ids}
    records, faults, seen = {}, [], {}
    for i, row in enumerate(rows):
        where = f'{EQUIVALENT_FILE} [[equivalent]] {i + 1}'
        own = [f'unknown key {k}' for k in sorted(set(row) - set(EQUIVALENT_KEYS))]
        own += [f'{k} is no non-empty string' for k in EQUIVALENT_KEYS if not is_text(row.get(k))]
        if not own:
            hid = row['reading']
            r = by_id.get(hid)
            if r is None:
                own.append(f'{hid} is no reading id of the catalogue (check.py --reading-ids)')
            elif hid in seen:
                own.append(f'another row ({seen[hid]}) records {hid}')
            elif r['default']:
                own.append(f"{hid} is its point's default: it takes the class from its point's other "
                           'readings, never by a row')
            elif r['mutants']:
                own.append(f'{hid} is taken by a mutant ({", ".join(r["mutants"])}): an edit expresses '
                           'it, so kore.k has a choice there')
            elif hid in excluded:
                own.append(f'{hid} is {excluded[hid]}, a class of its own')
            seen.setdefault(hid, i + 1)
        if own:
            faults += [f'{where}: {f}' for f in own]
        else:
            records[row['reading']] = row
    for point in sorted({by_id[h]['point'] for h in records}):
        rest = [r['id'] for r in ids if r['point'] == point and not r['default'] and r['id'] not in records]
        if rest:
            faults.append(f'{EQUIVALENT_FILE}: kk:{point} is recorded in part: {", ".join(rest)} not '
                          'recorded; a point at which kore.k has no choice is recorded whole')
            for h in [h for h in records if by_id[h]['point'] == point]:
                del records[h]
    return records, faults


def number_of(eid):
    """The number prefix of a catalogue id: t143 of t143-float-special-operands."""
    return eid.split('-', 1)[0]


def mutant_name(eid, reading, point=None):
    """The mutant name a reading id derives (a8, MUTCHECK): kk:<eid>#<reading> gives
    <tNNN>-<reading>-taken, kk:<eid>/<point>#<reading> gives <tNNN>-<point>-<reading>-taken."""
    num = number_of(eid)
    return f'{num}-{reading}{TAKEN}' if point is None else f'{num}-{point}-{reading}{TAKEN}'


def load_toml_or_none(path):
    if not os.path.exists(path):
        return None
    with open(path, 'rb') as f:
        return tomllib.load(f)


def readings_rows(package):
    """The ids of native/READINGS.toml's [[hypothesis]] rows."""
    data = load_toml_or_none(os.path.join(package, NATIVE, 'READINGS.toml')) or {}
    return {r.get('id') for r in data.get('hypothesis', []) if isinstance(r, dict)}


def control_blocks(package):
    """hypothesis id -> the controls with an [[end]] block stated under it: a block whose `readings`
    names the id, other than one that refuses its hypotheses together (READINGS_INADMISSIBLE)."""
    root = os.path.join(package, NATIVE, 'controls')
    out = {}
    if not os.path.isdir(root):
        return out
    for c in sorted(os.listdir(root)):
        data = load_toml_or_none(os.path.join(root, c, 'end.toml')) or {}
        for block in data.get('end', []):
            if not isinstance(block, dict) or block.get('unsupported') == READINGS_INADMISSIBLE:
                continue
            names = block.get(READINGS)
            if is_texts(names):
                for h in names:
                    out.setdefault(h, set()).add(c)
    return out


def native_mutations(package):
    """native/MUTATIONS.toml's [[mutation]] rows, as (id, misunderstanding)."""
    data = load_toml_or_none(os.path.join(package, NATIVE, 'MUTATIONS.toml')) or {}
    return [(m.get('id'), m.get('misunderstanding') if is_text(m.get('misunderstanding')) else '')
            for m in data.get('mutation', []) if isinstance(m, dict)]


def killers(package):
    """mutant id -> its killer, for each [[run.mutation]] of native/kink.lock that is killed and
    names one."""
    data = load_toml_or_none(os.path.join(package, NATIVE, 'kink.lock')) or {}
    run = data.get('run') if isinstance(data.get('run'), dict) else {}
    return {m.get('id'): m.get('killer') for m in run.get('mutation', [])
            if isinstance(m, dict) and m.get('status') == 'killed' and is_text(m.get('killer'))}


def recorded_kills(package):
    """mutant id -> every killer native/kink.lock records of it, distinct and in order: its
    `killer` where it is killed, then each projection's `killer` where that projection is killed."""
    data = load_toml_or_none(os.path.join(package, NATIVE, 'kink.lock')) or {}
    run = data.get('run') if isinstance(data.get('run'), dict) else {}
    out = {}
    for m in run.get('mutation', []):
        if not isinstance(m, dict) or not is_text(m.get('id')):
            continue
        found = [m['killer']] if m.get('status') == 'killed' and is_text(m.get('killer')) else []
        projections = m.get('projections') if isinstance(m.get('projections'), list) else []
        found += [p['killer'] for p in projections
                  if isinstance(p, dict) and p.get('status') == 'killed' and is_text(p.get('killer'))]
        if found:
            out[m['id']] = list(dict.fromkeys(found))
    return out


def expectation_tickets(package):
    """program -> the tickets its `[[waiver]] check = "expectation"` rows of native/FLOW.toml name:
    the ticket the program is expected to answer while the waiver stands."""
    data = load_toml_or_none(os.path.join(package, NATIVE, FLOW_FILE)) or {}
    rows = data.get('waiver') if isinstance(data.get('waiver'), list) else []
    out = {}
    for w in rows:
        if (isinstance(w, dict) and w.get('check') == 'expectation' and is_text(w.get('program'))
                and is_text(w.get('ticket'))):
            out.setdefault(w['program'], set()).add(w['ticket'])
    return out


def mutation_waivers(package):
    """mutant id -> its ticket (None where it names none), for each `[[waiver]] check = "mutation"`
    of native/FLOW.toml. A waived mutant kills nothing (a8): the waiver accepts a survivor, so no
    reading is covered by it, whatever kink.lock records."""
    data = load_toml_or_none(os.path.join(package, NATIVE, FLOW_FILE)) or {}
    rows = data.get('waiver') if isinstance(data.get('waiver'), list) else []
    return {w['mutation']: (w['ticket'] if is_text(w.get('ticket')) else None) for w in rows
            if isinstance(w, dict) and w.get('check') == 'mutation' and is_text(w.get('mutation'))}


def waived_why(ticket):
    """The why of an uncovered reading whose mutant a waiver carries."""
    return f'waived (ticket {ticket})' if ticket else 'waived (no ticket)'


def unmutated_rows(package):
    """(rows, fault): native/UNMUTATED.toml's [[unmutated]] rows, [] where there is no file; a file
    that does not parse, holds another top-level key, or whose `unmutated` is no array of tables, is
    the fault."""
    path = os.path.join(package, NATIVE, UNMUTATED_FILE)
    try:
        data = load_toml_or_none(path)
    except tomllib.TOMLDecodeError as err:
        return [], f'{UNMUTATED_FILE} does not parse: {err}'
    data = data or {}
    other = sorted(set(data) - {'unmutated'})
    if other:
        return [], f'{UNMUTATED_FILE}: unknown key {", ".join(other)}'
    rows = data.get('unmutated', [])
    if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
        return [], f'{UNMUTATED_FILE}: unmutated is not an array of tables'
    return rows, None


def frontend_rows(package):
    """(rows, fault): FRONTEND-TESTS.toml's rows as (form, row), form a key of FRONTEND_FORMS, []
    where there is no file; a file that does not parse, holds another top-level key, or whose form
    is no array of tables, is the fault."""
    try:
        data = load_toml_or_none(os.path.join(package, FRONTEND_FILE))
    except tomllib.TOMLDecodeError as err:
        return [], f'{FRONTEND_FILE} does not parse: {err}'
    data = data or {}
    other = sorted(set(data) - set(FRONTEND_FORMS))
    if other:
        return [], f'{FRONTEND_FILE}: unknown key {", ".join(other)}'
    rows = []
    for form in FRONTEND_FORMS:
        these = data.get(form, [])
        if not isinstance(these, list) or not all(isinstance(r, dict) for r in these):
            return [], f'{FRONTEND_FILE}: {form} is not an array of tables'
        rows += [(form, r) for r in these]
    return rows, None


def is_test_path(text):
    """Whether `text` is `<path>.rs::<name>`: a relative path to a Rust file and a Rust identifier.
    Which test it names is checked by the Rust test beside it, never here."""
    path, sep, name = text.partition('::')
    return (bool(sep) and path.endswith('.rs') and not path.startswith('/') and '..' not in path.split('/')
            and name.isidentifier() and name.isascii())


def member_id(reading, member):
    """The hypothesis id of a family's member (a8, FRONTCOV-4): kk:<entry>#<reading>[<member>]."""
    return f'{reading}[{member}]'


def is_member_list(names):
    """Whether `names` is a family's `members`: two or more distinct names of the parameter form,
    lowercase words joined by hyphens, so no `/`, `#`, `[` or `]`."""
    return (isinstance(names, list) and len(names) >= 2 and len(set(map(str, names))) == len(names)
            and all(is_text(m) and PARAMETER_FORM.match(m) for m in names))


def frontend_relation_faults(form, row, r, by_id, check):
    """The faults of a [[family]], [[not_distinguishable]] or [[control]] row whose reading `r` (its
    report row) is a reading id taken by no mutant, against the families and relations `check` holds
    so far (FRONTEND_FORMS reads a family before the rows that name its members)."""
    hid, families, relations = row['reading'], check['families'], check['relations']
    if form == 'family':
        return []
    if form == 'control' and 'member' in row:
        family = families.get(hid)
        if family is None:
            return [f'{hid} has no [[family]] row, so no member {row["member"]}']
        if row['member'] not in family['members']:
            return [f'{row["member"]} is no member of the family {hid} ({", ".join(family["members"])})']
        return []
    if hid in families:
        return [f'{hid} is a family ([[family]]): its hypotheses are its members '
                f'({", ".join(member_id(hid, m) for m in families[hid]["members"])})']
    if form == 'control':
        return ([f'{hid} is {relations[hid][0]} ([[not_distinguishable]]): a control names the member']
                if hid in relations else [])
    family = families.get(row['family'])
    if family is None or by_id[row['family']]['entry'] != r['entry']:
        return [f'{row["family"]} is no family ([[family]]) of kk:{r["entry"]}']
    if row['member'] not in family['members']:
        return [f'{row["member"]} is no member of the family {row["family"]} ({", ".join(family["members"])})']
    mid = member_id(row['family'], row['member'])
    if hid in relations:
        return [f'another row makes {hid} a member ({relations[hid][0]})']
    other = [x for x, (m, _) in relations.items() if m == mid]
    return [f'{mid} is {other[0]} already'] if other else []


def frontend_check(rows, ids, numbers=None, mutations=(), start_points=None):
    """The index's rows without a fault, and its faults: FRONTEND-TESTS.toml's (form, row)s
    against the report's `ids` (each with its `mutants`), as a dict of `cases`, hypothesis id ->
    (its status class, its test), a hypothesis a reading id or a family's member id; `families`,
    family reading id -> its row; `relations`, reading id -> (the member id it is, its test);
    `named`, the reading ids the rows name; `evidence`, mutant id -> its row; `start_points`, the
    points a start-builder row names; `builder_kills`, reading id -> (its builder variant, its
    killer); `faults`. A [[control]] row with `subject` (SUBJECTS; never beside `member`) is
    start-builder's: its reading is no default, of a point of `start_points` (start_builder_points:
    the points the registry decides by a default that DEFAULTS-EXEMPT.toml classes frontend), and the
    row is the record of a kill: the builder variant that takes the reading (its --mutant-name) is
    killed by the row's test, its killer, so its case is covered-by-krs-case(<test>). A point such a
    row names has no row of another form or subject; the entry's other points are not its. A row's keys
    are its form's (and its optional keys, FRONTEND_OPTIONAL), each a non-empty string but
    `kompile_exit`, a nonzero integer, and `members` (is_member_list); `test` is of the form
    `<path>.rs::<name>`. A reading is a reading id of the catalogue taken by no mutant (one that
    takes it is a kore.k edit that speaks to it, so its entry is not out of kore.k's reach). A
    family and a control name their hypothesis once in the file; a control's `member` is one of its
    reading's family's members, and a control naming a family alone is a fault, its hypotheses
    being its members. A relation's `family` is a family of the reading's entry and `member` one of
    its members; the reading is no family, and each reading and each member is in one relation. A
    reading that is a member is left out of the hypotheses: a control names the member, and one
    naming the reading is a fault. An evidence mutant is named
    <tNNN>-<what>-evidence of one entry (`numbers`, number -> entry ids), once, and is no mutant of
    native/MUTATIONS.toml (`mutations`, its ids)."""
    by_id = {r['id']: r for r in ids}
    start_points = start_points or {}
    check = {'cases': {}, 'families': {}, 'relations': {}, 'named': set(), 'evidence': {}, 'faults': [],
             'start_points': set(), 'builder_kills': {}}
    cases, evidence, faults, seen = check['cases'], check['evidence'], check['faults'], {}
    # point -> the first row of each kind that names a reading of it, start-builder or another: no
    # point holds both (a8, 2026-11-30: a start-builder row is of its point, not of its entry)
    kinds = {}
    index = dict.fromkeys(FRONTEND_FORMS, 0)
    # frontend_rows gives the rows in FRONTEND_FORMS' order: the families first
    for form, row in rows:
        index[form] += 1
        where = f'{FRONTEND_FILE} [[{form}]] {index[form]}'
        optional = FRONTEND_OPTIONAL.get(form, ())
        keys = FRONTEND_FORMS[form] + tuple(k for k in optional if k in row)
        own = [f'unknown key {k}' for k in sorted(set(row) - set(keys))]
        own += [f'{k} is no non-empty string' for k in keys
                if k not in ('kompile_exit', 'members') and not is_text(row.get(k))]
        if 'kompile_exit' in keys:
            code = row.get('kompile_exit')
            if not isinstance(code, int) or isinstance(code, bool) or code == 0:
                own.append('kompile_exit is no nonzero integer')
        if 'members' in keys and not is_member_list(row.get('members')):
            own.append('members is no list of two or more distinct names (lowercase words joined by hyphens)')
        if not own and not is_test_path(row['test']):
            own.append(f'test {row["test"]!r} is not <path>.rs::<test name>')
        if not own and form == 'evidence':
            mid = row['mutant']
            entry = evidence_entry(mid, numbers or {})
            if entry is None:
                own.append(f'{mid} is no evidence mutant of one entry (<tNNN>-<what>{EVIDENCE})')
            elif mid in evidence:
                own.append(f'another row names {mid}')
            elif mid in mutations:
                own.append(f'{mid} is a mutant of native/MUTATIONS.toml, an edit of kore.k')
            if own:
                faults += [f'{where}: {f}' for f in own]
            else:
                evidence[mid] = dict(row, entry=entry)
            continue
        if not own:
            hid = row['reading']
            r = by_id.get(hid)
            # the hypothesis the row names, where it names one once in the file: a relation's is
            # the member, which the relations hold once
            key = member_id(hid, row['member']) if form == 'control' and 'member' in row else hid
            if r is None:
                own.append(f'{hid} is no reading id of the catalogue (check.py --reading-ids)')
            elif r['mutants']:
                own.append(f'{hid} is taken by a mutant: {", ".join(r["mutants"])}')
            elif SUBJECT in row:
                own += start_builder_faults(row, r, start_points)
            else:
                own += frontend_relation_faults(form, row, r, by_id, check)
            if not own and r is not None:
                kind = START_BUILDER if SUBJECT in row else 'frontend'
                other = {k: w for k, w in kinds.get(r['point'], {}).items() if k != kind}
                if other:
                    (k, w), = other.items()
                    own.append(f'kk:{r["point"]} is named by a {k} row ({w}) already: a start-builder '
                               'point has start-builder rows alone')
                kinds.setdefault(r['point'], {}).setdefault(kind, f'[[{form}]] {index[form]}')
            if not own and form != 'not_distinguishable' and key in seen:
                own.append(f'another row ({seen[key]}) names {key}')
            if r is not None and form != 'not_distinguishable':
                seen.setdefault(key, f'[[{form}]] {index[form]}')
        if own:
            faults += [f'{where}: {f}' for f in own]
            continue
        check['named'].add(hid)
        if form == 'family':
            check['families'][hid] = {'members': list(row['members']), 'test': row['test']}
        elif form == 'not_distinguishable':
            check['relations'][hid] = (member_id(row['family'], row['member']), row['test'])
        elif SUBJECT in row:
            # the row records the kill of the builder variant that takes its reading, by its test
            cases[key] = (COVERED_BY_KRS_CASE, row['test'])
            check['start_points'].add(by_id[hid]['point'])
            check['builder_kills'][hid] = (by_id[hid]['mutant_name'], row['test'])
        else:
            cases[key] = (DISTINGUISHING_CONTROL, row['test'])
    return check


def start_builder_faults(row, r, start_points):
    """The faults of a [[control]] row with `subject` whose reading `r` (its report row) is a reading
    id taken by no mutant: the subject is one of SUBJECTS, the row names no `member` (a start's
    reading is no family's), and the reading is an alternative of a point of `start_points`."""
    if row[SUBJECT] not in SUBJECTS:
        return [f'subject {row[SUBJECT]!r} is none of {", ".join(SUBJECTS)}']
    if 'member' in row:
        return [f'a {row[SUBJECT]} row names no member']
    if r['point'] not in start_points:
        return [f'kk:{r["point"]} is no point the registry decides by a default that '
                f'native/{EXEMPT_FILE} classes {EXEMPT_FRONTEND}: the start builder takes no decision there']
    if r['default']:
        return [f'{r["id"]} is its point\'s default, whose outcome the test asserts: the row names the '
                'alternative its mutant takes']
    return []


def start_builder_points(registry, exempt_raw):
    """point name (an entry id, or `<id>/<point>`) -> its default, of each registry row decided by a
    default whose parameter a native/DEFAULTS-EXEMPT.toml row (`exempt_raw`, its rows as read; their
    faults are exempt_check's) classes frontend: the points a start-builder row may name."""
    frontend = {row.get('parameter') for row in exempt_raw
                if isinstance(row, dict) and row.get('class') == EXEMPT_FRONTEND}
    points = {}
    for r in registry or []:
        if r.get('name') in frontend and decides(r) and is_text(r.get('default')):
            entry, point = registry_key(r)
            if is_text(entry) and entry.startswith('kk:'):
                points[entry[3:] if point is None else f'{entry[3:]}/{point}'] = r['default']
    return points


def hypothesis_case(hid, front):
    """The (status class, test) of a reading id that is no family, or a member id: its control's (a
    reading that is a member has the member's), else None."""
    return front['cases'].get(front['relations'][hid][0] if hid in front['relations'] else hid)


def hypothesis_status(hid, front):
    """The status of a reading id that is no family, or a member id: its control's
    (hypothesis_case), else uncovered."""
    case = hypothesis_case(hid, front)
    return f'{case[0]}({case[1]})' if case else f'{UNCOVERED}({NO_KRS_CASE})'


def member_statuses(hid, front):
    """member id -> its status, for each member of the family `hid`, in its row's order."""
    return {member_id(hid, m): hypothesis_status(member_id(hid, m), front)
            for m in front['families'][hid]['members']}


def frontend_status(hid, front):
    """The status of a frontend reading id: a family's is distinguishing-control(<its members'
    tests>) where every member has a control, else uncovered, naming the members with none; any
    other reading's is its own (hypothesis_status), a relation giving it none."""
    if hid not in front['families']:
        return hypothesis_status(hid, front)
    members = {m: hypothesis_case(m, front) for m in member_statuses(hid, front)}
    bare = [m for m, case in members.items() if case is None]
    if bare:
        return f'{UNCOVERED}(no krs control of the member {", ".join(bare)}; {FRONTEND_FILE})'
    return f'{DISTINGUISHING_CONTROL}({", ".join(case[1] for case in members.values())})'


def frontend_only_faults(package, entries, exits=None):
    """The faults of the frontend-only property at the entries `entries` (their ids): every text of
    such an entry is rejected by kompile, as its evidence.json records (`kompile.exit`, nonzero).
    An entry whose evidence records no kompile run, or an accepted text (exit 0), is a fault: kore.k
    can speak to a text kompile accepts, so its readings are no frontend ids. `exits`, entry id -> the
    exits that [[evidence]] rows state for it: each must be the recorded one. JSON plumbing only."""
    dirs = {}
    for d in entries_of(package):
        entry, _ = load(d)
        if entry is not None and is_text(entry.get('id')):
            dirs[entry['id']] = d
    faults = []
    for eid in sorted(entries):
        ev = evidence_of(dirs[eid]) if eid in dirs else None
        kompile = ev.get('kompile') if isinstance(ev, dict) else None
        exit_code = kompile.get('exit') if isinstance(kompile, dict) else None
        if not isinstance(exit_code, int) or isinstance(exit_code, bool):
            faults.append(f'{FRONTEND_FILE}: kk:{eid}: evidence.json records no kompile exit; '
                          'a frontend entry needs kompile\'s rejection of its text')
        elif exit_code == 0:
            faults.append(f'{FRONTEND_FILE}: kk:{eid}: kompile accepted its text (evidence.json, exit 0); '
                          'it is no frontend entry')
        else:
            faults += [f'{FRONTEND_FILE}: kk:{eid}: an [[evidence]] row states kompile exit {code}, '
                       f'evidence.json records {exit_code}'
                       for code in sorted((exits or {}).get(eid, ())) if code != exit_code]
    return faults


def unmutated_check(rows, ids, behind=None, frontend=()):
    """(records, faults) of UNMUTATED.toml's rows against the report's `ids`: records, reading id ->
    its row, of the rows without a fault. A row's keys are UNMUTATED_KEYS, each a non-empty string;
    its reading is a reading id of the catalogue, recorded once, neither its point's default nor a
    policy pick (a choice rule covers those, never a mutant, so no record applies), taken by no
    mutant (one that takes it is an in-place edit that expresses it, the record's claim refuted),
    not behind a ticket (`behind`, reading id -> its behind-ticket row of the baseline: kore.k never
    reaches it, so no record says kore.k cannot tell it apart; a8), and no frontend id of `frontend`
    (kore.k does not speak to its point at all, so no claim about kore.k's edits applies to it:
    FRONTEND-TESTS.toml names it)."""
    behind = behind or {}
    by_id = {r['id']: r for r in ids}
    records, faults, seen = {}, [], {}
    for i, row in enumerate(rows):
        where = f'{UNMUTATED_FILE} [[unmutated]] {i + 1}'
        own = [f'unknown key {k}' for k in sorted(set(row) - set(UNMUTATED_KEYS))]
        own += [f'{k} is no non-empty string' for k in UNMUTATED_KEYS if not is_text(row.get(k))]
        if not own:
            hid = row['reading']
            r = by_id.get(hid)
            if r is None:
                own.append(f'{hid} is no reading id of the catalogue (check.py --reading-ids)')
            elif hid in seen:
                own.append(f'another record ({seen[hid]}) records {hid}')
            elif r['default'] or r['policy_pick']:
                own.append(f'{hid} is its point\'s ' + ('default' if r['default'] else 'policy pick')
                           + ', covered by a choice rule, never by a mutant')
            elif r['mutants']:
                own.append(f'{hid} is taken by a mutant: {", ".join(r["mutants"])}')
            elif hid in behind:
                own.append(f'{hid} is behind a ticket ({behind_text(behind[hid])}, native/{BASELINE_FILE}): '
                           'kore.k never reaches it, so it is covered by a killed mutant or a covered '
                           'default, never by a record')
            elif hid in frontend:
                own.append(f'{hid} is a frontend id ({FRONTEND_FILE}): kore.k does not speak to its point, '
                           f'{FRONTEND_FILE} names it')
            seen.setdefault(hid, i + 1)
        if own:
            faults += [f'{where}: {f}' for f in own]
        else:
            records[row['reading']] = row
    return records, faults


def premise_families(package):
    """(order, mutant id -> its premises) of native/PREMISES.toml: `premises`, the declared premise
    families in order, and [mutations], each mutation's premises; empty where there is no file."""
    data = load_toml_or_none(os.path.join(package, NATIVE, PREMISES_FILE)) or {}
    order = data.get('premises') if is_texts(data.get('premises')) else []
    table = data.get('mutations') if isinstance(data.get('mutations'), dict) else {}
    return order, {m: ps for m, ps in table.items() if is_texts(ps)}


def premise_families_of(ids, package):
    """point name -> the premise families of its readings (a8, graph v79), a secondary detail
    since the entry's own `family` (a8, graph v81): the premise families (native/PREMISES.toml) of
    the mutants that take a reading id of the point, joined by '+' in the declared order, else
    UNCLASSIFIED. No prose is read."""
    order, premises = premise_families(package)
    rank = {p: i for i, p in enumerate(order)}
    found = {}
    for row in ids:
        mine = found.setdefault(row['point'], set())
        for mid in row['mutants']:
            mine.update(premises.get(mid, ()))
    return {point: '+'.join(sorted(fs, key=lambda f: (rank.get(f, len(rank)), f))) or UNCLASSIFIED
            for point, fs in found.items()}


def default_reading(entry, point):
    """The reading the entry's default names at `point` (None at an entry of one point), None where
    its default there is a policy over picks (no one reading is the default) or it has none."""
    for d in defaults_of(entry):
        if d.get(POINT) == point and is_text(d.get('reading')):
            return d['reading']
    return None


def policy_picks(entry, point):
    """The picks of the entry's policy default at `point`, empty where it has none."""
    return (default_policy(entry, point) or (None, []))[1]


def default_policy(entry, point):
    """(policy, picks) of the entry's policy default at `point`, None where its default there is no
    policy over picks or it has none."""
    for d in defaults_of(entry):
        if d.get(POINT) == point and is_text(d.get('policy')) and is_texts(d.get('picks')):
            return d['policy'], d['picks']
    return None


# --- mutant names (a8, KDINTEG Q1, 2026-11-28) ---------------------------------------------------
# A mutant takes a reading by its name alone: <tNNN>[-<point>]-<reading>-taken (mutant_name), or
# that name and one site, `-<site>` with <site> one hyphen-free word (SITE_FORM), where several edits
# of kore.k each take the one reading (t410-priority-larger-taken and
# t410-priority-larger-taken-equation). A reading is covered by its mutants only where every mutant
# that takes it is killed: a site left alive is a place kore.k still answers the reading.
SITE_FORM = re.compile(r'[a-z0-9]+\Z')
# An evidence mutant (a8, MUTCHECK-2; named by its suffix since KDINTEG Q1): an alternative some
# evidence supports (a tool's behaviour, a document's plain wording) that is no reading of the
# catalogue text, so it has no reading id. Its id is <tNNN>-<what>-evidence, <tNNN> its entry's
# number; it must be killed and counts toward no reading's coverage.
EVIDENCE = '-evidence'


def takes(mid, name):
    """Whether the mutant mid takes the reading whose mutant name is `name`: mid is the name, or the
    name and one hyphen-free site word."""
    return mid == name or (mid.startswith(name + '-') and bool(SITE_FORM.match(mid[len(name) + 1:])))


def taken_base(mid):
    """The reading's mutant name a -taken mutant id carries (its id less a site), or None where the
    id is of neither form."""
    if mid.endswith(TAKEN):
        return mid
    base, _, site = mid.rpartition('-')
    return base if base.endswith(TAKEN) and SITE_FORM.match(site) else None


def evidence_entry(mid, numbers):
    """The kk: id of the entry an evidence mutant <tNNN>-<what>-evidence is of: the one entry of
    number tNNN; None where no entry, or several, have it, or <what> is empty."""
    num, _, rest = mid.partition('-')
    if not rest[:-len(EVIDENCE)] or not rest.endswith(EVIDENCE):
        return None
    ids = numbers.get(num, [])
    return f'kk:{ids[0]}' if len(ids) == 1 else None


# --- the prose route, restricted ------------------------------------------------------------------
# a8, KDINTEG Q1 (a): eq-nonexec-in-order takes kk:t214-eq-nonexec-owise#in-order by its
# misunderstanding text, not its name; the DECIDE4 slice makes that reading t214's decided default
# and deletes that row when it lands. a8, NOMUT, option (b) (2026-11-30): t13-closure-none-taken
# takes kk:c11-fn-no-equation#closure-none+applied-blocks beside its own reading by name, c11's
# reading being t13's closure-none at c11's text with t03's default applied-blocks kept, which is
# exactly that mutant's edit (a second mutant with the same edit would be that mutant again). The
# route reads each named mutant's text for its one id, and no other mutant claims anything but by
# its name. A claim: `<ref>'s reading <name>` then one of CLAIM_ENDS, <ref> the entry's kk: id or its
# number, with no id character before <ref> (t10's is not inside t410's).
PROSE_ROUTE = {'eq-nonexec-in-order': 'kk:t214-eq-nonexec-owise#in-order',
               't13-closure-none-taken': 'kk:c11-fn-no-equation#closure-none+applied-blocks'}
CLAIM_ENDS = (' taken as the ruling', ' is taken')
ID_CHARACTERS = '-:/'


def prose_route(mutations, reading_refs):
    """mutant id -> the reading ids its text claims, for PROSE_ROUTE's mutants and their ids alone.
    `reading_refs` lists (reading id, refs, reading name)."""
    claims = {}

    def after_boundary(text, at):
        return at == 0 or not (text[at - 1].isalnum() or text[at - 1] in ID_CHARACTERS)

    for mid, text in mutations:
        if mid not in PROSE_ROUTE:
            continue
        for hypothesis, refs, reading in reading_refs:
            if hypothesis != PROSE_ROUTE[mid]:
                continue
            for ref in refs:
                for end in CLAIM_ENDS:
                    phrase = f"{ref}'s reading {reading}{end}"
                    at = text.find(phrase)
                    while at >= 0 and not after_boundary(text, at):
                        at = text.find(phrase, at + 1)
                    if at >= 0:
                        claims.setdefault(mid, set()).add(hypothesis)
    return claims


# --- PREMCHECK: native/DEFAULTS.toml --------------------------------------------------------------
# One [[default]] row per decided point kore.k implements: `entry` (kk:<id>), `parameter` (the
# registry row's name), `point` (at an entry of several points only), `reading` (the full reading id
# of the reading the rule implements) and `labels` (the KORE `label` attribute of each choice rule,
# `KORE-NATIVE.<label>`, compared whole; native/tools/defaults.ts checks each through the binding).
# A policy default's row (a8, graph v79) mirrors the registry: `policy` and `picks` in place of
# `reading`, and `controls`, a table from each pick to the control directories (native/controls/<c>)
# in which the policy's condition for that pick holds. Neither the registry nor the entry states a
# pick's condition but in prose (`reason`), and a control's [[end]] `readings` names a hypothesis
# assumed, not a pick the policy makes, so the row states the tie: check.py checks only that each
# named directory exists, and the lane that writes the control fills it in. A pick with no control
# leaves the policy default uncovered (pick-without-control), and is no fault of the row's form.


def defaults_rows(package):
    """(rows, fault): native/DEFAULTS.toml's [[default]] rows, [] where there is no file; a file that
    does not parse, or whose `default` is no array of tables, is the fault."""
    path = os.path.join(package, NATIVE, DEFAULTS_FILE)
    try:
        data = load_toml_or_none(path)
    except tomllib.TOMLDecodeError as err:
        return [], f'{DEFAULTS_FILE} does not parse: {err}'
    rows = (data or {}).get('default', [])
    if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
        return [], f'{DEFAULTS_FILE}: default is not an array of tables'
    return rows, None


def distinct_texts(value):
    """Whether `value` is a non-empty list of distinct non-empty strings."""
    return is_texts(value) and bool(value) and len(set(value)) == len(value)


def policy_row_faults(row, control_dirs):
    """The form faults of a policy row's `picks` and `controls` (`control_dirs`, the directories of
    native/controls): picks a non-empty list of distinct strings; controls, where present, a table
    whose keys are picks, each a list of distinct names of control directories (possibly empty)."""
    picks = row.get('picks')
    if not distinct_texts(picks):
        return ['picks is no non-empty list of distinct strings']
    controls = row.get(CONTROLS, {})
    if not isinstance(controls, dict):
        return ['controls is no table of picks']
    faults = []
    for pick, dirs in controls.items():
        if pick not in picks:
            faults.append(f'controls names {pick!r}, no pick of the row')
        elif not is_texts(dirs) or len(set(dirs)) != len(dirs):
            faults.append(f'controls of {pick} is no list of distinct strings')
        else:
            faults += [f'controls of {pick} names {d!r}, no directory of native/controls'
                       for d in dirs if d not in control_dirs]
    return faults


def row_waits(row, registry, pending):
    """Whether a DEFAULTS.toml row waits on a pending registry row (a8, 2026-11-28): there is a
    registry, no row of it has the row's parameter, and `pending` (krust's PENDING_ROWS names, read
    from the source the registry cause reads; None where not read) lists the name. A name the
    registry has is compared with its row as usual, pending or not."""
    parameter = row.get('parameter')
    return (registry is not None and bool(pending) and is_text(parameter) and parameter in pending
            and not any(r.get('name') == parameter for r in registry))


def registry_rows_fault(own, parameter, pending):
    """The fault of a DEFAULTS.toml row whose parameter is not exactly one registry row's name; a
    name no row has is named as neither a registry row nor pending where the pending rows were read."""
    if not own and pending is not None:
        return f'parameter {parameter} is neither a registry row nor pending ({PENDING_SOURCE})'
    return f'{len(own)} registry rows name parameter {parameter}'


def defaults_row_faults(row, entries, registry, control_dirs=frozenset(), pending=None):
    """The faults of one DEFAULTS.toml row against the catalogue (`entries`, kk: id -> entry) and the
    registry's rows (None where there is no registry): its keys and their form; the entry; the point,
    present exactly at an entry of several points and one of its [[default]] points; the registry's
    one row of that parameter, of that entry and point, decided, with a default; and the reading id,
    composed from the entry, the point and the default (the registry's, and the entry's [default] at
    the point), equal to the row's `reading`. A policy row (`policy` in place of `reading`) has
    instead its policy and picks equal to the registry row's and the entry's [default] at the point
    (picks compared as sets), and each directory its `controls` names one of `control_dirs`. A row
    that waits on a pending registry row (row_waits; `pending`, krust's PENDING_ROWS names, None
    where not read) is not compared with the registry, which has no row of it; its form and its
    agreement with the entry are checked as any row's."""
    if row_waits(row, registry, pending):
        registry = None
    faults = [f'unknown key {k}' for k in sorted(set(row) - DEFAULTS_ROW_KEYS)]
    policy = 'policy' in row
    if policy and 'reading' in row:
        faults.append('the row has both reading and policy')
    for k in ('entry', 'parameter', 'policy' if policy else 'reading'):
        if not is_text(row.get(k)):
            faults.append(f'{k} is no non-empty string')
    if policy:
        faults += policy_row_faults(row, control_dirs)
    else:
        faults += [f'{k} stands beside a reading, not a policy' for k in ('picks', CONTROLS) if k in row]
    if not distinct_texts(row.get('labels')):
        faults.append('labels is no non-empty list of distinct strings')
    if faults:
        return faults
    entry = entries.get(row['entry'])
    if entry is None:
        return [f'entry {row["entry"]} is no entry of the catalogue']
    several = several_points(entry)
    point = row.get(POINT)
    if several and not is_text(point):
        return [f'{row["entry"]} is of several points and the row names none']
    if not several and point is not None:
        return [f'{row["entry"]} is of one point and the row names point {point!r}']
    eid = entry['id']
    if policy:
        return policy_agreement_faults(row, entry, point, registry, pending)
    if registry is not None:
        own = [r for r in registry if r.get('name') == row['parameter']]
        if len(own) != 1:
            faults.append(registry_rows_fault(own, row['parameter'], pending))
        else:
            r = own[0]
            if r.get('entry') != row['entry'] or (r.get(POINT) if is_text(r.get(POINT)) else None) != point:
                faults.append(f'registry parameter {row["parameter"]} is of another entry or point')
            elif r.get('status') != 'decided' or not is_text(r.get('default')):
                faults.append(f'registry parameter {row["parameter"]} decides no one reading')
            elif reading_id(eid, r['default'], point) != row['reading']:
                faults.append(f'reading {row["reading"]} is not the registry default '
                              f'{reading_id(eid, r["default"], point)}')
    mine = default_reading(entry, point)
    if mine is None:
        faults.append(f'{row["entry"]} has no [default] reading' + (f' at point {point}' if point else ''))
    elif reading_id(eid, mine, point) != row['reading']:
        faults.append(f'reading {row["reading"]} is not the entry\'s default {reading_id(eid, mine, point)}')
    return faults


def policy_agreement_faults(row, entry, point, registry, pending=None):
    """A policy row's agreement: the registry's one row of its parameter, of its entry and point,
    decided by a policy, and the entry's [default] at the point, each with the row's policy and
    picks (as sets)."""
    faults = []
    if registry is not None:
        own = [r for r in registry if r.get('name') == row['parameter']]
        if len(own) != 1:
            faults.append(registry_rows_fault(own, row['parameter'], pending))
        else:
            r = own[0]
            if r.get('entry') != row['entry'] or (r.get(POINT) if is_text(r.get(POINT)) else None) != point:
                faults.append(f'registry parameter {row["parameter"]} is of another entry or point')
            elif r.get('status') != 'decided' or not is_text(r.get('policy')):
                faults.append(f'registry parameter {row["parameter"]} decides no policy')
            elif r['policy'] != row['policy'] or as_set(r.get('picks')) != as_set(row['picks']):
                faults.append(f'policy {row["policy"]} over {as_set(row["picks"])} is not the registry\'s '
                              f'{r["policy"]} over {as_set(r.get("picks"))}')
    mine = default_policy(entry, point)
    if mine is None:
        faults.append(f'{row["entry"]} has no [default] policy' + (f' at point {point}' if point else ''))
    elif mine[0] != row['policy'] or as_set(mine[1]) != as_set(row['picks']):
        faults.append(f'policy {row["policy"]} over {as_set(row["picks"])} is not the entry\'s '
                      f'{mine[0]} over {as_set(mine[1])}')
    return faults


def control_dirs_of(package):
    """The names of the directories of native/controls."""
    root = os.path.join(package, NATIVE, 'controls')
    if not os.path.isdir(root):
        return frozenset()
    return frozenset(c for c in os.listdir(root) if os.path.isdir(os.path.join(root, c)))


def premcheck(package, loaded, registry, pending=None):
    """PREMCHECK over native/DEFAULTS.toml: {'faults': [...], 'cites': {reading id: labels} of the
    reading rows without a fault, 'policies': {point name: its row} of the policy rows without a
    fault (the point name as reading_ids gives it; the row's parameter, policy, picks, labels and
    controls, pick -> control dirs, empty for a pick the row's table omits), 'pending': {reading id
    or point name: parameter} of the rows without a fault that wait on a pending registry row
    (row_waits; `pending`, krust's PENDING_ROWS names, None where not read), 'decided_without_row':
    the registry's decided rows, of a default or of a policy, that no row cites}. A fault fails the
    run; a decided row without a citation is reported (it leaves its default uncovered); a pending
    row is reported, neither a fault nor a citation (its default stays uncovered)."""
    rows, fault = defaults_rows(package)
    faults = [fault] if fault else []
    entries = {f'kk:{e["id"]}': e for e in loaded}
    dirs = control_dirs_of(package)
    cites, policies, waiting, keys, cited = {}, {}, {}, {}, set()
    for i, row in enumerate(rows):
        where = f'{DEFAULTS_FILE} [[default]] {i + 1}'
        own = defaults_row_faults(row, entries, registry, dirs, pending)
        key = (row.get('entry'), row.get(POINT))
        if not own and key in keys:
            own = [f'another row ({keys[key]}) cites the same point']
        keys.setdefault(key, i + 1)
        if own:
            faults += [f'{where}: {f}' for f in own]
        elif row_waits(row, registry, pending):
            eid, point = entries[row['entry']]['id'], row.get(POINT)
            at = row['reading'] if 'reading' in row else (eid if point is None else f'{eid}/{point}')
            waiting[at] = row['parameter']
        elif 'policy' in row:
            eid, point = entries[row['entry']]['id'], row.get(POINT)
            controls = row.get(CONTROLS, {})
            policies[eid if point is None else f'{eid}/{point}'] = {
                'parameter': row['parameter'], 'policy': row['policy'], 'picks': row['picks'],
                'labels': row['labels'], CONTROLS: {p: list(controls.get(p, [])) for p in row['picks']}}
            cited.add(key)
        else:
            cites[row['reading']] = row['labels']
            cited.add(key)
    without = sorted(r.get('name') for r in (registry or [])
                     if decides(r) and registry_key(r) not in cited)
    return {'faults': faults, 'cites': cites, 'policies': policies, 'pending': waiting,
            'decided_without_row': without, 'cited_points': cited}


def decides(r):
    """Whether a registry row is decided, by a default or by a policy."""
    return r.get('status') == 'decided' and (is_text(r.get('default')) or is_text(r.get('policy')))


def registry_key(r):
    """(entry, point) of a registry row, point None at an entry of one point: the key a DEFAULTS.toml
    row cites."""
    return r.get('entry'), r.get(POINT) if is_text(r.get(POINT)) else None


# --- PREMCHECK exemptions: native/DEFAULTS-EXEMPT.toml (k-rust-a8, 2026-11-28) -------------------
# A decided registry row is owed a kore.k choice rule that cites it (a DEFAULTS.toml row), unless
# the decision is not kore.k's to take. One [[exempt]] row per such registry row, with exactly the
# keys EXEMPT_KEYS, each a non-empty string: `parameter` (the registry row's name), `class` (one of
# EXEMPT_CLASSES) and `reason` (why kore.k takes no choice there). The classes:
#   frontend     decided in the frontend, not kore.k: the decision is what the layer that writes
#                kore.k's input writes (its KORE, or its start), and kore.k reads that input;
#   no-instance  the point has no instance in what kore.k reads: native/UNMUTATED.toml records every
#                reading of the point but its default;
#   equivalence  no reading of the point changes what kore.k reads: native/EQUIVALENT.toml records
#                the point whole.
# An exemption is a fault where its parameter is no one registry row's, the row is not decided, a
# DEFAULTS.toml row cites it, another exemption names it, or (equivalence, no-instance) the file
# its class rests on does not record every reading of the point but its default. An exempted row is
# reported apart (`exempt`), never in `decided_without_row`; it changes no reading's status.
EXEMPT_FILE = 'DEFAULTS-EXEMPT.toml'
EXEMPT_KEYS = ('parameter', 'class', 'reason')
EXEMPT_FRONTEND = 'frontend'
EXEMPT_NO_INSTANCE = 'no-instance'
EXEMPT_EQUIVALENCE = 'equivalence'
EXEMPT_CLASSES = (EXEMPT_FRONTEND, EXEMPT_NO_INSTANCE, EXEMPT_EQUIVALENCE)


def exempt_rows(package):
    """(rows, fault): native/DEFAULTS-EXEMPT.toml's [[exempt]] rows, and a fault where the file does
    not decode, holds another top-level key, or whose `exempt` is no array of tables; no file is no
    rows."""
    path = os.path.join(package, NATIVE, EXEMPT_FILE)
    try:
        data = load_toml_or_none(path)
    except tomllib.TOMLDecodeError as err:
        return [], f'{EXEMPT_FILE}: does not decode ({err})'
    data = data or {}
    rows = data.get('exempt', [])
    if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
        return [], f'{EXEMPT_FILE}: exempt is no array of tables'
    extra = sorted(set(data) - {'exempt'})
    return rows, (f'{EXEMPT_FILE}: unknown top-level key {", ".join(extra)}' if extra else None)


def exempt_check(rows, registry, cited, ids, equivalent, records):
    """(exempt, faults) of DEFAULTS-EXEMPT.toml's rows: exempt, parameter -> {'class', 'reason'} of
    the rows without a fault. `registry` is the registry's rows (None where there is none), `cited`
    the (entry, point) keys the DEFAULTS.toml rows without a fault cite (premcheck), `ids` the
    readings report's rows (their `id`, `point` and `default`), `equivalent` and `records` the ids
    EQUIVALENT.toml and UNMUTATED.toml record, each as its check leaves them."""
    exempt, faults, seen = {}, [], {}
    for i, row in enumerate(rows):
        where = f'{EXEMPT_FILE} [[exempt]] {i + 1}'
        own = [f'unknown key {k}' for k in sorted(set(row) - set(EXEMPT_KEYS))]
        own += [f'{k} is no non-empty string' for k in EXEMPT_KEYS if not is_text(row.get(k))]
        if not own and row['class'] not in EXEMPT_CLASSES:
            own.append(f'class {row["class"]!r} is none of {", ".join(EXEMPT_CLASSES)}')
        if not own:
            parameter = row['parameter']
            mine = [r for r in (registry or []) if r.get('name') == parameter]
            if len(mine) != 1:
                own.append(f'{len(mine)} registry rows name parameter {parameter}')
            elif parameter in seen:
                own.append(f'another row ({seen[parameter]}) exempts {parameter}')
            elif not decides(mine[0]):
                own.append(f'registry parameter {parameter} is not decided: only a decided row is owed '
                           'a citing rule')
            elif registry_key(mine[0]) in cited:
                own.append(f'registry parameter {parameter} is cited by a kore.k choice rule '
                           f'(native/{DEFAULTS_FILE}): a row kore.k takes is no exemption\'s')
            elif row['class'] in (EXEMPT_EQUIVALENCE, EXEMPT_NO_INSTANCE):
                entry, point = registry_key(mine[0])
                at = entry[3:] if is_text(entry) and entry.startswith('kk:') else entry
                at = at if point is None else f'{at}/{point}'
                rest = [r['id'] for r in ids if r['point'] == at and not r['default']]
                held, name = ((equivalent, EQUIVALENT_FILE) if row['class'] == EXEMPT_EQUIVALENCE
                              else (records, UNMUTATED_FILE))
                missing = [h for h in rest if h not in held]
                if not rest:
                    own.append(f'kk:{at} has no reading but its default, so {name} records nothing of it')
                elif missing:
                    own.append(f'class {row["class"]}: {name} does not record {", ".join(missing)} of '
                               f'kk:{at}')
            seen.setdefault(parameter, i + 1)
        if own:
            faults += [f'{where}: {f}' for f in own]
        else:
            exempt[row['parameter']] = {'class': row['class'], 'reason': row['reason']}
    return exempt, faults


def loaded_entries(package):
    loaded = []
    for d in entries_of(package):
        entry, _ = load(d)
        if entry is not None and is_text(entry.get('id')):
            loaded.append(entry)
    return loaded


def reading_coverage(package, registry=None):
    """The readings report: per reading id of every entry, its status (covered-by-default,
    covered-by-mutant(<names>), recorded-no-mutation, covered-by-krs-case(<test>),
    distinguishing-control(<tests>) or uncovered(<why>)); the evidence mutants; PREMCHECK's result; UNMUTATED.toml's records and
    faults; FRONTEND-TESTS.toml's frontend ids, the ones its rows cover, its families (each member's
    status) and relations, and its faults; and the names
    that break the mechanical rule. `counts` and `families` are kore.k's coverage, without the
    frontend ids. `registry` is the registry's rows (None: read open_points_path, or none where it
    is absent). Nothing here fails a run but PREMCHECK's, UNMUTATED.toml's and FRONTEND-TESTS.toml's
    faults."""
    if registry is None:
        registry, _ = load_open_points(open_points_path(package))
    rows = readings_rows(package)
    blocks = control_blocks(package)
    mutations = native_mutations(package)
    # a waived mutant kills nothing (a8): it is out of `killed`, whatever kink.lock records, so no
    # path below (a mutant's own reading, a default's alternatives, a policy's unpicked readings, an
    # evidence mutant) counts it
    waived = mutation_waivers(package)
    # a mutant owed a value killer ([code_mutant], a8's audit item (C)) kills nothing either: its
    # recorded kills are ticket answers, no kill by meaning, until its row leaves the table
    code_rows, code_faults = code_mutant_rows(load_baseline(package))
    killed = {m: k for m, k in killers(package).items() if m not in waived and m not in code_rows}
    unmutated, unmutated_fault = unmutated_rows(package)
    loaded = loaded_entries(package)
    # the pending rows from the registry cause's source (pending_rows_path); a file that does not
    # decode is the registry cause's fault, and reads here as no pending state
    pending, _ = load_pending_rows(pending_rows_path(package))
    prem = premcheck(package, loaded, registry, set(pending) if pending is not None else None)
    numbers = {}
    for entry in loaded:
        numbers.setdefault(number_of(entry['id']), []).append(entry['id'])
    ids, by_name, refs_of = [], {}, []
    for entry in loaded:
        eid = entry['id']
        several = several_points(entry)
        short = number_of(eid) if len(numbers[number_of(eid)]) == 1 else None
        aliased = {r['name']: r[SAME_AS] for r in entry.get('reading') or []
                   if is_alias(r) and is_text(r.get('name'))}
        for hypothesis, point_name, reading in reading_ids(entry):
            point = point_name.split('/', 1)[1] if several else None
            refs_of.append((hypothesis, [f'kk:{point_name}'] + ([] if several or short is None else [short]),
                            reading))
            name = mutant_name(eid, reading, point)
            by_name.setdefault(name, []).append(hypothesis)
            ids.append({'id': hypothesis, 'entry': eid, 'point': point_name, 'reading': reading,
                        FAMILY: entry[FAMILY] if entry.get(FAMILY) in FAMILIES else UNCLASSIFIED,
                        'default': default_reading(entry, point) == reading,
                        'policy_pick': reading in policy_picks(entry, point),
                        'mutant_name': name, 'readings_row': hypothesis in rows,
                        'controls': sorted(blocks.get(hypothesis, ())),
                        **({SAME_AS: aliased[reading]} if reading in aliased else {})})
    evidence = {mid: evidence_entry(mid, numbers) for mid, _ in mutations if mid.endswith(EVIDENCE)}
    claims = prose_route(mutations, refs_of)
    takers = {}
    for mid, _ in mutations:
        for h in claims.get(mid, ()):
            takers.setdefault(h, []).append(mid)
    for row in ids:
        for mid, _ in mutations:
            if takes(mid, row['mutant_name']) and mid not in evidence and mid not in takers.get(row['id'], []):
                takers.setdefault(row['id'], []).append(mid)
    for row in ids:
        row['mutants'] = [m for m, _ in mutations if m in takers.get(row['id'], [])]
        row['killed'] = [m for m in row['mutants'] if m in killed]
        # a8 (KDINTEG Q1): a reading is covered by its mutants only where every one is killed
        row['all_killed'] = bool(row['mutants']) and len(row['killed']) == len(row['mutants'])
    # the frontend ids (a8, FRONTCOV): every reading id of an entry a FRONTEND-TESTS.toml row names
    # a reading of, outside kore.k's coverage; each such entry is frontend-only, kompile rejecting
    # its text
    frontend_raw, frontend_fault = frontend_rows(package)
    # the points a start-builder row may name: decided by a default DEFAULTS-EXEMPT.toml classes
    # frontend (its rows as read; their faults are exempt_check's, below)
    ex_rows, ex_fault = exempt_rows(package)
    front = frontend_check(frontend_raw, ids, numbers, {mid for mid, _ in mutations},
                           start_builder_points(registry, ex_rows))
    cases, frontend_evidence, frontend_faults = front['cases'], front['evidence'], front['faults']
    if frontend_fault:
        frontend_faults.insert(0, frontend_fault)
    # an entry is a frontend entry where a row without a fault, of a form but start-builder's, names
    # a reading of it: an entry whose rows are a family, member controls and relations is one. A
    # start-builder row is of its point alone (a8, 2026-11-30): the start builder, not kompile's
    # rejection, puts that point out of kore.k's reach, so the point's readings are frontend ids,
    # held to no kompile rejection, and the entry's other points stay kore.k's
    frontend_entries = {r['entry'] for r in ids if r['id'] in front['named'] - set(front['builder_kills'])}
    exits = {}
    for row in frontend_evidence.values():
        exits.setdefault(row['entry'][3:], set()).add(row['kompile_exit'])
    frontend_faults += frontend_only_faults(package, frontend_entries | set(exits), exits)
    for row in ids:
        row['frontend'] = row['entry'] in frontend_entries or row['point'] in front['start_points']
    frontend_ids = [r['id'] for r in ids if r['frontend']]
    behind, behind_faults = behind_rows(load_baseline(package))
    behind_faults += [f'{hid}: behind-ticket row: no reading id of the catalogue'
                      for hid in sorted(set(behind) - {r['id'] for r in ids})]
    records, record_faults = unmutated_check(unmutated, ids, behind, set(frontend_ids))
    if unmutated_fault:
        record_faults.insert(0, unmutated_fault)
    # an alias's coverage is exactly its target's (SCHEMA.md 2.4, "A reading alias"): no record and
    # no behind-ticket row of its own
    aliases = {r['id'] for r in ids if SAME_AS in r}
    record_faults += [f'{UNMUTATED_FILE}: {h} is a reading alias ({SAME_AS}), whose coverage is its '
                      "target's, never a record" for h in sorted(set(records) & aliases)]
    behind_faults += [f'{h}: behind-ticket row: a reading alias ({SAME_AS}), whose coverage is its '
                      "target's" for h in sorted(set(behind) & aliases)]
    points, point_faults = point_rows(load_baseline(package))
    point_faults += [f'{hid}: point-ticket row: no reading id of the catalogue'
                     for hid in sorted(set(points) - {r['id'] for r in ids})]
    point_faults += [f'{h}: point-ticket row: a reading alias ({SAME_AS}), whose coverage is its '
                     "target's" for h in sorted(set(points) & aliases)]
    record_faults += [f'{UNMUTATED_FILE}: {h} is point-ticket (native/{BASELINE_FILE}): kore.k answers '
                      'its point by a ticket, so no record says it cannot tell it apart'
                      for h in sorted(set(records) & set(points))]
    excluded = {**{h: 'a frontend id' for h in frontend_ids}, **{h: 'a reading alias' for h in aliases},
                **{h: 'point-ticket' for h in points}, **{h: 'behind a ticket' for h in behind},
                **{h: f'recorded in {UNMUTATED_FILE}' for h in records}}
    eq_rows, eq_fault = equivalent_rows(package)
    equivalent, eq_faults = equivalent_check(eq_rows, ids, excluded)
    if eq_fault:
        eq_faults.insert(0, eq_fault)
    # PREMCHECK's exemptions, against the records EQUIVALENT.toml and UNMUTATED.toml keep: an
    # exempted decided row leaves `decided_without_row`, and a faulty exemption fails the run (its rows
    # read above, before the frontend check)
    exempt, ex_faults = exempt_check(ex_rows, registry, prem.pop('cited_points'), ids, equivalent, records)
    prem['faults'] += ([ex_fault] if ex_fault else []) + ex_faults
    prem['exempt'] = exempt
    prem['decided_without_row'] = [n for n in prem['decided_without_row'] if n not in exempt]

    def covered(row, alternatives, labels, **extra):
        """A default or policy pick whose conditions hold: covered-by-default where every alternative
        is killed, covered-with-recorded where some are recorded-no-mutation instead (a8), listed."""
        recorded = [r['id'] for r in alternatives if not r['all_killed'] and r['id'] in records]
        if recorded and row['id'] in behind:
            # a default behind a ticket is covered by killed alternatives alone, never through a
            # record (a8, 2026-11-28)
            return [f'alternatives recorded, not killed, at a default behind a ticket: {", ".join(recorded)}']
        row['status'] = COVERED_WITH_RECORDED if recorded else COVERED_BY_DEFAULT
        if recorded:
            row['recorded_alternatives'] = recorded
        if labels is not None:
            row['labels'] = labels
        row.update(extra)
        return []

    def own_gap(r):
        """The gap of a reading its own mutants do not cover: no-mutant where none takes it, waived
        where every unkilled one is waived, else kill-unrecorded."""
        if not r['mutants']:
            return GAP_NO_MUTANT
        unkilled = [m for m in r['mutants'] if m not in killed]
        return GAP_WAIVED if unkilled and all(m in waived for m in unkilled) else GAP_KILL_UNRECORDED

    def recorded_behind_gaps(row, alternatives):
        """At a default or pick behind a ticket, the gaps of its alternatives recorded in
        UNMUTATED.toml and not killed: there a record covers nothing (covered), so each still wants
        its killed mutant."""
        if row['id'] not in behind:
            return []
        return [own_gap(r) for r in alternatives if not r['all_killed'] and r['id'] in records]

    for row in ids:
        why, gaps = [], []
        if SAME_AS in row:
            # its status is its target's, taken below once every other row has one
            continue
        if row['frontend']:
            # a frontend id: a krs parser test covers it, or nothing does; never a kore.k choice
            # rule, mutant or record. A family's status is its members' (frontend_status); a
            # relation gives none, and names the member the reading is
            row['status'] = frontend_status(row['id'], front)
            if row['id'] in front['builder_kills']:
                # an alternative of a start-builder point: the builder variant that takes it, killed
                # by the row's test (its killer), as a covered-by-mutant row names its killers
                mid, test = front['builder_kills'][row['id']]
                row['killers'] = {mid: test}
            elif row['default'] and row['point'] in front['start_points']:
                # a start-builder point's default, covered as any default is where every other
                # reading of its point is killed: here by the start builder's tests (the rows'
                # records of their builder variants' kills), and the DEFAULTS-EXEMPT.toml row
                # (class frontend) stands for the kore.k choice rule no row cites
                alternatives = [r for r in ids if r['point'] == row['point'] and r is not row]
                bare = [r['id'] for r in alternatives if r['id'] not in front['builder_kills']]
                if bare:
                    row['status'] = (f'{UNCOVERED}(alternatives without their builder variant killed: '
                                     f'{", ".join(bare)}; {FRONTEND_FILE})')
                else:
                    kills = [front['builder_kills'][r['id']] for r in alternatives]
                    row['status'] = f'{COVERED_BY_KRS_CASE}({", ".join(t for _, t in kills)})'
                    row['killers'] = dict(kills)
            if row['id'] in front['families']:
                row['members'] = member_statuses(row['id'], front)
            if row['id'] in front['relations']:
                row['member_of'] = front['relations'][row['id']][0]
            if status_class(row['status']) == UNCOVERED:
                row[GAP] = [GAP_NO_KRS_CONTROL]
            continue
        if row['id'] in equivalent:
            row['status'] = EQUIVALENT
            row['argument'] = equivalent[row['id']]['argument']
            continue
        others = [r['id'] for r in ids if r['entry'] == row['entry'] and r['point'] == row['point']
                  and r is not row]
        if row['default'] and others and all(h in equivalent for h in others):
            # no_choice_default: no reading of the point changes what kore.k reads, so kore.k needs
            # no choice rule for its default
            row['status'] = EQUIVALENT
            row['argument'] = f'its point is no choice of kore.k ({EQUIVALENT_FILE}: {", ".join(others)})'
            continue
        if row['id'] in records:
            row['status'] = RECORDED_NO_MUTATION
            row['argument'] = records[row['id']]['argument']
            row['reopens_if'] = records[row['id']]['reopens_if']
            continue
        if row['policy_pick']:
            # a policy default (a8, graph v79): its picks are covered together, by the row that cites
            # the policy, a killed mutant of every reading it never picks, and a control per pick;
            # never by a mutant of a pick's own
            policy = prem['policies'].get(row['point'])
            if policy is None and row['point'] in prem['pending']:
                why.append(f'its citing rule waits on pending registry row {prem["pending"][row["point"]]} '
                           f'({PENDING_SOURCE})')
            elif policy is None:
                why.append('no citing rule (native/DEFAULTS.toml)')
            if policy is None:
                gaps.append(GAP_NO_CITING_RULE)
            unpicked = [r for r in ids if r['entry'] == row['entry'] and r['point'] == row['point']
                        and not r['policy_pick']]
            never = [r for r in unpicked if not r['all_killed'] and r['id'] not in records]
            if never:
                why.append(f'readings the policy never picks without every mutant killed: '
                           f'{", ".join(r["id"] for r in never)}')
                gaps += [own_gap(r) for r in never]
            if policy is not None:
                bare = [p for p in policy['picks'] if not policy[CONTROLS][p]]
                if bare:
                    why.append(f'{PICK_WITHOUT_CONTROL}: {", ".join(bare)}')
                    gaps.append(GAP_PICK_WITHOUT_CONTROL)
            if not why:
                why = covered(row, unpicked, policy['labels'], pick_controls=policy[CONTROLS][row['reading']])
                if not why:
                    continue
            # alternatives recorded at a pick behind a ticket: each still wants a killed mutant,
            # beside whatever else the pick is missing
            gaps += recorded_behind_gaps(row, unpicked)
        elif row['default']:
            alternatives = [r for r in ids if r['entry'] == row['entry'] and r['point'] == row['point']
                            and r is not row]
            if row['id'] in prem['cites']:
                row['labels'] = prem['cites'][row['id']]
            elif row['id'] in prem['pending']:
                why.append(f'its citing rule waits on pending registry row {prem["pending"][row["id"]]} '
                           f'({PENDING_SOURCE})')
            else:
                why.append('no citing rule (native/DEFAULTS.toml)')
            if why:
                gaps.append(GAP_NO_CITING_RULE)
            bare = [r for r in alternatives if not r['all_killed'] and r['id'] not in records]
            if bare:
                why.append(f'alternatives without every mutant killed: {", ".join(r["id"] for r in bare)}')
                gaps += [own_gap(r) for r in bare]
            if not why:
                why = covered(row, alternatives, None)
                if not why:
                    continue
            # alternatives recorded at a default behind a ticket: each still wants a killed mutant,
            # beside whatever else the default is missing
            gaps += recorded_behind_gaps(row, alternatives)
        elif row['all_killed']:
            row['status'] = f'{COVERED_BY_MUTANT}({", ".join(row["killed"])})'
            row['killers'] = {m: killed[m] for m in row['killed']}
            continue
        elif row['mutants']:
            held = {m: waived[m] for m in row['mutants'] if m in waived}
            if held:
                row['waived'] = held
            for ticket in dict.fromkeys(held.values()):
                why.append(f'{waived_why(ticket)}: {", ".join(m for m, t in held.items() if t == ticket)}')
            rest = [m for m in row['mutants'] if m not in held and m not in killed]
            if rest:
                why.append(f'mutant without killer: {", ".join(rest)}')
            gaps.append(own_gap(row))
        else:
            why.append('no-mutant')
            gaps.append(GAP_NO_MUTANT)
        row[GAP] = gap_list(gaps, row['id'])
        if row['id'] in behind:
            row[BEHIND_TICKET] = behind[row['id']]
            why.insert(0, f'behind-ticket {behind_text(behind[row["id"]])}')
        elif row['id'] in points:
            row[POINT_TICKET] = points[row['id']]
            why.insert(0, f'point-ticket {behind_text(points[row["id"]])}')
        row['status'] = f'{UNCOVERED}({"; ".join(why)})'
    # an alias passes its target's status through, from this report, never from the baseline; a
    # target that is no reading of its own here is alias_faults' fault, and leaves the alias uncovered
    by_id = {r['id']: r for r in ids}
    for row in ids:
        if SAME_AS in row:
            target = by_id.get(row[SAME_AS])
            if target is not None and SAME_AS not in target:
                row['status'] = target['status']
                if GAP in target:
                    row[GAP] = list(target[GAP])
            else:
                row['status'] = f'{UNCOVERED}(alias of {row[SAME_AS]}, no reading of its own)'
                row[GAP] = [GAP_ALIAS_WITHOUT_TARGET]
    expected = {r['id']: r['mutant_name'] for r in ids}
    # each mutant's taken ids (by name, or by the restricted prose route), in the ids' order
    taken_by = {}
    for row in ids:
        for mid in row['mutants']:
            taken_by.setdefault(mid, []).append(row['id'])
    mismatched, other_claimers = [], []
    for mid, _ in mutations:
        if mid in evidence:
            continue
        claimed = taken_by.get(mid, [])
        base = taken_base(mid)
        if base is not None:
            # a routed claim is by the text, not the name: it puts no name off the rule
            names = sorted({expected[h] for h in claimed if h != PROSE_ROUTE.get(mid)})
            if names != [base]:
                mismatched.append({'mutant': mid, 'claims': claimed, 'rule_names': names})
        elif claimed:
            other_claimers.append({'mutant': mid, 'claims': claimed,
                                   'rule_names': sorted({expected[h] for h in claimed})})
    # the code mutants (a8, 2026-12-01): every mutant that takes no reading and is no evidence
    # mutant; a mutant whose only kill is a ticket, code mutant or not, is a [code_mutant] row
    code_ids = [mid for mid, _ in mutations if mid not in evidence and not taken_by.get(mid)]
    code = code_mutant_check(package, code_rows, {mid for mid, _ in mutations},
                             recorded_kills(package), waived, expectation_tickets(package))
    code['faults'] = code_faults + code['faults']
    code['count'] = len(code_ids)
    code['killed'] = sum(1 for mid in code_ids if mid in killed)
    # the counts and families are kore.k's coverage: a frontend id is counted apart (`frontend`)
    counts = dict.fromkeys(STATUS_CLASSES, 0)
    for row in ids:
        if not row['frontend'] and row['status'] != EQUIVALENT:
            counts[status_class(row['status'])] += 1
    # inside the uncovered count, the ids by their gaps (GAPS): what each is missing, an id with
    # several counted under each (gaps_several of them). An id behind a ticket or at a point-ticket
    # waits on the ticket first, so it is counted apart, as the baseline writes it (its node, no gap)
    plain = [r for r in ids if not r['frontend'] and status_class(r['status']) == UNCOVERED
             and BEHIND_TICKET not in r and POINT_TICKET not in r]
    gap_counts = {g: n for g in GAPS for n in [sum(1 for r in plain if g in r.get(GAP, ()))] if n}
    several_count = sum(1 for r in plain if len(r.get(GAP, ())) > 1)
    ticketed_count = sum(1 for r in ids if not r['frontend'] and (BEHIND_TICKET in r or POINT_TICKET in r))
    # inside the uncovered count, the ids behind a ticket, by the node each waits on
    behind_nodes = {}
    for row in ids:
        if BEHIND_TICKET in row:
            node = row[BEHIND_TICKET]['node']
            behind_nodes[node] = behind_nodes.get(node, 0) + 1
    # the family of an uncovered id is its entry's `family` (UNCLASSIFIED where it has none); its
    # premise families, by the mutants at its point, are a secondary detail
    premise_of = premise_families_of(ids, package)
    families, premise_families = {}, {}
    for row in ids:
        family = row.pop(FAMILY)
        if status_class(row['status']) == UNCOVERED and not row['frontend']:
            row[FAMILY] = family
            row['premise_families'] = premise_of[row['point']]
            families[family] = families.get(family, 0) + 1
            premise_families[row['premise_families']] = premise_families.get(row['premise_families'], 0) + 1
    evidence_rows = {mid: {'entry': evidence[mid], 'killed': mid in killed,
                           'status': COVERED if mid in killed else UNCOVERED,
                           **({'waived': waived_why(waived[mid])} if mid in waived else {})}
                     for mid, _ in mutations if mid in evidence}
    # a frontend evidence mutant (FRONTEND-TESTS.toml [[evidence]]): kompile's rejection, killed only
    # where a test asserts that krs compiles the text, which no row form records yet
    for mid, row in sorted(frontend_evidence.items()):
        evidence_rows[mid] = {'entry': row['entry'], 'killed': False, 'status': UNCOVERED, 'frontend': True,
                              'kompile_exit': row['kompile_exit'], 'test': row['test'], 'why': NO_KRS_KILL}
    hypothesis_ids = sorted(blocks)
    return {'counts': counts, 'ids': ids, 'gaps': gap_counts, 'gaps_several': several_count,
            'gaps_ticketed': ticketed_count,
            'families': dict(sorted(families.items(), key=lambda kv: (-kv[1], kv[0]))),
            'premise_families': dict(sorted(premise_families.items(), key=lambda kv: (-kv[1], kv[0]))),
            'evidence_mutants': evidence_rows,
            'premcheck': prem,
            'unmutated': {'records': sorted(records), 'faults': record_faults},
            'behind_ticket': {'count': sum(behind_nodes.values()), 'nodes': dict(sorted(behind_nodes.items())),
                              'faults': behind_faults},
            'point_ticket': {'ids': [r['id'] for r in ids if POINT_TICKET in r], 'node': DEFAULTS_GAP,
                             'faults': point_faults},
            CODE_MUTANT: code,
            'equivalent': {'ids': [r['id'] for r in ids if r['status'] == EQUIVALENT],
                           'records': sorted(equivalent), 'faults': eq_faults},
            'frontend': {'ids': frontend_ids,
                         'counts': {cls: sum(1 for r in ids if r['frontend'] and status_class(r['status']) == cls)
                                    for cls in FRONTEND_CLASSES},
                         'tests': {h: cases[h][1] for h in frontend_ids if h in cases},
                         'families': {h: {'members': member_statuses(h, front), 'test': f['test']}
                                      for h, f in front['families'].items()},
                         'relations': {h: {'member': m, 'test': t} for h, (m, t) in front['relations'].items()},
                         'evidence': sorted(frontend_evidence),
                         'faults': frontend_faults},
            'hypotheses_without_readings_row': [h for h in hypothesis_ids if h not in rows],
            'mismatched_taken_names': mismatched,
            'claimers_without_taken_suffix': other_claimers,
            'name_collisions': {n: hs for n, hs in sorted(by_name.items()) if len(hs) > 1},
            'number_collisions': {n: es for n, es in sorted(numbers.items()) if len(es) > 1}}


# --- END_DEFAULTS (k-rust-a8's ruling 2, 2026-11-28) ---------------------------------------------
# A control's strict [[end]] block may state `defaults = {parameter = reading}`, the decided readings
# its end rests on, and `[[end.spurious]]` markers (`mutant`, `reason`); native/tools/expect.ts checks
# their shape and writes the same documents. At a policy parameter the reading is a pick, the one
# the policy takes at every instance the end rests on, or the policy's own name (POLICY_NAME; k-rust-a8,
# 2026-11-30): the registry decided the policy, not one pick, so where the end rests on instances
# at which it picks differently (c508-floatslice-t143-zero-result-sign: signed-limits at one instance,
# nan-and-negative-zero at another), `defaults` names what was decided. A policy's name is its own
# row's only.
# Here they are checked against the kills, both ways:
#   (a) each listed parameter has an alternative mutant this control kills;
#   (b) a control that kills a decided parameter's alternative mutant lists the parameter, unless it
#       marks that kill spurious, with a reason.
# A decided parameter is one an entry's [default] (or [[default]] table) names: its point, and its
# default reading or its policy's picks. Its alternative mutants, against a
# reading R it lists, are the mutants that take another reading than R at its point (reading_coverage's
# takers, by name or by prose), waived mutants out (a waived mutant kills nothing), and at each point
# that takes its row (row_takers: the family entries at kk:t468-rand-uuid-results's row). A policy's alternatives, for (b)
# and against its own name in (a), are the mutants of every reading at its point, each pick's own
# among them: taking one pick at every instance parts from the policy wherever it picks the other.
# The kill evidence is native/kink.lock, TOML read as plumbing: kink-flow records one killer per
# mutant, the first it finds (`run --lock`; `killed_by`, every killer, is only in `run --full`'s
# report, which is not committed). So a kill is attested only where it is the recorded one, and the
# check is three-valued:
#   held           (a) the control is a listed parameter's alternative mutant's recorded killer;
#   pending record kink.lock predates the evidence: an alternative mutant has no [[run.mutation]] row,
#                  or the control has no document in its [compare] rows (it is newer than the lock);
#   unattested     every alternative mutant is recorded, and each one killed is killed by another
#                  document: this control's kill is neither recorded nor refuted.
#   waiting ticket a listed parameter has no alternative mutant, and the control's strict document
#                  has an expectation waiver (FLOW.toml [[waiver]] check = "expectation"): kore.k
#                  answers that waiver's ticket at the control, so no kore.k mutant can take another
#                  reading there, and the defaults wait on the ticket the waiver already records. Once
#                  kore.k reaches the end the waiver lapses (kink), and the row is a fault again.
#   recorded no mutation  a listed parameter has no alternative mutant, and every other reading at
#                  its point is recorded in native/UNMUTATED.toml (no in-place edit of kore.k
#                  expresses it, each record giving its argument and what reopens it; e.g. t481's
#                  least-fixpoint, whose mutant only turned the refusal into a ticket and was retired
#                  by construction, AUDIT2, a8 2026-12-01). Once a mutant takes such a reading, the
#                  record is itself a fault (UNMUTATED.toml) and the row is checked as (a) again.
# None of the five is a fault. A fault: a listed parameter no entry decides, or a reading that is
# not its default, a pick or its policy's own name; a parameter with no alternative mutant (outside waiting ticket), or whose recorded alternatives
# all survive; a marker of a mutant that is no decided parameter's alternative; and (b), which binds
# only the recorded killer (a kill of a control kink.lock does not name is not seen).
# Every document of a control counts as its kill: kore.k computes the decided defaults in every
# run (KDEFAULTS), so a block with readings rests on them as the strict block does, and the strict
# block states them for the control.
END_DEFAULTS = 'defaults'
POLICY_NAME = 'policy_name'
SPURIOUS = 'spurious'
HELD = 'held'
PENDING_RECORD = 'pending record'
UNATTESTED = 'unattested'
WAITING_TICKET = 'waiting ticket'
END_UNMUTATED = 'recorded no mutation'
CONTROLS_DIR = f'{NATIVE}/controls/'


def control_of(document):
    """The control dir of a kink document path native/controls/<dir>/<file>, None for another."""
    if not is_text(document) or not document.startswith(CONTROLS_DIR):
        return None
    rest = document[len(CONTROLS_DIR):].split('/')
    return rest[0] if len(rest) == 2 and rest[0] else None


def control_end_defaults(package):
    """control dir -> {'defaults': {parameter: reading}, 'spurious': {mutant: reason}}, from the
    blocks of its end.toml that state them (expect.ts admits them on the strict block only) and from
    its top-level [default_end]'s `defaults` (expect.ts's CONTROL_DEFAULT_END, which refuses both
    in one control)."""
    root = os.path.join(package, NATIVE, 'controls')
    out = {}
    if not os.path.isdir(root):
        return out
    for c in sorted(os.listdir(root)):
        data = load_toml_or_none(os.path.join(root, c, 'end.toml')) or {}
        defaults, spurious = {}, {}
        default_end = data.get('default_end')
        if isinstance(default_end, dict) and isinstance(default_end.get(END_DEFAULTS), dict):
            defaults.update(default_end[END_DEFAULTS])
        for block in data.get('end', []) if isinstance(data.get('end'), list) else []:
            if not isinstance(block, dict):
                continue
            if isinstance(block.get(END_DEFAULTS), dict):
                defaults.update(block[END_DEFAULTS])
            for s in block.get(SPURIOUS, []) if isinstance(block.get(SPURIOUS), list) else []:
                if isinstance(s, dict) and is_text(s.get('mutant')):
                    spurious[s['mutant']] = s.get('reason')
        out[c] = {'defaults': defaults, 'spurious': spurious}
    return out


def decided_parameters(loaded, registry=None):
    """parameter -> {'entry', 'point' (reading_ids' whole point name), 'points' (that point and the
    points of the entries that take its row, row_takers), 'readings' (the default's reading, or the
    policy's picks), 'policy' (bool), POLICY_NAME (at a policy only: the policy's own name, which a
    control's `defaults` may name, END_DEFAULTS)}, from each entry's [default] tables. `registry` is
    the registry's rows (None: no row is read, and no point takes another's row)."""
    rows = registry or []
    takers = row_takers(loaded, rows)
    out = {}
    for entry in loaded:
        several = several_points(entry)
        for d in defaults_of(entry):
            p = d.get('parameter')
            if not is_text(p):
                continue
            point = entry['id'] + (f'/{d[POINT]}' if several and is_text(d.get(POINT)) else '')
            points = [point] + ([] if several else takers.get(entry['id'], []))
            if is_text(d.get('reading')):
                out[p] = {'entry': entry['id'], 'point': point, 'points': points, 'readings': [d['reading']],
                          'policy': False}
            elif is_texts(d.get('picks')):
                out[p] = {'entry': entry['id'], 'point': point, 'points': points, 'readings': list(d['picks']),
                          'policy': True}
                if is_text(d.get('policy')):
                    out[p][POLICY_NAME] = d['policy']
    return out


# --- the points that take another entry's row (TOOLS2, k-rust-a8, 2026-11-29) ---------------------
# An entry that rests on an unsettled entry is unsettled, and its readings are named after that
# entry's (SCHEMA.md 2.2, rests_on). Where such an entry E has no [default] and no registry row of its
# own, nothing decides its point but the row of the entry R it rests on whose readings it names: E's
# point is R's at further text, decided by R's row (kk:t792-kreflection-sort-getsymbol and the family
# entries at kk:t468-rand-uuid-results's row random-and-uuid-results). So the mutants that take
# another reading at E's point are alternatives of R's parameter, as R's own are. The link is read
# from structure: E unsettled, of one point, with no default and no row; R one of E's rests_on, of one
# point, with a row of no point; the names of E's readings exactly R's. Where several R qualify the
# link is not read (no one row is named).
def row_takers(loaded, registry):
    """entry id R -> the ids of the entries whose point takes R's registry row, in the catalogue's
    order (see above). Empty where there is no registry."""
    if not registry:
        return {}
    with_row = {str(r.get('entry'))[3:] for r in registry if not is_text(r.get(POINT))}
    own_row = {str(r.get('entry'))[3:] for r in registry}
    by_id = {e['id']: e for e in loaded}

    def names(entry):
        readings = entry.get('reading')
        return sorted(r.get('name') for r in readings if isinstance(r, dict)) \
            if isinstance(readings, list) and readings else None

    out = {}
    for e in loaded:
        ruling = e.get('ruling')
        if not isinstance(ruling, dict) or ruling.get('status') != 'unsettled' or 'default' in e \
                or e['id'] in own_row or several_points(e) or names(e) is None:
            continue
        rests = e.get('rests_on') if isinstance(e.get('rests_on'), list) else []
        found = [r[3:] for r in rests if is_text(r) and r.startswith('kk:') and r[3:] in with_row
                 and r[3:] in by_id and not several_points(by_id[r[3:]]) and names(by_id[r[3:]]) == names(e)]
        if len(found) == 1:
            out.setdefault(found[0], []).append(e['id'])
    return out


def lock_evidence(package):
    """({mutant: {'status', 'killer', 'control'}} for every [[run.mutation]] row of native/kink.lock,
    the set of controls with a document in its [compare] rows)."""
    data = load_toml_or_none(os.path.join(package, NATIVE, 'kink.lock')) or {}
    run = data.get('run') if isinstance(data.get('run'), dict) else {}
    rows = {m['id']: {'status': m.get('status'), 'killer': m.get('killer'), 'control': control_of(m.get('killer'))}
            for m in run.get('mutation', []) if isinstance(m, dict) and is_text(m.get('id'))}
    compare = data.get('compare') if isinstance(data.get('compare'), dict) else {}
    verdicts = compare.get('verdict') if isinstance(compare.get('verdict'), list) else []
    known = {control_of(v.get('program')) for v in verdicts if isinstance(v, dict)} - {None}
    return rows, known


def end_defaults_check(controls, decided, takers_at, lock, known, mutants, waiting=None, unmutated=None):
    """The END_DEFAULTS check over structured inputs: controls (control_end_defaults), decided
    (decided_parameters), takers_at ({(point, reading): [mutant]}, waived mutants out; every reading
    of the report is a key), lock and known (lock_evidence), mutants (MUTATIONS.toml's ids), waiting
    (expectation_waived_controls), unmutated (the (point, reading) pairs native/UNMUTATED.toml
    records). {'rows': [(control, parameter, reading, status, detail)], 'faults': [str]}."""
    rows, faults = [], []
    waiting = waiting or {}
    unmutated = unmutated or set()

    def alternatives(p, reading):
        points = decided[p].get('points') or [decided[p]['point']]
        return sorted({m for (pt, r), ms in takers_at.items() if pt in points and r != reading for m in ms})

    def recorded_others(p, reading):
        """The other readings at p's points, where each one is recorded in UNMUTATED.toml; [] else."""
        points = decided[p].get('points') or [decided[p]['point']]
        others = sorted({(pt, r) for (pt, r) in takers_at if pt in points and r != reading})
        return others if others and all(o in unmutated for o in others) else []

    alt_of = {}
    for p, d in decided.items():
        for m in alternatives(p, None if d['policy'] else d['readings'][0]):
            alt_of.setdefault(m, []).append(p)
    for c in sorted(controls):
        info = controls[c]
        for p, r in sorted(info['defaults'].items()):
            where = f'{c}: defaults {p} = {r}'
            if p not in decided:
                faults.append(f'{where}: {p} is no parameter an entry\'s [default] decides')
                continue
            policy = decided[p].get(POLICY_NAME) if decided[p]['policy'] else None
            if r in decided[p]['readings']:
                alts = alternatives(p, r)
            elif policy is not None and r == policy:
                # the policy itself (POLICY_NAME): every reading's takers at the point, as for (b)
                alts = alternatives(p, None)
            else:
                faults.append(f'{where}: {r} is not its default reading or a pick '
                              f'({", ".join(decided[p]["readings"])})'
                              + (f', nor its policy ({policy})' if policy is not None else ''))
                continue
            if not alts and c in waiting:
                rows.append((c, p, r, WAITING_TICKET,
                             f'no mutant takes another reading at kk:{decided[p]["point"]}, and kore.k answers '
                             f'{waiting[c] or "a ticket"} at the control (its expectation waiver)'))
                continue
            recorded = [] if alts else recorded_others(p, r)
            if recorded:
                rows.append((c, p, r, END_UNMUTATED,
                             'no in-place edit of kore.k takes another reading, each recorded in '
                             f'{UNMUTATED_FILE}: ' + ', '.join(f'kk:{pt}#{rd}' for pt, rd in recorded)))
                continue
            if not alts:
                faults.append(f'{where}: no mutant takes another reading at kk:{decided[p]["point"]}')
                continue
            own = [m for m in alts if m in lock and lock[m]['status'] == 'killed' and lock[m]['control'] == c]
            absent = [m for m in alts if m not in lock]
            if own:
                rows.append((c, p, r, HELD, ', '.join(f'{m} killed by {lock[m]["killer"]}' for m in own)))
            elif absent or c not in known:
                why = [f'no kink.lock row for {", ".join(absent)}'] if absent else []
                if c not in known:
                    why.append('the control has no document in kink.lock')
                rows.append((c, p, r, PENDING_RECORD, '; '.join(why)))
            elif any(lock[m]['status'] == 'killed' for m in alts):
                rows.append((c, p, r, UNATTESTED, ', '.join(
                    f'{m} killed by {lock[m]["killer"]}' for m in alts if lock[m]['status'] == 'killed')))
            else:
                faults.append(f'{where}: every alternative mutant survives in kink.lock ({", ".join(alts)})')
        for m, reason in sorted(info['spurious'].items()):
            if m not in mutants:
                faults.append(f'{c}: spurious {m}: no mutant of MUTATIONS.toml')
            elif m not in alt_of:
                faults.append(f'{c}: spurious {m}: no decided parameter\'s alternative mutant')
            elif not is_text(reason) or not reason.strip():
                faults.append(f'{c}: spurious {m}: no reason')
    for m in sorted(alt_of):
        rec = lock.get(m)
        if not rec or rec['status'] != 'killed' or rec['control'] is None:
            continue
        c = rec['control']
        info = controls.get(c, {'defaults': {}, 'spurious': {}})
        if m in info['spurious']:
            continue
        for p in alt_of[m]:
            if p not in info['defaults']:
                faults.append(f'{c}: kills {m} ({rec["killer"]}), an alternative mutant of the decided '
                              f'parameter {p}, and lists no defaults {p} and no spurious marker of it')
    return {'rows': rows, 'faults': faults}


def end_defaults_report(package, report):
    """end_defaults_check over the package's files and the readings report's takers."""
    waived = mutation_waivers(package)
    takers_at = {}
    for row in report['ids']:
        takers_at.setdefault((row['point'], row['reading']), []).extend(
            m for m in row['mutants'] if m not in waived)
    registry, _ = load_open_points(open_points_path(package))
    decided = decided_parameters(loaded_entries(package), registry)
    mutants = [m for m, _ in native_mutations(package)]
    lock, known = lock_evidence(package)
    records = set(report['unmutated']['records'])
    unmutated = {(row['point'], row['reading']) for row in report['ids'] if row['id'] in records}
    return end_defaults_check(control_end_defaults(package), decided, takers_at, lock, known, set(mutants),
                              expectation_waived_controls(package), unmutated)


def expectation_waived_controls(package):
    """control dir -> its ticket (None where it names none), for each `[[waiver]] check =
    "expectation"` of native/FLOW.toml whose program is a control's strict document,
    native/controls/<c>/kore-k.toml: the document its `defaults` stand for (END_DEFAULTS,
    WAITING_TICKET)."""
    data = load_toml_or_none(os.path.join(package, NATIVE, FLOW_FILE)) or {}
    rows = data.get('waiver') if isinstance(data.get('waiver'), list) else []
    out = {}
    for w in rows:
        if not isinstance(w, dict) or w.get('check') != 'expectation' or not is_text(w.get('program')):
            continue
        c = control_of(w['program'])
        if c is not None and w['program'] == f'{CONTROLS_DIR}{c}/kore-k.toml':
            out[c] = w['ticket'] if is_text(w.get('ticket')) else None
    return out


def status_class(status):
    """covered-by-default, covered-with-recorded, covered-by-mutant, recorded-no-mutation,
    covered-by-krs-case, distinguishing-control or uncovered: a status without
    its parenthesis."""
    return status.split('(', 1)[0]


# --- the ratchet (MUTCHECK-2): native/READINGS-BASELINE.toml --------------------------------------
# The committed baseline maps every reading id to its status class, an uncovered one with its gaps
# (GAPS, gap_value: one a string, several a list; a behind-ticket or point-ticket row with its node
# instead), and every evidence mutant to covered or uncovered. Compared with the report: a covered
# id (or evidence mutant) that is now uncovered is a regression, a fault of its own check
# (regressions, a8 RBSTATUS2), whatever the gap; an uncovered one the baseline does not hold, or
# holds with neither a gap nor a node, or with a gap of no form held_gaps reads, is a fault; a held
# gap other than the present one is a stale row (a node, the form before
# the gaps, is held as a gap is, until the writer rewrites it). An id the baseline holds that the
# catalogue no longer has, an id now covered that the baseline holds uncovered, and a covered id it
# does not hold are stale rows, never faults. recorded-no-mutation is a class of its own (a8): a
# change to it, and a recorded id the baseline does not hold, is a fault, since a record takes an id
# out of the uncovered count by hand; so is a change from it to anything but covered-by-mutant (its
# record dropped and its reading not killed, or a mutant that takes it surviving). covered-with-
# recorded is a covered class like the others, and so is covered-by-krs-case (a frontend id, a8
# FRONTCOV); distinguishing-control is not (2026-11-28): a covered id that is now a distinguishing
# control is a fault. not-distinguishable is no status since FRONTCOV-4 (a8, 2026-11-28: a reading
# no input tells from a family's member is that member, a relation); a baseline that holds it is
# compared as for any class. The faults fail the run only where the baseline's
# `strict` is true (a8 sets it once the KD slices finish); otherwise each is printed and the run
# goes on. The [code_mutant] rows (CODE_MUTANT, a8, 2026-12-01) are checked by code_mutant_check: a
# malformed row, one that names no mutation, or a ticket killer kink.lock does not back, fails the
# run as a behind-ticket row's fault does; a droppable row (a kill recorded at a program not
# expected to answer a ticket of the row) is a stale row, which the writer keeps: it is dropped by
# hand once the kill is read to be one by value. The writer keeps what is edited by hand (a8's
# ruling 3 on READINGS2, 2026-12-01): an uncovered row's node (`waits_on`) beside its derived gap,
# and every comment below the header, in front of the row it stood before (hand_comments).


def load_baseline(package):
    """The baseline's table, None where there is no file."""
    return load_toml_or_none(os.path.join(package, NATIVE, BASELINE_FILE))


def hand_comments(text):
    """The comments edited by hand in a baseline's text (a8's ruling 3 on READINGS2): table name ->
    [(anchor, lines)], in the file's order, each block of comment lines below the first table
    header with the key of the row that follows it in its table (tomllib reads the row's line), or
    None where the table ends first. The writer's own header, above the first table, is not one.
    The lines are kept as written, unread."""
    out, table, block = {}, None, []
    for line in (text or '').splitlines():
        stripped = line.strip()
        if stripped.startswith('['):
            if table is not None and block:
                out.setdefault(table, []).append((None, block))
            table, block = stripped.strip('[]').strip(), []
        elif table is None or not stripped:
            continue
        elif stripped.startswith('#'):
            block.append(line)
        elif block:
            try:
                keys = list(tomllib.loads(line))
            except tomllib.TOMLDecodeError:
                keys = []
            out.setdefault(table, []).append((keys[0] if len(keys) == 1 else None, block))
            block = []
    if table is not None and block:
        out.setdefault(table, []).append((None, block))
    return out


def placed_comments(blocks, keys):
    """(before, tail) of a table's hand comment blocks (hand_comments) against the keys it is
    written with: before, key -> the lines written in front of it; tail, the lines written after
    the table's last row. A block stands before its row; one whose row is gone stands where that
    row stood, before the next key in order (the table's end where none follows), never dropped."""
    before, tail = {}, []
    ordered = sorted(keys)
    for anchor, lines in blocks or []:
        if anchor is None:
            tail += lines
            continue
        at = anchor if anchor in keys else next((k for k in ordered if k > anchor), None)
        if at is None:
            tail += lines
        else:
            before.setdefault(at, []).extend(lines)
    return before, tail


def baseline_text(report, old, old_text=None):
    """The baseline for `report`, keeping `strict` and each behind-ticket and point-ticket row from
    `old` (the report carries them); every other uncovered id is written with its gaps, derived,
    and with the node (`waits_on`) `old` held for it, edited by hand (a8's ruling 3 on READINGS2).
    The hand comments of `old_text` (hand_comments) are kept in front of their rows. A regression
    (regressions: covered in `old`, uncovered now) keeps its covered row, reading id or evidence
    mutant, so that the ratchet only shrinks: the writer never lowers it."""
    old = old or {}
    strict = old.get('strict') is True
    kept = regressions(report, old)
    comments = hand_comments(old_text)
    held = old.get('reading') if isinstance(old.get('reading'), dict) else {}
    lines = [
        '# The ratchet of the readings coverage (MUTCHECK-2, k-rust-a8, graph v75), written by',
        '# `python3 -I tools/check.py --readings-baseline` and compared by every run of check.py',
        '# (tools/check.py, "the ratchet"). [reading] maps each reading id to its status class',
        '# (covered-by-default, covered-with-recorded, covered-by-mutant, recorded-no-mutation,',
        '# covered-by-krs-case, distinguishing-control, uncovered). An uncovered id carries its gap,',
        '# what it is missing, derived by the writer from MUTATIONS.toml, kink.lock, FLOW.toml,',
        '# DEFAULTS.toml and FRONTEND-TESTS.toml (a8, RBSTATUS): no-mutant (no mutation takes the',
        '# reading, or at a default an alternative of its point: write one), kill-unrecorded (a',
        '# mutation takes it and kink.lock records no kill: the next record), waived (a FLOW.toml',
        '# mutation waiver carries the survivor: its ticket), no-citing-rule (a default or policy',
        '# no DEFAULTS.toml row cites), pick-without-control, no-krs-control (a frontend id) or',
        '# alias-without-target; an id missing several carries them all, a list in that order',
        '# (RBSTATUS2), and the node of the goal graph it waits on (waits_on) where one was written',
        '# by hand: the writer keeps it, and keeps every comment below this header in front of its',
        '# row (a8, READINGS2). An uncovered id kore.k never reaches, a construct ticket answering',
        '# first, carries instead waits_on (the node of the goal graph), behind_ticket (the tickets)',
        '# and reason, edited by hand and kept by the writer, and is counted apart inside the',
        '# uncovered ids; a point-ticket row carries point_ticket in place of behind_ticket.',
        '# [evidence] maps each evidence mutant to covered (killed) or uncovered. A covered id or',
        '# evidence mutant that becomes uncovered is a regression, whatever its gap; the writer keeps',
        '# its covered row, so the ratchet only shrinks. A change to recorded-no-mutation',
        '# (native/UNMUTATED.toml), or from it to anything but covered-by-mutant, fails, and so does',
        '# an uncovered id this file does not hold; a gap that differs from the present one is a',
        '# stale row. The run fails for these only where strict is true; until then each is printed.',
        '# [code_mutant] (a8, 2026-12-01) maps a mutant owed a value killer (a mutation of',
        '# MUTATIONS.toml whose only kill today is a ticket answer, no kill by meaning: a ticket is',
        '# never a kill, against a value, a refusal or another ticket; mostly a code mutant, which',
        '# takes no reading and is no evidence mutant) to status "uncovered", behind_ticket (the',
        '# tickets) and reason (the measured answers, the killer owed), edited by hand and kept by the',
        '# writer. A tabled mutant kills nothing: its recorded kills cover no reading and no evidence',
        '# row. ticket_killers is accepted only where kink.lock holds the mutant\'s own answer there',
        '# as one of the tickets, which its run rows do not yet record (a8, READINGS2 ruling 1). A',
        '# kill kink.lock records at a program not expected to answer one of the tickets (a FLOW.toml',
        '# expectation waiver) may be the first value kill, at which the row leaves the table: it is',
        '# reported droppable and kept; read the answer there, then drop the row by hand.',
        f'strict = {"true" if strict else "false"}',
        '',
        '[reading]',
    ]
    before, tail = placed_comments(comments.get('reading'), {r['id'] for r in report['ids']})
    for row in sorted(report['ids'], key=lambda r: r['id']):
        lines += before.get(row['id'], [])
        cls = status_class(row['status'])
        if row['id'] in kept['ids']:
            cls = kept['ids'][row['id']]
        value = f'status = {json.dumps(cls)}'
        old_row = held.get(row['id']) if isinstance(held.get(row['id']), dict) else {}
        node = old_row.get('waits_on')
        if cls == UNCOVERED and BEHIND_TICKET in row:
            # a behind-ticket row keeps its node, its tickets and its reason
            b = row[BEHIND_TICKET]
            value += (f', waits_on = {json.dumps(b["node"])}, {BEHIND_TICKET} = '
                      f'[{", ".join(json.dumps(t) for t in b["tickets"])}], reason = {json.dumps(b["reason"])}')
        elif cls == UNCOVERED and POINT_TICKET in row:
            # a point-ticket row keeps its node, its tickets and its reason
            p = row[POINT_TICKET]
            value += (f', waits_on = {json.dumps(p["node"])}, {POINT_TICKET} = '
                      f'[{", ".join(json.dumps(t) for t in p["tickets"])}], reason = {json.dumps(p["reason"])}')
        elif cls == UNCOVERED:
            # a node edited by hand stays beside the derived gap (a8's ruling 3 on READINGS2)
            if is_text(node) and node != UNASSIGNED:
                value += f', waits_on = {json.dumps(node)}'
            value += f', {GAP} = {json.dumps(gap_value(row[GAP]))}'
        lines.append(f'{json.dumps(row["id"])} = {{ {value} }}')
    lines += tail
    lines += ['', '[evidence]']
    before, tail = placed_comments(comments.get('evidence'), set(report['evidence_mutants']))
    for mid, ev in sorted(report['evidence_mutants'].items()):
        lines += before.get(mid, [])
        status = COVERED if mid in kept['evidence'] else ev['status']
        lines.append(f'{json.dumps(mid)} = {{ status = {json.dumps(status)} }}')
    lines += tail
    # a mutant owed a value killer keeps its row, a droppable one too (code_mutant_check): kink.lock
    # does not say what the mutant answered, so whether a kill is by value is read by hand
    lines += ['', f'[{CODE_MUTANT}]']
    before, tail = placed_comments(comments.get(CODE_MUTANT), set(report[CODE_MUTANT]['kept']))
    for mid, row in sorted(report[CODE_MUTANT]['kept'].items()):
        lines += before.get(mid, [])
        value = (f'status = {json.dumps(UNCOVERED)}, {BEHIND_TICKET} = '
                 f'[{", ".join(json.dumps(t) for t in row["tickets"])}], reason = {json.dumps(row["reason"])}')
        if row[TICKET_KILLERS]:
            value += f', {TICKET_KILLERS} = [{", ".join(json.dumps(k) for k in row[TICKET_KILLERS])}]'
        lines.append(f'{json.dumps(mid)} = {{ {value} }}')
    lines += tail
    return '\n'.join(lines) + '\n'


def gaps_word(gaps):
    """A row's gaps in a line: `a` for one, `a+b` for several."""
    return '+'.join(gaps)


def gaps_text(report):
    """`N <gap>, ...` of a report's gap counts, in GAPS's order, and how many ids are counted under
    several; `none` where there are none."""
    text = ', '.join(f'{n} {g}' for g, n in report['gaps'].items()) or 'none'
    several = report.get('gaps_several', 0)
    return text + (f' ({several} ids with several, counted under each)' if several else '')


def write_baseline(package):
    report = reading_coverage(package)
    code = report[CODE_MUTANT]
    if code['faults']:
        # a hand row the writer cannot keep is never dropped in silence: fix it first
        for f in code['faults']:
            print(f'readings baseline: FAIL {f}')
        print(f'readings baseline: not written: {len(code["faults"])} faults of [{CODE_MUTANT}]')
        return 1
    old = load_baseline(package)
    path = os.path.join(package, NATIVE, BASELINE_FILE)
    old_text = None
    if os.path.exists(path):
        with open(path) as f:
            old_text = f.read()
    text = baseline_text(report, old, old_text)
    with open(path, 'w') as f:
        f.write(text)
    kept = regression_faults(regressions(report, old))
    print(f'readings baseline: wrote {os.path.join(NATIVE, BASELINE_FILE)}: {len(report["ids"])} reading ids, '
          f'{len(report["evidence_mutants"])} evidence mutants, {len(code["kept"])} mutants owed a value '
          f'killer; uncovered by gap: {gaps_text(report)}'
          + (f'; {len(kept)} regressions kept covered (the ratchet only shrinks): {"; ".join(kept)}'
             if kept else '')
          + (f'; droppable [{CODE_MUTANT}] rows, kept (a kill recorded by no ticket killer: read it, '
             f'then drop the row by hand if by value): {", ".join(sorted(code["droppable"]))}'
             if code['droppable'] else ''))
    return 0


def ratchet(report, baseline):
    """{'strict', 'faults', 'stale', 'regressions'} of the report against the baseline (None: no
    baseline, which gives no strictness and one stale line); `regressions` is regression_faults'
    lines, the check of its own (regressions), which the ratchet's faults leave out."""
    if baseline is None:
        return {'strict': False, 'faults': [], 'stale': [f'no baseline: native/{BASELINE_FILE}'],
                'regressions': []}
    strict = baseline.get('strict') is True
    held = baseline.get('reading') if isinstance(baseline.get('reading'), dict) else {}
    faults, stale = [], []
    now = {r['id']: status_class(r['status']) for r in report['ids']}
    now_rows = {r['id']: r for r in report['ids']}
    for i, cls in sorted(now.items()):
        old = held.get(i) if isinstance(held.get(i), dict) else None
        was = old.get('status') if old else None
        if cls == UNCOVERED:
            gap = now_rows[i].get(GAP)
            ticketed = BEHIND_TICKET in now_rows[i] or POINT_TICKET in now_rows[i]
            if old is None:
                faults.append(f'{i}: uncovered and not in the baseline '
                              f'(check.py --readings-baseline writes it with its gap, {gaps_word(gap)})')
            elif was == RECORDED_NO_MUTATION:
                faults.append(f'{i}: {was} in the baseline, uncovered now: '
                              + (f'a mutant that takes it survives ({", ".join(now_rows[i]["mutants"])})'
                                 if now_rows[i]['mutants'] else 'its record is dropped and no mutant kills it'))
            elif was in COVERED_CLASSES:
                # covered in the baseline, uncovered now: a regression, the check of its own
                # (regressions), whatever the gap
                pass
            elif was != UNCOVERED:
                faults.append(f'{i}: {was} in the baseline, uncovered now')
            elif GAP in old:
                # a gap is derived: one that differs from the present one is stale, the writer's to
                # rewrite; one of no form the writer writes is a fault
                gaps = held_gaps(old[GAP])
                if gaps is None:
                    faults.append(f'{i}: gap {json.dumps(old[GAP])} in the baseline is no gap and no list of '
                                  f'two or more distinct gaps in their order ({", ".join(GAPS)})')
                elif gaps != gap and not ticketed:
                    stale.append(f'{i}: uncovered, gap {gaps_word(gaps)} in the baseline, {gaps_word(gap)} now')
            elif not is_text(old.get('waits_on')) or old['waits_on'] == UNASSIGNED:
                # a hand node (the form before the gaps, a8 RBSTATUS) is held as a gap is, until the
                # writer puts the gap in its place
                faults.append(f'{i}: {NO_NODE}')
        elif (cls in (RECORDED_NO_MUTATION, EQUIVALENT) and was != cls) or (
                was == RECORDED_NO_MUTATION and cls not in (was, COVERED_BY_MUTANT)) or (
                was == EQUIVALENT and cls != was):
            # equivalent, like recorded-no-mutation, takes an id out of the uncovered count by hand
            faults.append(f'{i}: {cls} and not in the baseline' if was is None
                          else f'{i}: {was} in the baseline, {cls} now')
        elif was in COVERED_CLASSES and cls == DISTINGUISHING_CONTROL:
            faults.append(f'{i}: {cls} and not in the baseline' if was is None
                          else f'{i}: {was} in the baseline, {cls} now')
        elif was != cls:
            stale.append(f'{i}: {was or "not in the baseline"}, {cls} now')
    stale += [f'{i}: in the baseline, no reading id of the catalogue' for i in sorted(set(held) - set(now))]
    evidence = baseline.get('evidence') if isinstance(baseline.get('evidence'), dict) else {}
    for mid, ev in sorted(report['evidence_mutants'].items()):
        old = evidence.get(mid) if isinstance(evidence.get(mid), dict) else None
        was = old.get('status') if old else None
        if ev['status'] == UNCOVERED and was == COVERED:
            # a regression, the check of its own (regressions)
            pass
        elif ev['status'] == UNCOVERED and was != UNCOVERED:
            faults.append(f'evidence mutant {mid}: '
                          + ('uncovered and not in the baseline' if was is None else f'{was} in the baseline, uncovered now'))
        elif ev['status'] != was:
            stale.append(f'evidence mutant {mid}: {was or "not in the baseline"}, {ev["status"]} now')
    stale += [f'evidence mutant {m}: in the baseline, no evidence mutant'
              for m in sorted(set(evidence) - set(report['evidence_mutants']))]
    stale += [f'code mutant {m}: droppable: native/kink.lock records a kill by no ticket killer of its '
              f'[{CODE_MUTANT}] row ({", ".join(k)}); drop the row by hand if it is by value'
              for m, k in sorted(report.get(CODE_MUTANT, {}).get('droppable', {}).items())]
    return {'strict': strict, 'faults': faults, 'stale': stale,
            'regressions': regression_faults(regressions(report, baseline))}


def regressions(report, baseline):
    """The regressions of the report against the committed baseline (a8, RBSTATUS2, 2026-11-30):
    {'ids': reading id -> its baseline class, 'evidence': [evidence mutant, ...]}, each reading id
    the baseline holds in a covered class (COVERED_CLASSES) that is uncovered now, and each evidence
    mutant it holds covered that is uncovered now. A check of its own, beside the ratchet: it reads
    no gap, a ticket or a node, so what an uncovered id is missing never excuses one. The ratchet
    only shrinks: each is a fault, and the baseline writer keeps its row covered (baseline_text)."""
    held = (baseline or {}).get('reading')
    held = held if isinstance(held, dict) else {}
    ids = {}
    for row in report['ids']:
        old = held.get(row['id'])
        was = old.get('status') if isinstance(old, dict) else None
        if was in COVERED_CLASSES and status_class(row['status']) == UNCOVERED:
            ids[row['id']] = was
    evidence = (baseline or {}).get('evidence')
    evidence = evidence if isinstance(evidence, dict) else {}
    ev_ids = [mid for mid, ev in sorted(report['evidence_mutants'].items())
              if ev['status'] == UNCOVERED and isinstance(evidence.get(mid), dict)
              and evidence[mid].get('status') == COVERED]
    return {'ids': dict(sorted(ids.items())), 'evidence': ev_ids}


def regression_faults(found):
    """The fault lines of regressions(): one per reading id and per evidence mutant."""
    return ([f'{i}: {was} in the baseline, uncovered now' for i, was in found['ids'].items()]
            + [f'evidence mutant {m}: {COVERED} in the baseline, uncovered now' for m in found['evidence']])


def readings_fail(report, verdict):
    """Whether the readings fail the run: a PREMCHECK fault, an UNMUTATED.toml fault, a
    FRONTEND-TESTS.toml fault, or, under `strict`, a ratchet fault or a regression."""
    return (bool(report['premcheck']['faults']) or bool(report['unmutated']['faults'])
            or bool(report['behind_ticket']['faults']) or bool(report[CODE_MUTANT]['faults'])
            or bool(report['point_ticket']['faults']) or bool(report['equivalent']['faults'])
            or bool(report['frontend']['faults'])
            or (verdict['strict'] and bool(verdict['faults'] or verdict.get('regressions'))))


def readings_lines(report, verdict):
    """The run's lines of the readings coverage, PREMCHECK and the ratchet."""
    c = report['counts']
    mode = 'strict' if verdict['strict'] else 'report only'
    prem = report['premcheck']
    behind = report['behind_ticket']
    points = report['point_ticket']
    parts = [f'{n} behind {node}' for node, n in behind['nodes'].items()]
    if points['ids']:
        parts.append(f'{len(points["ids"])} point-ticket under {points["node"]}')
    of_which = ', of which ' + ', '.join(parts) if parts else ''
    equivalent = report['equivalent']
    frontend = report['frontend']
    # the readings line is kore.k's coverage: the frontend ids are counted on their own line
    lines = [f'readings: {len(report["ids"]) - len(frontend["ids"])} reading ids, {c[COVERED_BY_DEFAULT]} covered-by-default, '
             f'{c[COVERED_WITH_RECORDED]} covered-with-recorded, '
             f'{c[COVERED_BY_MUTANT]} covered-by-mutant, {c[RECORDED_NO_MUTATION]} recorded-no-mutation, '
             + (f'{len(equivalent["ids"])} {EQUIVALENT}, ' if equivalent['ids'] else '')
             + f'{c[UNCOVERED]} uncovered{of_which}; '
             f'{len(report["evidence_mutants"])} evidence mutants; '
             f'{len(report["mismatched_taken_names"])} -taken mutant names off the rule '
             '(check.py --readings-report)']
    lines.append(f'readings gaps of the uncovered ids: {gaps_text(report)}; '
                 f'{report["gaps_ticketed"]} behind or at a ticket, apart '
                 '(what each is missing, derived; check.py, GAPS)')
    lines.append('readings families of the uncovered ids: '
                 + (', '.join(f'{f} {n}' for f, n in report['families'].items()) or 'none')
                 + " (each entry's family)")
    lines.append('readings premise families of the uncovered ids: '
                 + (', '.join(f'{f} {n}' for f, n in report['premise_families'].items()) or 'none')
                 + ' (native/PREMISES.toml, by the mutants at each point)')
    lines += [f'premcheck: FAIL {f}' for f in prem['faults']]
    lines += [f'premcheck: pending: {at}: its row waits on pending registry row {parameter} ({PENDING_SOURCE}); '
              'not a fault, not covered' for at, parameter in prem['pending'].items()]
    lines.append(f'premcheck: {len(prem["cites"])} defaults and {len(prem["policies"])} policies '
                 'cited by a kore.k choice rule '
                 f'(native/{DEFAULTS_FILE}), {len(prem["pending"])} rows pending a registry row, '
                 f'{len(prem["decided_without_row"])} decided registry rows '
                 f'with no citation, {len(prem["faults"])} faults; '
                 f'{len(prem["exempt"])} decided rows exempt (native/{EXEMPT_FILE}'
                 + ''.join(f', {n} {cls}' for cls in EXEMPT_CLASSES
                           for n in [sum(1 for e in prem['exempt'].values() if e['class'] == cls)] if n)
                 + ')')
    unmutated = report['unmutated']
    lines += [f'unmutated: FAIL {f}' for f in unmutated['faults']]
    lines.append(f'unmutated: {len(unmutated["records"])} readings recorded with no mutation '
                 f'(native/{UNMUTATED_FILE}), {len(unmutated["faults"])} faults')
    lines += [f'behind-ticket: FAIL {f}' for f in behind['faults']]
    lines.append(f'behind-ticket: {behind["count"]} uncovered readings behind a ticket'
                 + ''.join(f', {n} behind {node}' for node, n in behind['nodes'].items())
                 + f' (native/{BASELINE_FILE}), {len(behind["faults"])} faults')
    lines += [f'point-ticket: FAIL {f}' for f in points['faults']]
    lines.append(f'point-ticket: {len(points["ids"])} uncovered readings of decided points kore.k answers by a '
                 f'ticket, under the defaults gap {points["node"]} (native/{BASELINE_FILE}): '
                 + (', '.join(points['ids']) or 'none') + f'; {len(points["faults"])} faults')
    code = report[CODE_MUTANT]
    lines += [f'code-mutant: FAIL {f}' for f in code['faults']]
    lines += [f'code-mutant: droppable: {m}: native/kink.lock records a kill by no ticket killer ({", ".join(k)})'
              for m, k in sorted(code['droppable'].items())]
    lines.append(f'code-mutant: {code["count"]} code mutants (no reading taken, no evidence mutant), '
                 f'{code["killed"]} killed in native/kink.lock; {len(code["rows"])} owed a value killer '
                 f'(native/{BASELINE_FILE} [{CODE_MUTANT}]): '
                 + (', '.join(f'{m} ({", ".join(r["tickets"])})' for m, r in code['rows'].items()) or 'none')
                 + f'; {len(code["droppable"])} droppable, {len(code["faults"])} faults')
    lines += [f'{EQUIVALENT}: FAIL {f}' for f in equivalent['faults']]
    lines.append(f'{EQUIVALENT}: {len(equivalent["ids"])} readings at points of no kore.k choice '
                 f'(native/{EQUIVALENT_FILE}): ' + (', '.join(equivalent['ids']) or 'none')
                 + f'; {len(equivalent["faults"])} faults')
    lines += [f'frontend: FAIL {f}' for f in frontend['faults']]
    fc = frontend['counts']
    members = sum(len(f['members']) for f in frontend['families'].values())
    lines.append(f'frontend: {len(frontend["ids"])} frontend ids: {fc[COVERED_BY_KRS_CASE]} covered, '
                 f'{fc[DISTINGUISHING_CONTROL]} with a distinguishing control, {fc[UNCOVERED]} with no control '
                 f'({FRONTEND_FILE}); {len(frontend["families"])} families of {members} members, '
                 f'{len(frontend["relations"])} of them a reading; '
                 f'{len(frontend["evidence"])} evidence mutants, uncovered ({NO_KRS_KILL}); '
                 f'{len(frontend["faults"])} faults')
    word = 'FAIL' if verdict['strict'] else 'would fail'
    # report only, an uncovered id with no node is counted, not listed (--readings-report lists it)
    nodeless = [f for f in verdict['faults'] if f.endswith(NO_NODE)]
    shown = verdict['faults'] if verdict['strict'] else [f for f in verdict['faults'] if f not in nodeless]
    regressed = verdict.get('regressions', [])
    lines += [f'readings regressions: {word}: {f}' for f in regressed]
    lines.append(f'readings regressions: {mode}: {len(regressed)} covered in native/{BASELINE_FILE}, '
                 'uncovered now, whatever the gap (a fault each; the ratchet only shrinks, and '
                 'check.py --readings-baseline keeps their covered rows)')
    lines += [f'readings ratchet: {word}: {f}' for f in shown]
    lines.append(f'readings ratchet: {mode}: {len(verdict["faults"])} faults ({len(nodeless)} uncovered ids '
                 f'with no gap and no node), {len(verdict["stale"])} stale rows (native/{BASELINE_FILE}; '
                 'check.py --readings-baseline rewrites it)')
    return lines


def print_mutant_names(ids, package):
    """One line per reading id: `ID NAME`, the mutant name it derives; exit 1 when an id is no reading
    id of the catalogue (reading_ids), which is checked by composing the entry's ids, never by
    reading the id apart."""
    known = {}
    for d in entries_of(package):
        entry, _ = load(d)
        if entry is not None and is_text(entry.get('id')):
            several = several_points(entry)
            for hypothesis, point_name, reading in reading_ids(entry):
                point = point_name.split('/', 1)[1] if several else None
                known[hypothesis] = mutant_name(entry['id'], reading, point)
    bad = 0
    for i in ids:
        if i in known:
            print(f'{i} {known[i]}')
        else:
            print(f'{i}: is no reading id of the catalogue (check.py --reading-ids)', file=sys.stderr)
            bad += 1
    return 1 if bad else 0


def evidence_of(directory):
    """The entry's evidence.json, or None."""
    path = os.path.join(directory, 'evidence.json')
    return read_json(path) if os.path.exists(path) else None


def record_faults(entry, directory, ev):
    """(schema faults, stale hashes) of the evidence against entry.toml and the entry's files."""
    schema, stale = [], []
    status = entry['ruling']['status']
    files = entry['text'].get('files', [])
    inputs = {f: sha(os.path.join(directory, f)) for f in files}
    inputs['answer'] = answer_hash(entry)
    recorded = ev.get('inputs') or {}
    for k in sorted(set(inputs) | set(recorded)):
        if inputs.get(k) != recorded.get(k):
            stale.append(f'{k} changed since evidence.json')
    kompile, declared = ev.get('kompile'), entry['text']['kompile']
    if declared == 'not-run':
        if kompile is not None:
            schema.append('text.kompile is not-run and evidence.json records a kompile run')
    elif kompile is None:
        stale.append('evidence.json records no kompile run')
    else:
        if (kompile.get('exit') == 0) != (declared == 'accepts'):
            schema.append(f'text.kompile is {declared} and kompile exited {kompile.get("exit")}')
        if kompile.get('kore.txt') is not None:
            path = os.path.join(directory, 'kore.txt')
            if not os.path.exists(path) or sha(path) != kompile['kore.txt']:
                stale.append('kore.txt changed since evidence.json')
    if entry['kind'] == 'case':
        canon = ev.get('ruling_canonical') or {}
        if status == 'settled' and not is_texts(canon.get('settled')):
            stale.append('evidence.json has no canonical text of the ruling')
        if status == 'unsettled':
            for r in entry['reading']:
                # a case alias holds its finals and has their canonical text as a reading has; an
                # alias without them has none (SCHEMA.md 2.4, "A reading alias")
                if 'answer' not in r and (not is_alias(r) or any(k in r for k in ALIAS_FINALS)) \
                        and not is_texts((canon.get('readings') or {}).get(r['name'])):
                    stale.append(f'evidence.json has no canonical text of reading {r["name"]}')
    return schema, stale


def observe_faults(entry, directory):
    out = []
    for o in entry.get('observe', []):
        path = os.path.join(directory, o['file'])
        content = read_text(path) if os.path.exists(path) else None
        if content is None:
            out.append(f'observe: no {o["file"]}')
        elif 'contains' in o and o['contains'] not in content:
            out.append(f'observe: {o["file"]} does not contain {o["contains"]!r}')
        elif 'absent' in o and o['absent'] in content:
            out.append(f'observe: {o["file"]} contains {o["absent"]!r}')
    return out


def shown(res):
    if 'finals' in res:
        return json.dumps(res['finals'])
    if 'refused' in res:
        return f'refused({res["refused"]})'
    return 'error: ' + str(res.get('error', ''))


def refusal_reasons(entry, index=None):
    """The reasons of kore.k's refusals (tools/korek.py, REFUSALS) that name the open point of an
    unsettled entry the case rests on: a refusal by one says the text leaves that point open, which
    an unsettled ruling is. With `index`, only entries it holds as unsettled count."""
    rests = [r for r in entry.get('rests_on') or [] if isinstance(r, str)]
    if index is not None:
        rests = [r for r in rests if index.get(r[3:]) == 'unsettled']
    return sorted(w for w, covers in korek.REFUSALS.items() if any(r in covers for r in rests))


def reading_mark(entry, name):
    """What a reading mark names for the reading `name` of an unsettled case: the name itself, and for
    a case alias its target's full reading id with the alias's name after `via`
    (`<target id>:via:<name>`), since a reading is cited by its id (SCHEMA.md 2.4, "A reading alias")."""
    for r in entry.get('reading') or []:
        if is_alias(r) and r.get('name') == name and isinstance(r[SAME_AS], str):
            return f'{r[SAME_AS]}:via:{name}'
    return name


def compare(entry, ev, live):
    """(failures, marks, the implementations that differ as recorded) of each implementation's
    result against the ruling. `live` is kore.k's result of now ({'finals': [...]} or
    {'error': ...}), or None when it was not run."""
    status = entry['ruling']['status']
    dispositions = {d['implementation']: d['is'] for d in entry.get('disposition', [])}
    results = dict(ev.get('implementations') or {})
    bad, marks, differing = [], [], []

    unsupported = status != 'settled' and entry['ruling'].get('interpreter') == UNSUPPORTED
    if unsupported:
        live = None
        marks.append(f'{INTERPRETER}:unsupported:{entry["ruling"]["unsupported_ticket"]}')
    elif status != 'settled' and entry['ruling'].get('interpreter') == NOT_RUN:
        # nothing kore.k computes is recorded: a result passed or stored is not compared
        live = None
        results.pop(INTERPRETER, None)
        marks.append(f'{INTERPRETER}:{NOT_RUN}')
    if live is not None:
        results[INTERPRETER] = live
    for impl in sorted(set(dispositions) - set(results)):
        if impl != INTERPRETER or live is not None:
            bad.append(f'a disposition names {impl}, of which no result is recorded')
    canon = ev.get('ruling_canonical') or {}
    if status == 'settled':
        ruled = sorted(canon['settled'])
        for impl, res in sorted(results.items()):
            equal = 'finals' in res and sorted(res['finals']) == ruled
            if impl in dispositions:
                if equal:
                    bad.append(f'a disposition names {impl}, whose result is the ruling')
                else:
                    marks.append(f'{impl}:differs')
                    differing.append(impl)
            elif equal:
                marks.append(f'{impl}:=')
            else:
                bad.append(f'{impl}={shown(res)} is not the ruling and no disposition names {impl}')
        return bad, marks, differing

    readings = {n: sorted(f) for n, f in (canon.get('readings') or {}).items()}
    interp = entry['ruling'].get('interpreter')
    for impl, res in sorted(results.items()):
        finals = sorted(res['finals']) if 'finals' in res else None
        equal_to = [n for n, f in readings.items() if finals == f]
        how = dispositions.get(impl)
        if how is None and impl == INTERPRETER and interp == REFUSED:
            reasons = refusal_reasons(entry)
            if res.get('refused') in reasons:
                marks.append(f'{impl}:refused:{res["refused"]}')
            else:
                bad.append(f'{impl}={shown(res)} is not a refusal for the open point of the entry the case '
                           f'rests on ({", ".join(reasons) or "none"}), which interpreter = "refused" names')
        elif how is None and impl == INTERPRETER:
            if 'refused' in res:
                bad.append(f'{impl}={shown(res)} is no reading, and interpreter is not "refused"')
            elif interp in readings and finals != readings[interp]:
                bad.append(f'{impl}={shown(res)} is not the reading {interp}, which interpreter names')
            else:
                marks.append(f'{impl}:reading:{reading_mark(entry, interp)}')
        elif how is None:
            if equal_to:
                marks.append(f'{impl}:reading:{reading_mark(entry, equal_to[0])}')
            else:
                bad.append(f'{impl}={shown(res)} is no reading and no disposition names {impl}')
        elif how == 'difference':
            if equal_to:
                bad.append(f'a disposition names {impl} a difference, and its result is the reading {equal_to[0]}')
            else:
                marks.append(f'{impl}:differs')
                differing.append(impl)
        elif how.startswith('coincides:'):
            name = how.partition(':')[2]
            if name in readings and finals == readings[name]:
                marks.append(f'{impl}:{how}')
                differing.append(impl)
            else:
                bad.append(f'{impl}={shown(res)} does not equal the finals of {name}, with which its '
                           'disposition says it coincides')
        else:
            marks.append(f'{impl}:{how}')
    return bad, marks, differing


def load(directory):
    """(entry, None) or (None, the parse fault)."""
    path = os.path.join(directory, 'entry.toml')
    if not os.path.exists(path):
        return None, 'no entry.toml'
    try:
        with open(path, 'rb') as f:
            return tomllib.load(f), None
    except tomllib.TOMLDecodeError as err:
        return None, f'entry.toml does not parse: {err}'


def check_entry(directory, index, live=None, open_points=None, parameters=None, pending=None,
                family_required=False):
    """Judge one entry. Returns (passes, line, status, the implementations that differ as recorded).
    `open_points` is KCore's registry rows, None where the registry rule is skipped; `parameters`
    gives the entries that name each parameter (parameters_of), None where not checked; `pending`
    is the names of krust's pending registry rows, None where not read; `family_required` whether
    the entry must carry a family (families_required)."""
    cid = os.path.basename(directory)
    entry, fault = load(directory)
    if entry is None:
        return False, f'{cid}: FAIL schema: {fault}', None, []
    faults = schema_faults(entry, directory, index, parameters, family_required)
    if faults:
        return False, f'{cid}: FAIL schema: ' + '; '.join(faults), None, []
    status = entry['ruling']['status']
    if open_points is not None:
        disagreements = (open_point_faults(entry, open_points, pending)
                         + default_end_registry_faults(entry, open_points, pending)
                         + alias_registry_faults(entry, open_points)
                         + reading_value_faults(entry, open_points)
                         + registry_reading_faults(entry, open_points))
        if disagreements:
            return False, f'{cid}: FAIL registry: ' + '; '.join(disagreements), status, []
    ev = evidence_of(directory)
    if ev is None:
        return False, f'{cid}: FAIL stale: no evidence.json; run tools/case.py {cid}', status, []
    schema, stale = record_faults(entry, directory, ev)
    schema += observe_faults(entry, directory)
    if schema:
        return False, f'{cid}: FAIL schema: ' + '; '.join(schema), status, []
    if stale:
        return False, f'{cid}: FAIL stale: ' + '; '.join(stale) + f'; run tools/case.py {cid}', status, []
    if entry['kind'] != 'case':
        return True, f'{cid}: ok {status}', status, []
    bad, marks, differing = compare(entry, ev, live)
    if bad:
        return False, f'{cid}: FAIL differs: ' + '; '.join(bad), status, differing
    return True, f'{cid}: ok {status}' + ''.join(' ' + m for m in marks), status, differing


def is_unsupported(directory):
    """Whether the entry's interpreter is "unsupported" or "not-run": kore.k is not run on it. At
    "not-run" the field states that no run is recorded, and the first run of kore.k replaces it with
    what that run computes (SCHEMA.md 2.2), a change of the entry this script does not make."""
    entry, _ = load(directory)
    ruling = (entry or {}).get('ruling')
    return isinstance(ruling, dict) and ruling.get('interpreter') in UNCOMPARED


def entries_of(package):
    out = []
    for sub in KIND_DIR.values():
        root = os.path.join(package, sub)
        if os.path.isdir(root):
            out += [os.path.join(root, d) for d in sorted(os.listdir(root)) if os.path.isdir(os.path.join(root, d))]
    return out


def index_of(package):
    """The status of every entry of the package by id (None where entry.toml gives none)."""
    index = {}
    for d in entries_of(package):
        entry, _ = load(d)
        ruling = (entry or {}).get('ruling')
        index[os.path.basename(d)] = ruling.get('status') if isinstance(ruling, dict) else None
    return index


def rests_on_cycles(entries):
    """The cycles of the rests_on relation among `entries`, a map from entry id to the parsed
    entry.toml, each as the list of ids around it, first id repeated at the end. An edge is a
    top-level rests_on id naming an entry of the map (`kk:<id>`); a kk: id written in a reading, a
    reason or any other text is a cross-reference and no edge, so two readings that cite each
    other's entries form no cycle. rests_on must be acyclic: an entry that rests on itself, through
    any chain, rests on nothing."""
    edges = {}
    for eid, entry in entries.items():
        rests = (entry or {}).get('rests_on')
        rests = rests if is_texts(rests) else []
        edges[eid] = [r[3:] for r in rests if r.startswith('kk:') and r[3:] in entries]
    cycles, done, path, on_path = [], set(), [], {}

    def visit(eid):
        on_path[eid] = len(path)
        path.append(eid)
        for nxt in edges[eid]:
            if nxt in on_path:
                cycles.append(path[on_path[nxt]:] + [nxt])
            elif nxt not in done:
                visit(nxt)
        path.pop()
        del on_path[eid]
        done.add(eid)

    for eid in sorted(edges):
        if eid not in done:
            visit(eid)
    return cycles


def rests_on_faults(package):
    """A fault line per cycle of rests_on among the package's entries (rests_on_cycles)."""
    entries = {os.path.basename(d): load(d)[0] for d in entries_of(package)}
    return ['rests_on: FAIL cycle: ' + ' -> '.join(f'kk:{e}' for e in cycle)
            for cycle in rests_on_cycles(entries)]


# the directories whose leading number must be unique: (directory under the package, id letter)
ID_SPACES = (('cases', 'c'), ('texts', 't'), (f'{NATIVE}/controls', 'c'))


def id_number(name, letter):
    """The number of a directory name `<letter><digits>-<slug>` (or `<letter><digits>`) as an
    integer, None for a name of another form."""
    head = name.split('-', 1)[0]
    digits = head[1:]
    if head[:1] == letter and digits.isascii() and digits.isdigit():
        return int(digits)
    return None


def id_clashes(root, letter):
    """number -> the sorted names of root's directories that carry it, for each number carried by
    two or more; {} where root is no directory."""
    if not os.path.isdir(root):
        return {}
    by_number = {}
    for name in os.listdir(root):
        n = id_number(name, letter)
        if n is not None and os.path.isdir(os.path.join(root, name)):
            by_number.setdefault(n, []).append(name)
    return {n: sorted(names) for n, names in sorted(by_number.items()) if len(names) > 1}


def id_clash_faults(package):
    """A fault line per number that two or more directories of one id space carry (ID_SPACES)."""
    return [f'ids: FAIL {space}: {letter}{n} is the number of {len(names)} directories: '
            + ', '.join(names)
            for space, letter in ID_SPACES
            for n, names in id_clashes(os.path.join(package, space), letter).items()]


def families_required(package):
    """Whether every entry must carry a family: the package is this tool's own catalogue
    (krs/semantics/kore, the directory above tools/). Keyed on the path, not on the entries, so
    stripping every family cannot switch the requirement off (k-rust-a8, 2026-11-27); a package
    built elsewhere, as the tests' fixtures are, does not require it."""
    own = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
    return os.path.realpath(package) == own


def krust():
    candidates = [os.environ.get('KRUST')]
    if os.environ.get('CARGO_TARGET_DIR'):
        candidates.append(os.path.join(os.environ['CARGO_TARGET_DIR'], 'release', 'krust'))
    candidates.append(os.path.join(REPOSITORY, 'target', 'release', 'krust'))
    for c in candidates:
        if c and os.access(c, os.X_OK):
            return os.path.abspath(c)
    print('error: no krust executable: set KRUST, or build it with '
          '`cargo build --release -p k-rust` (see README.md); --no-run needs none', file=sys.stderr)
    sys.exit(2)


def kompiled(exe):
    """kore.k kompiled by krust, rebuilt when kore.k or the krust executable changes."""
    kc = os.path.join(BUILD, 'kore-k')
    stamp = os.path.join(kc, 'stamp.json')
    key = {'kore.k': sha(os.path.join(PACKAGE, 'kore.k')), 'krust': sha(exe)}
    if os.path.exists(stamp) and read_json(stamp) == key:
        return kc, 0
    shutil.rmtree(kc, ignore_errors=True)
    os.makedirs(BUILD, exist_ok=True)
    start = time.monotonic()
    subprocess.run([exe, 'kcompile', os.path.join(PACKAGE, 'kore.k'), '--main-module', 'KORE',
                    '--syntax-module', 'KORE-SYNTAX', '-o', kc], check=True, timeout=TIMEOUT_S * 5)
    with open(stamp, 'w') as f:
        json.dump(key, f)
    return kc, int((time.monotonic() - start) * 1000)


def run_interpreter(case, exe, kc):
    """kore.k's result on a case's kore.pgm: ({'finals': [...]}, {'refused': reason} or {'error': ...}, ms)."""
    cid = os.path.basename(case)
    out = os.path.join(BUILD, f'{cid}.kore-k.out')
    start = time.monotonic()
    r = subprocess.run([exe, 'krun', '--definition', kc, '--sort', 'Pgm', os.path.join(case, 'kore.pgm')],
                       capture_output=True, text=True, timeout=TIMEOUT_S)
    ms = int((time.monotonic() - start) * 1000)
    with open(out, 'w') as f:
        f.write(r.stdout)
    try:
        return korek.korek_result(os.path.join(case, 'symbols.json'), out), ms
    except Exception as err:  # noqa: BLE001 - kore.k's failure on this case is its result
        return {'error': f'no result from kore.k ({err}; exit {r.returncode}: {r.stderr[-300:]})'}, ms


def print_ruling_hashes(ids, package):
    """One line per id: `ID SHA`, the ruling hash of the entry kk:ID; exit 1 when an id names no entry
    or its entry.toml does not parse."""
    known = {os.path.basename(d): d for d in entries_of(package)}
    bad = 0
    for i in ids:
        i = i[3:] if i.startswith('kk:') else i
        entry, fault = load(known[i]) if i in known else (None, 'names no entry')
        if entry is None:
            print(f'{i}: {fault}', file=sys.stderr)
            bad += 1
        else:
            print(f'{i} {ruling_hash(entry)}')
    return 1 if bad else 0


def print_reading_ids(ids, package):
    """One line per reading id of each entry kk:ID: `HYPOTHESIS POINT`, the id and its point's whole
    name (reading_ids); exit 1 when an id names no entry or its entry.toml does not parse."""
    known = {os.path.basename(d): d for d in entries_of(package)}
    bad = 0
    for i in ids:
        i = i[3:] if i.startswith('kk:') else i
        entry, fault = load(known[i]) if i in known else (None, 'names no entry')
        if entry is None:
            print(f'{i}: {fault}', file=sys.stderr)
            bad += 1
        else:
            for hypothesis, point, _ in reading_ids(entry):
                print(f'{hypothesis} {point}')
    return 1 if bad else 0


def main(args, package=PACKAGE):
    if args[:1] == ['--ruling-sha']:
        if len(args) < 2:
            sys.exit(__doc__)
        return print_ruling_hashes(args[1:], package)
    if args[:1] == ['--reading-ids']:
        if len(args) < 2:
            sys.exit(__doc__)
        return print_reading_ids(args[1:], package)
    if args[:1] == ['--mutant-name']:
        if len(args) < 2:
            sys.exit(__doc__)
        return print_mutant_names(args[1:], package)
    if args == ['--readings-report']:
        report = reading_coverage(package)
        report['ratchet'] = ratchet(report, load_baseline(package))
        print(json.dumps(report, indent=1, ensure_ascii=False))
        return 0
    if args == ['--readings-baseline']:
        return write_baseline(package)
    flags = {a for a in args if a.startswith('--')}
    if flags - {'--no-run'}:
        sys.exit(__doc__)
    run = '--no-run' not in flags
    named = [a for a in args if not a.startswith('--')]
    if named:
        entries = [a if os.path.isabs(a) or os.path.exists(a) else os.path.join(package, a) for a in named]
    else:
        entries = entries_of(package)
    entries = [os.path.abspath(e) for e in entries]
    index = index_of(package)
    parameters = parameters_of(package)
    family_required = families_required(package)
    if not family_required:
        print('families: skipped: the package is not krs/semantics/kore, so no family is required '
              '(SCHEMA.md 2.1, "The families")')
    registry = open_points_path(package)
    open_points, fault = load_open_points(registry)
    registry_fine = fault is None
    if open_points is None and fault is None:
        print(f'open points: skipped: no registry at {registry}; each [default] is checked against its '
              f'entry only (set {OPEN_POINTS_ENV} to check against another file)')
    elif fault is not None:
        print(f'open points: FAIL registry: {registry} {fault}')
    else:
        faults = registry_faults(open_points, index)
        registry_fine = not faults
        for f in faults:
            print(f'open points: FAIL registry: {f}')
    pending_path = pending_rows_path(package)
    pending, fault = load_pending_rows(pending_path)
    if pending is None and fault is None:
        print(f'open points: no pending rows at {pending_path}; a [default] whose parameter no registry '
              f'row names fails (set {PENDING_ROWS_ENV} to read another file)')
    elif fault is not None:
        print(f'open points: FAIL registry: pending rows {pending_path} {fault}')
        registry_fine = False
    pending = set(pending) if pending is not None else None
    cycles = rests_on_faults(package)
    for line in cycles:
        print(line)
    clashes = id_clash_faults(package)
    for line in clashes:
        print(line)
    exe = kc = None
    kompile_ms = 0
    if run:
        exe = krust()
        kc, kompile_ms = kompiled(exe)
    passed, total_ms = 0, 0
    statuses = dict.fromkeys(STATUSES, 0)
    differences = {}
    for e in entries:
        live = None
        if run and os.path.exists(os.path.join(e, 'kore.pgm')) and not is_unsupported(e):
            live, ms = run_interpreter(e, exe, kc)
            total_ms += ms
        ok, line, status, differing = check_entry(e, index, live, open_points, parameters, pending,
                                                  family_required=family_required)
        passed += ok
        if status:
            statuses[status] += 1
        for impl in differing:
            differences[impl] = differences.get(impl, 0) + 1
        print(line)
    absent = [os.path.basename(e) for e in entries if default_end_absent(load(e)[0] or {})]
    for cid in absent:
        print(f'{cid}: pending default_end: a [default] beside an open ruling.kore.end, and no '
              '[ruling.kore.default_end] (reported, not a fault)')
    waiting = 0
    if open_points is not None:
        for e in entries:
            for parameter in pending_parameters(load(e)[0] or {}, open_points, pending):
                print(f'{os.path.basename(e)}: pending registry row {parameter} ({PENDING_SOURCE})')
                waiting += 1
    # the readings coverage: PREMCHECK's faults fail the run; the ratchet's only under `strict`
    report = reading_coverage(package, open_points if registry_fine else None)
    verdict = ratchet(report, load_baseline(package))
    for line in readings_lines(report, verdict):
        print(line)
    readings_fine = not readings_fail(report, verdict)
    # END_DEFAULTS: a control's `defaults` and spurious markers against kink.lock's kills; a fault
    # fails the run, held, pending record and unattested are reported
    ends = end_defaults_report(package, report)
    for c, p, r, status, detail in ends['rows']:
        print(f'end defaults: {c}: {p} = {r}: {status}' + (f' ({detail})' if detail else ''))
    for f in ends['faults']:
        print(f'end defaults: FAIL {f}')
    counted_ends = {s: sum(1 for row in ends['rows'] if row[3] == s) for s in (HELD, PENDING_RECORD, UNATTESTED, WAITING_TICKET,
                                                                                END_UNMUTATED)}
    print('end defaults: ' + ', '.join(f'{n} {s}' for s, n in counted_ends.items())
          + f', {len(ends["faults"])} faults (kink.lock records one killer per mutant)')
    fine = (passed == len(entries) and registry_fine and readings_fine and not cycles
            and not clashes and not ends['faults'])
    own = differences.pop(INTERPRETER, 0)
    counted = ', '.join(f'{n} {s}' for s, n in statuses.items())
    recorded = ', '.join(f'{impl} {n}' for impl, n in sorted(differences.items())) or 'none'
    if not run:
        ran = 'kore.k not run'
    else:
        ran = f'krun {total_ms} ms in all, ' + (f'kcompile {kompile_ms} ms' if kompile_ms else 'kcompile cached')
    print(f'{"PASS" if fine else "FAIL"} kore-in-k: {passed} of {len(entries)} entries pass ({counted}); '
          f'recorded differences: {recorded}; {INTERPRETER} is not the ruling, or is outside the readings, '
          f'at {own}; {ran}; ' + (f'open points: {len(open_points)} parameters of {registry}'
                                   if open_points is not None else 'open points: not checked')
          + f'; default_end pending at {len(absent)}'
          + f'; pending registry row at {waiting} '
          + (f'({len(pending)} names pending at {pending_path})' if pending is not None
             else '(no pending rows read)'))
    return 0 if fine else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
