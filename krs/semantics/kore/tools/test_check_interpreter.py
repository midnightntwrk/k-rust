#!/usr/bin/env python3
"""Tests of check.py's interpreter = "not-run" (KRS, 2026-11-29; SCHEMA.md 2.2, `interpreter`):
python3 -I tools/test_check_interpreter.py.

"not-run" says that kore.k has not been run on an unsettled case, so that nothing it computes is
recorded. The case carries a [[note]] of implementation kore.k saying why the run was not made, and
no disposition names kore.k; kore.k is not run there, and no result of kore.k, passed or stored, is
compared with the readings. A reading's name as interpreter keeps its comparison.

The entries are built as dicts and passed to check.schema_faults and check.compare, as
test_check_ends.py does. Every final is an opaque placeholder ("p", "q"): check.py checks that a
final is a string and compares the canonical texts as strings, never reading them, so no test here
holds KORE or K text."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

CID = 'c90-not-run-case'
BASIS = [{'source': 'manual', 'locator': 'docs/user_manual.md:1', 'quote': 'A sentence.'}]
READINGS = [
    {'name': 'one', 'statement': 'The first reading.', 'finals': ['p'], 'consequence': 'One end.'},
    {'name': 'two', 'statement': 'The second reading.', 'finals': ['q'], 'consequence': 'Another.'},
]
NOTE = {'implementation': check.INTERPRETER, 'text': 'kore.k was not run on this case.'}
# the evidence of a case whose readings' canonical texts are their finals as written
EVIDENCE = {'ruling_canonical': {'readings': {'one': ['p'], 'two': ['q']}}, 'implementations': {}}


def case(interpreter, notes=(), dispositions=()):
    entry = {'id': CID, 'kind': 'case', 'subject': 'A hand-built case.', 'rests_on': [],
             'text': {'files': ['def.k', 'pgm'], 'kompile': 'accepts'},
             'ruling': {'status': 'unsettled', 'interpreter': interpreter,
                        'reason': 'By the sentence quoted.', 'basis': BASIS},
             'reading': [dict(r) for r in READINGS]}
    if notes:
        entry['note'] = [dict(n) for n in notes]
    if dispositions:
        entry['disposition'] = [dict(d) for d in dispositions]
    return entry


class Form(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = os.path.join(self.tmp.name, check.KIND_DIR['case'], CID)
        os.makedirs(self.dir)
        for name in ('def.k', 'pgm'):
            with open(os.path.join(self.dir, name), 'w') as f:
                f.write('placeholder\n')

    def tearDown(self):
        self.tmp.cleanup()

    def faults(self, entry):
        return check.schema_faults(entry, self.dir, {CID: 'unsettled'})

    def test_not_run_with_a_kore_k_note_passes(self):
        self.assertEqual(self.faults(case(check.NOT_RUN, [NOTE])), [])

    def test_not_run_without_a_note_fails(self):
        found = self.faults(case(check.NOT_RUN))
        self.assertEqual(len(found), 1, found)
        self.assertIn('interpreter = "not-run" needs a [[note]] of implementation kore.k', found[0])

    def test_not_run_with_a_note_of_another_implementation_fails(self):
        found = self.faults(case(check.NOT_RUN, [dict(NOTE, implementation='haskell')]))
        self.assertEqual(len(found), 1, found)
        self.assertIn('needs a [[note]] of implementation kore.k', found[0])

    def test_not_run_with_a_disposition_for_kore_k_fails(self):
        disposition = {'implementation': check.INTERPRETER, 'is': 'difference', 'reason': 'Not the readings.'}
        found = self.faults(case(check.NOT_RUN, [NOTE], [disposition]))
        self.assertEqual(len(found), 1, found)
        self.assertIn(f'a disposition names {check.INTERPRETER}', found[0])

    def test_not_run_without_note_and_with_a_disposition_reports_both(self):
        disposition = {'implementation': check.INTERPRETER, 'is': 'difference', 'reason': 'Not the readings.'}
        found = self.faults(case(check.NOT_RUN, [], [disposition]))
        self.assertEqual(len(found), 2, found)

    def test_an_unknown_interpreter_still_fails(self):
        found = self.faults(case('not-measured', [NOTE]))
        self.assertEqual(len(found), 1, found)
        self.assertIn('an unsettled case needs interpreter', found[0])

    def test_not_run_beside_an_unsupported_ticket_fails(self):
        entry = case(check.NOT_RUN, [NOTE])
        entry['ruling']['unsupported_ticket'] = 'SOME-TICKET'
        found = self.faults(entry)
        self.assertEqual(len(found), 1, found)
        self.assertIn('ruling.unsupported_ticket belongs to interpreter = "unsupported"', found[0])


class Comparison(unittest.TestCase):
    def compare(self, entry, live, evidence=EVIDENCE):
        return check.compare(entry, evidence, live)

    def test_not_run_compares_no_live_result(self):
        # a result that is no reading, which a reading's name as interpreter rejects
        live = {'finals': ['r']}
        bad, marks, differing = self.compare(case(check.NOT_RUN, [NOTE]), live)
        self.assertEqual((bad, differing), ([], []))
        self.assertEqual(marks, [f'{check.INTERPRETER}:not-run'])
        bad, _, _ = self.compare(case('one'), live)
        self.assertEqual(len(bad), 1, bad)
        self.assertIn('is not the reading one, which interpreter names', bad[0])

    def test_not_run_compares_no_refusal(self):
        bad, marks, _ = self.compare(case(check.NOT_RUN, [NOTE]), {'refused': 'some reason'})
        self.assertEqual(bad, [])
        self.assertEqual(marks, [f'{check.INTERPRETER}:not-run'])

    def test_not_run_compares_no_stored_kore_k_result(self):
        evidence = dict(EVIDENCE, implementations={check.INTERPRETER: {'finals': ['r']}})
        bad, marks, _ = self.compare(case(check.NOT_RUN, [NOTE]), None, evidence)
        self.assertEqual(bad, [])
        self.assertEqual(marks, [f'{check.INTERPRETER}:not-run'])

    def test_not_run_keeps_the_other_implementations(self):
        evidence = dict(EVIDENCE, implementations={'haskell': {'finals': ['q']}, 'llvm': {'finals': ['r']}})
        bad, marks, _ = self.compare(case(check.NOT_RUN, [NOTE]), None, evidence)
        self.assertEqual(marks, [f'{check.INTERPRETER}:not-run', 'haskell:reading:two'])
        self.assertEqual(len(bad), 1, bad)
        self.assertIn('llvm=', bad[0])

    def test_a_reading_interpreter_matching_its_reading_passes(self):
        bad, marks, _ = self.compare(case('one'), {'finals': ['p']})
        self.assertEqual(bad, [])
        self.assertEqual(marks, [f'{check.INTERPRETER}:reading:one'])


class RunGate(unittest.TestCase):
    def test_not_run_and_unsupported_are_not_run(self):
        with tempfile.TemporaryDirectory() as root:
            for interp, expected in ((check.NOT_RUN, True), (check.UNSUPPORTED, True), ('one', False)):
                d = os.path.join(root, interp)
                os.makedirs(d)
                with open(os.path.join(d, 'entry.toml'), 'w') as f:
                    f.write(f'[ruling]\nstatus = "unsettled"\ninterpreter = "{interp}"\n')
                self.assertEqual(check.is_unsupported(d), expected, interp)


if __name__ == '__main__':
    unittest.main()
