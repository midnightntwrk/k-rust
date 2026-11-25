#!/usr/bin/env python3
"""Tests of check.py's rules on ends settled at the KORE level (SCHEMA.md 2.3, "Which end") and
on the open set of a text with no end ([ruling.kore].open): python3 tools/test_check_ends.py.

The entries are built as dicts and passed to check.schema_faults. Every pattern is an opaque
placeholder ("p"): check.py checks that a pattern is a string and never reads it, so no test here
holds KORE or K text."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

SETTLED_ID, UNSETTLED_ID = 't91-settled-point', 't92-open-point'
INDEX = {SETTLED_ID: 'settled', UNSETTLED_ID: 'unsettled'}
BASIS = [{'source': 'manual', 'locator': 'docs/user_manual.md:1', 'quote': 'A sentence.'}]
READINGS = [
    {'name': 'one', 'statement': 'The first reading.', 'finals': ['p'], 'consequence': 'One end.'},
    {'name': 'two', 'statement': 'The second reading.', 'finals': ['q'], 'consequence': 'Another.'},
]


def kk(eid):
    return f'kk:{eid}'


class Entries(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = self.tmp.name

    def tearDown(self):
        self.tmp.cleanup()

    def directory(self, eid, kind, files):
        d = os.path.join(self.root, check.KIND_DIR[kind], eid)
        os.makedirs(d, exist_ok=True)
        for name in files:
            with open(os.path.join(d, name), 'w') as f:
                f.write('placeholder\n')
        return d

    def case(self, status, end, rests=(), cid='c90-end-case'):
        """A case whose [ruling.kore] has a statement, a basis and the strict end `end`."""
        ruling = {'status': status, 'reason': 'By the sentence quoted.', 'basis': BASIS,
                  'kore': {'statement': 'The written axioms.', 'basis': BASIS, 'end': end}}
        entry = {'id': cid, 'kind': 'case', 'subject': 'A hand-built case.', 'rests_on': list(rests),
                 'text': {'files': ['def.k', 'pgm'], 'kompile': 'accepts'}, 'ruling': ruling}
        if status == 'settled':
            ruling['finals'] = ['p']
        else:
            ruling['interpreter'] = 'one'
            entry['reading'] = READINGS
        return entry, self.directory(cid, 'case', ['def.k', 'pgm'])

    def faults(self, entry, directory, index=INDEX):
        return check.schema_faults(entry, directory, dict(index, **{entry['id']: entry['ruling']['status']}))


class SettledAtTheKoreLevel(Entries):
    """A strict finals or nomodel end stands at an unsettled entry as at a settled one, where its
    rests_on names no unsettled entry."""

    def test_unsettled_finals_passes(self):
        self.assertEqual(self.faults(*self.case('unsettled', {'finals': ['p']}, [kk(SETTLED_ID)])), [])

    def test_unsettled_empty_finals_passes(self):
        self.assertEqual(self.faults(*self.case('unsettled', {'finals': []})), [])

    def test_unsettled_nomodel_passes(self):
        entry, d = self.case('unsettled', {'nomodel': kk(SETTLED_ID)}, [kk(SETTLED_ID)])
        self.assertEqual(self.faults(entry, d), [])

    def test_unsettled_finals_resting_on_an_unsettled_entry_fails(self):
        entry, d = self.case('unsettled', {'finals': ['p']}, [kk(SETTLED_ID), kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertEqual(len(found), 1, found)
        self.assertIn('ruling.kore.end.finals at an unsettled entry', found[0])
        self.assertIn(kk(UNSETTLED_ID), found[0])

    def test_unsettled_nomodel_resting_on_an_unsettled_entry_fails(self):
        entry, d = self.case('unsettled', {'nomodel': kk(SETTLED_ID)}, [kk(SETTLED_ID), kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertEqual(len(found), 1, found)
        self.assertIn('ruling.kore.end.nomodel at an unsettled entry', found[0])

    def test_an_answer_beside_an_open_set_fails(self):
        for answer in ({'finals': ['p']}, {'nomodel': kk(SETTLED_ID)}):
            end = dict(answer, open=kk(UNSETTLED_ID))
            entry, d = self.case('unsettled', end, [kk(SETTLED_ID), kk(UNSETTLED_ID)])
            found = self.faults(entry, d)
            self.assertTrue(any('has exactly one of' in f for f in found), found)

    def test_unsettled_open_end_is_unchanged(self):
        entry, d = self.case('unsettled', {'open': kk(UNSETTLED_ID)}, [kk(UNSETTLED_ID)])
        self.assertEqual(self.faults(entry, d), [])


class SettledAsBefore(Entries):
    def test_settled_finals_and_nomodel_pass(self):
        for end in ({'finals': ['p']}, {'nomodel': kk(SETTLED_ID)}):
            entry, d = self.case('settled', end, [kk(SETTLED_ID)])
            self.assertEqual(self.faults(entry, d), [], end)

    def test_settled_answer_resting_on_an_unsettled_entry_fails(self):
        entry, d = self.case('settled', {'finals': ['p']}, [kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertEqual(len(found), 1, found)
        self.assertIn(f'a settled entry rests on {kk(UNSETTLED_ID)}, which is unsettled', found[0])

    def test_settled_open_end_names_its_kore_level_entries(self):
        entry, d = self.case('settled', {'open': [kk(UNSETTLED_ID)]}, [kk(UNSETTLED_ID)])
        self.assertEqual(self.faults(entry, d), [])

    def test_nomodel_naming_an_unsettled_entry_fails(self):
        entry, d = self.case('settled', {'nomodel': kk(UNSETTLED_ID)}, [kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertTrue(any('nomodel: kk:t92-open-point is not settled' in f for f in found), found)


if __name__ == '__main__':
    unittest.main()
