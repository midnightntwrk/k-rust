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
        entry, d = self.case('unsettled', {'nomodel': [kk(SETTLED_ID)]}, [kk(SETTLED_ID)])
        self.assertEqual(self.faults(entry, d), [])

    def test_unsettled_finals_resting_on_an_unsettled_entry_fails(self):
        entry, d = self.case('unsettled', {'finals': ['p']}, [kk(SETTLED_ID), kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertEqual(len(found), 1, found)
        self.assertIn('ruling.kore.end.finals at an unsettled entry', found[0])
        self.assertIn(kk(UNSETTLED_ID), found[0])

    def test_unsettled_nomodel_resting_on_an_unsettled_entry_fails(self):
        entry, d = self.case('unsettled', {'nomodel': [kk(SETTLED_ID)]}, [kk(SETTLED_ID), kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertEqual(len(found), 1, found)
        self.assertIn('ruling.kore.end.nomodel at an unsettled entry', found[0])

    def test_an_answer_beside_an_open_set_fails(self):
        for answer in ({'finals': ['p']}, {'nomodel': [kk(SETTLED_ID)]}):
            end = dict(answer, open=kk(UNSETTLED_ID))
            entry, d = self.case('unsettled', end, [kk(SETTLED_ID), kk(UNSETTLED_ID)])
            found = self.faults(entry, d)
            self.assertTrue(any('has exactly one of' in f for f in found), found)

    def test_unsettled_open_end_is_unchanged(self):
        entry, d = self.case('unsettled', {'open': kk(UNSETTLED_ID)}, [kk(UNSETTLED_ID)])
        self.assertEqual(self.faults(entry, d), [])


class SettledAsBefore(Entries):
    def test_settled_finals_and_nomodel_pass(self):
        for end in ({'finals': ['p']}, {'nomodel': [kk(SETTLED_ID)]}):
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
        entry, d = self.case('settled', {'nomodel': [kk(UNSETTLED_ID)]}, [kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertTrue(any('nomodel: kk:t92-open-point is not settled' in f for f in found), found)


class OpenSetOfATextWithNoEnd(Entries):
    """[ruling.kore].open: its form only (each id unsettled, the entry or in rests_on, named in the
    statement or the reason, at a text with no end); the some-pair claim is the reason's."""

    TID = 't93-kompiled-text'

    def text(self, open_ids, status='unsettled', rests=(kk(UNSETTLED_ID),),
             statement=f'The written sentences turn on {kk(UNSETTLED_ID)} and on {kk(TID)}.',
             reason='By the sentence quoted.'):
        tid = self.TID
        ruling = {'status': status, 'reason': reason, 'basis': BASIS,
                  'kore': {'statement': statement, 'basis': BASIS, 'open': open_ids}}
        entry = {'id': tid, 'kind': 'text', 'subject': 'A hand-built text.', 'rests_on': list(rests),
                 'text': {'files': [tid + '.k'], 'kompile': 'accepts'}, 'ruling': ruling}
        if status == 'settled':
            ruling['statement'], ruling['form'] = 'The sentence means one thing.', 'means'
        else:
            entry['reading'] = READINGS
        return entry, self.directory(tid, 'text', [tid + '.k'])

    def fails_with(self, entry, d, text):
        found = self.faults(entry, d)
        self.assertTrue(any(text in f for f in found), found)
        return found

    def test_own_point_passes(self):
        self.assertEqual(self.faults(*self.text([kk(self.TID)])), [])

    def test_a_rests_on_entry_passes(self):
        self.assertEqual(self.faults(*self.text([kk(UNSETTLED_ID)])), [])

    def test_an_id_named_in_the_reason_alone_passes(self):
        entry, d = self.text([kk(UNSETTLED_ID)], statement='The written sentences.',
                             reason=f'By the sentence quoted and {kk(UNSETTLED_ID)}.')
        self.assertEqual(self.faults(entry, d), [])

    def test_not_a_non_empty_list_of_ids_each_once_fails(self):
        for value in ([], kk(self.TID), [kk(self.TID), kk(self.TID)], [1]):
            self.fails_with(*self.text(value), 'is a non-empty list of ids, each once')

    def test_an_id_of_no_entry_fails(self):
        self.fails_with(*self.text(['kk:t99-no-entry']), "'kk:t99-no-entry' names no entry by its full id")
        self.fails_with(*self.text([UNSETTLED_ID]), 'names no entry by its full id')

    def test_a_settled_id_fails(self):
        entry, d = self.text([kk(SETTLED_ID)], rests=(kk(SETTLED_ID),),
                             statement=f'The written sentences and {kk(SETTLED_ID)}.')
        self.fails_with(entry, d, f'{kk(SETTLED_ID)} is settled and has no open point')

    def test_an_id_neither_own_nor_rested_on_fails(self):
        entry, d = self.text([kk(UNSETTLED_ID)], rests=())
        self.fails_with(entry, d, f'{kk(UNSETTLED_ID)} is neither this entry nor one of rests_on')

    def test_an_id_named_in_neither_the_statement_nor_the_reason_fails(self):
        entry, d = self.text([kk(self.TID)], statement='The written sentences.')
        self.fails_with(entry, d, 'is named neither in ruling.kore.statement nor in ruling.reason')
        # a longer id that begins with it does not name it
        entry, d = self.text([kk(self.TID)], statement=f'The written sentences of {kk(self.TID)}-other.')
        self.fails_with(entry, d, 'is named neither in ruling.kore.statement nor in ruling.reason')

    def test_at_a_case_fails(self):
        entry, d = self.case('settled', {'finals': ['p']})
        entry['ruling']['kore']['open'] = [kk(UNSETTLED_ID)]
        self.fails_with(entry, d, 'ruling.kore.open stands at a text entry only')

    def test_beside_an_end_fails(self):
        tid = 't94-hand-written'
        d = self.directory(tid, 'text', [tid + '.kore', check.START])
        entry = {'id': tid, 'kind': 'text', 'subject': 'A hand-built KORE text.',
                 'rests_on': [kk(UNSETTLED_ID)],
                 'text': {'files': [tid + '.kore'], 'kompile': 'not-run'}, 'reading': READINGS,
                 'ruling': {'status': 'unsettled', 'reason': f'By {kk(UNSETTLED_ID)}.', 'basis': BASIS,
                            'kore': {'end': {'open': kk(UNSETTLED_ID)}, 'open': [kk(UNSETTLED_ID)]}}}
        self.fails_with(entry, d, 'ruling.kore.open stands at a text with no ruling.kore.end')
        del entry['ruling']['kore']['open']
        self.assertEqual(self.faults(entry, d), [])

    def test_a_settled_text_rests_on_an_unsettled_entry_only_where_its_open_set_names_it(self):
        entry, d = self.text([kk(UNSETTLED_ID)], status='settled')
        self.assertEqual(self.faults(entry, d), [])
        entry, d = self.text([kk(self.TID)], status='settled', rests=(kk(UNSETTLED_ID),))
        found = self.faults(entry, d)
        self.assertTrue(any(f'a settled entry rests on {kk(UNSETTLED_ID)}, which is unsettled, and its open '
                            'set does not name it' in f for f in found), found)


class KoreLevelRestsOn(Entries):
    """[ruling.kore].rests_on: the entries the KORE derivation uses, full ids each once, a subset of
    rests_on; the strict-answer rule reads it where present and rests_on where absent."""

    def unsettled_case(self, kore_rests, end=None, rests=(kk(SETTLED_ID), kk(UNSETTLED_ID))):
        entry, d = self.case('unsettled', end or {'finals': ['p']}, rests)
        if kore_rests is not None:
            entry['ruling']['kore']['rests_on'] = kore_rests
        return entry, d

    def test_present_and_clean_at_an_unsettled_entry_passes(self):
        for kore_rests in ([kk(SETTLED_ID)], []):
            for end in ({'finals': ['p']}, {'nomodel': [kk(SETTLED_ID)]}):
                entry, d = self.unsettled_case(kore_rests, end)
                self.assertEqual(self.faults(entry, d), [], (kore_rests, end))

    def test_present_with_an_unsettled_id_fails(self):
        entry, d = self.unsettled_case([kk(SETTLED_ID), kk(UNSETTLED_ID)])
        found = self.faults(entry, d)
        self.assertEqual(len(found), 1, found)
        self.assertIn('so its ruling.kore.rests_on names no unsettled entry, and it names '
                      f'{kk(UNSETTLED_ID)}', found[0])

    def test_not_a_subset_of_rests_on_fails(self):
        entry, d = self.unsettled_case([kk(SETTLED_ID)], rests=(kk(UNSETTLED_ID),))
        found = self.faults(entry, d)
        self.assertTrue(any(f'ruling.kore.rests_on: {kk(SETTLED_ID)} is not one of rests_on' in f
                            for f in found), found)

    def test_a_duplicate_or_a_bare_id_fails(self):
        entry, d = self.unsettled_case([kk(SETTLED_ID), kk(SETTLED_ID)])
        self.assertTrue(any('ruling.kore.rests_on is a list of ids, each once' in f
                            for f in self.faults(entry, d)))
        entry, d = self.unsettled_case([SETTLED_ID])
        self.assertTrue(any(f"ruling.kore.rests_on: '{SETTLED_ID}' names no entry by its full id" in f
                            for f in self.faults(entry, d)))
        entry, d = self.unsettled_case(kk(SETTLED_ID))
        self.assertTrue(any('ruling.kore.rests_on is a list of ids, each once' in f
                            for f in self.faults(entry, d)))

    def test_absent_falls_back_to_rests_on(self):
        entry, d = self.unsettled_case(None)
        found = self.faults(entry, d)
        self.assertEqual(len(found), 1, found)
        self.assertIn(f'so its rests_on names no unsettled entry, and it names {kk(UNSETTLED_ID)}', found[0])
        entry, d = self.unsettled_case(None, rests=(kk(SETTLED_ID),))
        self.assertEqual(self.faults(entry, d), [])

    def test_the_settled_entry_exception_stays_keyed_on_the_open_set(self):
        entry, d = self.case('settled', {'finals': ['p']}, [kk(UNSETTLED_ID)])
        entry['ruling']['kore']['rests_on'] = []
        found = self.faults(entry, d)
        self.assertTrue(any(f'a settled entry rests on {kk(UNSETTLED_ID)}' in f for f in found), found)


if __name__ == '__main__':
    unittest.main()
