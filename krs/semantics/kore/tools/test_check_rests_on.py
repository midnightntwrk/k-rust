#!/usr/bin/env python3
"""Tests of check.py's rests_on acyclicity (k-rust-a8, 2026-11-28): python3 tools/test_check_rests_on.py.

rests_on, the top-level list of the entries an entry rests on, must be acyclic: a cycle through it
is a fault of the run. A kk: id written in a reading, a reason or a subject is a cross-reference,
not a rests_on edge, so readings of two entries that cite each other form no cycle. The entries are
built as dicts, or as TOML of an unsettled text entry; no test here holds KORE or K text."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

ENTRY_TOML = '''id = "{id}"
kind = "text"
subject = "A hand-built text entry; see kk:{other}."
{rests}
[text]
kompile = "not-run"

[ruling]
status = "unsettled"
reason = "By the sentence quoted; the other point is kk:{other}'s."

[[reading]]
name = "one"
statement = "A reading."
answer = "what kk:{other} gives"
consequence = "As kk:{other} says."
'''


def entry(eid, other, rests=None):
    """An unsettled text entry as a dict, whose subject, reason and reading cite kk:<other>, and
    whose rests_on is `rests` (absent where None)."""
    e = {'id': eid, 'kind': 'text', 'subject': f'A hand-built text entry; see kk:{other}.',
         'text': {'kompile': 'not-run'},
         'ruling': {'status': 'unsettled', 'reason': f"The other point is kk:{other}'s."},
         'reading': [{'name': 'one', 'statement': 'A reading.', 'answer': f'what kk:{other} gives',
                      'consequence': f'As kk:{other} says.'}]}
    if rests is not None:
        e['rests_on'] = rests
    return e


class Cycles(unittest.TestCase):
    def test_a_two_entry_cycle_is_found(self):
        found = check.rests_on_cycles({'a': entry('a', 'b', ['kk:b']), 'b': entry('b', 'a', ['kk:a'])})
        self.assertEqual(found, [['a', 'b', 'a']])

    def test_a_self_loop_is_found(self):
        self.assertEqual(check.rests_on_cycles({'a': entry('a', 'a', ['kk:a'])}), [['a', 'a']])

    def test_a_longer_cycle_is_found_once(self):
        found = check.rests_on_cycles({'a': entry('a', 'b', ['kk:b']), 'b': entry('b', 'c', ['kk:c']),
                                       'c': entry('c', 'a', ['kk:a'])})
        self.assertEqual(found, [['a', 'b', 'c', 'a']])

    def test_a_cross_reference_loop_is_no_cycle(self):
        # each entry's subject, reason and reading cite the other, and neither rests on the other
        self.assertEqual(check.rests_on_cycles({'a': entry('a', 'b'), 'b': entry('b', 'a')}), [])

    def test_a_rests_on_edge_beside_a_cross_reference_back_is_no_cycle(self):
        # the shape of kk:t494-rfind-out-of-range, which rests on kk:t245-rfind-direction, whose
        # reading length-past-the-end points back to it
        self.assertEqual(check.rests_on_cycles({'a': entry('a', 'b', ['kk:b']), 'b': entry('b', 'a')}), [])

    def test_a_diamond_is_no_cycle(self):
        found = check.rests_on_cycles({'a': entry('a', 'b', ['kk:b', 'kk:c']), 'b': entry('b', 'd', ['kk:d']),
                                       'c': entry('c', 'd', ['kk:d']), 'd': entry('d', 'a')})
        self.assertEqual(found, [])

    def test_an_id_of_no_entry_or_of_no_list_is_no_edge(self):
        found = check.rests_on_cycles({'a': entry('a', 'b', ['kk:zz', 'b']), 'b': entry('b', 'a', 'kk:a'),
                                       'c': None})
        self.assertEqual(found, [])


class Package(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, eid, other, rests):
        directory = os.path.join(self.tmp.name, 'texts', eid)
        os.makedirs(directory)
        line = f'rests_on = ["kk:{rests}"]\n' if rests else ''
        with open(os.path.join(directory, 'entry.toml'), 'w') as f:
            f.write(ENTRY_TOML.format(id=eid, other=other, rests=line))

    def test_a_cycle_in_the_package_is_a_fault_line(self):
        self.write('t01-a', 't02-b', 't02-b')
        self.write('t02-b', 't01-a', 't01-a')
        self.assertEqual(check.rests_on_faults(self.tmp.name),
                         ['rests_on: FAIL cycle: kk:t01-a -> kk:t02-b -> kk:t01-a'])

    def test_a_cross_reference_loop_in_the_package_is_no_fault(self):
        self.write('t01-a', 't02-b', 't02-b')
        self.write('t02-b', 't01-a', None)
        self.assertEqual(check.rests_on_faults(self.tmp.name), [])

    def test_the_catalogue_is_acyclic(self):
        self.assertEqual(check.rests_on_faults(check.PACKAGE), [])


if __name__ == '__main__':
    unittest.main()
