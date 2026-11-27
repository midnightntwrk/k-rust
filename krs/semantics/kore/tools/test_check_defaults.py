#!/usr/bin/env python3
"""Tests of check.py's two forms of an entry's default and their agreement with KCore's registry
(SCHEMA.md 2.4, "Several points"; section 5, causes 1 and 4): python3 tools/test_check_defaults.py.

An entry of one open point carries one [default]; an entry of several carries [[default]], one
table per point the registry decides, each with its point, which the registry row of that
parameter carries too. The entries and the registry rows are built as dicts, the TOML tables an
entry.toml and kcore/open-points.toml would parse to, and passed to check's functions; no file is
read and no test here holds KORE or K text."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

OWN = 't93-several-points'
ONE = 't94-one-point'
INDEX = {OWN: 'unsettled', ONE: 'unsettled'}
READINGS = ['first-a', 'first-b', 'second-a', 'second-b', 'rest']


def entry(eid, default):
    out = {'id': eid, 'reading': [{'name': n} for n in READINGS]}
    if default is not None:
        out['default'] = default
    return out


def table(parameter, picks, point=None, policy='common-value-else-rest'):
    out = {'parameter': parameter, 'policy': policy, 'picks': picks, 'decided_by': 'KCore',
           'reason': 'KCore\'s reason.'}
    if point is not None:
        out['point'] = point
    return out


def row(name, eid, picks, point=None, status='decided', policy='common-value-else-rest'):
    out = {'name': name, 'entry': f'kk:{eid}', 'policy': policy, 'picks': picks, 'status': status,
           'reason': 'KCore\'s reason.'}
    if point is not None:
        out['point'] = point
    return out


FIRST = table('first-special', ['first-a', 'rest'], point='first')
SECOND = table('second-special', ['second-a', 'rest'], point='second')
ROWS = [row('first-special', OWN, ['rest', 'first-a'], point='first'),
        row('second-special', OWN, ['second-a', 'rest'], point='second')]


class Schema(unittest.TestCase):
    def faults(self, default):
        return check.defaults_faults(default, READINGS, 'unsettled')

    def test_single_default_passes(self):
        self.assertEqual(self.faults(table('one-special', ['first-a', 'rest'])), [])

    def test_single_default_has_no_point(self):
        self.assertIn('unknown field default.point',
                      self.faults(table('one-special', ['first-a', 'rest'], point='first')))

    def test_several_points_pass(self):
        self.assertEqual(self.faults([FIRST, SECOND]), [])

    def test_one_table_of_several_points_passes(self):
        # an entry of several points of which the registry decides one
        self.assertEqual(self.faults([FIRST]), [])

    def test_table_without_a_point(self):
        faults = self.faults([table('first-special', ['first-a', 'rest'])])
        self.assertTrue(any('default[0].point' in f for f in faults), faults)

    def test_point_is_descriptive(self):
        faults = self.faults([table('first-special', ['first-a', 'rest'], point='t143-zero')])
        self.assertTrue(any('default[0].point' in f for f in faults), faults)

    def test_two_tables_of_one_point(self):
        faults = self.faults([FIRST, table('second-special', ['second-a', 'rest'], point='first')])
        self.assertTrue(any('of one point, first' in f for f in faults), faults)

    def test_two_tables_of_one_parameter(self):
        faults = self.faults([FIRST, table('first-special', ['second-a', 'rest'], point='second')])
        self.assertTrue(any('name one parameter, first-special' in f for f in faults), faults)

    def test_a_table_is_checked_as_default_is(self):
        faults = self.faults([table('first-special', ['first-a', 'nowhere'], point='first')])
        self.assertTrue(any("default[0].picks: 'nowhere'" in f for f in faults), faults)

    def test_empty_array(self):
        self.assertTrue(self.faults([]))

    def test_default_at_settled_entry(self):
        faults = check.defaults_faults([FIRST], READINGS, 'settled')
        self.assertTrue(any('unsettled entry only' in f for f in faults), faults)


class Registry(unittest.TestCase):
    def test_rows_of_distinct_points_pass(self):
        self.assertEqual(check.registry_faults(ROWS, INDEX), [])

    def test_two_rows_of_one_entry_without_points(self):
        rows = [row('first-special', OWN, ['first-a', 'rest']), row('second-special', OWN, ['second-a', 'rest'])]
        faults = check.registry_faults(rows, INDEX)
        self.assertTrue(any('name one entry' in f for f in faults), faults)

    def test_two_rows_one_with_a_point(self):
        rows = [row('first-special', OWN, ['first-a', 'rest'], point='first'),
                row('second-special', OWN, ['second-a', 'rest'])]
        faults = check.registry_faults(rows, INDEX)
        self.assertTrue(any('name one entry' in f for f in faults), faults)

    def test_two_rows_of_one_point(self):
        rows = [row('first-special', OWN, ['first-a', 'rest'], point='first'),
                row('second-special', OWN, ['second-a', 'rest'], point='first')]
        faults = check.registry_faults(rows, INDEX)
        self.assertTrue(any('name one point, first' in f for f in faults), faults)

    def test_a_point_is_descriptive(self):
        faults = check.registry_faults([row('first-special', OWN, ['first-a', 'rest'], point='Zero Point')], INDEX)
        self.assertTrue(any('point is not a descriptive name' in f for f in faults), faults)


class Agreement(unittest.TestCase):
    def test_single_default_agrees(self):
        rows = [row('one-special', ONE, ['first-a', 'rest'])]
        self.assertEqual(check.open_point_faults(entry(ONE, table('one-special', ['rest', 'first-a'])), rows), [])

    def test_several_points_agree(self):
        self.assertEqual(check.open_point_faults(entry(OWN, [SECOND, FIRST]), ROWS), [])

    def test_parameter_compared(self):
        other = table('first-other', ['first-a', 'rest'], point='first')
        faults = check.open_point_faults(entry(OWN, [other, SECOND]), ROWS)
        self.assertTrue(any("default[0].parameter is 'first-other'" in f for f in faults), faults)

    def test_point_compared(self):
        # the table's point names no row: the pairing is by point
        moved = table('first-special', ['first-a', 'rest'], point='third')
        faults = check.open_point_faults(entry(OWN, [moved, SECOND]), ROWS)
        self.assertTrue(any("point = 'third'" in f for f in faults), faults)
        self.assertTrue(any('no [[default]] table of that point' in f for f in faults), faults)

    def test_policy_compared(self):
        other = table('first-special', ['first-a', 'rest'], point='first', policy='another-policy')
        faults = check.open_point_faults(entry(OWN, [other, SECOND]), ROWS)
        self.assertTrue(any('default[0].policy' in f for f in faults), faults)

    def test_picks_compared(self):
        other = table('first-special', ['first-b', 'rest'], point='first')
        faults = check.open_point_faults(entry(OWN, [other, SECOND]), ROWS)
        self.assertTrue(any('default[0].picks' in f for f in faults), faults)

    def test_decided_point_without_table(self):
        faults = check.open_point_faults(entry(OWN, [FIRST]), ROWS)
        self.assertTrue(any('second-special of point second' in f for f in faults), faults)

    def test_undecided_point_without_table(self):
        rows = [ROWS[0], {'name': 'second-special', 'entry': f'kk:{OWN}', 'point': 'second',
                          'status': 'undecided', 'reason': 'Not yet.'}]
        self.assertEqual(check.open_point_faults(entry(OWN, [FIRST]), rows), [])

    def test_table_of_undecided_point(self):
        rows = [ROWS[0], {'name': 'second-special', 'entry': f'kk:{OWN}', 'point': 'second',
                          'status': 'undecided', 'reason': 'Not yet.'}]
        faults = check.open_point_faults(entry(OWN, [FIRST, SECOND]), rows)
        self.assertTrue(any('is undecided' in f for f in faults), faults)

    def test_no_default_at_decided_rows(self):
        faults = check.open_point_faults(entry(OWN, None), ROWS)
        self.assertEqual(len(faults), 2, faults)

    def test_single_default_against_rows_with_points(self):
        faults = check.open_point_faults(entry(OWN, table('first-special', ['first-a', 'rest'])), ROWS)
        self.assertTrue(any('without a point' in f for f in faults), faults)
        self.assertTrue(any('writes [[default]]' in f for f in faults), faults)

    def test_tables_against_a_row_without_a_point(self):
        rows = [row('first-special', OWN, ['first-a', 'rest'])]
        faults = check.open_point_faults(entry(OWN, [FIRST]), rows)
        self.assertTrue(any("point = 'first'" in f for f in faults), faults)
        self.assertTrue(any('one table per point' in f for f in faults), faults)


if __name__ == '__main__':
    unittest.main()
