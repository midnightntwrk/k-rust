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


POINTED = {'first-a': ['first'], 'first-b': ['first'], 'second-a': ['second'], 'second-b': ['second'],
           'rest': ['first', 'second']}


def pointed(eid, default, points=None, extra=()):
    """An entry of several points: each reading with its points (POINTED, or `points`), and readings
    `extra` of no point."""
    out = entry(eid, default)
    for r in out['reading']:
        r['points'] = (points or POINTED)[r['name']]
    out['reading'] += [{'name': n} for n in extra]
    return out


def single(parameter, reading, point):
    return {'parameter': parameter, 'point': point, 'reading': reading, 'decided_by': 'KCore',
            'reason': 'KCore\'s reason.'}


class Points(unittest.TestCase):
    """A [[reading]]'s points (SCHEMA.md 2.4, "Several points"): a point's readings are those whose
    points name it, and a [[default]] table's reading or picks are among them."""

    def test_readings_of_a_point(self):
        e = pointed(OWN, [FIRST, SECOND], extra=['joint'])
        self.assertEqual(check.readings_of_point(e, 'first'), ['first-a', 'first-b', 'rest'])
        self.assertEqual(check.readings_of_point(e, 'second'), ['second-a', 'second-b', 'rest'])
        self.assertEqual(check.readings_of_point(e, 'third'), [])

    def test_tagged_entry_passes(self):
        self.assertEqual(check.points_faults(pointed(OWN, [FIRST, SECOND])), [])

    def test_reading_of_no_point_is_a_fault(self):
        # every reading of an entry of several points names its points (k-rust-a8, 2026-11-28)
        faults = check.points_faults(pointed(OWN, [FIRST, SECOND], extra=['joint']))
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[5] has no points at an entry of several points', faults[0])

    def test_plain_reading_default_of_its_point(self):
        tables = [single('first-special', 'first-a', 'first'), single('second-special', 'rest', 'second')]
        self.assertEqual(check.points_faults(pointed(OWN, tables)), [])

    def test_default_reading_of_another_point(self):
        tables = [single('first-special', 'second-a', 'first')]
        faults = check.points_faults(pointed(OWN, tables))
        self.assertTrue(any("'second-a' is no reading of point first" in f for f in faults), faults)

    def test_default_reading_of_no_point(self):
        tables = [single('first-special', 'joint', 'first')]
        faults = check.points_faults(pointed(OWN, tables, extra=['joint']))
        self.assertTrue(any("'joint' is no reading of point first" in f for f in faults), faults)

    def test_pick_of_another_point(self):
        tables = [table('first-special', ['first-a', 'second-a'], point='first')]
        faults = check.points_faults(pointed(OWN, tables))
        self.assertTrue(any("'second-a' is no reading of point first" in f for f in faults), faults)

    def test_points_beside_a_single_default(self):
        faults = check.points_faults(pointed(ONE, table('one-special', ['first-a', 'rest'])))
        self.assertTrue(any('beside [default]' in f for f in faults), faults)

    def test_points_form(self):
        for bad in ([], ['first', 'first'], ['Zero Point'], 'first', ['t143-zero']):
            points = dict(POINTED, rest=bad)
            faults = check.points_faults(pointed(OWN, [FIRST], points=points))
            self.assertTrue(any('reading[4].points' in f for f in faults), (bad, faults))

    def test_points_declared_by_tables_or_rows(self):
        self.assertEqual(check.open_point_faults(pointed(OWN, [FIRST, SECOND]), ROWS), [])

    def test_point_declared_by_an_undecided_row_only(self):
        rows = [ROWS[0], {'name': 'second-special', 'entry': f'kk:{OWN}', 'point': 'second',
                          'status': 'undecided', 'reason': 'Not yet.'}]
        self.assertEqual(check.open_point_faults(pointed(OWN, [FIRST]), rows), [])

    def test_point_declared_nowhere(self):
        points = dict(POINTED, rest=['first', 'second', 'third'])
        faults = check.open_point_faults(pointed(OWN, [FIRST, SECOND], points=points), ROWS)
        self.assertTrue(any("names 'third', the point of no [[default]] table" in f for f in faults), faults)


class ReadingIds(unittest.TestCase):
    """Reading ids (SCHEMA.md 2.4, "Reading ids"): kk:<entry>#<reading> at an entry of one point,
    kk:<entry>/<point>#<reading> at an entry of several."""

    def test_forms(self):
        self.assertEqual(check.reading_id(ONE, 'rest'), f'kk:{ONE}#rest')
        self.assertEqual(check.reading_id(OWN, 'rest', 'first'), f'kk:{OWN}/first#rest')

    def test_one_point(self):
        ids = check.reading_ids(entry(ONE, table('one-special', ['first-a', 'rest'])))
        self.assertEqual(ids, [(f'kk:{ONE}#{n}', ONE, n) for n in READINGS])

    def test_several_points(self):
        ids = check.reading_ids(pointed(OWN, [FIRST, SECOND], extra=['joint']))
        want = [(f'kk:{OWN}/first#first-a', f'{OWN}/first', 'first-a'),
                (f'kk:{OWN}/first#first-b', f'{OWN}/first', 'first-b'),
                (f'kk:{OWN}/second#second-a', f'{OWN}/second', 'second-a'),
                (f'kk:{OWN}/second#second-b', f'{OWN}/second', 'second-b'),
                (f'kk:{OWN}/first#rest', f'{OWN}/first', 'rest'),
                (f'kk:{OWN}/second#rest', f'{OWN}/second', 'rest')]
        # joint, of no point yet, has no id
        self.assertEqual(ids, want)

    def test_several_points_by_tables_alone(self):
        # [[default]] makes an entry of several points: an untagged reading there has no id
        self.assertEqual(check.reading_ids(entry(OWN, [FIRST])), [])


if __name__ == '__main__':
    unittest.main()
