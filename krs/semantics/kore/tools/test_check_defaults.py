#!/usr/bin/env python3
"""Tests of check.py's two forms of an entry's default and their agreement with KCore's registry
(SCHEMA.md 2.4, "Several points"; section 5, causes 1 and 4): python3 tools/test_check_defaults.py.

An entry of one open point carries one [default]; an entry of several carries [[default]], one
table per point the registry decides, each with its point, which the registry row of that
parameter carries too. A table paired with a departure row (kind = "depart") names readings of
the entry as any other does, rest included (Departure). The entries and the registry rows are built as dicts, the TOML tables an
entry.toml and kcore/open-points.toml would parse to, and passed to check's functions; no file is
read but an opaque placeholder text file, and no test here holds KORE or K text."""
import os
import sys
import tempfile
import unittest
from unittest import mock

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


DEPARTS = 't96-departure'
DEPART_INDEX = {DEPARTS: 'unsettled'}
# the registry's columns of a departure row: its form is kkids', which check.py does not repeat
COLUMNS = [{'source': 'text', 'relation': 'departs', 'outcome': 'a text value', 'mutant': 'text-value',
            'evidence': 'krs/semantics/kore/texts/t96-departure/entry.toml'},
           {'source': 'llvm', 'outcome': 'unmeasured'}]


def full_entry(readings, default):
    """An unsettled text entry of DEPARTS, of the form schema_faults reads: `readings` maps each
    reading's name to its points (None at an entry of one point), each with a value; no rest reading
    unless named. Its one text file is an opaque placeholder, written by the test that needs it."""
    out = {'id': DEPARTS, 'kind': 'text', 'subject': 'A subject.',
           'text': {'files': [f'{DEPARTS}.kore'], 'kompile': 'not-run'},
           'ruling': {'status': 'unsettled', 'reason': 'A reason.',
                      'basis': [{'source': 'manual', 'locator': 'manual.md:1', 'quote': 'A quote.'}]},
           'reading': [], 'default': default}
    for name, points in readings.items():
        r = {'name': name, 'statement': 'A statement.', 'answer': 'An answer.', 'consequence': 'A consequence.'}
        if points is None:
            r['value'] = 'some'
        else:
            r['points'], r['value'] = points, {p: 'some' for p in points}
        out['reading'].append(r)
    return out


def decided(name, default, point=None, depart=False):
    """A decided registry row of DEPARTS with `default`; a departure row (kind = "depart") where
    `depart`."""
    out = {'name': name, 'entry': f'kk:{DEPARTS}', 'default': default, 'status': 'decided',
           'reason': 'KCore\'s reason.', 'lean': 'a lean'}
    if point is not None:
        out['point'] = point
    if depart:
        out['kind'], out['columns'] = 'depart', COLUMNS
    return out


def at(parameter, reading, point=None):
    out = {'parameter': parameter, 'reading': reading, 'decided_by': 'KCore', 'reason': 'KCore\'s reason.'}
    if point is not None:
        out['point'] = point
    return out


def settled_entry(default=None):
    """DEPARTS settled (form means, a statement, no readings), with `default` where given."""
    out = full_entry({}, default)
    if default is None:
        del out['default']
    out['ruling'].update(status='settled', form='means', statement='From the start.')
    return out


SETTLED_INDEX = {DEPARTS: 'settled'}
ONE_POINT = {'from-start': None, 'some-value': None}
TWO_POINTS = {'before': ['direction'], 'after': ['direction']}


class Departure(unittest.TestCase):
    """A departure row (kind = "depart", a8, 2026-11-28) names readings as any other row does: rest
    is a default or a pick only where the entry defines a rest reading (READNAME, a8, 2026-11-30,
    which withdrew the departure's rest with no reading), and the registry row's own default and
    picks are readings of its entry (registry_reading_faults)."""

    REST_NOT_READ = "the registry's parameter negative gives default 'rest', no [[reading]] of this entry"

    def faults(self, e, rows, index=DEPART_INDEX):
        """The entry's faults of cause 1 (the placeholder text file aside) and of cause 4."""
        schema = [f for f in check.schema_faults(e, '/nonexistent/texts/' + DEPARTS, index)
                  if not f.startswith('text.files')]
        if rows is None:
            return schema
        return (schema + check.open_point_faults(e, rows) + check.reading_value_faults(e, rows)
                + check.registry_reading_faults(e, rows))

    def test_rest_default_on_a_departure_needs_its_reading(self):
        e = full_entry(ONE_POINT, at('negative', 'rest'))
        self.assertEqual(self.faults(e, [decided('negative', 'rest', depart=True)]),
                         ["default.reading 'rest' is no [[reading]] of the entry", self.REST_NOT_READ])
        e = full_entry(dict(ONE_POINT, rest=None), at('negative', 'rest'))
        self.assertEqual(self.faults(e, [decided('negative', 'rest', depart=True)]), [])

    def test_rest_pick_on_a_departure_needs_its_reading(self):
        policy = {'parameter': 'negative', 'policy': 'a-policy', 'picks': ['from-start', 'rest'],
                  'decided_by': 'KCore', 'reason': 'KCore\'s reason.'}
        row = {'name': 'negative', 'entry': f'kk:{DEPARTS}', 'policy': 'a-policy', 'picks': ['rest', 'from-start'],
               'status': 'decided', 'reason': 'KCore\'s reason.', 'kind': 'depart', 'columns': COLUMNS}
        self.assertEqual(self.faults(full_entry(ONE_POINT, policy), [row]),
                         ["default.picks: 'rest' is no [[reading]] of the entry",
                          "the registry's parameter negative gives picks 'rest', no [[reading]] of this entry"])
        self.assertEqual(self.faults(full_entry(dict(ONE_POINT, rest=None), policy), [row]), [])

    def test_rest_refused_off_a_departure(self):
        faults = self.faults(full_entry(ONE_POINT, at('negative', 'rest')), [decided('negative', 'rest')])
        self.assertEqual(faults, ["default.reading 'rest' is no [[reading]] of the entry", self.REST_NOT_READ])

    def test_rest_refused_without_a_registry(self):
        # no registry, no kind: rest is checked against the entry alone, as any name is
        faults = self.faults(full_entry(ONE_POINT, at('negative', 'rest')), None)
        self.assertEqual(faults, ["default.reading 'rest' is no [[reading]] of the entry"])

    def test_other_names_need_a_reading(self):
        faults = self.faults(full_entry(ONE_POINT, at('negative', 'no-value')),
                             [decided('negative', 'no-value', depart=True)])
        self.assertEqual(faults, ["default.reading 'no-value' is no [[reading]] of the entry",
                                  "the registry's parameter negative gives default 'no-value', no [[reading]] "
                                  "of this entry"])

    def test_departure_at_a_point_no_reading_names(self):
        # the registry's point length is the registry's, and the entry's readings are of direction
        # alone: rest at length is no reading of that point, departure or not
        e = full_entry(TWO_POINTS, [at('direction-choice', 'before', 'direction'), at('at-length', 'rest', 'length')])
        rows = [decided('direction-choice', 'before', 'direction'), decided('at-length', 'rest', 'length', depart=True)]
        self.assertEqual(self.faults(e, rows),
                         ["default[1].reading 'rest' is no [[reading]] of the entry",
                          "default[1]: 'rest' is no reading of point length, whose readings are those "
                          "whose points name it: []",
                          "the registry's parameter at-length gives default 'rest', no [[reading]] of this "
                          "entry's point length"])

    def test_registry_row_alone(self):
        # a row's default and picks are read against the entry's readings, aliases included, of
        # another entry's rows nothing. The entry's shape (an alias beside an own reading at one point)
        # cannot pass check_entry, whose alias_faults refuses own readings and aliases at one point: the
        # case exercises registry_reading_faults alone
        e = full_entry(ONE_POINT, at('negative', 'from-start'))
        e['reading'].append({'name': 'alias', 'same_as': 'kk:t97-other/x'})
        rows = [decided('negative', 'from-start'), dict(decided('elsewhere', 'unknown'), entry='kk:t97-other')]
        self.assertEqual(check.registry_reading_faults(e, rows), [])
        self.assertEqual(check.registry_reading_faults(e, [decided('negative', 'alias')]), [])
        self.assertEqual(check.registry_reading_faults(e, [dict(decided('negative', 'from-start'), picks=['x'])]),
                         ["the registry's parameter negative gives picks 'x', no [[reading]] of this entry"])

    def test_rest_of_another_point_is_not_this_one(self):
        # at an entry of several points a row of a point names a reading of that point: rest of
        # another point is no reading of this one
        e = full_entry({'before': ['direction'], 'rest': ['rounding'], 'after': ['direction']}, None)
        self.assertEqual(check.registry_reading_faults(e, [decided('direction-choice', 'rest', 'direction')]),
                         ["the registry's parameter direction-choice gives default 'rest', no [[reading]] of "
                          "this entry's point direction"])
        self.assertEqual(check.registry_reading_faults(e, [decided('rounding-choice', 'rest', 'rounding')]), [])

    def test_an_undecided_row_is_read_too(self):
        # an undecided row gives no name, so nothing is read of it; a row of any status that gives a
        # default or picks gives readings of the entry
        undecided = {'name': 'q', 'entry': f'kk:{DEPARTS}', 'status': 'undecided', 'reason': 'Open.'}
        self.assertEqual(check.registry_reading_faults(full_entry(ONE_POINT, None), [undecided]), [])
        row = dict(decided('negative', 'no-value'), status='undecided')
        self.assertEqual(check.registry_reading_faults(full_entry(ONE_POINT, None), [row]),
                         ["the registry's parameter negative gives default 'no-value', no [[reading]] of this entry"])

    def test_check_entry_reads_the_departure(self):
        # check_entry: a rest default on a departure with no rest reading fails cause 1, as off one;
        # with the reading it passes causes 1 and 4 and stops at the missing evidence.json
        for readings, row in ((ONE_POINT, decided('negative', 'rest', depart=True)),
                              (ONE_POINT, decided('negative', 'rest')),
                              (dict(ONE_POINT, rest=None), decided('negative', 'rest', depart=True))):
            e = full_entry(readings, at('negative', 'rest'))
            with self.subTest(readings=sorted(readings), depart=row.get('kind')), tempfile.TemporaryDirectory() as tmp:
                directory = os.path.join(tmp, 'texts', DEPARTS)
                os.makedirs(directory)
                with open(os.path.join(directory, f'{DEPARTS}.kore'), 'w') as f:
                    f.write('placeholder\n')
                with mock.patch.object(check, 'load', return_value=(e, None)):
                    _, line, _, _ = check.check_entry(directory, DEPART_INDEX, None, [row])
                if 'rest' in readings:
                    self.assertIn('FAIL stale: no evidence.json', line)
                else:
                    self.assertIn("FAIL schema: default.reading 'rest' is no [[reading]] of the entry", line)

    # a settled entry: a decided row decides no settled entry, a departure as any other (a8,
    # 2026-11-30, which removed the settled departure of 2026-11-28), and its default is no reading
    # of the entry, which has none

    SETTLED_FAULTS = ['the registry decides parameter negative of this entry, which has no default',
                      "the registry's parameter negative gives default 'rest', no [[reading]] of this entry"]

    def test_settled_departure_refused(self):
        self.assertEqual(self.faults(settled_entry(), [decided('negative', 'rest', depart=True)], SETTLED_INDEX),
                         self.SETTLED_FAULTS)

    def test_settled_departure_citing_its_own_entry_refused(self):
        # a text column citing the entry's settled ruling makes no difference now
        row = decided('negative', 'rest', depart=True)
        row['columns'] = [dict(COLUMNS[0], evidence=f'krs/semantics/kore/texts/{DEPARTS}/entry.toml:12'), COLUMNS[1]]
        self.assertEqual(self.faults(settled_entry(), [row], SETTLED_INDEX), self.SETTLED_FAULTS)

    def test_settled_departure_with_a_default_refused(self):
        faults = self.faults(settled_entry(at('negative', 'rest')), [decided('negative', 'rest', depart=True)],
                             SETTLED_INDEX)
        self.assertEqual(faults, ['default stands at an unsettled entry only: a settled entry leaves no point open',
                                  "default.reading 'rest' is no [[reading]] of the entry",
                                  self.REST_NOT_READ])

    def test_settled_non_departure_without_a_default_refused(self):
        faults = self.faults(settled_entry(), [decided('negative', 'rest')], SETTLED_INDEX)
        self.assertEqual(faults, self.SETTLED_FAULTS)

    def test_unsettled_departure_without_a_default_refused(self):
        e = full_entry(ONE_POINT, None)
        del e['default']
        faults = self.faults(e, [decided('negative', 'rest', depart=True)])
        self.assertEqual(faults, ['the registry decides parameter negative of this entry, which has no default',
                                  self.REST_NOT_READ])

    def test_check_entry_refuses_a_settled_departure(self):
        # a settled entry with a decided row and no default fails cause 4, the row a departure or not
        with tempfile.TemporaryDirectory() as tmp:
            directory = os.path.join(tmp, 'texts', DEPARTS)
            os.makedirs(directory)
            with open(os.path.join(directory, f'{DEPARTS}.kore'), 'w') as f:
                f.write('placeholder\n')
            with mock.patch.object(check, 'load', return_value=(settled_entry(), None)):
                for row in (decided('negative', 'rest', depart=True), decided('negative', 'rest')):
                    with self.subTest(depart=row.get('kind')):
                        _, line, _, _ = check.check_entry(directory, SETTLED_INDEX, None, [row])
                        self.assertIn('FAIL registry: the registry decides parameter negative of this entry, '
                                      'which has no default', line)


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
