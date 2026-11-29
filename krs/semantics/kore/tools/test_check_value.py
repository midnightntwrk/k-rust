#!/usr/bin/env python3
"""Tests of check.py's rules on a [[reading]]'s value (SCHEMA.md 2.4, "A reading's value";
k-rust-a8, READVALUE): python3 tools/test_check_value.py.

`value` is one of a closed set of four, a schema fault otherwise (schema_faults); at an entry of
several points it is a table keyed by exactly the reading's points, each value one of the four
(value_form_faults; k-rust-a8, Q1). Every reading of an
entry a registry row names carries it, the row paired by its `entry` as a [default] is, decided or
not: a reading without it is a registry fault (reading_value_faults), at an entry none of whose
readings has one too (k-rust-a8, 2026-11-28: the requirement is hard). At an entry of several
points every reading names a non-empty points, a fault before its value is read (points_faults). Which
value a reading claims is judged by hand from its text, and no test here judges one. The entries
are built as dicts, the tables an entry.toml parses to; no file is read, and no test holds KORE or
K text."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

OWN = 't95-valued'
INDEX = {OWN: 'unsettled'}
DIRECTORY = '/nonexistent/texts/' + OWN


def reading(name, value=None, points=None):
    out = {'name': name, 'statement': 'A statement.', 'answer': 'An answer.',
           'consequence': 'A consequence.'}
    if value is not None:
        out['value'] = value
    if points is not None:
        out['points'] = points
    return out


def entry(*readings):
    """An unsettled text entry of the readings given."""
    return {'id': OWN, 'kind': 'text', 'subject': 'A subject.',
            'text': {'files': [f'{OWN}.kore'], 'kompile': 'not-run'},
            'ruling': {'status': 'unsettled', 'reason': 'A reason.',
                       'basis': [{'source': 'manual', 'locator': 'manual.md:1', 'quote': 'A quote.'}]},
            'reading': list(readings)}


def row(status='decided', point=None, of=OWN, name='two-values'):
    out = {'name': name, 'entry': f'kk:{of}', 'status': status, 'reason': 'KCore\'s reason.',
           'lean': 'a lean'}
    if status == 'decided':
        out['default'] = 'first'
    if point is not None:
        out['point'] = point
    return out


def value_faults(e):
    return [f for f in check.schema_faults(e, DIRECTORY, INDEX) if '.value' in f]


class Form(unittest.TestCase):
    """The closed set of five (schema_faults; nomodel since k-rust-a8, 2026-11-29)."""

    def test_each_of_the_five(self):
        for v in ('some', 'none', 'some-or-none', 'not-a-value', 'nomodel'):
            with self.subTest(value=v):
                self.assertEqual(value_faults(entry(reading('first', v), reading('second', v))), [])

    def test_the_set_is_exactly_five(self):
        self.assertEqual(check.READING_VALUES, ('some', 'none', 'some-or-none', 'not-a-value', 'nomodel'))

    def test_a_value_outside_the_five(self):
        faults = value_faults(entry(reading('first', 'maybe'), reading('second', 'some')))
        self.assertEqual(len(faults), 1, faults)
        self.assertIn("reading[0].value 'maybe' is not one of", faults[0])

    def test_a_value_that_is_no_text(self):
        faults = value_faults(entry(reading('first', True), reading('second', 'some')))
        self.assertEqual(len(faults), 1, faults)

    def test_value_is_a_reading_key(self):
        faults = check.schema_faults(entry(reading('first', 'some'), reading('second', 'none')),
                                     DIRECTORY, INDEX)
        self.assertFalse(any('unknown field' in f for f in faults), faults)

    def test_no_value_is_no_schema_fault(self):
        # the requirement is the registry rule's, not the schema's
        self.assertEqual(value_faults(entry(reading('first'), reading('second'))), [])


class Table(unittest.TestCase):
    """At an entry of several points a reading's value is a table keyed by exactly its points
    (value_form_faults; k-rust-a8, Q1); at an entry of one point it is the plain string."""

    def test_keys_equal_points(self):
        e = entry(reading('first', {'zero': 'some', 'nan': 'some-or-none'}, ['zero', 'nan']),
                  reading('second', {'zero': 'none'}, ['zero']))
        self.assertEqual(value_faults(e), [])

    def test_each_of_the_four_in_a_table(self):
        for v in check.READING_VALUES:
            with self.subTest(value=v):
                e = entry(reading('first', {'zero': v}, ['zero']), reading('second', {'zero': v}, ['zero']))
                self.assertEqual(value_faults(e), [])

    def test_a_missing_key(self):
        e = entry(reading('first', {'zero': 'some'}, ['zero', 'nan']),
                  reading('second', {'zero': 'some'}, ['zero']))
        faults = value_faults(e)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[0].value has no key for nan', faults[0])

    def test_an_extra_key(self):
        e = entry(reading('first', {'zero': 'some', 'nan': 'some'}, ['zero']),
                  reading('second', {'zero': 'some'}, ['zero']))
        faults = value_faults(e)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[0].value has a key nan', faults[0])

    def test_a_missing_and_an_extra_key(self):
        e = entry(reading('first', {'zero': 'some', 'inf': 'some'}, ['zero', 'nan']),
                  reading('second', {'zero': 'some'}, ['zero']))
        self.assertEqual(len(value_faults(e)), 2)

    def test_a_value_outside_the_four_in_a_table(self):
        e = entry(reading('first', {'zero': 'maybe'}, ['zero']), reading('second', {'zero': 'some'}, ['zero']))
        faults = value_faults(e)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn("reading[0].value.zero 'maybe' is not one of", faults[0])

    def test_a_plain_string_at_an_entry_of_several_points(self):
        e = entry(reading('first', 'some', ['zero']), reading('second', {'zero': 'some'}, ['zero']))
        faults = value_faults(e)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[0].value', faults[0])
        self.assertIn('no table at an entry of several points', faults[0])

    def test_a_plain_string_at_a_reading_of_one_point_of_several(self):
        # the form is the entry's: a reading of one point at an entry of several still writes a table
        e = entry(reading('first', {'zero': 'some', 'nan': 'some'}, ['zero', 'nan']),
                  reading('second', 'some', ['nan']))
        faults = value_faults(e)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[1].value', faults[0])

    def test_a_table_at_an_entry_of_one_point(self):
        e = entry(reading('first', {'zero': 'some'}), reading('second', 'some'))
        faults = value_faults(e)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[0].value is a table at an entry of one point', faults[0])

    def test_a_reading_of_no_point_at_an_entry_of_several(self):
        # every reading at an entry of several points names a non-empty points (k-rust-a8,
        # 2026-11-28), so a reading without points there is a points fault, found before its value
        # is read: no value, the empty table included, is of its form, and none is judged
        base = reading('first', {'zero': 'some'}, ['zero'])
        for v in ({}, {'zero': 'some'}, 'some', None):
            with self.subTest(value=v):
                faults = check.schema_faults(entry(base, reading('second', v)), DIRECTORY, INDEX)
                self.assertTrue(any('reading[1] has no points at an entry of several points' in f
                                    for f in faults), faults)
                self.assertFalse(any('.value' in f for f in faults), faults)

    def test_an_empty_points_at_an_entry_of_several(self):
        base = reading('first', {'zero': 'some'}, ['zero'])
        faults = check.schema_faults(entry(base, reading('second', {}, [])), DIRECTORY, INDEX)
        self.assertTrue(any('reading[1].points is a non-empty list' in f for f in faults), faults)
        self.assertFalse(any('.value' in f for f in faults), faults)

    def test_no_points_fault_at_an_entry_of_one_point(self):
        faults = check.schema_faults(entry(reading('first', 'some'), reading('second', 'none')),
                                     DIRECTORY, INDEX)
        self.assertFalse(any('points' in f for f in faults), faults)

    def test_a_table_moves_the_ruling_hash_and_leaves_the_answer_hash(self):
        a = entry(reading('first', {'zero': 'some'}, ['zero']), reading('second', {'zero': 'none'}, ['zero']))
        b = entry(reading('first', {'zero': 'some'}, ['zero']),
                  reading('second', {'zero': 'some-or-none'}, ['zero']))
        c = entry(reading('first', None, ['zero']), reading('second', None, ['zero']))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(b))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(c))
        self.assertEqual(check.answer_hash(a), check.answer_hash(c))


class Required(unittest.TestCase):
    """Every reading of an entry a registry row names (reading_value_faults); the requirement is
    hard (k-rust-a8, 2026-11-28): no entry is pending."""

    def test_all_readings_valued(self):
        e = entry(reading('first', 'some'), reading('second', 'none'))
        self.assertEqual(check.reading_value_faults(e, [row()]), [])

    def test_one_reading_without_a_value(self):
        e = entry(reading('first', 'some'), reading('second'), reading('rest', 'some-or-none'))
        faults = check.reading_value_faults(e, [row()])
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[1] has no value', faults[0])

    def test_no_reading_valued_is_a_fault_at_each(self):
        e = entry(reading('first'), reading('second'))
        faults = check.reading_value_faults(e, [row()])
        self.assertEqual(len(faults), 2, faults)
        self.assertIn('reading[0] has no value', faults[0])
        self.assertIn('reading[1] has no value', faults[1])
        self.assertFalse(hasattr(check, 'value_pending'))

    def test_an_undecided_row_requires_it(self):
        e = entry(reading('first', 'none'), reading('second'))
        self.assertEqual(len(check.reading_value_faults(e, [row('undecided')])), 1)
        self.assertEqual(len(check.reading_value_faults(entry(reading('first'), reading('second')),
                                                        [row('undecided')])), 2)

    def test_no_row_requires_none(self):
        e = entry(reading('first', 'some'), reading('second'))
        rows = [row(of='t96-other')]
        self.assertEqual(check.reading_value_faults(e, rows), [])
        self.assertEqual(check.reading_value_faults(entry(reading('first'), reading('second')), rows), [])

    def test_no_registry_requires_none(self):
        self.assertEqual(check.reading_value_faults(entry(reading('first'), reading('second')), None), [])

    def test_several_points_require_every_reading(self):
        # an entry of several points: every reading, of whichever point, carries its value
        rows = [row(point='zero', name='at-zero'), row(point='nan', name='at-nan')]
        e = entry(reading('keeps', 'some', ['zero']), reading('flips', 'some', ['zero']),
                  reading('quiet', 'some', ['nan']), reading('signed-limits', None, ['nan']))
        faults = check.reading_value_faults(e, rows)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('reading[3] has no value', faults[0])

    def test_a_value_outside_the_four_still_counts_as_written(self):
        # the form is schema_faults'; the requirement asks only that the key stand
        e = entry(reading('first', 'maybe'), reading('second', 'some'))
        self.assertEqual(check.reading_value_faults(e, [row()]), [])


class Hashes(unittest.TestCase):
    """value is inside the ruling hash, as the whole [[reading]] is, and outside the answer hash."""

    def test_the_value_moves_the_ruling_hash(self):
        a = entry(reading('first', 'some'), reading('second', 'none'))
        b = entry(reading('first', 'some'), reading('second', 'some-or-none'))
        c = entry(reading('first'), reading('second'))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(b))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(c))

    def test_the_value_leaves_the_answer_hash(self):
        a = entry(reading('first', 'some'), reading('second', 'none'))
        c = entry(reading('first'), reading('second'))
        self.assertEqual(check.answer_hash(a), check.answer_hash(c))


if __name__ == '__main__':
    unittest.main()
