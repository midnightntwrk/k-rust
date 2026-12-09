#!/usr/bin/env python3
"""Tests of check.py's taken-reading nomodel (k-rust-a8, 2026-11-30; SCHEMA.md 2.3, the nomodel row,
and 2.4, "A reading alias"): python3 -I tools/test_check_nomodel_reading.py.

Under a reading under which the text has no model, the end names that reading's id,
kk:<id>[/<point>]#<reading> (kk:t764-array-sort#maps), not the entry alone. Only an end under that
reading names it: a case alias's [reading.kore.end] its target's reading id (the target entry alone
still passes there), a reading's own [reading.kore.end] the reading's own id. A strict end names an
entry, never a reading id, and a plain id there keeps the settled rule. A reading id whose entry is
none of the catalogue's, or that is not the reading the end is under, is a fault.

The entries are test_check_nomodel.py's, dicts in the shape of cases/c1343-array-value-identity; no
test here holds KORE or K text."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402
import test_check_nomodel as base  # noqa: E402
from test_check_nomodel import CASE, FINAL, OTHER, TARGET, case_entry, text_entry  # noqa: E402


def nomodel_of(hid):
    return {'kore': {'end': {'nomodel': [hid]}}}


class AliasReadingId(unittest.TestCase):
    """A case alias's end may name its target's reading id, the reading it takes."""

    # the package and its two texts, as test_check_nomodel.py's AliasEnd builds them (its own tests
    # run there, not here)
    setUp = base.AliasEnd.setUp
    passes = base.AliasEnd.passes
    fails = base.AliasEnd.fails

    def test_the_target_reading_id_passes(self):
        self.passes(case_entry(nomodel_of(f'kk:{TARGET}#first')))

    def test_the_target_entry_alone_still_passes(self):
        self.passes(case_entry(nomodel_of(f'kk:{TARGET}')))

    def test_another_reading_of_the_target_is_refused(self):
        # an existing reading id, but not the one the alias takes
        self.fails(case_entry(nomodel_of(f'kk:{TARGET}#second')),
                   f'reading[0].kore.end.nomodel: kk:{TARGET}#second is a reading id, and the end is '
                   f'not under that reading (it is under kk:{TARGET}#first)')

    def test_a_reading_id_of_another_entry_is_refused(self):
        self.fails(case_entry(nomodel_of(f'kk:{OTHER}#first')),
                   f'reading[0].kore.end.nomodel: kk:{OTHER}#first is a reading id, and the end is not '
                   'under that reading')

    def test_a_reading_id_of_no_entry_is_refused(self):
        self.fails(case_entry(nomodel_of('kk:t99-absent#first')),
                   'reading[0].kore.end.nomodel: kk:t99-absent#first names no entry by its full id')

    def test_a_strict_end_naming_a_reading_id_is_refused(self):
        self.fails(case_entry({'finals': [FINAL]}, end={'nomodel': [f'kk:{TARGET}#first']}),
                   f'ruling.kore.end.nomodel: kk:{TARGET}#first is a reading id, and the end is not under '
                   'that reading: a strict or default-mode end names an entry')

    def test_a_strict_end_naming_the_case_reading_is_refused(self):
        self.fails(case_entry({'finals': [FINAL]}, end={'nomodel': [f'kk:{CASE}#blocks']}),
                   f'ruling.kore.end.nomodel: kk:{CASE}#blocks is a reading id')


class ReadingOwnId(unittest.TestCase):
    """A reading that is no alias may name its own id in its end's nomodel."""

    INDEX = {TARGET: 'unsettled', OTHER: 'unsettled'}

    def faults(self, hid):
        e = text_entry(TARGET)
        e['ruling']['kore'] = {'end': {'open': f'kk:{TARGET}'}}
        e['reading'][0]['kore'] = {'end': {'nomodel': [hid]}}
        # the faults of its nomodel alone (the placeholder entry's text is no KORE text, a fault
        # of its own)
        return [f for f in check.reading_end_faults(e, '/nonexistent/texts/' + TARGET, self.INDEX)
                if '.nomodel' in f]

    def test_its_own_reading_id_passes(self):
        self.assertEqual(self.faults(f'kk:{TARGET}#first'), [])

    def test_another_reading_of_its_entry_is_refused(self):
        self.assertEqual(self.faults(f'kk:{TARGET}#second'),
                         [f'reading[0].kore.end.nomodel: kk:{TARGET}#second is a reading id, and the end '
                          f'is not under that reading (it is under kk:{TARGET}#first)'])

    def test_a_reading_name_its_entry_lacks_is_refused(self):
        self.assertEqual(len(self.faults(f'kk:{TARGET}#third')), 1)

    def test_the_plain_entry_keeps_the_settled_rule(self):
        self.assertIn(f'reading[0].kore.end.nomodel: kk:{TARGET} is not settled',
                      self.faults(f'kk:{TARGET}'))


if __name__ == '__main__':
    unittest.main()
