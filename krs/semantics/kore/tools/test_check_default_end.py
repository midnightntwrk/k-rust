#!/usr/bin/env python3
"""Tests of check.py's structural rules on [ruling.kore.default_end] (SCHEMA.md 2.3, "The
default-mode end"; a8's ruling (D)): python3 tools/test_check_default_end.py.

check.py checks structure only. Where a decided entry (one with a [default] or [[default]]) has an
open [ruling.kore].end and no default_end, it reports the entry as pending (default_end_absent);
and of a default_end it checks which reading or picks it claims to restate: each parameter of its
readings is the [default] of the entry or of one it rests on, with that default's reading or one of
its policy's picks. That default_end equals the end of the reading it restates is compared by
native/tools/expect.ts through the binding (DEFAULT_END_RESTATES), never here. The entries are
built as dicts, the tables an entry.toml parses to; no file is read, and the one end form used is
refused, which names an entry and needs no start, so that no test here holds KORE or K text."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

OWN = 't95-decided'
SETTLED = 't96-settled'
INDEX = {OWN: 'unsettled', SETTLED: 'settled'}
READINGS = ['smaller', 'larger']


def default(**fields):
    out = {'parameter': 'two-numbers', 'decided_by': 'KCore', 'reason': 'KCore\'s reason.'}
    out.update(fields)
    return out


SINGLE = default(reading='smaller')
POLICY = default(policy='least-candidate', picks=['smaller', 'larger'])
SEVERAL = [default(reading='smaller', point='first'),
           default(parameter='other-numbers', reading='larger', point='second')]


def entry(end=None, default_end=None, dflt=None):
    """A decided text entry of one open point, its own: its strict end, default_end and default."""
    kore = {}
    if end is not None:
        kore['end'] = end
    if default_end is not None:
        kore['default_end'] = default_end
    out = {'id': OWN, 'kind': 'text', 'rests_on': [f'kk:{SETTLED}'],
           'text': {'files': [f'{OWN}.kore'], 'kompile': 'not-run'},
           'ruling': {'status': 'unsettled', 'kore': kore},
           'reading': [{'name': n} for n in READINGS]}
    if dflt is not None:
        out['default'] = dflt
    return out


OPEN = {'open': f'kk:{OWN}'}


def under(**readings):
    """A default_end of the refused form under the readings named."""
    return {'refused': f'kk:{SETTLED}', 'readings': readings}


class Absent(unittest.TestCase):
    def test_decided_with_an_open_end_and_no_default_end(self):
        self.assertTrue(check.default_end_absent(entry(OPEN, dflt=SINGLE)))

    def test_several_points_with_an_open_end_and_no_default_end(self):
        self.assertTrue(check.default_end_absent(entry(OPEN, dflt=SEVERAL)))

    def test_a_policy_with_an_open_end_and_no_default_end(self):
        self.assertTrue(check.default_end_absent(entry(OPEN, dflt=POLICY)))

    def test_decided_with_a_default_end(self):
        self.assertFalse(check.default_end_absent(entry(OPEN, under(**{'two-numbers': 'smaller'}), SINGLE)))

    def test_not_decided(self):
        self.assertFalse(check.default_end_absent(entry(OPEN)))

    def test_decided_with_an_exact_end(self):
        # where the strict end is exact it is the default-mode end too, and is not repeated
        self.assertFalse(check.default_end_absent(entry({'refused': f'kk:{SETTLED}'}, dflt=SINGLE)))

    def test_decided_with_no_end(self):
        # a text with no run states no end, and so no default-mode end
        self.assertFalse(check.default_end_absent(entry(dflt=SINGLE)))

    def test_no_ruling_kore(self):
        e = entry(dflt=SINGLE)
        del e['ruling']['kore']
        self.assertFalse(check.default_end_absent(e))


class Restates(unittest.TestCase):
    """Which reading or picks a default_end claims to restate (default_end_faults)."""

    def faults(self, default_end, dflt):
        return check.default_end_faults(entry(OPEN, default_end, dflt), '/nonexistent/texts/' + OWN, INDEX)

    def test_the_default_reading(self):
        self.assertEqual(self.faults(under(**{'two-numbers': 'smaller'}), SINGLE), [])

    def test_another_reading_than_the_default(self):
        faults = self.faults(under(**{'two-numbers': 'larger'}), SINGLE)
        self.assertTrue(any("where the default of kk:t95-decided is 'smaller'" in f for f in faults), faults)

    def test_a_pick_of_the_policy(self):
        self.assertEqual(self.faults(under(**{'two-numbers': 'larger'}), POLICY), [])

    def test_no_pick_of_the_policy(self):
        faults = self.faults(under(**{'two-numbers': 'rest'}), POLICY)
        self.assertTrue(any('a pick of' in f for f in faults), faults)

    def test_a_parameter_of_no_default(self):
        faults = self.faults(under(**{'no-such-parameter': 'smaller'}), SINGLE)
        self.assertTrue(any('is the [default] parameter of no entry' in f for f in faults), faults)

    def test_no_reading_for_the_decided_id(self):
        faults = self.faults({'refused': f'kk:{SETTLED}', 'readings': {}}, SINGLE)
        self.assertTrue(any('non-empty table' in f for f in faults), faults)
        self.assertTrue(any('names no reading for kk:t95-decided' in f for f in faults), faults)

    def test_one_point_of_several(self):
        self.assertEqual(self.faults(under(**{'two-numbers': 'smaller'}), SEVERAL), [])

    def test_beside_an_exact_end(self):
        e = entry({'refused': f'kk:{SETTLED}'}, under(**{'two-numbers': 'smaller'}), SINGLE)
        faults = check.default_end_faults(e, '/nonexistent/texts/' + OWN, INDEX)
        self.assertTrue(any('beside an open ruling.kore.end only' in f for f in faults), faults)


if __name__ == '__main__':
    unittest.main()
