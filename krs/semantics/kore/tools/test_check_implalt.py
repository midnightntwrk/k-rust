#!/usr/bin/env python3
"""Tests that check.py admits no implementation's alternative on a departure row (SCHEMA.md 2.4,
"Departure rows"): python3 -I tools/test_check_implalt.py.

A default, or a pick of a policy, is one of its entry's [[reading]] names (KCore's rel61, a8,
2026-11-30, which removed the registry header's clause that let a departure name an alternative
only an implementation shows; READNAME, a8, 2026-11-30, which withdrew the departure's rest with no
reading), and so is the registry row's own default and each of its picks. So an outcome that a
measured kompile, haskell or llvm column of the row agrees with is refused as any other name that
is no reading. The six cases are KCore's (kcore/kcore-spec/test/kk-ids-depart.sh: impl-depart,
impl-pick, impl-krust, impl-departs, impl-unmeasured, impl-plain), each refused there as here.
kkids's rest on a departure with no rest reading is refused here since READNAME (Rest). The entries and the registry rows are built as dicts, the
TOML tables an entry.toml and kcore/open-points.toml would parse to; no test here holds KORE or K
text."""
import os
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

EID = 't98-impl-alternative'
INDEX = {EID: 'unsettled'}
# a file of this checkout, as KCore's cases cite one
EVIDENCE = 'kcore/open-points.toml:1'
TEXT_DEPARTS = {'source': 'text', 'outcome': 'chosen', 'relation': 'departs', 'mutant': 'chosen',
                'evidence': EVIDENCE}
IMPL = {'source': 'llvm', 'outcome': 'shown', 'relation': 'agrees', 'evidence': EVIDENCE}
ONE_POINT = {'chosen': None, 'other': None}
REFUSED = "default.reading 'shown' is no [[reading]] of the entry"


def unread(name, field='default', parameter=None, point=None):
    """The registry's fault at a row whose default (or a pick) is no reading of the entry (of its
    point, at a row of one)."""
    of = 'this entry' if point is None else f"this entry's point {point}"
    return f"the registry's parameter {parameter or 'impl-' + name} gives {field} {name!r}, no [[reading]] of {of}"


def entry(readings, default):
    """An unsettled text entry of EID: `readings` maps each reading's name to its points (None at an
    entry of one point), each with a value. Its one text file is a placeholder no test reads."""
    out = {'id': EID, 'kind': 'text', 'subject': 'A subject.',
           'text': {'files': [f'{EID}.kore'], 'kompile': 'not-run'},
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


def at(parameter, reading, point=None):
    out = {'parameter': parameter, 'reading': reading, 'decided_by': 'KCore', 'reason': 'KCore\'s reason.'}
    if point is not None:
        out['point'] = point
    return out


def policy(parameter, picks):
    return {'parameter': parameter, 'policy': 'by-instance', 'picks': picks, 'decided_by': 'KCore',
            'reason': 'KCore\'s reason.'}


def row(name, choice, columns=None, point=None):
    """A decided registry row of EID; `choice` is its default, or (policy, picks); a departure row
    with `columns` where they are given, a plain row otherwise."""
    out = {'name': name, 'entry': f'kk:{EID}', 'status': 'decided', 'reason': 'KCore\'s reason.'}
    if isinstance(choice, tuple):
        out['policy'], out['picks'] = choice
    else:
        out['default'] = choice
    if point is not None:
        out['point'] = point
    if columns is not None:
        out['kind'], out['columns'] = 'depart', columns
    return out


def faults(e, rows):
    """The entry's faults of cause 1 (the placeholder text file aside) and of cause 4."""
    schema = [f for f in check.schema_faults(e, '/nonexistent/texts/' + EID, INDEX)
              if not f.startswith('text.files')]
    return (schema + check.open_point_faults(e, rows) + check.reading_value_faults(e, rows)
            + check.registry_reading_faults(e, rows))


class KCoreCases(unittest.TestCase):
    """KCore's six cases, each an entry of one point whose readings are chosen and other: every one
    refused."""

    def test_impl_depart(self):
        # a default only a measured llvm column shows, which agrees with it, on a departure row
        rows = [row('impl-depart', 'shown', [TEXT_DEPARTS, IMPL])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-depart', 'shown')), rows),
                         [REFUSED, unread('shown', parameter='impl-depart')])

    def test_impl_pick(self):
        rows = [row('impl-pick', ('by-instance', ['chosen', 'shown']), [TEXT_DEPARTS, IMPL])]
        self.assertEqual(faults(entry(ONE_POINT, policy('impl-pick', ['chosen', 'shown'])), rows),
                         ["default.picks: 'shown' is no [[reading]] of the entry",
                          unread('shown', 'picks', 'impl-pick')])

    def test_impl_krust(self):
        rows = [row('impl-krust', 'shown', [TEXT_DEPARTS, dict(IMPL, source='krust')])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-krust', 'shown')), rows),
                         [REFUSED, unread('shown', parameter='impl-krust')])

    def test_impl_departs(self):
        rows = [row('impl-departs', 'shown', [dict(IMPL, relation='departs', mutant='shown')])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-departs', 'shown')), rows),
                         [REFUSED, unread('shown', parameter='impl-departs')])

    def test_impl_unmeasured(self):
        rows = [row('impl-unmeasured', 'shown', [TEXT_DEPARTS, {'source': 'llvm', 'outcome': 'unmeasured'}])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-unmeasured', 'shown')), rows),
                         [REFUSED, unread('shown', parameter='impl-unmeasured')])

    def test_impl_plain(self):
        # off a departure row the faults are the same
        rows = [row('impl-plain', 'shown')]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-plain', 'shown')), rows),
                         [REFUSED, unread('shown', parameter='impl-plain')])


class Rest(unittest.TestCase):
    """Rest is a name as any other, on a departure too (READNAME, a8, 2026-11-30): the entry defines
    it as a reading, or a default or pick of it is refused."""

    def test_rest_on_a_departure_needs_its_reading(self):
        rows = [row('rest-depart', 'rest', [TEXT_DEPARTS, IMPL])]
        self.assertEqual(faults(entry(ONE_POINT, at('rest-depart', 'rest')), rows),
                         ["default.reading 'rest' is no [[reading]] of the entry",
                          unread('rest', parameter='rest-depart')])
        self.assertEqual(faults(entry(dict(ONE_POINT, rest=None), at('rest-depart', 'rest')), rows), [])

    def test_rest_off_a_departure(self):
        rows = [row('rest-plain', 'rest')]
        self.assertEqual(faults(entry(ONE_POINT, at('rest-plain', 'rest')), rows),
                         ["default.reading 'rest' is no [[reading]] of the entry",
                          unread('rest', parameter='rest-plain')])

    def test_no_departure_helpers(self):
        # the departure's allowance is gone with its helpers
        for name in ('depart_names', 'depart_keys', 'departure_of', 'departure_allows', 'REST'):
            with self.subTest(name=name):
                self.assertFalse(hasattr(check, name))

    def test_no_implementation_helpers(self):
        # the allowance's helpers are gone, so nothing can read an implementation column as a name
        for name in ('implementation_outcomes', 'evidence_file', 'IMPLEMENTATION_SOURCES'):
            with self.subTest(name=name):
                self.assertFalse(hasattr(check, name))


class SeveralPoints(unittest.TestCase):
    """At an entry of several points a departure's point admits the readings of that point alone."""

    READINGS = {'before': ['direction'], 'after': ['direction']}

    def entry(self, rounding):
        return entry(self.READINGS, [at('direction-choice', 'before', 'direction'),
                                     at('rounding-choice', rounding, 'rounding')])

    def test_alternative_at_the_departure_point(self):
        rows = [row('direction-choice', 'before', point='direction'),
                row('rounding-choice', 'shown', [TEXT_DEPARTS, IMPL], point='rounding')]
        self.assertEqual(faults(self.entry('shown'), rows),
                         ["default[1].reading 'shown' is no [[reading]] of the entry",
                          "default[1]: 'shown' is no reading of point rounding, whose readings are those "
                          "whose points name it: []",
                          unread('shown', parameter='rounding-choice', point='rounding')])

    def test_rest_at_the_departure_point(self):
        rows = [row('direction-choice', 'before', point='direction'),
                row('rounding-choice', 'rest', [TEXT_DEPARTS, IMPL], point='rounding')]
        self.assertEqual(faults(self.entry('rest'), rows),
                         ["default[1].reading 'rest' is no [[reading]] of the entry",
                          "default[1]: 'rest' is no reading of point rounding, whose readings are those "
                          "whose points name it: []",
                          unread('rest', parameter='rounding-choice', point='rounding')])
        e = entry(dict(self.READINGS, rest=['rounding']), [at('direction-choice', 'before', 'direction'),
                                                           at('rounding-choice', 'rest', 'rounding')])
        self.assertEqual(faults(e, rows), [])


class CheckEntry(unittest.TestCase):
    def test_check_entry_refuses_the_alternative(self):
        # check_entry: the alternative an agreeing llvm column shows fails cause 1
        e = entry(ONE_POINT, at('impl-depart', 'shown'))
        with tempfile.TemporaryDirectory() as tmp:
            directory = os.path.join(tmp, 'texts', EID)
            os.makedirs(directory)
            with open(os.path.join(directory, f'{EID}.kore'), 'w') as f:
                f.write('placeholder\n')
            with mock.patch.object(check, 'load', return_value=(e, None)):
                _, line, _, _ = check.check_entry(directory, INDEX, None,
                                                  [row('impl-depart', 'shown', [TEXT_DEPARTS, IMPL])])
                self.assertIn('FAIL schema: ' + REFUSED, line)


if __name__ == '__main__':
    unittest.main()
