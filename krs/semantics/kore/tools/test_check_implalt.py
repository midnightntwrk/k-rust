#!/usr/bin/env python3
"""Tests of check.py's implementation-alternative rule on departure rows (SCHEMA.md 2.4,
"Departure rows"): python3 -I tools/test_check_implalt.py.

A default, or a pick of a policy, that is no [[reading]] of its entry passes where the registry row
it pairs with is a departure (kind = "depart") and the name is rest, or an outcome that a measured
kompile, haskell or llvm column of that row agrees with, its evidence an existing repo-relative file
(a8, 2026-11-28, kk:t142-float-inexact-rounding's nearest-even). The six cases are KCore's
(kcore/kcore-spec/test/kk-ids-depart.sh: impl-depart, impl-pick, impl-krust, impl-departs,
impl-unmeasured, impl-plain), so that check.py and kkids accept one set. The entries and the
registry rows are built as dicts, the TOML tables an entry.toml and kcore/open-points.toml would
parse to; no test here holds KORE or K text."""
import os
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

EID = 't98-impl-alternative'
INDEX = {EID: 'unsettled'}
# a file of this checkout, as KCore's cases cite one: the rule reads that it exists, never what it holds
EVIDENCE = 'kcore/open-points.toml:1'
TEXT_DEPARTS = {'source': 'text', 'outcome': 'chosen', 'relation': 'departs', 'mutant': 'chosen',
                'evidence': EVIDENCE}
IMPL = {'source': 'llvm', 'outcome': 'shown', 'relation': 'agrees', 'evidence': EVIDENCE}
ONE_POINT = {'chosen': None, 'other': None}
NOT_SHOWN = (', and neither rest nor an outcome that a measured kompile, haskell or llvm column of its '
             'departure row agrees with, its evidence an existing file of the checkout')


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
    """The entry's faults of cause 1 (the placeholder text file aside) and of cause 4, with the
    registry's departure names threaded in as check_entry threads them."""
    schema = [f for f in check.schema_faults(e, '/nonexistent/texts/' + EID, INDEX,
                                             departs=check.depart_names(e, rows))
              if not f.startswith('text.files')]
    return schema + check.open_point_faults(e, rows) + check.reading_value_faults(e, rows)


class KCoreCases(unittest.TestCase):
    """KCore's six cases, each an entry of one point whose readings are chosen and other."""

    def test_impl_depart(self):
        # a default only a measured llvm column shows, which agrees with it, on a departure row
        rows = [row('impl-depart', 'shown', [TEXT_DEPARTS, IMPL])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-depart', 'shown')), rows), [])

    def test_impl_pick(self):
        rows = [row('impl-pick', ('by-instance', ['chosen', 'shown']), [TEXT_DEPARTS, IMPL])]
        self.assertEqual(faults(entry(ONE_POINT, policy('impl-pick', ['chosen', 'shown'])), rows), [])

    def test_impl_krust(self):
        # krust is no evidence where it picks for itself
        rows = [row('impl-krust', 'shown', [TEXT_DEPARTS, dict(IMPL, source='krust')])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-krust', 'shown')), rows),
                         ["default.reading 'shown' is no [[reading]] of the entry" + NOT_SHOWN])

    def test_impl_departs(self):
        # a column that departs with the alternative shows it, and agrees with none
        rows = [row('impl-departs', 'shown', [dict(IMPL, relation='departs', mutant='shown')])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-departs', 'shown')), rows),
                         ["default.reading 'shown' is no [[reading]] of the entry" + NOT_SHOWN])

    def test_impl_unmeasured(self):
        rows = [row('impl-unmeasured', 'shown', [TEXT_DEPARTS, {'source': 'llvm', 'outcome': 'unmeasured'}])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-unmeasured', 'shown')), rows),
                         ["default.reading 'shown' is no [[reading]] of the entry" + NOT_SHOWN])

    def test_impl_plain(self):
        # off a departure row every name is a reading's, and the fault is the plain one
        rows = [row('impl-plain', 'shown')]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-plain', 'shown')), rows),
                         ["default.reading 'shown' is no [[reading]] of the entry"])


class Columns(unittest.TestCase):
    """What a column must be to show an alternative (implementation_outcomes, evidence_file)."""

    def test_each_implementation_source(self):
        for source in ('kompile', 'haskell', 'llvm'):
            with self.subTest(source=source):
                rows = [row('impl-depart', 'shown', [TEXT_DEPARTS, dict(IMPL, source=source)])]
                self.assertEqual(faults(entry(ONE_POINT, at('impl-depart', 'shown')), rows), [])

    def test_outcome_is_exact(self):
        # the outcome is the default's name as written; another spelling shows another name
        rows = [row('impl-depart', 'shown', [TEXT_DEPARTS, dict(IMPL, outcome='Shown')])]
        self.assertEqual(faults(entry(ONE_POINT, at('impl-depart', 'shown')), rows),
                         ["default.reading 'shown' is no [[reading]] of the entry" + NOT_SHOWN])

    def test_evidence_refused(self):
        # no file, an absolute path, a file outside the checkout, a line that is no positive number
        refused = ['kcore/no-such-file', os.path.join(check.REPOSITORY, 'kcore', 'open-points.toml'),
                   '../' + os.path.basename(check.REPOSITORY) + '-elsewhere/x', 'kcore/open-points.toml:zero',
                   'kcore/open-points.toml:0', 'kcore', None]
        for evidence in refused:
            with self.subTest(evidence=evidence):
                column = dict(IMPL, evidence=evidence) if evidence is not None else \
                    {k: v for k, v in IMPL.items() if k != 'evidence'}
                rows = [row('impl-depart', 'shown', [TEXT_DEPARTS, column])]
                self.assertEqual(faults(entry(ONE_POINT, at('impl-depart', 'shown')), rows),
                                 ["default.reading 'shown' is no [[reading]] of the entry" + NOT_SHOWN])

    def test_evidence_outside_the_checkout(self):
        # an existing file named by a relative path that leaves the checkout
        with tempfile.NamedTemporaryFile() as f:
            outside = os.path.relpath(f.name, check.REPOSITORY)
            self.assertTrue(outside.startswith('..'), outside)
            self.assertFalse(check.evidence_file(outside))

    def test_evidence_without_a_line(self):
        self.assertTrue(check.evidence_file('kcore/open-points.toml'))
        self.assertTrue(check.evidence_file('kcore/open-points.toml:12'))

    def test_depart_names(self):
        rows = [row('impl-depart', 'shown', [TEXT_DEPARTS, IMPL]), row('impl-plain', 'other', point='p'),
                dict(row('elsewhere', 'shown', [TEXT_DEPARTS, IMPL]), entry='kk:t97-other')]
        self.assertEqual(check.depart_names(entry(ONE_POINT, None), rows), {None: {'rest', 'shown'}})
        self.assertEqual(check.depart_names(entry(ONE_POINT, None), None), {})


class SeveralPoints(unittest.TestCase):
    """At an entry of several points the alternative is a name of the departure's point only."""

    READINGS = {'before': ['direction'], 'after': ['direction']}

    def entry(self, rounding):
        return entry(self.READINGS, [at('direction-choice', 'before', 'direction'),
                                     at('rounding-choice', rounding, 'rounding')])

    def test_alternative_at_the_departure_point(self):
        rows = [row('direction-choice', 'before', point='direction'),
                row('rounding-choice', 'shown', [TEXT_DEPARTS, IMPL], point='rounding')]
        self.assertEqual(faults(self.entry('shown'), rows), [])

    def test_alternative_krust_only(self):
        rows = [row('direction-choice', 'before', point='direction'),
                row('rounding-choice', 'shown', [TEXT_DEPARTS, dict(IMPL, source='krust')], point='rounding')]
        self.assertEqual(faults(self.entry('shown'), rows),
                         ["default[1].reading 'shown' is no [[reading]] of the entry" + NOT_SHOWN,
                          "default[1]: 'shown' is no reading of point rounding, whose readings are those "
                          "whose points name it: []"])

    def test_alternative_not_at_another_point(self):
        rows = [row('direction-choice', 'shown', point='direction'),
                row('rounding-choice', 'shown', [TEXT_DEPARTS, IMPL], point='rounding')]
        e = entry(self.READINGS, [at('direction-choice', 'shown', 'direction'),
                                  at('rounding-choice', 'shown', 'rounding')])
        self.assertEqual(faults(e, rows),
                         ["default[0].reading 'shown' is no [[reading]] of the entry",
                          "default[0]: 'shown' is no reading of point direction, whose readings are those "
                          "whose points name it: ['before', 'after']"])


class CheckEntry(unittest.TestCase):
    def test_check_entry_reads_the_alternative(self):
        # check_entry threads the registry's departure names into the schema cause: the alternative
        # passes causes 1 and 4 and stops at the missing evidence.json; shown by krust alone, it fails
        # cause 1
        e = entry(ONE_POINT, at('impl-depart', 'shown'))
        with tempfile.TemporaryDirectory() as tmp:
            directory = os.path.join(tmp, 'texts', EID)
            os.makedirs(directory)
            with open(os.path.join(directory, f'{EID}.kore'), 'w') as f:
                f.write('placeholder\n')
            with mock.patch.object(check, 'load', return_value=(e, None)):
                _, line, _, _ = check.check_entry(directory, INDEX, None,
                                                  [row('impl-depart', 'shown', [TEXT_DEPARTS, IMPL])])
                self.assertIn('FAIL stale: no evidence.json', line)
                krust = [row('impl-depart', 'shown', [TEXT_DEPARTS, dict(IMPL, source='krust')])]
                _, line, _, _ = check.check_entry(directory, INDEX, None, krust)
                self.assertIn("FAIL schema: default.reading 'shown' is no [[reading]] of the entry"
                              + NOT_SHOWN, line)


if __name__ == '__main__':
    unittest.main()
