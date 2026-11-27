#!/usr/bin/env python3
"""Tests of check.py's readings report (MUTCHECK): python3 tools/test_check_readings.py.

Each test writes a package of TOML files only: texts/<id>/entry.toml (an entry's id, readings and
default), native/READINGS.toml, native/controls/<c>/end.toml (blocks and the hypotheses they name),
native/MUTATIONS.toml (a mutant's id and misunderstanding) and native/kink.lock (its verdict). No
file here holds KORE or K text: a block's end is a placeholder string, never read."""
import contextlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
import weakref

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

ONE = '''id = "t91-one-point"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "first"
[[reading]]
name = "second"
[[reading]]
name = "third"
[default]
parameter = "one-meaning"
reading = "first"
decided_by = "KCore"
'''

SEVERAL = '''id = "t92-several-points"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "rest"
points = ["left", "right"]
[[reading]]
name = "left-own"
points = ["left"]
[[default]]
point = "left"
parameter = "left-meaning"
reading = "left-own"
decided_by = "KCore"
[[default]]
point = "right"
parameter = "right-meaning"
reading = "rest"
decided_by = "KCore"
'''

POLICY = '''id = "t93-policy"
kind = "text"
[ruling]
status = "unsettled"
[[reading]]
name = "low"
[[reading]]
name = "high"
[default]
parameter = "pick-meaning"
policy = "least-candidate"
picks = ["low", "high"]
decided_by = "KCore"
'''


def hypothesis(hid):
    return f'[[hypothesis]]\nid = "{hid}"\n'


def mutation(mid, text):
    return f'[[mutation]]\nid = "{mid}"\nmisunderstanding = "{text}"\n'


def verdict(mid, status='killed', killer='native/controls/c9-x/kore-k.toml'):
    row = f'[[run.mutation]]\nid = "{mid}"\nstatus = "{status}"\n'
    return row + (f'killer = "{killer}"\n' if killer else '')


def block(readings, unsupported=None):
    names = ', '.join(f'"{r}"' for r in readings)
    out = f'[[end]]\nreadings = [{names}]\n'
    return out + (f'unsupported = "{unsupported}"\n' if unsupported else 'finals = ["placeholder"]\n')


class Package:
    def __init__(self, entries, readings='', controls=None, mutations='', lock=''):
        self.root = tempfile.mkdtemp()
        weakref.finalize(self, shutil.rmtree, self.root, True)
        for text in entries:
            eid = text.split('"', 2)[1]
            self.write(os.path.join('texts', eid, 'entry.toml'), text)
        self.write('native/READINGS.toml', readings)
        for c, text in (controls or {}).items():
            self.write(os.path.join('native', 'controls', c, 'end.toml'), 'module = "M"\n' + text)
        self.write('native/MUTATIONS.toml', mutations)
        self.write('native/kink.lock', 'schema = "kink-flow-verdicts"\n[run]\n' + lock)

    def write(self, rel, text):
        path = os.path.join(self.root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w') as f:
            f.write(text)

    def report(self):
        return check.reading_coverage(self.root)

    def status(self, hid):
        return {r['id']: r['status'] for r in self.report()['ids']}[hid]


class Names(unittest.TestCase):
    def test_one_point(self):
        self.assertEqual(check.mutant_name('t91-one-point', 'second'), 't91-second-taken')

    def test_several_points(self):
        self.assertEqual(check.mutant_name('t92-several-points', 'rest', 'left'), 't92-left-rest-taken')

    def test_case_number(self):
        self.assertEqual(check.mutant_name('c14-fn-undef', 'x'), 'c14-x-taken')

    def test_flag_prints_and_refuses(self):
        p = Package([ONE, SEVERAL])
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check.main(['--mutant-name', 'kk:t92-several-points/right#rest', 'kk:t91-one-point#third'],
                              package=p.root)
        self.assertEqual(code, 0)
        self.assertEqual(out.getvalue().split('\n'), ['kk:t92-several-points/right#rest t92-right-rest-taken',
                                                     'kk:t91-one-point#third t91-third-taken', ''])
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            # a reading of several points has no id without its point
            self.assertEqual(check.main(['--mutant-name', 'kk:t92-several-points#rest'], package=p.root), 1)


class Default(unittest.TestCase):
    ID = 'kk:t91-one-point#first'

    def test_row_and_control(self):
        p = Package([ONE], hypothesis(self.ID), {'c9-x': block([self.ID])})
        self.assertEqual(p.status(self.ID), 'covered-by-default')

    def test_row_without_control(self):
        p = Package([ONE], hypothesis(self.ID))
        self.assertEqual(p.status(self.ID), 'uncovered(no-default-control; no-mutant)')

    def test_inadmissible_block_is_no_control(self):
        other = 'kk:t91-one-point#second'
        p = Package([ONE], hypothesis(self.ID),
                    {'c9-x': block([self.ID, other], unsupported=check.READINGS_INADMISSIBLE)})
        self.assertEqual(p.status(self.ID), 'uncovered(no-default-control; no-mutant)')

    def test_control_without_row(self):
        p = Package([ONE], '', {'c9-x': block([self.ID])})
        self.assertEqual(p.status(self.ID), 'uncovered(no-readings-row; no-mutant)')

    def test_default_falls_through_to_a_killed_mutant(self):
        p = Package([ONE], mutations=mutation('t91-first-taken', 'x'), lock=verdict('t91-first-taken'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(t91-first-taken)')

    def test_default_of_a_point(self):
        hid = 'kk:t92-several-points/right#rest'
        p = Package([SEVERAL], hypothesis(hid), {'c9-x': block([hid])})
        self.assertEqual(p.status(hid), 'covered-by-default')
        # rest is the default at right, not at left
        self.assertEqual(p.status('kk:t92-several-points/left#rest'), 'uncovered(no-mutant)')

    def test_policy_picks_are_no_default(self):
        p = Package([POLICY], hypothesis('kk:t93-policy#low'), {'c9-x': block(['kk:t93-policy#low'])})
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertFalse(rows['kk:t93-policy#low']['default'])
        self.assertTrue(rows['kk:t93-policy#low']['policy_pick'])
        self.assertEqual(rows['kk:t93-policy#low']['status'], 'uncovered(no-mutant)')


class Mutant(unittest.TestCase):
    ID = 'kk:t91-one-point#second'

    def test_by_rule_name(self):
        p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=verdict('t91-second-taken'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(t91-second-taken)')

    def test_by_claim(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(second-wins)')

    def test_by_short_claim(self):
        text = "(t91's reading second is taken)"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'covered-by-mutant(second-wins)')

    def test_bare_mention_is_no_claim(self):
        text = "t91's reading second, which the ruling leaves open"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)')

    def test_short_claim_needs_a_boundary(self):
        # t91's is not inside t191's
        text = "t191's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins', text), lock=verdict('second-wins'))
        self.assertEqual(p.status(self.ID), 'uncovered(no-mutant)')

    def test_point_needs_the_point_in_the_claim(self):
        text = "kk:t92-several-points's reading left-own taken as the ruling"
        p = Package([SEVERAL], mutations=mutation('own-wins', text), lock=verdict('own-wins'))
        self.assertEqual(p.status('kk:t92-several-points/left#left-own'),
                         'uncovered(no-readings-row; no-mutant)')
        text = "kk:t92-several-points/left's reading left-own taken as the ruling"
        p = Package([SEVERAL], mutations=mutation('own-wins', text), lock=verdict('own-wins'))
        # left-own is left's default, with no READINGS row: the killed mutant decides it
        self.assertEqual(p.status('kk:t92-several-points/left#left-own'), 'covered-by-mutant(own-wins)')

    def test_without_killer(self):
        for lock in ('', verdict('t91-second-taken', status='survived', killer=None),
                     verdict('t91-second-taken', killer=None)):
            p = Package([ONE], mutations=mutation('t91-second-taken', 'x'), lock=lock)
            self.assertEqual(p.status(self.ID), 'uncovered(mutant without killer: t91-second-taken)')

    def test_no_native_directory(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        path = os.path.join(tmp.name, 'texts', 't91-one-point')
        os.makedirs(path)
        with open(os.path.join(path, 'entry.toml'), 'w') as f:
            f.write(ONE)
        report = check.reading_coverage(tmp.name)
        self.assertEqual(report['counts'], {'covered-by-default': 0, 'covered-by-mutant': 0, 'uncovered': 3})


class Mismatch(unittest.TestCase):
    def test_taken_name_off_the_rule(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins-taken', text) + mutation('t91-third-taken', 'x'))
        report = p.report()
        self.assertEqual(report['mismatched_taken_names'],
                         [{'mutant': 'second-wins-taken', 'claims': ['kk:t91-one-point#second'],
                           'rule_names': ['t91-second-taken']}])

    def test_taken_name_claiming_nothing(self):
        p = Package([ONE], mutations=mutation('nothing-taken', 'x'))
        self.assertEqual(p.report()['mismatched_taken_names'],
                         [{'mutant': 'nothing-taken', 'claims': [], 'rule_names': []}])

    def test_claimer_without_suffix_is_listed_apart(self):
        text = "kk:t91-one-point's reading second taken as the ruling"
        p = Package([ONE], mutations=mutation('second-wins', text))
        report = p.report()
        self.assertEqual(report['mismatched_taken_names'], [])
        self.assertEqual([c['mutant'] for c in report['claimers_without_taken_suffix']], ['second-wins'])


class Report(unittest.TestCase):
    def test_json_and_no_run_line(self):
        hid = 'kk:t91-one-point#first'
        p = Package([ONE, SEVERAL], hypothesis(hid), {'c9-x': block([hid])},
                    mutation('t91-second-taken', 'x'), verdict('t91-second-taken'))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(check.main(['--readings-report'], package=p.root), 0)
        report = json.loads(out.getvalue())
        self.assertEqual(report['counts'], {'covered-by-default': 1, 'covered-by-mutant': 1, 'uncovered': 4})
        self.assertEqual(len(report['ids']), 6)
        line = check.readings_line(report)
        self.assertTrue(line.startswith('readings: report only: 6 reading ids, 1 covered-by-default, '
                                        '1 covered-by-mutant, 4 uncovered'), line)


if __name__ == '__main__':
    unittest.main()
