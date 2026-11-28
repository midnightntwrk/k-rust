#!/usr/bin/env python3
"""Tests of check.py's reading alias, `same_as` (k-rust-a8, 2026-11-28; SCHEMA.md 2.4, "A reading
alias"): python3 tools/test_check_same_as.py.

An alias holds `name` and `same_as = "kk:<id>[/<point>]#<reading>"` and nothing else. Its target is
a reading of the catalogue, no alias itself (no chain, no cycle), of a parameter with a registry
row; the aliasing entry carries no [default] for that point, and does not mix its own readings and
aliases at one point; its readings count toward "at least two readings" through their targets; its
coverage is exactly its target's; and same_as is inside the ruling hash.

Each test writes a package of TOML files only. A text entry quotes a placeholder declaration, so no
file of the package holds K or KORE text."""
import os
import shutil
import sys
import tempfile
import unittest
import weakref

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402
import test_check_readings as tr  # noqa: E402

HEAD = '''kind = "text"
subject = "s"
[text]
declaration = {{ source = "manual", locator = "x.md:1", quote = "q" }}
kompile = "not-run"
[ruling]
status = "unsettled"
reason = "r"
[[ruling.basis]]
source = "manual"
locator = "x.md:1"
quote = "q"
'''


def own(name):
    return f'[[reading]]\nname = "{name}"\nstatement = "s"\nanswer = "a"\nconsequence = "c"\n'


def alias(name, target, extra=''):
    return f'[[reading]]\nname = "{name}"\nsame_as = "{target}"\n{extra}'


def entry(eid, *readings, rests_on=(), tail=''):
    rests = f'rests_on = [{", ".join(chr(34) + r + chr(34) for r in rests_on)}]\n' if rests_on else ''
    return f'id = "{eid}"\n{rests}' + HEAD.format() + ''.join(readings) + tail


TARGET = 't95-target'
ALIASING = 't96-aliasing'
# the target, of one point, rests on the aliasing entry, as t425 rests on t212: an alias is no
# rests_on, so this is no cycle
TARGET_TEXT = entry(TARGET, own('low'), own('high'), rests_on=(f'kk:{ALIASING}',),
                    tail='[default]\nparameter = "target-meaning"\npolicy = "least-candidate"\n'
                         'picks = ["low", "high"]\ndecided_by = "KCore"\nreason = "r"\n')
GOOD = entry(ALIASING, alias('first', f'kk:{TARGET}#low'), alias('second', f'kk:{TARGET}#high'))
REGISTRY = tr.row('target-meaning', f'kk:{TARGET}', policy='least-candidate', picks=('low', 'high'))


class Catalogue:
    """A package of text entries, each `entry.toml` written from its text."""

    def __init__(self, *texts):
        self.root = tempfile.mkdtemp()
        weakref.finalize(self, shutil.rmtree, self.root, True)
        self.ids = []
        for text in texts:
            self.put(text)

    def put(self, text):
        eid = text.split('"', 2)[1]
        d = os.path.join(self.root, 'texts', eid)
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, 'entry.toml'), 'w') as f:
            f.write(text)
        self.ids.append(eid)
        return d

    def faults(self, eid):
        d = os.path.join(self.root, 'texts', eid)
        e, fault = check.load(d)
        assert e is not None, fault
        return check.schema_faults(e, d, check.index_of(self.root))


class AliasSchema(unittest.TestCase):
    def test_aliases_of_a_target_that_rests_on_the_aliasing_entry_pass(self):
        c = Catalogue(TARGET_TEXT, GOOD)
        self.assertEqual(c.faults(ALIASING), [])
        self.assertEqual(c.faults(TARGET), [])

    def test_an_alias_holds_name_and_same_as_only(self):
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'kk:{TARGET}#low', 'statement = "s"\n'),
                                         alias('second', f'kk:{TARGET}#high')))
        self.assertTrue(any('holds name and same_as only, not statement' in f for f in c.faults(ALIASING)))

    def test_a_missing_target(self):
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'kk:{TARGET}#none'),
                                         alias('second', f'kk:{TARGET}#high')))
        self.assertTrue(any(f'kk:{TARGET}#none is no reading id' in f for f in c.faults(ALIASING)))
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', 'kk:t97-absent#low'),
                                         alias('second', f'kk:{TARGET}#high')))
        self.assertTrue(any('kk:t97-absent#low is no reading id' in f for f in c.faults(ALIASING)))

    def test_a_target_not_of_the_reading_id_form(self):
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'{TARGET}#low'),
                                         alias('second', f'kk:{TARGET}#high')))
        self.assertTrue(any('is no reading id kk:<id>[/<point>]#<reading>' in f for f in c.faults(ALIASING)))

    def test_a_chain(self):
        middle = entry('t97-middle', alias('one', f'kk:{ALIASING}#first'), alias('two', f'kk:{ALIASING}#second'))
        c = Catalogue(TARGET_TEXT, GOOD, middle)
        faults = c.faults('t97-middle')
        self.assertEqual(len([f for f in faults if 'never a chain' in f]), 2, faults)

    def test_a_cycle(self):
        a = entry('t97-a', alias('one', 'kk:t98-b#one'), alias('two', f'kk:{TARGET}#high'))
        b = entry('t98-b', alias('one', 'kk:t97-a#one'), alias('two', f'kk:{TARGET}#low'))
        c = Catalogue(TARGET_TEXT, a, b)
        self.assertTrue(any('leads back to this reading: a cycle' in f for f in c.faults('t97-a')))

    def test_an_alias_of_itself_is_a_cycle(self):
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'kk:{ALIASING}#first'),
                                         alias('second', f'kk:{TARGET}#high')))
        self.assertTrue(any('a cycle' in f for f in c.faults(ALIASING)))

    def test_a_default_at_the_aliased_point(self):
        c = Catalogue(TARGET_TEXT, GOOD + '[default]\nparameter = "aliasing-meaning"\nreading = "first"\n'
                                          'decided_by = "KCore"\nreason = "r"\n')
        self.assertTrue(any('carries no [default]' in f for f in c.faults(ALIASING)))

    def test_a_mix_at_one_point(self):
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'kk:{TARGET}#low'), own('mine')))
        self.assertTrue(any('not both' in f for f in c.faults(ALIASING)))

    def test_an_alias_at_an_entry_of_several_points(self):
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'kk:{TARGET}#low'),
                                         own('mine') + 'points = ["left"]\n'))
        self.assertTrue(any('stands at an entry of one point only' in f for f in c.faults(ALIASING)))

    def test_aliases_count_toward_two_readings_through_their_targets(self):
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'kk:{TARGET}#low'),
                                         alias('again', f'kk:{TARGET}#low')))
        self.assertIn('an unsettled entry needs at least two readings', c.faults(ALIASING))
        c = Catalogue(TARGET_TEXT, entry(ALIASING, alias('first', f'kk:{TARGET}#low')))
        self.assertIn('an unsettled entry needs at least two readings', c.faults(ALIASING))


class AliasRegistry(unittest.TestCase):
    def test_a_target_with_a_registry_row(self):
        e = check.tomllib.loads(GOOD)
        self.assertEqual(check.alias_registry_faults(e, check.tomllib.loads(REGISTRY)['parameter']), [])

    def test_a_target_without_a_registry_row(self):
        e = check.tomllib.loads(GOOD)
        rows = check.tomllib.loads(tr.row('other-meaning', 'kk:t99-other', 'x'))['parameter']
        faults = check.alias_registry_faults(e, rows)
        self.assertEqual(len(faults), 2, faults)
        self.assertIn('a reading of no parameter with a registry row', faults[0])

    def test_the_row_of_the_target_point(self):
        e = check.tomllib.loads(entry(ALIASING, alias('first', f'kk:{TARGET}/left#low'),
                                      alias('second', f'kk:{TARGET}#high')))
        rows = check.tomllib.loads(REGISTRY)['parameter']
        faults = check.alias_registry_faults(e, rows)
        self.assertEqual(len(faults), 1, faults)
        self.assertIn('and point left', faults[0])


class AliasHash(unittest.TestCase):
    def test_same_as_is_inside_the_ruling_hash(self):
        a = check.tomllib.loads(GOOD)
        b = check.tomllib.loads(GOOD.replace(f'kk:{TARGET}#high', f'kk:{TARGET}#low'))
        self.assertNotEqual(check.ruling_hash(a), check.ruling_hash(b))


class AliasCoverage(unittest.TestCase):
    def test_an_alias_takes_its_target_status(self):
        p = tr.Package([tr.ONE, entry(ALIASING, alias('first', 'kk:t91-one-point#first'),
                                      alias('second', 'kk:t91-one-point#second'))],
                       mutations=tr.KILL_ALTERNATIVES[0], lock=tr.KILL_ALTERNATIVES[1],
                       defaults=tr.cite('kk:t91-one-point', 'one-meaning', 'kk:t91-one-point#first'),
                       unmutated='# no rows\n')
        rows = {r['id']: r for r in p.report()['ids']}
        for name, target in (('first', 'kk:t91-one-point#first'), ('second', 'kk:t91-one-point#second')):
            mine = rows[f'kk:{ALIASING}#{name}']
            self.assertEqual(mine['status'], rows[target]['status'])
            self.assertEqual(mine['same_as'], target)
        self.assertEqual(rows[f'kk:{ALIASING}#first']['status'], 'covered-by-default')
        self.assertTrue(rows[f'kk:{ALIASING}#second']['status'].startswith('covered-by-mutant('))

    def test_an_uncovered_target_leaves_its_alias_uncovered_as_the_target(self):
        p = tr.Package([tr.ONE, entry(ALIASING, alias('first', 'kk:t91-one-point#third'),
                                      alias('second', 'kk:t91-one-point#second'))])
        rows = {r['id']: r for r in p.report()['ids']}
        self.assertEqual(rows[f'kk:{ALIASING}#first']['status'], rows['kk:t91-one-point#third']['status'])
        self.assertTrue(rows[f'kk:{ALIASING}#first']['status'].startswith('uncovered('))

    def test_a_record_of_an_alias_is_a_fault(self):
        p = tr.Package([tr.ONE, entry(ALIASING, alias('first', 'kk:t91-one-point#third'),
                                      alias('second', 'kk:t91-one-point#second'))],
                       unmutated=('[[unmutated]]\nreading = "kk:t96-aliasing#first"\nargument = "a"\n'
                                  'reopens_if = "r"\n'))
        faults = p.report()['unmutated']['faults']
        self.assertTrue(any('is a reading alias' in f for f in faults), faults)


if __name__ == '__main__':
    unittest.main()
