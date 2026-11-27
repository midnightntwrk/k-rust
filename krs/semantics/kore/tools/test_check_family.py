#!/usr/bin/env python3
"""Tests of check.py's `family` key (a8, graph v81; SCHEMA.md 2.1, "The families"):
python3 tools/test_check_family.py.

`family` is a top-level key of entry.toml whose value is one of a closed list. A value outside the
list is a schema fault wherever the key stands; a missing key is one wherever some entry of the
package carries the key. The key is outside the ruling hash and the answer hash. The entries are
built as dicts, or as TOML of a settled text entry, and the one text file of an entry is an opaque
placeholder: check.py reads its name only, so no test here holds KORE or K text."""
import contextlib
import io
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

BASIS = [{'source': 'manual', 'locator': 'docs/user_manual.md:1', 'quote': 'A sentence.'}]
ENTRY_TOML = '''id = "{id}"
kind = "text"
{family}subject = "A hand-built text entry."

[text]
files = ["{id}.k"]
kompile = "not-run"

[ruling]
status = "settled"
form = "means"
statement = "The sentence states one thing."
reason = "By the sentence quoted."

[[ruling.basis]]
source = "manual"
locator = "docs/user_manual.md:1"
quote = "A sentence."
'''


def entry(eid, **top):
    """A settled text entry as the dict its entry.toml parses to, with the top-level keys `top`."""
    e = {'id': eid, 'kind': 'text', 'subject': 'A hand-built text entry.',
         'text': {'files': [eid + '.k'], 'kompile': 'not-run'},
         'ruling': {'status': 'settled', 'form': 'means', 'statement': 'The sentence states one thing.',
                    'reason': 'By the sentence quoted.', 'basis': BASIS}}
    e.update(top)
    return e


class Schema(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.directory = os.path.join(self.tmp.name, 'texts', 't01-x')
        os.makedirs(self.directory)
        with open(os.path.join(self.directory, 't01-x.k'), 'w') as f:
            f.write('placeholder\n')

    def tearDown(self):
        self.tmp.cleanup()

    def faults(self, e, required=False):
        return check.schema_faults(e, self.directory, {'t01-x': 'settled'}, family_required=required)

    def test_every_value_of_the_list_is_admitted(self):
        for family in check.FAMILIES:
            self.assertEqual(self.faults(entry('t01-x', family=family), required=True), [], family)

    def test_the_list_is_closed_and_of_distinct_values(self):
        self.assertEqual(len(set(check.FAMILIES)), len(check.FAMILIES))
        self.assertIn('family', check.TOP_KEYS)

    def test_a_value_outside_the_list_is_a_fault(self):
        for value in ('hooks', 'unclassified', '', 'Steps'):
            found = self.faults(entry('t01-x', family=value))
            self.assertEqual(len(found), 1, (value, found))
            self.assertIn(f'family {value!r} is not one of', found[0])

    def test_a_value_that_is_no_text_is_a_fault(self):
        for value in (1, ['steps'], True):
            found = self.faults(entry('t01-x', family=value))
            self.assertEqual(len(found), 1, (value, found))
            self.assertIn('is not one of', found[0])

    def test_missing_family_is_a_fault_only_where_required(self):
        self.assertEqual(self.faults(entry('t01-x')), [])
        self.assertEqual(self.faults(entry('t01-x'), required=True), ['no family'])

    def test_family_is_outside_the_ruling_and_the_answer_hash(self):
        a, b = entry('t01-x', family='steps'), entry('t01-x', family='sorts')
        self.assertEqual(check.ruling_hash(a), check.ruling_hash(b))
        self.assertEqual(check.ruling_hash(a), check.ruling_hash(entry('t01-x')))
        self.assertEqual(check.answer_hash(a), check.answer_hash(b))


class Run(unittest.TestCase):
    """The run requires a family of every entry once some entry of the package carries one."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = self.tmp.name

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, eid, family=None):
        d = os.path.join(self.root, 'texts', eid)
        os.makedirs(d)
        with open(os.path.join(d, eid + '.k'), 'w') as f:
            f.write('placeholder\n')
        line = '' if family is None else f'family = "{family}"\n'
        with open(os.path.join(d, 'entry.toml'), 'w') as f:
            f.write(ENTRY_TOML.format(id=eid, family=line))
        return d

    def main(self):
        out = io.StringIO()
        env = {check.OPEN_POINTS_ENV: os.path.join(self.root, 'no-registry.toml')}
        saved = {k: os.environ.get(k) for k in env}
        os.environ.update(env)
        try:
            with contextlib.redirect_stdout(out):
                check.main(['--no-run'], package=self.root)
        finally:
            for k, v in saved.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v
        return out.getvalue()

    def test_a_package_elsewhere_requires_none(self):
        self.write('t01-x', 'steps')
        self.write('t02-y')
        self.assertFalse(check.families_required(self.root))
        out = self.main()
        self.assertIn('families: skipped: the package is not krs/semantics/kore', out)
        self.assertNotIn('FAIL schema: no family', out)

    def test_the_catalogue_itself_requires_one(self):
        # Keyed on the path (k-rust-a8, 2026-11-27): the package above tools/ always requires a
        # family, whatever its entries carry, so stripping every family cannot switch it off.
        own = os.path.dirname(os.path.dirname(os.path.realpath(check.__file__)))
        self.assertTrue(check.families_required(own))
        d = self.write('t02-y')
        ok, line, _, _ = check.check_entry(d, check.index_of(self.root))
        self.assertNotIn('no family', line)
        ok, line, _, _ = check.check_entry(d, check.index_of(self.root), family_required=True)
        self.assertFalse(ok)
        self.assertEqual(line, 't02-y: FAIL schema: no family')

    def test_a_value_outside_the_list_fails_the_run(self):
        self.write('t01-x', 'hooks')
        out = self.main()
        self.assertIn("t01-x: FAIL schema: family 'hooks' is not one of", out)


if __name__ == '__main__':
    unittest.main()
