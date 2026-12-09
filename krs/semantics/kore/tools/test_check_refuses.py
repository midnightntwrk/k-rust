#!/usr/bin/env python3
"""Tests of check.py's admission of a refused end that names its own entry (SCHEMA.md 2.3, the
refused row; 2.1, [ruling].refuses): python3 tools/test_check_refuses.py.

A refused end may name the entry itself where the entry's form is invalid, or where it is means and
[ruling].refuses is the boolean true; the field is read as written and never inferred from prose.
The entries are built as dicts, the TOML tables an entry.toml would parse to, and passed to
check.schema_faults. The one text file is an opaque placeholder: check.py reads its name only, so no
test here holds KORE or K text."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

OWN = 't93-refused-request'
TEXT_FILE = OWN + '.kore'
BASIS = [{'source': 'kore-syntax', 'locator': 'docs/x.md:1', 'quote': 'A sentence.'}]


class RefusedNamingItself(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.directory = os.path.join(self.tmp.name, 'texts', OWN)
        os.makedirs(self.directory)
        with open(os.path.join(self.directory, TEXT_FILE), 'w') as f:
            f.write('placeholder\n')

    def tearDown(self):
        self.tmp.cleanup()

    def entry(self, form, **ruling_fields):
        """A settled hand-written text entry of `form` whose end is refused, naming the entry."""
        ruling = {'status': 'settled', 'form': form, 'statement': 'The request has no answer.',
                  'reason': 'By the sentence quoted.', 'basis': BASIS,
                  'kore': {'end': {'refused': f'kk:{OWN}'}}}
        ruling.update(ruling_fields)
        return {'id': OWN, 'kind': 'text', 'subject': 'A hand-built text entry.',
                'text': {'files': [TEXT_FILE], 'kompile': 'not-run'}, 'ruling': ruling}

    def faults(self, entry):
        return check.schema_faults(entry, self.directory, {OWN: 'settled'})

    def test_means_with_refuses_true_is_admitted(self):
        self.assertEqual(self.faults(self.entry('means', refuses=True)), [])

    def test_means_without_refuses_is_rejected(self):
        found = self.faults(self.entry('means'))
        self.assertEqual(len(found), 1, found)
        self.assertIn('ruling.kore.end.refused names this entry, whose form is not invalid', found[0])

    def test_invalid_form_is_admitted_as_before(self):
        self.assertEqual(self.faults(self.entry('invalid')), [])

    def test_refuses_not_the_boolean_true_is_rejected(self):
        for value in ('true', False, 1):
            found = self.faults(self.entry('means', refuses=value))
            self.assertTrue(any('ruling.refuses is true where it stands' in f for f in found), (value, found))
            self.assertTrue(any('names this entry' in f for f in found), (value, found))

    def test_refuses_beside_another_form_is_rejected(self):
        found = self.faults(self.entry('invalid', refuses=True))
        self.assertEqual(found, ['ruling.refuses stands at a settled text entry of form means only'])

    def test_refuses_beside_another_end_is_rejected(self):
        entry = self.entry('means', refuses=True)
        entry['ruling']['kore'] = {'end': {'unsupported': 'KK-SOME-TICKET'}}
        found = self.faults(entry)
        self.assertEqual(found, ['the end of an entry with refuses = true is refused'])


if __name__ == '__main__':
    unittest.main()
