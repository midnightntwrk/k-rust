#!/usr/bin/env python3
"""Tests of check.py's rules on [[external_quote]] (SCHEMA.md 2.2, "A value stated by reference"):
python3 tools/test_check_extquote.py.

The entries are built as dicts and passed to check.schema_faults, in a temporary package with a
specs/SPECS.toml of its own and no pinned copy. No test holds KORE or K text: the reason and the
quotes are placeholder prose."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

BASIS = [{'source': 'manual', 'locator': 'docs/user_manual.md:1', 'quote': 'A sentence.'}]
SPECS = '[[spec]]\nname = "doc-1.0"\npath = "specs/local/doc-1.0/doc.txt"\n\n' \
        '[[spec]]\nname = "draft"\npath = "specs/local/draft/draft.pdf"\n'


def quote(pin='doc-1.0', **over):
    q = {'pin': pin, 'locator': '10-12', 'text': 'A passage of the document.', 'verified': False}
    q.update(over)
    return q


class ExternalQuotes(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = self.tmp.name
        os.makedirs(os.path.join(self.root, 'specs'))
        self.write_specs(SPECS)

    def tearDown(self):
        self.tmp.cleanup()

    def write_specs(self, text):
        with open(os.path.join(self.root, 'specs', 'SPECS.toml'), 'w') as f:
            f.write(text)

    def faults(self, quotes, reason='By the sentence quoted.', kore_statement=None):
        eid = 't91-quoted-by-reference'
        d = os.path.join(self.root, 'texts', eid)
        os.makedirs(d, exist_ok=True)
        ruling = {'status': 'settled', 'reason': reason, 'basis': BASIS,
                  'statement': 'What the text means.', 'form': 'means'}
        if kore_statement is not None:
            ruling['kore'] = {'statement': kore_statement, 'basis': BASIS}
        entry = {'id': eid, 'kind': 'text', 'subject': 'A hand-built entry.',
                 'text': {'declaration': {'source': 'domains', 'locator': 'domains.md:1', 'quote': 'q'},
                          'kompile': 'not-run'},
                 'ruling': ruling}
        if quotes is not None:
            entry['external_quote'] = quotes
        return check.schema_faults(entry, d, {eid: 'settled'})

    def test_no_field_passes(self):
        self.assertEqual(self.faults(None), [])

    def test_cited_quotes_pass(self):
        found = self.faults([quote(), quote('draft', locator='309:4', verified=True)],
                            reason='As external_quote[0] says, and external_quote[1].',
                            kore_statement='By external_quote[1].')
        self.assertEqual(found, [])

    def test_an_uncited_quote_passes(self):
        self.assertEqual(self.faults([quote()]), [])

    def test_unknown_pin_fails(self):
        found = self.faults([quote('other-2.0')])
        self.assertEqual(found, ['external_quote[0].pin other-2.0 names no [[spec]] of '
                                 + check.SPECS], found)

    def test_each_key_is_required(self):
        for k in check.EXTERNAL_QUOTE_KEYS:
            q = quote()
            del q[k]
            self.assertEqual(self.faults([q]), [f'external_quote[0] needs {k}'], k)

    def test_types(self):
        self.assertEqual(self.faults([quote(verified='false')]),
                         ['external_quote[0].verified is not true or false'])
        self.assertEqual(self.faults([quote(verified=0)]),
                         ['external_quote[0].verified is not true or false'])
        for k in ('pin', 'locator', 'text'):
            self.assertEqual(self.faults([quote(**{k: 3})]), [f'external_quote[0].{k} is not a text'], k)
            self.assertEqual(self.faults([quote(**{k: ' '})]), [f'external_quote[0].{k} is not a text'], k)

    def test_unknown_key_fails(self):
        self.assertEqual(self.faults([quote(source='manual')]), ['unknown field external_quote[0].source'])

    def test_not_an_array_of_tables_fails(self):
        self.assertEqual(self.faults(quote()), ['external_quote is an array of tables'])
        self.assertEqual(self.faults(['a passage']), ['external_quote is an array of tables'])

    def test_a_citation_past_the_array_fails(self):
        found = self.faults([quote()], reason='By external_quote[0] and external_quote[1], twice external_quote[1].')
        self.assertEqual(found, ['ruling.reason cites external_quote[1], and the entry has 1 external_quote tables'])
        found = self.faults(None, kore_statement='By external_quote[0].')
        self.assertEqual(found, ['ruling.kore.statement cites external_quote[0], and the entry has 0 '
                                 'external_quote tables'])

    def test_no_manifest_fails(self):
        os.remove(os.path.join(self.root, 'specs', 'SPECS.toml'))
        found = self.faults([quote()])
        self.assertEqual(len(found), 1, found)
        self.assertIn(f'no {check.SPECS} in the package', found[0])
        self.assertEqual(self.faults(None), [])

    def test_a_manifest_that_does_not_parse_fails(self):
        self.write_specs('[[spec]\n')
        found = self.faults([quote()])
        self.assertEqual(len(found), 1, found)
        self.assertIn(f'{check.SPECS} does not parse', found[0])


if __name__ == '__main__':
    unittest.main()
