#!/usr/bin/env python3
"""Tests of check.py's rules on [[ruling.external_quote]] (SCHEMA.md 2.2, "A value stated by
reference"): python3 tools/test_check_extquote.py.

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

    def entry(self, quotes, reason='By the sentence quoted.', kore_statement=None, readings=None,
              statement='What the text means.'):
        eid = 't91-quoted-by-reference'
        ruling = {'status': 'settled', 'reason': reason, 'basis': BASIS,
                  'statement': statement, 'form': 'means'}
        if readings is not None:
            ruling = {'status': 'unsettled', 'reason': reason, 'basis': BASIS}
        if kore_statement is not None:
            ruling['kore'] = {'statement': kore_statement, 'basis': BASIS}
        entry = {'id': eid, 'kind': 'text', 'subject': 'A hand-built entry.',
                 'text': {'declaration': {'source': 'domains', 'locator': 'domains.md:1', 'quote': 'q'},
                          'kompile': 'not-run'},
                 'ruling': ruling}
        if readings is not None:
            entry['reading'] = readings
        if quotes is not None:
            ruling['external_quote'] = quotes
        return entry

    def schema(self, entry):
        d = os.path.join(self.root, 'texts', entry['id'])
        os.makedirs(d, exist_ok=True)
        return check.schema_faults(entry, d, {entry['id']: entry['ruling']['status']})

    def faults(self, quotes, reason='By the sentence quoted.', kore_statement=None, readings=None,
               statement='What the text means.'):
        return self.schema(self.entry(quotes, reason, kore_statement, readings, statement))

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
        self.assertEqual(found, ['ruling.external_quote[0].pin other-2.0 names no [[spec]] of '
                                 + check.SPECS], found)

    def test_each_key_is_required(self):
        for k in check.EXTERNAL_QUOTE_KEYS:
            q = quote()
            del q[k]
            self.assertEqual(self.faults([q]), [f'ruling.external_quote[0] needs {k}'], k)

    def test_types(self):
        self.assertEqual(self.faults([quote(verified='false')]),
                         ['ruling.external_quote[0].verified is not true or false'])
        self.assertEqual(self.faults([quote(verified=0)]),
                         ['ruling.external_quote[0].verified is not true or false'])
        for k in ('pin', 'locator', 'text'):
            self.assertEqual(self.faults([quote(**{k: 3})]),
                             [f'ruling.external_quote[0].{k} is not a text'], k)
            self.assertEqual(self.faults([quote(**{k: ' '})]),
                             [f'ruling.external_quote[0].{k} is not a text'], k)

    def test_unknown_key_fails(self):
        self.assertEqual(self.faults([quote(source='manual')]),
                         ['unknown field ruling.external_quote[0].source'])

    def test_not_an_array_of_tables_fails(self):
        self.assertEqual(self.faults(quote()), ['ruling.external_quote is an array of tables'])
        self.assertEqual(self.faults(['a passage']), ['ruling.external_quote is an array of tables'])

    def test_a_top_level_array_is_an_unknown_field(self):
        entry = self.entry(None, reason='By external_quote[0].')
        entry['external_quote'] = [quote()]
        self.assertEqual(self.schema(entry), [
            'unknown field external_quote',
            'ruling.reason cites external_quote[0], and the entry has 0 ruling.external_quote tables'])

    def test_the_quotes_are_inside_the_ruling_hash(self):
        base = check.ruling_hash(self.entry([quote()]))
        self.assertNotEqual(check.ruling_hash(self.entry([quote(text='Another passage.')])), base)
        self.assertNotEqual(check.ruling_hash(self.entry([quote(locator='13-14')])), base)
        self.assertNotEqual(check.ruling_hash(self.entry([quote('draft')])), base)
        self.assertEqual(check.ruling_hash(self.entry([quote()])), base)

    def test_verified_is_outside_the_ruling_hash(self):
        base = check.ruling_hash(self.entry([quote(), quote('draft')]))
        flipped = self.entry([quote(verified=True), quote('draft')])
        self.assertEqual(check.ruling_hash(flipped), base)
        # the entry itself keeps its key, and its schema check still sees it
        self.assertIs(flipped['ruling']['external_quote'][0]['verified'], True)
        self.assertEqual(self.schema(flipped), [])
        # with verified flipped, a change of text still moves the hash
        self.assertNotEqual(check.ruling_hash(self.entry([quote(verified=True, text='Another passage.'),
                                                          quote('draft')])), base)
        # a malformed array is hashed as written, and does not raise
        check.ruling_hash(self.entry(quote()))
        check.ruling_hash(self.entry(['a passage']))

    def test_citations_in_a_settled_statement(self):
        self.assertEqual(self.faults([quote()], statement='As external_quote[0] says.'), [])
        found = self.faults([quote()], statement='By external_quote[0] and external_quote[1].')
        self.assertEqual(found, ['ruling.statement cites external_quote[1], and the entry has 1 '
                                 'ruling.external_quote tables'])

    def test_a_citation_past_the_array_fails(self):
        found = self.faults([quote()], reason='By external_quote[0] and external_quote[1], twice external_quote[1].')
        self.assertEqual(found, ['ruling.reason cites external_quote[1], and the entry has 1 '
                                 'ruling.external_quote tables'])
        found = self.faults(None, kore_statement='By external_quote[0].')
        self.assertEqual(found, ['ruling.kore.statement cites external_quote[0], and the entry has 0 '
                                 'ruling.external_quote tables'])

    def test_citations_in_readings(self):
        def readings(statement='One choice.', answer='A value.', consequence='A use.'):
            return [{'name': 'one', 'statement': statement, 'answer': answer, 'consequence': consequence},
                    {'name': 'two', 'statement': 'Another choice.', 'answer': 'Another value.',
                     'consequence': 'Another use.'}]
        self.assertEqual(self.faults([quote()], readings=readings()), [])
        self.assertEqual(self.faults([quote()], readings=readings(
            statement='By external_quote[0].', answer='By external_quote[0].',
            consequence='By external_quote[0].')), [])
        found = self.faults([quote()], readings=readings(statement='By external_quote[1].',
                                                         answer='By external_quote[2].',
                                                         consequence='By external_quote[3].'))
        self.assertEqual(found, [
            f'reading[0].{k} cites external_quote[{n}], and the entry has 1 ruling.external_quote tables'
            for k, n in (('statement', 1), ('answer', 2), ('consequence', 3))])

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
