#!/usr/bin/env python3
"""Tests of expect.py and kcore.py: python3 tools/test_expect.py (needs no K, no kink and no kcore:
kcore is stood in for by a script that prints a given answer)."""
import io
import json
import os
import stat
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import expect  # noqa: E402
import kcore  # noqa: E402

SYMS = {'symbols': {'Lblf': 1, 'Lblg': 2}, 'sorts': {'SortInt': 1, 'SortS': 10, 'SortKItem': 11, 'SortMap': 12,
                                                    'SortString': 13},
        'collections': {'SortMap': {'kind': 'map', 'concat': 'c', 'unit': 'u', 'element': 'e'}}}


class Expect(unittest.TestCase):
    def test_terms(self):
        self.assertEqual(expect.text(expect.Reader('inj{SortS,SortKItem}(Lblf(-3,true,#token("a\\"b",SortString)))', SYMS).whole()),
                         'ij(10, 11, ap(1, iv(-3) ; bv(true) ; tk(13, "a\\"b") ; .Ts))')

    def test_map_in_kore_k_order(self):
        # the canonical text orders entries by text ("10" before "9"); kore.k by value
        t = expect.Reader('Lblg(SortMap{10|->1,9|->2})', SYMS).whole()
        self.assertEqual(expect.text(t), 'ap(2, co(map, 12, kv(iv(9), iv(2)) ; kv(iv(10), iv(1)) ; .Ts) ; .Ts)')

    def test_finals_in_kore_k_order(self):
        # by symbol number first (Lblf is 1, Lblg 2), then by arguments; an injection after an application
        p = expect.pattern(['Lblg(1)', 'inj{SortS,SortKItem}(Lblf(0))', 'Lblf(10)', 'Lblf(9)', 'Lblf(9)'], SYMS)
        self.assertEqual(p, '<k> done(ap(1, iv(9) ; .Ts) ; ap(1, iv(10) ; .Ts) ; ap(2, iv(1) ; .Ts) ; '
                            'ij(10, 11, ap(1, iv(0) ; .Ts)) ; .Ts) </k>')
        self.assertEqual(expect.pattern([], SYMS), '<k> done(.Ts) </k>')

    def test_unknown_symbol_refused(self):
        with self.assertRaises(ValueError):
            expect.Reader('Lblh(1)', SYMS).whole()

    def test_documents_current(self):
        out = io.StringIO()
        old, sys.stdout = sys.stdout, out
        try:
            code = expect.main(['--check'])
        finally:
            sys.stdout = old
        self.assertEqual(code, 0, out.getvalue())


class KCore(unittest.TestCase):
    CASE = 'c03-nondet'

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        for name in ('BUILD', 'KCORE', 'initial'):
            self.addCleanup(setattr, kcore, name, getattr(kcore, name))
        self.directory = os.path.join(kcore.PACKAGE, 'cases', self.CASE)
        pgm = open(os.path.join(self.directory, 'kore.pgm')).read()
        self.request = {'protocol': 'kink-implementation/3', 'program': f'cases/{self.CASE}/case.toml',
                        'inputs': {'PGM': {'$text': pgm}}}

    def fake_kcore(self, line):
        path = os.path.join(self.tmp.name, 'kcore')
        with open(path, 'w') as f:
            f.write('#!/bin/sh\ncat <<\'EOF\'\n' + json.dumps(line) + '\nEOF\n')
        os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
        kcore.KCORE = path

    def build(self, stamp=None):
        kcore.BUILD = self.tmp.name
        hs = os.path.join(self.tmp.name, self.CASE, 'hs')
        os.makedirs(hs)
        open(os.path.join(hs, 'definition.kore'), 'w').write('[]\n')
        key = stamp or {'def.k': kcore.sha(os.path.join(self.directory, 'def.k')),
                        'pgm': kcore.sha(os.path.join(self.directory, 'pgm'))}
        json.dump(key, open(os.path.join(self.tmp.name, self.CASE, 'inputs.json'), 'w'))
        kcore.initial = lambda defn, pgm: 'INIT'

    def answer(self):
        try:
            return kcore.answer(self.request)
        except kcore.NotApplied as err:
            return {'end': 'could-not-apply', 'reason': str(err)}

    def test_accepts(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': True, 'N': []})
        self.assertEqual(self.answer(), {'end': 'final'})

    def test_reader_refusal_rejects(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': False,
                         'reason': 'the text is refused by the reader (sentence 31 (SortId): registrySortName (Id))'})
        a = self.answer()
        self.assertEqual(a['end'], 'rejected')
        self.assertIn('registrySortName', a['message'])
        self.assertNotIn('refused', a)

    def test_owise_priority_names_kore_k_end(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': False,
                         'reason': "the text is refused by the reader (sentence 363 (Lblf): owisePriority)"})
        a = self.answer()
        self.assertEqual((a['end'], a['refused']), ('rejected', {'end': 'refusedOwisePriority'}))

    def test_rule_owise_priority_names_kore_k_end(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': False,
                         'reason': 'the text is refused by the reader (sentence 307 (Lbl): ruleAttribute (owise and '
                                   'priority{}("40") on a \\rewrites axiom: two priorities))'})
        self.assertEqual(self.answer()['refused'], {'end': 'refusedOwisePriority'})

    def test_other_rule_attribute_names_no_end(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': False,
                         'reason': 'the text is refused by the reader (sentence 307 (Lbl): ruleAttribute (anywhere on a \\rewrites axiom))'})
        self.assertNotIn('refused', self.answer())

    def test_malformed_program_not_applied(self):
        self.request['program'] = 'malformed/n18-hook-code/case.toml'
        a = self.answer()
        self.assertEqual(a['end'], 'could-not-apply')
        self.assertIn('hand-written malformed program', a['reason'])

    def test_no_answer_is_not_a_rejection(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': False, 'reason': 'ran out of fuel (outOfFuel)'})
        self.assertEqual(self.answer()['end'], 'could-not-apply')

    def test_stale_kompiled_text_not_used(self):
        self.build(stamp={'def.k': '0', 'pgm': '0'})
        self.fake_kcore({'id': self.CASE, 'oracle': True})
        a = self.answer()
        self.assertEqual(a['end'], 'could-not-apply')
        self.assertIn('no kompiled text', a['reason'])

    def test_inputs_not_the_case(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': True})
        self.request['inputs']['PGM']['$text'] = 'pgm(def(.Subs, .Fns, .Rules), iv(0))'
        self.assertEqual(self.answer()['end'], 'could-not-apply')


if __name__ == '__main__':
    unittest.main()
