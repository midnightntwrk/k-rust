#!/usr/bin/env python3
"""Tests of expect.py and kcore.py: python3 tools/test_expect.py (needs no K, no kink and no kcore:
kcore is stood in for by a script that prints a given answer)."""
import io
import json
import os
import stat
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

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


class Readings(unittest.TestCase):
    """PATTERNS.toml: each reading's pattern is the one expect.pattern writes from the case's
    ruling_canonical and symbols.json, and every reading but `rest` has one."""

    def load(self, cid):
        d = os.path.join(kcore.PACKAGE, 'cases', cid)
        return (json.load(open(os.path.join(d, 'evidence.json')))['ruling_canonical'],
                json.load(open(os.path.join(d, 'symbols.json'))))

    def test_patterns_are_the_readings(self):
        got = {p['id']: p['pattern'] for p in
               tomllib.load(open(os.path.join(kcore.PACKAGE, 'PATTERNS.toml'), 'rb'))['pattern']}
        c11, s11 = self.load('c11-fn-no-equation')
        c42, s42 = self.load('c42-total-no-equation')
        self.assertEqual(sorted(c11['readings']), ['closure-none+applied-blocks', 'closure-none+undefined-rhs-does-not-block'])
        self.assertEqual(sorted(c42['readings']), ['value-false', 'value-true'])
        # any-member: b(N) final, N any integer; the pattern of b(0) with the integer a variable
        b0 = expect.pattern(["inj{SortS,SortKItem}(Lblb'LParUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Int(0))"], s11)
        self.assertEqual(got, {
            'c11-closure-none-applied-blocks': expect.pattern(c11['readings']['closure-none+applied-blocks'], s11),
            'c11-closure-none-rhs-does-not-block': expect.pattern(c11['readings']['closure-none+undefined-rhs-does-not-block'], s11),
            'c11-any-member': b0.replace('iv(0)', 'iv(N:Int)'),
            'c42-value-true': expect.pattern(c42['readings']['value-true'], s42),
            'c42-value-false': expect.pattern(c42['readings']['value-false'], s42),
        })


    def test_notes_name_every_reading_but_rest(self):
        stated = expect.patterned()
        for cid in ('c11-fn-no-equation', 'c42-total-no-equation'):
            entry = tomllib.load(open(os.path.join(kcore.PACKAGE, 'cases', cid, 'entry.toml'), 'rb'))
            readings = {r['name'] for r in entry['reading']}
            self.assertEqual({n for c, n in stated if c == cid}, readings - {'rest'}, cid)
        self.assertEqual({c for c, _ in stated}, {'c11-fn-no-equation', 'c42-total-no-equation'})


class KCore(unittest.TestCase):
    CASE = 'c03-nondet'

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        for name in ('BUILD', 'KCORE', 'initial', 'TIMEOUT_S'):
            self.addCleanup(setattr, kcore, name, getattr(kcore, name))
        self.directory = os.path.join(kcore.PACKAGE, 'cases', self.CASE)
        pgm = open(os.path.join(self.directory, 'kore.pgm')).read()
        self.request = {'protocol': 'kink-implementation/5', 'inputs': {'PGM': {'$text': pgm}}}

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
        except kcore.Unavailable as err:
            return {'end': 'unavailable', 'reason': str(err)}

    def main_answer(self):
        """kcore.py's whole answer, as kink reads it from its stdout."""
        out = io.StringIO()
        with mock.patch('sys.stdin', io.StringIO(json.dumps(self.request))), mock.patch('sys.stdout', out):
            self.assertEqual(kcore.main(), 0)
        return json.loads(out.getvalue())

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
        malformed = os.path.join(kcore.PACKAGE, 'malformed', 'n18-hook-code', 'kore.pgm')
        self.request['inputs'] = {'PGM': {'$text': open(malformed).read()}}
        a = self.answer()
        self.assertEqual(a['end'], 'could-not-apply')
        self.assertIn("the request's PGM is no case's kore.pgm", a['reason'])

    def test_no_answer_is_not_a_rejection(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': False, 'reason': 'ran out of fuel (outOfFuel)'})
        self.assertEqual(self.answer()['end'], 'could-not-apply')

    def test_stale_kompiled_text_not_used(self):
        self.build(stamp={'def.k': '0', 'pgm': '0'})
        self.fake_kcore({'id': self.CASE, 'oracle': True})
        a = self.answer()
        self.assertEqual(a['end'], 'unavailable')
        self.assertIn('no kompiled text', a['reason'])

    def test_no_kcore_unavailable(self):
        self.build()
        kcore.KCORE = os.path.join(self.tmp.name, 'no-kcore')
        a = self.main_answer()
        self.assertEqual(sorted(a), ['end', 'reason'])
        self.assertEqual(a['end'], 'unavailable')
        self.assertIn('no kcore at', a['reason'])

    def test_no_build_directory_unavailable(self):
        self.fake_kcore({'id': self.CASE, 'oracle': True})
        kcore.BUILD = os.path.join(self.tmp.name, 'no-build')
        a = self.main_answer()
        self.assertEqual((sorted(a), a['end']), (['end', 'reason'], 'unavailable'))
        self.assertIn('no build directory', a['reason'])

    def test_oracle_timeout_unavailable(self):
        # the wall clock is the host's speed; KCore's own bound is its fuel (outOfFuel: could-not-apply)
        self.build()
        path = os.path.join(self.tmp.name, 'kcore')
        with open(path, 'w') as f:
            f.write('#!/bin/sh\nexec sleep 5\n')
        os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
        kcore.KCORE, kcore.TIMEOUT_S = path, 0.2
        a = self.main_answer()
        self.assertEqual((sorted(a), a['end']), (['end', 'reason'], 'unavailable'))
        self.assertIn('timeout', a['reason'])

    def test_kcore_that_cannot_start_unavailable(self):
        self.build()
        path = os.path.join(self.tmp.name, 'kcore')
        with open(path, 'w') as f:
            f.write('not a program\n')
        os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
        kcore.KCORE = path
        self.assertEqual(self.answer()['end'], 'unavailable')

    def test_inputs_not_the_case(self):
        self.build()
        self.fake_kcore({'id': self.CASE, 'oracle': True})
        self.request['inputs']['PGM']['$text'] = 'pgm(def(.Subs, .Fns, .Rules), iv(0))'
        self.assertEqual(self.answer()['end'], 'could-not-apply')


if __name__ == '__main__':
    unittest.main()
