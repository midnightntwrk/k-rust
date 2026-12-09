#!/usr/bin/env python3
"""Tests of expect.py and PATTERNS.toml. The oracle adapter tests run with Bun in kcore.test.mts."""
import io
import json
import os
import sys
import tomllib
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import expect  # noqa: E402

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
        d = os.path.join(expect.PACKAGE, 'cases', cid)
        return (json.load(open(os.path.join(d, 'evidence.json')))['ruling_canonical'],
                json.load(open(os.path.join(d, 'symbols.json'))))

    def test_patterns_are_the_readings(self):
        got = {p['id']: p['pattern'] for p in
               tomllib.load(open(os.path.join(expect.PACKAGE, 'PATTERNS.toml'), 'rb'))['pattern']}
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
            entry = tomllib.load(open(os.path.join(expect.PACKAGE, 'cases', cid, 'entry.toml'), 'rb'))
            readings = {r['name'] for r in entry['reading']}
            self.assertEqual({n for c, n in stated if c == cid}, readings - {'rest'}, cid)
        self.assertEqual({c for c, _ in stated}, {'c11-fn-no-equation', 'c42-total-no-equation'})


if __name__ == '__main__':
    unittest.main()
