#!/usr/bin/env python3
"""KCore as an implementation of the kink corpus (FLOW.toml, `[[implementation]] kcore`): answers
whether KCore accepts each case, under kink's protocol `kink-implementation/5` (kink-flow README,
"Comparing implementations", "The protocol", "Acceptance", "Not set up on this host" and "Comparing
implementations on a K flow").

  kink-flow compare FLOW.toml        runs  python3 -I tools/kcore.py  once per case, in this directory

The malformed programs (malformed/<id>/) are outside the domain of KCore's view (FLOW.toml,
projection `kore-text`): they are encodings of no KORE text, so kink does not ask about them.

The request (JSON on stdin) names no program: it gives the case's inputs, the text of
cases/<id>/kore.pgm as PGM. The case is the one whose kore.pgm has the SHA-256 of the PGM's bytes
(UTF-8); a PGM that is no case's kore.pgm, or that is the kore.pgm of two cases, names no case, and
the answer is `could-not-apply`. The digest is of bytes: nothing here reads the encoding.

kore.pgm is kore.k's encoding of the case; KCore reads the case's own object definition, kompile's
definition.kore of cases/<id>/def.k, and its initial configuration, kompile's initGeneratedTopCell
at $PGM |-> pgm.kore, unfolded by the corpus's encoder (tools/korek.py, Encoder.unfold) as
kcore-spec's kk/agree-kore-in-k.py builds it.
`kcore oracle` searches every final configuration from it (mode search-final). The answer:

  {"end": "final"}                    KCore read the text and its search ended: KCore accepts the
                                      case (its finals are not compared: the view is acceptance)
  {"end": "rejected", "message": R}   KCore's reader refused the text, R the refusal it names
                                      (`the text is refused by the reader (...: REASON (...))`), R
                                      the implementation's diagnostic; and, where REASON is one of
                                      kore.k's (REFUSED_END), "refused": {"end": E}, E the K label
                                      of kore.k's declared refused end for it (flow.k), so that
                                      compare checks that both refuse for the one reason
  {"end": "could-not-apply", "reason": R}
                                      KCore read the text and gave no answer (for example its fuel
                                      ran out: `outOfFuel`, a bound of KCore's own), or
                                      the program is not one KCore can be given (its PGM is no
                                      case's kore.pgm, as a malformed program's, which has no KORE
                                      text, is not; or it is two cases'); R says which
  {"end": "unavailable", "reason": R}
                                      KCore is not set up on this host: no kcore (or one that
                                      cannot be started), no build directory, or no kompiled text
                                      of the case's present def.k and pgm in it; or kcore oracle
                                      did not end within the 50 s timeout, which is the host's
                                      speed, not an answer; R says which. kink reads
                                      it as a failure of the run, no verdict, and asks again on the
                                      next run

The program always exits 0 with an answer: a nonzero exit is a crash, which kink reads as a
rejection that differs from the definition's acceptance.

The kompiled texts are not committed (README.md, "A case"). They are read from the build directory
tools/case.py writes them to, $KORE_IN_K_BUILD (default kore-in-k under the system temporary
directory), as <id>/hs/definition.kore beside the stamp <id>/inputs.json, the SHA-256 of the def.k
and pgm it was kompiled from; a text whose stamp is not the case's present def.k and pgm is not
used, and the case is `unavailable` until it is rebuilt. `python3 tools/case.py --no-backends
cases/<id>` builds one. kcore is $KCORE, else kcore/kcore-spec/.lake/build/bin/kcore of this
repository. Each kcore run has a 50 s timeout.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

PACKAGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPOSITORY = os.path.dirname(os.path.dirname(os.path.dirname(PACKAGE)))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(PACKAGE, 'tools'))
import korek  # noqa: E402

BUILD = os.environ.get('KORE_IN_K_BUILD', os.path.join(tempfile.gettempdir(), 'kore-in-k'))
KCORE = os.environ.get('KCORE') or os.path.join(REPOSITORY, 'kcore', 'kcore-spec', '.lake', 'build', 'bin', 'kcore')
TIMEOUT_S = 50
READER = re.compile(r'refused by the reader \(.*?: (\w+)')
# KCore's reader refusals that are kore.k's refusals, by KCore's reason, to the K label of kore.k's
# declared refused end (flow.k, FLOW.toml). Each pair is one fault of the text, so the two refuse for
# one reason:
#   owisePriority   an [owise] equation whose priority is not 200, or beside an equation of priority
#                   200 or more; kore.k's owisePriority refuses the first, and the second above 200
#                   (at exactly 200 it reads the text, so there the two would differ, and compare
#                   would say so: no case holds that text)
#   ruleAttribute   with its owise and priority detail: a rewrite rule with owise and priority(N),
#                   N not 200, which kore.k's owisePriority refuses; other ruleAttribute refusals are
#                   none of kore.k's
REFUSED_END = {
    'owisePriority': (None, 'refusedOwisePriority'),
    'ruleAttribute': (re.compile(r'ruleAttribute \(owise and priority'), 'refusedOwisePriority'),
}


class NotApplied(Exception):
    """KCore cannot be given the program, or gave no answer on it: `could-not-apply`."""


class Unavailable(Exception):
    """KCore is not set up on this host: `unavailable`, a fact of the host, not of the program."""


def sha(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def kore_of(p):
    """A pattern as tools/korek.py holds it, printed as KORE."""
    def srt(s):
        return s[0] if s[1] is None else s[0] + '{' + ', '.join(srt(a) for a in s[1]) + '}'
    if p[0] == 'str':
        return json.dumps(p[1])
    if p[0] == 'var':
        raise NotApplied(f'a variable in the initial configuration: {p[1]}')
    _, name, sorts, args = p
    return name + '{' + ', '.join(srt(s) for s in sorts) + '}(' + ', '.join(kore_of(a) for a in args) + ')'


def initial(defn, pgm):
    """kompile's initGeneratedTopCell at $PGM |-> pgm, its initializer equations unfolded."""
    head = defn.split('\n', 1)[0]
    src = re.search(r'Source\{\}\("Source\(([^)]*)\)"\)', head)
    ti = re.search(r'topCellInitializer\{\}\((\S+?)\{\}\(\)\)', head)
    if not src or not ti:
        raise NotApplied('the kompiled text names no Source or no topCellInitializer')
    e = korek.Encoder(korek.read_definition(defn), src.group(1), ti.group(1))
    t = e.unfold(('app', ti.group(1), (), (('var', 'Init', None),)), {'Init': None}, korek.read_pattern(pgm))
    return kore_of(t)


def case_of(request):
    """(the case's directory, its id), or NotApplied: the one case whose kore.pgm has the digest of
    the request's PGM. A case without kore.pgm (an entry added after the encoded flow was frozen) is
    no program of the flow and is never found."""
    pgm = ((request.get('inputs') or {}).get('PGM') or {}).get('$text')
    if not isinstance(pgm, str):
        raise NotApplied("the request's inputs hold no PGM text")
    digest = hashlib.sha256(pgm.encode('utf-8')).hexdigest()
    cases = os.path.join(PACKAGE, 'cases')
    found = [cid for cid in sorted(os.listdir(cases))
             if os.path.isfile(os.path.join(cases, cid, 'kore.pgm')) and sha(os.path.join(cases, cid, 'kore.pgm')) == digest]
    if not found:
        raise NotApplied("the request's PGM is no case's kore.pgm, so no def.k is the program asked about (a "
                         'hand-written malformed program of kore.k has no KORE text to put to KCore)')
    if len(found) > 1:
        raise NotApplied(f"the request's PGM is the kore.pgm of {len(found)} cases ({', '.join(found)}), so which "
                         'def.k is the program asked about is not determined')
    return os.path.join(cases, found[0]), found[0]


def kompiled(directory, cid):
    defn = os.path.join(BUILD, cid, 'hs', 'definition.kore')
    stamp = os.path.join(BUILD, cid, 'inputs.json')
    key = {'def.k': sha(os.path.join(directory, 'def.k')), 'pgm': sha(os.path.join(directory, 'pgm'))}
    try:
        current = json.load(open(stamp)) == key and os.path.isfile(defn)
    except (OSError, ValueError):
        current = False
    if not current:
        raise Unavailable(f'{cid}: no kompiled text of the present def.k and pgm at {BUILD}/{cid}: '
                         f'run `python3 tools/case.py --no-backends cases/{cid}` (or set KORE_IN_K_BUILD)')
    return defn


def available():
    """Raises Unavailable where kcore or the build directory is not on this host."""
    if not os.access(KCORE, os.X_OK):
        raise Unavailable(f'no kcore at {KCORE}: set KCORE, or `lake build kcore` in kcore/kcore-spec')
    if not os.path.isdir(BUILD):
        raise Unavailable(f'no build directory of the kompiled texts at {BUILD}: set KORE_IN_K_BUILD, or '
                          'run `python3 tools/case.py --no-backends cases/<id>` for each case')


def answer(request):
    directory, cid = case_of(request)
    available()
    defn = kompiled(directory, cid)
    init = initial(open(defn).read(), open(os.path.join(directory, 'pgm.kore')).read().strip())
    with tempfile.TemporaryDirectory() as tmp:
        cases = os.path.join(tmp, 'case.jsonl')
        with open(cases, 'w') as f:
            f.write(json.dumps({'id': cid, 'definition': defn, 'input': init, 'mode': 'search-final'}) + '\n')
        try:
            r = subprocess.run([KCORE, 'oracle', cases], capture_output=True, text=True, timeout=TIMEOUT_S, cwd=tmp)
        except subprocess.TimeoutExpired:
            raise Unavailable(f'{cid}: kcore oracle did not end within the {TIMEOUT_S} s timeout of tools/kcore.py, '
                              'a bound of the host\'s speed, not KCore\'s answer (its own bound is its fuel)')
        except OSError as err:
            raise Unavailable(f'kcore at {KCORE} cannot be started: {err}')
    lines = []
    for line in r.stdout.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if isinstance(j, dict) and j.get('id') == cid:
            lines.append(j)
    if len(lines) != 1:
        raise NotApplied(f'{cid}: kcore oracle gave {len(lines)} answers (exit {r.returncode}): {r.stderr[-300:]}')
    j = lines[0]
    if j.get('oracle') is True:
        return {'end': 'final'}
    reason = j.get('reason') or 'no reason given'
    m = READER.search(reason)
    if m:
        out = {'end': 'rejected', 'message': f'KCore: {reason}'}
        detail, end = REFUSED_END.get(m.group(1), (None, None))
        if end is not None and (detail is None or detail.search(reason)):
            out['refused'] = {'end': end}
        return out
    raise NotApplied(f'KCore gave no answer: {reason}')


def main():
    try:
        request = json.load(sys.stdin)
        out = answer(request)
    except NotApplied as err:
        out = {'end': 'could-not-apply', 'reason': str(err)}
    except Unavailable as err:
        out = {'end': 'unavailable', 'reason': str(err)}
    except Exception as err:  # noqa: BLE001 - a fault here is no rejection by KCore
        out = {'end': 'could-not-apply', 'reason': f'tools/kcore.py failed: {type(err).__name__}: {err}'}
    json.dump(out, sys.stdout)
    sys.stdout.write('\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
