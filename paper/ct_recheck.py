"""Independent full rechecker for Carmichael forced-prime certificates:
verifies every base certificate and every run line from scratch with code
independent of the producer (ct_bound.py).

Plain words. The certificate claims that a counterexample x to Carmichael's
conjecture has more than 10^D digits' worth of forced squares: every
prime P it lists has P² dividing x (Ford's Lemma 7.2), and the product
of those squares bounds x from below. This program checks that claim
from the certificate files alone. For every listed prime it rebuilds P,
checks that the lemma's form forces P² | x, and checks Lucas's
witnesses, which prove P prime. It then multiplies the primes itself,
takes exact bit lengths, and recomputes the bound D.

Hand case. The run line "1 0 6 0,1 w2,w3,w7,w13" (case 1, run 0, m = 6,
k = S[0]·S[1] = 7·13 = 91) names P = 6·91 + 1 = 547, with P - 1 =
2·3·7·13; it needs one witness for each of 2, 3, 7 and 13. (547 is in
fact a base prime, so such a line fails as "base": no prime is counted
twice.)

What is checked, and why it is enough.
- Base certificates: each line "case, row, p, d,
  e, q1^a1,..., w1,..." must have p > 3, the q's distinct and
  increasing, the product of the q^a exactly p - 1, e·phi(d) = p - 1
  with d = 1 or 9, the primes of p - 1 above 3 squarefree (they are k),
  (d, e/k) a form of the case ((1, 6) or (9, 2) in case 1, where
  3² || x; (1, 6) or (1, 18) in case 2, where 3³ | x), every q above 3
  itself a base prime of the case, no p twice, and every witness a with
  2 <= a < p passing Lucas's test for its q. By induction on p (each q
  divides p - 1, so q < p), every base prime is prime and forced.
- Run lines "case, run, m, i1,...,ir, w2,w3,w(k's primes)": m a form
  of the case (6 or 12, or 6 or 18); the indices increasing, inside S
  (the N smallest base primes, rebuilt here from the base file); run 0
  has 1 to 3 of them and run j >= 1 has 4 with S[j - 1] first; the
  line's case, run and m are its file's; each line after the one before
  it in index order; P = m·∏S[i] + 1 not a base prime; one witness per
  q of [2, 3, k's primes], each 2 <= a < P passing Lucas's test.
- Why no P is counted twice. 2 and 3 are not in S (checked), so m·k
  has exactly m's powers of 2 and 3, and m·k = m'·k' forces m = m' and
  then k = k'; k determines its index set (unique factorization, S
  distinct primes). Runs differ in their sets (sizes, or the first
  prime), one file holds one (run, m) (checked), and inside a file the
  strict order excludes a repeat. So distinct lines are distinct P,
  and none is a base prime.
- Lucas's test (Lemma 7.3 of Ford). If for every prime q of P - 1 some
  a has a^(P-1) = 1 and a^((P-1)/q) != 1 mod P, then P is prime. Here
  y = a^((P-1)/q) is computed once and a^(P-1) as y^q.
- The bound. For each chunk (run, m, a) of counts.json, G is the
  product of its primes, rebuilt here; B is 36 (case 1) or 108 (case
  2); bits = (bitlen(B) - 1) + (bitlen(base product²) - 1) +
  Σ (bitlen(G²) - 1), so x >= B·∏ G² >= 2^bits. With 10^P10 < 2^Q10
  checked exactly, x > 10^D for D = floor(bits·P10/Q10).

Subcommands (every option has a one-letter form):
  base  -i IN -c CASE -o OUT.json          check IN/baseC.txt.xz
  lines -i IN -f FILE [-f FILE...] | -F LIST -o OUT.json [-w W] [-l N]
                                           check run files (paths under
                                           IN, such as run-1/run-000-m6.xz);
                                           -l N: the first N lines only
                                           (timed probe)
  gate  -i IN -r WAVE.json -o LIST -w W -c CAP [-q FRACTION]
                                           project the rest from wave 1
  total -i IN -c CASE -e BASE.json -r OUT.json [-r ...] -o TOTAL.json
        [-n COUNTS]                        the case's counts and bound
  plant -i IN -k KIND -o DIR [-n LINES]    a planted wrong copy
IN holds base1.txt.xz, base2.txt.xz and run-1/, run-2/ (each with its
.xz files, s.txt and counts.json).

Exit status: 0 everything checked holds (gate: the projection fits); 1
a failure, printed with its class; 2 an input refused; 3 (gate only)
the projection does not fit. No randomness; no seed.
"""
# Standard Library
import argparse
import bisect
import hashlib
import json
import lzma
import math
import multiprocessing
import os
import re
import sys
import time

try:
    import gmpy2
    MPZ, POWMOD = gmpy2.mpz, gmpy2.powmod
except ImportError:  # still exact, only slower
    gmpy2 = None
    MPZ, POWMOD = int, pow

FORMS = {1: (6, 12), 2: (6, 18)}            # m of P = m·k + 1
BASE_FORMS = {1: {(1, 6), (9, 2)}, 2: {(1, 6), (1, 18)}}  # (d, e / k)
PHI = {1: 1, 9: 6}
B = {1: 36, 2: 108}
SHOWN = 5
FILE = re.compile(r'(?:^|/)run-(\d)/run-(\d{3})-m(\d+)\.xz$')
CLASSES = ('parse', 'form', 'shape', 'range', 'order', 'base', 'witness',
           'count', 'cover')


def say(*parts):
    print(*parts, flush=True)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for block in iter(lambda: fh.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def product(values):
    """The exact product of values by a balanced tree (1 for none)."""
    level = [MPZ(v) for v in values]
    if not level:
        return MPZ(1)
    while len(level) > 1:
        pairs = [level[i] * level[i + 1] for i in range(0, len(level) - 1, 2)]
        if len(level) % 2:
            pairs.append(level[-1])
        level = pairs
    return level[0]


def square_bits(values):
    """bitlen(G²) - 1 for G the product of values."""
    g = product(values)
    return int((g * g).bit_length()) - 1


def lucas(p, qs, wits):
    """Whether each (q, a) passes: a^((p-1)/q) != 1 and a^(p-1) = 1."""
    if len(qs) != len(wits):
        return False
    pm = MPZ(p)
    for q, a in zip(qs, wits):
        if not 2 <= a < p:
            return False
        y = POWMOD(a, (p - 1) // q, pm)
        if y == 1 or POWMOD(y, q, pm) != 1:
            return False
    return True


class Fails:
    """Failure counts by class, with the first few examples of each."""

    def __init__(self):
        self.count, self.shown = {}, {}

    def add(self, cls, text):
        self.count[cls] = self.count.get(cls, 0) + 1
        shown = self.shown.setdefault(cls, [])
        if len(shown) < SHOWN:
            shown.append(text)

    def merge(self, data):
        for cls, n in data['count'].items():
            self.count[cls] = self.count.get(cls, 0) + n
            shown = self.shown.setdefault(cls, [])
            shown.extend(data['shown'][cls][:SHOWN - len(shown)])

    def total(self):
        return sum(self.count.values())

    def as_dict(self):
        return {'count': dict(self.count), 'shown': dict(self.shown)}


# ---- the base certificates -------------------------------------------------

def read_base(path):
    """The base file's lines, decompressed, as text lines."""
    with lzma.open(path, 'rt') as fh:
        return fh.read().splitlines()


def base_primes(lines):
    """The p of every base line, in file order (third field)."""
    return [int(line.split('\t')[2]) for line in lines]


def check_base(case, lines, known=None):
    """(Fails, primes) for one case's base certificates; KNOWN, the
    case's base primes, defaults to those of LINES (the timed probe
    passes the whole set with a slice of the lines)."""
    fails = Fails()
    primes = []
    seen = set()
    try:
        known = set(base_primes(lines)) if known is None else known
    except (ValueError, IndexError):
        known = set()
        fails.add('parse', 'a base line without a third field')
    for no, line in enumerate(lines, 1):
        where = 'base%d:%d' % (case, no)
        f = line.split('\t')
        try:
            if len(f) != 7:
                raise ValueError
            lcase, row, p, d, e = (int(v) for v in f[:5])
            fac = [tuple(int(y) for y in t.split('^')) for t in
                   f[5].split(',')]
            wits = [int(w) for w in f[6].split(',')]
            if any(len(t) != 2 for t in fac):
                raise ValueError
        except ValueError:
            fails.add('parse', where)
            continue
        qs = [q for q, _ in fac]
        ok = lcase == case and row >= 1 and p > 3
        ok = ok and all(a < b for a, b in zip(qs, qs[1:])) and qs[0] >= 2
        ok = ok and all(a >= 1 for _, a in fac)
        ok = ok and math.prod(q ** a for q, a in fac) == p - 1
        ok = ok and d in PHI and e * PHI[d] == p - 1
        kq = [(q, a) for q, a in fac if q > 3]
        k = math.prod(q for q, _ in kq)
        ok = ok and all(a == 1 for _, a in kq) and e % k == 0
        ok = ok and (d, e // k) in BASE_FORMS[case]
        if not ok:
            fails.add('form', where)
            continue
        if any(q > 3 and q not in known for q in qs):
            fails.add('range', where + ' a prime of k is not a base prime')
            continue
        if p in seen:
            fails.add('order', where + ' p twice')
            continue
        seen.add(p)
        if not lucas(p, qs, wits):
            fails.add('witness', where)
            continue
        primes.append(p)
    return fails, primes


def run_base(args):
    case = args.case
    path = os.path.join(args.indir, 'base%d.txt.xz' % case)
    t0 = time.time()
    lines = read_base(path)
    fails, primes = check_base(case, lines)
    out = {'case': case, 'sha256': sha256_file(path), 'lines': len(lines),
           'passed': len(primes), 'bits': square_bits(primes),
           'fails': fails.as_dict(), 'seconds': round(time.time() - t0, 1)}
    write_json(args.output, out)
    say('base case %d: %d lines, %d passed, failures %d %s; '
        'bitlen(product²) - 1 = %d; %.1f s'
        % (case, out['lines'], out['passed'], fails.total(),
           fails.count, out['bits'], out['seconds']))
    return 1 if fails.total() or out['passed'] != out['lines'] else 0


# ---- the run lines ---------------------------------------------------------

STATE = {}


def load_case(indir, case):
    """(S as list, base primes as set) for a case, rebuilt from the base
    file; n is read from the case's counts.json."""
    lines = read_base(os.path.join(indir, 'base%d.txt.xz' % case))
    base = base_primes(lines)
    with open(os.path.join(indir, 'run-%d' % case, 'counts.json')) as fh:
        n = json.load(fh)['n']
    return sorted(base)[:n], set(base)


def case_state(indir, case):
    key = (os.path.realpath(indir), case)
    if key not in STATE:
        STATE[key] = load_case(indir, case)
    return STATE[key]


def check_line(case, run, m, f, s, base):
    """(P, chunk key, fail class or None, text) for one parsed line."""
    try:
        if len(f) != 5:
            raise ValueError
        lcase, lrun, lm = int(f[0]), int(f[1]), int(f[2])
        idx = [int(v) for v in f[3].split(b',')]
        wits = [int(v) for v in f[4].split(b',')]
    except ValueError:
        return None, None, 'parse', ''
    if lcase != case or lrun != run or lm != m or m not in FORMS[case]:
        return None, None, 'form', 'case, run or m'
    if any(b <= a for a, b in zip(idx, idx[1:])):
        return None, None, 'form', 'indices not increasing'
    if not all(0 <= i < len(s) for i in idx):
        return None, None, 'range', 'an index outside S'
    if run == 0:
        if not 1 <= len(idx) <= 3:
            return None, None, 'shape', 'run 0 needs 1 to 3 primes'
        key = (run, m, idx[0])
    else:
        if len(idx) != 4 or idx[0] != run - 1:
            return None, None, 'shape', 'run j needs S[j-1] and 3 more'
        key = (run, m, idx[1])
    primes = [s[i] for i in idx]
    p = m * math.prod(primes) + 1
    if p in base:
        return p, key, 'base', 'P is a base prime'
    if not lucas(p, [2, 3] + primes, wits):
        return p, key, 'witness', 'Lucas test fails'
    return p, key, None, ''


def check_file(job):
    """The result of one run file: lines, chunks, failures, time."""
    indir, rel, limit = job
    t0 = time.time()
    name = FILE.search(rel)
    path = os.path.join(indir, rel)
    fails = Fails()
    chunks = {}  # finished chunks: key -> [primes, bits]
    cur, group = None, []
    out = {'file': rel, 'bytes': os.path.getsize(path),
           'sha256': sha256_file(path), 'lines': 0, 'limit': limit}
    if not name:
        fails.add('parse', rel + ': not a run file name')
        out['fails'] = fails.as_dict()
        return out
    case, run, m = (int(g) for g in name.groups())
    s, base = case_state(indir, case)
    out.update(case=case, run=run, m=m)
    if 2 in s or 3 in s:
        fails.add('form', '2 or 3 in S')
    prev = None
    with lzma.open(path, 'rb') as fh:
        for no, raw in enumerate(fh, 1):
            if limit and no > limit:
                break
            out['lines'] += 1
            f = raw.rstrip(b'\n').split(b'\t')
            p, key, cls, text = check_line(case, run, m, f, s, base)
            where = '%s:%d' % (rel, no)
            if cls in ('parse', 'form', 'range', 'shape'):
                fails.add(cls, '%s %s' % (where, text))
                continue
            idx = tuple(int(v) for v in f[3].split(b','))
            if prev is not None and idx <= prev:
                fails.add('order', where + ' not after the line before')
            prev = idx
            if cls:
                fails.add(cls, '%s %s' % (where, text))
                continue
            if key != cur:
                # in index order a chunk's lines are consecutive, so a
                # chunk is closed when the next begins (memory stays at
                # one chunk); a closed chunk seen again is out of order
                if cur is not None:
                    chunks[cur] = [len(group), square_bits(group)]
                if key in chunks:
                    fails.add('order', where + ' chunk %s again' % (key,))
                cur, group = key, []
            group.append(p)
    if cur is not None:
        chunks[cur] = [len(group), square_bits(group)]
    out['chunks'] = {'%d,%d,%d' % k: v for k, v in sorted(chunks.items())}
    out['fails'] = fails.as_dict()
    out['seconds'] = round(time.time() - t0, 2)
    return out


def file_list(args):
    names = list(args.file or [])
    if args.list:
        with open(args.list) as fh:
            names += [x for x in fh.read().split('\n') if x]
    return names


def run_lines(args):
    names = file_list(args)
    if not names or len(set(names)) != len(names):
        say('lines: no file, or a file twice')
        return 2
    jobs = [(args.indir, n, args.limit) for n in names]
    # the largest files first: the longest job never starts last
    jobs.sort(key=lambda j: -os.path.getsize(os.path.join(j[0], j[1])))
    for rel in names:  # loaded before the fork, so workers share them
        name = FILE.search(rel)
        if name:
            case_state(args.indir, int(name.group(1)))
    t0 = time.time()
    if args.workers > 1:
        ctx = multiprocessing.get_context('fork')
        with ctx.Pool(min(args.workers, len(jobs))) as pool:
            results = pool.map(check_file, jobs, chunksize=1)
    else:
        results = [check_file(j) for j in jobs]
    results.sort(key=lambda r: r['file'])
    fails = Fails()
    for r in results:
        fails.merge(r['fails'])
    out = {'files': results, 'workers': args.workers, 'limit': args.limit,
           'seconds': round(time.time() - t0, 2), 'fails': fails.as_dict()}
    write_json(args.output, out)
    lines = sum(r['lines'] for r in results)
    say('lines: %d files, %d lines, failures %d %s; %.1f s wall'
        % (len(results), lines, fails.total(), fails.count, out['seconds']))
    for cls in sorted(fails.shown):
        for text in fails.shown[cls]:
            say('FAIL %s: %s' % (cls, text))
    return 1 if fails.total() else 0


# ---- the wave gate ---------------------------------------------------------

def all_run_files(indir):
    out = []
    for case in (1, 2):
        d = os.path.join(indir, 'run-%d' % case)
        out += ['run-%d/%s' % (case, f) for f in sorted(os.listdir(d))
                if f.endswith('.xz')]
    return out


def run_gate(args):
    """Project the remaining files from wave 1's slowest rate (seconds
    per compressed byte): the longest-first schedule on W workers ends
    within total/W + the largest job. Fits when that is at most
    FRACTION of the cap."""
    wave = read_json(args.results)
    done = {r['file'] for r in wave['files']}
    rate = max(r['seconds'] / r['bytes'] for r in wave['files'])
    rest = [f for f in all_run_files(args.indir) if f not in done]
    sizes = [os.path.getsize(os.path.join(args.indir, f)) for f in rest]
    projected = (sum(sizes) / args.workers + max(sizes, default=0)) * rate
    room = args.cap * 60 * args.fraction
    with open(args.output, 'x') as fh:
        fh.write(''.join(f + '\n' for f in rest))
    fits = projected <= room
    say('gate: wave 1 %d files, slowest %.3g s per MB; the rest %d files, '
        '%.1f MB on %d workers: projected %.1f min against %.1f min '
        '(%.2f of the %d-minute cap): %s'
        % (len(done), rate * 1e6, len(rest), sum(sizes) / 1e6,
           args.workers, projected / 60, room / 60, args.fraction,
           args.cap, 'FIT' if fits else 'NO FIT'))
    return 0 if fits else 3


# ---- the case's totals and bound -------------------------------------------

def log10_2_above(p10, q10):
    """10^p10 < 2^q10, exactly: then log10(2) > p10/q10."""
    return MPZ(10) ** p10 < MPZ(2) ** q10


def run_total(args):
    case = args.case
    fails = Fails()
    counts = read_json(args.counts or os.path.join(
        args.indir, 'run-%d' % case, 'counts.json'))
    base = read_json(args.base)
    s, _ = case_state(args.indir, case)
    with open(os.path.join(args.indir, 'run-%d' % case, 's.txt')) as fh:
        s_file = [int(x) for x in fh.read().split()]
    if s != s_file:
        fails.add('count', 's.txt is not the N smallest base primes')
    if 2 in s or 3 in s:
        fails.add('form', '2 or 3 in S')
    if base['case'] != case or base['fails']['count'] or \
            base['passed'] != base['lines']:
        fails.add('count', 'the base check did not pass')
    results = [r for path in args.results for r in read_json(path)['files']
               if r.get('case') == case]
    names = [r['file'] for r in results]
    want = [f for f in all_run_files(args.indir)
            if f.startswith('run-%d/' % case)]
    if sorted(names) != want:
        fails.add('cover', 'files checked are not every run file once')
    pairs = [(r['run'], r['m']) for r in results]
    if len(set(pairs)) != len(pairs):
        fails.add('cover', 'a (run, m) in two files')
    if any(r['fails']['count'] for r in results):
        fails.add('count', 'a run file has failures')
    if any(r.get('limit') for r in results):
        fails.add('cover', 'a file read in part')
    mine = {}
    for r in results:
        for key, v in r['chunks'].items():
            if key in mine:
                fails.add('cover', 'chunk %s in two files' % key)
            mine[key] = v
    listed = {'%d,%d,%d' % (c['run'], c['m'], c['a']): c
              for c in counts['chunks']}
    if len(listed) != len(counts['chunks']):
        fails.add('count', 'a chunk listed twice in counts.json')
    for key, c in listed.items():
        got = mine.get(key, [0, 0])
        if got != [c['primes'], c['bits']]:
            fails.add('count', 'chunk %s: mine %s, counts %s'
                      % (key, got, [c['primes'], c['bits']]))
    for key in mine:
        if key not in listed:
            fails.add('count', 'chunk %s not in counts.json' % key)
    primes = sum(v[0] for v in mine.values())
    bits = (B[case].bit_length() - 1) + base['bits'] + sum(
        v[1] for v in mine.values())
    p10, q10 = counts['p10'], counts['q10']
    guard = log10_2_above(p10, q10)
    digits = bits * p10 // q10 if guard else None
    checks = {'primes': (primes, counts['primes']),
              'bits': (bits, counts['bits']),
              'base bits': (base['bits'], counts['sw']['bits']),
              'base primes': (base['passed'], counts['sw']['primes']),
              'D': (digits, counts['digits'])}
    for label, (a, b) in checks.items():
        if a != b:
            fails.add('count', '%s: mine %s, counts %s' % (label, a, b))
    if not guard:
        fails.add('count', '10^P10 < 2^Q10 does not hold')
    out = {'case': case, 'files': len(results),
           'lines': sum(r['lines'] for r in results), 'primes': primes,
           'base_primes': base['passed'], 'bits': bits, 'p10': p10,
           'q10': q10, 'log10_2_above': guard, 'digits': digits,
           'fails': fails.as_dict()}
    write_json(args.output, out)
    say('total case %d: %d files, %d lines, %d primes (+ %d base); bits '
        '%d; 10^%d < 2^%d exactly: %s; x > 10^%s; failures %d %s'
        % (case, out['files'], out['lines'], primes, base['passed'], bits,
           p10, q10, guard, digits, fails.total(), fails.count))
    for cls in sorted(fails.shown):
        for text in fails.shown[cls]:
            say('FAIL %s: %s' % (cls, text))
    say('PASS' if not fails.total() else 'FAIL')
    return 1 if fails.total() else 0


# ---- planted wrong copies ---------------------------------------------------

PLANT_FILE = 'run-1/run-000-m6.xz'


def head_lines(path, n):
    out = []
    with lzma.open(path, 'rb') as fh:
        for raw in fh:
            out.append(raw)
            if len(out) == n:
                break
    return out


def first_witness(p, q):
    """The least a >= 2 with a^((p-1)/q) != 1 and a^(p-1) = 1 (p prime)."""
    a = 2
    while not lucas(p, [q], [a]):
        a += 1
    return a


def run_plant(args):
    """KIND: witness (the line's first witness made 4, so 4^((P-1)/2) =
    2^(P-1) = 1), twice (the line repeated), unforced (its last index
    set to N, outside S), base (a line for P = 6·S[0] + 1, a base prime,
    with good witnesses, put in order), count (counts.json with chunk
    0's bits raised by 1). The lines kinds write the first LINES lines
    of run-1/run-000-m6.xz, planted at the middle, to DIR/run-1/."""
    s, base = case_state(args.indir, 1)
    os.makedirs(os.path.join(args.output, 'run-1'))
    for rel in ('base1.txt.xz', 'run-1/s.txt') + (
            () if args.kind == 'count' else ('run-1/counts.json',)):
        with open(os.path.join(args.indir, rel), 'rb') as src, \
                open(os.path.join(args.output, rel), 'xb') as dst:
            dst.write(src.read())
    if args.kind == 'count':
        counts = read_json(os.path.join(args.indir, 'run-1', 'counts.json'))
        counts['chunks'][0]['bits'] += 1
        write_json(os.path.join(args.output, 'run-1', 'counts.json'), counts)
        say('plant count: chunk 0 bits %d' % counts['chunks'][0]['bits'])
        return 0
    lines = head_lines(os.path.join(args.indir, PLANT_FILE), args.lines)
    at = len(lines) // 2
    f = lines[at].rstrip(b'\n').split(b'\t')
    if args.kind == 'witness':
        w = f[4].split(b',')
        f[4] = b','.join([b'4'] + w[1:])
        lines[at] = b'\t'.join(f) + b'\n'
    elif args.kind == 'twice':
        lines.insert(at, lines[at])
    elif args.kind == 'unforced':
        idx = f[3].split(b',')
        f[3] = b','.join(idx[:-1] + [str(len(s)).encode()])
        lines[at] = b'\t'.join(f) + b'\n'
    elif args.kind == 'base':
        p = 6 * s[0] + 1
        if p not in base:
            say('plant base: 6·S[0] + 1 = %d is not a base prime' % p)
            return 2
        wit = [first_witness(p, q) for q in (2, 3, s[0])]
        new = b'1\t0\t6\t0\t' + ','.join(map(str, wit)).encode() + b'\n'
        keys = [tuple(int(v) for v in x.split(b'\t')[3].split(b','))
                for x in lines]
        at = bisect.bisect_left(keys, (0,))
        lines.insert(at, new)
    else:
        say('plant: unknown kind %s' % args.kind)
        return 2
    with lzma.open(os.path.join(args.output, PLANT_FILE), 'wb') as fh:
        fh.write(b''.join(lines))
    say('plant %s: %d lines, planted at line %d'
        % (args.kind, len(lines), at + 1))
    return 0


# ---- input and output -------------------------------------------------------

def read_json(path):
    with open(path) as fh:
        return json.load(fh)


def write_json(path, data):
    with open(path, 'x') as fh:
        json.dump(data, fh, sort_keys=True)
        fh.write('\n')


def init_parser():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('base', help='check a case\'s base certificates')
    p.add_argument('-i', '--indir', required=True, help='the input folder')
    p.add_argument('-c', '--case', type=int, choices=(1, 2), required=True,
                   help='the case')
    p.add_argument('-o', '--output', required=True, help='a new JSON file')
    p = sub.add_parser('lines', help='check run files line by line')
    p.add_argument('-i', '--indir', required=True, help='the input folder')
    p.add_argument('-f', '--file', action='append',
                   help='a run file under IN (repeatable)')
    p.add_argument('-F', '--list', help='a file of run files, one a line')
    p.add_argument('-o', '--output', required=True, help='a new JSON file')
    p.add_argument('-w', '--workers', type=int, default=1,
                   help='worker processes (default 1)')
    p.add_argument('-l', '--limit', type=int, default=0,
                   help='check only the first N lines of each file')
    p = sub.add_parser('gate', help='project the rest from wave 1')
    p.add_argument('-i', '--indir', required=True, help='the input folder')
    p.add_argument('-r', '--results', required=True, help="wave 1's JSON")
    p.add_argument('-o', '--output', required=True,
                   help='a new file listing the rest')
    p.add_argument('-w', '--workers', type=int, required=True,
                   help='worker processes of the next wave')
    p.add_argument('-c', '--cap', type=int, required=True,
                   help="the next wave's cap in minutes")
    p.add_argument('-q', '--fraction', type=float, default=0.8,
                   help='the share of the cap the projection may use')
    p = sub.add_parser('total', help="a case's counts and bound")
    p.add_argument('-i', '--indir', required=True, help='the input folder')
    p.add_argument('-c', '--case', type=int, choices=(1, 2), required=True,
                   help='the case')
    p.add_argument('-e', '--base', required=True, help="base's JSON")
    p.add_argument('-r', '--results', action='append', required=True,
                   help="a lines JSON (repeatable)")
    p.add_argument('-n', '--counts', help='a counts.json other than IN\'s')
    p.add_argument('-o', '--output', required=True, help='a new JSON file')
    p = sub.add_parser('plant', help='a planted wrong copy')
    p.add_argument('-i', '--indir', required=True, help='the input folder')
    p.add_argument('-k', '--kind', required=True,
                   choices=('witness', 'twice', 'unforced', 'base', 'count'),
                   help='the plant')
    p.add_argument('-o', '--output', required=True, help='a new folder')
    p.add_argument('-n', '--lines', type=int, default=2000,
                   help='lines of the planted file (default 2000)')
    return ap


def main(argv=None):
    sys.set_int_max_str_digits(0)
    args = init_parser().parse_args(argv)
    run = {'base': run_base, 'lines': run_lines, 'gate': run_gate,
           'total': run_total, 'plant': run_plant}[args.cmd]
    try:
        return run(args)
    except (OSError, ValueError, KeyError) as e:
        say('input refused: %s: %s' % (type(e).__name__, e))
        return 2


if __name__ == '__main__':
    sys.exit(main())
