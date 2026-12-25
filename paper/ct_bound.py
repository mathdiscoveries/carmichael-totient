"""Deterministic forced-prime certificate producer past Schlafly and Wagon's
sets, by Ford's runs, each with its Lucas primality certificate, and the
lower bound on a counterexample x that they give.

Run: python3 -I ct_bound.py -c CASE -b BASE -o OUT [-n N] [-T DIGITS]
     [-r RUNS] [-w WORKERS] [-t MINUTES]
     python3 -I ct_bound.py -p KIND -i IN -o OUT   (a planted copy)

Plain words. If x is a counterexample, Lemma 7.2 (Ford 1998, section 7)
says that P² divides x for every prime P = m·k + 1, where k is a
product of distinct primes already known to have their squares divide
x and m is 6 or 12 (case 1, 3² exactly divides x) or 6 or 18 (case 2,
3³ divides x). BASE is the certified base prime set for the case, every
line already verified by the independent checker (ct_recheck.py). S is its N smallest
primes. Following Ford, run 0 tries every k that is a product of 1, 2
or 3 primes of S, and run j >= 1 every k that is S[j - 1] times three
larger primes of S. A candidate whose P is in BASE is skipped, so no
prime is counted twice. Each prime found gets a certificate line:

  case, run, m, the indices into S of k's primes (increasing), and a
  Lucas witness for each prime q of P - 1 = m·k, in the order 2, 3,
  then k's primes.

Work is cut into chunks: (run, m, a), a being the index of k's first
prime in run 0 and of its second in run j. Chunks are taken in that
fixed order and the output is their prefix: after each chunk the bound
is updated, and the producer stops after the first chunk at which both
the bound reaches DIGITS or the runs run out. Workers change only the
speed, never the output.

The bound. For each chunk, G is the exact product of its primes; for
BASE, the product of its primes. With B the case's base (36 = 2²·3² or
108 = 2²·3³), x >= B·∏G² >= 2^bits, bits = (bitlen(B) - 1) +
Σ (bitlen(G²) - 1), and since 10^P10 < 2^Q10 (checked here, exactly),
x > 10^D with D = floor(bits·P10/Q10). This is the registered size
convention, from exact integer bit lengths only.

Exit status: 0 the target reached; 3 the runs or the time budget ended
first (the counts say so; every written chunk is complete);
2 an input refused.
"""
# Standard Library
import argparse
import functools
import hashlib
import json
import lzma
import multiprocessing
import os
import sys
import time

# Third Party
import numpy

try:
    import gmpy2
    MPZ, POWMOD = gmpy2.mpz, gmpy2.powmod
except ImportError:  # pure-Python exact integer fallback when gmpy2 is absent
    gmpy2 = None
    MPZ, POWMOD = int, pow

FORMS = {1: (6, 12), 2: (6, 18)}
BASE = {1: 36, 2: 108}
# log10(2) > P10 / Q10: a convergent of its continued fraction, checked
# exactly by check_log10_2 before any bound is written.
P10, Q10 = 1936274, 6432163
WITNESSES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
             59, 61, 67, 71, 73, 79, 83, 89, 97)
N_BASE = 1000
TARGET = 11000000000
SIEVE = [r for r in range(5, 512) if all(r % d for d in range(2, r))]
PLANTS = ('composite', 'witness', 'squarefree', 'unforced', 'twice',
          'count')


@functools.lru_cache(maxsize=None)
def check_log10_2(p10, q10):
    """10^p10 < 2^q10, so log10(2) > p10/q10 (exact integers)."""
    return MPZ(10) ** p10 < MPZ(2) ** q10


def read_base(path, case):
    """The primes of a certified base file (xz or text) of the
    case, in file order."""
    opener = lzma.open if path.endswith('.xz') else open
    out = []
    with opener(path, 'rt') as fh:
        for line in fh:
            f = line.split('\t')
            if int(f[0]) != case:
                raise ValueError('base line of another case')
            out.append(int(f[2]))
    return out


def product(xs):
    """The exact product of a list, by a balanced tree."""
    xs = [MPZ(x) for x in xs] or [MPZ(1)]
    while len(xs) > 1:
        xs = [xs[i] * xs[i + 1] if i + 1 < len(xs) else xs[i]
              for i in range(0, len(xs), 2)]
    return xs[0]


def group_bits(primes):
    """bitlen(G²) - 1 for G the product of primes: 2^bits <= G²."""
    g = product(primes)
    return int((g * g).bit_length()) - 1


def digits(bits):
    """D = floor(bits·P10/Q10): x >= 2^bits > 10^D."""
    return bits * P10 // Q10


def chunk_keys(n, runs, case):
    """Every chunk (run, m, a) in the producer's fixed order."""
    for r in range(runs):
        for m in FORMS[case]:
            if r == 0:
                for a in range(n):
                    yield (r, m, a)
            else:
                for a in range(r, n - 2):
                    yield (r, m, a)


class Worker:
    """The search over one case's S; its state is shared by fork."""

    def __init__(self, case, s, base_set):
        self.case = case
        self.s = [MPZ(x) for x in s]
        self.base_set = base_set
        self.r = numpy.array(SIEVE, dtype=numpy.int64)
        self.smod = numpy.array([[int(x % r) for x in s] for r in SIEVE],
                                dtype=numpy.int64)
        width = max(SIEVE)
        inv = numpy.zeros((len(SIEVE), width), dtype=numpy.int64)
        for i, r in enumerate(SIEVE):
            for x in range(1, r):
                inv[i, x] = pow(x, -1, r)
        self.inv = inv
        self.rows = numpy.arange(len(SIEVE))

    def certify(self, p, qs):
        """[a witness per q], or None when the 25 bases find none."""
        pm = p - 1
        full = {}
        out = []
        for q in qs:
            for a in WITNESSES:
                if a not in full:
                    full[a] = POWMOD(a, pm, p) == 1
                if full[a] and POWMOD(a, pm // q, p) != 1:
                    out.append(a)
                    break
            else:
                return None
        return out

    def test(self, m, idx, k, tally, lines, primes):
        """One candidate P = m·k + 1 with k = ∏S[idx]."""
        tally['candidates'] += 1
        p = m * k + 1
        if p in self.base_set:
            tally['dup'] += 1
            return
        if POWMOD(2, p - 1, p) != 1:
            return
        tally['fermat'] += 1
        qs = [2, 3] + [self.s[i] for i in idx]
        wit = self.certify(p, qs)
        if wit is None:
            tally['unresolved'] += 1
            return
        primes.append(p)
        lines.append('%d\t%d\t%d\t%s\t%s\n' % (
            self.case, tally['run'], m, ','.join(map(str, idx)),
            ','.join(map(str, wit))))

    def tails(self, m, fixed, start, tally, lines, primes):
        """Every k = ∏S[fixed]·S[c], c >= start, after the sieve: P
        with a prime factor r < 512 is dropped without a test. Only
        called with two or more fixed primes, so P > 512 and P = r
        cannot be dropped."""
        n = len(self.s)
        if start >= n:
            return
        k0 = product([self.s[i] for i in fixed])
        x = numpy.full(len(SIEVE), m, dtype=numpy.int64) % self.r
        for i in fixed:
            x = x * self.smod[:, i] % self.r
        # P ≡ 0 (mod r) iff S[c] ≡ -x^(-1) (mod r); x = 0 (r | k0) never
        t = (self.r - self.inv[self.rows, x]) % self.r
        t[x == 0] = -1
        hit = (self.smod[:, start:] == t[:, None]).any(axis=0)
        tally['sieved'] += int(hit.sum())
        tally['candidates'] += int(hit.sum())
        for c in numpy.nonzero(~hit)[0]:
            c = int(c) + start
            self.test(m, fixed + (c,), k0 * self.s[c], tally, lines, primes)

    def __call__(self, key):
        r, m, a = key
        tally = {'run': r, 'm': m, 'a': a, 'candidates': 0, 'sieved': 0,
                 'fermat': 0, 'unresolved': 0, 'dup': 0}
        lines, primes = [], []
        n = len(self.s)
        if r == 0:
            self.test(m, (a,), self.s[a], tally, lines, primes)
            for b in range(a + 1, n):
                self.test(m, (a, b), self.s[a] * self.s[b], tally, lines,
                          primes)
                self.tails(m, (a, b), b + 1, tally, lines, primes)
        else:
            for b in range(a + 1, n - 1):
                self.tails(m, (r - 1, a, b), b + 1, tally, lines, primes)
        raw = ''.join(lines).encode()
        tally['primes'] = len(primes)
        tally['bits'] = group_bits(primes) if primes else 0
        tally['sha256'] = hashlib.sha256(raw).hexdigest()
        return tally, lzma.compress(raw, preset=1)


_WORKER = None


def _work(key):
    return _WORKER(key)


def produce(case, base_path, out, n=N_BASE, target=TARGET, runs=None,
            workers=1, minutes=None):
    """Write out/counts.json and out/run-RRR-mM.xz; return the counts."""
    global _WORKER
    if not check_log10_2(P10, Q10):
        raise ValueError('10^P10 < 2^Q10 does not hold')
    base = read_base(base_path, case)
    if len(set(base)) != len(base):
        raise ValueError('a base prime listed twice')
    s = sorted(base)[:n]
    if len(s) < n:
        raise ValueError('fewer than N base primes')
    runs = runs or n - 2
    os.makedirs(out)
    with open(os.path.join(out, 's.txt'), 'x') as fh:
        fh.write(''.join('%d\n' % x for x in s))
    _WORKER = Worker(case, s, frozenset(MPZ(p) for p in base))
    bits_base = BASE[case].bit_length() - 1
    bits_sw = group_bits(base)
    bits = bits_base + bits_sw
    counts = {
        'case': case, 'n': n, 'target': target, 'p10': P10, 'q10': Q10,
        'base': BASE[case], 'bits_base': bits_base,
        's_sha256': hashlib.sha256(
            ','.join(map(str, s)).encode()).hexdigest(),
        'sw': {'primes': len(base), 'bits': bits_sw,
               'digits': digits(bits_base + bits_sw)},
        'chunks': [], 'started': time.time()}
    deadline = time.time() + 60 * minutes if minutes else None
    totals = {'candidates': 0, 'sieved': 0, 'fermat': 0, 'unresolved': 0,
              'dup': 0, 'primes': 0}
    reached = digits(bits) >= target
    why = 'target' if reached else 'runs'
    if not reached:
        keys = chunk_keys(n, runs, case)
        ctx = multiprocessing.get_context('fork')
        pool = ctx.Pool(workers) if workers > 1 else None
        it = pool.imap(_work, keys) if pool else map(_work, keys)
        files = {}
        try:
            for tally, data in it:
                name = 'run-%03d-m%d.xz' % (tally['run'], tally['m'])
                if name not in files:
                    files[name] = open(os.path.join(out, name), 'xb')
                files[name].write(data)
                bits += tally['bits']
                for k in totals:
                    totals[k] += tally[k]
                counts['chunks'].append(tally)
                if digits(bits) >= target:
                    reached, why = True, 'target'
                    break
                if deadline and time.time() > deadline:
                    why = 'time'
                    break
        finally:
            if pool:
                pool.terminate()
            for fh in files.values():
                fh.close()
    counts.update(totals)
    counts.update({'bits': bits, 'digits': digits(bits),
                   'primes_all': len(base) + totals['primes'],
                   'reached': reached, 'ended_by': why,
                   'last': [counts['chunks'][-1][k]
                            for k in ('run', 'm', 'a')]
                   if counts['chunks'] else None,
                   'seconds': round(time.time() - counts['started'], 1)})
    with open(os.path.join(out, 'counts.json'), 'x') as fh:
        json.dump(counts, fh, indent=1, sort_keys=True)
    return counts


def read_lines(path):
    with lzma.open(path, 'rt') as fh:
        return fh.readlines()


def plant(kind, src, dst):
    """A planted wrong copy of an output: its run-000-m6 lines with
    a < 40 only, and counts.json made to match them, then one wrong
    line or count of the kind named. Returns the planted line."""
    with open(os.path.join(src, 'counts.json')) as fh:
        counts = json.load(fh)
    m = FORMS[counts['case']][0]
    lines = [x for x in read_lines(os.path.join(src, 'run-000-m%d.xz' % m))
             if int(x.split('\t')[3].split(',')[0]) < 40]
    chunks = [c for c in counts['chunks']
              if c['run'] == 0 and c['m'] == m and c['a'] < 40]
    i = len(lines) // 2
    f = lines[i].rstrip('\n').split('\t')
    if kind == 'composite':  # a k whose P is composite, same witnesses
        with open(os.path.join(src, 's.txt')) as fh:
            s = [int(x) for x in fh]
        while True:
            f = lines[i].rstrip('\n').split('\t')
            nxt = lines[i + 1].split('\t')[3].split(',')
            idx = [int(v) for v in f[3].split(',')]
            new = idx[:-1] + [idx[-1] + 1]
            if new[-1] < len(s) and [int(v) for v in nxt] > new:
                p = m * product([s[j] for j in new]) + 1
                if POWMOD(2, p - 1, p) != 1:
                    break
            i += 1
        f[3] = ','.join(map(str, new))
        bad = '\t'.join(f) + '\n'
    elif kind == 'witness':  # 4 is a square: 4^((P-1)/2) = 1 for P prime
        w = f[4].split(',')
        f[4] = ','.join(['4'] + w[1:])
        bad = '\t'.join(f) + '\n'
    elif kind == 'squarefree':  # k's first prime listed twice
        while len(lines[i].split('\t')[3].split(',')) != 2:
            i += 1
        f = lines[i].rstrip('\n').split('\t')
        idx, w = f[3].split(','), f[4].split(',')
        f[3] = ','.join([idx[0]] + idx)
        f[4] = ','.join(w[:3] + w[2:])  # still one witness per q
        bad = '\t'.join(f) + '\n'
    elif kind == 'unforced':  # an index past S: a prime not in S
        idx = f[3].split(',')
        f[3] = ','.join(idx[:-1] + [str(counts['n'])])
        bad = '\t'.join(f) + '\n'
    elif kind == 'twice':  # one line listed twice
        bad = lines[i]
        lines.insert(i, bad)
    elif kind == 'count':
        bad = None
    else:
        raise ValueError('no plant %s' % kind)
    if kind not in ('twice', 'count'):
        lines[i] = bad
    os.makedirs(dst)
    with open(os.path.join(dst, 'run-000-m%d.xz' % m), 'xb') as fh:
        fh.write(lzma.compress(''.join(lines).encode(), preset=1))
    counts['chunks'] = chunks
    keep = ('candidates', 'sieved', 'fermat', 'unresolved', 'dup',
            'primes')
    for k in keep:
        counts[k] = sum(c[k] for c in chunks)
    counts['bits'] = (counts['bits_base'] + counts['sw']['bits']
                      + sum(c['bits'] for c in chunks))
    counts['digits'] = digits(counts['bits'])
    counts['primes_all'] = counts['sw']['primes'] + counts['primes']
    counts['planted'] = kind
    if kind == 'count':
        counts['primes_all'] += 1
        bad = 'counts.json primes_all + 1'
    with open(os.path.join(dst, 'counts.json'), 'x') as fh:
        json.dump(counts, fh, indent=1, sort_keys=True)
    return bad


def init_parser():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('-c', '--case', type=int, choices=(1, 2))
    p.add_argument('-b', '--base', help='the case\'s certified base prime file')
    p.add_argument('-o', '--out', required=True, help='a new folder')
    p.add_argument('-n', '--size', dest='n', type=int, default=N_BASE,
                   help='the size of S (default %(default)s)')
    p.add_argument('-T', '--target', type=int, default=TARGET,
                   help='the digits D to reach (default %(default)s)')
    p.add_argument('-r', '--runs', type=int, help='at most this many runs')
    p.add_argument('-w', '--workers', type=int, default=1)
    p.add_argument('-t', '--minutes', type=float,
                   help='stop after the chunk that passes this budget')
    p.add_argument('-p', '--plant', choices=PLANTS)
    p.add_argument('-i', '--input', help='the output a plant copies')
    return p


def main(argv=None):
    a = init_parser().parse_args(argv)
    if os.path.exists(a.out):
        print('refused: %s exists' % a.out)
        return 2
    try:
        if a.plant:
            print(plant(a.plant, a.input, a.out), end='')
            return 0
        if not (a.case and a.base):
            print('refused: -c and -b are needed')
            return 2
        sys.set_int_max_str_digits(0)
        c = produce(a.case, a.base, a.out, a.n, a.target, a.runs,
                    a.workers, a.minutes)
    except (OSError, ValueError) as e:
        print('refused: %s' % e)
        return 2
    print('case %d: %d primes (%d of the base), D = %d, ended by %s, '
          'last chunk %s, %.0f s' % (c['case'], c['primes_all'],
                                     c['sw']['primes'], c['digits'],
                                     c['ended_by'], c['last'], c['seconds']))
    return 0 if c['reached'] else 3


if __name__ == '__main__':
    sys.exit(main())
