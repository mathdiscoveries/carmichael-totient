"""The descent's checker: reads descent.py's records and checks every
step of every tree from the hypotheses of Lemmas B, B2 and C as
t3-descent-1.md states them. It shares no code with descent.py or
preimages.py: its arithmetic, its Lucas check and its list of roots are
its own.

Plain words. A tree is a proof when its root is a pair (a, b) the
bound needs, each child's new fact is what its parent's rule allows,
the children of each split cover every case, every forced prime meets
its lemma's hypotheses at the node it was forced in and is proved
prime, every new prime a Lemma C split adds is proved prime from the
certificate its child must carry (a child with none is refused), and
every leaf has phi(n) >= 10^K. The node ids of a tree must be 0, 1,
2, ... in file order, so no id stands for two nodes (F22-A). This
script checks each of those, and the file must hold exactly one tree
for each pair (a, b), a, b >= 2, with 2^(a+1) 5^(b-1) < 10^K; the other
pairs are closed by that inequality alone.

Usage: descent_check.py -i INFILE -K DIGITS [-p PROCS] [-s]
Options: -i/--infile (the records, JSON lines; .gz is compressed),
-K/--digits (the bound), -p/--procs (worker processes, default 1),
-s/--stuck-ok (stuck and open leaves allowed, every other step
checked: for a tree of `descent.py -c`, which leafcheck.py closes),
-h/--help. Prints one line per failure (at most 20) and a summary;
exit 0 when every check holds, 1 otherwise.
"""
# Standard Library
import argparse
import gzip
import json
import multiprocessing
import sys

SMALL_LIMIT = 50


def num(f):
    out = 1
    for q, c in f.items():
        out *= q ** c
    return out


def merge(f, g):
    out = dict(f)
    for q, c in g.items():
        out[q] = out.get(q, 0) + c
    return out


def as_dict(pairs):
    out = {}
    for q, c in pairs:
        if c < 1 or q in out:
            raise ValueError('bad factor list')
        out[q] = c
    return out


def is_small_prime(p):
    return p >= 2 and all(p % i for i in range(2, int(p ** 0.5) + 1))


def certified(P, pf, wit, primes):
    """P - 1 = pf exactly, each q of pf a prime already established,
    and P prime: by trial division when P < 50, else by a Lucas witness
    a_q for each q, with a_q^(P-1) = 1 and a_q^((P-1)/q) != 1 (mod P)."""
    if num(pf) != P - 1 or not set(pf) <= primes:
        return False
    if P < SMALL_LIMIT:
        return is_small_prime(P)
    if set(wit) != set(pf):
        return False
    for q, a in wit.items():
        if pow(a, P - 1, P) != 1 or pow(a, (P - 1) // q, P) == 1:
            return False
    return True


class State:
    def __init__(self, pw, pm1):
        self.pw, self.pm1 = dict(pw), dict(pm1)

    def copy(self):
        return State(self.pw, self.pm1)


def lemma_value(st, D, e, t, other):
    """e phi(d) / other^t as {q: c} if the hypotheses of Lemma B (other
    = 2) or B2 (other = 5) hold at st, else None."""
    full = {2: 5, 5: 2}.get(other)
    if full is None or full not in D or len(set(D)) != len(D):
        return None
    if other in D and t != 0:
        return None
    for q in D:
        if q not in st.pw or not st.pw[q][1]:
            return None
    phid = {}
    for q in D:
        k = st.pw[q][0]
        phid = merge(phid, st.pm1[q])
        if k > 1:
            phid = merge(phid, {q: k - 1})
    if not set(phid) <= set(st.pw):
        return None
    for q, c in e.items():
        if q in D or q not in st.pw or c > st.pw[q][0] - 1:
            return None
    top = merge(phid, e)
    if t < 0 or top.get(other, 0) < t:
        return None
    if t:
        top[other] -= t
        if not top[other]:
            del top[other]
    return top


def phi_at_least(st, K):
    v = 1
    for p, (k, _) in st.pw.items():
        v *= (p - 1) * p ** (k - 1)
    return v >= 10 ** K


def check_tree(r, K, fail, stuck_ok=False):
    a, b = r['a'], r['b']
    nodes = r['nodes']
    # The ids must be 0, 1, 2, ... in order: a repeated id would let a
    # later node's state stand for an earlier node's fate (F22-A,
    # repaired 2026-11-20 21:4x Z).
    if [nd.get('id') for nd in nodes] != list(range(len(nodes))):
        return fail('%d %d: node ids not 0, 1, ... in order' % (a, b))
    states, kids = {}, {}
    for nd in nodes:
        nid, par, addn = nd['id'], nd['parent'], nd['add']
        if par is None:
            if nid != 0 or addn is not None:
                return fail('%d^%d: bad root record' % (a, b))
            st = State({2: (a, True), 5: (b, True)}, {2: {}, 5: {2: 2}})
        else:
            if par not in states or par >= nid:
                return fail('%d %d node %d: parent %s' % (a, b, nid, par))
            st = states[par].copy()
            p, k, exact, pf, wit = addn
            kids.setdefault(par, []).append((p, k, exact, pf, wit))
            # A child adds a power of a prime its parent knows (a power
            # split: no certificate) or a new prime (a Lemma C child):
            # a new prime must carry its certificate and pass it
            # (14-R1, repaired 2026-11-20 20:0x Z).
            if p in st.pw:
                if pf is not None:
                    return fail('%d %d node %d: child prime %d' % (a, b,
                                                                   nid, p))
            else:
                if pf is None or wit is None or not certified(
                        p, as_dict(pf), as_dict(wit), set(st.pw)):
                    return fail('%d %d node %d: child prime %d' % (a, b,
                                                                   nid, p))
                st.pm1[p] = as_dict(pf)
            st.pw[p] = (k, exact)
        for P, D, e, t, other, pf, wit in nd['forced']:
            T = lemma_value(st, D, as_dict(e), t, other)
            if T is None or T != as_dict(pf):
                return fail('%d %d node %d: hypotheses for %d' % (a, b, nid,
                                                                  P))
            if P != num(T) + 1 or P in st.pw or P < 3:
                return fail('%d %d node %d: value %d' % (a, b, nid, P))
            if not certified(P, T, as_dict(wit), set(st.pw)):
                return fail('%d %d node %d: certificate %d' % (a, b, nid, P))
            st.pw[P] = (1, False)
            st.pm1[P] = T
        states[nid] = st
    for nd in nodes:
        nid, fate = nd['id'], nd['fate']
        st = states[nid]
        got = kids.get(nid, [])
        if fate[0] == 'closed':
            if got or not phi_at_least(st, K):
                return fail('%d %d node %d: not closed' % (a, b, nid))
        elif fate[0] == 'power':
            p = fate[1]
            if p not in st.pw or st.pw[p][1]:
                return fail('%d %d node %d: power split' % (a, b, nid))
            k = st.pw[p][0]
            want = {(p, k, True), (p, k + 1, False)}
            if len(got) != 2 or {(q, c, x) for q, c, x, _, _ in got} != want:
                return fail('%d %d node %d: power children' % (a, b, nid))
        elif fate[0] == 'c':
            _, D, e, t, other, Ps = fate
            T = lemma_value(st, D, as_dict(e), t, other)
            if T is None or len(Ps) < 1 or len(set(Ps)) != len(Ps):
                return fail('%d %d node %d: Lemma C hypotheses' % (a, b, nid))
            prod = 1
            for P in Ps:
                if P in st.pw or P < 3:
                    return fail('%d %d node %d: Lemma C prime' % (a, b, nid))
                prod *= P - 1
            if prod != num(T):
                return fail('%d %d node %d: Lemma C product' % (a, b, nid))
            if sorted((q, c, x) for q, c, x, _, _ in got) != \
                    sorted((P, 1, False) for P in Ps):
                return fail('%d %d node %d: Lemma C children' % (a, b, nid))
        else:
            if not (stuck_ok and fate[0] in ('stuck', 'open') and not got):
                return fail('%d %d node %d: leaf %s' % (a, b, nid, fate[0]))
    return True


def roots(K):
    out, top = set(), 10 ** K
    b = 2
    while 2 ** 3 * 5 ** (b - 1) < top:
        a = 2
        while 2 ** (a + 1) * 5 ** (b - 1) < top:
            out.add((a, b))
            a += 1
        b += 1
    return out


def check_line(args):
    """One tree line: ((a, b) or None, K, failures, counts)."""
    ln, K = args[:2]
    stuck_ok = args[2] if len(args) > 2 else False
    fails = []
    r = json.loads(ln)
    key = (r['a'], r['b'])
    counts = {'trees': 1, 'nodes': len(r['nodes']),
              'forced': sum(len(n['forced']) for n in r['nodes'])}
    if r['K'] != K:
        fails.append('%d %d: K %s' % (key + (r['K'],)))
        return key, fails, counts
    try:
        check_tree(r, K, fails.append, stuck_ok)
    except (ValueError, KeyError, TypeError) as exc:
        fails.append('%d %d: malformed (%s)' % (key + (exc,)))
    return key, fails, counts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('-i', '--infile', required=True)
    ap.add_argument('-K', '--digits', type=int, required=True)
    ap.add_argument('-p', '--procs', type=int, default=1)
    ap.add_argument('-s', '--stuck-ok', action='store_true')
    a = ap.parse_args(argv)
    opener = gzip.open if a.infile.endswith('.gz') else open
    fails, seen = [], set()
    counts = {'trees': 0, 'nodes': 0, 'forced': 0}
    with opener(a.infile, 'rt') as fh:
        jobs = ((ln, a.digits, a.stuck_ok) for ln in fh)
        if a.procs > 1:
            pool = multiprocessing.Pool(a.procs)
            results = pool.imap_unordered(check_line, jobs, 4)
        else:
            results = map(check_line, jobs)
        for key, f, c in results:
            if key in seen:
                fails.append('%d %d: twice' % key)
            seen.add(key)
            fails.extend(f)
            for k in counts:
                counts[k] += c[k]
    need = roots(a.digits)
    for ab in sorted(need - seen):
        fails.append('%d %d: missing' % ab)
    for ab in sorted(seen - need):
        fails.append('%d %d: not a root' % ab)
    for msg in fails[:20]:
        print('FAIL', msg)
    print('K %d: trees %d of %d roots, nodes %d, forced primes %d; '
          'failures %d' % (a.digits, counts['trees'], len(need),
                           counts['nodes'], counts['forced'], len(fails)))
    if a.stuck_ok:
        print('every step checked, stuck and open leaves allowed (no '
              'bound read here): %s' % (not fails))
    else:
        print('every witness m >= 10^%d: %s' % (
            a.digits, 'checked' if not fails else 'not checked'))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
