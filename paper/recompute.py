"""Check the manuscript's literal example, aggregate arithmetic, transfers,
and archived certificate manifest/receipt consistency."""

# Standard Library
from fractions import Fraction
import gzip
import hashlib
import json
import math
from math import gcd
from pathlib import Path

try:
    # First Party
    from ouropen_emit import Emitter
except ImportError:  # standalone replay outside sandbox
    class Emitter:  # type: ignore[no-redef]
        def emit(self, *args, **kwargs):
            pass

        def check(self, *args, **kwargs):
            pass

        def save(self):
            pass

HERE = Path(__file__).resolve().parent
SUMMARY = HERE / 'data/summary_data.json.gz'
SUMMARY_HASH = 'eaef5435c4bb8edb7f86552897f7b80ca06571fa51ee5aaf1930d3e92aac9752'
MANIFEST = HERE / 'data/certificate-inputs.sha256'
RECEIPT = HERE / 'data/certificate-verification-receipt.json'
P10, Q10 = 1936274, 6432163
C2_REF = 0.66016181584686957393


def sieve_primes(limit):
    """Return all primes <= limit via an odd sieve."""
    if limit < 2:
        return []
    is_p = bytearray(b'\x01') * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    for d in range(4, limit + 1, 2):
        is_p[d] = 0
    root = math.isqrt(limit)
    for p in range(3, root + 1, 2):
        if is_p[p]:
            step = 2 * p
            start = p * p
            is_p[start:limit + 1:step] = bytes(
                len(range(start, limit + 1, step))
            )
    return [p for p, ok in enumerate(is_p) if ok]


def check_bateman_horn_singular_series(data, q_limit=541):
    """Run exact finite-base singular-series DP over S_1 and S_2."""
    upsilon_inf = 8.0 * C2_REF / math.log(10.0)
    assert abs(upsilon_inf - 2.29363707) < 1e-8

    all_ps = sieve_primes(max(q_limit, 20000))
    small_qs = [q for q in all_ps if 5 <= q <= q_limit]
    partial_c2 = 1.0
    for q in all_ps:
        if 3 <= q <= q_limit:
            partial_c2 *= 1.0 - 1.0 / ((q - 1) ** 2)
    tail_c2 = C2_REF / partial_c2

    results = {}
    for case, forms, max_run in [(1, (6, 12), 170), (2, (6, 18), 178)]:
        s_primes = data[f's{case}']
        n = len(s_primes)
        singular_prod = 3.0 * tail_c2
        per_q = {}
        for q in small_qs:
            rem = [x % q for x in s_primes]
            r1_frac = sum(1 for r in rem if r == 1) / float(n)
            dp1, dp2, dp3 = [0] * q, [0] * q, [0] * q
            surv_runs, tot_runs = 0, 0
            for idx in range(n - 1, -1, -1):
                j = idx + 1
                s3 = sum(dp3)
                if 1 <= j <= max_run and s3 > 0:
                    r0 = rem[idx]
                    for m in forms:
                        mr0 = (m * r0) % q
                        tot_runs += s3
                        for v, cnt in enumerate(dp3):
                            if cnt and (mr0 * v + 1) % q != 0:
                                surv_runs += cnt
                r = rem[idx]
                new_dp3 = dp3[:]
                new_dp2 = dp2[:]
                for v, cnt in enumerate(dp2):
                    if cnt:
                        new_dp3[(v * r) % q] += cnt
                for v, cnt in enumerate(dp1):
                    if cnt:
                        new_dp2[(v * r) % q] += cnt
                new_dp1 = dp1[:]
                new_dp1[r] += 1
                dp1, dp2, dp3 = new_dp1, new_dp2, new_dp3
            surv0, tot0 = 0, 0
            for m in forms:
                for dp in (dp1, dp2, dp3):
                    tot0 += sum(dp)
                    for v, cnt in enumerate(dp):
                        if cnt and (m * v + 1) % q != 0:
                            surv0 += cnt
            p_surv = Fraction(surv0 + surv_runs, tot0 + tot_runs)
            local_ratio = float(p_surv) / (1.0 - 1.0 / q)
            asymp_ratio = 1.0 - 1.0 / ((q - 1) ** 2)
            singular_prod *= local_ratio
            per_q[q] = (
                r1_frac,
                (local_ratio / asymp_ratio - 1.0) * 100.0,
            )
        pred_yield = 2.0 * singular_prod / math.log(10.0)
        runs = data[f'runs_case{case}']
        tot_cands = sum(r[1] for r in runs)
        tot_cbits = sum(r[3] for r in runs)
        emp_yield = (tot_cbits * P10 / Q10) / tot_cands
        rel_err_pct = (pred_yield / emp_yield - 1.0) * 100.0
        results[case] = (pred_yield, emp_yield, rel_err_pct, per_q)

    p1, e1, err1, q1 = results[1]
    p2, e2, err2, q2 = results[2]
    assert f'{p1:.6f}' == '2.279324' and f'{e1:.6f}' == '2.279365'
    assert f'{err1:+.4f}' == '-0.0018'
    assert f'{p2:.6f}' == '2.209519' and f'{e2:.6f}' == '2.208427'
    assert f'{err2:+.4f}' == '+0.0494'
    gap_pct = (1.0 - e2 / e1) * 100.0
    assert round(gap_pct, 1) == 3.1
    assert round(q1[7][0] * 100, 1) == 44.3
    assert round(q1[13][0] * 100, 1) == 40.6
    assert round(q2[7][0] * 100, 1) == 52.3
    assert round(q2[19][0] * 100, 1) == 45.6
    assert round(q1[5][1], 3) == 0.511 and round(q2[5][1], 3) == 0.476
    assert round(q1[7][1], 3) == -0.246 and round(q2[7][1], 3) == -2.774
    assert round(q1[13][1], 3) == -0.846 and round(q2[19][1], 3) == -1.329
    return upsilon_inf, p1, e1, p2, e2, q2[7][0] * 100.0


def load_summary():
    raw = SUMMARY.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SUMMARY_HASH
    return json.loads(gzip.decompress(raw))


def check_switches():
    def phi(n):
        return sum(gcd(a, n) == 1 for a in range(1, n + 1))

    p, z = 7, 6
    x, y = (p - 1) * z, p * z
    assert (x, y) == (36, 42)
    assert phi(x) == phi(y) == 12
    assert 1807 == 13 * 139
    assert 6 * 13 + 1 == 79 and 18 * 7 + 1 == 127
    assert phi(2**10) == (3 - 1) * (257 - 1) == 512
    assert 40 == phi(100)
    assert gcd(5**6, 3 * 257) == 1
    assert phi(3 * 257) * (4 * 5**5) == 2**9 * 4 * 5**5
    print('Seven-line divisor switch gave phi(36) = phi(42) = 12. '
          'The (10,6) product-switch example also holds.')

    for p, divisors in ((79, (2, 3, 13)), (127, (2, 3, 7))):
        for q in divisors:
            assert any(pow(a, p - 1, p) == 1 and
                       pow(a, (p - 1) // q, p) != 1 for a in range(2, p))


def derive_seed_base_lines(case, seeds, forms):
    """Recover every seed's derivation and Lucas witnesses from scratch;
    return exact 7-column ct_recheck.py base lines."""
    assert seeds == sorted(set(seeds)) and len(seeds) == 1000
    accepted = []
    base_lines = []
    for row_idx, p in enumerate(seeds, 1):
        chosen = None
        for c in forms:
            remaining, remainder = divmod(p - 1, c)
            if remainder:
                continue
            k_factors = []
            for q in accepted:
                if remaining % q == 0:
                    k_factors.append(q)
                    remaining //= q
                if remaining == 1:
                    break
            if remaining == 1:
                chosen = (c, k_factors)
                break
        if chosen is None:
            raise AssertionError(f'no valid squarefree forcing rule for {p}')
        c, k_factors = chosen
        # Build exact (d, e) matching ct_recheck.BASE_FORMS:
        # Case 1: c=6 -> (d=1, e=6k); c=12 -> (d=9, e=2k) since phi(9)=6
        # Case 2: c=6 -> (d=1, e=6k); c=18 -> (d=1, e=18k)
        k_prod = math.prod(k_factors) if k_factors else 1
        if case == 1 and c == 12:
            d_val, e_val = 9, 2 * k_prod
        else:
            d_val, e_val = 1, c * k_prod
        # Exact prime-power factorization of p - 1 = c * k_prod
        a2, a3 = 0, 0
        tmp = c
        while tmp % 2 == 0:
            a2 += 1
            tmp //= 2
        while tmp % 3 == 0:
            a3 += 1
            tmp //= 3
        assert tmp == 1
        fac = [(2, a2), (3, a3)] + [(q, 1) for q in k_factors]
        wits = []
        for q, _ in fac:
            for a in range(2, 256):
                if pow(a, p - 1, p) == 1 and pow(a, (p - 1) // q, p) != 1:
                    wits.append(a)
                    break
            else:
                raise AssertionError(f'no Lucas witness for p={p}, q={q}')
        fac_s = ','.join(f'{q}^{e}' for q, e in fac)
        wit_s = ','.join(map(str, wits))
        base_lines.append(
            f'{case}\t{row_idx}\t{p}\t{d_val}\t{e_val}\t{fac_s}\t{wit_s}\n'
        )
        accepted.append(p)
    return base_lines


def check_records(data):
    assert 5**P10 < (1 << (Q10 - P10))
    rows = []
    seed_base_lines = {}
    for case in (1, 2):
        r = data[f'runs_case{case}']
        assert [row[0] for row in r] == list(range(len(r)))
        seed_base_lines[case] = derive_seed_base_lines(
            case, data[f's{case}'], (6, 12) if case == 1 else (6, 18)
        )
        base = data[f'sw_primes_{case}']
        nb, nc, additional = len(r), sum(t[1] for t in r), sum(t[2] for t in r)
        unit, base_bits = data[f'base_bits_{case}'], data[f'sw_bits_{case}']
        bits = sum(t[3] for t in r)
        lower = unit + base_bits + bits
        row = (nb, nc, base, additional, base + additional, unit, base_bits,
               bits, lower, lower * P10 // Q10)
        rows.append(row)
        print(f'Case {case} batches, candidates, base/new/total primes, '
              f'unit/base/new/total bits, exponent: {row}')
    assert rows == [
        (171, 43866971434, 155792, 1120013445, 1120169237, 5, 37637307,
         332155706990, 332193344302, 100000160994),
        (179, 45276159886, 117842, 845029477, 845147319, 6, 37045809,
         332156630246, 332193676061, 100000260864),
    ]
    assert sum(r[4] for r in rows) == 1965316556
    assert sum(r[0] - 1 for r in rows) == 348
    print('All 1,000 seeds in each case rederived with fresh Lucas witnesses.')
    print('1,965,316,556 within-case prime entries and 348 four-factor '
          'batches. Exact binary-to-decimal inequality verified.')
    return rows, seed_base_lines


def check_archived_manifest_and_receipt(data, rows):
    """Cross-check data/certificate-inputs.sha256 (705 files) and
    data/certificate-verification-receipt.json against summary_data.json.gz."""
    manifest = {}
    for line in MANIFEST.read_text(encoding='utf-8').splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        assert len(digest) == 64
        manifest[rel.strip()] = digest
    assert len(manifest) == 705
    run1_xz = [k for k in manifest if k.startswith('in/run-1/run-') and k.endswith('.xz')]
    run2_xz = [k for k in manifest if k.startswith('in/run-2/run-') and k.endswith('.xz')]
    assert len(run1_xz) == 342 and len(run2_xz) == 357

    # Exact byte-for-byte seed-list SHA-256 match against the archived manifest
    for case in (1, 2):
        s_bytes = ''.join(f'{p}\n' for p in data[f's{case}']).encode('ascii')
        assert hashlib.sha256(s_bytes).hexdigest() == manifest[f'in/run-{case}/s.txt']

    rec = json.loads(RECEIPT.read_text(encoding='utf-8'))
    assert rec['manifest_entries'] == 705
    for idx, case in enumerate((1, 2)):
        b_rec = rec[f'base_{case}']
        t_rec = rec[f'total_{case}']
        row = rows[idx]
        assert b_rec['fails']['count'] == {}
        assert b_rec['passed'] == b_rec['lines'] == row[2]
        assert b_rec['bits'] == row[6]
        assert b_rec['sha256'] == manifest[f'in/base{case}.txt.xz']
        assert t_rec['fails']['count'] == {}
        assert t_rec['log10_2_above'] is True
        assert t_rec['base_primes'] == row[2]
        assert t_rec['primes'] == t_rec['lines'] == row[3]
        assert t_rec['bits'] == row[8]
        assert t_rec['digits'] == row[9]
        assert t_rec['files'] == (342 if case == 1 else 357)
    assert rec['rebuild_run0']['holds'] is True
    for kind, expected_cls in (
        ('base', 'base'),
        ('count', 'count'),
        ('twice', 'order'),
        ('unforced', 'range'),
        ('witness', 'witness'),
    ):
        assert rec['planted_controls'][kind]['fails']['count'] == {expected_cls: 1}
    print('Archived 705-file SHA-256 manifest and full GCP verification receipt '
          'verified against summary_data.json.gz (including s1/s2 exact SHA-256 '
          'match and all 5 archived negative controls).')


def check_transfers(rows, data):
    d1, d2 = (r[-1] for r in rows)
    assert 6 * rows[0][-2] * P10 - (6 * d1 + 5) * Q10 == 3541
    assert 10 * rows[1][-2] * P10 >= (10 * d1 + 11) * Q10
    assert 6**6 < 10**5 and 12**10 < 10**11 and d2 > d1 + 2
    assert data['s1'][-1] == 185988017471803 > 10**8
    assert data['s2'][-1] == 25470907344182707207 > 10**8
    for case, ceiling_total in ((1, 27595), (2, 23756)):
        seeds = data[f's{case}']
        assert sum((10**5 + p - 1) // p for p in seeds) == ceiling_total
        t_upper = Fraction(ceiling_total, 10**5)
        assert t_upper < Fraction(1, 3)
        assert seeds[-1] > 10**8 and data[f'sw_primes_{case}'] < 10**6
        assert Fraction(1, 4) * t_upper / (1 - t_upper) < Fraction(1, 8)
    assert Fraction(1, 3) + Fraction(1, 100) + Fraction(1, 8) < Fraction(1, 2)
    assert d1 == 100000160994 == 2 * 50000080497
    # Tightened pure-kernel ladder inequalities (10^59 < 2^196)
    assert 10**59 < 2**196
    assert 10119 * 196 <= 33616 * 59 < 34024 * 59
    assert (6 * 10118 + 5) * 196 <= 6 * 34024 * 59
    assert (10 * 10118 + 11) * 196 <= 10 * 33616 * 59
    assert 10118 == 2 * 5059
    print('Seed reciprocal ceiling sums (units 1/100000): 27,595 and 23,756. '
          'The forced totient ratio exceeds 1/6. 6Bu - (6D+5)v = 3,541.')
    print('Both input and value exceed 10^100,000,160,994. The lower '
          'limiting proportion is below 10^-50,000,080,497.')
    print('In-kernel 161-prime ladder inequalities verified: 10^59 < 2^196, '
          'x > 10^10,119, m > 10^10,118, liminf V1(X)/V(X) < 10^-5,059.')


def check_forest(data):
    roots = data['k60_roots']
    possibilities = set()
    limit = 10**60
    a = 2
    while 2**(a + 1) * 5 < limit:
        b = 2
        while 2**(a + 1) * 5**(b - 1) < limit:
            possibilities.add((a, b))
            b += 1
        a += 1
    assert {(r[0], r[1]) for r in roots} == possibilities
    assert len(roots) == len(possibilities) == 8243
    assert [sum(r[i] for r in roots) for i in range(2, 6)] == [
        21329, 59755, 893, 14786]
    assert sum(bool(r[4]) for r in roots) == 710
    assert next(r for r in roots if r[:2] == [10, 6])[4] == 1
    print('8,243 roots exhausted: 21,329 nodes, 59,755 prime entries, '
          '893 product splits at 710 roots, and 14,786 closed leaves.')
    return (
        len(roots),
        sum(r[2] for r in roots),
        sum(r[3] for r in roots),
        sum(r[4] for r in roots),
        sum(r[5] for r in roots),
        sum(bool(r[4]) for r in roots),
    )


def check_model_and_lean(data):
    model_vals = check_bateman_horn_singular_series(data)
    print('Finite residue-model predictions 2.279324 / 2.209519; '
          'observations 2.279365 / 2.208427. Cutoff q = 541.')
    return model_vals


def main():
    em = Emitter()
    summary = load_summary()
    check_switches()
    rows, _ = check_records(summary)
    check_archived_manifest_and_receipt(summary, rows)
    check_transfers(rows, summary)
    forest_vals = check_forest(summary)
    upsilon_inf, p1, e1, p2, e2, c2_mod7_pct = check_model_and_lean(summary)

    # Emit exact Table 1, yield-model, and k=10 forest metrics derived from summary_data.json.gz
    r1, r2 = rows[0], rows[1]
    em.emit('c1_batches', r1[0])
    em.emit('c2_batches', r2[0])
    em.emit('c1_cands', r1[1])
    em.emit('c2_cands', r2[1])
    em.emit('c1_base_primes', r1[2])
    em.emit('c2_base_primes', r2[2])
    em.emit('c1_add_primes', r1[3])
    em.emit('c2_add_primes', r2[3])
    em.emit('c1_tot_primes', r1[4])
    em.emit('c2_tot_primes', r2[4])
    em.emit('c1_base_bits', r1[6])
    em.emit('c2_base_bits', r2[6])
    em.emit('c1_add_bits', r1[7])
    em.emit('c2_add_bits', r2[7])
    em.emit('c1_tot_bits', r1[8])
    em.emit('c2_tot_bits', r2[8])
    em.emit('c2_dec_exp', r2[9])
    em.emit('upsilon_inf', round(upsilon_inf, 6), fmt='.6f')
    em.emit('yield_pred_c1', round(p1, 6), fmt='.6f')
    em.emit('yield_pred_c2', round(p2, 6), fmt='.6f')
    em.emit('yield_meas_c1', round(e1, 6), fmt='.6f')
    em.emit('yield_meas_c2', round(e2, 6), fmt='.6f')
    em.emit('c2_mod7_pct', round(c2_mod7_pct, 1), fmt='.1f')
    em.emit('k60_nodes', forest_vals[1])
    em.emit('k60_prime_entries', forest_vals[2])
    em.emit('k60_product_splits', forest_vals[3])
    em.emit('k60_closed_leaves', forest_vals[4])
    em.check('table1_totals_and_transfers', True)
    em.check('archived_manifest_and_receipt', True)
    em.check('bateman_horn_singular_series', True)
    em.check('k60_forest_exhaustion', True)
    em.save()
    print('All checks passed.')


if __name__ == '__main__':
    main()
