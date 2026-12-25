"""Live deterministic end-to-end spot-replay of ct_bound.py and ct_recheck.py
over the 2,000 certified seeds (25-seed run-0 slice for Cases I and II) plus
all five RR6 planted-fault negative controls."""

# Standard Library
import gzip
import hashlib
import json
import lzma
import math
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SUMMARY = HERE / 'data/summary_data.json.gz'
SUMMARY_HASH = 'eaef5435c4bb8edb7f86552897f7b80ca06571fa51ee5aaf1930d3e92aac9752'
MANIFEST = HERE / 'data/certificate-inputs.sha256'
RECEIPT = HERE / 'data/certificate-verification-receipt.json'
CT_BOUND = HERE / 'ct_bound.py'
CT_RECHECK = HERE / 'ct_recheck.py'


def derive_seed_base_lines(case, seeds, forms):
    """Derive exact 7-column ct_recheck.py base lines with Lucas witnesses."""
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
        k_prod = math.prod(k_factors) if k_factors else 1
        if case == 1 and c == 12:
            d_val, e_val = 9, 2 * k_prod
        else:
            d_val, e_val = 1, c * k_prod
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


def main(slice_n=25):
    raw = SUMMARY.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SUMMARY_HASH
    data = json.loads(gzip.decompress(raw))

    # Verify seed lists match the archived 705-file SHA-256 manifest byte-for-byte
    manifest = {}
    for line in MANIFEST.read_text(encoding='utf-8').splitlines():
        line = line.strip()
        if line:
            digest, rel = line.split(None, 1)
            manifest[rel.strip()] = digest
    assert len(manifest) == 705
    for case in (1, 2):
        s_bytes = ''.join(f'{p}\n' for p in data[f's{case}']).encode('ascii')
        assert hashlib.sha256(s_bytes).hexdigest() == manifest[f'in/run-{case}/s.txt']

    seed_base_lines = {
        1: derive_seed_base_lines(1, data['s1'], (6, 12)),
        2: derive_seed_base_lines(2, data['s2'], (6, 18)),
    }

    py = sys.executable
    with tempfile.TemporaryDirectory(prefix='ct_spot_replay_') as tmp:
        root = Path(tmp)
        for case in (1, 2):
            base_xz = root / f'base{case}.txt.xz'
            with lzma.open(base_xz, 'wb', preset=1) as fh:
                fh.write(''.join(seed_base_lines[case]).encode('ascii'))
            base_json = root / f'base-{case}.json'
            p_base = subprocess.run(
                [py, str(CT_RECHECK), 'base', '-i', str(root),
                 '-c', str(case), '-o', str(base_json)],
                capture_output=True, text=True, check=False,
            )
            assert p_base.returncode == 0, p_base.stdout + p_base.stderr
            b_data = json.loads(base_json.read_text())
            assert b_data['passed'] == b_data['lines'] == 1000
            assert b_data['fails']['count'] == {}

            run_dir = root / f'run-{case}'
            p_prod = subprocess.run(
                [py, str(CT_BOUND), '-c', str(case), '-b', str(base_xz),
                 '-o', str(run_dir), '-n', str(slice_n), '-r', '1',
                 '-T', '1000000000', '-w', '1'],
                capture_output=True, text=True, check=False,
            )
            assert p_prod.returncode in (0, 3), p_prod.stdout + p_prod.stderr

        spot_summary = []
        for case in (1, 2):
            run_dir = root / f'run-{case}'
            base_json = root / f'base-{case}.json'
            run_files = sorted(
                f'run-{case}/{p.name}' for p in run_dir.glob('run-*.xz')
            )
            assert len(run_files) == 2
            lines_json = root / f'lines-{case}.json'
            cmd_lines = [py, str(CT_RECHECK), 'lines', '-i', str(root),
                         '-o', str(lines_json), '-w', '1']
            for rf in run_files:
                cmd_lines.extend(['-f', rf])
            p_lines = subprocess.run(
                cmd_lines, capture_output=True, text=True, check=False,
            )
            assert p_lines.returncode == 0, p_lines.stdout + p_lines.stderr

            total_json = root / f'total-{case}.json'
            p_tot = subprocess.run(
                [py, str(CT_RECHECK), 'total', '-i', str(root),
                 '-c', str(case), '-e', str(base_json),
                 '-r', str(lines_json), '-o', str(total_json)],
                capture_output=True, text=True, check=False,
            )
            assert p_tot.returncode == 0, p_tot.stdout + p_tot.stderr
            t_data = json.loads(total_json.read_text())
            assert t_data['fails']['count'] == {}
            assert t_data['log10_2_above'] is True
            assert t_data['primes'] > 0 and t_data['digits'] > 0
            spot_summary.append((case, t_data['primes'], t_data['bits'], t_data['digits']))

        # Execute all 5 RR6 planted-fault negative controls live on Case 1
        base1_json = root / 'base-1.json'
        lines1_json = root / 'lines-1.json'
        plant_results = []
        for kind, expected_cls in (
            ('witness', 'witness'),
            ('twice', 'order'),
            ('unforced', 'range'),
            ('base', 'base'),
            ('count', 'count'),
        ):
            pdir = root / f'plant-{kind}'
            p_mk = subprocess.run(
                [py, str(CT_RECHECK), 'plant', '-i', str(root),
                 '-k', kind, '-o', str(pdir), '-n', '200'],
                capture_output=True, text=True, check=False,
            )
            assert p_mk.returncode == 0, p_mk.stdout + p_mk.stderr
            out_json = root / f'check-plant-{kind}.json'
            if kind == 'count':
                p_chk = subprocess.run(
                    [py, str(CT_RECHECK), 'total', '-i', str(root), '-c', '1',
                     '-e', str(base1_json), '-r', str(lines1_json),
                     '-n', str(pdir / 'run-1/counts.json'), '-o', str(out_json)],
                    capture_output=True, text=True, check=False,
                )
            else:
                p_chk = subprocess.run(
                    [py, str(CT_RECHECK), 'lines', '-i', str(pdir),
                     '-f', 'run-1/run-000-m6.xz', '-o', str(out_json), '-w', '1'],
                    capture_output=True, text=True, check=False,
                )
            assert p_chk.returncode == 1, f'plant {kind} unexpectedly passed'
            cdata = json.loads(out_json.read_text())
            assert cdata['fails']['count'] == {expected_cls: 1}, (kind, cdata['fails'])
            plant_results.append(f'{kind}->{expected_cls}')

    print('Manifest s1/s2 byte-for-byte SHA-256 check: 705-entry manifest matched.')
    print(
        f'Live ct_bound.py + ct_recheck.py spot-replay (n={slice_n} seeds, 1,000-seed '
        f'bases checked): Case 1 ({spot_summary[0][1]} primes, {spot_summary[0][2]} bits, '
        f'D={spot_summary[0][3]}), Case 2 ({spot_summary[1][1]} primes, '
        f'{spot_summary[1][2]} bits, D={spot_summary[1][3]}), 0 failures.'
    )
    print(f'Live negative controls (5/5 rejected): {", ".join(plant_results)}.')
    print('All spot-replay and negative-control checks passed.')


if __name__ == '__main__':
    main()
