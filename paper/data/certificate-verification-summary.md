# Historical Verification Records for the Retired External Certificate

This document summarizes the surviving historical verification records for the retired $1{,}965{,}316{,}556$-entry external Lucas primality certificate underlying Theorem 3 ($x > 10^{100{,}000{,}160{,}994}$) and Corollary 4 ($m > 10^{100{,}000{,}160{,}994}$, $\liminf_{X\to\infty} V_1(X)/V(X) < 10^{-50{,}000{,}080{,}497}$). Both hundred-billion-digit bounds are conditional on the reported historical full-certificate verification below; a fresh end-to-end replay of all 699 batch files is not possible from this package alone.

## Archive Status (Candid Disclosure)

The raw multi-gigabyte storage volume holding the $699$ compressed `.xz` batch files and both complete Schlafly--Wagon-scale base files (`base1.txt.xz`, `155,792` entries; `base2.txt.xz`, `117,842` entries, i.e., `154,792` and `116,842` base entries beyond the two `1,000`-seed prefixes) was retired after the historical November 2026 verification run. This companion archive therefore preserves verification records for that retired certificate rather than the raw certificate files themselves:

1. **`ct_bound.py`** — the deterministic run-batch producer. Note that `ct_bound.py produce` takes a pre-built base file (`base1.txt.xz` or `base2.txt.xz`) as a required input, selects its smallest 1,000 seeds, credits the full base bit sum, and excludes every base member from new runs; `ct_bound.py` does **not** include a base constructor for the retired full bases.
2. **`ct_recheck.py`** — the separate certificate checker implementation (sharing no implementation code with `ct_bound.py`). It checks base files, run-line batches, and totals on immutable inputs; it does not read or compare the 705-entry SHA-256 manifest itself.
3. **`data/certificate-inputs.sha256`** — the 705-entry SHA-256 manifest from the retired volume covering `base1.txt.xz`, `base2.txt.xz`, `run-{1,2}/counts.json`, `run-{1,2}/s.txt`, and all 699 compressed run files (`342` in Case I, `357` in Case II).
4. **`data/certificate-verification-receipt.json`** — historical summary JSON captured from the November 2026 run (`base-1`, `base-2`, `total-1`, `total-2`, `rebuild_run0`, and 5 planted-fault negative controls). Note that this JSON stores aggregate totals rather than 699 individual per-batch verification transcripts, and its `disk_manifest_sha256` fields record digests of manifest files on the retired volume rather than the byte SHA-256 of `data/certificate-inputs.sha256`.
5. **`recompute.py` (`recompute.out`) and `verify_spot_replay.py` (`verify_spot_replay.out`)** — **summary and pipeline spot checks only** (not a fresh replay of the retired full bases or 699 batch files). `recompute.py` re-derives all 2,000 seed Lucas witnesses from `data/summary_data.json.gz`, matches both seed lists byte-for-byte against `data/certificate-inputs.sha256`, and reconciles `data/certificate-verification-receipt.json` with Table 1. `verify_spot_replay.py` exercises `ct_bound.py` and `ct_recheck.py` end-to-end on the 25-seed subsets (using the 1,000-seed prefixes as stand-in exclusion sets, which differ from the full retired bases) plus all 5 planted-fault negative controls.

## Historical Full-Certificate Verification Run Record (2026-11-21, GCP `c2d-highcpu-32`)

The following summary records the historical verification reported when the retired certificate volume was mounted read-only on a 32-vCPU `c2d-highcpu-32` instance (`us-central1-b`):

| Check | Historical Scope | Reported Result |
|---|---|---|
| Separate input manifest check (`sha256sum -c`) | 705 files (`2` bases + `699` `.xz` batch files + `4` metadata files) | 705 / 705 SHA-256 matches (42 s) |
| Base verification (`ct_recheck.py base`) | Case I: `155,792` primes (`37,637,307` bits); Case II: `117,842` primes (`37,045,809` bits) | `273,634 / 273,634` passed, `0` failures (9.1 s / 9.4 s) |
| Run-line verification (`ct_recheck.py lines`) | Case I: `342` files, `1,120,013,445` lines; Case II: `357` files, `845,029,477` lines | `1,965,042,922 / 1,965,042,922` passed, `0` failures (wave 1: 2 min; wave 2 on 32 workers: 64.0 min) |
| Exact total & bit-to-decimal conversion (`ct_recheck.py total`) | $10^{1{,}936{,}274} < 2^{6{,}432{,}163}$ checked in exact integers | Case I: `332,193,344,302` bits $\Rightarrow D_{\mathrm{I}} = 100{,}000{,}160{,}994$; Case II: `332,193,676,061` bits $\Rightarrow D_{\mathrm{II}} = 100{,}000{,}260{,}864$; `0` failures |
| Deterministic run-0 regeneration (`ct_bound.py` on retired full bases) | Rebuilt `run-000-m6.xz`, `run-000-m12.xz` (Case I) and `run-000-m6.xz`, `run-000-m18.xz` (Case II) plus `s.txt` | 4 / 4 files and 4,000 / 4,000 chunks matched `certificate-inputs.sha256` byte-for-byte (`26 s` / `31 s`) |
| Planted-fault negative controls (`ct_recheck.py plant`) | 5 corrupted inputs: `witness`, `twice`, `unforced`, `base`, `count` | 5 / 5 rejected with exact failure classes (`witness`, `order`, `range`, `base`, `count`) |

## Key Manifest Digests

- `in/base1.txt.xz` (retired): `ee28502141da3af0abffa5c2ef04137ac392d17234bbff4b012dfe78579e2dc0`
- `in/base2.txt.xz` (retired): `dc73963ccbf57ad84e3570a59281a701d36cd92a7bcfec642f2e4b4e0c810e8b`
- `in/run-1/s.txt`: `b466eb2d75dafa9ceff95c1f95ca41f76e58340731f29f4d9fb44944306aa5dc` (matched live from `data/summary_data.json.gz`)
- `in/run-2/s.txt`: `ca4cb143e46f1e6f9e980557b9e2e5b10d59a4f9863729e2a0b39fa904d58ff1` (matched live from `data/summary_data.json.gz`)
- `in/run-1/run-000-m6.xz` (historical run-0 rebuild): `a0689ad2a1223572331873b6058c0e257c37595715066b1bff85f5e8b0045f8c`
- `in/run-1/run-000-m12.xz` (historical run-0 rebuild): `13eb616234287dd2f72c6652fae6979c9b9ac55b9f3b9dd6e58e1156f2eca952`
- `in/run-2/run-000-m6.xz` (historical run-0 rebuild): `19167713ec14d386aa182ab3afdb235ca6f505ab7faccd8ebc3b1ea5f1f057bf`
- `in/run-2/run-000-m18.xz` (historical run-0 rebuild): `1ef5a08cfe5a7dd641c403d54b1a2a21810d5b3164bcd87beefca7e79f0e2880`

An independent fresh full-certificate verification cannot be executed from this package alone: it would require separately reconstructing or restoring both full base files (`155,792` and `117,842` primes) and running batch production and `ct_recheck.py` over all 350 batches.
