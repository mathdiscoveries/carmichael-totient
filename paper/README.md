# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/ct_bound.py` | Deterministic forced-prime certificate producer past Schlafly and Wagon's sets, by Ford's runs, each with its Lucas primality certificate, and the lower bound on a counterexample x that they give. | Sections 4, 7 | not run for this page; used by `verify_spot_replay.py` |
| `paper/ct_recheck.py` | Independent full rechecker for Carmichael forced-prime certificates: verifies every base certificate and every run line from scratch with code independent of the producer (ct_bound.py). | Sections 4, 7 | not run for this page; used by `verify_spot_replay.py` |
| `paper/data/descent_check.py` | See the comment at its top; it also names files that are not here | not named in the text | not run for this page; used by `verify_forest.py` |
| `paper/figures/make_figures.py` | Draw the branch diagram and the observed descent forest from recorded integers. | not named in the text | 4 s |
| `paper/figures/make_hero.py` | Generate the panoramic 3-panel hero graphic for Carmichael's Totient Conjecture. | not named in the text | 3 s |
| `paper/recompute.py` | Check the manuscript's literal example, aggregate arithmetic, transfers, and archived certificate manifest/receipt consistency. | Sections 4, 7 | not run for this page |
| `paper/verify_forest.py` | Verify the complete, pinned K=60 forest plus the negative regression. | Sections 4, 7 | not run for this page |
| `paper/verify_spot_replay.py` | Live deterministic end-to-end spot-replay of ct_bound.py and ct_recheck.py over the 2,000 certified seeds (25-seed run-0 slice for Cases I and II) plus all five RR6 planted-fault negative controls. | Sections 4, 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Thm. 3: Certified bound x > 10^100,000,160,994 | in Lean, from a hypothesis that the program checks | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run, `paper/verify_spot_replay.py`, not run for this page; `verify_spot_replay.out` is what it printed in an earlier run |
| Cor. 4: m > 10^100,000,160,994 and liminf V_1(X)/V(X) < 10^-50,000,080,497 | in Lean, from a hypothesis that the program checks | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run, `paper/verify_spot_replay.py`, not run for this page; `verify_spot_replay.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `recompute.out`, `verify_forest.out`, `verify_spot_replay.out`.
They need Python 3 and gmpy2, matplotlib, numpy, ouropen_emit.

## Copies with changes

Read by `recompute.py`:

- `data/certificate-verification-receipt.json`: the original.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- Every program here ran and gave the recorded numbers again.
- The list of 1,965,316,556 primes behind the bound x > 10^100,000,160,994 (Theorem 3) no longer exists. So that bound rests on the recorded checksums, summaries and spot checks, and on programs that made the list; it cannot be checked in full from these files.

These files belong to the edition 2026-12-12-v10 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`.
