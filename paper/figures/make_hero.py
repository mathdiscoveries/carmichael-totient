#!/usr/bin/env python3
"""Generate the panoramic 3-panel hero graphic for Carmichael's Totient Conjecture.

Matches the ACS Central Science / hughes-article.cls 3-panel hero proportions (~3.8:1)
and Deep Navy (#1B4F72) + Warm Gold (#C98A14) editorial palette using exact paper data.
"""

import gzip
import json
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data" / "descent-60.jsonl.gz"
OUT = HERE / "hero_carmichael.png"

NAVY = "#1B4F72"
DARK_NAVY = "#102E44"
NAVY_BG = "#EEF4F9"
NAVY_SOFT = "#C9DCEB"
GOLD = "#C98A14"
GOLD_DARK = "#8A5A00"
GOLD_BG = "#FDF6E7"
SLATE = "#4A5568"
GRID = "#DCE3EA"


def load_forest_roots():
    """Load exact (a, b, used_product_split) for all 8,243 roots from descent-60.jsonl.gz."""
    roots = {}
    with gzip.open(DATA, "rt", encoding="utf-8") as fh:
        for line in fh:
            rec = json.loads(line)
            rt = rec.get("root")
            if rt is None:
                continue
            key = (int(rt[0]), int(rt[1]))
            used_prod = rec.get("kind") == "lemmaC" or rec.get("rule") in ("lemmaC", "product_split") or bool(rec.get("disjunction"))
            if key not in roots:
                roots[key] = used_prod
            elif used_prod:
                roots[key] = True
    return roots


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "axes.edgecolor": SLATE,
        "axes.linewidth": 0.85,
        "xtick.color": "#222222",
        "ytick.color": "#222222",
    })

    fig = plt.figure(figsize=(11.6, 2.77), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 3, width_ratios=[1.12, 1.38, 1.05], wspace=0.28,
                          left=0.012, right=0.988, top=0.86, bottom=0.19)

    # -------------------------------------------------------------------------
    # Panel (a): Blocked Switch & Two-Case Prime-Square Cascade
    # -------------------------------------------------------------------------
    ax0 = fig.add_subplot(gs[0, 0])
    ax0.set_xlim(0, 10)
    ax0.set_ylim(0, 10)
    ax0.axis("off")
    ax0.set_title("(a) Blocked Switch & Forced Cascade", fontsize=11.0,
                  fontweight="bold", color=NAVY, pad=9)

    # Top gold box: Blocked divisor switch
    b1 = FancyBboxPatch((0.25, 5.55), 9.5, 4.0,
                        boxstyle="round,pad=0.22,rounding_size=0.35",
                        facecolor=GOLD_BG, edgecolor=GOLD, linewidth=1.4)
    ax0.add_patch(b1)
    ax0.text(5.0, 8.65, r"Blocked Switch: $\varphi(36)=\varphi(42)=12$",
             ha="center", va="center", fontsize=9.6, fontweight="bold", color=GOLD_DARK)
    ax0.text(5.0, 7.30, r"$6\cdot 6 \;\longleftrightarrow\; 7\cdot 6$   (singleton $x$ forbids all switches)",
             ha="center", va="center", fontsize=8.4, color="#222222")
    ax0.text(5.0, 6.12, r"$A(\varphi(x))=1 \;\Longrightarrow\; 4\mid x \;\Longrightarrow\; 3^2,\,7^2,\,43^2\mid x$",
             ha="center", va="center", fontsize=8.7, fontweight="bold", color=DARK_NAVY)

    # Bottom navy box: Case I / Case II split
    b2 = FancyBboxPatch((0.25, 0.45), 9.5, 4.35,
                        boxstyle="round,pad=0.22,rounding_size=0.35",
                        facecolor=NAVY_BG, edgecolor=NAVY, linewidth=1.4)
    ax0.add_patch(b2)
    ax0.text(5.0, 4.00, r"Two-Case Cascade ($\nu_3(x)$ split)",
             ha="center", va="center", fontsize=9.4, fontweight="bold", color=NAVY)
    ax0.text(5.0, 2.75, r"Case I ($3^2\parallel x$):  $6k+1,\;12k+1 \;\to\; 7, 13, 79, \dots$",
             ha="center", va="center", fontsize=8.4, color="#1A202C")
    ax0.text(5.0, 1.55, r"Case II ($3^3\mid x$):  $6k+1,\;18k+1 \;\to\; 7, 19, 127, \dots$",
             ha="center", va="center", fontsize=8.4, color="#1A202C")

    # -------------------------------------------------------------------------
    # Panel (b): Counterexample Lower Bounds Ladder (Exponent D in x > 10^D)
    # -------------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 1])
    ax1.set_title(r"(b) Lower Bounds on Exponent $D$ ($x > 10^D$)", fontsize=11.0,
                  fontweight="bold", color=NAVY, pad=9)

    milestones = [
        ("Carmichael\n1922", 37, "#7B8C9E", False),
        ("Klee\n1947", 400, "#7B8C9E", False),
        ("Masai–Val.\n1982", 10_000, "#7B8C9E", False),
        ("Lean 4\nKernel", 10_119, NAVY, True),
        ("Schlafly–W.\n1994", 10_000_000, "#7B8C9E", False),
        ("Ford\n1998", 10_003_700_000, "#7B8C9E", False),
        ("Ext. Cert\n(Records)", 100_000_160_994, GOLD, True),
    ]
    xs = np.arange(len(milestones))
    vals = [m[1] for m in milestones]
    colors = [m[2] for m in milestones]

    bars = ax1.bar(xs, vals, width=0.60, color=colors, edgecolor="none", zorder=3)
    ax1.set_yscale("log")
    ax1.set_ylim(10, 8e12)
    ax1.set_yticks([1e2, 1e4, 1e6, 1e8, 1e10, 1e12])
    ax1.set_xticks(xs)
    ax1.set_xticklabels([m[0] for m in milestones], fontsize=7.6)
    ax1.set_ylabel(r"Exponent $D$ (log scale)", fontsize=8.8, color="#222222")
    ax1.grid(axis="y", linestyle=":", color=GRID, linewidth=0.8, zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Highlight bold labels on our two bars + key milestones
    labels_txt = [
        ("37", SLATE, False),
        ("400", SLATE, False),
        (r"$10^4$", SLATE, False),
        (r"$10{,}119$", NAVY, True),
        (r"$10^7$", SLATE, False),
        (r"$10^{10}$", SLATE, False),
        (r"$10^{11}$", GOLD_DARK, True),
    ]
    for i, (txt, col, bold) in enumerate(labels_txt):
        y_off = vals[i] * 2.1
        ax1.text(xs[i], y_off, txt, ha="center", va="bottom",
                 fontsize=8.0 if bold else 7.4,
                 fontweight="bold" if bold else "normal", color=col)

    # Clean annotation distinguishing Pure Lean Kernel vs Full Cert (zero text overlap)
    ax1.annotate("2 Lucas ladders\n(161 prime entries)",
                 xy=(3.0, 2.5e5), xytext=(1.35, 3.0e8),
                 fontsize=7.4, fontweight="bold", color=NAVY, ha="center",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0, connectionstyle="arc3,rad=-0.12"))
    ax1.annotate(r"$\approx 10\times$ Ford (1998)" + "\nRetired cert (records + spot check)",
                 xy=(5.65, 1.0e11), xytext=(3.45, 2.3e11),
                 fontsize=7.2, fontweight="bold", color=GOLD_DARK, ha="center",
                 arrowprops=dict(arrowstyle="->", color=GOLD_DARK, lw=1.0, connectionstyle="arc3,rad=-0.08"))

    # -------------------------------------------------------------------------
    # Panel (c): k = 10 Descent Forest Below m < 10^60 (Exact Data)
    # -------------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 2])
    ax2.set_title(r"(c) $k=10$ Forest ($m \geq 10^{60}$)", fontsize=11.0,
                  fontweight="bold", color=NAVY, pad=9)

    # Plot boundary triangle 2^(a+1) * 5^(b-1) < 10^60 with exact split-root overlay
    a_line = np.linspace(2, 198, 200)
    b_line = 1.0 + (60.0 - (a_line + 1.0) * np.log10(2.0)) / np.log10(5.0)
    mask = b_line >= 2.0
    ax2.fill_between(a_line[mask], 2.0, b_line[mask], color=NAVY_SOFT, alpha=0.85, zorder=1,
                     label="7,533 direct")
    ax2.plot(a_line[mask], b_line[mask], color=NAVY, linewidth=1.35, zorder=3)

    # Read exact 710 product-split roots from data/descent-60.jsonl.gz
    split_a, split_b = [], []
    if DATA.is_file():
        with gzip.open(DATA, "rt", encoding="utf-8") as fh:
            for line in fh:
                rec = json.loads(line)
                if rec.get("stats", {}).get("lemma_c", 0) > 0:
                    split_a.append(rec["a"])
                    split_b.append(rec["b"])
    if split_a:
        ax2.scatter(split_a, split_b, s=4.2, c=GOLD, marker="s", linewidths=0, zorder=2,
                    label=f"{len(split_a)} split")
        ax2.legend(loc="upper right", fontsize=7.0, frameon=True, facecolor="white",
                   edgecolor=GRID, handlelength=1.1, borderpad=0.35, labelspacing=0.25)

    ax2.set_xlim(0, 202)
    ax2.set_ylim(0, 90)
    ax2.set_xticks([0, 50, 100, 150, 195])
    ax2.set_yticks([0, 20, 40, 60, 80])
    ax2.tick_params(labelsize=7.8)
    ax2.set_xlabel(r"Exponent $a = \nu_2(x)$", fontsize=8.6, color="#222222")
    ax2.set_ylabel(r"Exponent $b = \nu_5(x)$", fontsize=8.6, color="#222222")
    ax2.grid(linestyle=":", color=GRID, linewidth=0.75, zorder=0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    ax2.text(106, 68, "8,243 closed roots\n1,327 trees, 3,154 primes\nPure Lean 4: $m \\geq 10^{60}$",
             fontsize=6.8, color=DARK_NAVY, ha="left", va="top",
             bbox=dict(boxstyle="round,pad=0.3", facecolor="white", edgecolor=NAVY, lw=0.8, alpha=0.95))

    fig.savefig(OUT, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"Saved {OUT} (split_roots_found={len(split_a)})")


if __name__ == "__main__":
    main()
