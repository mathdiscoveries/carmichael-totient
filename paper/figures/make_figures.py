"""Draw the branch diagram and the observed descent forest from recorded integers."""

# Standard Library
import gzip
import json
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgba
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data/summary_data.json.gz'
INK = '#192d39'
TEAL = '#126962'
CLAY = '#934022'
PALE = '#d3e7e2'
GRAY = '#596b72'
RULE = '#adbdbe'
plt.rcParams.update({
    'font.family': 'DejaVu Sans', 'font.size': 8.6, 'text.color': INK,
    'axes.labelcolor': INK, 'xtick.color': GRAY, 'ytick.color': GRAY,
    'axes.edgecolor': RULE, 'mathtext.fontset': 'dejavusans',
    'pdf.fonttype': 42, 'savefig.facecolor': 'white',
})


def export(fig, name):
    for fmt in ('pdf', 'png'):
        fig.savefig(HERE / f'{name}.{fmt}', dpi=320,
                    metadata={'CreationDate': None} if fmt == 'pdf' else None)
    plt.close(fig)


def branches(data):
    fig, ax = plt.subplots(figsize=(6.15, 3.39))
    fig.subplots_adjust(left=.025, right=.975, bottom=.019, top=.998)
    ax.set(xlim=(0, 1), ylim=(0, 1))
    ax.axis('off')

    def label(x, y, value, **kw):
        ax.text(x, y, value, ha='center', va='center', **kw)

    label(.5, .944, r'$\varphi(36)=\varphi(42)=12$', fontsize=15.4)
    label(.5, .845, 'A singleton preimage must block both directions of a switch.',
          fontsize=8.8)
    label(.5, .743, r'$4\mid x\quad\Longrightarrow\quad 3^2,\,7^2,\,43^2\mid x$',
          fontsize=12.3)
    ax.plot([.5, .5], [.699, .653], color=GRAY, lw=.95)
    ax.plot([.23, .77], [.653, .653], color=GRAY, lw=.95)
    for x, color, condition, forms, kernel, case in (
            (.23, TEAL, r'$3^2\parallel x$', r'$6k+1,\quad12k+1$', 10240, 1),
            (.77, CLAY, r'$3^3\mid x$', r'$6k+1,\quad18k+1$', 10117, 2)):
        ax.plot([x, x], [.653, .608], color=color, lw=1.3)
        label(x, .55, condition, color=color, fontsize=14)
        label(x, .45, forms, color=color, fontsize=11)
        label(x, .356, 'prime values force their squares', fontsize=8.1)
        bits = data[f'base_bits_{case}'] + data[f'sw_bits_{case}'] + sum(
            r[3] for r in data[f'runs_case{case}'])
        decimal = bits * 1936274 // 6432163
        label(x, .219, f'{kernel:,}', fontsize=11.6, weight='bold', color=color)
        label(x, .112, f'{decimal:,}', fontsize=11.6, weight='bold', color=color)
    ax.plot([.02, .98], [.30, .30], color=RULE, lw=.7)
    label(.5, .219, 'kernel', fontsize=8.0)
    label(.5, .112, 'full record', fontsize=8.0)
    label(.5, .022, 'Lower bounds for the exponent in $x>10^D$', fontsize=8.2)
    export(fig, 'discovery_architecture')


def forest(data):
    roots = data['k60_roots']
    # One image pixel on the matrix = one integer valuation pair. No smoothing.
    pixels = np.zeros((86, 196, 4))
    for a, b, _, _, splits, *_ in roots:
        pixels[b, a] = to_rgba(CLAY if splits else PALE)
    fig = plt.figure(figsize=(6.15, 2.85))
    ax = fig.add_axes([.085, .20, .62, .746])
    ax.imshow(pixels, origin='lower', interpolation='none', aspect='auto',
              extent=(-.5, 195.5, -.5, 85.5), rasterized=True)
    av = np.array([2, 195])
    bv = 1 + (60 * math.log(10) - (av + 1) * math.log(2)) / math.log(5)
    ax.plot(av, bv, color=TEAL, lw=.8)
    ax.set(xlim=(0, 198), ylim=(0, 88), xticks=(0, 40, 80, 120, 160, 195),
           yticks=(0, 20, 40, 60, 80), xlabel=r'Exponent of $2$ in $x$  ($a$)',
           ylabel=r'Exponent of $5$  ($b$)')
    ax.tick_params(length=2, width=.6, labelsize=7.7)
    ax.spines[['top', 'right']].set_visible(False)
    ax.plot(10, 6, 'o', markerfacecolor='none', markeredgecolor=INK,
            markersize=5.5, markeredgewidth=1.0)
    ax.annotate('$(10,6)$', xy=(10, 6), xytext=(39, 16), fontsize=8,
                bbox={'facecolor': 'white', 'edgecolor': 'none', 'pad': 1.5},
                arrowprops={'arrowstyle': '-', 'shrinkB': 3, 'color': INK,
                            'lw': .7})
    counts = [sum(not r[4] for r in roots), sum(bool(r[4]) for r in roots)]
    for y, color, count, line in (
            (.69, PALE, counts[0], 'no product split'),
            (.40, CLAY, counts[1], 'used a product split')):
        fig.add_artist(Rectangle((.75, y-.009), .025, .031,
                                 transform=fig.transFigure, linewidth=0,
                                 facecolor=color))
        fig.text(.795, y+.004, f'{count:,} roots', color=INK, fontsize=9.2,
                 va='center', weight='bold')
        fig.text(.795, y-.058, line, fontsize=8, va='top', linespacing=1.22)
    fig.add_artist(Line2D([.747, .78], [.153, .153], lw=1.1, color=TEAL,
                          transform=fig.transFigure))
    fig.text(.795, .155, r'$\varphi(2^a5^b)=10^{60}$', fontsize=8.1, va='center')
    export(fig, 'descent_forest')


if __name__ == '__main__':
    with gzip.open(DATA, 'rt') as infile:
        summary = json.load(infile)
    branches(summary)
    forest(summary)
    print('Branch endpoints reproduced from the recorded base and batch bit sums.')
    roots = summary['k60_roots']
    print(f'{len(roots):,} individual root cells drawn. '
          f'{sum(bool(r[4]) for r in roots):,} used a product split.')
