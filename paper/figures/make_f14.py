"""Figure 2: F_14 with the crossed matching M, and the middle of F_n.

Draws F(4, 4) from pmhgraphs.family, every pair of the matching
pmhgraphs.matching(4, 4) as a thick stroke (the crossed middle pairs
P1 .. P4 in four colours), and in panel (b) the middle vertices with the
two choices of outer edges used in the proof of Lemma 3.3.
Run: python3 figures/make_f14.py   (writes f14.png and f14.out)
"""
# First Party
from figstyle import (F14_POS, GOLD, INK, LIGHT, MUTED, NAVY, PAIRS, PANEL,
                      TINT, draw_pair_stroke, receipt)

# Third Party
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

# First Party
from pmhgraphs import CROSSED, family, matching

NAMES = ['P1', 'P2', 'P3', 'P4']


def panel_graph(ax):
    edges = family(4, 4)
    pos = F14_POS
    for x0, w in ((-0.25, 2.55), (3.7, 2.55)):
        ax.add_patch(FancyBboxPatch((x0, -1.7), w, 3.4,
                                    boxstyle='round,pad=0.02,rounding_size=0.15',
                                    fc=TINT, ec='none', zorder=0))
    for u, v in edges:
        ax.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]],
                color='#9AA5B1', lw=0.8, zorder=1)
    pale = [LIGHT, '#C9A86A', '#A9C9B4', '#B9A5CF', '#D9A0A0']
    count = {'left': 0, 'right': 0}
    for pair in matching(4, 4):
        if tuple(pair) in CROSSED:
            color = PAIRS[CROSSED.index(tuple(pair))]
        else:
            side = 'left' if min(pair[0]) < 6 else 'right'
            color = pale[count[side] % len(pale)]
            count[side] += 1
        draw_pair_stroke(ax, pos, pair, color)
    for v, (x, y) in pos.items():
        ax.scatter([x], [y], s=150, color='white', edgecolor=INK, lw=0.9,
                   zorder=3)
        ax.text(x, y, str(v), ha='center', va='center', fontsize=8,
                zorder=4)
    ax.text(1.0, -2.0, 'left side L', ha='center', fontsize=8, color=MUTED)
    ax.text(5.0, -2.0, 'right side R', ha='center', fontsize=8, color=MUTED)
    ax.text(3.0, -2.0, 'middle', ha='center', fontsize=8, color=MUTED)
    ax.set_title(r'(a)  $F_{14}$ and the crossed matching $M$', fontsize=9,
                 loc='left')
    ax.set_xlim(-0.4, 6.4)
    ax.set_ylim(-2.25, 1.75)
    ax.set_aspect('equal')
    ax.axis('off')


def panel_middle(ax):
    pos = {4: (0, 1), 5: (0, -1), 6: (1.2, 0.6), 7: (1.2, -0.6),
           8: (2.4, 1), 9: (2.4, -1)}
    for k, pair in enumerate(CROSSED):
        draw_pair_stroke(ax, pos, pair, PAIRS[k], lw=3.6)
    for v, (x, y) in pos.items():
        ax.scatter([x], [y], s=150, color='white', edgecolor=INK, lw=0.9,
                   zorder=3)
        ax.text(x, y, str(v), ha='center', va='center', fontsize=8,
                zorder=4)
    labels = {0: (0.45, 1.05), 1: (0.45, -1.12), 2: (1.95, 1.05),
              3: (1.95, -1.12)}
    tags = ['P1: 4-6-9', 'P2: 5-6-8', 'P3: 4-7-8', 'P4: 5-7-9']
    for k in range(4):
        ax.text(3.0, 0.9 - 0.55 * k, tags[k], color=PAIRS[k], fontsize=8,
                va='center', fontweight='bold')
    ax.add_patch(FancyBboxPatch((-0.35, -2.2), 5.0, 0.8,
                                boxstyle='round,pad=0.02,rounding_size=0.08',
                                fc=PANEL, ec='none'))
    ax.text(2.15, -1.8, 'either choice of outer edges\nleaves a chain with both ends on one side',
            ha='center', va='center', fontsize=8, color=INK)
    ax.set_title('(b)  the four crossed middle pairs', fontsize=9,
                 loc='left')
    ax.set_xlim(-0.45, 4.75)
    ax.set_ylim(-2.3, 1.5)
    ax.set_aspect('equal')
    ax.axis('off')


def main():
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 2.45),
                             gridspec_kw={'width_ratios': [1.55, 1.15]})
    panel_graph(axes[0])
    panel_middle(axes[1])
    fig.subplots_adjust(left=0.01, right=0.99, top=0.9, bottom=0.02,
                        wspace=0.05)
    out = __file__.replace('make_f14.py', 'f14.png')
    fig.savefig(out, dpi=300)
    edges = family(4, 4)
    receipt('f14', ['f14.png: F(4, 4) with %d vertices and %d edges; '
                    '%d pairs drawn' % (len({x for e in edges for x in e}),
                                        len(edges), len(matching(4, 4)))])


if __name__ == '__main__':
    main()
