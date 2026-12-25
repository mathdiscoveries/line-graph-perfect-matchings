"""Page-1 hero banner: four panels drawn at print size (6.10 x 1.55 in).

(1) F_14 with a complete matching M of crossed form, which lies in no
Hamiltonian cycle of L(F_14); (2) the four middle pairs of M alone, which
do lie in one (the witness WITNESS is checked before drawing); (3) the
ring of blocks R_5; (4) which degrees r the two families cover.  Every
label is at least 8 pt at the size the banner is printed.
Run: python3 figures/make_hero_graphic.py
"""
# Standard Library
import math

# First Party
from figstyle import (F14_POS, GOLD, INK, LIGHT, MUTED, NAVY, PAIRS, PANEL,
                      TINT, draw_pair_stroke, receipt)

# Third Party
import matplotlib.pyplot as plt
from matplotlib.patches import Ellipse, FancyBboxPatch

# First Party
from pmhgraphs import CROSSED, extends, family, matching

WIDTH, HEIGHT = 6.10, 1.55

# A Hamiltonian cycle of L(F_14), as a cyclic order of the 28 edges, in
# which each of the four crossed middle pairs is consecutive: the middle
# pairs alone do not obstruct; the whole matching M does.
WITNESS = ('4-6 6-9 9-13 12-13 11-12 11-13 10-13 10-11 8-11 8-10 10-12 '
           '9-12 7-9 5-7 3-5 2-3 2-5 5-6 6-8 7-8 4-7 1-4 1-3 0-3 0-2 1-2 '
           '0-1 0-4')


def check_claims():
    """The two statements the banner makes about F_14."""
    g = family(4, 4)
    assert extends(g, matching(4, 4, CROSSED)) is None
    cyc = [tuple(sorted(map(int, s.split('-')))) for s in WITNESS.split()]
    m = len(cyc)
    assert sorted(cyc) == sorted(g)
    assert all(set(cyc[i]) & set(cyc[(i + 1) % m]) for i in range(m))
    pos = {e: i for i, e in enumerate(cyc)}
    for a, b in CROSSED:
        assert (pos[tuple(sorted(a))] - pos[tuple(sorted(b))]) % m in (1,
                                                                    m - 1)


def panel_f14(ax):
    pos = F14_POS
    for u, v in family(4, 4):
        ax.plot(*zip(pos[u], pos[v]), color='#B8C2CC', lw=0.6, zorder=1)
    for pair in matching(4, 4):
        if tuple(pair) in CROSSED:
            draw_pair_stroke(ax, pos, pair,
                             PAIRS[CROSSED.index(tuple(pair))], lw=2.6)
        else:
            draw_pair_stroke(ax, pos, pair, LIGHT, lw=1.8, alpha=0.7)
    for x, y in pos.values():
        ax.scatter([x], [y], s=12, color='white', edgecolor=INK, lw=0.6,
                   zorder=3)
    ax.set_xlim(-0.3, 6.3)
    ax.set_ylim(-1.55, 1.55)
    ax.axis('off')


def panel_middle(ax):
    pos = {4: (0, 1), 5: (0, -1), 6: (1.1, 0.55), 7: (1.1, -0.55),
           8: (2.2, 1), 9: (2.2, -1)}
    for k, pair in enumerate(CROSSED):
        draw_pair_stroke(ax, pos, pair, PAIRS[k], lw=2.6)
    for v, (x, y) in pos.items():
        ax.scatter([x], [y], s=95, color='white', edgecolor=INK, lw=0.7,
                   zorder=3)
        ax.text(x, y, str(v), ha='center', va='center', fontsize=8,
                zorder=4)
    ax.text(-0.55, 0, 'L', ha='center', va='center', fontsize=9,
            color=MUTED, fontweight='bold')
    ax.text(2.75, 0, 'R', ha='center', va='center', fontsize=9,
            color=MUTED, fontweight='bold')
    ax.set_xlim(-0.8, 3.0)
    ax.set_ylim(-1.3, 1.3)
    ax.axis('off')


def panel_ring(ax):
    hub = {i: (0.55 * math.cos(math.pi / 4 + i * math.pi / 2),
               0.55 * math.sin(math.pi / 4 + i * math.pi / 2))
           for i in range(4)}
    for i in range(4):
        for j in range(i + 1, 4):
            ax.plot(*zip(hub[i], hub[j]), color=MUTED, lw=0.7,
                    ls=(0, (2, 1.5)))
    for i in range(4):
        ang = math.pi / 4 + (i + 0.5) * math.pi / 2
        ux, uy = math.cos(ang), math.sin(ang)
        dx, dy = -uy, ux
        ax.add_patch(Ellipse((1.35 * ux, 1.35 * uy), 0.95, 0.6,
                             angle=math.degrees(ang) + 90, fc=TINT, ec=LIGHT,
                             lw=0.9))
        p = (1.12 * ux - 0.3 * dx, 1.12 * uy - 0.3 * dy)
        q = (1.12 * ux + 0.3 * dx, 1.12 * uy + 0.3 * dy)
        ax.plot(*zip(hub[i], p), color=GOLD, lw=2.2)
        ax.plot(*zip(q, hub[(i + 1) % 4]), color=GOLD, lw=2.2)
    for x, y in hub.values():
        ax.scatter([x], [y], s=26, color='white', edgecolor=INK, lw=0.7,
                   zorder=3)
    ax.set_xlim(-1.9, 1.9)
    ax.set_ylim(-1.85, 1.85)
    ax.set_aspect('equal')
    ax.axis('off')


def panel_map(ax):
    rows = [(4, 'answered', NAVY), (5, 'answered', NAVY),
            (6, 'answered', NAVY), (7, 'answered', NAVY),
            (8, 'uncovered', PANEL), (9, 'answered', NAVY),
            (10, 'answered', NAVY), (11, 'answered', NAVY),
            (12, 'uncovered', PANEL)]
    for k, (r, state, color) in enumerate(rows):
        x = k * 0.345
        ax.add_patch(FancyBboxPatch((x, 0.15), 0.32, 0.42,
                                    boxstyle='round,pad=0,rounding_size=0.04',
                                    fc=color, ec='none'))
        ax.text(x + 0.16, 0.36, str(r), ha='center', va='center',
                fontsize=8, color='white' if state == 'answered' else MUTED)
    ax.text(1.54, -0.12, r'$r=4$: $F_n$;  others: $R_r$', fontsize=8,
            color=INK, ha='center')
    ax.set_xlim(-0.03, 3.11)
    ax.set_ylim(-0.3, 0.75)
    ax.axis('off')


PANELS = [
    (0.0, 0.31, r'$F_{14}$, crossed matching $M$',
     r'all of $M$: in no Hamiltonian cycle', panel_f14),
    (0.315, 0.21, 'Middle pairs of $M$', 'these alone extend',
     panel_middle),
    (0.53, 0.205, r'Ring $R_5$', 'one stretch per block', panel_ring),
    (0.74, 0.26, 'Degrees covered', 'grey: not covered here', panel_map),
]


def check_text(fig):
    """Fail if a panel's head or foot runs past its box or below 8 pt."""
    fig.canvas.draw()
    width = fig.bbox.width
    texts = fig.texts
    for k, (x, w, _, _, _) in enumerate(PANELS):
        for t in texts[2 * k:2 * k + 2]:
            box = t.get_window_extent()
            assert t.get_fontsize() >= 8
            assert (x + 0.003) * width <= box.x0, t.get_text()
            assert box.x1 <= (x + w - 0.003) * width, t.get_text()


def main():
    check_claims()
    fig = plt.figure(figsize=(WIDTH, HEIGHT))
    for x, w, head, foot, draw in PANELS:
        fig.patches.append(FancyBboxPatch(
            (x + 0.003, 0.01), w - 0.006, 0.98, transform=fig.transFigure,
            boxstyle='round,pad=0,rounding_size=0.012', fc='#F7F9FB',
            ec='#D5DEE6', lw=0.6, figure=fig, zorder=-5))
        fig.text(x + 0.012, 0.95, head, fontsize=8.5, fontweight='bold',
                 color=NAVY, va='top')
        fig.text(x + w / 2, 0.045, foot, fontsize=8, color=MUTED,
                 ha='center', va='bottom')
        ax = fig.add_axes([x + 0.01, 0.17, w - 0.02, 0.62])
        ax.patch.set_alpha(0)
        draw(ax)
    check_text(fig)
    fig.savefig(__file__.replace('make_hero_graphic.py', 'hero_graphic.png'),
                dpi=300)
    receipt('hero_graphic', ['hero_graphic.png: %.2f x %.2f in at 300 dpi, '
                             '%d panels' % (WIDTH, HEIGHT, len(PANELS))])


if __name__ == '__main__':
    main()
