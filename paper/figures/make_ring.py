"""Figure 3: the ring of blocks R_5.

Four hubs u_0 .. u_3 joined by H = K_4 (dashed), four blocks B_0 .. B_3,
each a copy of K_6 minus the edge pq, and the hub pairs (thick): at each
hub, the cut edge from the previous block paired with the cut edge to the
next.  The sizes printed in the receipt come from pmhgraphs.ring.
Run: python3 figures/make_ring.py   (writes ring.png and ring.out)
"""
# Standard Library
import math

# First Party
from figstyle import GOLD, INK, LIGHT, MUTED, NAVY, TINT, receipt

# Third Party
import matplotlib.pyplot as plt
from matplotlib.patches import Ellipse

# First Party
from pmhgraphs import degrees, ring


def main():
    edges, hubs, h, blocks, (k, b) = ring(5)
    fig, ax = plt.subplots(figsize=(3.35, 3.0))
    hub = {i: (0.75 * math.cos(math.pi / 4 + i * math.pi / 2),
               0.75 * math.sin(math.pi / 4 + i * math.pi / 2))
           for i in range(k)}
    for u, v in h:
        ax.plot(*zip(hub[u], hub[v]), color=MUTED, lw=1.0, ls=(0, (3, 2)),
                zorder=1)
    for i in range(k):
        ang = math.pi / 4 + (i + 0.5) * math.pi / 2
        ux, uy = math.cos(ang), math.sin(ang)
        dx, dy = -uy, ux
        cx, cy = 2.05 * ux, 2.05 * uy
        ax.add_patch(Ellipse((cx, cy), 1.5, 1.0,
                             angle=math.degrees(ang) + 90, fc=TINT, ec=LIGHT,
                             lw=1.2, zorder=1))
        ax.text(2.25 * ux, 2.25 * uy + 0.1, r'$B_%d$' % i, ha='center',
                va='center', fontsize=9, color=NAVY)
        ax.text(2.25 * ux, 2.25 * uy - 0.14, r'$K_6 - pq$', ha='center',
                va='center', fontsize=8, color=MUTED)
        p = (1.72 * ux - 0.45 * dx, 1.72 * uy - 0.45 * dy)
        q = (1.72 * ux + 0.45 * dx, 1.72 * uy + 0.45 * dy)
        ax.plot(*zip(hub[i], p), color=GOLD, lw=3.2, zorder=2,
                solid_capstyle='round')
        ax.plot(*zip(q, hub[(i + 1) % k]), color=GOLD, lw=3.2, zorder=2,
                solid_capstyle='round')
        for pt, name in ((p, 'p'), (q, 'q')):
            ax.scatter(*pt, s=28, color='white', edgecolor=INK, lw=0.8,
                       zorder=3)
            ax.text(pt[0] + 0.2 * ux, pt[1] + 0.2 * uy, name, fontsize=8,
                    ha='center', va='center', color=INK)
    for i, (x, y) in hub.items():
        ax.scatter([x], [y], s=190, color='white', edgecolor=INK, lw=0.9,
                   zorder=3)
        ax.text(x, y, r'$u_%d$' % i, ha='center', va='center', fontsize=8,
                zorder=4)
    ax.text(0, 0, r'$H=K_4$', ha='center', va='center', fontsize=8,
            color=MUTED, zorder=4,
            bbox=dict(fc='white', ec='none', pad=1.0))
    ax.set_xlim(-3.0, 3.0)
    ax.set_ylim(-3.0, 3.0)
    ax.set_aspect('equal')
    ax.axis('off')
    fig.subplots_adjust(left=0, right=1, top=1, bottom=0)
    fig.savefig(__file__.replace('make_ring.py', 'ring.png'), dpi=300)
    receipt('ring', ['ring.png: R_5 with %d hubs, blocks of %d vertices, '
                     '%d vertices and %d edges in all, every degree %s'
                     % (k, b, len(degrees(edges)), len(edges),
                        sorted(set(degrees(edges).values())))])


if __name__ == '__main__':
    main()
