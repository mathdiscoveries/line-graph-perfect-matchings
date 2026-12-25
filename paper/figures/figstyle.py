"""Shared style and drawing helpers for this draft's figures."""
# Standard Library
import sys
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

NAVY, DARK, GOLD, INK, MUTED = '#1B4F72', '#163A54', '#D49B1A', '#1A1A1A', '#4A5568'
TINT, PANEL, RULE, GREEN = '#EDF3F7', '#F2F4F6', '#A6BCCB', '#1E6B45'
PAIRS = ['#1B4F72', '#D4730F', '#1E7B45', '#B02E2E']   # P1 .. P4
LIGHT = '#8FB3CC'                                      # port, block pairs

matplotlib.rcParams.update({
    'font.family': 'DejaVu Sans', 'font.size': 8.5, 'text.color': INK,
    'axes.edgecolor': INK, 'savefig.dpi': 300, 'pdf.fonttype': 42})

# The paper's layout of F_14 (vertex labels as in Section 2).
F14_POS = {0: (0.15, 1.35), 1: (0.95, 0.55), 2: (0.95, -0.55),
           3: (0.15, -1.35), 4: (2.0, 1.0), 5: (2.0, -1.0), 6: (3.0, 0.75),
           7: (3.0, -0.75), 8: (4.0, 1.0), 9: (4.0, -1.0),
           10: (5.85, 1.35), 11: (5.05, 0.55), 12: (5.05, -0.55),
           13: (5.85, -1.35)}


def receipt(name, lines):
    """Write the figure's .out receipt beside it."""
    (HERE / (name + '.out')).write_text('\n'.join(lines) + '\n',
                                        encoding='utf-8')


def draw_pair_stroke(ax, pos, pair, color, lw=4.2, alpha=0.9):
    """Draw both edges of a pair as one thick stroke through its centre."""
    (a, b), (c, d) = pair
    centre = ({a, b} & {c, d}).pop()
    u = a if b == centre else b
    w = c if d == centre else d
    xs = [pos[u][0], pos[centre][0], pos[w][0]]
    ys = [pos[u][1], pos[centre][1], pos[w][1]]
    ax.plot(xs, ys, color=color, lw=lw, alpha=alpha, solid_capstyle='round',
            solid_joinstyle='round', zorder=2)
