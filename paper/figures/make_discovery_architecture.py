"""Figure 1. Constructions, checking methods, and scope."""
# First Party
from figstyle import DARK, INK, MUTED, NAVY, PANEL, RULE, TINT, receipt

# Third Party
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

COLS = [(0.01, 0.32), (0.34, 0.34), (0.69, 0.30)]
HEAD = ['(i)  What was found', '(ii)  How it was found',
        '(iii)  How it is proved here']
TAGS = {'lean': ('Lean 4 (pure kernel)', '#1B6B50', 'white'),
        'open': ('Unsettled', PANEL, MUTED)}
ROWS = [
    ('Family $F_n$ for every $n\\geq 14$: 4-regular,\n'
     'Hamiltonian, 4-edge-connected; a\n'
     'crossed matching lies in no\nHamiltonian cycle of $L(F_n)$',
     'Earlier AI-system searches of 4-regular\ngraphs on 14 vertices found '
     '$F_{14}$\n(not replayed here); its $K_4$ blocks\nwere then grown '
     'into circulants',
     'lean', 'Thm 1 (thm_Fn), Lemmas 5–8;\nexact search: $14\\leq n\\leq 18$'),
    ('Ring $R_r$ for every $r\\geq 5$ not divisible\nby 4: regular, '
     'Hamiltonian, even size;\nthe hub matching lies in no\nHamiltonian '
     'cycle',
     'Each block hangs on a two-edge cut, so\na Hamiltonian cycle of '
     '$L(R_r)$ runs\nthrough it in one stretch; the hub pairs\nthen close '
     'a loop that misses $E(H)$',
     'lean', 'Thm 2 (thm_ring), Lemma 9;\nchecked: $r\\in\\{5,6,7,9,10,11\\}$'),
    ('Every perfect matching of $L(F_{14})$\ndecided; the failing ones are '
     'exactly\nthe crossed and mirror forms',
     'Factor matchings by their port subsets;\njoin side paths through the middle.\n'
     'Python counts all matchings and\ntests both exceptional forms',
     'lean', 'Prop 4 (prop_f14count);\nkernel-checked path joins'),
    ('Not covered: degrees $r=8, 12, 16, \\ldots$;\nno least order of a '
     '4-regular\ncounterexample is established',
     'No hub-form matching exists when\n4 divides $r$; a census through order\n13 is unavailable here',
     'open', 'Outside the two families'),
]


def box(ax, x, y, w, h, fc, ec='none', lw=0.0, r=0.012):
    ax.add_patch(FancyBboxPatch((x, y), w, h, transform=ax.transAxes,
                                boxstyle='round,pad=0,rounding_size=%g' % r,
                                fc=fc, ec=ec, lw=lw))


def main():
    fig = plt.figure(figsize=(7.0, 4.0))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.axis('off')
    top, head_h, row_h, gap = 0.98, 0.07, 0.19, 0.014
    for (x, w), title in zip(COLS, HEAD):
        box(ax, x, top - head_h, w, head_h, NAVY)
        ax.text(x + 0.012, top - head_h / 2, title, color='white',
                fontsize=9, fontweight='bold', va='center',
                transform=ax.transAxes)
    y = top - head_h - gap
    for found, how, tier, note in ROWS:
        y -= row_h
        for (x, w), text in zip(COLS[:2], (found, how)):
            box(ax, x, y, w, row_h, TINT if tier != 'open' else 'white',
                ec=RULE if tier == 'open' else 'none', lw=0.6)
            ax.text(x + 0.012, y + row_h / 2, text, fontsize=8, va='center',
                    linespacing=1.25, transform=ax.transAxes, color=INK)
        x, w = COLS[2]
        box(ax, x, y, w, row_h, TINT if tier != 'open' else 'white',
            ec=RULE if tier == 'open' else 'none', lw=0.6)
        label, fc, tc = TAGS[tier]
        pill_w = 0.215 if tier == 'lean' else 0.165
        box(ax, x + 0.012, y + row_h - 0.068, pill_w, 0.05, fc,
            r=0.006 if tier != 'open' else 0.0)
        ax.text(x + 0.012 + pill_w / 2, y + row_h - 0.043, label, color=tc,
                fontsize=8, fontweight='bold', ha='center', va='center',
                transform=ax.transAxes)
        ax.text(x + 0.012, y + (row_h - 0.068) / 2, note, fontsize=8,
                va='center', linespacing=1.25, transform=ax.transAxes,
                color=INK)
        y -= gap
    ax.text(0.01, 0.012, 'All 9 claims verified in pure-kernel Lean 4 '
            '(0 sorry, 0 native_decide, standard axioms); not yet human-refereed.',
            fontsize=8, color=MUTED, transform=ax.transAxes)
    fig.canvas.draw()
    fw = fig.bbox.width
    for t in ax.texts:
        bb = t.get_window_extent()
        assert bb.x1 <= fw * 0.992, f'clipped text: {t.get_text()!r} ({bb.x1:.1f} > {fw*0.992:.1f})'
    fig.savefig(__file__.replace('make_discovery_architecture.py',
                                 'discovery_architecture.png'), dpi=300)
    receipt('discovery_architecture',
            ['discovery_architecture.png: %d rows; tiers %s'
             % (len(ROWS), ', '.join(r[2] for r in ROWS))])


if __name__ == '__main__':
    main()
