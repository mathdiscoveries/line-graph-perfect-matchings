# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Reproduce the finite graph checks and emit their exact values. | Section 7 | 4 s |
| `paper/figures/figstyle.py` | Shared style and drawing helpers for this draft's figures. | not named in the text | 1 s |
| `paper/figures/make_discovery_architecture.py` | Figure 1. | not named in the text | 2 s |
| `paper/figures/make_f14.py` | Figure 2: F_14 with the crossed matching M, and the middle of F_n. | not named in the text | 1 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner: four panels drawn at print size (6.10 x 1.55 in). | not named in the text | 1 s |
| `paper/figures/make_ring.py` | Figure 3: the ring of blocks R_5. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/pmhgraphs.py` | Graphs, line graphs, P3-decompositions and an exact decider. | Section 7 | used by `compute.py`, `figures/make_f14.py`, `figures/make_hero_graphic.py`, `figures/make_ring.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-17-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b2d811373eb443f4625fdd9cce7af06b4ccbcb9a0cde0a0ffbab1ecdd40f2dae`; of this copy: `136b1ddb58928e50bc4a914b4d100485c35d355691783ed291537b5b00703e3c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
