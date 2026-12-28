# Regular Hamiltonian graphs whose line graphs have non-extendable perfect matchings

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/line-graph-perfect-matchings
- **Repository:** https://github.com/mathdiscoveries/line-graph-perfect-matchings
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Marién Abreu, John Baptist Gauci, Domenico Labbate, Giuseppe Mazzuoccolo, and Jean Paul Zerafa**, *"Extending perfect matchings to Hamiltonian cycles in line graphs"* (`https://doi.org/10.37236/9143`) — Electron. J. Combin. 28(1) (2021), #P1.7 (arXiv:1910.01553 v2 read in full). Poses Problems 11 and 12 answered no by this package, defines the PMH-property and P3-decompositions, and states without proof (Section 2) the P3-decomposition existence lemma that `lem_p3` proves self-containedly.
- **D. P. Sumner**, *"Graphs with 1-factors"* (`https://doi.org/10.1090/S0002-9939-1974-0323648-6`, *Proc. Amer. Math. Soc.* 42, 1974, 8–12) — classical antecedent for `lem_p3` (connected claw-free graphs of even order have a 1-factor, implying every connected graph of even size has a P3-decomposition); full text unread (publisher and repository PDF hosts returned HTTP 403), cited via Abreu et al. (2021).
- **Jean Paul Zerafa**, *"Sulle ineccepibili relazioni tra i matching perfetti"* (*On the consummate affairs of perfect matchings*, `https://tesidottorato.depositolegale.it/handle/20.500.14242/117906`, PhD thesis, Università degli Studi di Modena e Reggio Emilia and University of Malta, 2021, full text read) — same-problem antecedent restating Problems 11 and 12 of Abreu et al. (2021) as Problems 5.2.9 and 5.2.10, still open, with its only non-PMH line-graph example (Figure 5.3) non-Hamiltonian.
- **W. Yan and F. Zhang**, *"Perfect matchings of line graphs with small maximum degree"* (`https://arxiv.org/abs/0906.3873`, 2009) — a neighbouring result: counts of perfect matchings of line graphs of subcubic graphs; nothing on Hamiltonian extension.
- **J. B. Gauci and J. P. Zerafa**, *"Perfect matchings and Hamiltonicity in the Cartesian product of cycles"* (`https://arxiv.org/abs/2005.02913`, doi:10.1007/s00026-021-00548-1, 2020) — a neighbouring result: the PMH-property of C_p x C_q, 4-regular graphs themselves rather than their line graphs.
- **N. Van Cleemput and C. T. Zamfirescu**, *"Hamiltonian cycles and 1-factors in 5-regular graphs"* (`https://arxiv.org/abs/2008.03173`, doi:10.1016/j.jctb.2021.12.008, 2020) — a neighbouring result: perfect pairs in 1-factorisations of 5-regular graphs, not the PMH-property of line graphs.
- **M. Abreu, J. B. Gauci and J. P. Zerafa**, *"Saved by the rook: a case of matchings and Hamiltonian cycles"* (`https://arxiv.org/abs/2104.01578`, 2021) — a neighbouring result: perfect matchings of the complete graph on the vertex set of the Cartesian product of K_{m_1} and K_{m_2} that extend to Hamiltonian cycles; not the problems treated here.
- **M. Abreu, J. B. Gauci, D. Labbate, F. Romaniello et al.**, *"Perfect matchings, Hamiltonian cycles and edge-colourings in a class of cubic graphs"* (`https://arxiv.org/abs/2106.00513`, 2021) — a neighbouring result: perfect matchings and edge-colourings of cubic graphs.
- **F. Romaniello and J. P. Zerafa**, *"Betwixt and between 2-factor Hamiltonian and Perfect-Matching-Hamiltonian graphs"* (`https://arxiv.org/abs/2109.03060`, 2021) — a neighbouring result: the PMH-property for graphs built by star products; not about line graphs.
- **D. Labbate and F. Romaniello**, *"An updated survey on 2-Factors of Regular Graphs"* (`https://arxiv.org/abs/2408.04642`, 2024) — a neighbouring result: a survey of 2-factors of regular graphs; it does not mention the line-graph problems.
- **F. Colangelo and F. Romaniello**, *"The Perfect Matching Hamiltonian property in Prism and Crossed Prism graphs"* (`https://arxiv.org/abs/2411.09724`, 2024) — a neighbouring result: the PMH-property of prism and crossed prism graphs, not line graphs.
- John Baptist Gauci, Jean Paul Zerafa, "Accordion graphs: Hamiltonicity, matchings and isomorphism with quartic circulants" ([arXiv:2011.04327](https://arxiv.org/abs/2011.04327)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review will be performed through the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
