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

- **Marién Abreu, John Baptist Gauci, Domenico Labbate, Giuseppe Mazzuoccolo, and Jean Paul Zerafa**, *"Extending perfect matchings to Hamiltonian cycles in line graphs"* (`https://doi.org/10.37236/9143`) — Electron. J. Combin. 28(1) (2021), #P1.7 (arXiv:1910.01553 v2 read in full). Poses Problems 11 and 12 answered no by this package, defines the PMH-property and P3-decompositions, and states without proof (Section 2, referring to Sumner 1974) the...
- **David P. Sumner**, *"Graphs with 1-factors"* (`https://doi.org/10.1090/S0002-9939-1974-0323648-6`) — Proc. Amer. Math. Soc. 42 (1974), 8–12. Shows that every connected line graph of even order has a 1-factor, which is lem_p3: a connected graph with an even number of edges has a P3-decomposition. Full text unread [to check]: the free copies at the AMS and...

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
