/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.RingFamily
public import LineGraphPerfectMatchings.F14Exact

/-!
# Line Graphs of Regular Hamiltonian and Eulerian Graphs Without the PMH-Property (`LineGraphPerfectMatchings`)

Complete 100% pure-kernel formalization of all 9 claims in `LineGraphPerfectMatchings.Spec`:
1. `lem_p3` (Lemma 5, `P3Decomp`): every finite connected graph of even size has a P3-decomposition.
2. `lem_paths` (Lemma 6, `FamilyStructure`): for every `k ≥ 4`, `B_k` splits into two edge-disjoint Hamiltonian paths.
3. `lem_run` (Lemma 7, `FamilyFailure`): each side of `F(k_L, k_R)` forms one stretch of any Hamiltonian cycle of `L(F)` containing a port-block matching (generalizing crossed and mirror form).
4. `lem_middle` (Lemma 8, `FamilyFailure`): no Hamiltonian cycle of `L(F)` contains a crossed or mirror matching.
5. `thm_Fn` (Theorem 1, `FamilyFailure`): full structure and PMH failure theorem for `F(k_L, k_R)` (`k_L, k_R ≥ 4`).
6. `lem_cut` (Lemma 9, `CycleWalks`): across a two-edge cut, every Hamiltonian cycle of `L(G)` traverses each side in one stretch.
7. `thm_ring` (Theorem 2, `RingFamily`): full structure and PMH failure theorem for `R_r` (`r ≥ 5`, `4 ∤ r`).
8. `cor_problems` (Corollary 3, `RingFamily`): Problems 11 and 12 of Abreu et al. (EJC 2021) have the answer no.
9. `prop_f14count` (Proposition 4, `F14Exact`): `L(F_14)` has exactly 353,280 perfect matchings, and exactly 128 lie in no Hamiltonian cycle (64 crossed and 64 mirror).

Zero `sorry`, zero `native_decide`, zero external hypotheses, strictly standard Lean axioms.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
