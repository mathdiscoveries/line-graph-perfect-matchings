/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Frozen Target Statements (`Challenge.lean`, module `Challenge`, namespace `LineGraphPerfectMatchings`)

Self-contained frozen specification (Mathlib imports only, zero project imports) matching
all 9 claims of Draft 1 (`hughes-line-graph-perfect-matchings-draft1.tex`, `trust-boundary.json`):

1. `lem_p3` (Lemma 5): every finite connected graph of even size has a P3-decomposition.
2. `lem_paths` (Lemma 6): for every `k ≥ 4`, `B_k` splits into two edge-disjoint Hamiltonian paths.
3. `lem_run` (Lemma 7) gives one stretch per side for any Hamiltonian cycle of `L(F)` containing a matching of port-block form, including crossed and mirror matchings.
4. `lem_middle` (Lemma 8): no Hamiltonian cycle of `L(F)` contains a crossed or mirror matching.
5. `thm_Fn` (Theorem 1): full structure and failure theorem for `F(k_L, k_R)` (`k_L, k_R ≥ 4`).
6. `lem_cut` (Lemma 9) gives one stretch of internal edges per side in every Hamiltonian
   cycle of `L(G)` when deleting two distinct edges of a finite simple graph `G` leaves exactly
   two components, each containing an edge.
7. `thm_ring` (Theorem 2): full structure and failure theorem for `R_r` (`r ≥ 5`, `4 ∤ r`).
8. `cor_problems` (Corollary 3): Problems 11 and 12 of Abreu et al. (EJC 2021) have the answer no.
9. `prop_f14count` (Proposition 4): `L(F_14)` has exactly 353,280 perfect matchings, and exactly 128 lie in no Hamiltonian cycle (64 crossed and 64 mirror).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph

/-! ## General PMH, P3-decomposition, and Eulerian definitions -/

/-- A graph is Eulerian when it has a closed walk using every edge exactly once. -/
def IsEulerianGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsEulerian

/-- A P3-decomposition of `G` is a perfect matching of its line graph `L(G)`. -/
def IsP3Decomposition {V : Type*} (G : SimpleGraph V) (M : G.lineGraph.Subgraph) : Prop :=
  M.IsPerfectMatching

/-- A Hamiltonian cycle of `H` contains a subgraph `M` when every edge of `M`
belongs to the cycle's edge set. -/
def HamCycleContains {W : Type*} [DecidableEq W] {H : SimpleGraph W} (M : H.Subgraph) : Prop :=
  ∃ (v : W) (p : H.Walk v v), p.IsHamiltonianCycle ∧ M.edgeSet ⊆ p.edgeSet

/-- A simple graph `H` has the PMH-property when it admits a perfect matching
and every perfect matching of `H` is contained in a Hamiltonian cycle of `H`. -/
def HasPMHProperty {W : Type*} [DecidableEq W] (H : SimpleGraph W) : Prop :=
  (∃ M : H.Subgraph, M.IsPerfectMatching) ∧
  ∀ M : H.Subgraph, M.IsPerfectMatching → HamCycleContains M

/-! ## The block `B_k` (`k ≥ 4`) -/

/-- Adjacency relation for `B_k`: `K_4` when `k = 4`, and for `k ≥ 5` the circulant
`C_k(1, 2)` with the two edges `{0, 1}` and `{2, 3}` deleted. -/
abbrev blockAdj (k : ℕ) (i j : Fin k) : Prop :=
  i ≠ j ∧
    (k = 4 ∨
      (((j.val + k - i.val) % k = 1 ∨ (j.val + k - i.val) % k = 2 ∨
        (i.val + k - j.val) % k = 1 ∨ (i.val + k - j.val) % k = 2) ∧
       ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2))))

/-- The block graph `B_k` on `Fin k`. -/
def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj := blockAdj k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim Or.inl fun ⟨hdiff, hdel⟩ => Or.inr ⟨
    hdiff.elim (fun h1 => Or.inr (Or.inr (Or.inl h1))) fun h =>
    h.elim (fun h2 => Or.inr (Or.inr (Or.inr h2))) fun h =>
    h.elim Or.inl (fun h4 => Or.inr (Or.inl h4)),
    fun hbad => hdel <|
      hbad.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h2, h1⟩)) fun h =>
      h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) fun h =>
      h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
        (fun ⟨h1, h2⟩ => Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelBlockGraph (k : ℕ) : DecidableRel (blockGraph k).Adj :=
  fun i j => inferInstanceAs (Decidable (blockAdj k i j))

/-! ## The 4-regular 4-edge-connected family `F(k_L, k_R)` -/

/-- Vertices of `F(k_L, k_R)`: left block `a_0..a_{k_L-1}`, left ports `4, 5`,
middle vertices `6, 7`, right ports `8, 9`, and right block `b_0..b_{k_R-1}`. -/
inductive FVert (kL kR : ℕ) where
  | left (i : Fin kL)
  | portL0
  | portL1
  | mid0
  | mid1
  | portR0
  | portR1
  | right (i : Fin kR)
  deriving DecidableEq

/-- Explicit bijection `FVert kL kR ≃ Fin kL ⊕ Fin 6 ⊕ Fin kR`. -/
def FVert.equivSum (kL kR : ℕ) : FVert kL kR ≃ Fin kL ⊕ Fin 6 ⊕ Fin kR where
  toFun
    | .left i => Sum.inl i
    | .portL0 => Sum.inr (Sum.inl ⟨0, Nat.zero_lt_succ 5⟩)
    | .portL1 => Sum.inr (Sum.inl ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩)
    | .mid0   => Sum.inr (Sum.inl ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩)
    | .mid1   => Sum.inr (Sum.inl ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩)
    | .portR0 => Sum.inr (Sum.inl ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))⟩)
    | .portR1 => Sum.inr (Sum.inl ⟨5, Nat.lt_succ_self 5⟩)
    | .right i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl i => .left i
    | Sum.inr (Sum.inl ⟨0, _⟩) => .portL0
    | Sum.inr (Sum.inl ⟨1, _⟩) => .portL1
    | Sum.inr (Sum.inl ⟨2, _⟩) => .mid0
    | Sum.inr (Sum.inl ⟨3, _⟩) => .mid1
    | Sum.inr (Sum.inl ⟨4, _⟩) => .portR0
    | Sum.inr (Sum.inl ⟨5, _⟩) => .portR1
    | Sum.inr (Sum.inr i) => .right i
  left_inv
    | .left _ => rfl
    | .portL0 => rfl
    | .portL1 => rfl
    | .mid0 => rfl
    | .mid1 => rfl
    | .portR0 => rfl
    | .portR1 => rfl
    | .right _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl ⟨0, _⟩) => rfl
    | Sum.inr (Sum.inl ⟨1, _⟩) => rfl
    | Sum.inr (Sum.inl ⟨2, _⟩) => rfl
    | Sum.inr (Sum.inl ⟨3, _⟩) => rfl
    | Sum.inr (Sum.inl ⟨4, _⟩) => rfl
    | Sum.inr (Sum.inl ⟨5, _⟩) => rfl
    | Sum.inr (Sum.inr _) => rfl

instance instFintypeFVert (kL kR : ℕ) : Fintype (FVert kL kR) :=
  Fintype.ofEquiv _ (FVert.equivSum kL kR).symm

/-- Adjacency relation for `F(k_L, k_R)`. -/
def familyAdj (kL kR : ℕ) : FVert kL kR → FVert kL kR → Prop
  | .left i,  .left j  => (blockGraph kL).Adj i j
  | .right i, .right j => (blockGraph kR).Adj i j
  | .portL0,  .left i  => i.val = 0 ∨ i.val = 1
  | .left i,  .portL0  => i.val = 0 ∨ i.val = 1
  | .portL1,  .left i  => i.val = 2 ∨ i.val = 3
  | .left i,  .portL1  => i.val = 2 ∨ i.val = 3
  | .portR0,  .right i => i.val = 0 ∨ i.val = 1
  | .right i, .portR0  => i.val = 0 ∨ i.val = 1
  | .portR1,  .right i => i.val = 2 ∨ i.val = 3
  | .right i, .portR1  => i.val = 2 ∨ i.val = 3
  | .mid0,    .portL0  => True
  | .portL0,  .mid0    => True
  | .mid0,    .portL1  => True
  | .portL1,  .mid0    => True
  | .mid0,    .portR0  => True
  | .portR0,  .mid0    => True
  | .mid0,    .portR1  => True
  | .portR1,  .mid0    => True
  | .mid1,    .portL0  => True
  | .portL0,  .mid1    => True
  | .mid1,    .portL1  => True
  | .portL1,  .mid1    => True
  | .mid1,    .portR0  => True
  | .portR0,  .mid1    => True
  | .mid1,    .portR1  => True
  | .portR1,  .mid1    => True
  | _,        _        => False

/-- The graph `F(k_L, k_R)` on `k_L + k_R + 6` vertices. -/
def familyGraph (kL kR : ℕ) : SimpleGraph (FVert kL kR) where
  Adj := familyAdj kL kR
  symm := ⟨fun u v h =>
    match u, v, h with
    | .left _,  .left _,  h => (blockGraph kL).symm.symm _ _ h
    | .right _, .right _, h => (blockGraph kR).symm.symm _ _ h
    | .portL0,  .left _,  h => h
    | .left _,  .portL0,  h => h
    | .portL1,  .left _,  h => h
    | .left _,  .portL1,  h => h
    | .portR0,  .right _, h => h
    | .right _, .portR0,  h => h
    | .portR1,  .right _, h => h
    | .right _, .portR1,  h => h
    | .mid0,    .portL0,  h => h
    | .portL0,  .mid0,    h => h
    | .mid0,    .portL1,  h => h
    | .portL1,  .mid0,    h => h
    | .mid0,    .portR0,  h => h
    | .portR0,  .mid0,    h => h
    | .mid0,    .portR1,  h => h
    | .portR1,  .mid0,    h => h
    | .mid1,    .portL0,  h => h
    | .portL0,  .mid1,    h => h
    | .mid1,    .portL1,  h => h
    | .portL1,  .mid1,    h => h
    | .mid1,    .portR0,  h => h
    | .portR0,  .mid1,    h => h
    | .mid1,    .portR1,  h => h
    | .portR1,  .mid1,    h => h
    | .left _,  .mid0,    h => h
    | .left _,  .mid1,    h => h
    | .left _,  .portR0,  h => h
    | .left _,  .portR1,  h => h
    | .left _,  .right _, h => h
    | .portL0,  .portL0,  h => h
    | .portL0,  .portL1,  h => h
    | .portL0,  .portR0,  h => h
    | .portL0,  .portR1,  h => h
    | .portL0,  .right _, h => h
    | .portL1,  .portL0,  h => h
    | .portL1,  .portL1,  h => h
    | .portL1,  .portR0,  h => h
    | .portL1,  .portR1,  h => h
    | .portL1,  .right _, h => h
    | .mid0,    .left _,  h => h
    | .mid0,    .mid0,    h => h
    | .mid0,    .mid1,    h => h
    | .mid0,    .right _, h => h
    | .mid1,    .left _,  h => h
    | .mid1,    .mid0,    h => h
    | .mid1,    .mid1,    h => h
    | .mid1,    .right _, h => h
    | .portR0,  .left _,  h => h
    | .portR0,  .portL0,  h => h
    | .portR0,  .portL1,  h => h
    | .portR0,  .portR0,  h => h
    | .portR0,  .portR1,  h => h
    | .portR1,  .left _,  h => h
    | .portR1,  .portL0,  h => h
    | .portR1,  .portL1,  h => h
    | .portR1,  .portR0,  h => h
    | .portR1,  .portR1,  h => h
    | .right _, .left _,  h => h
    | .right _, .portL0,  h => h
    | .right _, .portL1,  h => h
    | .right _, .mid0,    h => h
    | .right _, .mid1,    h => h⟩
  loopless := ⟨fun u h =>
    match u, h with
    | .left _,  h => (blockGraph kL).loopless.irrefl _ h
    | .right _, h => (blockGraph kR).loopless.irrefl _ h
    | .portL0,  h => h
    | .portL1,  h => h
    | .mid0,    h => h
    | .mid1,    h => h
    | .portR0,  h => h
    | .portR1,  h => h⟩

instance instDecidableRelFamilyGraph (kL kR : ℕ) : DecidableRel (familyGraph kL kR).Adj :=
  fun u v =>
    match u, v with
    | .left i,  .left j  => inferInstanceAs (Decidable ((blockGraph kL).Adj i j))
    | .right i, .right j => inferInstanceAs (Decidable ((blockGraph kR).Adj i j))
    | .portL0,  .left i  => inferInstanceAs (Decidable (i.val = 0 ∨ i.val = 1))
    | .left i,  .portL0  => inferInstanceAs (Decidable (i.val = 0 ∨ i.val = 1))
    | .portL1,  .left i  => inferInstanceAs (Decidable (i.val = 2 ∨ i.val = 3))
    | .left i,  .portL1  => inferInstanceAs (Decidable (i.val = 2 ∨ i.val = 3))
    | .portR0,  .right i => inferInstanceAs (Decidable (i.val = 0 ∨ i.val = 1))
    | .right i, .portR0  => inferInstanceAs (Decidable (i.val = 0 ∨ i.val = 1))
    | .portR1,  .right i => inferInstanceAs (Decidable (i.val = 2 ∨ i.val = 3))
    | .right i, .portR1  => inferInstanceAs (Decidable (i.val = 2 ∨ i.val = 3))
    | .mid0,    .portL0  => isTrue trivial
    | .portL0,  .mid0    => isTrue trivial
    | .mid0,    .portL1  => isTrue trivial
    | .portL1,  .mid0    => isTrue trivial
    | .mid0,    .portR0  => isTrue trivial
    | .portR0,  .mid0    => isTrue trivial
    | .mid0,    .portR1  => isTrue trivial
    | .portR1,  .mid0    => isTrue trivial
    | .mid1,    .portL0  => isTrue trivial
    | .portL0,  .mid1    => isTrue trivial
    | .mid1,    .portL1  => isTrue trivial
    | .portL1,  .mid1    => isTrue trivial
    | .mid1,    .portR0  => isTrue trivial
    | .portR0,  .mid1    => isTrue trivial
    | .mid1,    .portR1  => isTrue trivial
    | .portR1,  .mid1    => isTrue trivial
    | .left _,  .mid0    => isFalse id
    | .left _,  .mid1    => isFalse id
    | .left _,  .portR0  => isFalse id
    | .left _,  .portR1  => isFalse id
    | .left _,  .right _ => isFalse id
    | .portL0,  .portL0  => isFalse id
    | .portL0,  .portL1  => isFalse id
    | .portL0,  .portR0  => isFalse id
    | .portL0,  .portR1  => isFalse id
    | .portL0,  .right _ => isFalse id
    | .portL1,  .portL0  => isFalse id
    | .portL1,  .portL1  => isFalse id
    | .portL1,  .portR0  => isFalse id
    | .portL1,  .portR1  => isFalse id
    | .portL1,  .right _ => isFalse id
    | .mid0,    .left _  => isFalse id
    | .mid0,    .mid0    => isFalse id
    | .mid0,    .mid1    => isFalse id
    | .mid0,    .right _ => isFalse id
    | .mid1,    .left _  => isFalse id
    | .mid1,    .mid0    => isFalse id
    | .mid1,    .mid1    => isFalse id
    | .mid1,    .right _ => isFalse id
    | .portR0,  .left _  => isFalse id
    | .portR0,  .portL0  => isFalse id
    | .portR0,  .portL1  => isFalse id
    | .portR0,  .portR0  => isFalse id
    | .portR0,  .portR1  => isFalse id
    | .portR1,  .left _  => isFalse id
    | .portR1,  .portL0  => isFalse id
    | .portR1,  .portL1  => isFalse id
    | .portR1,  .portR0  => isFalse id
    | .portR1,  .portR1  => isFalse id
    | .right _, .left _  => isFalse id
    | .right _, .portL0  => isFalse id
    | .right _, .portL1  => isFalse id
    | .right _, .mid0    => isFalse id
    | .right _, .mid1    => isFalse id

/-! ### Canonical edges and edge sets of `F(k_L, k_R)` -/

def leftPortEdge0 (kL kR : ℕ) (hkL : 4 ≤ kL) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portL0, FVert.left ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hkL⟩), Or.inl rfl⟩

def leftPortEdge1 (kL kR : ℕ) (hkL : 4 ≤ kL) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portL0, FVert.left ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hkL⟩), Or.inr rfl⟩

def leftPortEdge2 (kL kR : ℕ) (hkL : 4 ≤ kL) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portL1, FVert.left ⟨2, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hkL⟩), Or.inl rfl⟩

def leftPortEdge3 (kL kR : ℕ) (hkL : 4 ≤ kL) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portL1, FVert.left ⟨3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) hkL⟩), Or.inr rfl⟩

def rightPortEdge0 (kL kR : ℕ) (hkR : 4 ≤ kR) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portR0, FVert.right ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hkR⟩), Or.inl rfl⟩

def rightPortEdge1 (kL kR : ℕ) (hkR : 4 ≤ kR) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portR0, FVert.right ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hkR⟩), Or.inr rfl⟩

def rightPortEdge2 (kL kR : ℕ) (hkR : 4 ≤ kR) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portR1, FVert.right ⟨2, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hkR⟩), Or.inl rfl⟩

def rightPortEdge3 (kL kR : ℕ) (hkR : 4 ≤ kR) : (familyGraph kL kR).edgeSet :=
  ⟨s(FVert.portR1, FVert.right ⟨3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) hkR⟩), Or.inr rfl⟩

def midEdge46 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.portL0, FVert.mid0), trivial⟩
def midEdge47 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.portL0, FVert.mid1), trivial⟩
def midEdge56 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.portL1, FVert.mid0), trivial⟩
def midEdge57 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.portL1, FVert.mid1), trivial⟩
def midEdge68 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.mid0, FVert.portR0), trivial⟩
def midEdge69 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.mid0, FVert.portR1), trivial⟩
def midEdge78 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.mid1, FVert.portR0), trivial⟩
def midEdge79 (kL kR : ℕ) : (familyGraph kL kR).edgeSet := ⟨s(FVert.mid1, FVert.portR1), trivial⟩

/-- Left block edges: edges with both ends in `left _`. -/
def leftBlockEdges (kL kR : ℕ) : Set (familyGraph kL kR).edgeSet :=
  { e | ∀ v ∈ (e : Sym2 (FVert kL kR)), ∃ i, v = FVert.left i }

/-- Right block edges: edges with both ends in `right _`. -/
def rightBlockEdges (kL kR : ℕ) : Set (familyGraph kL kR).edgeSet :=
  { e | ∀ v ∈ (e : Sym2 (FVert kL kR)), ∃ i, v = FVert.right i }

/-- Left side `E_L`: left block edges plus the four left port edges (i.e. edges incident
to a left-block vertex). -/
def leftSideEdges (kL kR : ℕ) : Set (familyGraph kL kR).edgeSet :=
  { e | ∃ i : Fin kL, FVert.left i ∈ (e : Sym2 (FVert kL kR)) }

/-- Right side `E_R`: right block edges plus the four right port edges (i.e. edges incident
to a right-block vertex). -/
def rightSideEdges (kL kR : ℕ) : Set (familyGraph kL kR).edgeSet :=
  { e | ∃ i : Fin kR, FVert.right i ∈ (e : Sym2 (FVert kL kR)) }

/-- The eight middle edges `46, 47, 56, 57, 68, 69, 78, 79`. -/
def middleEdgesSet (kL kR : ℕ) : Set (familyGraph kL kR).edgeSet :=
  { midEdge46 kL kR, midEdge47 kL kR, midEdge56 kL kR, midEdge57 kL kR,
    midEdge68 kL kR, midEdge69 kL kR, midEdge78 kL kR, midEdge79 kL kR }

/-- A perfect matching of `L(F(k_L, k_R))` has *port-block form* when it contains the four
port pairs and pairs the edges of each block among themselves (the exact hypothesis used by
Lemma 7 `lem:run`, strictly generalizing both crossed and mirror form). -/
def IsPortBlockForm (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
    (M : (familyGraph kL kR).lineGraph.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
  M.Adj (leftPortEdge0 kL kR hkL) (leftPortEdge1 kL kR hkL) ∧
  M.Adj (leftPortEdge2 kL kR hkL) (leftPortEdge3 kL kR hkL) ∧
  M.Adj (rightPortEdge0 kL kR hkR) (rightPortEdge1 kL kR hkR) ∧
  M.Adj (rightPortEdge2 kL kR hkR) (rightPortEdge3 kL kR hkR) ∧
  (∀ e₁ e₂, M.Adj e₁ e₂ →
    (e₁ ∈ leftBlockEdges kL kR ↔ e₂ ∈ leftBlockEdges kL kR) ∧
    (e₁ ∈ rightBlockEdges kL kR ↔ e₂ ∈ rightBlockEdges kL kR))

/-- A perfect matching of `L(F(k_L, k_R))` has *crossed form* when it contains the four
port pairs, the four crossed middle pairs `(6: 46,69), (6: 56,68), (7: 47,78), (7: 57,79)`,
and pairs the edges of each block among themselves. -/
def IsCrossedForm (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
    (M : (familyGraph kL kR).lineGraph.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
  M.Adj (leftPortEdge0 kL kR hkL) (leftPortEdge1 kL kR hkL) ∧
  M.Adj (leftPortEdge2 kL kR hkL) (leftPortEdge3 kL kR hkL) ∧
  M.Adj (rightPortEdge0 kL kR hkR) (rightPortEdge1 kL kR hkR) ∧
  M.Adj (rightPortEdge2 kL kR hkR) (rightPortEdge3 kL kR hkR) ∧
  M.Adj (midEdge46 kL kR) (midEdge69 kL kR) ∧
  M.Adj (midEdge56 kL kR) (midEdge68 kL kR) ∧
  M.Adj (midEdge47 kL kR) (midEdge78 kL kR) ∧
  M.Adj (midEdge57 kL kR) (midEdge79 kL kR) ∧
  (∀ e₁ e₂, M.Adj e₁ e₂ →
    (e₁ ∈ leftBlockEdges kL kR ↔ e₂ ∈ leftBlockEdges kL kR) ∧
    (e₁ ∈ rightBlockEdges kL kR ↔ e₂ ∈ rightBlockEdges kL kR))

/-- A perfect matching of `L(F(k_L, k_R))` has *mirror form* when it contains the four
port pairs, the four mirror middle pairs `(6: 46,68), (6: 56,69), (7: 47,79), (7: 57,78)`,
and pairs the edges of each block among themselves. -/
def IsMirrorForm (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
    (M : (familyGraph kL kR).lineGraph.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
  M.Adj (leftPortEdge0 kL kR hkL) (leftPortEdge1 kL kR hkL) ∧
  M.Adj (leftPortEdge2 kL kR hkL) (leftPortEdge3 kL kR hkL) ∧
  M.Adj (rightPortEdge0 kL kR hkR) (rightPortEdge1 kL kR hkR) ∧
  M.Adj (rightPortEdge2 kL kR hkR) (rightPortEdge3 kL kR hkR) ∧
  M.Adj (midEdge46 kL kR) (midEdge68 kL kR) ∧
  M.Adj (midEdge56 kL kR) (midEdge69 kL kR) ∧
  M.Adj (midEdge47 kL kR) (midEdge79 kL kR) ∧
  M.Adj (midEdge57 kL kR) (midEdge78 kL kR) ∧
  (∀ e₁ e₂, M.Adj e₁ e₂ →
    (e₁ ∈ leftBlockEdges kL kR ↔ e₂ ∈ leftBlockEdges kL kR) ∧
    (e₁ ∈ rightBlockEdges kL kR ↔ e₂ ∈ rightBlockEdges kL kR))

/-! ## The ring of blocks `R_r` (`r ≥ 5`, `4 ∤ r`) -/

/-- Number of hubs `h` in `R_r`: `r - 1` for `r ≡ 1, 2 (mod 4)`, `r + 1` for `r ≡ 3 (mod 4)`. -/
def ringH (r : ℕ) : ℕ := if r % 4 = 3 then r + 1 else r - 1

/-- Order `b` of each block `B` in `R_r`: `r + 1` for `r ≡ 1, 2 (mod 4)`, `r + 3` for `r ≡ 3 (mod 4)`. -/
def ringB (r : ℕ) : ℕ := if r % 4 = 3 then r + 3 else r + 1

/-- Second distinguished vertex `q` of `B` (`p = 0`): `1` for `r ≡ 1, 2 (mod 4)`, `2` for `r ≡ 3 (mod 4)`. -/
def ringQ (r : ℕ) : ℕ := if r % 4 = 3 then 2 else 1

/-- Adjacency of the hub graph `H` on `Fin (ringH r)`: `K_{r-1}` when `r % 4 ≠ 3`,
and the complement of the cycle `C_{r+1}` when `r % 4 = 3`. -/
abbrev hubAdj (r : ℕ) (i j : Fin (ringH r)) : Prop :=
  i ≠ j ∧
    (r % 4 ≠ 3 ∨
      ((j.val + ringH r - i.val) % ringH r ≠ 1 ∧ (i.val + ringH r - j.val) % ringH r ≠ 1))

/-- The hub graph `H` on `Fin (ringH r)`. -/
def hubGraph (r : ℕ) : SimpleGraph (Fin (ringH r)) where
  Adj := hubAdj r
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim Or.inl fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelHubGraph (r : ℕ) : DecidableRel (hubGraph r).Adj :=
  fun i j => inferInstanceAs (Decidable (hubAdj r i j))

/-- Adjacency of the ring block `B` on `Fin (ringB r)`:
- when `r % 4 ≠ 3`: `K_{r+1}` minus edge `{0, 1}`;
- when `r % 4 = 3`: complement of `C_{r+3}` minus chord `{0, 2}`. -/
abbrev ringBlockAdj (r : ℕ) (u v : Fin (ringB r)) : Prop :=
  u ≠ v ∧
    ¬ ((u.val = 0 ∧ v.val = ringQ r) ∨ (u.val = ringQ r ∧ v.val = 0)) ∧
    (r % 4 ≠ 3 ∨
      ((v.val + ringB r - u.val) % ringB r ≠ 1 ∧ (u.val + ringB r - v.val) % ringB r ≠ 1))

/-- The ring block graph `B` on `Fin (ringB r)`. -/
def ringBlockGraph (r : ℕ) : SimpleGraph (Fin (ringB r)) where
  Adj := ringBlockAdj r
  symm := ⟨fun _ _ h => ⟨h.1.symm,
    fun hbad => h.2.1 (hbad.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)),
    h.2.2.elim Or.inl fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelRingBlockGraph (r : ℕ) : DecidableRel (ringBlockGraph r).Adj :=
  fun u v => inferInstanceAs (Decidable (ringBlockAdj r u v))

/-- Vertices of the ring `R_r`: `h` hubs and `h` copies of `B`. -/
inductive RVert (r : ℕ) where
  | hub (i : Fin (ringH r))
  | blk (i : Fin (ringH r)) (v : Fin (ringB r))
  deriving DecidableEq

/-- Explicit bijection `RVert r ≃ Fin (ringH r) ⊕ (Fin (ringH r) × Fin (ringB r))`. -/
def RVert.equivSum (r : ℕ) : RVert r ≃ Fin (ringH r) ⊕ (Fin (ringH r) × Fin (ringB r)) where
  toFun
    | .hub i => Sum.inl i
    | .blk i v => Sum.inr (i, v)
  invFun
    | Sum.inl i => .hub i
    | Sum.inr (i, v) => .blk i v
  left_inv
    | .hub _ => rfl
    | .blk _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, _) => rfl

instance instFintypeRVert (r : ℕ) : Fintype (RVert r) :=
  Fintype.ofEquiv _ (RVert.equivSum r).symm

/-- Adjacency relation for the ring `R_r`: hub edges in `H`, block edges in each `B_i`,
and cut edges `u_i p_i` (`p = 0`) and `q_i u_{i+1}` (`q = ringQ r`, indices mod `ringH r`). -/
def ringAdj (r : ℕ) : RVert r → RVert r → Prop
  | .hub i,   .hub j   => (hubGraph r).Adj i j
  | .blk i u, .blk j v => i = j ∧ (ringBlockGraph r).Adj u v
  | .hub i,   .blk j v => (i = j ∧ v.val = 0) ∨ (i.val = (j.val + 1) % ringH r ∧ v.val = ringQ r)
  | .blk j v, .hub i   => (i = j ∧ v.val = 0) ∨ (i.val = (j.val + 1) % ringH r ∧ v.val = ringQ r)

/-- The ring-of-blocks graph `R_r`. -/
def ringGraph (r : ℕ) : SimpleGraph (RVert r) where
  Adj := ringAdj r
  symm := ⟨fun x y h =>
    match x, y, h with
    | .hub _,   .hub _,   h => (hubGraph r).symm.symm _ _ h
    | .hub _,   .blk _ _, h => h
    | .blk _ _, .hub _,   h => h
    | .blk _ _, .blk _ _, h => ⟨h.1.symm, (ringBlockGraph r).symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun x h =>
    match x, h with
    | .hub _,   h => (hubGraph r).loopless.irrefl _ h
    | .blk _ _, h => (ringBlockGraph r).loopless.irrefl _ h.2⟩

instance instDecidableRelRingGraph (r : ℕ) : DecidableRel (ringGraph r).Adj :=
  fun x y =>
    match x, y with
    | .hub i,   .hub j   => inferInstanceAs (Decidable ((hubGraph r).Adj i j))
    | .blk i u, .blk j v => inferInstanceAs (Decidable (i = j ∧ (ringBlockGraph r).Adj u v))
    | .hub i,   .blk j v => inferInstanceAs (Decidable ((i = j ∧ v.val = 0) ∨ (i.val = (j.val + 1) % ringH r ∧ v.val = ringQ r)))
    | .blk j v, .hub i   => inferInstanceAs (Decidable ((i = j ∧ v.val = 0) ∨ (i.val = (j.val + 1) % ringH r ∧ v.val = ringQ r)))

/-- Previous hub index `(i - 1) mod ringH r`. -/
def prevHub (r : ℕ) (i : Fin (ringH r)) : Fin (ringH r) :=
  ⟨(i.val + ringH r - 1) % ringH r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- Incoming cut edge `q_{i-1} u_i` at hub `u_i`. -/
def ringCutEdgeIn (r : ℕ) (hr : 5 ≤ r) (i : Fin (ringH r)) : (ringGraph r).edgeSet :=
  ⟨s(RVert.blk (prevHub r i) ⟨ringQ r,
    Decidable.byCases (p := r % 4 = 3)
      (fun h =>
        Eq.mpr (congrArg₂ (· < ·)
          (ite_eq_left_iff (p := r % 4 = 3) (x := 2) (y := 1) |>.mpr fun hn => False.elim (hn h))
          (ite_eq_left_iff (p := r % 4 = 3) (x := r + 3) (y := r + 1) |>.mpr fun hn => False.elim (hn h)))
          (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos r))))
      (fun h =>
        Eq.mpr (congrArg₂ (· < ·)
          (ite_eq_right_iff (p := r % 4 = 3) (x := 2) (y := 1) |>.mpr fun hp => False.elim (h hp))
          (ite_eq_right_iff (p := r % 4 = 3) (x := r + 3) (y := r + 1) |>.mpr fun hp => False.elim (h hp)))
          (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) hr)))⟩, RVert.hub i),
    Or.inr ⟨((Nat.mod_add_mod (i.val + ringH r - 1) (ringH r) 1).trans
      ((congrArg (· % ringH r)
        (Nat.sub_add_cancel (Nat.le_trans (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
          (Nat.le_add_left (ringH r) i.val)))).trans
      ((Nat.add_mod_right i.val (ringH r)).trans (Nat.mod_eq_of_lt i.isLt)))).symm, rfl⟩⟩

/-- Outgoing cut edge `u_i p_i` at hub `u_i`. -/
def ringCutEdgeOut (r : ℕ) (_hr : 5 ≤ r) (i : Fin (ringH r)) : (ringGraph r).edgeSet :=
  ⟨s(RVert.hub i, RVert.blk i ⟨0,
    Decidable.byCases (p := r % 4 = 3)
      (fun h =>
        Eq.mpr (congrArg (0 < ·)
          (ite_eq_left_iff (p := r % 4 = 3) (x := r + 3) (y := r + 1) |>.mpr fun hn => False.elim (hn h)))
          (Nat.succ_pos (r + 2)))
      (fun h =>
        Eq.mpr (congrArg (0 < ·)
          (ite_eq_right_iff (p := r % 4 = 3) (x := r + 3) (y := r + 1) |>.mpr fun hp => False.elim (h hp)))
          (Nat.succ_pos r))⟩),
    Or.inl ⟨rfl, rfl⟩⟩

/-- Edges lying inside the hub graph `H`. -/
def ringHubEdges (r : ℕ) : Set (ringGraph r).edgeSet :=
  { e | ∀ v ∈ (e : Sym2 (RVert r)), ∃ i, v = RVert.hub i }

/-- Edges lying inside the `i`-th block `B_i`. -/
def ringBlockEdges (r : ℕ) (i : Fin (ringH r)) : Set (ringGraph r).edgeSet :=
  { e | ∀ v ∈ (e : Sym2 (RVert r)), ∃ u, v = RVert.blk i u }

/-- A perfect matching of `L(R_r)` has *hub form* when it contains every hub pair
`(u_i : q_{i-1} u_i, u_i p_i)` and pairs the edges of `H` among themselves and the
edges of each block `B_i` among themselves. -/
def IsHubForm (r : ℕ) (hr : 5 ≤ r) (M : (ringGraph r).lineGraph.Subgraph) : Prop :=
  M.IsPerfectMatching ∧
  (∀ i : Fin (ringH r), M.Adj (ringCutEdgeIn r hr i) (ringCutEdgeOut r hr i)) ∧
  (∀ e₁ e₂, M.Adj e₁ e₂ →
    (e₁ ∈ ringHubEdges r ↔ e₂ ∈ ringHubEdges r) ∧
    ∀ i : Fin (ringH r), (e₁ ∈ ringBlockEdges r i ↔ e₂ ∈ ringBlockEdges r i))

/-! ## Frozen Target Theorems -/

/-- Lemma 5 (`lem:p3`): Every finite connected graph with an even number of edges has a
P3-decomposition (a perfect matching of its line graph). -/
theorem lem_p3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : Even G.edgeFinset.card) :
    ∃ M : G.lineGraph.Subgraph, IsP3Decomposition G M := by
  sorry

/-- Lemma 6 (`lem:paths`): For every `k ≥ 4`, the edges of `B_k` split into two edge-disjoint
Hamiltonian paths, one from `x₁` to `y₁` and one from `x₂` to `y₂`, with
`{x₁, x₂} = {0, 1}` and `{y₁, y₂} = {2, 3}`. -/
theorem lem_paths (k : ℕ) (hk : 4 ≤ k) :
    ∃ (x₁ x₂ y₁ y₂ : Fin k) (p₁ : (blockGraph k).Walk x₁ y₁) (p₂ : (blockGraph k).Walk x₂ y₂),
      p₁.IsHamiltonian ∧ p₂.IsHamiltonian ∧
      ({x₁.val, x₂.val} : Set ℕ) = {0, 1} ∧
      ({y₁.val, y₂.val} : Set ℕ) = {2, 3} ∧
      Disjoint p₁.edgeSet p₂.edgeSet ∧
      p₁.edgeSet ∪ p₂.edgeSet = (blockGraph k).edgeSet := by
  sorry

/-- Lemma 7 (`lem:run`): Let `M` have port-block form (in particular, crossed or mirror form)
and let `p` be a Hamiltonian cycle of `L(F(k_L, k_R))` containing `M`. Then `E_L` forms one
contiguous stretch of `p` starting with one left port pair and ending with the other, with
middle edges at ports `4` and `5` just before and after; and the same holds for `E_R` with
ports `8` and `9`. -/
theorem lem_run (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
    (M : (familyGraph kL kR).lineGraph.Subgraph)
    (hform : IsPortBlockForm kL kR hkL hkR M)
    (v : (familyGraph kL kR).edgeSet) (p : (familyGraph kL kR).lineGraph.Walk v v)
    (hp : p.IsHamiltonianCycle) (hM : M.edgeSet ⊆ p.edgeSet) :
    (∃ (u : (familyGraph kL kR).edgeSet) (hu : u ∈ p.support)
       (e₁ e₂ e₃ e₄ b a : (familyGraph kL kR).edgeSet)
       (mid rest : List (familyGraph kL kR).edgeSet),
       (p.rotate u hu).support.dropLast = ([e₁, e₂] ++ mid ++ [e₃, e₄]) ++ (a :: rest ++ [b]) ∧
       (∀ e, e ∈ ([e₁, e₂] ++ mid ++ [e₃, e₄]) ↔ e ∈ leftSideEdges kL kR) ∧
       ({s(e₁, e₂), s(e₃, e₄)} : Set (Sym2 (familyGraph kL kR).edgeSet)) =
         {s(leftPortEdge0 kL kR hkL, leftPortEdge1 kL kR hkL),
          s(leftPortEdge2 kL kR hkL, leftPortEdge3 kL kR hkL)} ∧
       b ∈ middleEdgesSet kL kR ∧ a ∈ middleEdgesSet kL kR ∧
       ((FVert.portL0 ∈ (b : Sym2 (FVert kL kR)) ∧ FVert.portL1 ∈ (a : Sym2 (FVert kL kR))) ∨
        (FVert.portL1 ∈ (b : Sym2 (FVert kL kR)) ∧ FVert.portL0 ∈ (a : Sym2 (FVert kL kR))))) ∧
    (∃ (u : (familyGraph kL kR).edgeSet) (hu : u ∈ p.support)
       (e₁ e₂ e₃ e₄ b a : (familyGraph kL kR).edgeSet)
       (mid rest : List (familyGraph kL kR).edgeSet),
       (p.rotate u hu).support.dropLast = ([e₁, e₂] ++ mid ++ [e₃, e₄]) ++ (a :: rest ++ [b]) ∧
       (∀ e, e ∈ ([e₁, e₂] ++ mid ++ [e₃, e₄]) ↔ e ∈ rightSideEdges kL kR) ∧
       ({s(e₁, e₂), s(e₃, e₄)} : Set (Sym2 (familyGraph kL kR).edgeSet)) =
         {s(rightPortEdge0 kL kR hkR, rightPortEdge1 kL kR hkR),
          s(rightPortEdge2 kL kR hkR, rightPortEdge3 kL kR hkR)} ∧
       b ∈ middleEdgesSet kL kR ∧ a ∈ middleEdgesSet kL kR ∧
       ((FVert.portR0 ∈ (b : Sym2 (FVert kL kR)) ∧ FVert.portR1 ∈ (a : Sym2 (FVert kL kR))) ∨
        (FVert.portR1 ∈ (b : Sym2 (FVert kL kR)) ∧ FVert.portR0 ∈ (a : Sym2 (FVert kL kR))))) := by
  sorry

/-- Lemma 8 (`lem:middle`): For `k_L, k_R ≥ 4`, no Hamiltonian cycle of
`L(F(k_L, k_R))` contains a perfect matching of crossed or mirror form. -/
theorem lem_middle (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
    (M : (familyGraph kL kR).lineGraph.Subgraph)
    (hform : IsCrossedForm kL kR hkL hkR M ∨ IsMirrorForm kL kR hkL hkR M) :
    ¬ HamCycleContains M := by
  sorry

/-- Theorem 1 (`thm:Fn`): For all integers `k_L, k_R ≥ 4` with `n = k_L + k_R + 6`,
`F = F(k_L, k_R)` is simple, 4-regular, Hamiltonian, Eulerian, 4-edge-connected, has `2n` edges,
admits perfect matchings of both crossed and mirror form in `L(F)`, and no Hamiltonian cycle
of `L(F)` contains a perfect matching of crossed or mirror form (so `L(F)` lacks the PMH-property). -/
theorem thm_Fn (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR) :
    Fintype.card (FVert kL kR) = kL + kR + 6 ∧
    (familyGraph kL kR).IsRegularOfDegree 4 ∧
    (familyGraph kL kR).edgeFinset.card = 2 * (kL + kR + 6) ∧
    (familyGraph kL kR).IsHamiltonian ∧
    IsEulerianGraph (familyGraph kL kR) ∧
    (familyGraph kL kR).IsEdgeConnected 4 ∧
    (∃ M, IsCrossedForm kL kR hkL hkR M) ∧
    (∃ M, IsMirrorForm kL kR hkL hkR M) ∧
    (∀ M, (IsCrossedForm kL kR hkL hkR M ∨ IsMirrorForm kL kR hkL hkR M) → ¬ HamCycleContains M) ∧
    ¬ HasPMHProperty (familyGraph kL kR).lineGraph := by
  sorry

/-- Lemma 9 (`lem:cut`): Let `e, f` be distinct edges of `G` such that `G - {e, f}` has exactly
two connected components with vertex sets `X` and `Y`, and suppose `G[X]` and `G[Y]` both have
edges. Then every Hamiltonian cycle of `L(G)` consists of `e`, all edges of `G[X]` in one
stretch, `f`, and all edges of `G[Y]` in one stretch, in this cyclic order up to reversal. -/
theorem lem_cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e f : G.edgeSet) (hef : e ≠ f) (X Y : Set V)
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hcomp : ∀ u v : V,
      (G.deleteEdges {(e : Sym2 V), (f : Sym2 V)}).Reachable u v ↔
        (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y))
    (hXe : ∃ u ∈ X, ∃ v ∈ X, G.Adj u v)
    (hYe : ∃ u ∈ Y, ∃ v ∈ Y, G.Adj u v)
    (v : G.edgeSet) (p : G.lineGraph.Walk v v) (hp : p.IsHamiltonianCycle) :
    let q := p.rotate e (hp.mem_support e)
    ∃ q' : G.lineGraph.Walk e e, (q' = q ∨ q' = q.reverse) ∧
      ∃ sX sY : List G.edgeSet,
        q'.support.dropLast = [e] ++ sX ++ [f] ++ sY ∧
        (∀ x : G.edgeSet, x ∈ sX ↔ ∀ u ∈ (x : Sym2 V), u ∈ X) ∧
        (∀ y : G.edgeSet, y ∈ sY ↔ ∀ u ∈ (y : Sym2 V), u ∈ Y) := by
  sorry

/-- Theorem 2 (`thm:ring`): For every integer `r ≥ 5` not divisible by `4`, the ring `R_r` is
simple, `r`-regular, Hamiltonian, of even size, admits a hub-form perfect matching of `L(R_r)`,
no Hamiltonian cycle of `L(R_r)` contains a hub-form perfect matching (so `L(R_r)` lacks the
PMH-property), and when `r` is even `R_r` is also Eulerian. -/
theorem thm_ring (r : ℕ) (hr5 : 5 ≤ r) (hr4 : r % 4 ≠ 0) :
    (ringGraph r).IsRegularOfDegree r ∧
    (ringGraph r).IsHamiltonian ∧
    Even (ringGraph r).edgeFinset.card ∧
    (∃ M, IsHubForm r hr5 M) ∧
    (∀ M, IsHubForm r hr5 M → ¬ HamCycleContains M) ∧
    ¬ HasPMHProperty (ringGraph r).lineGraph ∧
    (Even r → IsEulerianGraph (ringGraph r)) := by
  sorry

/-- Corollary 3 (`cor:problems`): Problems 11 and 12 of Abreu et al. (EJC 2021) have the answer no:
- Problem 11: counterexamples exist for `r = 4` on every order `n ≥ 14`, and for every `r ≥ 5`
  not divisible by `4` there is a connected one of order greater than two;
- Problem 12: counterexamples exist (every `F(k_L, k_R)` with `k_L, k_R ≥ 4` and every `R_r`
  with `r ≥ 5`, `r` even, `4 ∤ r` is Eulerian, Hamiltonian, of even size, with `¬ HasPMHProperty L(G)`). -/
theorem cor_problems :
    (∀ n : ℕ, 14 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = n ∧ G.IsRegularOfDegree 4 ∧ G.IsHamiltonian ∧ IsEulerianGraph G ∧
        G.IsEdgeConnected 4 ∧ Even G.edgeFinset.card ∧ ¬ HasPMHProperty G.lineGraph) ∧
    (∀ r : ℕ, 5 ≤ r → r % 4 ≠ 0 →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        2 < Fintype.card V ∧ G.Connected ∧
        G.IsRegularOfDegree r ∧ G.IsHamiltonian ∧ Even G.edgeFinset.card ∧
        (Even r → IsEulerianGraph G) ∧ ¬ HasPMHProperty G.lineGraph) ∧
    (∀ kL kR : ℕ, 4 ≤ kL → 4 ≤ kR →
      (familyGraph kL kR).IsHamiltonian ∧ IsEulerianGraph (familyGraph kL kR) ∧
      Even (familyGraph kL kR).edgeFinset.card ∧
      ¬ HasPMHProperty (familyGraph kL kR).lineGraph) ∧
    (∀ r : ℕ, 5 ≤ r → Even r → r % 4 ≠ 0 →
      (ringGraph r).IsHamiltonian ∧ IsEulerianGraph (ringGraph r) ∧
      Even (ringGraph r).edgeFinset.card ∧
      ¬ HasPMHProperty (ringGraph r).lineGraph) := by
  sorry

/-- Proposition 4 (`prop:f14count`): For `F_14 = F(4, 4)`, the line graph `L(F_14)` has
exactly 353,280 perfect matchings; exactly 128 lie in no Hamiltonian cycle of `L(F_14)`, and
these are precisely the matchings of crossed form (64) and mirror form (64). -/
theorem prop_f14count :
    Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph // M.IsPerfectMatching } = 353280 ∧
    Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph //
      M.IsPerfectMatching ∧ ¬ HamCycleContains M } = 128 ∧
    Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph //
      IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } = 64 ∧
    Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph //
      IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } = 64 ∧
    ∀ M : (familyGraph 4 4).lineGraph.Subgraph, M.IsPerfectMatching →
      (¬ HamCycleContains M ↔
        IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M ∨
        IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M) := by
  sorry

end LineGraphPerfectMatchings
