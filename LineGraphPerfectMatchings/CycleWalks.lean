/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.Defs

/-!
# Hamiltonian Paths, Cycles, Edge-Connectivity, and Two-Edge Cuts (`LineGraphPerfectMatchings.CycleWalks`)

Reusable graph-walk machinery:
- `walkOfList`, `closedWalkOfList`: turn explicit vertex lists into Mathlib
  `Walk.IsHamiltonian` paths and `Walk.IsHamiltonianCycle` cycles with exact `edgeSet` formulas.
- `isEdgeConnected_four_of_two_hamCycles` & `isEulerian_of_two_hamCycles`: two edge-disjoint
  Hamiltonian cycles imply 4-edge-connectivity (and Eulerianity when covering all edges).
- Cyclic-order lemmas on `Walk.IsHamiltonianCycle` (`support.dropLast`, `reverse`, cyclic edges).
- `lem_cut` (Lemma 9) applies when deleting distinct edges `e, f` of a finite simple graph `G`
  leaves exactly two components with vertex sets `X, Y`, and both `G[X]` and `G[Y]` have edges.
  Starting at `e` and choosing the direction appropriately, every Hamiltonian cycle of `L(G)`
  visits `e`, all edges of `G[X]`, `f`, then all edges of `G[Y]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph

/-! ## Walks from vertex lists -/

/-- Build a walk along a non-empty adjacent vertex list `u :: L`. -/
def walkOfList {V : Type*} {G : SimpleGraph V} :
    (u : V) → (L : List V) → List.IsChain G.Adj (u :: L) →
      G.Walk u ((u :: L).getLast (List.cons_ne_nil u L))
  | _u, [], _ => Walk.nil
  | _u, v :: rest, h =>
      Walk.cons (List.isChain_cons_cons.mp h).1
        (walkOfList v rest (List.isChain_cons_cons.mp h).2)

theorem walkOfList_support {V : Type*} {G : SimpleGraph V} (u : V) (L : List V)
    (h : List.IsChain G.Adj (u :: L)) :
    (walkOfList u L h).support = u :: L := by
  induction L generalizing u with
  | nil => rfl
  | cons v rest ih =>
    simp [walkOfList, ih v (List.isChain_cons_cons.mp h).2]

theorem walkOfList_length {V : Type*} {G : SimpleGraph V} (u : V) (L : List V)
    (h : List.IsChain G.Adj (u :: L)) :
    (walkOfList u L h).length = L.length := by
  induction L generalizing u with
  | nil => rfl
  | cons v rest ih =>
    simp [walkOfList, ih v (List.isChain_cons_cons.mp h).2]

/-- Edge list of a non-empty vertex list `u :: L`. -/
def listEdges {V : Type*} : V → List V → List (Sym2 V)
  | _, [] => []
  | u, v :: rest => s(u, v) :: listEdges v rest

theorem listEdges_length {V : Type*} (u : V) (L : List V) :
    (listEdges u L).length = L.length := by
  induction L generalizing u with
  | nil => rfl
  | cons v rest ih => simp [listEdges, ih v]

theorem walkOfList_edges {V : Type*} {G : SimpleGraph V} (u : V) (L : List V)
    (h : List.IsChain G.Adj (u :: L)) :
    (walkOfList u L h).edges = listEdges u L := by
  induction L generalizing u with
  | nil => rfl
  | cons v rest ih =>
    simp [walkOfList, listEdges, ih v (List.isChain_cons_cons.mp h).2]

theorem mem_listEdges_iff {V : Type*} (u : V) (L : List V) (e : Sym2 V) :
    e ∈ listEdges u L ↔
      ∃ (i : ℕ) (hi : i + 1 < (u :: L).length),
        e = s((u :: L)[i]'(by omega), (u :: L)[i + 1]'hi) := by
  induction L generalizing u with
  | nil =>
    simp [listEdges]
  | cons v rest ih =>
    simp only [listEdges, List.mem_cons, ih v]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, rfl⟩
    · rintro ⟨i, hi, he⟩
      cases i with
      | zero => left; simpa using he
      | succ j =>
        right
        exact ⟨j, by simpa using Nat.lt_of_succ_lt_succ hi, by simpa using he⟩

/-- Build a Hamiltonian path from a vertex list `u :: L` visiting every vertex once. -/
theorem walkOfList_isHamiltonian {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u : V) (L : List V) (hchain : List.IsChain G.Adj (u :: L))
    (hnodup : (u :: L).Nodup) (hmem : ∀ v : V, v ∈ u :: L) :
    (walkOfList u L hchain).IsHamiltonian := by
  intro v
  rw [walkOfList_support]
  exact List.count_eq_one_of_mem hnodup (hmem v)

/-- Build a closed walk from a cyclic vertex list `u :: L` whose last element is adjacent to `u`. -/
def closedWalkOfList {V : Type*} {G : SimpleGraph V}
    (u : V) (L : List V) (hchain : List.IsChain G.Adj (u :: (L ++ [u]))) :
    G.Walk u u :=
  (walkOfList u (L ++ [u]) hchain).copy rfl (by simp)

theorem closedWalkOfList_support {V : Type*} {G : SimpleGraph V}
    (u : V) (L : List V) (hchain : List.IsChain G.Adj (u :: (L ++ [u]))) :
    (closedWalkOfList u L hchain).support = u :: (L ++ [u]) := by
  simp [closedWalkOfList, walkOfList_support]

theorem closedWalkOfList_edges {V : Type*} {G : SimpleGraph V}
    (u : V) (L : List V) (hchain : List.IsChain G.Adj (u :: (L ++ [u]))) :
    (closedWalkOfList u L hchain).edges = listEdges u (L ++ [u]) := by
  simp [closedWalkOfList, walkOfList_edges]

theorem listEdges_nodup_of_cycle {V : Type*} (u : V) (L : List V)
    (hlen : 2 ≤ L.length) (hnodup : (u :: L).Nodup) :
    (listEdges u (L ++ [u])).Nodup := by
  have hnodup_get : ∀ i j : ℕ, (hi : i < (u :: L).length) → (hj : j < (u :: L).length) →
      (u :: L)[i]'hi = (u :: L)[j]'hj → i = j := by
    intro i j hi hj heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfin := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact Fin.ext_iff.mp hfin
  let A := u :: (L ++ [u])
  have hA_len : A.length = L.length + 2 := by simp [A]
  have hA_eq_uL : ∀ i (hi : i < (u :: L).length),
      A[i]'(by simp [A]; simp at hi; omega) = (u :: L)[i]'hi := by
    intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      simp only [A, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simpa using hi)]
  have hA_last : A[L.length + 1]'(by omega) = (u :: L)[0]'(by simp) := by
    simp [A]
  have hget_edge : ∀ (x : V) (xs : List V) (k : ℕ) (hk : k < xs.length),
      (listEdges x xs)[k]'(by rw [listEdges_length]; exact hk) =
      s((x :: xs)[k]'(by simp; omega), (x :: xs)[k + 1]'(by simp; omega)) := by
    intro x xs
    induction xs generalizing x with
    | nil => intro k hk; simp at hk
    | cons y ys ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ m => simpa [listEdges] using ih y m (by simpa using hk)
  have hlist_eq : listEdges u (L ++ [u]) =
      (List.range (L.length + 1)).attach.map fun ⟨i, hi⟩ =>
        s(A[i]'(by simp at hi; omega), A[i + 1]'(by simp at hi; omega)) := by
    refine List.ext_getElem ?_ ?_
    · simp [listEdges_length]
    · intro i _ hi2
      have hi_lt : i < L.length + 1 := by simpa using hi2
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range]
      exact hget_edge u (L ++ [u]) i (by simpa using hi_lt)
  rw [hlist_eq]
  rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr List.nodup_range)]
  intro ⟨i, hi⟩ _ ⟨j, hj⟩ _ heq
  simp only [List.mem_range] at hi hj
  ext
  simp only [Sym2.eq_iff] at heq
  have hi_uL : A[i]'(by omega) = (u :: L)[i]'(by simp; omega) := hA_eq_uL i (by simp; omega)
  have hj_uL : A[j]'(by omega) = (u :: L)[j]'(by simp; omega) := hA_eq_uL j (by simp; omega)
  rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
  · rw [hi_uL, hj_uL] at ha
    exact hnodup_get i j (by simp; omega) (by simp; omega) ha
  · by_cases hi1 : i + 1 = L.length + 1 <;> by_cases hj1 : j + 1 = L.length + 1
    · dsimp; omega
    · have ha' : (u :: L)[i]'(by simp; omega) = (u :: L)[j + 1]'(by simp; omega) := by
        rw [← hi_uL, ← hA_eq_uL (j + 1) (by simp; omega)]; exact ha
      have hb' : (u :: L)[0]'(by simp) = (u :: L)[j]'(by simp; omega) := by
        rw [← hA_last, ← hj_uL]; simpa [hi1] using hb
      have h1 := hnodup_get i (j + 1) (by simp; omega) (by simp; omega) ha'
      have h2 := hnodup_get 0 j (by simp) (by simp; omega) hb'
      omega
    · have ha' : (u :: L)[i]'(by simp; omega) = (u :: L)[0]'(by simp) := by
        rw [← hi_uL, ← hA_last]; simpa [hj1] using ha
      have hb' : (u :: L)[i + 1]'(by simp; omega) = (u :: L)[j]'(by simp; omega) := by
        rw [← hA_eq_uL (i + 1) (by simp; omega), ← hj_uL]; exact hb
      have h1 := hnodup_get i 0 (by simp; omega) (by simp) ha'
      have h2 := hnodup_get (i + 1) j (by simp; omega) (by simp; omega) hb'
      omega
    · have ha' : (u :: L)[i]'(by simp; omega) = (u :: L)[j + 1]'(by simp; omega) := by
        rw [← hi_uL, ← hA_eq_uL (j + 1) (by simp; omega)]; exact ha
      have hb' : (u :: L)[i + 1]'(by simp; omega) = (u :: L)[j]'(by simp; omega) := by
        rw [← hA_eq_uL (i + 1) (by simp; omega), ← hj_uL]; exact hb
      have h1 := hnodup_get i (j + 1) (by simp; omega) (by simp; omega) ha'
      have h2 := hnodup_get (i + 1) j (by simp; omega) (by simp; omega) hb'
      omega

/-- Build a Hamiltonian cycle from a cyclic vertex list `u :: L` (`L.length ≥ 2`, so `≥ 3`
vertices) visiting every vertex once. -/
theorem closedWalkOfList_isHamiltonianCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u : V) (L : List V) (hlen : 2 ≤ L.length)
    (hchain : List.IsChain G.Adj (u :: (L ++ [u])))
    (hnodup : (u :: L).Nodup) (hmem : ∀ v : V, v ∈ u :: L) :
    (closedWalkOfList u L hchain).IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  have htail : (closedWalkOfList u L hchain).support.tail = L ++ [u] := by
    rw [closedWalkOfList_support]; rfl
  have htail_perm : (L ++ [u]).Perm (u :: L) := List.perm_append_singleton u L
  have htail_nodup : (L ++ [u]).Nodup := htail_perm.nodup_iff.mpr hnodup
  refine ⟨?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Walk.isTrail_def, closedWalkOfList_edges]
      exact listEdges_nodup_of_cycle u L hlen hnodup
    · intro hnil
      have hsupp := closedWalkOfList_support u L hchain
      rw [hnil] at hsupp
      have hlen_eq := congrArg List.length hsupp
      simp at hlen_eq
    · rw [htail]; exact htail_nodup
  · intro v
    rw [htail, htail_perm.count_eq]
    exact List.count_eq_one_of_mem hnodup (hmem v)

/-! ## Two edge-disjoint Hamiltonian cycles give 4-edge-connectivity

If the cycles start at the same vertex and together cover all edges, concatenating them
gives an Eulerian circuit. -/

theorem edgeSet_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v a : V} (c : G.Walk v v) (ha : a ∈ c.support) :
    (c.rotate a ha).edgeSet = c.edgeSet := by
  have hspec : (c.takeUntil a ha).append (c.dropUntil a ha) = c := Walk.take_spec c ha
  ext e
  simp only [Walk.rotate, Walk.mem_edgeSet, Walk.edges_append, List.mem_append]
  have h2 : e ∈ c.edges ↔ e ∈ (c.takeUntil a ha).edges ∨ e ∈ (c.dropUntil a ha).edges := by
    conv_lhs => rw [← hspec]
    rw [Walk.edges_append, List.mem_append]
  tauto

/-- A walk from `a ∈ X` to `b ∉ X` contains an edge crossing between `X` and `Xᶜ`. -/
theorem exists_crossing_edge_of_walk {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (X : Set V) (ha : a ∈ X) (hb : b ∉ X) :
    ∃ x ∈ X, ∃ y ∉ X, s(x, y) ∈ p.edges := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w huv rest ih =>
    by_cases hv : v ∈ X
    · obtain ⟨x, hx, y, hy, he⟩ := ih hv hb
      exact ⟨x, hx, y, hy, List.mem_cons_of_mem _ he⟩
    · exact ⟨u, ha, v, hv, List.mem_cons_self⟩

/-- Every Hamiltonian cycle crosses any nontrivial vertex cut `(X, Xᶜ)` in at least 2 edges. -/
theorem two_crossing_edges_of_hamCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} (c : G.Walk v v) (hc : c.IsHamiltonianCycle) (X : Set V)
    {a b : V} (ha : a ∈ X) (hb : b ∉ X) :
    ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ e₁ ∈ c.edgeSet ∧ e₂ ∈ c.edgeSet ∧
      (∃ x ∈ X, ∃ y ∉ X, e₁ = s(x, y)) ∧
      (∃ x ∈ X, ∃ y ∉ X, e₂ = s(x, y)) := by
  let c' := c.rotate a (hc.mem_support a)
  have hc' : c'.IsHamiltonianCycle := hc.rotate (hc.mem_support a)
  have hc'_edges : c'.edgeSet = c.edgeSet := edgeSet_rotate c (hc.mem_support a)
  have hb_mem : b ∈ c'.support := hc'.mem_support b
  let p₁ := c'.takeUntil b hb_mem
  let p₂ := c'.dropUntil b hb_mem
  have hspec : p₁.append p₂ = c' := Walk.take_spec c' hb_mem
  have hnodup : (p₁.edges ++ p₂.edges).Nodup := by
    rw [← Walk.edges_append, hspec]
    exact hc'.isCycle.isTrail.edges_nodup
  obtain ⟨x₁, hx₁, y₁, hy₁, he₁⟩ := exists_crossing_edge_of_walk p₁ X ha hb
  obtain ⟨x₂, hx₂, y₂, hy₂, he₂⟩ := exists_crossing_edge_of_walk p₂.reverse X ha hb
  have he₂' : s(x₂, y₂) ∈ p₂.edges := by
    simpa [Walk.edges_reverse] using he₂
  have hne : s(x₁, y₁) ≠ s(x₂, y₂) := by
    intro heq
    have hdisj := (List.nodup_append.mp hnodup).2.2
    exact hdisj _ he₁ _ he₂' heq
  have h1_in : s(x₁, y₁) ∈ c.edgeSet := by
    rw [← hc'_edges, Walk.mem_edgeSet, ← hspec, Walk.edges_append]
    exact List.mem_append_left _ he₁
  have h2_in : s(x₂, y₂) ∈ c.edgeSet := by
    rw [← hc'_edges, Walk.mem_edgeSet, ← hspec, Walk.edges_append]
    exact List.mem_append_right _ he₂'
  exact ⟨s(x₁, y₁), s(x₂, y₂), hne, h1_in, h2_in, ⟨x₁, hx₁, y₁, hy₁, rfl⟩, ⟨x₂, hx₂, y₂, hy₂, rfl⟩⟩

/-- Two edge-disjoint Hamiltonian cycles imply `G.IsEdgeConnected 4`. -/
theorem isEdgeConnected_four_of_two_hamCycles {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₁ v₂ : V} (h₁ : G.Walk v₁ v₁) (h₂ : G.Walk v₂ v₂)
    (hh₁ : h₁.IsHamiltonianCycle) (hh₂ : h₂.IsHamiltonianCycle)
    (hdisj : Disjoint h₁.edgeSet h₂.edgeSet) :
    G.IsEdgeConnected 4 := by
  rw [SimpleGraph.isEdgeConnected_iff]
  intro s hs a b
  by_contra hnot
  let G' := G.deleteEdges s
  let X : Set V := { z | G'.Reachable a z }
  have ha : a ∈ X := Reachable.refl a
  have hb : b ∉ X := hnot
  obtain ⟨e₁, e₂, h12, he₁, he₂, ⟨x₁, hx₁, y₁, hy₁, rfl⟩, ⟨x₂, hx₂, y₂, hy₂, rfl⟩⟩ :=
    two_crossing_edges_of_hamCycle h₁ hh₁ X ha hb
  obtain ⟨e₃, e₄, h34, he₃, he₄, ⟨x₃, hx₃, y₃, hy₃, rfl⟩, ⟨x₄, hx₄, y₄, hy₄, rfl⟩⟩ :=
    two_crossing_edges_of_hamCycle h₂ hh₂ X ha hb
  have hcut_sub : ∀ x ∈ X, ∀ y ∉ X, s(x, y) ∈ G.edgeSet → s(x, y) ∈ s := by
    intro x hx y hy hedge
    by_contra hns
    have hadj' : G'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hedge, hns⟩
    exact hy (hx.trans hadj'.reachable)
  have hs1 : s(x₁, y₁) ∈ s := hcut_sub x₁ hx₁ y₁ hy₁ (h₁.edgeSet_subset_edgeSet he₁)
  have hs2 : s(x₂, y₂) ∈ s := hcut_sub x₂ hx₂ y₂ hy₂ (h₁.edgeSet_subset_edgeSet he₂)
  have hs3 : s(x₃, y₃) ∈ s := hcut_sub x₃ hx₃ y₃ hy₃ (h₂.edgeSet_subset_edgeSet he₃)
  have hs4 : s(x₄, y₄) ∈ s := hcut_sub x₄ hx₄ y₄ hy₄ (h₂.edgeSet_subset_edgeSet he₄)
  have h13 : s(x₁, y₁) ≠ s(x₃, y₃) := fun h => Set.disjoint_left.mp hdisj he₁ (h ▸ he₃)
  have h14 : s(x₁, y₁) ≠ s(x₄, y₄) := fun h => Set.disjoint_left.mp hdisj he₁ (h ▸ he₄)
  have h23 : s(x₂, y₂) ≠ s(x₃, y₃) := fun h => Set.disjoint_left.mp hdisj he₂ (h ▸ he₃)
  have h24 : s(x₂, y₂) ≠ s(x₄, y₄) := fun h => Set.disjoint_left.mp hdisj he₂ (h ▸ he₄)
  let T : Finset (Sym2 V) := {s(x₁, y₁), s(x₂, y₂), s(x₃, y₃), s(x₄, y₄)}
  have hT_card : T.card = 4 := by
    simp only [T, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, h12, h13, h14, h23, h24, h34, not_false_eq_true, and_self]
  have hT_sub : (T : Set (Sym2 V)) ⊆ s := by
    intro e he
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hle : (4 : ℕ∞) ≤ s.encard := by
    have h1 := Set.encard_le_encard hT_sub
    rw [Set.encard_coe_eq_coe_finsetCard, hT_card] at h1
    exact h1
  exact not_le_of_gt hs hle

/-- Two edge-disjoint Hamiltonian cycles covering all edges of `G` give an Eulerian circuit. -/
theorem isEulerian_of_two_hamCycles {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} (h₁ h₂ : G.Walk v v)
    (hh₁ : h₁.IsHamiltonianCycle) (hh₂ : h₂.IsHamiltonianCycle)
    (hdisj : Disjoint h₁.edgeSet h₂.edgeSet)
    (hcov : h₁.edgeSet ∪ h₂.edgeSet = G.edgeSet) :
    IsEulerianGraph G := by
  refine ⟨v, h₁.append h₂, ?_⟩
  have htrail : (h₁.append h₂).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨hh₁.isCycle.isTrail.edges_nodup, hh₂.isCycle.isTrail.edges_nodup, ?_⟩
    intro e he₁ e' he₂ heq
    subst heq
    exact Set.disjoint_left.mp hdisj (by simpa [Walk.mem_edgeSet] using he₁)
      (by simpa [Walk.mem_edgeSet] using he₂)
  rw [htrail.isEulerian_iff, Walk.edgeSet_append, hcov]

/-! ## Cyclic vertex lists of Hamiltonian cycles -/

theorem support_eq_dropLast_append_singleton {V : Type*} {G : SimpleGraph V}
    {v : V} (p : G.Walk v v) :
    p.support = p.support.dropLast ++ [v] := by
  have hne : p.support ≠ [] := Walk.support_ne_nil p
  have hlast : p.support.getLast hne = v := Walk.getLast_support p
  conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]

theorem support_eq_cons_tail {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

theorem hamCycle_dropLast_nodup {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : p.IsHamiltonianCycle) :
    p.support.dropLast.Nodup := by
  have hcons : p.support = v :: p.support.tail := support_eq_cons_tail p
  have happ : p.support = p.support.dropLast ++ [v] := support_eq_dropLast_append_singleton p
  have h1 : (p.support.dropLast ++ [v]).Perm (v :: p.support.dropLast) :=
    List.perm_append_singleton v p.support.dropLast
  have h2 : (v :: p.support.dropLast).Perm (v :: p.support.tail) := by
    calc
      (v :: p.support.dropLast).Perm (p.support.dropLast ++ [v]) := h1.symm
      _ = p.support := happ.symm
      _ = v :: p.support.tail := hcons
  have hperm : p.support.dropLast.Perm p.support.tail := (List.perm_cons v).mp h2
  exact hperm.nodup_iff.mpr hp.isCycle.support_nodup

theorem hamCycle_mem_dropLast {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : p.IsHamiltonianCycle) (w : V) :
    w ∈ p.support.dropLast := by
  have hmem := hp.mem_support w
  rw [support_eq_dropLast_append_singleton p, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with h | hwv
  · exact h
  · rw [hwv]
    have hne : p.support.dropLast ≠ [] := by
      intro hemp
      have hlen := congrArg List.length (support_eq_dropLast_append_singleton p)
      rw [hemp] at hlen
      simp only [List.nil_append, List.length_singleton, Walk.length_support] at hlen
      have h3 := hp.isCycle.three_le_length
      omega
    have hhead : p.support.dropLast.head hne = v := by
      have h1 := congrArg List.head? (support_eq_dropLast_append_singleton p)
      rw [List.head?_append_of_ne_nil _ hne] at h1
      have h2 : p.support.head? = some v := by
        rw [support_eq_cons_tail p]; rfl
      rw [h2, List.head?_eq_some_head hne] at h1
      exact Option.some.inj h1.symm
    have hmem_hd : p.support.dropLast.head hne ∈ p.support.dropLast := List.head_mem hne
    rw [hhead] at hmem_hd
    exact hmem_hd

theorem hamCycle_dropLast_head {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : p.IsHamiltonianCycle) :
    ∃ tail : List V, p.support.dropLast = v :: tail := by
  have hne : p.support.dropLast ≠ [] := by
    intro hemp
    have hlen := congrArg List.length (support_eq_dropLast_append_singleton p)
    rw [hemp] at hlen
    simp only [List.nil_append, List.length_singleton, Walk.length_support] at hlen
    have h3 := hp.isCycle.three_le_length
    omega
  cases h : p.support.dropLast with
  | nil => exact (hne h).elim
  | cons a tail =>
    have h1 := congrArg List.head? (support_eq_dropLast_append_singleton p)
    rw [h] at h1
    have h2 : p.support.head? = some v := by
      rw [support_eq_cons_tail p]; rfl
    rw [h2] at h1
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
    subst h1
    exact ⟨tail, rfl⟩

theorem hamCycle_isChain_support {V : Type*} {G : SimpleGraph V}
    {v : V} (p : G.Walk v v) :
    List.IsChain G.Adj (p.support.dropLast ++ [v]) := by
  rw [← support_eq_dropLast_append_singleton p]
  exact p.isChain_adj_support

theorem hamCycle_reverse_dropLast {V : Type*} {G : SimpleGraph V}
    {v : V} (p : G.Walk v v) (tail : List V) (h : p.support.dropLast = v :: tail) :
    p.reverse.support.dropLast = v :: tail.reverse := by
  have h1 : p.support = (v :: tail) ++ [v] := by
    rw [support_eq_dropLast_append_singleton p, h]
  have h2 : p.reverse.support = (v :: tail.reverse) ++ [v] := by
    rw [Walk.support_reverse, h1]
    simp [List.reverse_append]
  have h3 : p.reverse.support.dropLast ++ [v] = (v :: tail.reverse) ++ [v] := by
    rw [← support_eq_dropLast_append_singleton p.reverse, h2]
  exact List.append_inj_left' h3 rfl

/-! ## Proof of Lemma 9 (`lem:cut`) -/

private theorem edge_has_end {V : Type*} (e : Sym2 V) : ∃ v : V, v ∈ e :=
  Sym2.ind (fun u _ => ⟨u, Sym2.mem_mk_left u _⟩) e

/-- If a list `s` is a chain in `G.lineGraph` where every element lies in `G[X]` or `G[Y]`
with `Disjoint X Y`, then either every element lies in `G[X]` or every element lies in `G[Y]`. -/
private theorem lineGraph_chain_same_side {V : Type*} {G : SimpleGraph V}
    (X Y : Set V) (hdisj : Disjoint X Y) :
    ∀ s : List G.edgeSet,
      List.IsChain G.lineGraph.Adj s →
      (∀ z ∈ s, (∀ u ∈ (z : Sym2 V), u ∈ X) ∨ (∀ u ∈ (z : Sym2 V), u ∈ Y)) →
      (∀ z ∈ s, ∀ u ∈ (z : Sym2 V), u ∈ X) ∨ (∀ z ∈ s, ∀ u ∈ (z : Sym2 V), u ∈ Y)
  | [], _, _ => Or.inl (by simp)
  | [a], _, hXY => by
      rcases hXY a List.mem_cons_self with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
  | a :: b :: rest, hch, hXY => by
      have hab : G.lineGraph.Adj a b := (List.isChain_cons_cons.mp hch).1
      have hrest_ch : List.IsChain G.lineGraph.Adj (b :: rest) := (List.isChain_cons_cons.mp hch).2
      have hih := lineGraph_chain_same_side X Y hdisj (b :: rest) hrest_ch
        (fun z hz => hXY z (List.mem_cons_of_mem _ hz))
      rw [SimpleGraph.lineGraph_adj_iff_exists] at hab
      obtain ⟨_, w, hwa, hwb⟩ := hab
      rcases hih with hX | hY
      · left
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · rcases hXY z List.mem_cons_self with hza | hzb
          · exact hza
          · exfalso
            exact Set.disjoint_left.mp hdisj (hX b List.mem_cons_self w hwb) (hzb w hwa)
        · exact hX z hz'
      · right
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · rcases hXY z List.mem_cons_self with hza | hzb
          · exfalso
            exact Set.disjoint_left.mp hdisj (hza w hwa) (hY b List.mem_cons_self w hwb)
          · exact hzb
        · exact hY z hz'

/-- Lemma 9 (`lem:cut`): Across a two-edge cut `{e, f}` whose deletion splits `G` into exactly
two components `X` and `Y` (both containing edges), every Hamiltonian cycle of `L(G)` consists
of `e`, all edges of `G[X]` in one stretch, `f`, and all edges of `G[Y]` in one stretch (up to
reversal). -/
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
  intro q
  have _ := hXne
  have _ := hYne
  have hq : q.IsHamiltonianCycle := hp.rotate (hp.mem_support e)
  obtain ⟨tail, hq_dl⟩ := hamCycle_dropLast_head hq
  have hnodup : (e :: tail).Nodup := hq_dl ▸ hamCycle_dropLast_nodup hq
  have hf_mem : f ∈ tail := by
    have hf_all := hamCycle_mem_dropLast hq f
    rw [hq_dl, List.mem_cons] at hf_all
    exact hf_all.resolve_left hef.symm
  obtain ⟨s₁, s₂, htail_eq⟩ := List.append_of_mem hf_mem
  have hdl_eq : q.support.dropLast = [e] ++ s₁ ++ [f] ++ s₂ := by
    rw [hq_dl, htail_eq]; simp [List.cons_append]
  have hchain_all : List.IsChain G.lineGraph.Adj (([e] ++ s₁ ++ [f] ++ s₂) ++ [e]) := by
    rw [← hdl_eq]
    exact hamCycle_isChain_support q
  -- Every edge other than `e, f` has both ends in `X` or both ends in `Y`
  have hside_other : ∀ z : G.edgeSet, z ≠ e → z ≠ f →
      (∀ u ∈ (z : Sym2 V), u ∈ X) ∨ (∀ u ∈ (z : Sym2 V), u ∈ Y) := by
    intro z hze hzf
    rcases z with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      have hab' : (G.deleteEdges {(e : Sym2 V), (f : Sym2 V)}).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hz, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hze (Subtype.ext h), fun h => hzf (Subtype.ext h)⟩
      have hreach := (hcomp a b).mp hab'.reachable
      rcases hreach with ⟨haX, hbX⟩ | ⟨haY, hbY⟩
      · left; intro u hu; rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
      · right; intro u hu; rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
  -- Extract chains for `s₁` and `s₂`
  have hch_s1 : List.IsChain G.lineGraph.Adj s₁ := by
    have h1 : List.IsChain G.lineGraph.Adj (e :: (s₁ ++ (f :: (s₂ ++ [e])))) := by
      simpa [List.append_assoc] using hchain_all
    have h2 : List.IsChain G.lineGraph.Adj (s₁ ++ (f :: (s₂ ++ [e]))) :=
      List.IsChain.tail h1
    exact (List.isChain_append.mp h2).1
  have hch_s2 : List.IsChain G.lineGraph.Adj s₂ := by
    have h1 : List.IsChain G.lineGraph.Adj (([e] ++ s₁ ++ [f]) ++ (s₂ ++ [e])) := by
      simpa [List.append_assoc] using hchain_all
    have h2 : List.IsChain G.lineGraph.Adj (s₂ ++ [e]) := (List.isChain_append.mp h1).2.1
    exact (List.isChain_append.mp h2).1
  have hs1_ne : ∀ z ∈ s₁, z ≠ e ∧ z ≠ f := by
    intro z hz
    have hnd := hnodup
    rw [htail_eq] at hnd
    have hne_e : z ≠ e := fun h => by
      have hnot := (List.nodup_cons.mp hnd).1
      exact hnot (h ▸ List.mem_append_left _ hz)
    have hne_f : z ≠ f := fun h => by
      have hnd2 := (List.nodup_cons.mp hnd).2
      rw [List.nodup_append] at hnd2
      exact hnd2.2.2 z hz f List.mem_cons_self h
    exact ⟨hne_e, hne_f⟩
  have hs2_ne : ∀ z ∈ s₂, z ≠ e ∧ z ≠ f := by
    intro z hz
    have hnd := hnodup
    rw [htail_eq] at hnd
    have hne_e : z ≠ e := fun h => by
      have hnot := (List.nodup_cons.mp hnd).1
      exact hnot (h ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have hne_f : z ≠ f := fun h => by
      have hnd2 := (List.nodup_cons.mp hnd).2
      have hnd3 := (List.nodup_append.mp hnd2).2.1
      exact (List.nodup_cons.mp hnd3).1 (h ▸ hz)
    exact ⟨hne_e, hne_f⟩
  have hs1_side := lineGraph_chain_same_side X Y hdisj s₁ hch_s1
    (fun z hz => hside_other z (hs1_ne z hz).1 (hs1_ne z hz).2)
  have hs2_side := lineGraph_chain_same_side X Y hdisj s₂ hch_s2
    (fun z hz => hside_other z (hs2_ne z hz).1 (hs2_ne z hz).2)
  have hnot_adj_XY : ∀ z₁ z₂ : G.edgeSet,
      (∀ u ∈ (z₁ : Sym2 V), u ∈ X) → (∀ u ∈ (z₂ : Sym2 V), u ∈ Y) → ¬ G.lineGraph.Adj z₁ z₂ := by
    intro z₁ z₂ h1 h2 hadj
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
    obtain ⟨_, w, hw1, hw2⟩ := hadj
    exact Set.disjoint_left.mp hdisj (h1 w hw1) (h2 w hw2)
  obtain ⟨ux, huxX, vx, hvxX, huxvx⟩ := hXe
  obtain ⟨uy, huyY, vy, hvyY, huyvy⟩ := hYe
  let eX : G.edgeSet := ⟨s(ux, vx), huxvx⟩
  let eY : G.edgeSet := ⟨s(uy, vy), huyvy⟩
  have heX_X : ∀ u ∈ (eX : Sym2 V), u ∈ X := by
    intro u hu; simp only [eX, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
  have heY_Y : ∀ u ∈ (eY : Sym2 V), u ∈ Y := by
    intro u hu; simp only [eY, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
  have htwo_cross : ∀ z : G.edgeSet, z = e ∨ z = f →
      (∃ u ∈ (z : Sym2 V), u ∈ X) ∧ (∃ u ∈ (z : Sym2 V), u ∈ Y) := by
    let SX : Set G.edgeSet := { z | ∀ u ∈ (z : Sym2 V), u ∈ X }
    let SY : Set G.edgeSet := { z | ∀ u ∈ (z : Sym2 V), u ∈ Y }
    have hnot_in_union : ∀ z : G.edgeSet, z ∉ SX → z ∉ SY →
        (∃ u ∈ (z : Sym2 V), u ∈ X) ∧ (∃ u ∈ (z : Sym2 V), u ∈ Y) := by
      intro z hnx hny
      have hnx' : ∃ u ∈ (z : Sym2 V), u ∉ X := by
        by_contra h; exact hnx (fun u hu => by by_contra hu'; exact h ⟨u, hu, hu'⟩)
      have hny' : ∃ u ∈ (z : Sym2 V), u ∉ Y := by
        by_contra h; exact hny (fun u hu => by by_contra hu'; exact h ⟨u, hu, hu'⟩)
      obtain ⟨u₁, hu₁z, hu₁nX⟩ := hnx'
      obtain ⟨u₂, hu₂z, hu₂nY⟩ := hny'
      have hu₁Y : u₁ ∈ Y := by
        have : u₁ ∈ X ∪ Y := huniv.symm ▸ Set.mem_univ u₁
        exact this.resolve_left hu₁nX
      have hu₂X : u₂ ∈ X := by
        have : u₂ ∈ X ∪ Y := huniv.symm ▸ Set.mem_univ u₂
        exact this.resolve_right hu₂nY
      exact ⟨⟨u₂, hu₂z, hu₂X⟩, ⟨u₁, hu₁z, hu₁Y⟩⟩
    let r := p.rotate eX (hp.mem_support eX)
    have hr : r.IsHamiltonianCycle := hp.rotate (hp.mem_support eX)
    have heY_r : eY ∈ r.support := hr.mem_support eY
    let w₁ := r.takeUntil eY heY_r
    let w₂ := r.dropUntil eY heY_r
    have hw_spec : w₁.append w₂ = r := Walk.take_spec r heY_r
    have hwalk_mid : ∀ {a b : G.edgeSet} (w : G.lineGraph.Walk a b),
        a ∈ SX → b ∈ SY → ∃ c ∈ w.support, c ∉ SX ∧ c ∉ SY := by
      intro a b w ha hb
      induction w with
      | @nil a₀ =>
        rcases edge_has_end (a₀ : Sym2 V) with ⟨u, hu⟩
        exact (Set.disjoint_left.mp hdisj (ha u hu) (hb u hu)).elim
      | @cons x y z hxy rest ih =>
        by_cases hyX : y ∈ SX
        · obtain ⟨c, hc, h1, h2⟩ := ih hyX hb
          exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩
        · by_cases hyY : y ∈ SY
          · exact (hnot_adj_XY x y ha hyY hxy).elim
          · exact ⟨y, List.mem_cons_of_mem _ (Walk.start_mem_support rest), hyX, hyY⟩
    obtain ⟨c₁, hc₁_supp, hc₁nX, hc₁nY⟩ := hwalk_mid w₁ heX_X heY_Y
    obtain ⟨c₂, hc₂_supp, hc₂nX, hc₂nY⟩ := hwalk_mid w₂.reverse heX_X heY_Y
    have hc₂_supp' : c₂ ∈ w₂.support := by simpa [Walk.support_reverse] using hc₂_supp
    have hc₁_ne : c₁ ≠ eX ∧ c₁ ≠ eY := ⟨fun h => hc₁nX (h ▸ heX_X), fun h => hc₁nY (h ▸ heY_Y)⟩
    have hc₁_ne_c₂ : c₁ ≠ c₂ := by
      intro heq
      have hc₁_w1t : c₁ ∈ w₁.support.tail := by
        have h1 : w₁.support = eX :: w₁.support.tail := support_eq_cons_tail w₁
        rw [h1, List.mem_cons] at hc₁_supp
        exact hc₁_supp.resolve_left hc₁_ne.1
      have hc₂_w2t : c₂ ∈ w₂.support.tail := by
        have h2 : w₂.support = eY :: w₂.support.tail := support_eq_cons_tail w₂
        rw [h2, List.mem_cons] at hc₂_supp'
        exact hc₂_supp'.resolve_left (heq ▸ hc₁_ne.2)
      have hrt : r.support.tail = w₁.support.tail ++ w₂.support.tail := by
        have hsupp : r.support = w₁.support ++ w₂.support.tail := by
          rw [← hw_spec, Walk.support_append]
        rw [hsupp, support_eq_cons_tail w₁]
        rfl
      have hnd := hr.isCycle.support_nodup
      rw [hrt, List.nodup_append] at hnd
      exact hnd.2.2 c₁ hc₁_w1t c₂ hc₂_w2t heq
    have hc₁_ef : c₁ = e ∨ c₁ = f := by
      by_contra hnot
      have h1 : c₁ ≠ e := fun h => hnot (Or.inl h)
      have h2 : c₁ ≠ f := fun h => hnot (Or.inr h)
      rcases hside_other c₁ h1 h2 with h | h
      · exact hc₁nX h
      · exact hc₁nY h
    have hc₂_ef : c₂ = e ∨ c₂ = f := by
      by_contra hnot
      have h1 : c₂ ≠ e := fun h => hnot (Or.inl h)
      have h2 : c₂ ≠ f := fun h => hnot (Or.inr h)
      rcases hside_other c₂ h1 h2 with h | h
      · exact hc₂nX h
      · exact hc₂nY h
    intro z hz
    rcases hc₁_ef with hc1e | hc1f <;> rcases hc₂_ef with hc2e | hc2f
    · exact (hc₁_ne_c₂ (hc1e.trans hc2e.symm)).elim
    · rcases hz with rfl | rfl
      · exact hc1e ▸ hnot_in_union c₁ hc₁nX hc₁nY
      · exact hc2f ▸ hnot_in_union c₂ hc₂nX hc₂nY
    · rcases hz with rfl | rfl
      · exact hc2e ▸ hnot_in_union c₂ hc₂nX hc₂nY
      · exact hc1f ▸ hnot_in_union c₁ hc₁nX hc₁nY
    · exact (hc₁_ne_c₂ (hc1f.trans hc2f.symm)).elim
  have he_not_X : ¬ (∀ u ∈ (e : Sym2 V), u ∈ X) := by
    intro h; obtain ⟨_, ⟨u, hu, huY⟩⟩ := htwo_cross e (Or.inl rfl)
    exact Set.disjoint_left.mp hdisj (h u hu) huY
  have he_not_Y : ¬ (∀ u ∈ (e : Sym2 V), u ∈ Y) := by
    intro h; obtain ⟨⟨u, hu, huX⟩, _⟩ := htwo_cross e (Or.inl rfl)
    exact Set.disjoint_left.mp hdisj huX (h u hu)
  have hf_not_X : ¬ (∀ u ∈ (f : Sym2 V), u ∈ X) := by
    intro h; obtain ⟨_, ⟨u, hu, huY⟩⟩ := htwo_cross f (Or.inr rfl)
    exact Set.disjoint_left.mp hdisj (h u hu) huY
  have hf_not_Y : ¬ (∀ u ∈ (f : Sym2 V), u ∈ Y) := by
    intro h; obtain ⟨⟨u, hu, huX⟩, _⟩ := htwo_cross f (Or.inr rfl)
    exact Set.disjoint_left.mp hdisj huX (h u hu)
  have heX_in : eX ∈ s₁ ∨ eX ∈ s₂ := by
    have hmem := hamCycle_mem_dropLast hq eX
    rw [hdl_eq] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((rfl | h1) | rfl) | h2
    · exact (he_not_X heX_X).elim
    · exact Or.inl h1
    · exact (hf_not_X heX_X).elim
    · exact Or.inr h2
  have heY_in : eY ∈ s₁ ∨ eY ∈ s₂ := by
    have hmem := hamCycle_mem_dropLast hq eY
    rw [hdl_eq] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((rfl | h1) | rfl) | h2
    · exact (he_not_Y heY_Y).elim
    · exact Or.inl h1
    · exact (hf_not_Y heY_Y).elim
    · exact Or.inr h2
  rcases hs1_side with hs1X | hs1Y <;> rcases hs2_side with hs2X | hs2Y
  · exfalso
    rcases heY_in with h1 | h2
    · rcases edge_has_end (eY : Sym2 V) with ⟨u, hu⟩
      exact Set.disjoint_left.mp hdisj (hs1X eY h1 u hu) (heY_Y u hu)
    · rcases edge_has_end (eY : Sym2 V) with ⟨u, hu⟩
      exact Set.disjoint_left.mp hdisj (hs2X eY h2 u hu) (heY_Y u hu)
  · refine ⟨q, Or.inl rfl, s₁, s₂, hdl_eq, ?_, ?_⟩
    · intro x
      refine ⟨hs1X x, fun hxX => ?_⟩
      have hmem := hamCycle_mem_dropLast hq x
      rw [hdl_eq] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with ((rfl | h1) | rfl) | h2
      · exact (he_not_X hxX).elim
      · exact h1
      · exact (hf_not_X hxX).elim
      · exfalso
        rcases edge_has_end (x : Sym2 V) with ⟨u, hu⟩
        exact Set.disjoint_left.mp hdisj (hxX u hu) (hs2Y x h2 u hu)
    · intro y
      refine ⟨hs2Y y, fun hyY => ?_⟩
      have hmem := hamCycle_mem_dropLast hq y
      rw [hdl_eq] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with ((rfl | h1) | rfl) | h2
      · exact (he_not_Y hyY).elim
      · exfalso
        rcases edge_has_end (y : Sym2 V) with ⟨u, hu⟩
        exact Set.disjoint_left.mp hdisj (hs1X y h1 u hu) (hyY u hu)
      · exact (hf_not_Y hyY).elim
      · exact h2
  · refine ⟨q.reverse, Or.inr rfl, s₂.reverse, s₁.reverse, ?_, ?_, ?_⟩
    · have hrev := hamCycle_reverse_dropLast q tail hq_dl
      rw [hrev, htail_eq]
      simp [List.reverse_append]
    · intro x
      rw [List.mem_reverse]
      refine ⟨hs2X x, fun hxX => ?_⟩
      have hmem := hamCycle_mem_dropLast hq x
      rw [hdl_eq] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with ((rfl | h1) | rfl) | h2
      · exact (he_not_X hxX).elim
      · exfalso
        rcases edge_has_end (x : Sym2 V) with ⟨u, hu⟩
        exact Set.disjoint_left.mp hdisj (hxX u hu) (hs1Y x h1 u hu)
      · exact (hf_not_X hxX).elim
      · exact h2
    · intro y
      rw [List.mem_reverse]
      refine ⟨hs1Y y, fun hyY => ?_⟩
      have hmem := hamCycle_mem_dropLast hq y
      rw [hdl_eq] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with ((rfl | h1) | rfl) | h2
      · exact (he_not_Y hyY).elim
      · exact h1
      · exact (hf_not_Y hyY).elim
      · exfalso
        rcases edge_has_end (y : Sym2 V) with ⟨u, hu⟩
        exact Set.disjoint_left.mp hdisj (hs2X y h2 u hu) (hyY u hu)
  · exfalso
    rcases heX_in with h1 | h2
    · rcases edge_has_end (eX : Sym2 V) with ⟨u, hu⟩
      exact Set.disjoint_left.mp hdisj (heX_X u hu) (hs1Y eX h1 u hu)
    · rcases edge_has_end (eX : Sym2 V) with ⟨u, hu⟩
      exact Set.disjoint_left.mp hdisj (heX_X u hu) (hs2Y eX h2 u hu)

end LineGraphPerfectMatchings
