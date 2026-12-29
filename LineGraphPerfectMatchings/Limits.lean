/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.RingFamily
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.ZMod.Basic

/-!
# Limits of the two constructions (`LineGraphPerfectMatchings.Limits`)

Two arguments about how far the constructions reach. The first two theorems are the parity argument
and its consequence for the rings, the third is the vertex connectivity of the family:
- `two_edge_cut_parity`: let `G` be a finite simple `r`-regular graph with `4 ∣ r`, and let `X` be
  a set of vertices with exactly two edges between `X` and its complement. Then `X` has
  `(r|X| - 2)/2` internal edges, an odd number, and every perfect matching of `L(G)` pairs exactly
  one of the two crossing edges with an internal edge of `X`.
- `no_hubForm_of_four_dvd`: for `r ≥ 5` with `4 ∣ r`, `L(ringGraph r)` has no perfect matching of
  hub form.
- `familyGraph_vertexConnectivity_two`: for `k_L, k_R ≥ 4`, deleting fewer than two vertices leaves
  `F(k_L, k_R)` connected, and deleting its two left ports cuts the left block off from the rest.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph

/-! ## Two-edge cuts in regular graphs of degree divisible by four -/

/-- The internal edges of `X`: the edges of `G` with both ends in `X`. -/
def insideEdges {V : Type*} (G : SimpleGraph V) (X : Set V) : Set G.edgeSet :=
  { e | ∀ v ∈ (e : Sym2 V), v ∈ X }

/-- The crossing edges of `X`: the edges of `G` with one end in `X` and the other outside. -/
def crossingEdges {V : Type*} (G : SimpleGraph V) (X : Set V) : Set G.edgeSet :=
  { e | (∃ v ∈ (e : Sym2 V), v ∈ X) ∧ ∃ v ∈ (e : Sym2 V), v ∉ X }

/-- The incidence count behind the parity argument. -/
theorem two_mul_inside_add_crossing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (X : Finset V) :
    2 * (insideEdges G (X : Set V)).ncard + (crossingEdges G (X : Set V)).ncard = r * X.card := by
  classical
  have hdeg : ∀ v ∈ X,
      ((Finset.univ : Finset G.edgeSet).filter (fun e : G.edgeSet => v ∈ (e : Sym2 V))).card = r := by
    intro v _
    rw [← hreg v, ← G.card_incidenceFinset_eq_degree v]
    refine Finset.card_bij (fun e _ => (e : Sym2 V)) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨e.2, (Finset.mem_filter.mp he).2⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro e he
      rw [SimpleGraph.mem_incidenceFinset] at he
      exact ⟨⟨e, he.1⟩, by simpa using he.2, rfl⟩
  have hswap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := X) (t := (Finset.univ : Finset G.edgeSet)) (fun v (e : G.edgeSet) => v ∈ (e : Sym2 V))
  have hleft : ∑ v ∈ X, ((Finset.univ : Finset G.edgeSet).bipartiteAbove
      (fun v (e : G.edgeSet) => v ∈ (e : Sym2 V)) v).card = r * X.card := by
    refine (Finset.sum_congr rfl (fun v hv => hdeg v hv)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hterm : ∀ e : G.edgeSet, (X.bipartiteBelow (fun v (e : G.edgeSet) => v ∈ (e : Sym2 V)) e).card =
      2 * (if e ∈ insideEdges G (X : Set V) then 1 else 0) +
        (if e ∈ crossingEdges G (X : Set V) then 1 else 0) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj he
    have hset : X.bipartiteBelow (fun v (e : G.edgeSet) => v ∈ (e : Sym2 V)) ⟨s(a, b), he⟩ =
        X.filter (fun v => v = a ∨ v = b) := by
      ext v; simp [Finset.bipartiteBelow]
    rw [hset]
    have hin : (⟨s(a, b), he⟩ : G.edgeSet) ∈ insideEdges G (X : Set V) ↔ a ∈ X ∧ b ∈ X := by
      simp [insideEdges]
    have hcr : (⟨s(a, b), he⟩ : G.edgeSet) ∈ crossingEdges G (X : Set V) ↔
        (a ∈ X ∨ b ∈ X) ∧ (a ∉ X ∨ b ∉ X) := by
      simp [crossingEdges]
    rw [Finset.filter_or, Finset.filter_eq', Finset.filter_eq']
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [hin, hcr, ha, hb, hab]
  have hI : (insideEdges G (X : Set V)).ncard =
      ((Finset.univ : Finset G.edgeSet).filter (· ∈ insideEdges G (X : Set V))).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  have hC : (crossingEdges G (X : Set V)).ncard =
      ((Finset.univ : Finset G.edgeSet).filter (· ∈ crossingEdges G (X : Set V))).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  rw [← hleft, hswap, Finset.sum_congr rfl (fun e _ => hterm e), Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, hI, hC]
  simp only [Nat.cast_id]

/-- The parity obstruction for degrees divisible by four. -/
theorem two_edge_cut_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 4 ∣ r) (X : Finset V)
    (hcut : (crossingEdges G (X : Set V)).ncard = 2) :
    (insideEdges G (X : Set V)).ncard = (r * X.card - 2) / 2 ∧
    Odd (insideEdges G (X : Set V)).ncard ∧
    ∀ M : G.lineGraph.Subgraph, M.IsPerfectMatching →
      { e | e ∈ crossingEdges G (X : Set V) ∧
        ∃ e' ∈ insideEdges G (X : Set V), M.Adj e e' }.ncard = 1 := by
  classical
  have hcount := two_mul_inside_add_crossing G hreg X
  rw [hcut] at hcount
  obtain ⟨s, rfl⟩ := hr
  have hodd : Odd (insideEdges G (X : Set V)).ncard := by
    rw [Nat.odd_iff]
    have h4 : 4 * s * X.card = 4 * (s * X.card) := Nat.mul_assoc 4 s X.card
    omega
  refine ⟨by omega, hodd, fun M hM => ?_⟩
  have hMu := Subgraph.isPerfectMatching_iff.mp hM
  choose f hf huniq using hMu
  have hf_of : ∀ a b, M.Adj a b → f a = b := fun a b h => (huniq a b h).symm
  have hff : ∀ e, f (f e) = e := fun e => hf_of _ _ (M.adj_symm (hf e))
  have hne : ∀ e, f e ≠ e := fun e h => (M.adj_sub (hf e)).ne h.symm
  let I : Finset G.edgeSet := Finset.univ.filter (· ∈ insideEdges G (X : Set V))
  let C : Finset G.edgeSet := Finset.univ.filter (· ∈ crossingEdges G (X : Set V))
  have hI : I.card = (insideEdges G (X : Set V)).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [I]
  have hC : C.card = 2 := by
    rw [← hcut, ← Set.ncard_coe_finset]; congr 1; ext e; simp [C]
  have hIC : ∀ e, e ∈ I → e ∉ C := by
    intro e he hc
    obtain ⟨-, v, hv, hvX⟩ := (Finset.mem_filter.mp hc).2
    exact hvX ((Finset.mem_filter.mp he).2 v hv)
  -- The partner of an internal edge shares a vertex of `X` with it.
  have hstep : ∀ e, e ∈ I → f e ∈ I ∨ f e ∈ C := by
    intro e he
    obtain ⟨-, v, hv, hv'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (M.adj_sub (hf e))
    have hvX := (Finset.mem_filter.mp he).2 v hv
    by_cases hin : f e ∈ insideEdges G (X : Set V)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩)
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv', hvX⟩, ?_⟩
      simpa [insideEdges] using hin
  -- Internal edges with internal partners come in pairs.
  have heven : Even (I.filter (fun e => f e ∈ I)).card := by
    have hsum : ∑ _e ∈ I.filter (fun e => f e ∈ I), (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun e _ => f e) (fun _ _ => by decide)
        (fun e _ _ => hne e) (fun e he => ?_) (fun e _ => hff e)
      have h := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨h.2, by rw [hff]; exact h.1⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact (ZMod.natCast_eq_zero_iff_even).mp hsum
  -- The other internal edges correspond to the crossing edges paired into `X`.
  have hbij : (I.filter (fun e => ¬ f e ∈ I)).card = (C.filter (fun e => f e ∈ I)).card := by
    refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
    · intro e he
      have h := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(hstep e h.1).resolve_left h.2, by rw [hff]; exact h.1⟩
    · intro a _ b _ h
      rw [← hff a, h, hff]
    · intro e he
      have h := Finset.mem_filter.mp he
      exact ⟨f e, Finset.mem_filter.mpr ⟨h.2, by rw [hff]; exact fun hi => hIC e hi h.1⟩, hff e⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := I) (fun e => f e ∈ I)
  have hle : (C.filter (fun e => f e ∈ I)).card ≤ 2 := hC ▸ Finset.card_filter_le _ _
  have hT : { e | e ∈ crossingEdges G (X : Set V) ∧
      ∃ e' ∈ insideEdges G (X : Set V), M.Adj e e' }.ncard =
      (C.filter (fun e => f e ∈ I)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, C, I, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨f e, h, hf e⟩⟩
    rintro ⟨e', he', h⟩
    rwa [hf_of e e' h]
  rw [hT]
  rw [← hI, Nat.odd_iff] at hodd
  rw [Nat.even_iff] at heven
  omega

/-- No perfect matching of the line graph pairs the internal edges of such an `X` among
themselves, which is what hub form asks of every block. -/
theorem no_internal_pairing_of_four_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 4 ∣ r)
    (X : Finset V) (hcut : (crossingEdges G (X : Set V)).ncard = 2)
    (M : G.lineGraph.Subgraph) (hM : M.IsPerfectMatching) :
    ¬ ∀ e₁ e₂, M.Adj e₁ e₂ →
      (e₁ ∈ insideEdges G (X : Set V) ↔ e₂ ∈ insideEdges G (X : Set V)) := by
  intro h
  have h1 := (two_edge_cut_parity G hreg hr X hcut).2.2 M hM
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
  obtain ⟨⟨-, v, hv, hvX⟩, e', he', hadj⟩ :=
    (he ▸ Set.mem_singleton e : e ∈ { e | e ∈ crossingEdges G (X : Set V) ∧
      ∃ e' ∈ insideEdges G (X : Set V), M.Adj e e' })
  exact hvX ((h e e' hadj).mpr he' v hv)

/-- Each block of the ring is an `X` with exactly two crossing edges, the cut edges `u_i p_i` and
`q_i u_{i+1}`. -/
theorem ringBlock_crossing_ncard {r : ℕ} (hr5 : 5 ≤ r) (i : Fin (ringH r)) :
    (crossingEdges (ringGraph r)
      ((Finset.univ.image (RVert.blk i) : Finset (RVert r)) : Set (RVert r))).ncard = 2 := by
  classical
  let X : Finset (RVert r) := Finset.univ.image (RVert.blk i)
  have hX : ∀ v, v ∈ (X : Set (RVert r)) ↔ ∃ u, v = RVert.blk i u := by
    intro v; simp [X, eq_comm]
  let a := ringCutEdgeOut r hr5 i
  let b := ringCutEdgeIn r hr5 (nextHub r i)
  have hab : a ≠ b := by
    intro h
    have hmem : RVert.hub i ∈ ((b : (ringGraph r).edgeSet) : Sym2 (RVert r)) := by
      rw [← h]; simp [a, ringCutEdgeOut]
    simp only [b, ringCutEdgeIn, Sym2.mem_iff, reduceCtorEq, false_or, RVert.hub.injEq] at hmem
    exact nextHub_ne_self hr5 i hmem.symm
  have hcross : crossingEdges (ringGraph r) (X : Set (RVert r)) = {a, b} := by
    ext e
    constructor
    · rintro ⟨⟨x, hx, hxX⟩, y, hy, hyX⟩
      obtain ⟨u, rfl⟩ := (hX x).mp hxX
      have hne : RVert.blk i u ≠ y := fun h => hyX (h ▸ hxX)
      have he : (e : Sym2 (RVert r)) = s(RVert.blk i u, y) := (Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩
      have hadj : (ringGraph r).Adj (RVert.blk i u) y := by
        have := e.2; rwa [he] at this
      cases y with
      | blk j v =>
        obtain ⟨rfl, -⟩ : i = j ∧ _ := hadj
        exact absurd ((hX _).mpr ⟨v, rfl⟩) hyX
      | hub j =>
        rcases (hadj : (j = i ∧ u.val = 0) ∨ (j.val = (i.val + 1) % ringH r ∧ u.val = ringQ r))
          with ⟨rfl, hu⟩ | ⟨hj, hu⟩
        · left
          apply Subtype.ext
          rw [he, Sym2.eq_swap]
          simp only [a, ringCutEdgeOut]
          congr 3
          exact Fin.ext hu
        · right
          have hj' : j = nextHub r i := Fin.ext hj
          subst hj'
          apply Subtype.ext
          rw [he]
          simp only [b, ringCutEdgeIn, prevHub_nextHub]
          congr 3
          exact Fin.ext hu
    · have hhub : ∀ j, RVert.hub j ∉ (X : Set (RVert r)) := by
        intro j h; obtain ⟨u, hu⟩ := (hX _).mp h; cases hu
      rintro (rfl | rfl)
      · exact ⟨⟨RVert.blk i ⟨0, ringB_pos hr5⟩, by simp [a, ringCutEdgeOut], (hX _).mpr ⟨_, rfl⟩⟩,
          RVert.hub i, by simp [a, ringCutEdgeOut], hhub i⟩
      · exact ⟨⟨RVert.blk i ⟨ringQ r, ringQ_lt_ringB hr5⟩,
          by simp [b, ringCutEdgeIn, prevHub_nextHub], (hX _).mpr ⟨_, rfl⟩⟩,
          RVert.hub (nextHub r i), by simp [b, ringCutEdgeIn], hhub _⟩
  exact (congrArg Set.ncard hcross).trans (Set.ncard_pair hab)

/-- The hub-form construction stops at the degrees `8, 12, 16, …`. Here `ringGraph r` is built from
`K_{r-1}` and `K_{r+1}` minus an edge. -/
theorem no_hubForm_of_four_dvd {r : ℕ} (hr5 : 5 ≤ r) (hr : 4 ∣ r) :
    ¬ ∃ M, IsHubForm r hr5 M := by
  classical
  rintro ⟨M, hM, -, hpair⟩
  let i : Fin (ringH r) := ⟨0, ringH_pos hr5⟩
  let X : Finset (RVert r) := Finset.univ.image (RVert.blk i)
  have hin : insideEdges (ringGraph r) (X : Set (RVert r)) = ringBlockEdges r i := by
    ext e; simp [insideEdges, ringBlockEdges, X, eq_comm]
  refine no_internal_pairing_of_four_dvd (ringGraph r) (ringGraph_regular hr5) hr X
    (ringBlock_crossing_ncard hr5 i) M hM fun e₁ e₂ h => ?_
  rw [hin]
  exact (hpair e₁ e₂ h).2 i

/-! ## Vertex connectivity of `F(k_L, k_R)` -/

/-- A graph with a Hamiltonian cycle is two-connected: what is left of the cycle after a vertex is
deleted still joins all other vertices. -/
theorem connected_induce_compl_singleton_of_hamCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} (p : G.Walk v v) (hp : p.IsHamiltonianCycle) (x : V) :
    (G.induce ({x}ᶜ : Set V)).Connected := by
  let q := p.rotate x (hp.mem_support x)
  have hq : q.IsHamiltonianCycle := by simpa [q] using hp
  have hnil : ¬ q.Nil := hq.isCycle.not_nil
  have hpath : q.tail.IsPath := hq.isCycle.isPath_tail
  have hsnd : q.snd ≠ x := (q.adj_snd hnil).ne'
  have hreach : ∀ y (hy : y ≠ x),
      (G.induce ({x}ᶜ : Set V)).Reachable ⟨q.snd, hsnd⟩ ⟨y, hy⟩ := by
    intro y hy
    have hmem : y ∈ q.tail.support := by
      have h := hq.mem_support y
      rw [← q.cons_support_tail hnil, List.mem_cons] at h
      exact h.resolve_left hy
    let w := q.tail.takeUntil y hmem
    have hx : x ∉ w.support := Walk.endpoint_notMem_support_takeUntil hpath hmem hy.symm
    exact ⟨w.induce ({x}ᶜ : Set V) (fun z hz h => hx (h ▸ hz))⟩
  have : Nonempty ({x}ᶜ : Set V) := ⟨⟨q.snd, hsnd⟩⟩
  exact Connected.mk fun a b => (hreach a a.2).symm.trans (hreach b b.2)

/-- The vertex connectivity of `F(k_L, k_R)` is exactly two for `k_L, k_R ≥ 4`: deleting fewer than
two vertices leaves a connected graph, while deleting the two left ports leaves a disconnected
graph, in which no vertex of the left block is joined to a vertex outside the block. -/
theorem familyGraph_vertexConnectivity_two (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR) :
    (∀ S : Finset (FVert kL kR), S.card < 2 →
      ((familyGraph kL kR).induce ((S : Set (FVert kL kR))ᶜ)).Connected) ∧
    ¬ ((familyGraph kL kR).induce
      (({FVert.portL0, FVert.portL1} : Set (FVert kL kR))ᶜ)).Connected ∧
    ∀ u v : ((({FVert.portL0, FVert.portL1} : Set (FVert kL kR))ᶜ : Set (FVert kL kR))),
      ((familyGraph kL kR).induce
        (({FVert.portL0, FVert.portL1} : Set (FVert kL kR))ᶜ)).Reachable u v →
      ((∃ i, u.val = FVert.left i) ↔ ∃ i, v.val = FVert.left i) := by
  have hiso : ∀ u v : ((({FVert.portL0, FVert.portL1} : Set (FVert kL kR))ᶜ :
      Set (FVert kL kR))),
      ((familyGraph kL kR).induce
        (({FVert.portL0, FVert.portL1} : Set (FVert kL kR))ᶜ)).Reachable u v →
      ((∃ i, u.val = FVert.left i) ↔ ∃ i, v.val = FVert.left i) := by
    rintro u v ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | @cons a b c hab _ ih =>
      refine Iff.trans ?_ ih
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      have hadj : familyAdj kL kR a b := hab
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
      cases a <;> cases b <;> simp_all [familyAdj]
  obtain ⟨p, -, hp, -⟩ := two_hamCycles_familyGraph kL kR hkL hkR
  refine ⟨fun S hS => ?_, fun hcon => ?_, hiso⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hS with h0 | h1
    · obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hconn : (familyGraph kL kR).Connected := hp.connected
      have : Nonempty (((∅ : Finset (FVert kL kR)) : Set (FVert kL kR))ᶜ : Set (FVert kL kR)) :=
        ⟨⟨FVert.mid0, by simp⟩⟩
      refine Connected.mk fun a b => ?_
      obtain ⟨w⟩ := hconn.preconnected a.val b.val
      exact ⟨w.induce _ (fun z _ => by simp)⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.coe_singleton]
      exact connected_induce_compl_singleton_of_hamCycle p hp x
  · have h := hiso ⟨FVert.left ⟨0, lt_of_four_le_0 hkL⟩, by simp⟩ ⟨FVert.mid0, by simp⟩
      (hcon.preconnected _ _)
    obtain ⟨i, hi⟩ := h.mp ⟨_, rfl⟩
    cases hi

end LineGraphPerfectMatchings
