/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.FamilyFailure

/-!
# Ring of Blocks `R_r` and Corollary 3 (`LineGraphPerfectMatchings.RingFamily`)

Proves:
- `thm_ring` (Theorem 2): for every `r ≥ 5` with `r % 4 ≠ 0`, `R_r` is simple, `r`-regular,
  Hamiltonian, of even size, admits a hub-form perfect matching of `L(R_r)`, no Hamiltonian
  cycle of `L(R_r)` contains a hub-form perfect matching (so `L(R_r)` lacks the PMH-property),
  and when `r` is even `R_r` is Eulerian.
- `cor_problems` (Corollary 3): Problems 11 and 12 of Abreu et al. (EJC 2021) have the answer no.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph

/-! ## Arithmetic helpers for `ringH`, `ringB`, `ringQ` -/

theorem ringH_ge_four {r : ℕ} (hr5 : 5 ≤ r) : 4 ≤ ringH r := by
  unfold ringH; split_ifs <;> omega

theorem ringB_ge_six {r : ℕ} (hr5 : 5 ≤ r) : 6 ≤ ringB r := by
  unfold ringB; split_ifs <;> omega

theorem ringQ_ne_zero (r : ℕ) : ringQ r ≠ 0 := by
  unfold ringQ; split_ifs <;> omega

/-- Next hub index `(i + 1) mod ringH r`. -/
def nextHub (r : ℕ) (i : Fin (ringH r)) : Fin (ringH r) :=
  ⟨(i.val + 1) % ringH r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

theorem nextHub_prevHub {r : ℕ} (i : Fin (ringH r)) : nextHub r (prevHub r i) = i := by
  ext
  exact prevHub_succ_mod i

theorem prevHub_nextHub {r : ℕ} (i : Fin (ringH r)) : prevHub r (nextHub r i) = i := by
  ext
  dsimp only [prevHub, nextHub]
  have hi := i.isLt
  by_cases hlt : i.val + 1 < ringH r
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : i.val + 1 + ringH r - 1 = i.val + ringH r := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = ringH r := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem nextHub_ne_self {r : ℕ} (hr5 : 5 ≤ r) (i : Fin (ringH r)) : nextHub r i ≠ i := by
  have hh := ringH_ge_four hr5
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextHub] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < ringH r
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.val + 1 = ringH r := by omega
    rw [this, Nat.mod_self] at hv; omega

theorem prevHub_ne_self {r : ℕ} (hr5 : 5 ≤ r) (i : Fin (ringH r)) : prevHub r i ≠ i := by
  intro h
  apply nextHub_ne_self hr5 i
  calc nextHub r i = nextHub r (prevHub r i) := by rw [h]
    _ = i := nextHub_prevHub i

theorem nextHub_ne_prevHub {r : ℕ} (hr5 : 5 ≤ r) (i : Fin (ringH r)) :
    nextHub r i ≠ prevHub r i := by
  have hh := ringH_ge_four hr5
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextHub, prevHub] at hv
  have hi := i.isLt
  have h1 : (i.val + 1) % ringH r = if i.val + 1 < ringH r then i.val + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : i.val + 1 = ringH r := by omega
      rw [this, Nat.mod_self]
  have h2 : (i.val + ringH r - 1) % ringH r = if i.val = 0 then ringH r - 1 else i.val - 1 := by
    split_ifs with hz
    · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · have : i.val + ringH r - 1 = (i.val - 1) + ringH r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at hv
  split_ifs at hv <;> omega

private theorem sub_mod_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (b.val + n - a.val) % n = 1 ↔ b.val = (a.val + 1) % n := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt hab]
    constructor
    · intro h
      by_cases hle : a.val ≤ b.val
      · have : b.val + n - a.val = (b.val - a.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    · intro h
      have : b.val + n - a.val = 1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have ha' : a.val = n - 1 := by omega
    have hmod : (a.val + 1) % n = 0 := by
      have : a.val + 1 = n := by omega
      rw [this, Nat.mod_self]
    rw [hmod]
    constructor
    · intro h
      have : b.val + n - a.val = b.val + 1 := by omega
      rw [this] at h
      by_cases hb' : b.val + 1 < n
      · rw [Nat.mod_eq_of_lt hb'] at h; omega
      · have : b.val + 1 = n := by omega
        rw [this, Nat.mod_self] at h; omega
    · intro h
      have : b.val + n - a.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]

/-! ## Structure of the hub graph `hubGraph r` -/

theorem hubGraph_regular {r : ℕ} (hr5 : 5 ≤ r) :
    (hubGraph r).IsRegularOfDegree (r - 2) := by
  intro i
  rw [SimpleGraph.degree]
  have hh := ringH_ge_four hr5
  by_cases h3 : r % 4 = 3
  · have hH : ringH r = r + 1 := by simp [ringH, h3]
    have hH8 : 8 ≤ ringH r := by omega
    let S : Finset (Fin (ringH r)) := {i, nextHub r i, prevHub r i}
    have hcompl : (hubGraph r).neighborFinset i = Finset.univ \ S := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
        S, Finset.mem_insert, Finset.mem_singleton]
      change hubAdj r i j ↔ ¬(j = i ∨ j = nextHub r i ∨ j = prevHub r i)
      unfold hubAdj
      simp only [h3, ne_eq, not_true_eq_false, false_or]
      have h1 : (j.val + ringH r - i.val) % ringH r = 1 ↔ j = nextHub r i := by
        rw [sub_mod_eq_one_iff (by omega : 3 ≤ ringH r) i j, Fin.ext_iff]; rfl
      have h2 : (i.val + ringH r - j.val) % ringH r = 1 ↔ j = prevHub r i := by
        rw [sub_mod_eq_one_iff (by omega : 3 ≤ ringH r) j i]
        constructor
        · intro h
          have hj : nextHub r j = i := Fin.ext h.symm
          rw [← hj, prevHub_nextHub]
        · intro h
          rw [h, prevHub_succ_mod]
      constructor
      · rintro ⟨hne, h1', h2'⟩ (rfl | hj | hj)
        · exact hne rfl
        · exact h1' (h1.mpr hj)
        · exact h2' (h2.mpr hj)
      · intro hnot
        refine ⟨fun h => hnot (Or.inl h.symm), fun h => hnot (Or.inr (Or.inl (h1.mp h))),
          fun h => hnot (Or.inr (Or.inr (h2.mp h)))⟩
    have hcardS : S.card = 3 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact nextHub_ne_prevHub hr5 i
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(nextHub_ne_self hr5 i).symm, (prevHub_ne_self hr5 i).symm⟩
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hcardS, hH]
    omega
  · have hH : ringH r = r - 1 := by simp [ringH, h3]
    have hcompl : (hubGraph r).neighborFinset i = Finset.univ \ {i} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      change hubAdj r i j ↔ j ≠ i
      unfold hubAdj
      simp only [ne_eq, h3, not_false_eq_true, true_or, and_true, ne_comm]
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton, hH]
    omega

theorem hubGraph_even_edges {r : ℕ} (hr5 : 5 ≤ r) (hr4 : r % 4 ≠ 0) :
    Even (hubGraph r).edgeFinset.card := by
  have hsum := (hubGraph r).sum_degrees_eq_twice_card_edges
  have hreg := hubGraph_regular hr5
  have hlhs : ∑ v : Fin (ringH r), (hubGraph r).degree v = ringH r * (r - 2) := by
    simp [hreg _]
  rw [hlhs] at hsum
  have hdvd : 4 ∣ ringH r * (r - 2) := by
    unfold ringH
    split_ifs with h3
    · have : 4 ∣ r + 1 := by omega
      exact dvd_mul_of_dvd_left this _
    · have hmod : r % 4 = 1 ∨ r % 4 = 2 := by omega
      rcases hmod with h1 | h2
      · have : 4 ∣ r - 1 := by omega
        exact dvd_mul_of_dvd_left this _
      · have : 4 ∣ r - 2 := by omega
        exact dvd_mul_of_dvd_right this _
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨m, by omega⟩

theorem hubGraph_has_edge {r : ℕ} (hr5 : 5 ≤ r) :
    ∃ i j : Fin (ringH r), (hubGraph r).Adj i j := by
  have hh := ringH_ge_four hr5
  refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_⟩
  change hubAdj r ⟨0, by omega⟩ ⟨2, by omega⟩
  unfold hubAdj
  refine ⟨by simp [Fin.ext_iff], ?_⟩
  by_cases h3 : r % 4 = 3
  · right
    have hH : ringH r = r + 1 := by simp [ringH, h3]
    have hH8 : 8 ≤ ringH r := by omega
    constructor
    · change (2 + ringH r - 0) % ringH r ≠ 1
      have hmod : (2 + ringH r - 0) % ringH r = 2 := by
        have h1 : 2 + ringH r - 0 = 2 + ringH r := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · change (0 + ringH r - 2) % ringH r ≠ 1
      have hmod : (0 + ringH r - 2) % ringH r = ringH r - 2 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  · left; exact h3

theorem hubGraph_connected {r : ℕ} (hr5 : 5 ≤ r) : (hubGraph r).Connected := by
  have : Nonempty (Fin (ringH r)) := ⟨⟨0, ringH_pos hr5⟩⟩
  refine SimpleGraph.Connected.mk fun i j => ?_
  by_cases hij : i = j
  · subst hij; exact Reachable.refl _
  by_cases hadj : (hubGraph r).Adj i j
  · exact hadj.reachable
  -- Must be `r % 4 = 3` (`ringH r ≥ 8`); route through `k = (i + 3) % h`!
  have h3 : r % 4 = 3 := by
    by_contra hne3
    exact hadj ⟨hij, Or.inl hne3⟩
  have hH : ringH r = r + 1 := by simp [ringH, h3]
  have hH8 : 8 ≤ ringH r := by omega
  let k : Fin (ringH r) := ⟨(i.val + 3) % ringH r, Nat.mod_lt _ (by omega)⟩
  have hik : (hubGraph r).Adj i k := by
    have hA : (i.val + 3) % ringH r = if i.val + 3 < ringH r then i.val + 3 else i.val + 3 - ringH r := by
      have hi := i.isLt
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (congrArg (· % ringH r) (show i.val + 3 = (i.val + 3 - ringH r) + ringH r by omega)).trans
          (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hB : (i.val + 1) % ringH r = if i.val + 1 < ringH r then i.val + 1 else 0 := by
      have hi := i.isLt
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : i.val + 1 = ringH r := by omega
        rw [this, Nat.mod_self]
    refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · intro h
      have hv := congrArg Fin.val h
      dsimp only [k] at hv
      have hi := i.isLt
      rw [hA] at hv; split_ifs at hv <;> omega
    · rw [ne_eq, sub_mod_eq_one_iff (by omega : 3 ≤ ringH r) i k]
      dsimp only [k]
      have hi := i.isLt
      rw [hA, hB]; split_ifs <;> omega
    · rw [ne_eq, sub_mod_eq_one_iff (by omega : 3 ≤ ringH r) k i]
      dsimp only [k]
      rw [Nat.mod_add_mod]
      have hi := i.isLt
      have hA4 : (i.val + 3 + 1) % ringH r = if i.val + 4 < ringH r then i.val + 4 else i.val + 4 - ringH r := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · exact (congrArg (· % ringH r) (show i.val + 3 + 1 = (i.val + 4 - ringH r) + ringH r by omega)).trans
            (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [hA4]; split_ifs <;> omega
  have hjk : (hubGraph r).Adj k j := by
    have hj_nbr : j.val = (i.val + 1) % ringH r ∨ i.val = (j.val + 1) % ringH r := by
      by_contra hnot
      push Not at hnot
      apply hadj
      refine ⟨hij, Or.inr ⟨?_, ?_⟩⟩
      · rw [ne_eq, sub_mod_eq_one_iff (by omega : 3 ≤ ringH r)]; exact hnot.1
      · rw [ne_eq, sub_mod_eq_one_iff (by omega : 3 ≤ ringH r)]; exact hnot.2
    have hA : (i.val + 3) % ringH r = if i.val + 3 < ringH r then i.val + 3 else i.val + 3 - ringH r := by
      have hi := i.isLt
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (congrArg (· % ringH r) (show i.val + 3 = (i.val + 3 - ringH r) + ringH r by omega)).trans
          (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hB1 : (i.val + 1) % ringH r = if i.val + 1 < ringH r then i.val + 1 else 0 := by
      have hi := i.isLt
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : i.val + 1 = ringH r := by omega
        rw [this, Nat.mod_self]
    have hP1 : (i.val + ringH r - 1) % ringH r = if i.val = 0 then ringH r - 1 else i.val - 1 := by
      have hi := i.isLt
      split_ifs with hz
      · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · exact (congrArg (· % ringH r) (show i.val + ringH r - 1 = (i.val - 1) + ringH r by omega)).trans
          (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hkj_ne : k ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [k] at hv
      have hi := i.isLt; have hj := j.isLt
      rcases hj_nbr with hj1 | hj2
      · rw [hj1, hA, hB1] at hv; split_ifs at hv <;> omega
      · have hjeq : j.val = (i.val + ringH r - 1) % ringH r := by
          have : prevHub r i = j := by
            have hj' : nextHub r j = i := Fin.ext hj2.symm
            rw [← hj', prevHub_nextHub]
          exact (congrArg Fin.val this).symm
        rw [hjeq, hA, hP1] at hv; split_ifs at hv <;> omega
    refine ⟨hkj_ne, Or.inr ⟨?_, ?_⟩⟩
    · rw [ne_eq, sub_mod_eq_one_iff (by omega : 3 ≤ ringH r) k j]
      dsimp only [k]; rw [Nat.mod_add_mod]
      have hi := i.isLt; have hj := j.isLt
      have hA4 : (i.val + 3 + 1) % ringH r = if i.val + 4 < ringH r then i.val + 4 else i.val + 4 - ringH r := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · exact (congrArg (· % ringH r) (show i.val + 3 + 1 = (i.val + 4 - ringH r) + ringH r by omega)).trans
            (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [hA4]
      rcases hj_nbr with hj1 | hj2
      · rw [hj1, hB1]; split_ifs <;> omega
      · have hjeq : j.val = (i.val + ringH r - 1) % ringH r := by
          have : prevHub r i = j := by
            have hj' : nextHub r j = i := Fin.ext hj2.symm
            rw [← hj', prevHub_nextHub]
          exact (congrArg Fin.val this).symm
        rw [hjeq, hP1]; split_ifs <;> omega
    · rw [ne_eq, sub_mod_eq_one_iff (by omega : 3 ≤ ringH r) j k]
      dsimp only [k]
      have hi := i.isLt; have hj := j.isLt
      rw [hA]
      rcases hj_nbr with hj1 | hj2
      · rw [hj1, Nat.mod_add_mod]
        have hB2 : (i.val + 1 + 1) % ringH r = if i.val + 2 < ringH r then i.val + 2 else i.val + 2 - ringH r := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt (by omega)
          · exact (congrArg (· % ringH r) (show i.val + 1 + 1 = (i.val + 2 - ringH r) + ringH r by omega)).trans
              (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [hB2]; split_ifs <;> omega
      · rw [← hj2]; split_ifs <;> omega
  exact hik.reachable.trans hjk.reachable

/-! ## Structure of the ring block `ringBlockGraph r` -/

private def nextB (r : ℕ) (u : Fin (ringB r)) : Fin (ringB r) :=
  ⟨(u.val + 1) % ringB r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt)⟩

private def prevB (r : ℕ) (u : Fin (ringB r)) : Fin (ringB r) :=
  ⟨(u.val + ringB r - 1) % ringB r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt)⟩

private theorem nextB_prevB {r : ℕ} (u : Fin (ringB r)) : nextB r (prevB r u) = u := by
  ext
  dsimp only [nextB, prevB]
  have hu := u.isLt
  rw [Nat.mod_add_mod]
  have heq : u.val + ringB r - 1 + 1 = u.val + ringB r := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private theorem prevB_nextB {r : ℕ} (u : Fin (ringB r)) : prevB r (nextB r u) = u := by
  ext
  dsimp only [prevB, nextB]
  have hu := u.isLt
  by_cases hlt : u.val + 1 < ringB r
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : u.val + 1 + ringB r - 1 = u.val + ringB r := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · have heq : u.val + 1 = ringB r := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem ringBlockGraph_degree {r : ℕ} (hr5 : 5 ≤ r) (u : Fin (ringB r)) :
    (ringBlockGraph r).degree u =
      if u.val = 0 ∨ u.val = ringQ r then r - 1 else r := by
  rw [SimpleGraph.degree]
  have hb := ringB_ge_six hr5
  let v0 : Fin (ringB r) := ⟨0, ringB_pos hr5⟩
  let vQ : Fin (ringB r) := ⟨ringQ r, ringQ_lt_ringB hr5⟩
  by_cases h3 : r % 4 = 3
  · have hB : ringB r = r + 3 := by simp [ringB, h3]
    have hQ : ringQ r = 2 := by simp [ringQ, h3]
    have hB10 : 10 ≤ ringB r := by omega
    have h1 : ∀ v : Fin (ringB r), (v.val + ringB r - u.val) % ringB r = 1 ↔ v = nextB r u := by
      intro v; rw [sub_mod_eq_one_iff (by omega : 3 ≤ ringB r) u v, Fin.ext_iff]; rfl
    have h2 : ∀ v : Fin (ringB r), (u.val + ringB r - v.val) % ringB r = 1 ↔ v = prevB r u := by
      intro v; rw [sub_mod_eq_one_iff (by omega : 3 ≤ ringB r) v u]
      constructor
      · intro h; have hv : nextB r v = u := Fin.ext h.symm; rw [← hv, prevB_nextB]
      · intro h; rw [h]; exact (congrArg Fin.val (nextB_prevB u)).symm
    have hne_np : ∀ x : Fin (ringB r), nextB r x ≠ x ∧ prevB r x ≠ x ∧ nextB r x ≠ prevB r x := by
      intro x
      have hx := x.isLt
      have hN : (x.val + 1) % ringB r = if x.val + 1 < ringB r then x.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : x.val + 1 = ringB r := by omega
          rw [this, Nat.mod_self]
      have hP : (x.val + ringB r - 1) % ringB r = if x.val = 0 then ringB r - 1 else x.val - 1 := by
        split_ifs with hz
        · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        · have h1 : x.val + ringB r - 1 = (x.val - 1) + ringB r := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · intro h; have hv := congrArg Fin.val h; dsimp only [nextB] at hv; rw [hN] at hv; split_ifs at hv <;> omega
      · intro h; have hv := congrArg Fin.val h; dsimp only [prevB] at hv; rw [hP] at hv; split_ifs at hv <;> omega
      · intro h; have hv := congrArg Fin.val h; dsimp only [nextB, prevB] at hv; rw [hN, hP] at hv; split_ifs at hv <;> omega
    by_cases hu0 : u.val = 0
    · simp only [hu0, true_or, ↓reduceIte]
      have hu_eq : u = v0 := Fin.ext hu0
      subst hu_eq
      let S : Finset (Fin (ringB r)) := {v0, nextB r v0, prevB r v0, vQ}
      have hcompl : (ringBlockGraph r).neighborFinset v0 = Finset.univ \ S := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
          S, Finset.mem_insert, Finset.mem_singleton]
        change ringBlockAdj r v0 v ↔ ¬(v = v0 ∨ v = nextB r v0 ∨ v = prevB r v0 ∨ v = vQ)
        unfold ringBlockAdj
        simp only [h3, ne_eq, not_true_eq_false, false_or]
        constructor
        · rintro ⟨hne, hnoq, hn1, hn2⟩ (rfl | rfl | rfl | rfl)
          · exact hne rfl
          · exact hn1 ((h1 _).mpr rfl)
          · exact hn2 ((h2 _).mpr rfl)
          · exact hnoq (Or.inl ⟨rfl, rfl⟩)
        · intro hnot
          refine ⟨fun h => hnot (Or.inl h.symm), ?_, fun h => hnot (Or.inr (Or.inl ((h1 _).mp h))),
            fun h => hnot (Or.inr (Or.inr (Or.inl ((h2 _).mp h))))⟩
          rintro (⟨_, hvq⟩ | ⟨h0q, _⟩)
          · exact hnot (Or.inr (Or.inr (Or.inr (Fin.ext hvq))))
          · dsimp only [v0] at h0q; omega
      have hcardS : S.card = 4 := by
        dsimp only [S]
        have hnp := hne_np v0
        have hvQ_ne0 : vQ ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp only [v0, vQ] at this; omega
        have hvQ_neN : vQ ≠ nextB r v0 := by
          intro h; have := congrArg Fin.val h; dsimp only [v0, vQ, nextB] at this
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
        have hvQ_neP : vQ ≠ prevB r v0 := by
          intro h; have := congrArg Fin.val h; dsimp only [v0, vQ, prevB] at this
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvQ_neP.symm]
        · simp [hnp.2.2, hvQ_neN.symm]
        · simp [hnp.1.symm, hnp.2.1.symm, hvQ_ne0.symm]
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcardS, hB]
      omega
    · by_cases huQ : u.val = ringQ r
      · simp only [huQ, or_true, ↓reduceIte]
        have hu_eq : u = vQ := Fin.ext huQ
        subst hu_eq
        let S : Finset (Fin (ringB r)) := {vQ, nextB r vQ, prevB r vQ, v0}
        have hcompl : (ringBlockGraph r).neighborFinset vQ = Finset.univ \ S := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
            S, Finset.mem_insert, Finset.mem_singleton]
          change ringBlockAdj r vQ v ↔ ¬(v = vQ ∨ v = nextB r vQ ∨ v = prevB r vQ ∨ v = v0)
          unfold ringBlockAdj
          simp only [h3, ne_eq, not_true_eq_false, false_or]
          constructor
          · rintro ⟨hne, hnoq, hn1, hn2⟩ (rfl | rfl | rfl | rfl)
            · exact hne rfl
            · exact hn1 ((h1 _).mpr rfl)
            · exact hn2 ((h2 _).mpr rfl)
            · exact hnoq (Or.inr ⟨rfl, rfl⟩)
          · intro hnot
            refine ⟨fun h => hnot (Or.inl h.symm), ?_, fun h => hnot (Or.inr (Or.inl ((h1 _).mp h))),
              fun h => hnot (Or.inr (Or.inr (Or.inl ((h2 _).mp h))))⟩
            rintro (⟨hq0, _⟩ | ⟨_, hv0⟩)
            · dsimp only [vQ] at hq0; omega
            · exact hnot (Or.inr (Or.inr (Or.inr (Fin.ext hv0))))
        have hcardS : S.card = 4 := by
          dsimp only [S]
          have hnp := hne_np vQ
          have hv0_neQ : v0 ≠ vQ := by intro h; have := congrArg Fin.val h; dsimp only [v0, vQ] at this; omega
          have hv0_neN : v0 ≠ nextB r vQ := by
            intro h; have := congrArg Fin.val h; dsimp only [v0, vQ, nextB] at this
            rw [hQ, Nat.mod_eq_of_lt (by omega)] at this; omega
          have hv0_neP : v0 ≠ prevB r vQ := by
            intro h; have := congrArg Fin.val h; dsimp only [v0, vQ, prevB] at this
            rw [hQ] at this
            have heq : 2 + ringB r - 1 = 1 + ringB r := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hv0_neP.symm]
          · simp [hnp.2.2, hv0_neN.symm]
          · simp [hnp.1.symm, hnp.2.1.symm, hv0_neQ.symm]
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcardS, hB]
        omega
      · simp only [hu0, huQ, or_self, ↓reduceIte]
        let S : Finset (Fin (ringB r)) := {u, nextB r u, prevB r u}
        have hcompl : (ringBlockGraph r).neighborFinset u = Finset.univ \ S := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
            S, Finset.mem_insert, Finset.mem_singleton]
          change ringBlockAdj r u v ↔ ¬(v = u ∨ v = nextB r u ∨ v = prevB r u)
          unfold ringBlockAdj
          simp only [h3, ne_eq, not_true_eq_false, false_or, hu0, huQ, false_and, or_self, not_false_eq_true, true_and]
          constructor
          · rintro ⟨hne, hn1, hn2⟩ (rfl | rfl | rfl)
            · exact hne rfl
            · exact hn1 ((h1 _).mpr rfl)
            · exact hn2 ((h2 _).mpr rfl)
          · intro hnot
            exact ⟨fun h => hnot (Or.inl h.symm), fun h => hnot (Or.inr (Or.inl ((h1 _).mp h))),
              fun h => hnot (Or.inr (Or.inr ((h2 _).mp h)))⟩
        have hcardS : S.card = 3 := by
          dsimp only [S]
          have hnp := hne_np u
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hnp.2.2]
          · simp [hnp.1.symm, hnp.2.1.symm]
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcardS, hB]
        omega
  · have hB : ringB r = r + 1 := by simp [ringB, h3]
    have hQ : ringQ r = 1 := by simp [ringQ, h3]
    by_cases hu0 : u.val = 0
    · simp only [hu0, true_or, ↓reduceIte]
      have hu_eq : u = v0 := Fin.ext hu0
      subst hu_eq
      have hcompl : (ringBlockGraph r).neighborFinset v0 = Finset.univ \ {v0, vQ} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        change ringBlockAdj r v0 v ↔ ¬(v = v0 ∨ v = vQ)
        unfold ringBlockAdj
        simp only [ne_eq, h3, not_false_eq_true, true_or, and_true]
        constructor
        · rintro ⟨hne, hnoq⟩ (rfl | rfl)
          · exact hne rfl
          · exact hnoq (Or.inl ⟨rfl, rfl⟩)
        · intro hnot
          refine ⟨fun h => hnot (Or.inl h.symm), ?_⟩
          rintro (⟨_, hvq⟩ | ⟨h0q, _⟩)
          · exact hnot (Or.inr (Fin.ext hvq))
          · dsimp only [v0] at h0q; omega
      have hne0Q : v0 ≠ vQ := by intro h; have := congrArg Fin.val h; dsimp only [v0, vQ] at this; omega
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne0Q, hB]
      omega
    · by_cases huQ : u.val = ringQ r
      · simp only [huQ, or_true, ↓reduceIte]
        have hu_eq : u = vQ := Fin.ext huQ
        subst hu_eq
        have hcompl : (ringBlockGraph r).neighborFinset vQ = Finset.univ \ {vQ, v0} := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          change ringBlockAdj r vQ v ↔ ¬(v = vQ ∨ v = v0)
          unfold ringBlockAdj
          simp only [ne_eq, h3, not_false_eq_true, true_or, and_true]
          constructor
          · rintro ⟨hne, hnoq⟩ (rfl | rfl)
            · exact hne rfl
            · exact hnoq (Or.inr ⟨rfl, rfl⟩)
          · intro hnot
            refine ⟨fun h => hnot (Or.inl h.symm), ?_⟩
            rintro (⟨hq0, _⟩ | ⟨_, hv0⟩)
            · dsimp only [vQ] at hq0; omega
            · exact hnot (Or.inr (Fin.ext hv0))
        have hneQ0 : vQ ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp only [v0, vQ] at this; omega
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hneQ0, hB]
        omega
      · simp only [hu0, huQ, or_self, ↓reduceIte]
        have hcompl : (ringBlockGraph r).neighborFinset u = Finset.univ \ {u} := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          change ringBlockAdj r u v ↔ v ≠ u
          unfold ringBlockAdj
          simp only [ne_eq, h3, not_false_eq_true, true_or, and_true, hu0, huQ, false_and, or_self,
            ne_comm]
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton, hB]
        omega

theorem ringBlockGraph_even_edges {r : ℕ} (hr5 : 5 ≤ r) (hr4 : r % 4 ≠ 0) :
    Even (ringBlockGraph r).edgeFinset.card := by
  have hsum := (ringBlockGraph r).sum_degrees_eq_twice_card_edges
  let v0 : Fin (ringB r) := ⟨0, ringB_pos hr5⟩
  let vQ : Fin (ringB r) := ⟨ringQ r, ringQ_lt_ringB hr5⟩
  have hne0Q : v0 ≠ vQ := by
    intro h; have := congrArg Fin.val h; dsimp only [v0, vQ] at this; exact ringQ_ne_zero r this.symm
  have hadd : ∑ u : Fin (ringB r), ((ringBlockGraph r).degree u + (if u = v0 ∨ u = vQ then 1 else 0)) =
      ringB r * r := by
    have hpt : ∀ u : Fin (ringB r),
        (ringBlockGraph r).degree u + (if u = v0 ∨ u = vQ then 1 else 0) = r := by
      intro u
      rw [ringBlockGraph_degree hr5 u]
      have hiff : (u.val = 0 ∨ u.val = ringQ r) ↔ (u = v0 ∨ u = vQ) := by
        simp [Fin.ext_iff, v0, vQ]
      simp only [hiff]
      split_ifs <;> omega
    simp [hpt]
  rw [Finset.sum_add_distrib, hsum] at hadd
  have htwo : ∑ u : Fin (ringB r), (if u = v0 ∨ u = vQ then 1 else 0) = 2 := by
    have hfilt : (Finset.univ.filter (fun u : Fin (ringB r) => u = v0 ∨ u = vQ)) = {v0, vQ} := by
      ext u; simp
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_pair hne0Q]
  rw [htwo] at hadd
  -- Show `(ringB r * r) % 4 = 2` for `r % 4 ∈ {1, 2, 3}`
  have hmod2 : (ringB r * r) % 4 = 2 := by
    unfold ringB
    split_ifs with h3
    · rw [Nat.mul_mod, Nat.add_mod, h3]
    · have h12 : r % 4 = 1 ∨ r % 4 = 2 := by omega
      rcases h12 with h1 | h2
      · rw [Nat.mul_mod, Nat.add_mod, h1]
      · rw [Nat.mul_mod, Nat.add_mod, h2]
  exact ⟨(ringBlockGraph r).edgeFinset.card / 2, by omega⟩

/-- Explicit bijection `Fin (ringB r) → Fin (ringB r)` defining a Hamiltonian path of
`ringBlockGraph r` from `0` to `ringQ r`. -/
def blockHamFn (r : ℕ) (hr5 : 5 ≤ r) (i : Fin (ringB r)) : Fin (ringB r) :=
  if h3 : r % 4 = 3 then
    let b := ringB r
    let t := b / 2
    if i.val = 0 then ⟨0, ringB_pos hr5⟩
    else if h1 : i.val + 1 < t then ⟨2 * i.val + 2, by
      have : ringB r = r + 3 := by simp [ringB, h3]
      omega⟩
    else if h2 : i.val + 1 < b then ⟨2 * (i.val - (t - 1)) + 1, by
      have : ringB r = r + 3 := by simp [ringB, h3]
      omega⟩
    else ⟨2, by
      have : ringB r = r + 3 := by simp [ringB, h3]
      omega⟩
  else
    if i.val = 0 then ⟨0, ringB_pos hr5⟩
    else if h1 : i.val + 1 < ringB r then ⟨i.val + 1, h1⟩
    else ⟨1, by
      have : ringB r = r + 1 := by simp [ringB, h3]
      omega⟩

theorem blockHamFn_zero (r : ℕ) (hr5 : 5 ≤ r) :
    blockHamFn r hr5 ⟨0, ringB_pos hr5⟩ = ⟨0, ringB_pos hr5⟩ := by
  unfold blockHamFn; simp only [↓reduceIte]; split_ifs <;> rfl

theorem blockHamFn_last (r : ℕ) (hr5 : 5 ≤ r) :
    blockHamFn r hr5 ⟨ringB r - 1, by have := ringB_ge_six hr5; omega⟩ =
      ⟨ringQ r, ringQ_lt_ringB hr5⟩ := by
  ext
  unfold blockHamFn ringQ
  have hb := ringB_ge_six hr5
  by_cases h3 : r % 4 = 3
  · have hB : ringB r = r + 3 := by simp [ringB, h3]
    simp only [h3, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> (try dsimp only) <;> omega
  · have hB : ringB r = r + 1 := by simp [ringB, h3]
    simp only [h3, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> (try dsimp only) <;> omega

theorem blockHamFn_injective (r : ℕ) (hr5 : 5 ≤ r) :
    Function.Injective (blockHamFn r hr5) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  ext
  unfold blockHamFn at hv
  have hi := i.isLt; have hj := j.isLt
  have hb := ringB_ge_six hr5
  by_cases h3 : r % 4 = 3
  · have hB : ringB r = r + 3 := by simp [ringB, h3]
    have hev : ringB r % 2 = 0 := by omega
    simp only [h3, ↓reduceDIte] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  · have hB : ringB r = r + 1 := by simp [ringB, h3]
    simp only [h3, ↓reduceDIte] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega

theorem blockHamFn_step (r : ℕ) (hr5 : 5 ≤ r) (i : ℕ) (hi : i + 1 < ringB r) :
    (ringBlockGraph r).Adj
      (blockHamFn r hr5 ⟨i, by omega⟩) (blockHamFn r hr5 ⟨i + 1, hi⟩) := by
  change ringBlockAdj r _ _
  unfold ringBlockAdj
  have hb := ringB_ge_six hr5
  have hne : blockHamFn r hr5 ⟨i, by omega⟩ ≠ blockHamFn r hr5 ⟨i + 1, hi⟩ := by
    intro h
    have := blockHamFn_injective r hr5 h
    simp [Fin.ext_iff] at this
  refine ⟨hne, ?_, ?_⟩
  · -- Not the forbidden chord `{0, ringQ r}`
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · by_cases h3 : r % 4 = 3
      · have hB : ringB r = r + 3 := by simp [ringB, h3]
        have hQ : ringQ r = 2 := by simp [ringQ, h3]
        have hB10 : 10 ≤ ringB r := by omega
        unfold blockHamFn at h1 h2
        simp only [h3, ↓reduceDIte, hQ] at h1 h2
        split_ifs at h1 h2
        all_goals ((try dsimp only at h1 h2); omega)
      · have hB : ringB r = r + 1 := by simp [ringB, h3]
        have hQ : ringQ r = 1 := by simp [ringQ, h3]
        unfold blockHamFn at h1 h2
        simp only [h3, ↓reduceDIte, hQ] at h1 h2
        split_ifs at h1 h2
        all_goals ((try dsimp only at h1 h2); omega)
    · by_cases h3 : r % 4 = 3
      · have hB : ringB r = r + 3 := by simp [ringB, h3]
        have hQ : ringQ r = 2 := by simp [ringQ, h3]
        have hB10 : 10 ≤ ringB r := by omega
        unfold blockHamFn at h1 h2
        simp only [h3, ↓reduceDIte, hQ] at h1 h2
        split_ifs at h1 h2
        all_goals ((try dsimp only at h1 h2); omega)
      · have hB : ringB r = r + 1 := by simp [ringB, h3]
        have hQ : ringQ r = 1 := by simp [ringQ, h3]
        unfold blockHamFn at h1 h2
        simp only [h3, ↓reduceDIte, hQ] at h1 h2
        split_ifs at h1 h2
        all_goals ((try dsimp only at h1 h2); omega)
  · -- When `r % 4 = 3`, not adjacent on `C_{ringB r}` (cyclic distance ∈ {2, 3, 4}, `ringB r ≥ 10`)
    by_cases h3 : r % 4 = 3
    · right
      have hB : ringB r = r + 3 := by simp [ringB, h3]
      have hB10 : 10 ≤ ringB r := by omega
      have hev : ringB r % 2 = 0 := by omega
      have h1 : ∀ a b : ℕ, a < ringB r → b < ringB r →
          ((b ≥ a + 2 ∧ b ≤ a + 4) ∨ (a ≥ b + 2 ∧ a ≤ b + 4) ∨
           (b + ringB r ≥ a + 2 ∧ b + ringB r ≤ a + 4) ∨
           (a + ringB r ≥ b + 2 ∧ a + ringB r ≤ b + 4)) →
          (b + ringB r - a) % ringB r ≠ 1 ∧ (a + ringB r - b) % ringB r ≠ 1 := by
        intro a b ha hb hdist
        have hm1 : (b + ringB r - a) % ringB r = if a ≤ b then b - a else b + ringB r - a := by
          split_ifs with hle
          · exact (congrArg (· % ringB r) (show b + ringB r - a = (b - a) + ringB r by omega)).trans
              (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
          · exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (a + ringB r - b) % ringB r = if b ≤ a then a - b else a + ringB r - b := by
          split_ifs with hle
          · exact (congrArg (· % ringB r) (show a + ringB r - b = (a - b) + ringB r by omega)).trans
              (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2]
        split_ifs <;> omega
      apply h1 _ _ (blockHamFn r hr5 ⟨i, by omega⟩).isLt (blockHamFn r hr5 ⟨i + 1, hi⟩).isLt
      have hval : ∀ (k : ℕ) (hk : k < ringB r), (blockHamFn r hr5 ⟨k, hk⟩).val =
          if k = 0 then 0
          else if k + 1 < ringB r / 2 then 2 * k + 2
          else if k + 1 < ringB r then 2 * (k - (ringB r / 2 - 1)) + 1
          else 2 := by
        intro k hk; unfold blockHamFn; simp only [h3, ↓reduceDIte]; split_ifs <;> rfl
      rw [hval i (by omega), hval (i + 1) hi]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte, show ¬((0 : ℕ) + 1 = 0) by omega,
          show (0 : ℕ) + 1 + 1 < ringB r / 2 by omega]
        left; exact ⟨by omega, by omega⟩
      · by_cases hi1 : i + 1 < ringB r / 2
        · by_cases hi2 : (i + 1) + 1 < ringB r / 2
          · simp only [hi0, hi1, hi2, show ¬(i + 1 = 0) by omega, ↓reduceIte]
            left; exact ⟨by omega, by omega⟩
          · simp only [hi0, hi1, hi2, show ¬(i + 1 = 0) by omega,
              show (i + 1) + 1 < ringB r by omega, ↓reduceIte]
            right; right; left; exact ⟨by omega, by omega⟩
        · by_cases hi2 : (i + 1) + 1 < ringB r
          · simp only [hi0, hi1, hi2, show ¬(i + 1 = 0) by omega,
              show i + 1 < ringB r by omega, show ¬((i + 1) + 1 < ringB r / 2) by omega, ↓reduceIte]
            left; exact ⟨by omega, by omega⟩
          · simp only [hi0, hi1, hi2, show ¬(i + 1 = 0) by omega,
              show i + 1 < ringB r by omega, show ¬((i + 1) + 1 < ringB r / 2) by omega, ↓reduceIte]
            right; right; left; exact ⟨by omega, by omega⟩
    · left; exact h3

theorem ringBlockGraph_connected {r : ℕ} (hr5 : 5 ≤ r) : (ringBlockGraph r).Connected := by
  have hb := ringB_pos hr5
  have : Nonempty (Fin (ringB r)) := ⟨⟨0, hb⟩⟩
  let p := hamPathOfFn hb (blockHamFn r hr5) (blockHamFn_step r hr5)
  have hp : p.IsHamiltonian := hamPathOfFn_isHamiltonian hb (blockHamFn r hr5)
    (blockHamFn_injective r hr5) (blockHamFn_step r hr5)
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hu : u ∈ p.support := List.count_pos_iff.mp (by rw [hp u]; omega)
  have hv : v ∈ p.support := List.count_pos_iff.mp (by rw [hp v]; omega)
  exact ((p.takeUntil u hu).reachable.symm).trans (p.takeUntil v hv).reachable

theorem ringBlockGraph_has_edge {r : ℕ} (hr5 : 5 ≤ r) :
    ∃ u v : Fin (ringB r), (ringBlockGraph r).Adj u v := by
  have hb := ringB_ge_six hr5
  exact ⟨blockHamFn r hr5 ⟨0, by omega⟩, blockHamFn r hr5 ⟨1, by omega⟩,
    blockHamFn_step r hr5 0 (by omega)⟩

/-! ## Structure of the ring graph `ringGraph r` -/

theorem ringGraph_regular {r : ℕ} (hr5 : 5 ≤ r) :
    (ringGraph r).IsRegularOfDegree r := by
  intro x
  rw [SimpleGraph.degree]
  let v0 : Fin (ringB r) := ⟨0, ringB_pos hr5⟩
  let vQ : Fin (ringB r) := ⟨ringQ r, ringQ_lt_ringB hr5⟩
  have hQne0 : ringQ r ≠ 0 := ringQ_ne_zero r
  cases x with
  | hub i =>
    let S₁ : Finset (RVert r) := ((hubGraph r).neighborFinset i).map
      ⟨RVert.hub, fun _ _ h => by cases h; rfl⟩
    let S₂ : Finset (RVert r) := {RVert.blk i v0, RVert.blk (prevHub r i) vQ}
    have hEq : (ringGraph r).neighborFinset (.hub i) = S₁ ∪ S₂ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        S₁, S₂, Finset.mem_insert, Finset.mem_singleton]
      cases y with
      | hub j =>
        simp only [reduceCtorEq, or_self, or_false]
        constructor
        · intro h; exact ⟨j, h, rfl⟩
        · rintro ⟨j', hj', hEq⟩; cases hEq; exact hj'
      | blk j v =>
        simp only [reduceCtorEq, and_false, exists_false, false_or]
        change (i = j ∧ v.val = 0) ∨ (i.val = (j.val + 1) % ringH r ∧ v.val = ringQ r) ↔
          RVert.blk j v = RVert.blk i v0 ∨ RVert.blk j v = RVert.blk (prevHub r i) vQ
        constructor
        · rintro (⟨rfl, hv0⟩ | ⟨hi, hvq⟩)
          · left; congr 1; exact Fin.ext hv0
          · right
            have hj : j = prevHub r i := by
              have hnxt : nextHub r j = i := Fin.ext hi.symm
              rw [← hnxt, prevHub_nextHub]
            subst hj; congr 1; exact Fin.ext hvq
        · rintro (h1 | h2)
          · cases h1; left; exact ⟨rfl, rfl⟩
          · cases h2; right; exact ⟨(prevHub_succ_mod i).symm, rfl⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [S₁, Finset.mem_map] at hy1
      obtain ⟨j, _, rfl⟩ := hy1
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at hy2
    have hne2 : RVert.blk i v0 ≠ RVert.blk (prevHub r i) vQ := by
      intro h; injection h with _ hv; exact hQne0 (congrArg Fin.val hv).symm
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_pair hne2]
    have hdegH := hubGraph_regular hr5 i
    rw [SimpleGraph.degree] at hdegH
    rw [hdegH]; omega
  | blk i u =>
    let S₁ : Finset (RVert r) := ((ringBlockGraph r).neighborFinset u).map
      ⟨RVert.blk i, fun _ _ h => by cases h; rfl⟩
    have hdegB := ringBlockGraph_degree hr5 u
    rw [SimpleGraph.degree] at hdegB
    by_cases hu0 : u.val = 0
    · have hEq : (ringGraph r).neighborFinset (.blk i u) = S₁ ∪ {RVert.hub i} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
          S₁, Finset.mem_singleton]
        cases y with
        | hub j =>
          simp only [reduceCtorEq, and_false, exists_false, false_or]
          change (j = i ∧ u.val = 0) ∨ (j.val = (i.val + 1) % ringH r ∧ u.val = ringQ r) ↔
            RVert.hub j = RVert.hub i
          constructor
          · rintro (⟨rfl, _⟩ | ⟨_, hq⟩)
            · rfl
            · exact (hQne0 (hq.symm.trans hu0)).elim
          · intro h; cases h; left; exact ⟨rfl, hu0⟩
        | blk j v =>
          simp only [reduceCtorEq, or_false]
          change (i = j ∧ (ringBlockGraph r).Adj u v) ↔ ∃ w, (ringBlockGraph r).Adj u w ∧ RVert.blk i w = RVert.blk j v
          constructor
          · rintro ⟨rfl, hadj⟩; exact ⟨v, hadj, rfl⟩
          · rintro ⟨w, hadj, hEq⟩; cases hEq; exact ⟨rfl, hadj⟩
      have hdisj : Disjoint S₁ {RVert.hub i} := by
        rw [Finset.disjoint_singleton_right]
        simp [S₁]
      rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton, hdegB]
      simp only [hu0, true_or, ↓reduceIte]; omega
    · by_cases huQ : u.val = ringQ r
      · have hEq : (ringGraph r).neighborFinset (.blk i u) = S₁ ∪ {RVert.hub (nextHub r i)} := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
            S₁, Finset.mem_singleton]
          cases y with
          | hub j =>
            simp only [reduceCtorEq, and_false, exists_false, false_or]
            change (j = i ∧ u.val = 0) ∨ (j.val = (i.val + 1) % ringH r ∧ u.val = ringQ r) ↔
              RVert.hub j = RVert.hub (nextHub r i)
            constructor
            · rintro (⟨_, h0⟩ | ⟨hj, _⟩)
              · exact (hu0 h0).elim
              · congr 1; exact Fin.ext hj
            · intro h; cases h; right; exact ⟨rfl, huQ⟩
          | blk j v =>
            simp only [reduceCtorEq, or_false]
            change (i = j ∧ (ringBlockGraph r).Adj u v) ↔ ∃ w, (ringBlockGraph r).Adj u w ∧ RVert.blk i w = RVert.blk j v
            constructor
            · rintro ⟨rfl, hadj⟩; exact ⟨v, hadj, rfl⟩
            · rintro ⟨w, hadj, hEq⟩; cases hEq; exact ⟨rfl, hadj⟩
        have hdisj : Disjoint S₁ {RVert.hub (nextHub r i)} := by
          rw [Finset.disjoint_singleton_right]
          simp [S₁]
        rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton, hdegB]
        simp only [huQ, or_true, ↓reduceIte]; omega
      · have hEq : (ringGraph r).neighborFinset (.blk i u) = S₁ := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, S₁]
          cases y with
          | hub j =>
            simp only [reduceCtorEq, and_false, exists_false, iff_false]
            change ¬((j = i ∧ u.val = 0) ∨ (j.val = (i.val + 1) % ringH r ∧ u.val = ringQ r))
            rintro (⟨_, h0⟩ | ⟨_, hq⟩)
            · exact hu0 h0
            · exact huQ hq
          | blk j v =>
            change (i = j ∧ (ringBlockGraph r).Adj u v) ↔ ∃ w, (ringBlockGraph r).Adj u w ∧ RVert.blk i w = RVert.blk j v
            constructor
            · rintro ⟨rfl, hadj⟩; exact ⟨v, hadj, rfl⟩
            · rintro ⟨w, hadj, hEq⟩; cases hEq; exact ⟨rfl, hadj⟩
        rw [hEq, Finset.card_map, hdegB]
        simp only [hu0, huQ, or_self, ↓reduceIte]

theorem ringGraph_even_edges {r : ℕ} (hr5 : 5 ≤ r) (hr4 : r % 4 ≠ 0) :
    Even (ringGraph r).edgeFinset.card := by
  have hsum := (ringGraph r).sum_degrees_eq_twice_card_edges
  have hreg := ringGraph_regular hr5
  have hcard : Fintype.card (RVert r) = ringH r * (ringB r + 1) := by
    rw [Fintype.card_congr (RVert.equivSum r), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hlhs : ∑ v : RVert r, (ringGraph r).degree v = ringH r * (ringB r + 1) * r := by
    simp [hreg _, hcard]
  rw [hlhs] at hsum
  have hdvd : 4 ∣ ringH r * (ringB r + 1) * r := by
    unfold ringH ringB
    split_ifs with h3
    · have : 4 ∣ r + 1 := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _
    · have h12 : r % 4 = 1 ∨ r % 4 = 2 := by omega
      rcases h12 with h1 | h2
      · have : 4 ∣ r - 1 := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _
      · have hA : 2 ∣ (r + 1 + 1) := by omega
        have hB : 2 ∣ r := by omega
        obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ := hB
        have h1 : (r - 1) * (r + 1 + 1) * r = (r - 1) * (2 * a) * (2 * b) :=
          congrArg₂ (· * ·) (congrArg ((r - 1) * ·) ha) hb
        refine ⟨(r - 1) * a * b, h1.trans ?_⟩
        calc (r - 1) * (2 * a) * (2 * b)
            = (2 * 2) * ((r - 1) * a * b) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = 4 * ((r - 1) * a * b) := rfl
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨m, by omega⟩

/-- Cyclic vertex enumeration of `R_r` following `u_0, B_0, u_1, B_1, ..., u_{h-1}, B_{h-1}`. -/
def ringHamVert (r : ℕ) (hr5 : 5 ≤ r) (t : Fin (ringH r * (ringB r + 1))) : RVert r :=
  let s := ringB r + 1
  let i : Fin (ringH r) := ⟨t.val / s, Nat.div_lt_of_lt_mul (Nat.mul_comm (ringH r) s ▸ t.isLt)⟩
  let j := t.val % s
  if hj : j = 0 then RVert.hub i
  else RVert.blk i (blockHamFn r hr5 ⟨j - 1, by
    have : j < s := Nat.mod_lt _ (by omega)
    omega⟩)

theorem ringHamVert_injective (r : ℕ) (hr5 : 5 ≤ r) :
    Function.Injective (ringHamVert r hr5) := by
  intro t₁ t₂ h
  let s := ringB r + 1
  unfold ringHamVert at h
  dsimp only at h
  by_cases h1 : t₁.val % (ringB r + 1) = 0 <;> by_cases h2 : t₂.val % (ringB r + 1) = 0
  · simp only [h1, h2, ↓reduceDIte] at h
    injection h with hi
    have hq : t₁.val / (ringB r + 1) = t₂.val / (ringB r + 1) := congrArg Fin.val hi
    ext
    rw [← Nat.div_add_mod t₁.val (ringB r + 1), ← Nat.div_add_mod t₂.val (ringB r + 1), hq, h1, h2]
  · simp only [h1, h2, ↓reduceDIte] at h
    cases h
  · simp only [h1, h2, ↓reduceDIte] at h
    cases h
  · simp only [h1, h2, ↓reduceDIte] at h
    injection h with hi hbf
    have hq : t₁.val / (ringB r + 1) = t₂.val / (ringB r + 1) := congrArg Fin.val hi
    have hfn := blockHamFn_injective r hr5 hbf
    have hj : t₁.val % (ringB r + 1) - 1 = t₂.val % (ringB r + 1) - 1 := congrArg Fin.val hfn
    have hmod : t₁.val % (ringB r + 1) = t₂.val % (ringB r + 1) := by omega
    ext
    rw [← Nat.div_add_mod t₁.val (ringB r + 1), ← Nat.div_add_mod t₂.val (ringB r + 1), hq, hmod]

theorem ringHamVert_step (r : ℕ) (hr5 : 5 ≤ r) (k : ℕ) (hk : k < ringH r * (ringB r + 1)) :
    (ringGraph r).Adj
      (ringHamVert r hr5 ⟨k, hk⟩)
      (ringHamVert r hr5 ⟨(k + 1) % (ringH r * (ringB r + 1)),
        Nat.mod_lt _ (Nat.mul_pos (ringH_pos hr5) (by omega))⟩) := by
  let h := ringH r
  let b := ringB r
  let s := b + 1
  let N := h * s
  have hh : 4 ≤ h := ringH_ge_four hr5
  have hb : 6 ≤ b := ringB_ge_six hr5
  have hs : 0 < s := by omega
  have hN : 0 < N := Nat.mul_pos (by omega) hs
  have hdiv : k = s * (k / s) + k % s := (Nat.div_add_mod k s).symm
  have hrem : k % s < s := Nat.mod_lt _ hs
  have hquot : k / s < h := Nat.div_lt_of_lt_mul (Nat.mul_comm h s ▸ hk)
  have hstep_le : s * (k / s) + s ≤ N := by
    have hle : (k / s + 1) * s ≤ h * s := Nat.mul_le_mul_right s hquot
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / s) s] at hle
    exact hle
  by_cases hj0 : k % s = 0
  · -- From `hub i` to `blk i 0`
    have hk1_lt : k + 1 < N := by omega
    have hk1_mod : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt hk1_lt
    have hk1_q : (k + 1) / s = k / s := by
      have : k + 1 = s * (k / s) + 1 := by omega
      rw [this, Nat.mul_add_div hs, Nat.div_eq_of_lt (show 1 < s by omega), Nat.add_zero]
    have hk1_r : (k + 1) % s = 1 := by
      have : k + 1 = (k / s) * s + 1 := by rw [Nat.mul_comm]; omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only [N, s, h, b] at hj0 hk1_mod hk1_r
    unfold ringHamVert
    simp only [hj0, ↓reduceDIte, hk1_mod, hk1_r, Nat.one_ne_zero, Nat.sub_self]
    have hzero : blockHamFn r hr5 ⟨0, ringB_pos hr5⟩ = ⟨0, ringB_pos hr5⟩ := blockHamFn_zero r hr5
    change (ringGraph r).Adj (RVert.hub ⟨k / s, _⟩) (RVert.blk ⟨(k + 1) / s, _⟩ (blockHamFn r hr5 ⟨0, _⟩))
    rw [hzero]
    left
    exact ⟨Fin.ext hk1_q.symm, rfl⟩
  · by_cases hjb : k % s < b
    · -- Inside block `i`: `blockHamFn (j - 1) → blockHamFn j`
      have hk1_lt : k + 1 < N := by omega
      have hk1_mod : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt hk1_lt
      have hk1_q : (k + 1) / s = k / s := by
        have : k + 1 = s * (k / s) + (k % s + 1) := by omega
        rw [this, Nat.mul_add_div hs, Nat.div_eq_of_lt (show k % s + 1 < s by omega), Nat.add_zero]
      have hk1_r : (k + 1) % s = k % s + 1 := by
        have : k + 1 = (k / s) * s + (k % s + 1) := by rw [Nat.mul_comm]; omega
        rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      dsimp only [N, s, h, b] at hj0 hjb hk1_mod hk1_r
      unfold ringHamVert
      simp only [hj0, ↓reduceDIte, hk1_mod, hk1_r, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        Nat.add_sub_cancel]
      change (⟨k / s, _⟩ : Fin h) = ⟨(k + 1) / s, _⟩ ∧
        (ringBlockGraph r).Adj (blockHamFn r hr5 ⟨k % s - 1, _⟩) (blockHamFn r hr5 ⟨k % s, _⟩)
      refine ⟨Fin.ext hk1_q.symm, ?_⟩
      have heq : (⟨k % s, by dsimp only [s, b]; omega⟩ : Fin (ringB r)) = ⟨(k % s - 1) + 1, by dsimp only [s, b]; omega⟩ := by
        ext; dsimp only [s, b]; omega
      rw [heq]
      exact blockHamFn_step r hr5 (k % s - 1) (by dsimp only [s, b]; omega)
    · -- At end of block `i` (`k % s = b`): from `blk i q` to `hub ((i + 1) % h)`
      have hjeq : k % s = b := by omega
      have hlast : blockHamFn r hr5 ⟨b - 1, by omega⟩ = ⟨ringQ r, ringQ_lt_ringB hr5⟩ :=
        blockHamFn_last r hr5
      by_cases hwrap : k + 1 < N
      · have hk1_mod : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt hwrap
        have hk1_eq : k + 1 = (k / s + 1) * s := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / s) s]; omega
        have hk1_q : (k + 1) / s = (k / s + 1) % h := by
          rw [hk1_eq, Nat.mul_div_cancel _ hs]
          have hlt : k / s + 1 < h := by
            by_contra hge
            have : k / s + 1 = h := by omega
            have : k + 1 = N := by rw [hk1_eq, this]
            omega
          exact (Nat.mod_eq_of_lt hlt).symm
        have hk1_r : (k + 1) % s = 0 := by rw [hk1_eq, Nat.mul_mod_left]
        dsimp only [N, s, h, b] at hj0 hjeq hk1_mod hk1_r
        unfold ringHamVert
        simp only [hj0, ↓reduceDIte, hk1_mod, hk1_r]
        change ((⟨(k + 1) / s, _⟩ : Fin h) = ⟨k / s, _⟩ ∧ (blockHamFn r hr5 ⟨k % s - 1, _⟩).val = 0) ∨
          ((k + 1) / s = (k / s + 1) % h ∧ (blockHamFn r hr5 ⟨k % s - 1, _⟩).val = ringQ r)
        right
        refine ⟨hk1_q, ?_⟩
        have hfin : (⟨k % s - 1, by dsimp only [s, b]; omega⟩ : Fin (ringB r)) = ⟨b - 1, by omega⟩ := by
          ext; dsimp only [s, b]; omega
        rw [hfin, hlast]
      · have hk1_eq : k + 1 = N := by omega
        have hk1_mod : (k + 1) % N = 0 := by rw [hk1_eq, Nat.mod_self]
        have hq_last : k / s + 1 = h := by
          have hmul : (k / s + 1) * s = h * s := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / s) s]; omega
          exact Nat.eq_of_mul_eq_mul_right hs hmul
        dsimp only [N, s, h, b] at hj0 hjeq hk1_mod
        unfold ringHamVert
        simp only [hj0, ↓reduceDIte, hk1_mod, Nat.zero_mod, Nat.zero_div]
        change ((⟨0, _⟩ : Fin h) = ⟨k / s, _⟩ ∧ (blockHamFn r hr5 ⟨k % s - 1, _⟩).val = 0) ∨
          (0 = (k / s + 1) % h ∧ (blockHamFn r hr5 ⟨k % s - 1, _⟩).val = ringQ r)
        right
        refine ⟨by rw [hq_last, Nat.mod_self], ?_⟩
        have hfin : (⟨k % s - 1, by dsimp only [s, b]; omega⟩ : Fin (ringB r)) = ⟨b - 1, by omega⟩ := by
          ext; dsimp only [s, b]; omega
        rw [hfin, hlast]

theorem ringGraph_hamiltonianCycle {r : ℕ} (hr5 : 5 ≤ r) :
    ∃ p : (ringGraph r).Walk (RVert.hub ⟨0, ringH_pos hr5⟩) (RVert.hub ⟨0, ringH_pos hr5⟩),
      p.IsHamiltonianCycle := by
  let N := ringH r * (ringB r + 1)
  have hN3 : 3 ≤ N := by
    have h1 := ringH_ge_four hr5; have h2 := ringB_ge_six hr5
    exact le_trans (by decide : 3 ≤ 4 * 7) (Nat.mul_le_mul h1 (by omega))
  have hNpos : 0 < N := by omega
  let f := ringHamVert r hr5
  let L := List.ofFn f
  have hne : L ≠ [] := by
    intro h; have := congrArg List.length h; have hhp := ringH_pos hr5; simp [L] at this; omega
  have hhd : L.head hne = RVert.hub ⟨0, ringH_pos hr5⟩ := by
    simp only [L, List.head_ofFn, f, ringHamVert]
    simp
  have hcons : L.head hne :: L.tail = L := List.cons_head_tail hne
  have hchain : List.IsChain (ringGraph r).Adj (L.head hne :: (L.tail ++ [L.head hne])) := by
    have hlist : L.head hne :: (L.tail ++ [L.head hne]) = L ++ [L.head hne] := by
      rw [← List.cons_append, hcons]
    rw [hlist]
    refine list_isChain_of_getElem (L ++ [L.head hne]) (fun i hi => ?_)
    have hiN : i < N := by simp [L] at hi; omega
    have hcur : (L ++ [L.head hne])[i]'(by omega) = f ⟨i, hiN⟩ := by
      rw [List.getElem_append_left (by simp [L]; exact hiN)]
      simp [L]
    rw [hcur]
    by_cases hlt : i + 1 < N
    · have hnxt : (L ++ [L.head hne])[i + 1]'hi = f ⟨i + 1, hlt⟩ := by
        rw [List.getElem_append_left (by simp [L]; exact hlt)]
        simp [L]
      rw [hnxt]
      have hst := ringHamVert_step r hr5 i hiN
      have hmod : (⟨(i + 1) % (ringH r * (ringB r + 1)), Nat.mod_lt _ hNpos⟩ :
          Fin (ringH r * (ringB r + 1))) = ⟨i + 1, hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      dsimp only [f]
      rwa [hmod] at hst
    · have hieq : i + 1 = N := by omega
      have hnxt : (L ++ [L.head hne])[i + 1]'hi = f ⟨0, hNpos⟩ := by
        rw [List.getElem_append_right (by simp [L]; omega)]
        simp [L, List.head_ofFn]
      rw [hnxt]
      have hst := ringHamVert_step r hr5 i hiN
      have hmod : (⟨(i + 1) % (ringH r * (ringB r + 1)), Nat.mod_lt _ hNpos⟩ :
          Fin (ringH r * (ringB r + 1))) = ⟨0, hNpos⟩ :=
        Fin.ext (by dsimp only; rw [hieq, Nat.mod_self])
      dsimp only [f]
      rwa [hmod] at hst
  have hnodup : (L.head hne :: L.tail).Nodup := by
    rw [hcons]
    exact List.nodup_ofFn.mpr (ringHamVert_injective r hr5)
  have hcard : Fintype.card (RVert r) = N := by
    rw [Fintype.card_congr (RVert.equivSum r), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    dsimp only [N]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hsurj : Function.Surjective f := by
    have hinj := ringHamVert_injective r hr5
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
    exact hbij.2
  have hmem : ∀ v : RVert r, v ∈ L.head hne :: L.tail := by
    intro v; rw [hcons]; obtain ⟨t, rfl⟩ := hsurj v
    exact List.mem_ofFn.mpr ⟨t, rfl⟩
  have hlen : 2 ≤ L.tail.length := by
    have : (L.head hne :: L.tail).length = N := by rw [hcons]; simp [L, N]
    rw [List.length_cons] at this; omega
  let w := (closedWalkOfList (L.head hne) L.tail hchain).copy hhd hhd
  refine ⟨w, ?_⟩
  have hhc := closedWalkOfList_isHamiltonianCycle (L.head hne) L.tail hlen hchain hnodup hmem
  exact Walk.isHamiltonianCycle_copy.mpr hhc

theorem ringGraph_hamiltonian {r : ℕ} (hr5 : 5 ≤ r) : (ringGraph r).IsHamiltonian := by
  intro _
  obtain ⟨p, hp⟩ := ringGraph_hamiltonianCycle hr5
  exact ⟨RVert.hub ⟨0, ringH_pos hr5⟩, p, hp⟩

theorem ringGraph_connected {r : ℕ} (hr5 : 5 ≤ r) : (ringGraph r).Connected := by
  have : Nonempty (RVert r) := ⟨RVert.hub ⟨0, ringH_pos hr5⟩⟩
  obtain ⟨p, hp⟩ := ringGraph_hamiltonianCycle hr5
  refine SimpleGraph.Connected.mk fun u v => ?_
  exact ((p.takeUntil u (hp.mem_support u)).reachable.symm).trans
    (p.takeUntil v (hp.mem_support v)).reachable

theorem ringGraph_eulerian_of_even {r : ℕ} (hr5 : 5 ≤ r) (heven : Even r) :
    IsEulerianGraph (ringGraph r) := by
  exact exists_isEulerian_of_even_degree (ringGraph r)
    (ringGraph_connected hr5) (fun v => by rw [ringGraph_regular hr5 v]; exact heven)

/-! ## Existence of a hub-form perfect matching of `L(R_r)` -/

theorem exists_hubForm {r : ℕ} (hr5 : 5 ≤ r) (hr4 : r % 4 ≠ 0) :
    ∃ M : (ringGraph r).lineGraph.Subgraph, IsHubForm r hr5 M := by
  obtain ⟨MH, hMH⟩ := lem_p3 (hubGraph r) (hubGraph_connected hr5) (hubGraph_even_edges hr5 hr4)
  obtain ⟨MB, hMB⟩ := lem_p3 (ringBlockGraph r) (ringBlockGraph_connected hr5)
    (ringBlockGraph_even_edges hr5 hr4)
  -- Helper embeddings of edges from `hubGraph r` and `ringBlockGraph r` into `ringGraph r`
  let embH : (hubGraph r).edgeSet → (ringGraph r).edgeSet := fun e =>
    ⟨Sym2.map RVert.hub e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ i j =>
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
        rw [SimpleGraph.mem_edgeSet] at he
        exact he⟩
  let embB : Fin (ringH r) → (ringBlockGraph r).edgeSet → (ringGraph r).edgeSet := fun i e =>
    ⟨Sym2.map (RVert.blk i) e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
        rw [SimpleGraph.mem_edgeSet] at he
        exact ⟨rfl, he⟩⟩
  -- For every edge `e` of `ringGraph r`, uniquely classify it as hub, block, cutIn, or cutOut
  -- and define the matching relation directly using hub and block partners and the paired cut edges.
  classical
  have hMH_u := Subgraph.isPerfectMatching_iff.mp hMH
  have hMB_u := Subgraph.isPerfectMatching_iff.mp hMB
  let partnerH : (hubGraph r).edgeSet → (hubGraph r).edgeSet := fun e =>
    Classical.choose (hMH_u e)
  have hpartnerH_adj : ∀ e, MH.Adj e (partnerH e) := fun e =>
    (Classical.choose_spec (hMH_u e)).1
  have hpartnerH_uniq : ∀ e e', MH.Adj e e' → e' = partnerH e := fun e e' h =>
    (Classical.choose_spec (hMH_u e)).2 e' h
  have hpartnerH_inv : ∀ e, partnerH (partnerH e) = e := fun e =>
    (hpartnerH_uniq (partnerH e) e (MH.adj_symm (hpartnerH_adj e))).symm
  let partnerB : (ringBlockGraph r).edgeSet → (ringBlockGraph r).edgeSet := fun e =>
    Classical.choose (hMB_u e)
  have hpartnerB_adj : ∀ e, MB.Adj e (partnerB e) := fun e =>
    (Classical.choose_spec (hMB_u e)).1
  have hpartnerB_uniq : ∀ e e', MB.Adj e e' → e' = partnerB e := fun e e' h =>
    (Classical.choose_spec (hMB_u e)).2 e' h
  have hpartnerB_inv : ∀ e, partnerB (partnerB e) = e := fun e =>
    (hpartnerB_uniq (partnerB e) e (MB.adj_symm (hpartnerB_adj e))).symm
  -- Build the matching subgraph directly via explicit adjacency relation!
  let adj : (ringGraph r).edgeSet → (ringGraph r).edgeSet → Prop := fun e₁ e₂ =>
    (∃ f₁ f₂, MH.Adj f₁ f₂ ∧ e₁ = embH f₁ ∧ e₂ = embH f₂) ∨
    (∃ i f₁ f₂, MB.Adj f₁ f₂ ∧ e₁ = embB i f₁ ∧ e₂ = embB i f₂) ∨
    (∃ i, (e₁ = ringCutEdgeIn r hr5 i ∧ e₂ = ringCutEdgeOut r hr5 i) ∨
          (e₁ = ringCutEdgeOut r hr5 i ∧ e₂ = ringCutEdgeIn r hr5 i))
  have hadj_symm : ∀ e₁ e₂, adj e₁ e₂ → adj e₂ e₁ := by
    rintro e₁ e₂ (⟨f₁, f₂, h, rfl, rfl⟩ | ⟨i, f₁, f₂, h, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨f₂, f₁, MH.adj_symm h, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨i, f₂, f₁, MB.adj_symm h, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
  have hadj_sub : ∀ e₁ e₂, adj e₁ e₂ → (ringGraph r).lineGraph.Adj e₁ e₂ := by
    rintro e₁ e₂ (⟨f₁, f₂, h, rfl, rfl⟩ | ⟨i, f₁, f₂, h, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · have hl := MH.adj_sub h
      refine ⟨?_, ?_⟩
      · intro heq
        apply hl.1
        have h1 := congrArg Subtype.val heq
        exact Subtype.ext (Sym2.map.injective (fun _ _ h => by cases h; rfl) h1)
      · obtain ⟨v, hv1, hv2⟩ := hl.2
        exact ⟨RVert.hub v, Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩
    · have hl := MB.adj_sub h
      refine ⟨?_, ?_⟩
      · intro heq
        apply hl.1
        have h1 := congrArg Subtype.val heq
        exact Subtype.ext (Sym2.map.injective (fun _ _ h => by cases h; rfl) h1)
      · obtain ⟨u, hu1, hu2⟩ := hl.2
        exact ⟨RVert.blk i u, Sym2.mem_map.mpr ⟨u, hu1, rfl⟩, Sym2.mem_map.mpr ⟨u, hu2, rfl⟩⟩
    · refine ⟨?_, ⟨RVert.hub i, by simp [ringCutEdgeIn], by simp [ringCutEdgeOut]⟩⟩
      intro heq
      have h1 := congrArg Subtype.val heq
      simp only [ringCutEdgeIn, ringCutEdgeOut, Sym2.eq_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · injection h1 with _ hq; exact ringQ_ne_zero r (congrArg Fin.val hq)
    · refine ⟨?_, ⟨RVert.hub i, by simp [ringCutEdgeOut], by simp [ringCutEdgeIn]⟩⟩
      intro heq
      have h1 := congrArg Subtype.val heq
      simp only [ringCutEdgeIn, ringCutEdgeOut, Sym2.eq_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · injection h2 with _ hq; exact ringQ_ne_zero r (congrArg Fin.val hq).symm
  let M : (ringGraph r).lineGraph.Subgraph :=
    { verts := Set.univ
      Adj := adj
      adj_sub := fun h => hadj_sub _ _ h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => hadj_symm _ _ h⟩ }
  -- Helper injectivity facts for `embH`, `embB`, `ringCutEdgeIn`, `ringCutEdgeOut`
  have hembH_inj : Function.Injective embH := fun f₁ f₂ h =>
    Subtype.ext (Sym2.map.injective (fun _ _ h => by cases h; rfl) (congrArg Subtype.val h))
  have hembB_inj : ∀ i₁ i₂ f₁ f₂, embB i₁ f₁ = embB i₂ f₂ → i₁ = i₂ ∧ f₁ = f₂ := by
    intro i₁ i₂ f₁ f₂ h
    have hval := congrArg Subtype.val h
    rcases f₁ with ⟨e₁, he₁⟩; rcases f₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    simp only [embB, Sym2.map_mk, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, Subtype.ext (Sym2.eq_swap)⟩
  have hH_ne_B : ∀ f₁ i f₂, embH f₁ ≠ embB i f₂ := by
    intro f₁ i f₂ h
    have hv := congrArg Subtype.val h
    rcases f₁ with ⟨e₁, _⟩; rcases f₂ with ⟨e₂, _⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    simp [embH, embB, Sym2.map_mk] at hv
  have hH_ne_in : ∀ f i, embH f ≠ ringCutEdgeIn r hr5 i := by
    intro f i h
    have hv := congrArg Subtype.val h
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    simp [embH, ringCutEdgeIn, Sym2.map_mk] at hv
  have hH_ne_out : ∀ f i, embH f ≠ ringCutEdgeOut r hr5 i := by
    intro f i h
    have hv := congrArg Subtype.val h
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    simp [embH, ringCutEdgeOut, Sym2.map_mk] at hv
  have hB_ne_in : ∀ i f j, embB i f ≠ ringCutEdgeIn r hr5 j := by
    intro i f j h
    have hv := congrArg Subtype.val h
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    simp [embB, ringCutEdgeIn, Sym2.map_mk] at hv
  have hB_ne_out : ∀ i f j, embB i f ≠ ringCutEdgeOut r hr5 j := by
    intro i f j h
    have hv := congrArg Subtype.val h
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    simp [embB, ringCutEdgeOut, Sym2.map_mk] at hv
  have hin_ne_out : ∀ i j, ringCutEdgeIn r hr5 i ≠ ringCutEdgeOut r hr5 j := by
    intro i j h
    have hv := congrArg Subtype.val h
    simp only [ringCutEdgeIn, ringCutEdgeOut, Sym2.eq_iff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1
    · injection h1 with _ hq; exact ringQ_ne_zero r (congrArg Fin.val hq)
  have hin_inj : Function.Injective (ringCutEdgeIn r hr5) := by
    intro i j h
    have hv := congrArg Subtype.val h
    simp only [ringCutEdgeIn, Sym2.eq_iff] at hv
    rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
    · cases h2; rfl
    · cases h1
  have hout_inj : Function.Injective (ringCutEdgeOut r hr5) := by
    intro i j h
    have hv := congrArg Subtype.val h
    simp only [ringCutEdgeOut, Sym2.eq_iff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1; rfl
    · cases h1
  have hM_pm : M.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    cases x with
    | hub i =>
      cases y with
      | hub j =>
        let f : (hubGraph r).edgeSet := ⟨s(i, j), he⟩
        refine ⟨embH (partnerH f), Or.inl ⟨f, partnerH f, hpartnerH_adj f, rfl, rfl⟩, ?_⟩
        rintro e' (⟨f₁, f₂, h, h1, rfl⟩ | ⟨k, f₁, f₂, _, h1, _⟩ | ⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
        · have hf : f₁ = f := hembH_inj h1.symm
          subst hf
          exact congrArg embH (hpartnerH_uniq f f₂ h)
        · exact (hH_ne_B f k f₁ h1).elim
        · exact (hH_ne_in f k h1).elim
        · exact (hH_ne_out f k h1).elim
      | blk j v =>
        have he' := he
        rcases he' with ⟨rfl, hv0⟩ | ⟨hi, hvq⟩
        · have hv' : v = ⟨0, ringB_pos hr5⟩ := Fin.ext hv0
          have heq : (⟨s(RVert.hub i, RVert.blk i v), he⟩ : (ringGraph r).edgeSet) =
              ringCutEdgeOut r hr5 i := by
            apply Subtype.ext; simp [ringCutEdgeOut, hv']
          rw [heq]
          refine ⟨ringCutEdgeIn r hr5 i, Or.inr (Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩), ?_⟩
          rintro e' (⟨f₁, _, _, h1, _⟩ | ⟨k, f₁, _, _, h1, _⟩ | ⟨k, ⟨h1, _⟩ | ⟨h1, rfl⟩⟩)
          · exact (hH_ne_out f₁ i h1.symm).elim
          · exact (hB_ne_out k f₁ i h1.symm).elim
          · exact (hin_ne_out k i h1.symm).elim
          · rw [hout_inj h1]
        · have hj : j = prevHub r i := by
            have hnxt : nextHub r j = i := Fin.ext hi.symm
            rw [← hnxt, prevHub_nextHub]
          have hv' : v = ⟨ringQ r, ringQ_lt_ringB hr5⟩ := Fin.ext hvq
          have heq : (⟨s(RVert.hub i, RVert.blk j v), he⟩ : (ringGraph r).edgeSet) =
              ringCutEdgeIn r hr5 i := by
            apply Subtype.ext; dsimp only; rw [Sym2.eq_swap]; simp [ringCutEdgeIn, hj, hv']
          rw [heq]
          refine ⟨ringCutEdgeOut r hr5 i, Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
          rintro e' (⟨f₁, _, _, h1, _⟩ | ⟨k, f₁, _, _, h1, _⟩ | ⟨k, ⟨h1, rfl⟩ | ⟨h1, _⟩⟩)
          · exact (hH_ne_in f₁ i h1.symm).elim
          · exact (hB_ne_in k f₁ i h1.symm).elim
          · rw [hin_inj h1]
          · exact (hin_ne_out i k h1).elim
    | blk j v =>
      cases y with
      | hub i =>
        have he' := he
        rcases he' with ⟨rfl, hv0⟩ | ⟨hi, hvq⟩
        · have hv' : v = ⟨0, ringB_pos hr5⟩ := Fin.ext hv0
          have heq : (⟨s(RVert.blk i v, RVert.hub i), he⟩ : (ringGraph r).edgeSet) =
              ringCutEdgeOut r hr5 i := by
            apply Subtype.ext; dsimp only; rw [Sym2.eq_swap]; simp [ringCutEdgeOut, hv']
          rw [heq]
          refine ⟨ringCutEdgeIn r hr5 i, Or.inr (Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩), ?_⟩
          rintro e' (⟨f₁, _, _, h1, _⟩ | ⟨k, f₁, _, _, h1, _⟩ | ⟨k, ⟨h1, _⟩ | ⟨h1, rfl⟩⟩)
          · exact (hH_ne_out f₁ i h1.symm).elim
          · exact (hB_ne_out k f₁ i h1.symm).elim
          · exact (hin_ne_out k i h1.symm).elim
          · rw [hout_inj h1]
        · have hj : j = prevHub r i := by
            have hnxt : nextHub r j = i := Fin.ext hi.symm
            rw [← hnxt, prevHub_nextHub]
          have hv' : v = ⟨ringQ r, ringQ_lt_ringB hr5⟩ := Fin.ext hvq
          have heq : (⟨s(RVert.blk j v, RVert.hub i), he⟩ : (ringGraph r).edgeSet) =
              ringCutEdgeIn r hr5 i := by
            apply Subtype.ext; simp [ringCutEdgeIn, hj, hv']
          rw [heq]
          refine ⟨ringCutEdgeOut r hr5 i, Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
          rintro e' (⟨f₁, _, _, h1, _⟩ | ⟨k, f₁, _, _, h1, _⟩ | ⟨k, ⟨h1, rfl⟩ | ⟨h1, _⟩⟩)
          · exact (hH_ne_in f₁ i h1.symm).elim
          · exact (hB_ne_in k f₁ i h1.symm).elim
          · rw [hin_inj h1]
          · exact (hin_ne_out i k h1).elim
      | blk k w =>
        rcases he with ⟨rfl, hB⟩
        let f : (ringBlockGraph r).edgeSet := ⟨s(v, w), hB⟩
        refine ⟨embB j (partnerB f), Or.inr (Or.inl ⟨j, f, partnerB f, hpartnerB_adj f, rfl, rfl⟩), ?_⟩
        rintro e' (⟨f₁, _, _, h1, _⟩ | ⟨k', f₁, f₂, h, h1, rfl⟩ | ⟨k', ⟨h1, _⟩ | ⟨h1, _⟩⟩)
        · exact (hH_ne_B f₁ j f h1.symm).elim
        · obtain ⟨rfl, hf⟩ := hembB_inj k' j f₁ f h1.symm
          subst hf
          exact congrArg (embB k') (hpartnerB_uniq f f₂ h)
        · exact (hB_ne_in j f k' h1).elim
        · exact (hB_ne_out j f k' h1).elim
  refine ⟨M, hM_pm, fun i => Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
  have hembH_mem : ∀ f, embH f ∈ ringHubEdges r := by
    intro f x hx
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    simp only [embH, Sym2.map_mk, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  have hembB_not_H : ∀ i f, embB i f ∉ ringHubEdges r := by
    intro i f h
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ u v =>
    obtain ⟨_, hcontra⟩ := h (RVert.blk i u) (by simp [embB, Sym2.map_mk])
    cases hcontra
  have hin_not_H : ∀ i, ringCutEdgeIn r hr5 i ∉ ringHubEdges r := by
    intro i h
    obtain ⟨_, hcontra⟩ := h (RVert.blk (prevHub r i) ⟨ringQ r, ringQ_lt_ringB hr5⟩) (by simp [ringCutEdgeIn])
    cases hcontra
  have hout_not_H : ∀ i, ringCutEdgeOut r hr5 i ∉ ringHubEdges r := by
    intro i h
    obtain ⟨_, hcontra⟩ := h (RVert.blk i ⟨0, ringB_pos hr5⟩) (by simp [ringCutEdgeOut])
    cases hcontra
  have hembB_mem : ∀ i j f, embB i f ∈ ringBlockEdges r j ↔ i = j := by
    intro i j f
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ u v =>
    constructor
    · intro h
      obtain ⟨_, hEq⟩ := h (RVert.blk i u) (by simp [embB, Sym2.map_mk])
      cases hEq; rfl
    · rintro rfl x hx
      simp only [embB, Sym2.map_mk, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  have hembH_not_B : ∀ f j, embH f ∉ ringBlockEdges r j := by
    intro f j h
    rcases f with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    obtain ⟨_, hcontra⟩ := h (RVert.hub a) (by simp [embH, Sym2.map_mk])
    cases hcontra
  have hin_not_B : ∀ i j, ringCutEdgeIn r hr5 i ∉ ringBlockEdges r j := by
    intro i j h
    obtain ⟨_, hcontra⟩ := h (RVert.hub i) (by simp [ringCutEdgeIn])
    cases hcontra
  have hout_not_B : ∀ i j, ringCutEdgeOut r hr5 i ∉ ringBlockEdges r j := by
    intro i j h
    obtain ⟨_, hcontra⟩ := h (RVert.hub i) (by simp [ringCutEdgeOut])
    cases hcontra
  rintro e₁ e₂ (⟨f₁, f₂, _, rfl, rfl⟩ | ⟨i, f₁, f₂, _, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · exact ⟨by simp [hembH_mem], fun j => by simp [hembH_not_B]⟩
  · exact ⟨by simp [hembB_not_H], fun j => by simp [hembB_mem]⟩
  · exact ⟨by simp [hin_not_H, hout_not_H], fun j => by simp [hin_not_B, hout_not_B]⟩
  · exact ⟨by simp [hin_not_H, hout_not_H], fun j => by simp [hin_not_B, hout_not_B]⟩

/-! ## Failure of every hub-form perfect matching of `L(R_r)` -/

private theorem prefix_of_append_eq_append_disjoint {α : Type*} {A B C D : List α}
    (heq : A ++ B = C ++ D) (hdisj : ∀ c ∈ C, c ∉ B) :
    ∃ A', A = C ++ A' := by
  have hle : C.length ≤ A.length := by
    by_contra hlt
    push Not at hlt
    have hB : 0 < B.length := by
      have hlen := congrArg List.length heq
      simp only [List.length_append] at hlen; omega
    have h1 : (C ++ D)[A.length]'(by rw [← heq]; simp; omega) = C[A.length]'hlt :=
      List.getElem_append_left hlt
    have h2 : (A ++ B)[A.length]'(by simp; omega) = B[0]'hB := by
      rw [List.getElem_append_right (Nat.le_refl _)]; simp
    have h3 : B[0]'hB = C[A.length]'hlt := by
      rw [← h2, ← h1]; exact List.getElem_of_eq heq _
    exact hdisj (C[A.length]'hlt) (List.getElem_mem _) (h3 ▸ List.getElem_mem _)
  refine ⟨A.drop C.length, ?_⟩
  have htake : A.take C.length = C := by
    have h := congrArg (List.take C.length) heq
    rw [List.take_append_of_le_length hle, List.take_left] at h
    exact h
  calc A = A.take C.length ++ A.drop C.length := (List.take_append_drop C.length A).symm
    _ = C ++ A.drop C.length := by rw [htake]

/-- Applying Lemma 9 (`lem_cut`) to block `B_i` of `R_r` across the two-edge cut
`{ringCutEdgeOut i, ringCutEdgeIn (nextHub i)}`. -/
private theorem ringGraph_lem_cut_at {r : ℕ} (hr5 : 5 ≤ r) (i : Fin (ringH r))
    {v : (ringGraph r).edgeSet} (p : (ringGraph r).lineGraph.Walk v v)
    (hp : p.IsHamiltonianCycle) :
    let e := ringCutEdgeOut r hr5 i
    let f := ringCutEdgeIn r hr5 (nextHub r i)
    let q := p.rotate e (hp.mem_support e)
    ∃ q' : (ringGraph r).lineGraph.Walk e e, (q' = q ∨ q' = q.reverse) ∧
      ∃ sX sY : List (ringGraph r).edgeSet,
        q'.support.dropLast = [e] ++ sX ++ [f] ++ sY ∧
        (∀ x, x ∈ sX ↔ x ∈ ringBlockEdges r i) ∧
        (∀ y, y ∈ sY → y ∉ ringBlockEdges r i) := by
  let e := ringCutEdgeOut r hr5 i
  let f := ringCutEdgeIn r hr5 (nextHub r i)
  let X : Set (RVert r) := { x | ∃ u, x = RVert.blk i u }
  let Y : Set (RVert r) := Xᶜ
  have hef : e ≠ f := by
    intro h
    have hv := congrArg Subtype.val h
    simp only [e, f, ringCutEdgeOut, ringCutEdgeIn, prevHub_nextHub, Sym2.eq_iff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h1
    · injection h2 with _ hq
      exact ringQ_ne_zero r (congrArg Fin.val hq).symm
  have hdisj : Disjoint X Y := disjoint_compl_right
  have huniv : X ∪ Y = Set.univ := Set.union_compl_self X
  have hXne : X.Nonempty := ⟨RVert.blk i ⟨0, ringB_pos hr5⟩, ⟨_, rfl⟩⟩
  have hYne : Y.Nonempty := ⟨RVert.hub i, by rintro ⟨_, h⟩; cases h⟩
  let G' := (ringGraph r).deleteEdges {(e : Sym2 (RVert r)), (f : Sym2 (RVert r))}
  -- No edge of `G'` crosses between `X` and `Y`
  have hno_cross : ∀ x y, G'.Adj x y → (x ∈ X ↔ y ∈ X) := by
    intro x y hxy'
    rw [SimpleGraph.deleteEdges_adj] at hxy'
    obtain ⟨hxy, hndel⟩ := hxy'
    have hnot : s(x, y) ≠ (e : Sym2 (RVert r)) ∧ s(x, y) ≠ (f : Sym2 (RVert r)) := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hndel
    cases x with
    | hub a =>
      cases y with
      | hub b => simp [X]
      | blk j v =>
        simp only [X, Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_iff, not_exists]
        intro u hu
        have hji : j = i := by cases hu; rfl
        subst hji
        rcases hxy with ⟨rfl, hv0⟩ | ⟨ha, hvq⟩
        · apply hnot.1
          have hv' : v = ⟨0, ringB_pos hr5⟩ := Fin.ext hv0
          subst hv'
          simp [e, ringCutEdgeOut]
        · apply hnot.2
          have ha' : a = nextHub r j := Fin.ext ha
          have hv' : v = ⟨ringQ r, ringQ_lt_ringB hr5⟩ := Fin.ext hvq
          subst ha'; subst hv'
          simp [f, ringCutEdgeIn, prevHub_nextHub]
    | blk j v =>
      cases y with
      | hub a =>
        simp only [X, Set.mem_ofPred_eq, reduceCtorEq, exists_false, iff_false, not_exists]
        intro u hu
        have hji : j = i := by cases hu; rfl
        subst hji
        rcases hxy with ⟨rfl, hv0⟩ | ⟨ha, hvq⟩
        · apply hnot.1
          have hv' : v = ⟨0, ringB_pos hr5⟩ := Fin.ext hv0
          subst hv'
          simp [e, ringCutEdgeOut]
        · apply hnot.2
          have ha' : a = nextHub r j := Fin.ext ha
          have hv' : v = ⟨ringQ r, ringQ_lt_ringB hr5⟩ := Fin.ext hvq
          subst ha'; subst hv'
          simp [f, ringCutEdgeIn, prevHub_nextHub]
      | blk k w =>
        rcases hxy with ⟨rfl, _⟩
        simp [X]
  -- Reachability inside `X` (via `ringBlockGraph_connected`)
  have hreach_X : ∀ u v : Fin (ringB r), G'.Reachable (RVert.blk i u) (RVert.blk i v) := by
    intro u v
    obtain ⟨w⟩ := ringBlockGraph_connected hr5 u v
    let hmap : (ringBlockGraph r) →g G' :=
      { toFun := RVert.blk i
        map_rel' := fun {a b} hab => by
          refine SimpleGraph.deleteEdges_adj.mpr ⟨⟨rfl, hab⟩, ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          constructor <;> (intro h; simp only [e, f, ringCutEdgeOut, ringCutEdgeIn, Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2) }
    exact ⟨w.map hmap⟩
  -- Reachability between any two hubs in `G'` (via `hubGraph_connected`)
  have hreach_hub : ∀ a b : Fin (ringH r), G'.Reachable (RVert.hub a) (RVert.hub b) := by
    intro a b
    obtain ⟨w⟩ := hubGraph_connected hr5 a b
    let hmap : (hubGraph r) →g G' :=
      { toFun := RVert.hub
        map_rel' := fun {c d} hcd => by
          refine SimpleGraph.deleteEdges_adj.mpr ⟨hcd, ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          constructor <;> (intro h; simp only [e, f, ringCutEdgeOut, ringCutEdgeIn, Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2) }
    exact ⟨w.map hmap⟩
  -- Reachability from any `blk j u` (`j ≠ i`) to `hub j` in `G'`
  have hreach_blk_Y : ∀ (j : Fin (ringH r)) (hj : j ≠ i) (u : Fin (ringB r)),
      G'.Reachable (RVert.blk j u) (RVert.hub j) := by
    intro j hj u
    have h1 : G'.Reachable (RVert.blk j u) (RVert.blk j ⟨0, ringB_pos hr5⟩) := by
      obtain ⟨w⟩ := ringBlockGraph_connected hr5 u ⟨0, ringB_pos hr5⟩
      let hmap : (ringBlockGraph r) →g G' :=
        { toFun := RVert.blk j
          map_rel' := fun {a b} hab => by
            refine SimpleGraph.deleteEdges_adj.mpr ⟨⟨rfl, hab⟩, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            constructor <;> (intro h; simp only [e, f, ringCutEdgeOut, ringCutEdgeIn, Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2) }
      exact ⟨w.map hmap⟩
    have h2 : G'.Adj (RVert.blk j ⟨0, ringB_pos hr5⟩) (RVert.hub j) := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · intro h; simp only [e, ringCutEdgeOut, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · injection h2 with hj'; exact hj hj'
      · intro h; simp only [f, ringCutEdgeIn, prevHub_nextHub, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · injection h1 with hj' _; exact hj hj'
        · cases h1
    exact h1.trans h2.reachable
  have hcomp : ∀ u v : RVert r, G'.Reachable u v ↔ (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y) := by
    intro u v
    constructor
    · rintro ⟨w⟩
      have hpres : ∀ {a b : RVert r}, G'.Walk a b → (a ∈ X ↔ b ∈ X) := by
        intro a b w'
        induction w' with
        | nil => exact Iff.rfl
        | cons hadj _ ih => exact (hno_cross _ _ hadj).trans ih
      have hiff := hpres w
      by_cases hu : u ∈ X
      · exact Or.inl ⟨hu, hiff.mp hu⟩
      · exact Or.inr ⟨hu, fun hv => hu (hiff.mpr hv)⟩
    · rintro (⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨huY, hvY⟩)
      · exact hreach_X a b
      · have hto0 : ∀ x ∈ Y, G'.Reachable x (RVert.hub i) := by
          intro x hx
          cases x with
          | hub a => exact hreach_hub a i
          | blk j a =>
            have hj : j ≠ i := fun h => hx ⟨a, by rw [h]⟩
            exact (hreach_blk_Y j hj a).trans (hreach_hub j i)
        exact (hto0 u huY).trans (hto0 v hvY).symm
  have hXe : ∃ u ∈ X, ∃ v ∈ X, (ringGraph r).Adj u v := by
    obtain ⟨u, v, huv⟩ := ringBlockGraph_has_edge hr5
    exact ⟨RVert.blk i u, ⟨u, rfl⟩, RVert.blk i v, ⟨v, rfl⟩, ⟨rfl, huv⟩⟩
  have hYe : ∃ u ∈ Y, ∃ v ∈ Y, (ringGraph r).Adj u v := by
    obtain ⟨a, b, hab⟩ := hubGraph_has_edge hr5
    exact ⟨RVert.hub a, (by rintro ⟨_, h⟩; cases h), RVert.hub b, (by rintro ⟨_, h⟩; cases h), hab⟩
  obtain ⟨q', hq', sX, sY, hdrop, hsX, hsY⟩ :=
    lem_cut (ringGraph r) e f hef X Y hdisj huniv hXne hYne hcomp hXe hYe v p hp
  refine ⟨q', hq', sX, sY, hdrop, ?_, ?_⟩
  · intro x
    rw [hsX x]
    rfl
  · intro y hy hblk
    have hY := (hsY y).mp hy
    rcases y with ⟨e', _⟩; induction e' using Sym2.ind with | _ a b =>
    exact hY a (Sym2.mem_mk_left a b) (hblk a (Sym2.mem_mk_left a b))

theorem ringGraph_hubForm_fails {r : ℕ} (hr5 : 5 ≤ r)
    (M : (ringGraph r).lineGraph.Subgraph) (hM : IsHubForm r hr5 M) :
    ¬ HamCycleContains M := by
  rintro ⟨v₀, p₀, hp₀, hMsub₀⟩
  let h := ringH r
  have hh4 : 4 ≤ h := ringH_ge_four hr5
  let eOut : Fin h → (ringGraph r).edgeSet := ringCutEdgeOut r hr5
  let eIn : Fin h → (ringGraph r).edgeSet := ringCutEdgeIn r hr5
  -- Useful disjointness facts for `eOut`, `eIn`, `ringBlockEdges`, `ringHubEdges`
  have heOut_not_blk : ∀ i j, eOut i ∉ ringBlockEdges r j := by
    intro i j hmem
    obtain ⟨_, hcontra⟩ := hmem (RVert.hub i) (by simp [eOut, ringCutEdgeOut])
    cases hcontra
  have heIn_not_blk : ∀ i j, eIn i ∉ ringBlockEdges r j := by
    intro i j hmem
    obtain ⟨_, hcontra⟩ := hmem (RVert.hub i) (by simp [eIn, ringCutEdgeIn])
    cases hcontra
  have heOut_not_hub : ∀ i, eOut i ∉ ringHubEdges r := by
    intro i hmem
    obtain ⟨_, hcontra⟩ := hmem (RVert.blk i ⟨0, ringB_pos hr5⟩) (by simp [eOut, ringCutEdgeOut])
    cases hcontra
  have heIn_not_hub : ∀ i, eIn i ∉ ringHubEdges r := by
    intro i hmem
    obtain ⟨_, hcontra⟩ := hmem (RVert.blk (prevHub r i) ⟨ringQ r, ringQ_lt_ringB hr5⟩)
      (by simp [eIn, ringCutEdgeIn])
    cases hcontra
  have hblk_not_hub : ∀ i x, x ∈ ringBlockEdges r i → x ∉ ringHubEdges r := by
    intro i x hx hhub
    rcases x with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    obtain ⟨_, ha1⟩ := hx a (Sym2.mem_mk_left a b)
    obtain ⟨_, ha2⟩ := hhub a (Sym2.mem_mk_left a b)
    rw [ha1] at ha2; cases ha2
  have hblk_disj : ∀ i j x, i ≠ j → x ∈ ringBlockEdges r i → x ∉ ringBlockEdges r j := by
    intro i j x hij hxi hxj
    rcases x with ⟨e, _⟩; induction e using Sym2.ind with | _ a b =>
    obtain ⟨_, ha1⟩ := hxi a (Sym2.mem_mk_left a b)
    obtain ⟨_, ha2⟩ := hxj a (Sym2.mem_mk_left a b)
    rw [ha1] at ha2; cases ha2; exact hij rfl
  have heIn_inj : Function.Injective eIn := by
    intro i j heq
    have hv := congrArg Subtype.val heq
    simp only [eIn, ringCutEdgeIn, Sym2.eq_iff] at hv
    rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
    · cases h2; rfl
    · cases h1
  have heOut_inj : Function.Injective eOut := by
    intro i j heq
    have hv := congrArg Subtype.val heq
    simp only [eOut, ringCutEdgeOut, Sym2.eq_iff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1; rfl
    · cases h1
  have heIn_ne_eOut : ∀ i j, eIn i ≠ eOut j := by
    intro i j heq
    have hv := congrArg Subtype.val heq
    simp only [eIn, eOut, ringCutEdgeIn, ringCutEdgeOut, Sym2.eq_iff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1
    · injection h1 with _ hq; exact ringQ_ne_zero r (congrArg Fin.val hq)
  -- Apply `lem_cut` at block `0` to orient the cycle starting with `eOut 0, sX₀, eIn 1, ...`
  let i0 : Fin h := ⟨0, by omega⟩
  obtain ⟨q₀, hq₀_or, sX₀, sY₀, hdrop₀, hsX₀, _⟩ := ringGraph_lem_cut_at hr5 i0 p₀ hp₀
  have hq₀_hc : q₀.IsHamiltonianCycle := by
    have hrot := hp₀.rotate (hp₀.mem_support (eOut i0))
    rcases hq₀_or with rfl | rfl
    · exact hrot
    · exact hrot.reverse
  have hq₀_M : M.edgeSet ⊆ q₀.edgeSet := by
    have hrot_e : (p₀.rotate (eOut i0) (hp₀.mem_support (eOut i0))).edgeSet = p₀.edgeSet :=
      edgeSet_rotate p₀ _
    rcases hq₀_or with rfl | rfl
    · rw [hrot_e]; exact hMsub₀
    · rw [Walk.edgeSet_reverse, hrot_e]; exact hMsub₀
  let L := q₀.support.dropLast
  have hL_nodup : L.Nodup := hamCycle_dropLast_nodup hq₀_hc
  have hL_pos : 0 < L.length := by
    have := congrArg List.length hdrop₀
    simp only [List.length_append, List.length_singleton] at this
    dsimp only [L]; omega
  have hL_head : L[0]'hL_pos = eOut i0 := by
    simp [L, hdrop₀, eOut]
  -- Nonemptiness helper for `ringBlockEdges r i`
  have hblk_ne : ∀ i : Fin h, ∃ x, x ∈ ringBlockEdges r i := by
    intro i
    obtain ⟨u, v, huv⟩ := ringBlockGraph_has_edge hr5
    refine ⟨⟨s(RVert.blk i u, RVert.blk i v), ⟨rfl, huv⟩⟩, fun w hw => ?_⟩
    simp only [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  -- Key cyclic-successor lemma: if `L = pref ++ [eIn j] ++ suf` with `pref ≠ []` and
  -- `pref.getLast _ ∈ ringBlockEdges r k`, then the cyclic successor of `eIn j` in `L` is `eOut j`.
  have hsucc_eOut : ∀ (j k : Fin h) (pref suf : List (ringGraph r).edgeSet),
      L = pref ++ [eIn j] ++ suf → (hne : pref ≠ []) →
      pref.getLast hne ∈ ringBlockEdges r k →
      L[(pref.length + 1) % L.length]'(Nat.mod_lt _ hL_pos) = eOut j := by
    intro j k pref suf hL_eq hne hlast_blk
    have hedge : s(eIn j, eOut j) ∈ q₀.edgeSet :=
      hq₀_M (Subgraph.mem_edgeSet.mpr (hM.2.1 j))
    obtain ⟨idx, hidx, hcyc⟩ := (mem_edgeSet_iff_cycAdj q₀ hq₀_hc (eIn j) (eOut j)).mp hedge
    have hidx_eIn : L[pref.length]'(by rw [hL_eq]; simp) = eIn j := by
      simp [hL_eq]
    have hlen_eq : L.length = pref.length + 1 + suf.length := by
      rw [hL_eq]; simp; omega
    have huniq_idx : ∀ m (hm : m < L.length), L[m]'hm = eIn j → m = pref.length := by
      intro m hm hval
      exact (List.Nodup.getElem_inj_iff hL_nodup).mp (hval.trans hidx_eIn.symm)
    rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hm : idx = pref.length := huniq_idx idx hidx h1
      subst hm; exact h2
    · -- Here `L[(idx + 1) % L.length] = eIn j` and `L[idx] = eOut j`.
      -- Since `L[pref.length] = eIn j` and `pref.length ≥ 1`, `idx` must be `pref.length - 1`,
      -- so `eOut j = L[pref.length - 1] = pref.getLast hne ∈ ringBlockEdges r k`, contradiction!
      have hm : (idx + 1) % L.length = pref.length :=
        huniq_idx ((idx + 1) % L.length) (Nat.mod_lt _ hL_pos) h2
      have hplen : 0 < pref.length := List.length_pos_of_ne_nil hne
      have hidx_eq : idx = pref.length - 1 := by
        by_cases hlt : idx + 1 < L.length
        · rw [Nat.mod_eq_of_lt hlt] at hm; omega
        · have : idx + 1 = L.length := by dsimp only [L] at hlt ⊢; omega
          rw [this, Nat.mod_self] at hm; omega
      have hget : L[idx]'hidx = pref.getLast hne := by
        rw [List.getLast_eq_getElem]
        have hltp : idx < pref.length := by omega
        have h1' : L = pref ++ ([eIn j] ++ suf) := by simp [hL_eq, List.append_assoc]
        simp only [h1', List.getElem_append_left hltp]
        congr 1
      rw [hget] at h1
      exact (heOut_not_blk j k (h1 ▸ hlast_blk)).elim
  -- Invariant for walking around blocks `0, 1, ..., t` (`t < h`):
  let Inv (t : ℕ) (ht : t < h) : Prop :=
    ∃ pref suf : List (ringGraph r).edgeSet,
      L = pref ++ [eIn (nextHub r ⟨t, ht⟩)] ++ suf ∧
      ∃ hne : pref ≠ [],
        pref.getLast hne ∈ ringBlockEdges r ⟨t, ht⟩ ∧
        ∀ x ∈ pref,
          (∃ (k : Fin h), k.val ≤ t ∧ (x = eOut k ∨ x ∈ ringBlockEdges r k)) ∨
          (∃ (k : Fin h), 1 ≤ k.val ∧ k.val ≤ t ∧ x = eIn k)
  have hInv : ∀ (t : ℕ) (ht : t < h), Inv t ht := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hsX_ne : sX₀ ≠ [] := by
        intro hnil
        obtain ⟨x, hx⟩ := hblk_ne i0
        have := (hsX₀ x).mpr hx
        rw [hnil] at this; cases this
      refine ⟨[eOut i0] ++ sX₀, sY₀, by simpa [L, List.append_assoc] using hdrop₀, by simp, ?_, ?_⟩
      · rw [List.getLast_append_of_ne_nil _ hsX_ne]
        exact (hsX₀ _).mp (List.getLast_mem hsX_ne)
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hx
        · exact Or.inl ⟨i0, Nat.le_refl 0, Or.inl rfl⟩
        · exact Or.inl ⟨i0, Nat.le_refl 0, Or.inr ((hsX₀ x).mp hx)⟩
    | succ t ih =>
      intro ht
      obtain ⟨pref, suf, hL_eq, hne, hlast_blk, hpref_inv⟩ := ih (by omega)
      let j : Fin h := ⟨t + 1, ht⟩
      have hnext_prev : nextHub r ⟨t, by omega⟩ = j := by
        ext; dsimp only [nextHub, j]; exact Nat.mod_eq_of_lt ht
      rw [hnext_prev] at hL_eq
      have hsucc := hsucc_eOut j ⟨t, by omega⟩ pref suf hL_eq hne hlast_blk
      -- `suf` cannot be empty (otherwise cyclic successor of `eIn j` is `L[0] = eOut 0 ≠ eOut j`)
      have hsuf_ne : suf ≠ [] := by
        intro hnil
        have hlen : L.length = pref.length + 1 := by rw [hL_eq, hnil]; simp
        have h0 : L[0]'hL_pos = eOut j := by
          calc L[0]'hL_pos = L[(pref.length + 1) % L.length]'(Nat.mod_lt _ hL_pos) := by
                congr 1; rw [← hlen, Nat.mod_self]
            _ = eOut j := hsucc
        rw [hL_head] at h0
        have hj0 := heOut_inj h0
        have hv := congrArg Fin.val hj0
        dsimp only [i0, j] at hv; omega
      -- Therefore `suf = eOut j :: suf'`
      obtain ⟨u, suf', hsuf_eq⟩ := List.exists_cons_of_ne_nil hsuf_ne
      have hu_eq : u = eOut j := by
        have hlt : pref.length + 1 < L.length := by rw [hL_eq, hsuf_eq]; simp
        have hsucc' : L[pref.length + 1]'hlt = eOut j := by
          calc L[pref.length + 1]'hlt = L[(pref.length + 1) % L.length]'(Nat.mod_lt _ hL_pos) := by
                congr 1; exact (Nat.mod_eq_of_lt hlt).symm
            _ = eOut j := hsucc
        have hget : L[pref.length + 1]'hlt = u := by
          have : L = (pref ++ [eIn j]) ++ (u :: suf') := by rw [hL_eq, hsuf_eq]
          simp only [this, List.getElem_append_right (by simp : (pref ++ [eIn j]).length ≤ pref.length + 1)]
          simp
        rw [← hget, hsucc']
      subst hu_eq
      -- Rotate `q₀` to `eOut j` and apply `lem_cut` at block `j`
      have hL_split : q₀.support.dropLast = (pref ++ [eIn j]) ++ eOut j :: suf' := by
        simpa [L, hsuf_eq] using hL_eq
      have hrot_drop := rotate_support_dropLast q₀ hq₀_hc (pref ++ [eIn j]) suf' hL_split
      obtain ⟨q', hq'_or, sXj, sYj, hdrop_j, hsXj, _⟩ := ringGraph_lem_cut_at hr5 j q₀ hq₀_hc
      have hsXj_ne : sXj ≠ [] := by
        intro hnil
        obtain ⟨x, hx⟩ := hblk_ne j
        have := (hsXj x).mpr hx
        rw [hnil] at this; cases this
      -- Rule out `q' = r₀.reverse`: the second element of `r₀.reverse.dropLast` is `eIn j ∉ B_j`!
      have hq'_fwd : q' = q₀.rotate (eOut j) (hq₀_hc.mem_support (eOut j)) := by
        rcases hq'_or with h | hrev
        · exact h
        · exfalso
          let r₀ := q₀.rotate (eOut j) (hq₀_hc.mem_support (eOut j))
          have hr₀_drop : r₀.support.dropLast = eOut j :: (suf' ++ (pref ++ [eIn j])) := by
            simpa [r₀, List.cons_append] using hrot_drop
          have hrev_drop : r₀.reverse.support.dropLast =
              eOut j :: (suf' ++ (pref ++ [eIn j])).reverse := by
            have h1 : r₀.reverse.support = r₀.support.reverse := Walk.support_reverse r₀
            have h2 : r₀.support = eOut j :: (suf' ++ (pref ++ [eIn j])) ++ [eOut j] := by
              rw [support_eq_dropLast_append_singleton r₀, hr₀_drop]
            have h3 : r₀.reverse.support = eOut j :: (suf' ++ (pref ++ [eIn j])).reverse ++ [eOut j] := by
              rw [h1, h2]
              simp [List.reverse_append, List.append_assoc]
            have h4 : r₀.reverse.support.dropLast ++ [eOut j] =
                (eOut j :: (suf' ++ (pref ++ [eIn j])).reverse) ++ [eOut j] := by
              rw [← support_eq_dropLast_append_singleton r₀.reverse, h3]
            exact List.append_inj_left' h4 rfl
          rw [hrev, hrev_drop] at hdrop_j
          -- Compare element `[1]` on both sides: LHS has `eIn j`, RHS has `sXj[0] ∈ B_j`!
          have htail := congrArg List.tail hdrop_j
          simp only [List.tail_cons, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc, List.singleton_append] at htail
          obtain ⟨x0, xs, hsXj_cons⟩ := List.exists_cons_of_ne_nil hsXj_ne
          rw [hsXj_cons] at htail
          simp only [List.cons_append, List.tail_cons, List.cons.injEq] at htail
          have hx0_blk : x0 ∈ ringBlockEdges r j := (hsXj x0).mp (by rw [hsXj_cons]; simp)
          exact heIn_not_blk j j (htail.1 ▸ hx0_blk)
      rw [hq'_fwd] at hdrop_j
      have hrot_eq : (q₀.rotate (eOut j) (hq₀_hc.mem_support (eOut j))).support.dropLast =
          eOut j :: (suf' ++ (pref ++ [eIn j])) := by
        simpa [List.cons_append] using hrot_drop
      rw [hrot_eq] at hdrop_j
      have htail_eq : suf' ++ (pref ++ [eIn j]) = (sXj ++ [eIn (nextHub r j)]) ++ sYj := by
        have h1 := congrArg List.tail hdrop_j
        simpa [List.append_assoc] using h1
      -- Show `(sXj ++ [eIn (nextHub r j)])` is disjoint from `pref ++ [eIn j]`!
      have hdisj_seg : ∀ c ∈ sXj ++ [eIn (nextHub r j)], c ∉ pref ++ [eIn j] := by
        intro c hc hmem
        simp only [List.mem_append, List.mem_singleton] at hc hmem
        rcases hc with hc | rfl
        · have hc_blk : c ∈ ringBlockEdges r j := (hsXj c).mp hc
          rcases hmem with hmem | rfl
          · rcases hpref_inv c hmem with ⟨k, hk, rfl | hk_blk⟩ | ⟨k, _, _, rfl⟩
            · exact heOut_not_blk k j hc_blk
            · exact hblk_disj k j c (by intro h; have := congrArg Fin.val h; dsimp only [j] at this; omega) hk_blk hc_blk
            · exact heIn_not_blk k j hc_blk
          · exact heIn_not_blk j j hc_blk
        · rcases hmem with hmem | hEq
          · rcases hpref_inv _ hmem with ⟨k, _, hEq | hk_blk⟩ | ⟨k, hk1, hkt, hEq⟩
            · exact heIn_ne_eOut _ k hEq
            · exact heIn_not_blk _ k hk_blk
            · have hki := heIn_inj hEq
              have hv := congrArg Fin.val hki
              dsimp only [nextHub, j] at hv
              by_cases hlt : t + 1 + 1 < h
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have : t + 1 + 1 = h := by omega
                rw [this, Nat.mod_self] at hv; omega
          · exact nextHub_ne_self hr5 j (heIn_inj hEq)
      obtain ⟨suf'', hsuf'_eq⟩ := prefix_of_append_eq_append_disjoint htail_eq hdisj_seg
      refine ⟨pref ++ [eIn j, eOut j] ++ sXj, suf'', ?_, ?_, ?_, ?_⟩
      · rw [hL_eq, hsuf_eq, hsuf'_eq]
        simp [List.append_assoc, j]
      · simp
      · rw [List.getLast_append_of_ne_nil _ hsXj_ne]
        exact (hsXj _).mp (List.getLast_mem hsXj_ne)
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ((hx | rfl | rfl) | hx)
        · rcases hpref_inv x hx with ⟨k, hk, h⟩ | ⟨k, hk1, hkt, h⟩
          · exact Or.inl ⟨k, by omega, h⟩
          · exact Or.inr ⟨k, hk1, by omega, h⟩
        · exact Or.inr ⟨j, by dsimp only [j]; omega, Nat.le_refl _, rfl⟩
        · exact Or.inl ⟨j, Nat.le_refl _, Or.inl rfl⟩
        · exact Or.inl ⟨j, Nat.le_refl _, Or.inr ((hsXj x).mp hx)⟩
  -- At `t = h - 1`, `nextHub r ⟨h - 1, _⟩ = i0`, forcing `suf = []` and no hub edges in `L`!
  obtain ⟨pref, suf, hL_eq, hne, hlast_blk, hpref_inv⟩ := hInv (h - 1) (by omega)
  have hwrap : nextHub r ⟨h - 1, by omega⟩ = i0 := by
    ext
    dsimp only [nextHub, i0]
    have : h - 1 + 1 = h := by omega
    rw [this, Nat.mod_self]
  rw [hwrap] at hL_eq
  have hsucc := hsucc_eOut i0 ⟨h - 1, by omega⟩ pref suf hL_eq hne hlast_blk
  rw [← hL_head] at hsucc
  have hidx0 : (pref.length + 1) % L.length = 0 :=
    (List.Nodup.getElem_inj_iff hL_nodup).mp hsucc
  have hlen_L : L.length = pref.length + 1 + suf.length := by rw [hL_eq]; simp; omega
  have hsuf_nil : suf = [] := by
    have hzero : suf.length = 0 := by
      by_cases hlt : pref.length + 1 < L.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx0; omega
      · omega
    exact List.eq_nil_of_length_eq_zero hzero
  rw [hsuf_nil, List.append_nil] at hL_eq
  -- Contradiction: pick any hub edge `eH ∈ ringHubEdges r`; it must appear in `L`!
  obtain ⟨a, b, hab⟩ := hubGraph_has_edge hr5
  let eH : (ringGraph r).edgeSet := ⟨s(RVert.hub a, RVert.hub b), hab⟩
  have heH_hub : eH ∈ ringHubEdges r := by
    intro w hw
    simp only [eH, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  have heH_mem : eH ∈ L := by
    have hsupp := hq₀_hc.mem_support eH
    rw [support_eq_dropLast_append_singleton q₀, List.mem_append, List.mem_singleton] at hsupp
    rcases hsupp with h | h
    · exact h
    · change eH = eOut i0 at h
      exact (heOut_not_hub i0 (h ▸ heH_hub)).elim
  rw [hL_eq, List.mem_append, List.mem_singleton] at heH_mem
  rcases heH_mem with hpref | heq
  · rcases hpref_inv eH hpref with ⟨k, _, heq | hk_blk⟩ | ⟨k, _, _, heq⟩
    · exact heOut_not_hub k (heq ▸ heH_hub)
    · exact hblk_not_hub k eH hk_blk heH_hub
    · exact heIn_not_hub k (heq ▸ heH_hub)
  · exact heIn_not_hub i0 (heq ▸ heH_hub)

/-! ## Theorem 2 (`thm_ring`) and Corollary 3 (`cor_problems`) -/

/-- Theorem 2 (`thm:ring`): Full structure and PMH failure theorem for `R_r` (`r ≥ 5, 4 ∤ r`). -/
theorem thm_ring (r : ℕ) (hr5 : 5 ≤ r) (hr4 : r % 4 ≠ 0) :
    (ringGraph r).IsRegularOfDegree r ∧
    (ringGraph r).IsHamiltonian ∧
    Even (ringGraph r).edgeFinset.card ∧
    (∃ M, IsHubForm r hr5 M) ∧
    (∀ M, IsHubForm r hr5 M → ¬ HamCycleContains M) ∧
    ¬ HasPMHProperty (ringGraph r).lineGraph ∧
    (Even r → IsEulerianGraph (ringGraph r)) := by
  have hreg := ringGraph_regular hr5
  have hham := ringGraph_hamiltonian hr5
  have hev := ringGraph_even_edges hr5 hr4
  have hex := exists_hubForm hr5 hr4
  have hfail : ∀ M, IsHubForm r hr5 M → ¬ HamCycleContains M :=
    fun M hM => ringGraph_hubForm_fails hr5 M hM
  have hnoPMH : ¬ HasPMHProperty (ringGraph r).lineGraph := by
    intro hpmh
    obtain ⟨M, hM⟩ := hex
    exact hfail M hM (hpmh.2 M hM.1)
  have heul : Even r → IsEulerianGraph (ringGraph r) := ringGraph_eulerian_of_even hr5
  exact ⟨hreg, hham, hev, hex, hfail, hnoPMH, heul⟩

/-- Corollary 3 (`cor:problems`): Problems 11 and 12 of Abreu et al. (EJC 2021) have the answer no.
The clause for `r ≥ 5` states that the graph is connected and has more than two vertices, as both
problems assume. -/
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
  have hpart1 : ∀ n : ℕ, 14 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = n ∧ G.IsRegularOfDegree 4 ∧ G.IsHamiltonian ∧ IsEulerianGraph G ∧
        G.IsEdgeConnected 4 ∧ Even G.edgeFinset.card ∧ ¬ HasPMHProperty G.lineGraph := by
    intro n hn
    have hkR : 4 ≤ n - 10 := by omega
    obtain ⟨hcard, hreg, hedge, hham, heul, hec, _, _, _, hnoPMH⟩ :=
      thm_Fn 4 (n - 10) (Nat.le_refl 4) hkR
    refine ⟨FVert 4 (n - 10), inferInstance, inferInstance, familyGraph 4 (n - 10), inferInstance,
      by omega, hreg, hham, heul, hec, ⟨4 + (n - 10) + 6, by omega⟩, hnoPMH⟩
  have hpart2 : ∀ r : ℕ, 5 ≤ r → r % 4 ≠ 0 →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        2 < Fintype.card V ∧ G.Connected ∧
        G.IsRegularOfDegree r ∧ G.IsHamiltonian ∧ Even G.edgeFinset.card ∧
        (Even r → IsEulerianGraph G) ∧ ¬ HasPMHProperty G.lineGraph := by
    intro r hr5 hr4
    obtain ⟨hreg, hham, hev, _, _, hnoPMH, heul⟩ := thm_ring r hr5 hr4
    obtain ⟨p, hp⟩ := ringGraph_hamiltonianCycle hr5
    have hcard : 2 < Fintype.card (RVert r) := by
      have h3 := hp.isCycle.three_le_length
      rw [hp.length_eq] at h3
      exact h3
    exact ⟨RVert r, inferInstance, inferInstance, ringGraph r, inferInstance,
      hcard, ringGraph_connected hr5, hreg, hham, hev, heul, hnoPMH⟩
  have hpart3 : ∀ kL kR : ℕ, 4 ≤ kL → 4 ≤ kR →
      (familyGraph kL kR).IsHamiltonian ∧ IsEulerianGraph (familyGraph kL kR) ∧
      Even (familyGraph kL kR).edgeFinset.card ∧
      ¬ HasPMHProperty (familyGraph kL kR).lineGraph := by
    intro kL kR hkL hkR
    obtain ⟨_, _, hedge, hham, heul, _, _, _, _, hnoPMH⟩ := thm_Fn kL kR hkL hkR
    exact ⟨hham, heul, ⟨kL + kR + 6, by omega⟩, hnoPMH⟩
  have hpart4 : ∀ r : ℕ, 5 ≤ r → Even r → r % 4 ≠ 0 →
      (ringGraph r).IsHamiltonian ∧ IsEulerianGraph (ringGraph r) ∧
      Even (ringGraph r).edgeFinset.card ∧
      ¬ HasPMHProperty (ringGraph r).lineGraph := by
    intro r hr5 hrev hr4
    obtain ⟨_, hham, hev, _, _, hnoPMH, heul⟩ := thm_ring r hr5 hr4
    exact ⟨hham, heul hrev, hev, hnoPMH⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end LineGraphPerfectMatchings
