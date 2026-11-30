/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.P3Decomp
public import LineGraphPerfectMatchings.CycleWalks
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Structure of `B_k` and `F(k_L, k_R)` (`LineGraphPerfectMatchings.FamilyStructure`)

Proves:
- `lem_paths` (Lemma 6): for every `k ≥ 4`, the edges of `B_k` split into two edge-disjoint
  Hamiltonian paths connecting `{0, 1}` to `{2, 3}`.
- `familyGraph_structure`: for all `k_L, k_R ≥ 4`, `F(k_L, k_R)` has order `k_L + k_R + 6`,
  is 4-regular, has `2(k_L + k_R + 6)` edges, is Hamiltonian (covered by two edge-disjoint
  Hamiltonian cycles `H_1, H_2`), Eulerian, and 4-edge-connected, and admits perfect matchings
  of both crossed and mirror form in `L(F(k_L, k_R))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph

/-! ## Helper: Hamiltonian path from an injective `Fin k → Fin k` -/

theorem list_isChain_of_getElem {α : Type*} {R : α → α → Prop} (L : List α)
    (h : ∀ (i : ℕ) (hi : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'hi)) :
    L.IsChain R := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tl =>
      rw [List.isChain_cons_cons]
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      exact h (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)

/-- Build a Hamiltonian walk of `G` on `Fin k` from an injective function `f : Fin k → Fin k`
whose consecutive values are adjacent. -/
def hamPathOfFn {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}
    (f : Fin k → Fin k)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    G.Walk (f ⟨0, hk⟩) (f ⟨k - 1, by omega⟩) :=
  let L := List.ofFn f
  have hne : L ≠ [] := by
    intro h; have := congrArg List.length h; simp [L] at this; omega
  have hhd : L.head hne = f ⟨0, hk⟩ := by
    simp [L, List.head_ofFn]
  have hcons : L.head hne :: L.tail = L := List.cons_head_tail hne
  have hlast : (L.head hne :: L.tail).getLast (List.cons_ne_nil _ _) = f ⟨k - 1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp [hcons, L]
  have hchain : List.IsChain G.Adj (L.head hne :: L.tail) := by
    rw [hcons]
    refine list_isChain_of_getElem L (fun i hi => ?_)
    have hik : i + 1 < k := by simpa [L] using hi
    simpa [L] using hstep i hik
  (walkOfList (L.head hne) L.tail hchain).copy hhd hlast

theorem hamPathOfFn_support {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}
    (f : Fin k → Fin k)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    (hamPathOfFn hk f hstep).support = List.ofFn f := by
  dsimp only [hamPathOfFn]
  rw [Walk.support_copy, walkOfList_support]
  exact List.cons_head_tail _

theorem hamPathOfFn_isHamiltonian {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}
    (f : Fin k → Fin k) (hinj : Function.Injective f)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    (hamPathOfFn hk f hstep).IsHamiltonian := by
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  have hnodup : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hinj
  intro v
  rw [hamPathOfFn_support]
  obtain ⟨i, rfl⟩ := hsurj v
  exact List.count_eq_one_of_mem hnodup (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem mem_hamPathOfFn_edgeSet {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}
    (f : Fin k → Fin k)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (e : Sym2 (Fin k)) :
    e ∈ (hamPathOfFn hk f hstep).edgeSet ↔
      ∃ (i : ℕ) (hi : i + 1 < k), e = s(f ⟨i, by omega⟩, f ⟨i + 1, hi⟩) := by
  dsimp only [hamPathOfFn]
  rw [Walk.mem_edgeSet, Walk.edges_copy, walkOfList_edges, mem_listEdges_iff]
  have hne : List.ofFn f ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hcons : (List.ofFn f).head hne :: (List.ofFn f).tail = List.ofFn f :=
    List.cons_head_tail hne
  simp only [hcons, List.length_ofFn, List.getElem_ofFn]

/-! ## Adjacency helpers for `blockGraph k` (`k ≥ 5`) -/

private theorem blockAdj_diff_ge5 {k : ℕ} (hk : 5 ≤ k) (i j : Fin k) :
    (blockGraph k).Adj i j ↔
      i ≠ j ∧
      ((j.val + k - i.val) % k = 1 ∨ (j.val + k - i.val) % k = 2 ∨
       (i.val + k - j.val) % k = 1 ∨ (i.val + k - j.val) % k = 2) ∧
      ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
         (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2)) := by
  change blockAdj k i j ↔ _
  unfold blockAdj
  have hne4 : k ≠ 4 := by omega
  simp [hne4]

private theorem mod_sub_eq_of_eq_add {k a b d : ℕ} (ha : a < k) (hb : b < k) (hd : d < k)
    (h : b = a + d ∨ (a + d = k + b)) :
    (b + k - a) % k = d := by
  rcases h with rfl | h
  · have : a + d + k - a = d + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have : b + k - a = d := by omega
    rw [this, Nat.mod_eq_of_lt hd]

/-! ## Case 1: `k = 4` (`K_4`) -/

private theorem lem_paths_four :
    ∃ (x₁ x₂ y₁ y₂ : Fin 4) (p₁ : (blockGraph 4).Walk x₁ y₁) (p₂ : (blockGraph 4).Walk x₂ y₂),
      p₁.IsHamiltonian ∧ p₂.IsHamiltonian ∧
      ({x₁.val, x₂.val} : Set ℕ) = {0, 1} ∧
      ({y₁.val, y₂.val} : Set ℕ) = {2, 3} ∧
      Disjoint p₁.edgeSet p₂.edgeSet ∧
      p₁.edgeSet ∪ p₂.edgeSet = (blockGraph 4).edgeSet := by
  let f₁ : Fin 4 → Fin 4 := fun t =>
    match t.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3
  let f₂ : Fin 4 → Fin 4 := fun t =>
    match t.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  have hf1_inj : Function.Injective f₁ := by decide
  have hf2_inj : Function.Injective f₂ := by decide
  have hf1_step : ∀ (i : ℕ) (hi : i + 1 < 4),
      (blockGraph 4).Adj (f₁ ⟨i, by omega⟩) (f₁ ⟨i + 1, hi⟩) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp [f₁, blockGraph, blockAdj]
  have hf2_step : ∀ (i : ℕ) (hi : i + 1 < 4),
      (blockGraph 4).Adj (f₂ ⟨i, by omega⟩) (f₂ ⟨i + 1, hi⟩) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp [f₂, blockGraph, blockAdj]
  let h4 : 0 < 4 := by omega
  let p₁ := hamPathOfFn h4 f₁ hf1_step
  let p₂ := hamPathOfFn h4 f₂ hf2_step
  refine ⟨_, _, _, _, p₁, p₂,
    hamPathOfFn_isHamiltonian h4 f₁ hf1_inj hf1_step,
    hamPathOfFn_isHamiltonian h4 f₂ hf2_inj hf2_step, ?_, ?_, ?_, ?_⟩
  · ext n; simp [f₁, f₂, or_comm]
  · ext n; simp [f₁, f₂, or_comm]
  · rw [Set.disjoint_left]
    intro e h1 h2
    rw [mem_hamPathOfFn_edgeSet] at h1 h2
    obtain ⟨i, hi, rfl⟩ := h1
    obtain ⟨j, hj, heq⟩ := h2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp [f₁, f₂] at heq
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_union]
      constructor
      · rintro (h | h)
        · exact p₁.edgeSet_subset_edgeSet h
        · exact p₂.edgeSet_subset_edgeSet h
      · intro hadj
        rw [mem_edgeSet] at hadj
        rw [mem_hamPathOfFn_edgeSet, mem_hamPathOfFn_edgeSet]
        have hab : a ≠ b := (blockGraph 4).ne_of_adj hadj
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · left; exact ⟨0, by omega, by simp [f₁, Sym2.eq_swap]⟩
        · left; exact ⟨1, by omega, by simp [f₁]⟩
        · right; exact ⟨0, by omega, by simp [f₂]⟩
        · left; exact ⟨0, by omega, by simp [f₁]⟩
        · exact (hab rfl).elim
        · right; exact ⟨2, by omega, by simp [f₂]⟩
        · right; exact ⟨1, by omega, by simp [f₂, Sym2.eq_swap]⟩
        · left; exact ⟨1, by omega, by simp [f₁, Sym2.eq_swap]⟩
        · right; exact ⟨2, by omega, by simp [f₂, Sym2.eq_swap]⟩
        · exact (hab rfl).elim
        · left; exact ⟨2, by omega, by simp [f₁]⟩
        · right; exact ⟨0, by omega, by simp [f₂, Sym2.eq_swap]⟩
        · right; exact ⟨1, by omega, by simp [f₂]⟩
        · left; exact ⟨2, by omega, by simp [f₁, Sym2.eq_swap]⟩
        · exact (hab rfl).elim

/-! ## Case 2: Odd `k ≥ 5` -/

private def q1OddFun (k : ℕ) (hk : 5 ≤ k) (t : Fin k) : Fin k :=
  if h0 : t.val = 0 then ⟨1, by omega⟩
  else if h1 : t.val = 1 then ⟨2, by omega⟩
  else if h2 : t.val = 2 then ⟨0, by omega⟩
  else ⟨k + 2 - t.val, by have := t.isLt; omega⟩

private def q2OddFun (k : ℕ) (hk : 5 ≤ k) (hodd : k % 2 = 1) (t : Fin k) : Fin k :=
  if h1 : t.val < k / 2 then ⟨2 * t.val + 2, by have := t.isLt; omega⟩
  else if h2 : t.val < k - 1 then ⟨2 * (t.val - k / 2) + 1, by have := t.isLt; omega⟩
  else ⟨0, by omega⟩

private theorem q1OddFun_inj (k : ℕ) (hk : 5 ≤ k) : Function.Injective (q1OddFun k hk) := by
  intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hv := congrArg Fin.val hab
  dsimp only [q1OddFun] at hv
  split_ifs at hv <;> dsimp only at hv <;> ext <;> omega

private theorem q2OddFun_inj (k : ℕ) (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    Function.Injective (q2OddFun k hk hodd) := by
  intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hv := congrArg Fin.val hab
  dsimp only [q2OddFun] at hv
  split_ifs at hv <;> dsimp only at hv <;> ext <;> omega

private theorem q1OddFun_val_0 (k : ℕ) (hk : 5 ≤ k) (i : ℕ) (hi : i = 0) :
    (q1OddFun k hk ⟨i, by omega⟩).val = 1 := by
  unfold q1OddFun; dsimp only; rw [dite_eq_left (by omega)]

private theorem q1OddFun_val_1 (k : ℕ) (hk : 5 ≤ k) (i : ℕ) (hi : i = 1) :
    (q1OddFun k hk ⟨i, by omega⟩).val = 2 := by
  unfold q1OddFun; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q1OddFun_val_2 (k : ℕ) (hk : 5 ≤ k) (i : ℕ) (hi : i = 2) :
    (q1OddFun k hk ⟨i, by omega⟩).val = 0 := by
  unfold q1OddFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q1OddFun_val_ge3 (k : ℕ) (hk : 5 ≤ k) (i : ℕ) (hlo : 3 ≤ i) (hhi : i < k) :
    (q1OddFun k hk ⟨i, hhi⟩).val = k + 2 - i := by
  unfold q1OddFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem q2OddFun_val_lo (k : ℕ) (hk : 5 ≤ k) (hodd : k % 2 = 1) (i : ℕ) (hi : i < k / 2) :
    (q2OddFun k hk hodd ⟨i, by omega⟩).val = 2 * i + 2 := by
  unfold q2OddFun; dsimp only; rw [dite_eq_left hi]

private theorem q2OddFun_val_mid (k : ℕ) (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (i : ℕ) (hlo : k / 2 ≤ i) (hhi : i < k - 1) :
    (q2OddFun k hk hodd ⟨i, by omega⟩).val = 2 * (i - k / 2) + 1 := by
  unfold q2OddFun; dsimp only; rw [dite_eq_right (by omega), dite_eq_left hhi]

private theorem q2OddFun_val_last (k : ℕ) (hk : 5 ≤ k) (hodd : k % 2 = 1) (i : ℕ) (hi : i = k - 1) :
    (q2OddFun k hk hodd ⟨i, by omega⟩).val = 0 := by
  unfold q2OddFun; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem lem_paths_odd (k : ℕ) (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    ∃ (x₁ x₂ y₁ y₂ : Fin k) (p₁ : (blockGraph k).Walk x₁ y₁) (p₂ : (blockGraph k).Walk x₂ y₂),
      p₁.IsHamiltonian ∧ p₂.IsHamiltonian ∧
      ({x₁.val, x₂.val} : Set ℕ) = {0, 1} ∧
      ({y₁.val, y₂.val} : Set ℕ) = {2, 3} ∧
      Disjoint p₁.edgeSet p₂.edgeSet ∧
      p₁.edgeSet ∪ p₂.edgeSet = (blockGraph k).edgeSet := by
  let f₁ := q1OddFun k hk
  let f₂ := q2OddFun k hk hodd
  have hstep1_raw : ∀ (i : ℕ) (hi : i + 1 < k),
      let u := (f₁ ⟨i, by omega⟩).val
      let v := (f₁ ⟨i + 1, hi⟩).val
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = k - 1) ∨
      (3 ≤ v ∧ u = v + 1 ∧ u ≤ k - 1) := by
    intro i hi
    dsimp only [f₁]
    by_cases h0 : i = 0
    · rw [q1OddFun_val_0 k hk i h0, q1OddFun_val_1 k hk (i + 1) (by omega)]
      left; exact ⟨rfl, rfl⟩
    · by_cases h1 : i = 1
      · rw [q1OddFun_val_1 k hk i h1, q1OddFun_val_2 k hk (i + 1) (by omega)]
        right; left; exact ⟨rfl, rfl⟩
      · by_cases h2 : i = 2
        · rw [q1OddFun_val_2 k hk i h2, q1OddFun_val_ge3 k hk (i + 1) (by omega) hi]
          right; right; left; omega
        · rw [q1OddFun_val_ge3 k hk i (by omega) (by omega),
              q1OddFun_val_ge3 k hk (i + 1) (by omega) hi]
          right; right; right; omega
  have hstep2_raw : ∀ (i : ℕ) (hi : i + 1 < k),
      let u := (f₂ ⟨i, by omega⟩).val
      let v := (f₂ ⟨i + 1, hi⟩).val
      (v = u + 2 ∨ u + 2 = k + v) ∧ ¬ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) := by
    intro i hi
    dsimp only [f₂]
    by_cases h1 : i + 1 < k / 2
    · rw [q2OddFun_val_lo k hk hodd i (by omega), q2OddFun_val_lo k hk hodd (i + 1) h1]
      exact ⟨Or.inl (by omega), by omega⟩
    · by_cases h2 : i < k / 2
      · rw [q2OddFun_val_lo k hk hodd i h2, q2OddFun_val_mid k hk hodd (i + 1) (by omega) (by omega)]
        exact ⟨Or.inr (by omega), by omega⟩
      · by_cases h3 : i + 1 < k - 1
        · rw [q2OddFun_val_mid k hk hodd i (by omega) (by omega),
              q2OddFun_val_mid k hk hodd (i + 1) (by omega) h3]
          exact ⟨Or.inl (by omega), by omega⟩
        · rw [q2OddFun_val_mid k hk hodd i (by omega) (by omega),
              q2OddFun_val_last k hk hodd (i + 1) (by omega)]
          exact ⟨Or.inr (by omega), by omega⟩
  have hf1_step : ∀ (i : ℕ) (hi : i + 1 < k),
      (blockGraph k).Adj (f₁ ⟨i, by omega⟩) (f₁ ⟨i + 1, hi⟩) := by
    intro i hi
    rw [blockAdj_diff_ge5 hk]
    have hc := hstep1_raw i hi
    have hu_lt := (f₁ ⟨i, by omega⟩).isLt
    have hv_lt := (f₁ ⟨i + 1, hi⟩).isLt
    rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hlo, huv, hhi⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inr (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inl (by omega))))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inl (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inr (by omega))))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inl (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inl (by omega))))), by omega⟩
  have hf2_step : ∀ (i : ℕ) (hi : i + 1 < k),
      (blockGraph k).Adj (f₂ ⟨i, by omega⟩) (f₂ ⟨i + 1, hi⟩) := by
    intro i hi
    rw [blockAdj_diff_ge5 hk]
    have ⟨hadd, _⟩ := hstep2_raw i hi
    have hu_lt := (f₂ ⟨i, by omega⟩).isLt
    have hv_lt := (f₂ ⟨i + 1, hi⟩).isLt
    refine ⟨by intro h; have := congrArg Fin.val h; omega,
      Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) hadd)), by omega⟩
  let p₁ := hamPathOfFn (by omega : 0 < k) f₁ hf1_step
  let q₂ := hamPathOfFn (by omega : 0 < k) f₂ hf2_step
  let p₂ := q₂.reverse
  have hp1_ham : p₁.IsHamiltonian := hamPathOfFn_isHamiltonian _ f₁ (q1OddFun_inj k hk) hf1_step
  have hp2_ham : p₂.IsHamiltonian := (hamPathOfFn_isHamiltonian _ f₂ (q2OddFun_inj k hk hodd) hf2_step).reverse
  have hp2_edges : p₂.edgeSet = q₂.edgeSet := Walk.edgeSet_reverse q₂
  -- Characterize edges of `p₂`: every edge of `p₂` has diff 2 mod `k` and is NOT `s(0, 2)`
  have hp2_char : ∀ a b : Fin k, s(a, b) ∈ p₂.edgeSet →
      ((b.val + k - a.val) % k = 2 ∨ (a.val + k - b.val) % k = 2) ∧
      ¬ ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)) := by
    intro a b hab
    rw [hp2_edges, mem_hamPathOfFn_edgeSet] at hab
    obtain ⟨i, hi, heq⟩ := hab
    have ⟨hadd, hne02⟩ := hstep2_raw i hi
    have hu_lt := (f₂ ⟨i, by omega⟩).isLt
    have hv_lt := (f₂ ⟨i + 1, hi⟩).isLt
    have hstep2 : ((f₂ ⟨i + 1, hi⟩).val + k - (f₂ ⟨i, by omega⟩).val) % k = 2 :=
      mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) hadd
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl hstep2, hne02⟩
    · exact ⟨Or.inr hstep2, fun h => hne02 (by tauto)⟩
  -- Characterize edges of `p₁`: either `s(0, 2)` or diff 1 mod `k`
  have hp1_char : ∀ a b : Fin k, s(a, b) ∈ p₁.edgeSet →
      ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)) ∨
      ((b.val + k - a.val) % k = 1 ∨ (a.val + k - b.val) % k = 1) := by
    intro a b hab
    rw [mem_hamPathOfFn_edgeSet] at hab
    obtain ⟨i, hi, heq⟩ := hab
    have hc := hstep1_raw i hi
    have hu_lt := (f₁ ⟨i, by omega⟩).isLt
    have hv_lt := (f₁ ⟨i + 1, hi⟩).isLt
    have hstep1 :
        (((f₁ ⟨i, by omega⟩).val = 0 ∧ (f₁ ⟨i + 1, hi⟩).val = 2) ∨
         ((f₁ ⟨i, by omega⟩).val = 2 ∧ (f₁ ⟨i + 1, hi⟩).val = 0)) ∨
        (((f₁ ⟨i + 1, hi⟩).val + k - (f₁ ⟨i, by omega⟩).val) % k = 1 ∨
         ((f₁ ⟨i, by omega⟩).val + k - (f₁ ⟨i + 1, hi⟩).val) % k = 1) := by
      rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hlo, huv, hhi⟩
      · exact Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega))))
      · exact Or.inl (Or.inr ⟨hu, hv⟩)
      · exact Or.inr (Or.inr (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inr (by omega))))
      · exact Or.inr (Or.inr (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inl (by omega))))
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hstep1
    · rcases hstep1 with h | h
      · exact Or.inl (by tauto)
      · exact Or.inr (by tauto)
  refine ⟨f₁ ⟨0, by omega⟩, f₂ ⟨k - 1, by omega⟩, f₁ ⟨k - 1, by omega⟩, f₂ ⟨0, by omega⟩, p₁, p₂,
    hp1_ham, hp2_ham, ?_, ?_, ?_, ?_⟩
  · ext n
    have h1 : (f₁ ⟨0, by omega⟩).val = 1 := q1OddFun_val_0 k hk 0 rfl
    have h2 : (f₂ ⟨k - 1, by omega⟩).val = 0 := q2OddFun_val_last k hk hodd (k - 1) rfl
    rw [h1, h2]; simp [or_comm]
  · ext n
    have h1 : (f₁ ⟨k - 1, by omega⟩).val = 3 := by
      rw [show (f₁ ⟨k - 1, by omega⟩).val = k + 2 - (k - 1) from
        q1OddFun_val_ge3 k hk (k - 1) (by omega) (by omega)]; omega
    have h2 : (f₂ ⟨0, by omega⟩).val = 2 := by
      rw [show (f₂ ⟨0, by omega⟩).val = 2 * 0 + 2 from
        q2OddFun_val_lo k hk hodd 0 (by omega)]
    rw [h1, h2]; simp [or_comm]
  · rw [Set.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      have c1 := hp1_char a b h1
      have c2 := hp2_char a b h2
      rcases c1 with h02 | h1d
      · exact c2.2 h02
      · -- Diff 1 mod k cannot equal diff 2 mod k when `k ≥ 5`
        have ha := a.isLt; have hb := b.isLt
        have hba : (b.val + k - a.val) % k + (a.val + k - b.val) % k = k ∨ a.val = b.val := by
          by_cases hab : a.val = b.val
          · exact Or.inr hab
          · left
            by_cases hlt : a.val < b.val
            · have e1 : (b.val + k - a.val) % k = b.val - a.val := by
                have : b.val + k - a.val = (b.val - a.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have e2 : (a.val + k - b.val) % k = a.val + k - b.val :=
                Nat.mod_eq_of_lt (by omega)
              omega
            · have e1 : (b.val + k - a.val) % k = b.val + k - a.val :=
                Nat.mod_eq_of_lt (by omega)
              have e2 : (a.val + k - b.val) % k = a.val - b.val := by
                have : a.val + k - b.val = (a.val - b.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
        rcases hba with hsum | heq
        · rcases h1d with h1d | h1d <;> rcases c2.1 with h2d | h2d <;> omega
        · rw [heq] at h1d; simp at h1d
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · intro h
        rcases h with h1 | h2
        · exact p₁.edgeSet_subset_edgeSet h1
        · exact p₂.edgeSet_subset_edgeSet h2
      · intro hadj
        rw [mem_edgeSet, blockAdj_diff_ge5 hk] at hadj
        obtain ⟨hne, hdiff, hdel⟩ := hadj
        -- Helper: for any directed step `(x, y)` with `(y + k - x) % k = 1` (and not deleted), `s(x, y) ∈ p₁.edgeSet`
        have hdir1 : ∀ x y : Fin k, (y.val + k - x.val) % k = 1 →
            ¬ ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
               (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2)) →
            s(x, y) ∈ p₁.edgeSet := by
          intro x y hxy hnd
          have hx := x.isLt; have hy := y.isLt
          have hrel : y.val = x.val + 1 ∨ (x.val = k - 1 ∧ y.val = 0) := by
            by_cases hlt : x.val < y.val
            · have : (y.val + k - x.val) % k = y.val - x.val := by
                have : y.val + k - x.val = (y.val - x.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              left; omega
            · by_cases heq : x.val = y.val
              · rw [heq] at hxy
                have : (y.val + k - y.val) % k = 0 := by
                  have : y.val + k - y.val = k := by omega
                  rw [this, Nat.mod_self]
                omega
              · have : (y.val + k - x.val) % k = y.val + k - x.val := Nat.mod_eq_of_lt (by omega)
                right; omega
          rw [mem_hamPathOfFn_edgeSet]
          rcases hrel with hyx | ⟨hxk, hy0⟩
          · by_cases hx1 : x.val = 1
            · refine ⟨0, by omega, ?_⟩
              have h1 : f₁ ⟨0, by omega⟩ = x := by
                ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
              have h2 : f₁ ⟨1, by omega⟩ = y := by
                ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
              rw [h1, h2]
            · have hxge3 : 3 ≤ x.val := by omega
              refine ⟨k + 1 - x.val, by omega, ?_⟩
              have h1 : f₁ ⟨k + 1 - x.val, by omega⟩ = y := by
                ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
              have h2 : f₁ ⟨k + 1 - x.val + 1, by omega⟩ = x := by
                ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
              rw [h1, h2, Sym2.eq_swap]
          · refine ⟨2, by omega, ?_⟩
            have h1 : f₁ ⟨2, by omega⟩ = y := by
              ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
            have h2 : f₁ ⟨3, by omega⟩ = x := by
              ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
            rw [h1, h2, Sym2.eq_swap]
        -- Helper: for any directed step `(x, y)` with `(y + k - x) % k = 2`, `s(x, y) ∈ p₁ ∪ p₂`
        have hdir2 : ∀ x y : Fin k, (y.val + k - x.val) % k = 2 →
            s(x, y) ∈ p₁.edgeSet ∪ p₂.edgeSet := by
          intro x y hxy
          have hx := x.isLt; have hy := y.isLt
          have hrel : y.val = x.val + 2 ∨ (x.val = k - 2 ∧ y.val = 0) ∨ (x.val = k - 1 ∧ y.val = 1) := by
            by_cases hlt : x.val < y.val
            · have : (y.val + k - x.val) % k = y.val - x.val := by
                have : y.val + k - x.val = (y.val - x.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              left; omega
            · by_cases heq : x.val = y.val
              · rw [heq] at hxy
                have : (y.val + k - y.val) % k = 0 := by
                  have : y.val + k - y.val = k := by omega
                  rw [this, Nat.mod_self]
                omega
              · have : (y.val + k - x.val) % k = y.val + k - x.val := Nat.mod_eq_of_lt (by omega)
                omega
          rcases hrel with hyx | ⟨hxk, hy0⟩ | ⟨hxk, hy1⟩
          · by_cases hx0 : x.val = 0
            · left
              rw [mem_hamPathOfFn_edgeSet]
              refine ⟨1, by omega, ?_⟩
              have h1 : f₁ ⟨1, by omega⟩ = y := by
                ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
              have h2 : f₁ ⟨2, by omega⟩ = x := by
                ext; dsimp only [f₁, q1OddFun]; split_ifs <;> dsimp only at * <;> omega
              rw [h1, h2, Sym2.eq_swap]
            · right
              rw [hp2_edges, mem_hamPathOfFn_edgeSet]
              by_cases hxev : x.val % 2 = 0
              · refine ⟨x.val / 2 - 1, by omega, ?_⟩
                have h1 : f₂ ⟨x.val / 2 - 1, by omega⟩ = x := by
                  ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
                have h2 : f₂ ⟨x.val / 2 - 1 + 1, by omega⟩ = y := by
                  ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
                rw [h1, h2]
              · refine ⟨k / 2 + x.val / 2, by omega, ?_⟩
                have h1 : f₂ ⟨k / 2 + x.val / 2, by omega⟩ = x := by
                  ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
                have h2 : f₂ ⟨k / 2 + x.val / 2 + 1, by omega⟩ = y := by
                  ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
                rw [h1, h2]
          · right
            rw [hp2_edges, mem_hamPathOfFn_edgeSet]
            refine ⟨k - 2, by omega, ?_⟩
            have h1 : f₂ ⟨k - 2, by omega⟩ = x := by
              ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
            have h2 : f₂ ⟨k - 2 + 1, by omega⟩ = y := by
              ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
            rw [h1, h2]
          · right
            rw [hp2_edges, mem_hamPathOfFn_edgeSet]
            refine ⟨k / 2 - 1, by omega, ?_⟩
            have h1 : f₂ ⟨k / 2 - 1, by omega⟩ = x := by
              ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
            have h2 : f₂ ⟨k / 2 - 1 + 1, by omega⟩ = y := by
              ext; dsimp only [f₂, q2OddFun]; split_ifs <;> dsimp only at * <;> omega
            rw [h1, h2]
        rcases hdiff with h1 | h2 | h3 | h4
        · exact Or.inl (hdir1 a b h1 hdel)
        · exact hdir2 a b h2
        · rw [Sym2.eq_swap]; exact Or.inl (hdir1 b a h3 (by tauto))
        · rw [Sym2.eq_swap]; exact hdir2 b a h4

/-! ## Case 3: Even `k ≥ 6` -/

private def q1EvenFun (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) (t : Fin k) : Fin k :=
  if h0 : t.val = 0 then ⟨0, by omega⟩
  else if h1 : t.val = 1 then ⟨k - 1, by omega⟩
  else if h2 : t.val = 2 then ⟨1, by omega⟩
  else if h3 : t.val ≤ k / 2 + 1 then ⟨2 * (t.val - 2), by have := t.isLt; omega⟩
  else ⟨2 * (k - t.val) + 1, by have := t.isLt; omega⟩

private def q2EvenFun (k : ℕ) (hk : 6 ≤ k) (t : Fin k) : Fin k :=
  if h0 : t.val = 0 then ⟨1, by omega⟩
  else if h1 : t.val ≤ k - 5 then ⟨t.val + 2, by have := t.isLt; omega⟩
  else if h2 : t.val = k - 4 then ⟨k - 1, by omega⟩
  else if h3 : t.val = k - 3 then ⟨k - 2, by omega⟩
  else if h4 : t.val = k - 2 then ⟨0, by omega⟩
  else ⟨2, by omega⟩

private theorem q1EvenFun_inj (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) :
    Function.Injective (q1EvenFun k hk heven) := by
  intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hv := congrArg Fin.val hab
  dsimp only [q1EvenFun] at hv
  split_ifs at hv <;> dsimp only at hv <;> ext <;> omega

private theorem q2EvenFun_inj (k : ℕ) (hk : 6 ≤ k) :
    Function.Injective (q2EvenFun k hk) := by
  intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hv := congrArg Fin.val hab
  dsimp only [q2EvenFun] at hv
  split_ifs at hv <;> dsimp only at hv <;> ext <;> omega

private theorem q1EvenFun_val_0 (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) (i : ℕ) (hi : i = 0) :
    (q1EvenFun k hk heven ⟨i, by omega⟩).val = 0 := by
  unfold q1EvenFun; dsimp only; rw [dite_eq_left (by omega)]

private theorem q1EvenFun_val_1 (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) (i : ℕ) (hi : i = 1) :
    (q1EvenFun k hk heven ⟨i, by omega⟩).val = k - 1 := by
  unfold q1EvenFun; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q1EvenFun_val_2 (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) (i : ℕ) (hi : i = 2) :
    (q1EvenFun k hk heven ⟨i, by omega⟩).val = 1 := by
  unfold q1EvenFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q1EvenFun_val_mid (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0)
    (i : ℕ) (hlo : 3 ≤ i) (hhi : i ≤ k / 2 + 1) :
    (q1EvenFun k hk heven ⟨i, by omega⟩).val = 2 * (i - 2) := by
  unfold q1EvenFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q1EvenFun_val_hi (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0)
    (i : ℕ) (hlo : k / 2 + 2 ≤ i) (hhi : i < k) :
    (q1EvenFun k hk heven ⟨i, hhi⟩).val = 2 * (k - i) + 1 := by
  unfold q1EvenFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem q2EvenFun_val_0 (k : ℕ) (hk : 6 ≤ k) (i : ℕ) (hi : i = 0) :
    (q2EvenFun k hk ⟨i, by omega⟩).val = 1 := by
  unfold q2EvenFun; dsimp only; rw [dite_eq_left (by omega)]

private theorem q2EvenFun_val_mid (k : ℕ) (hk : 6 ≤ k)
    (i : ℕ) (hlo : 1 ≤ i) (hhi : i ≤ k - 5) :
    (q2EvenFun k hk ⟨i, by omega⟩).val = i + 2 := by
  unfold q2EvenFun; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q2EvenFun_val_k4 (k : ℕ) (hk : 6 ≤ k) (i : ℕ) (hi : i = k - 4) :
    (q2EvenFun k hk ⟨i, by omega⟩).val = k - 1 := by
  unfold q2EvenFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q2EvenFun_val_k3 (k : ℕ) (hk : 6 ≤ k) (i : ℕ) (hi : i = k - 3) :
    (q2EvenFun k hk ⟨i, by omega⟩).val = k - 2 := by
  unfold q2EvenFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

private theorem q2EvenFun_val_k2 (k : ℕ) (hk : 6 ≤ k) (i : ℕ) (hi : i = k - 2) :
    (q2EvenFun k hk ⟨i, by omega⟩).val = 0 := by
  unfold q2EvenFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]

private theorem q2EvenFun_val_k1 (k : ℕ) (hk : 6 ≤ k) (i : ℕ) (hi : i = k - 1) :
    (q2EvenFun k hk ⟨i, by omega⟩).val = 2 := by
  unfold q2EvenFun; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]

private theorem lem_paths_even (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) :
    ∃ (x₁ x₂ y₁ y₂ : Fin k) (p₁ : (blockGraph k).Walk x₁ y₁) (p₂ : (blockGraph k).Walk x₂ y₂),
      p₁.IsHamiltonian ∧ p₂.IsHamiltonian ∧
      ({x₁.val, x₂.val} : Set ℕ) = {0, 1} ∧
      ({y₁.val, y₂.val} : Set ℕ) = {2, 3} ∧
      Disjoint p₁.edgeSet p₂.edgeSet ∧
      p₁.edgeSet ∪ p₂.edgeSet = (blockGraph k).edgeSet := by
  let f₁ := q1EvenFun k hk heven
  let f₂ := q2EvenFun k hk
  have hchar1 : ∀ (i : ℕ) (hi : i + 1 < k),
      let u := (f₁ ⟨i, by omega⟩).val
      let v := (f₁ ⟨i + 1, hi⟩).val
      (u = 0 ∧ v = k - 1) ∨ (u = k - 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (u % 2 = 0 ∧ 2 ≤ u ∧ v = u + 2 ∧ v ≤ k - 2) ∨
      (u = k - 2 ∧ v = k - 3) ∨
      (u % 2 = 1 ∧ 5 ≤ u ∧ u = v + 2 ∧ u ≤ k - 3) := by
    intro i hi
    dsimp only [f₁]
    by_cases h0 : i = 0
    · rw [q1EvenFun_val_0 k hk heven i h0, q1EvenFun_val_1 k hk heven (i + 1) (by omega)]
      left; exact ⟨rfl, rfl⟩
    · by_cases h1 : i = 1
      · rw [q1EvenFun_val_1 k hk heven i h1, q1EvenFun_val_2 k hk heven (i + 1) (by omega)]
        right; left; exact ⟨rfl, rfl⟩
      · by_cases h2 : i = 2
        · rw [q1EvenFun_val_2 k hk heven i h2,
              q1EvenFun_val_mid k hk heven (i + 1) (by omega) (by omega)]
          right; right; left; omega
        · by_cases h3 : i + 1 ≤ k / 2 + 1
          · rw [q1EvenFun_val_mid k hk heven i (by omega) (by omega),
                q1EvenFun_val_mid k hk heven (i + 1) (by omega) h3]
            right; right; right; left; omega
          · by_cases h4 : i = k / 2 + 1
            · rw [q1EvenFun_val_mid k hk heven i (by omega) (by omega),
                  q1EvenFun_val_hi k hk heven (i + 1) (by omega) hi]
              right; right; right; right; left; omega
            · rw [q1EvenFun_val_hi k hk heven i (by omega) (by omega),
                  q1EvenFun_val_hi k hk heven (i + 1) (by omega) hi]
              right; right; right; right; right; omega
  have hchar2 : ∀ (j : ℕ) (hj : j + 1 < k),
      let u := (f₂ ⟨j, by omega⟩).val
      let v := (f₂ ⟨j + 1, hj⟩).val
      (u = 1 ∧ v = 3) ∨
      (3 ≤ u ∧ u ≤ k - 4 ∧ v = u + 1) ∨
      (u = k - 3 ∧ v = k - 1) ∨
      (u = k - 1 ∧ v = k - 2) ∨
      (u = k - 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 2) := by
    intro j hj
    dsimp only [f₂]
    by_cases h0 : j = 0
    · rw [q2EvenFun_val_0 k hk j h0, q2EvenFun_val_mid k hk (j + 1) (by omega) (by omega)]
      left; omega
    · by_cases h1 : j + 1 ≤ k - 5
      · rw [q2EvenFun_val_mid k hk j (by omega) (by omega),
            q2EvenFun_val_mid k hk (j + 1) (by omega) h1]
        right; left; omega
      · by_cases h2 : j = k - 5
        · rw [q2EvenFun_val_mid k hk j (by omega) (by omega),
              q2EvenFun_val_k4 k hk (j + 1) (by omega)]
          right; right; left; omega
        · by_cases h3 : j = k - 4
          · rw [q2EvenFun_val_k4 k hk j h3, q2EvenFun_val_k3 k hk (j + 1) (by omega)]
            right; right; right; left; exact ⟨rfl, rfl⟩
          · by_cases h4 : j = k - 3
            · rw [q2EvenFun_val_k3 k hk j h4, q2EvenFun_val_k2 k hk (j + 1) (by omega)]
              right; right; right; right; left; exact ⟨rfl, rfl⟩
            · rw [q2EvenFun_val_k2 k hk j (by omega), q2EvenFun_val_k1 k hk (j + 1) (by omega)]
              right; right; right; right; right; exact ⟨rfl, rfl⟩
  have hf1_step : ∀ (i : ℕ) (hi : i + 1 < k),
      (blockGraph k).Adj (f₁ ⟨i, by omega⟩) (f₁ ⟨i + 1, hi⟩) := by
    intro i hi
    rw [blockAdj_diff_ge5 (by omega)]
    have hc := hchar1 i hi
    have hu_lt := (f₁ ⟨i, by omega⟩).isLt
    have hv_lt := (f₁ ⟨i + 1, hi⟩).isLt
    rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨_, hlo, hv, hhi⟩ | ⟨hu, hv⟩ | ⟨_, hlo, hv, hhi⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inl (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inr (by omega))))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inr (by omega)))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega)))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inl (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inl (by omega))))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inr (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inl (by omega))))), by omega⟩
  have hf2_step : ∀ (i : ℕ) (hi : i + 1 < k),
      (blockGraph k).Adj (f₂ ⟨i, by omega⟩) (f₂ ⟨i + 1, hi⟩) := by
    intro i hi
    rw [blockAdj_diff_ge5 (by omega)]
    have hc := hchar2 i hi
    have hu_lt := (f₂ ⟨i, by omega⟩).isLt
    have hv_lt := (f₂ ⟨i + 1, hi⟩).isLt
    rcases hc with ⟨hu, hv⟩ | ⟨hlo, hhi, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega)))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega)))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr (Or.inl (mod_sub_eq_of_eq_add hv_lt hu_lt (by omega) (Or.inl (by omega))))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inr (by omega)))), by omega⟩
    · refine ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (mod_sub_eq_of_eq_add hu_lt hv_lt (by omega) (Or.inl (by omega)))), by omega⟩
  let p₁ := hamPathOfFn (by omega : 0 < k) f₁ hf1_step
  let p₂ := hamPathOfFn (by omega : 0 < k) f₂ hf2_step
  refine ⟨f₁ ⟨0, by omega⟩, f₂ ⟨0, by omega⟩, f₁ ⟨k - 1, by omega⟩, f₂ ⟨k - 1, by omega⟩, p₁, p₂,
    hamPathOfFn_isHamiltonian _ f₁ (q1EvenFun_inj k hk heven) hf1_step,
    hamPathOfFn_isHamiltonian _ f₂ (q2EvenFun_inj k hk) hf2_step, ?_, ?_, ?_, ?_⟩
  · ext n
    have h1 : (f₁ ⟨0, by omega⟩).val = 0 := q1EvenFun_val_0 k hk heven 0 rfl
    have h2 : (f₂ ⟨0, by omega⟩).val = 1 := q2EvenFun_val_0 k hk 0 rfl
    rw [h1, h2]
  · ext n
    have h1 : (f₁ ⟨k - 1, by omega⟩).val = 3 := by
      rw [show (f₁ ⟨k - 1, by omega⟩).val = 2 * (k - (k - 1)) + 1 from
        q1EvenFun_val_hi k hk heven (k - 1) (by omega) (by omega)]; omega
    have h2 : (f₂ ⟨k - 1, by omega⟩).val = 2 := q2EvenFun_val_k1 k hk (k - 1) rfl
    rw [h1, h2]; simp [or_comm]
  · rw [Set.disjoint_left]
    intro e h1 h2
    rw [mem_hamPathOfFn_edgeSet] at h1 h2
    obtain ⟨i, hi, rfl⟩ := h1
    obtain ⟨j, hj, heq⟩ := h2
    rw [Sym2.eq_iff] at heq
    have hv : ((f₁ ⟨i, by omega⟩).val = (f₂ ⟨j, by omega⟩).val ∧
               (f₁ ⟨i + 1, hi⟩).val = (f₂ ⟨j + 1, hj⟩).val) ∨
              ((f₁ ⟨i, by omega⟩).val = (f₂ ⟨j + 1, hj⟩).val ∧
               (f₁ ⟨i + 1, hi⟩).val = (f₂ ⟨j, by omega⟩).val) := by
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    have c1 := hchar1 i hi
    have c2 := hchar2 j hj
    rcases c1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases c2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
    omega
  · -- Completeness: every edge of `B_k` lies in `p₁` or `p₂`
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro (h1 | h2)
        · exact p₁.edgeSet_subset_edgeSet h1
        · exact p₂.edgeSet_subset_edgeSet h2
      · intro hadj
        rw [mem_edgeSet, blockAdj_diff_ge5 (by omega)] at hadj
        obtain ⟨_, hdiff, hdel⟩ := hadj
        have hdir1 : ∀ x y : Fin k, (y.val + k - x.val) % k = 1 →
            ¬ ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
               (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2)) →
            s(x, y) ∈ p₁.edgeSet ∪ p₂.edgeSet := by
          intro x y hxy hnd
          have hx := x.isLt; have hy := y.isLt
          have hrel : y.val = x.val + 1 ∨ (x.val = k - 1 ∧ y.val = 0) := by
            by_cases hlt : x.val < y.val
            · have : (y.val + k - x.val) % k = y.val - x.val := by
                have : y.val + k - x.val = (y.val - x.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              left; omega
            · by_cases heq : x.val = y.val
              · rw [heq] at hxy
                have : (y.val + k - y.val) % k = 0 := by
                  have : y.val + k - y.val = k := by omega
                  rw [this, Nat.mod_self]
                omega
              · have : (y.val + k - x.val) % k = y.val + k - x.val := Nat.mod_eq_of_lt (by omega)
                right; omega
          rcases hrel with hyx | ⟨hxk, hy0⟩
          · by_cases hx1 : x.val = 1
            · left; rw [mem_hamPathOfFn_edgeSet]; refine ⟨2, by omega, ?_⟩
              have h1 : f₁ ⟨2, by omega⟩ = x := by
                ext; rw [q1EvenFun_val_2 k hk heven 2 rfl]; omega
              have h2 : f₁ ⟨3, by omega⟩ = y := by
                ext; rw [q1EvenFun_val_mid k hk heven 3 (by omega) (by omega)]; omega
              rw [h1, h2]
            · by_cases hxk3 : x.val = k - 3
              · left; rw [mem_hamPathOfFn_edgeSet]; refine ⟨k / 2 + 1, by omega, ?_⟩
                have h1 : f₁ ⟨k / 2 + 1, by omega⟩ = y := by
                  ext; rw [q1EvenFun_val_mid k hk heven (k / 2 + 1) (by omega) (by omega)]; omega
                have h2 : f₁ ⟨k / 2 + 1 + 1, by omega⟩ = x := by
                  ext; rw [q1EvenFun_val_hi k hk heven (k / 2 + 1 + 1) (by omega) (by omega)]; omega
                rw [h1, h2, Sym2.eq_swap]
              · by_cases hxk2 : x.val = k - 2
                · right; rw [mem_hamPathOfFn_edgeSet]; refine ⟨k - 4, by omega, ?_⟩
                  have h1 : f₂ ⟨k - 4, by omega⟩ = y := by
                    ext; rw [q2EvenFun_val_k4 k hk (k - 4) rfl]; omega
                  have h2 : f₂ ⟨k - 4 + 1, by omega⟩ = x := by
                    ext; rw [q2EvenFun_val_k3 k hk (k - 4 + 1) (by omega)]; omega
                  rw [h1, h2, Sym2.eq_swap]
                · right; rw [mem_hamPathOfFn_edgeSet]; refine ⟨x.val - 2, by omega, ?_⟩
                  have h1 : f₂ ⟨x.val - 2, by omega⟩ = x := by
                    ext; rw [q2EvenFun_val_mid k hk (x.val - 2) (by omega) (by omega)]; omega
                  have h2 : f₂ ⟨x.val - 2 + 1, by omega⟩ = y := by
                    ext; rw [q2EvenFun_val_mid k hk (x.val - 2 + 1) (by omega) (by omega)]; omega
                  rw [h1, h2]
          · left; rw [mem_hamPathOfFn_edgeSet]; refine ⟨0, by omega, ?_⟩
            have h1 : f₁ ⟨0, by omega⟩ = y := by
              ext; rw [q1EvenFun_val_0 k hk heven 0 rfl]; omega
            have h2 : f₁ ⟨1, by omega⟩ = x := by
              ext; rw [q1EvenFun_val_1 k hk heven 1 rfl]; omega
            rw [h1, h2, Sym2.eq_swap]
        have hdir2 : ∀ x y : Fin k, (y.val + k - x.val) % k = 2 →
            s(x, y) ∈ p₁.edgeSet ∪ p₂.edgeSet := by
          intro x y hxy
          have hx := x.isLt; have hy := y.isLt
          have hrel : y.val = x.val + 2 ∨ (x.val = k - 2 ∧ y.val = 0) ∨ (x.val = k - 1 ∧ y.val = 1) := by
            by_cases hlt : x.val < y.val
            · have : (y.val + k - x.val) % k = y.val - x.val := by
                have : y.val + k - x.val = (y.val - x.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              left; omega
            · by_cases heq : x.val = y.val
              · rw [heq] at hxy
                have : (y.val + k - y.val) % k = 0 := by
                  have : y.val + k - y.val = k := by omega
                  rw [this, Nat.mod_self]
                omega
              · have : (y.val + k - x.val) % k = y.val + k - x.val := Nat.mod_eq_of_lt (by omega)
                omega
          rcases hrel with hyx | ⟨hxk, hy0⟩ | ⟨hxk, hy1⟩
          · by_cases hx0 : x.val = 0
            · right; rw [mem_hamPathOfFn_edgeSet]; refine ⟨k - 2, by omega, ?_⟩
              have h1 : f₂ ⟨k - 2, by omega⟩ = x := by
                ext; rw [q2EvenFun_val_k2 k hk (k - 2) rfl]; omega
              have h2 : f₂ ⟨k - 2 + 1, by omega⟩ = y := by
                ext; rw [q2EvenFun_val_k1 k hk (k - 2 + 1) (by omega)]; omega
              rw [h1, h2]
            · by_cases hx1 : x.val = 1
              · right; rw [mem_hamPathOfFn_edgeSet]; refine ⟨0, by omega, ?_⟩
                have h1 : f₂ ⟨0, by omega⟩ = x := by
                  ext; rw [q2EvenFun_val_0 k hk 0 rfl]; omega
                have h2 : f₂ ⟨1, by omega⟩ = y := by
                  ext; rw [q2EvenFun_val_mid k hk 1 (by omega) (by omega)]; omega
                rw [h1, h2]
              · by_cases hxk3 : x.val = k - 3
                · right; rw [mem_hamPathOfFn_edgeSet]; refine ⟨k - 5, by omega, ?_⟩
                  have h1 : f₂ ⟨k - 5, by omega⟩ = x := by
                    ext; rw [q2EvenFun_val_mid k hk (k - 5) (by omega) (by omega)]; omega
                  have h2 : f₂ ⟨k - 5 + 1, by omega⟩ = y := by
                    ext; rw [q2EvenFun_val_k4 k hk (k - 5 + 1) (by omega)]; omega
                  rw [h1, h2]
                · left; rw [mem_hamPathOfFn_edgeSet]
                  by_cases hxev : x.val % 2 = 0
                  · refine ⟨x.val / 2 + 2, by omega, ?_⟩
                    have h1 : f₁ ⟨x.val / 2 + 2, by omega⟩ = x := by
                      ext; rw [q1EvenFun_val_mid k hk heven (x.val / 2 + 2) (by omega) (by omega)]; omega
                    have h2 : f₁ ⟨x.val / 2 + 2 + 1, by omega⟩ = y := by
                      ext; rw [q1EvenFun_val_mid k hk heven (x.val / 2 + 2 + 1) (by omega) (by omega)]; omega
                    rw [h1, h2]
                  · refine ⟨k - (x.val + 1) / 2, by omega, ?_⟩
                    have h1 : f₁ ⟨k - (x.val + 1) / 2, by omega⟩ = y := by
                      ext; rw [q1EvenFun_val_hi k hk heven (k - (x.val + 1) / 2) (by omega) (by omega)]; omega
                    have h2 : f₁ ⟨k - (x.val + 1) / 2 + 1, by omega⟩ = x := by
                      ext; rw [q1EvenFun_val_hi k hk heven (k - (x.val + 1) / 2 + 1) (by omega) (by omega)]; omega
                    rw [h1, h2, Sym2.eq_swap]
          · right; rw [mem_hamPathOfFn_edgeSet]; refine ⟨k - 3, by omega, ?_⟩
            have h1 : f₂ ⟨k - 3, by omega⟩ = x := by
              ext; rw [q2EvenFun_val_k3 k hk (k - 3) rfl]; omega
            have h2 : f₂ ⟨k - 3 + 1, by omega⟩ = y := by
              ext; rw [q2EvenFun_val_k2 k hk (k - 3 + 1) (by omega)]; omega
            rw [h1, h2]
          · left; rw [mem_hamPathOfFn_edgeSet]; refine ⟨1, by omega, ?_⟩
            have h1 : f₁ ⟨1, by omega⟩ = x := by
              ext; rw [q1EvenFun_val_1 k hk heven 1 rfl]; omega
            have h2 : f₁ ⟨2, by omega⟩ = y := by
              ext; rw [q1EvenFun_val_2 k hk heven 2 rfl]; omega
            rw [h1, h2]
        rcases hdiff with h1 | h2 | h3 | h4
        · exact hdir1 a b h1 hdel
        · exact hdir2 a b h2
        · rw [Sym2.eq_swap]; exact hdir1 b a h3 (by tauto)
        · rw [Sym2.eq_swap]; exact hdir2 b a h4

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
  by_cases h4 : k = 4
  · subst h4; exact lem_paths_four
  · by_cases hodd : k % 2 = 1
    · exact lem_paths_odd k (by omega) hodd
    · exact lem_paths_even k (by omega) (by omega)

/-! ## Two edge-disjoint Hamiltonian cycles of `F(k_L, k_R)` and structural properties -/

theorem card_FVert (kL kR : ℕ) : Fintype.card (FVert kL kR) = kL + kR + 6 := by
  rw [Fintype.card_congr (FVert.equivSum kL kR)]
  simp
  omega

/-- Embedding of the left block `B_{k_L}` into `F(k_L, k_R)`. -/
def leftBlockHom (kL kR : ℕ) : blockGraph kL →g familyGraph kL kR where
  toFun := FVert.left
  map_rel' h := h

/-- Embedding of the right block `B_{k_R}` into `F(k_L, k_R)`. -/
def rightBlockHom (kL kR : ℕ) : blockGraph kR →g familyGraph kL kR where
  toFun := FVert.right
  map_rel' h := h

/-- In a Hamiltonian cycle `c`, every vertex `v` is incident to exactly 2 edges of `c`. -/
theorem card_hamCycle_incident_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₀ : V} (c : G.Walk v₀ v₀) (hc : c.IsHamiltonianCycle) (v : V) :
    ((G.neighborFinset v).filter (fun y => s(v, y) ∈ c.edges)).card = 2 := by
  let c' := c.rotate v (hc.mem_support v)
  have hc' : c'.IsHamiltonianCycle := hc.rotate (hc.mem_support v)
  have hc'_edges : c'.edgeSet = c.edgeSet := edgeSet_rotate c (hc.mem_support v)
  cases hc'eq : c' with
  | nil => exact (hc'.isCycle.ne_nil hc'eq).elim
  | @cons _ a _ hva rest =>
    cases hrev : rest.reverse with
    | nil =>
      -- Then `c'` has length 1, impossible since cycle has length ≥ 3
      have hlen : c'.length = 1 := by
        rw [hc'eq]
        have : rest.length = 0 := by
          have := congrArg Walk.length hrev
          simpa [Walk.length_reverse] using this
        simp [this]
      have h3 := hc'.isCycle.three_le_length
      omega
    | @cons _ b _ hvb rest' =>
      have hab : a ≠ b := by
        intro heq
        subst heq
        have hnodup : c'.edges.Nodup := hc'.isCycle.isTrail.edges_nodup
        rw [hc'eq, Walk.edges_cons, List.nodup_cons] at hnodup
        have hmem_rest : s(v, a) ∈ rest.edges := by
          have h1 : s(v, a) ∈ rest.reverse.edges := by rw [hrev]; exact List.mem_cons_self
          simpa [Walk.edges_reverse] using h1
        exact hnodup.1 hmem_rest
      have hset : (G.neighborFinset v).filter (fun y => s(v, y) ∈ c.edges) = {a, b} := by
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        have hmem_iff : s(v, y) ∈ c.edges ↔ s(v, y) ∈ c'.edges := by
          rw [← Walk.mem_edgeSet, ← hc'_edges, Walk.mem_edgeSet]
        rw [hmem_iff]
        constructor
        · rintro ⟨hvy, hmem⟩
          rw [hc'eq, Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hmem_rest
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl rfl
            · exact (G.ne_of_adj hvy rfl).elim
          · have hmem_rev : s(v, y) ∈ rest.reverse.edges := by simpa [Walk.edges_reverse] using hmem_rest
            rw [hrev, Walk.edges_cons, List.mem_cons] at hmem_rev
            rcases hmem_rev with heq | hmem_rest'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr rfl
              · exact (G.ne_of_adj hvy rfl).elim
            · exfalso
              have hv_in_rest' : v ∈ rest'.support :=
                Walk.fst_mem_support_of_mem_edges rest' hmem_rest'
              have hnodup_tail : c'.support.tail.Nodup := hc'.isCycle.support_nodup
              have htail : c'.support.tail = rest.support := by rw [hc'eq]; rfl
              have hrev_nd : rest.reverse.support.Nodup := by
                rw [Walk.support_reverse, List.nodup_reverse, ← htail]; exact hnodup_tail
              rw [hrev, Walk.support_cons, List.nodup_cons] at hrev_nd
              exact hrev_nd.1 hv_in_rest'
        · rintro (rfl | rfl)
          · refine ⟨hva, ?_⟩; rw [hc'eq]; exact List.mem_cons_self
          · refine ⟨hvb, ?_⟩
            rw [hc'eq, Walk.edges_cons]
            apply List.mem_cons_of_mem
            have : s(v, y) ∈ rest.reverse.edges := by rw [hrev]; exact List.mem_cons_self
            simpa [Walk.edges_reverse] using this
      rw [hset, Finset.card_pair hab]

/-- If `G` is covered by two edge-disjoint Hamiltonian cycles, then `G` is 4-regular
and has `2 * Fintype.card V` edges. -/
theorem regular_and_edges_of_two_hamCycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (h₁ h₂ : G.Walk v v)
    (hh₁ : h₁.IsHamiltonianCycle) (hh₂ : h₂.IsHamiltonianCycle)
    (hdisj : Disjoint h₁.edgeSet h₂.edgeSet)
    (hcov : h₁.edgeSet ∪ h₂.edgeSet = G.edgeSet) :
    G.IsRegularOfDegree 4 ∧ G.edgeFinset.card = 2 * Fintype.card V := by
  have hreg : G.IsRegularOfDegree 4 := by
    intro u
    have hpart : G.neighborFinset u =
        (G.neighborFinset u).filter (fun y => s(u, y) ∈ h₁.edges) ∪
        (G.neighborFinset u).filter (fun y => s(u, y) ∈ h₂.edges) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset, ← Walk.mem_edgeSet]
      constructor
      · intro huy
        have he : s(u, y) ∈ h₁.edgeSet ∪ h₂.edgeSet := by rw [hcov]; exact huy
        rcases he with h | h
        · exact Or.inl ⟨huy, h⟩
        · exact Or.inr ⟨huy, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj_nb : Disjoint
        ((G.neighborFinset u).filter (fun y => s(u, y) ∈ h₁.edges))
        ((G.neighborFinset u).filter (fun y => s(u, y) ∈ h₂.edges)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact Set.disjoint_left.mp hdisj
        (Walk.mem_edgeSet.mpr (Finset.mem_filter.mp hy1).2)
        (Walk.mem_edgeSet.mpr (Finset.mem_filter.mp hy2).2)
    rw [SimpleGraph.degree, hpart, Finset.card_union_of_disjoint hdisj_nb,
      card_hamCycle_incident_eq_two h₁ hh₁ u, card_hamCycle_incident_eq_two h₂ hh₂ u]
  refine ⟨hreg, ?_⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdegsum : ∑ u : V, G.degree u = 4 * Fintype.card V := by
    simp [hreg _, mul_comm]
  omega

/-- Any closed walk of length `≥ 3` with `support.tail.Nodup` is automatically a trail. -/
private theorem isTrail_of_support_tail_nodup {V : Type*} {G : SimpleGraph V}
    {v : V} (w : G.Walk v v) (hnd : w.support.tail.Nodup) (h3 : 3 ≤ w.length) :
    w.IsTrail := by
  cases hw : w with
  | nil => rw [hw] at h3; simp at h3
  | @cons _ u _ huv rest =>
    rw [hw] at hnd h3
    have hrest_nd : rest.support.Nodup := by simpa [Walk.support_cons] using hnd
    have hrest_tr : rest.IsTrail := (Walk.IsPath.mk' hrest_nd).isTrail
    rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hrest_tr.edges_nodup⟩
    intro hmem
    -- `s(v, u) ∈ rest.edges` means `s(v, u) ∈ rest.reverse.edges`!
    have hrev_mem : s(v, u) ∈ rest.reverse.edges := by simpa [Walk.edges_reverse] using hmem
    cases hrev : rest.reverse with
    | nil =>
      have : rest.length = 0 := by
        have := congrArg Walk.length hrev; simpa [Walk.length_reverse] using this
      simp at h3; omega
    | @cons _ b _ hvb rest' =>
      rw [hrev, Walk.edges_cons, List.mem_cons] at hrev_mem
      rcases hrev_mem with heq | hmem'
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · -- Now `rest.reverse` goes `v → u → ... → u`, so `u` is BOTH first and last of `rest'`,
          -- meaning `rest'` has length 0 (`rest.length = 1`, `w.length = 2 < 3`)!
          have hrev_nd : rest.reverse.support.Nodup := by
            rw [Walk.support_reverse, List.nodup_reverse]; exact hrest_nd
          rw [hrev, Walk.support_cons] at hrev_nd
          have hu_last : rest'.support.getLast (Walk.support_ne_nil _) = u := Walk.getLast_support rest'
          have hu_head : rest'.support.head (Walk.support_ne_nil _) = u := Walk.head_support rest'
          have hlen' : rest'.length = 0 := by
            cases hrest' : rest' with
            | nil => rfl
            | @cons _ c _ _ tl =>
              rw [hrest', Walk.support_cons, List.nodup_cons, List.nodup_cons] at hrev_nd
              have hu_in_tl : u ∈ tl.support := Walk.end_mem_support tl
              exact (hrev_nd.2.1 hu_in_tl).elim
          have hrlen : rest.length = 1 := by
            have := congrArg Walk.length hrev
            rw [Walk.length_reverse, Walk.length_cons, hlen'] at this
            exact this
          simp [hrlen] at h3
        · exact G.loopless.irrefl _ huv
      · have hv_in : v ∈ rest'.support := Walk.fst_mem_support_of_mem_edges rest' hmem'
        have hrev_nd : rest.reverse.support.Nodup := by
          rw [Walk.support_reverse, List.nodup_reverse]; exact hrest_nd
        rw [hrev, Walk.support_cons, List.nodup_cons] at hrev_nd
        exact hrev_nd.1 hv_in

/-- Construct the two edge-disjoint Hamiltonian cycles `H₁, H₂` covering `F(k_L, k_R)`. -/
theorem two_hamCycles_familyGraph (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR) :
    ∃ (h₁ h₂ : (familyGraph kL kR).Walk .mid0 .mid0),
      h₁.IsHamiltonianCycle ∧ h₂.IsHamiltonianCycle ∧
      Disjoint h₁.edgeSet h₂.edgeSet ∧
      h₁.edgeSet ∪ h₂.edgeSet = (familyGraph kL kR).edgeSet := by
  obtain ⟨x₁L, x₂L, y₁L, y₂L, p₁L, p₂L, hp1L, hp2L, hxL, hyL, hdisjL, hcovL⟩ := lem_paths kL hkL
  obtain ⟨x₁R, x₂R, y₁R, y₂R, p₁R, p₂R, hp1R, hp2R, hxR, hyR, hdisjR, hcovR⟩ := lem_paths kR hkR
  have hmem01 : ∀ {k : ℕ} {a b : Fin k}, ({a.val, b.val} : Set ℕ) = {0, 1} →
      (a.val = 0 ∨ a.val = 1) ∧ (b.val = 0 ∨ b.val = 1) ∧ a ≠ b := by
    intro k a b h
    have ha : a.val ∈ ({0, 1} : Set ℕ) := h ▸ Set.mem_insert a.val _
    have hb : b.val ∈ ({0, 1} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton b.val)
    have h0 : (0 : ℕ) ∈ ({a.val, b.val} : Set ℕ) := h.symm ▸ Set.mem_insert 0 _
    have h1 : (1 : ℕ) ∈ ({a.val, b.val} : Set ℕ) := h.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton 1)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb h0 h1
    refine ⟨ha, hb, fun heq => ?_⟩
    rw [heq] at h0 h1
    omega
  have hmem23 : ∀ {k : ℕ} {a b : Fin k}, ({a.val, b.val} : Set ℕ) = {2, 3} →
      (a.val = 2 ∨ a.val = 3) ∧ (b.val = 2 ∨ b.val = 3) ∧ a ≠ b := by
    intro k a b h
    have ha : a.val ∈ ({2, 3} : Set ℕ) := h ▸ Set.mem_insert a.val _
    have hb : b.val ∈ ({2, 3} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton b.val)
    have h2 : (2 : ℕ) ∈ ({a.val, b.val} : Set ℕ) := h.symm ▸ Set.mem_insert 2 _
    have h3 : (3 : ℕ) ∈ ({a.val, b.val} : Set ℕ) := h.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton 3)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb h2 h3
    refine ⟨ha, hb, fun heq => ?_⟩
    rw [heq] at h2 h3
    omega
  obtain ⟨hx1L, hx2L, hxneL⟩ := hmem01 hxL
  obtain ⟨hy1L, hy2L, hyneL⟩ := hmem23 hyL
  obtain ⟨hx1R, hx2R, hxneR⟩ := hmem01 hxR
  obtain ⟨hy1R, hy2R, hyneR⟩ := hmem23 hyR
  let q₁L : (familyGraph kL kR).Walk (.left x₁L) (.left y₁L) := p₁L.map (leftBlockHom kL kR)
  let q₂L : (familyGraph kL kR).Walk (.left y₂L) (.left x₂L) := p₂L.reverse.map (leftBlockHom kL kR)
  let q₁R : (familyGraph kL kR).Walk (.right x₁R) (.right y₁R) := p₁R.map (rightBlockHom kL kR)
  let q₂R : (familyGraph kL kR).Walk (.right y₂R) (.right x₂R) := p₂R.reverse.map (rightBlockHom kL kR)
  have h68 : (familyGraph kL kR).Adj .mid0 .portR0 := trivial
  have h8x1R : (familyGraph kL kR).Adj .portR0 (.right x₁R) := hx1R
  have hy1R9 : (familyGraph kL kR).Adj (.right y₁R) .portR1 := hy1R
  have h97 : (familyGraph kL kR).Adj .portR1 .mid1 := trivial
  have h74 : (familyGraph kL kR).Adj .mid1 .portL0 := trivial
  have h4x1L : (familyGraph kL kR).Adj .portL0 (.left x₁L) := hx1L
  have hy1L5 : (familyGraph kL kR).Adj (.left y₁L) .portL1 := hy1L
  have h56 : (familyGraph kL kR).Adj .portL1 .mid0 := trivial
  let H₁ : (familyGraph kL kR).Walk .mid0 .mid0 :=
    Walk.cons h68 (Walk.cons h8x1R (q₁R.append (Walk.cons hy1R9 (Walk.cons h97
      (Walk.cons h74 (Walk.cons h4x1L (q₁L.append (Walk.cons hy1L5 (Walk.cons h56 Walk.nil)))))))))
  have h69 : (familyGraph kL kR).Adj .mid0 .portR1 := trivial
  have h9y2R : (familyGraph kL kR).Adj .portR1 (.right y₂R) := hy2R
  have hx2R8 : (familyGraph kL kR).Adj (.right x₂R) .portR0 := hx2R
  have h87 : (familyGraph kL kR).Adj .portR0 .mid1 := trivial
  have h75 : (familyGraph kL kR).Adj .mid1 .portL1 := trivial
  have h5y2L : (familyGraph kL kR).Adj .portL1 (.left y₂L) := hy2L
  have hx2L4 : (familyGraph kL kR).Adj (.left x₂L) .portL0 := hx2L
  have h46 : (familyGraph kL kR).Adj .portL0 .mid0 := trivial
  let H₂ : (familyGraph kL kR).Walk .mid0 .mid0 :=
    Walk.cons h69 (Walk.cons h9y2R (q₂R.append (Walk.cons hx2R8 (Walk.cons h87
      (Walk.cons h75 (Walk.cons h5y2L (q₂L.append (Walk.cons hx2L4 (Walk.cons h46 Walk.nil)))))))))
  -- Helper: show support tail count = 1 and edges nodup for a cycle built from two block paths
  have hcount_map_left : ∀ {a b : Fin kL} (p : (blockGraph kL).Walk a b), p.IsHamiltonian →
      (∀ v : FVert kL kR, (p.map (leftBlockHom kL kR)).support.count v =
        match v with | .left _ => 1 | _ => 0) ∧
      (p.map (leftBlockHom kL kR)).support.Nodup ∧
      (p.map (leftBlockHom kL kR)).IsTrail := by
    intro a b p hp
    have hsupp : (p.map (leftBlockHom kL kR)).support = p.support.map FVert.left := Walk.support_map _ _
    have hp_nd : p.support.Nodup := List.nodup_iff_count_le_one.mpr (fun x => (hp x).le)
    have hnd : (p.map (leftBlockHom kL kR)).support.Nodup := by
      rw [hsupp]; exact hp_nd.map (fun _ _ h => FVert.left.inj h)
    have htrail : (p.map (leftBlockHom kL kR)).IsTrail :=
      (Walk.IsPath.mk' hnd).isTrail
    refine ⟨fun v => ?_, hnd, htrail⟩
    rw [hsupp]
    cases v with
    | left i =>
      rw [List.count_map_of_injective _ _ (fun _ _ h => FVert.left.inj h)]
      exact hp i
    | _ =>
      rw [List.count_eq_zero]
      simp
  have hcount_map_right : ∀ {a b : Fin kR} (p : (blockGraph kR).Walk a b), p.IsHamiltonian →
      (∀ v : FVert kL kR, (p.map (rightBlockHom kL kR)).support.count v =
        match v with | .right _ => 1 | _ => 0) ∧
      (p.map (rightBlockHom kL kR)).support.Nodup ∧
      (p.map (rightBlockHom kL kR)).IsTrail := by
    intro a b p hp
    have hsupp : (p.map (rightBlockHom kL kR)).support = p.support.map FVert.right := Walk.support_map _ _
    have hp_nd : p.support.Nodup := List.nodup_iff_count_le_one.mpr (fun x => (hp x).le)
    have hnd : (p.map (rightBlockHom kL kR)).support.Nodup := by
      rw [hsupp]; exact hp_nd.map (fun _ _ h => FVert.right.inj h)
    have htrail : (p.map (rightBlockHom kL kR)).IsTrail :=
      (Walk.IsPath.mk' hnd).isTrail
    refine ⟨fun v => ?_, hnd, htrail⟩
    rw [hsupp]
    cases v with
    | right i =>
      rw [List.count_map_of_injective _ _ (fun _ _ h => FVert.right.inj h)]
      exact hp i
    | _ =>
      rw [List.count_eq_zero]
      simp
  obtain ⟨hc1L, hnd1L, htr1L⟩ := hcount_map_left p₁L hp1L
  obtain ⟨hc2L, hnd2L, htr2L⟩ := hcount_map_left p₂L.reverse hp2L.reverse
  obtain ⟨hc1R, hnd1R, htr1R⟩ := hcount_map_right p₁R hp1R
  obtain ⟨hc2R, hnd2R, htr2R⟩ := hcount_map_right p₂R.reverse hp2R.reverse
  have hH1_tail : H₁.support.tail =
      .portR0 :: (q₁R.support ++ (.portR1 :: .mid1 :: .portL0 :: (q₁L.support ++ [.portL1, .mid0]))) := by
    dsimp only [H₁]
    simp only [Walk.support_cons, List.tail_cons, Walk.support_append, Walk.support_nil]
  have hH2_tail : H₂.support.tail =
      .portR1 :: (q₂R.support ++ (.portR0 :: .mid1 :: .portL1 :: (q₂L.support ++ [.portL0, .mid0]))) := by
    dsimp only [H₂]
    simp only [Walk.support_cons, List.tail_cons, Walk.support_append, Walk.support_nil]
  have hq1L_cnt : ∀ v : FVert kL kR, q₁L.support.count v = match v with | .left _ => 1 | _ => 0 := hc1L
  have hq2L_cnt : ∀ v : FVert kL kR, q₂L.support.count v = match v with | .left _ => 1 | _ => 0 := hc2L
  have hq1R_cnt : ∀ v : FVert kL kR, q₁R.support.count v = match v with | .right _ => 1 | _ => 0 := hc1R
  have hq2R_cnt : ∀ v : FVert kL kR, q₂R.support.count v = match v with | .right _ => 1 | _ => 0 := hc2R
  have hH1_cnt : ∀ v : FVert kL kR, H₁.support.tail.count v = 1 := by
    intro v
    rw [hH1_tail]
    simp only [List.count_cons, List.count_append, List.count_nil, hq1R_cnt v, hq1L_cnt v]
    cases v <;> simp
  have hH2_cnt : ∀ v : FVert kL kR, H₂.support.tail.count v = 1 := by
    intro v
    rw [hH2_tail]
    simp only [List.count_cons, List.count_append, List.count_nil, hq2R_cnt v, hq2L_cnt v]
    cases v <;> simp
  have hH1_edges : H₁.edges =
      s(.mid0, .portR0) :: s(.portR0, .right x₁R) :: (q₁R.edges ++
      (s(.right y₁R, .portR1) :: s(.portR1, .mid1) :: s(.mid1, .portL0) :: s(.portL0, .left x₁L) ::
      (q₁L.edges ++ [s(.left y₁L, .portL1), s(.portL1, .mid0)]))) := by
    dsimp only [H₁]
    simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil]
  have hH2_edges : H₂.edges =
      s(.mid0, .portR1) :: s(.portR1, .right y₂R) :: (q₂R.edges ++
      (s(.right x₂R, .portR0) :: s(.portR0, .mid1) :: s(.mid1, .portL1) :: s(.portL1, .left y₂L) ::
      (q₂L.edges ++ [s(.left x₂L, .portL0), s(.portL0, .mid0)]))) := by
    dsimp only [H₂]
    simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil]
  have hleft_edge_mem : ∀ {a b : Fin kL} (p : (blockGraph kL).Walk a b) (e : Sym2 (FVert kL kR)),
      e ∈ (p.map (leftBlockHom kL kR)).edges ↔ ∃ e' ∈ p.edges, e'.map FVert.left = e := by
    intro a b p e
    rw [Walk.edges_map, List.mem_map]
    rfl
  have hright_edge_mem : ∀ {a b : Fin kR} (p : (blockGraph kR).Walk a b) (e : Sym2 (FVert kL kR)),
      e ∈ (p.map (rightBlockHom kL kR)).edges ↔ ∃ e' ∈ p.edges, e'.map FVert.right = e := by
    intro a b p e
    rw [Walk.edges_map, List.mem_map]
    rfl
  have hq1L_edge : ∀ e, e ∈ q₁L.edges ↔ ∃ e' ∈ p₁L.edges, e'.map FVert.left = e := hleft_edge_mem p₁L
  have hq2L_edge : ∀ e, e ∈ q₂L.edges ↔ ∃ e' ∈ p₂L.reverse.edges, e'.map FVert.left = e := hleft_edge_mem p₂L.reverse
  have hq1R_edge : ∀ e, e ∈ q₁R.edges ↔ ∃ e' ∈ p₁R.edges, e'.map FVert.right = e := hright_edge_mem p₁R
  have hq2R_edge : ∀ e, e ∈ q₂R.edges ↔ ∃ e' ∈ p₂R.reverse.edges, e'.map FVert.right = e := hright_edge_mem p₂R.reverse
  have hqL_only : ∀ {a b : Fin kL} (p : (blockGraph kL).Walk a b) (u v : FVert kL kR),
      s(u, v) ∈ (p.map (leftBlockHom kL kR)).edges → (∃ i, u = .left i) ∧ (∃ j, v = .left j) := by
    intro a b p u v hmem
    rw [hleft_edge_mem] at hmem
    obtain ⟨e', _, heq⟩ := hmem
    induction e' using Sym2.ind with
    | _ i j =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      · exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
  have hqR_only : ∀ {a b : Fin kR} (p : (blockGraph kR).Walk a b) (u v : FVert kL kR),
      s(u, v) ∈ (p.map (rightBlockHom kL kR)).edges → (∃ i, u = .right i) ∧ (∃ j, v = .right j) := by
    intro a b p u v hmem
    rw [hright_edge_mem] at hmem
    obtain ⟨e', _, heq⟩ := hmem
    induction e' using Sym2.ind with
    | _ i j =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      · exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
  have hH1_nd : H₁.support.tail.Nodup := List.nodup_iff_count_le_one.mpr (fun v => (hH1_cnt v).le)
  have hH2_nd : H₂.support.tail.Nodup := List.nodup_iff_count_le_one.mpr (fun v => (hH2_cnt v).le)
  have hH1_len3 : 3 ≤ H₁.length := by
    have : H₁.support.tail.length = H₁.length := by rw [List.length_tail, Walk.length_support]; omega
    rw [← this, hH1_tail]; simp; omega
  have hH2_len3 : 3 ≤ H₂.length := by
    have : H₂.support.tail.length = H₂.length := by rw [List.length_tail, Walk.length_support]; omega
    rw [← this, hH2_tail]; simp; omega
  have hH1_trail : H₁.IsTrail := isTrail_of_support_tail_nodup H₁ hH1_nd hH1_len3
  have hH2_trail : H₂.IsTrail := isTrail_of_support_tail_nodup H₂ hH2_nd hH2_len3
  have hH1_hc : H₁.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    exact ⟨⟨⟨hH1_trail, by simp [H₁]⟩, hH1_nd⟩, hH1_cnt⟩
  have hH2_hc : H₂.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    exact ⟨⟨⟨hH2_trail, by simp [H₂]⟩, hH2_nd⟩, hH2_cnt⟩
  refine ⟨H₁, H₂, hH1_hc, hH2_hc, ?_, ?_⟩
  · -- Disjointness of `H₁.edgeSet` and `H₂.edgeSet`
    rw [Set.disjoint_left]
    intro e h1 h2
    rw [Walk.mem_edgeSet, hH1_edges] at h1
    rw [Walk.mem_edgeSet, hH2_edges] at h2
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1 h2
    have hqL_disj : ∀ e', e' ∈ q₁L.edges → e' ∉ q₂L.edges := by
      intro e' hm1 hm2
      rw [hq1L_edge] at hm1
      rw [hq2L_edge] at hm2
      obtain ⟨e1, he1, rfl⟩ := hm1
      obtain ⟨e2, he2, heq⟩ := hm2
      have h12 : e2 = e1 := Sym2.map.injective (fun _ _ h => FVert.left.inj h) heq
      subst h12
      have he2' : e2 ∈ p₂L.edgeSet := by simpa [Walk.mem_edgeSet, Walk.edges_reverse] using he2
      exact Set.disjoint_left.mp hdisjL (by simpa [Walk.mem_edgeSet] using he1) he2'
    have hqR_disj : ∀ e', e' ∈ q₁R.edges → e' ∉ q₂R.edges := by
      intro e' hm1 hm2
      rw [hq1R_edge] at hm1
      rw [hq2R_edge] at hm2
      obtain ⟨e1, he1, rfl⟩ := hm1
      obtain ⟨e2, he2, heq⟩ := hm2
      have h12 : e2 = e1 := Sym2.map.injective (fun _ _ h => FVert.right.inj h) heq
      subst h12
      have he2' : e2 ∈ p₂R.edgeSet := by simpa [Walk.mem_edgeSet, Walk.edges_reverse] using he2
      exact Set.disjoint_left.mp hdisjR (by simpa [Walk.mem_edgeSet] using he1) he2'
    have hnot_qR : ∀ {u v : FVert kL kR},
        (∀ i, u ≠ .right i) ∨ (∀ j, v ≠ .right j) → s(u, v) ∉ q₁R.edges ∧ s(u, v) ∉ q₂R.edges := by
      intro u v h
      constructor <;> intro hm <;>
      · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hqR_only _ u v hm
        rcases h with hu | hv
        · exact hu i hi
        · exact hv j hj
    have hnot_qL : ∀ {u v : FVert kL kR},
        (∀ i, u ≠ .left i) ∨ (∀ j, v ≠ .left j) → s(u, v) ∉ q₁L.edges ∧ s(u, v) ∉ q₂L.edges := by
      intro u v h
      constructor <;> intro hm <;>
      · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hqL_only _ u v hm
        rcases h with hu | hv
        · exact hu i hi
        · exact hv j hj
    have hqR_not_qL : ∀ e', e' ∈ q₁R.edges → e' ∉ q₂L.edges := by
      intro e' hR hL
      induction e' using Sym2.ind with
      | _ u v =>
        obtain ⟨⟨_, huR⟩, _⟩ := hqR_only _ u v hR
        obtain ⟨⟨_, huL⟩, _⟩ := hqL_only _ u v hL
        rw [huR] at huL; cases huL
    have hqL_not_qR : ∀ e', e' ∈ q₁L.edges → e' ∉ q₂R.edges := by
      intro e' hL hR
      induction e' using Sym2.ind with
      | _ u v =>
        obtain ⟨⟨_, huL⟩, _⟩ := hqL_only _ u v hL
        obtain ⟨⟨_, huR⟩, _⟩ := hqR_only _ u v hR
        rw [huR] at huL; cases huL
    have h1' : e = s(.mid0, .portR0) ∨ e = s(.portR0, .right x₁R) ∨ e ∈ q₁R.edges ∨
        e = s(.right y₁R, .portR1) ∨ e = s(.portR1, .mid1) ∨ e = s(.mid1, .portL0) ∨
        e = s(.portL0, .left x₁L) ∨ e ∈ q₁L.edges ∨ e = s(.left y₁L, .portL1) ∨
        e = s(.portL1, .mid0) := by tauto
    have h2' : e = s(.mid0, .portR1) ∨ e = s(.portR1, .right y₂R) ∨ e ∈ q₂R.edges ∨
        e = s(.right x₂R, .portR0) ∨ e = s(.portR0, .mid1) ∨ e = s(.mid1, .portL1) ∨
        e = s(.portL1, .left y₂L) ∨ e ∈ q₂L.edges ∨ e = s(.left x₂L, .portL0) ∨
        e = s(.portL0, .mid0) := by tauto
    rcases h1' with rfl | rfl | h1R | rfl | rfl | rfl | rfl | h1L | rfl | rfl
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).2 h2R
      · simp at h2
      · simp at h2
      · simp at h2
      · simp at h2
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).2 h2L
      · simp at h2
      · simp at h2
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).2 h2R
      · simp at h2; exact hxneR h2
      · simp at h2
      · simp at h2
      · simp at h2
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).2 h2L
      · simp at h2
      · simp at h2
    · rcases h2' with rfl | rfl | h2R | rfl | rfl | rfl | rfl | h2L | rfl | rfl
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).1 h1R
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).1 h1R
      · exact hqR_disj _ h1R h2R
      · exact (hnot_qR (Or.inr fun _ h => by cases h)).1 h1R
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).1 h1R
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).1 h1R
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).1 h1R
      · exact hqR_not_qL _ h1R h2L
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).1 h1R
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).1 h1R
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2; exact hyneR h2
      · exact (hnot_qR (Or.inr fun _ h => by cases h)).2 h2R
      · simp at h2
      · simp at h2
      · simp at h2
      · simp at h2
      · exact (hnot_qL (Or.inr fun _ h => by cases h)).2 h2L
      · simp at h2
      · simp at h2
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).2 h2R
      · simp at h2
      · simp at h2
      · simp at h2
      · simp at h2
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).2 h2L
      · simp at h2
      · simp at h2
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).2 h2R
      · simp at h2
      · simp at h2
      · simp at h2
      · simp at h2
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).2 h2L
      · simp at h2
      · simp at h2
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).2 h2R
      · simp at h2
      · simp at h2
      · simp at h2
      · simp at h2
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).2 h2L
      · simp at h2; exact hxneL h2
      · simp at h2
    · rcases h2' with rfl | rfl | h2R | rfl | rfl | rfl | rfl | h2L | rfl | rfl
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).1 h1L
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).1 h1L
      · exact hqL_not_qR _ h1L h2R
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).1 h1L
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).1 h1L
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).1 h1L
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).1 h1L
      · exact hqL_disj _ h1L h2L
      · exact (hnot_qL (Or.inr fun _ h => by cases h)).1 h1L
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).1 h1L
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2
      · exact (hnot_qR (Or.inr fun _ h => by cases h)).2 h2R
      · simp at h2
      · simp at h2
      · simp at h2
      · simp at h2; exact hyneL h2
      · exact (hnot_qL (Or.inr fun _ h => by cases h)).2 h2L
      · simp at h2
      · simp at h2
    · rcases h2' with h2 | h2 | h2R | h2 | h2 | h2 | h2 | h2L | h2 | h2
      · simp at h2
      · simp at h2
      · exact (hnot_qR (Or.inl fun _ h => by cases h)).2 h2R
      · simp at h2
      · simp at h2
      · simp at h2
      · simp at h2
      · exact (hnot_qL (Or.inl fun _ h => by cases h)).2 h2L
      · simp at h2
      · simp at h2
  · -- Completeness: `H₁.edgeSet ∪ H₂.edgeSet = (familyGraph kL kR).edgeSet`
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · rintro (h1 | h2)
        · exact H₁.edgeSet_subset_edgeSet h1
        · exact H₂.edgeSet_subset_edgeSet h2
      · intro hadj
        rw [mem_edgeSet] at hadj
        simp only [Set.mem_union, Walk.mem_edgeSet, hH1_edges, hH2_edges,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        cases u with
        | left i =>
          cases v with
          | left j =>
            have hmem : s(i, j) ∈ p₁L.edgeSet ∪ p₂L.edgeSet := by rw [hcovL]; exact hadj
            rcases hmem with h1 | h2
            · have hm : s(FVert.left i, FVert.left j) ∈ q₁L.edges :=
                (hq1L_edge _).mpr ⟨s(i, j), by simpa [Walk.mem_edgeSet] using h1, rfl⟩
              exact Or.inl (by simp [hm])
            · have hm : s(FVert.left i, FVert.left j) ∈ q₂L.edges :=
                (hq2L_edge _).mpr ⟨s(i, j), by simpa [Walk.mem_edgeSet, Walk.edges_reverse] using h2, rfl⟩
              exact Or.inr (by simp [hm])
          | portL0 =>
            have hi : i = x₁L ∨ i = x₂L := by
              have : i.val ∈ ({x₁L.val, x₂L.val} : Set ℕ) := by rw [hxL]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | portL1 =>
            have hi : i = y₁L ∨ i = y₂L := by
              have : i.val ∈ ({y₁L.val, y₂L.val} : Set ℕ) := by rw [hyL]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | _ => exact hadj.elim
        | portL0 =>
          cases v with
          | left i =>
            have hi : i = x₁L ∨ i = x₂L := by
              have : i.val ∈ ({x₁L.val, x₂L.val} : Set ℕ) := by rw [hxL]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | mid0 => simp [Sym2.eq_swap]
          | mid1 => simp [Sym2.eq_swap]
          | _ => exact hadj.elim
        | portL1 =>
          cases v with
          | left i =>
            have hi : i = y₁L ∨ i = y₂L := by
              have : i.val ∈ ({y₁L.val, y₂L.val} : Set ℕ) := by rw [hyL]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | mid0 => simp [Sym2.eq_swap]
          | mid1 => simp [Sym2.eq_swap]
          | _ => exact hadj.elim
        | mid0 =>
          cases v with
          | portL0 => simp [Sym2.eq_swap]
          | portL1 => simp [Sym2.eq_swap]
          | portR0 => simp [Sym2.eq_swap]
          | portR1 => simp [Sym2.eq_swap]
          | _ => exact hadj.elim
        | mid1 =>
          cases v with
          | portL0 => simp [Sym2.eq_swap]
          | portL1 => simp [Sym2.eq_swap]
          | portR0 => simp [Sym2.eq_swap]
          | portR1 => simp [Sym2.eq_swap]
          | _ => exact hadj.elim
        | portR0 =>
          cases v with
          | mid0 => simp [Sym2.eq_swap]
          | mid1 => simp [Sym2.eq_swap]
          | right i =>
            have hi : i = x₁R ∨ i = x₂R := by
              have : i.val ∈ ({x₁R.val, x₂R.val} : Set ℕ) := by rw [hxR]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | _ => exact hadj.elim
        | portR1 =>
          cases v with
          | mid0 => simp [Sym2.eq_swap]
          | mid1 => simp [Sym2.eq_swap]
          | right i =>
            have hi : i = y₁R ∨ i = y₂R := by
              have : i.val ∈ ({y₁R.val, y₂R.val} : Set ℕ) := by rw [hyR]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | _ => exact hadj.elim
        | right i =>
          cases v with
          | portR0 =>
            have hi : i = x₁R ∨ i = x₂R := by
              have : i.val ∈ ({x₁R.val, x₂R.val} : Set ℕ) := by rw [hxR]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | portR1 =>
            have hi : i = y₁R ∨ i = y₂R := by
              have : i.val ∈ ({y₁R.val, y₂R.val} : Set ℕ) := by rw [hyR]; simpa [familyGraph, familyAdj] using hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
              rcases this with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
            rcases hi with rfl | rfl <;> simp [Sym2.eq_swap]
          | right j =>
            have hmem : s(i, j) ∈ p₁R.edgeSet ∪ p₂R.edgeSet := by rw [hcovR]; exact hadj
            rcases hmem with h1 | h2
            · have hm : s(FVert.right i, FVert.right j) ∈ q₁R.edges :=
                (hq1R_edge _).mpr ⟨s(i, j), by simpa [Walk.mem_edgeSet] using h1, rfl⟩
              exact Or.inl (by simp [hm])
            · have hm : s(FVert.right i, FVert.right j) ∈ q₂R.edges :=
                (hq2R_edge _).mpr ⟨s(i, j), by simpa [Walk.mem_edgeSet, Walk.edges_reverse] using h2, rfl⟩
              exact Or.inr (by simp [hm])
          | _ => exact hadj.elim

/-! ## Existence of crossed and mirror matchings on `F(k_L, k_R)` -/

theorem blockGraph_connected_even (k : ℕ) (hk : 4 ≤ k) :
    (blockGraph k).Connected ∧ Even (blockGraph k).edgeFinset.card := by
  obtain ⟨x₁, x₂, y₁, y₂, p₁, p₂, hp1, hp2, _, _, hdisj, hcov⟩ := lem_paths k hk
  refine ⟨?_, ?_⟩
  · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu : u ∈ p₁.support := by
      have := hp1 u; exact List.count_pos_iff.mp (by omega)
    have hv : v ∈ p₁.support := by
      have := hp1 v; exact List.count_pos_iff.mp (by omega)
    exact ⟨(p₁.takeUntil u hu).reverse.append (p₁.takeUntil v hv)⟩
  · have hlen1 : p₁.length = k - 1 := by
      have := hp1.length_eq; simpa using this
    have hlen2 : p₂.length = k - 1 := by
      have := hp2.length_eq; simpa using this
    have htr1 : p₁.IsTrail := (Walk.IsPath.mk' (List.nodup_iff_count_le_one.mpr (fun x => (hp1 x).le))).isTrail
    have htr2 : p₂.IsTrail := (Walk.IsPath.mk' (List.nodup_iff_count_le_one.mpr (fun x => (hp2 x).le))).isTrail
    have hcard_eq : (blockGraph k).edgeFinset = p₁.edges.toFinset ∪ p₂.edges.toFinset := by
      ext e
      simp only [mem_edgeFinset, Finset.mem_union, List.mem_toFinset, ← Walk.mem_edgeSet, ← Set.mem_union, hcov]
    have hdisj_fin : Disjoint p₁.edges.toFinset p₂.edges.toFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact Set.disjoint_left.mp hdisj (by simpa [Walk.mem_edgeSet] using List.mem_toFinset.mp h1)
        (by simpa [Walk.mem_edgeSet] using List.mem_toFinset.mp h2)
    rw [hcard_eq, Finset.card_union_of_disjoint hdisj_fin,
      List.toFinset_card_of_nodup htr1.edges_nodup, List.toFinset_card_of_nodup htr2.edges_nodup,
      Walk.length_edges, Walk.length_edges, hlen1, hlen2]
    exact ⟨k - 1, rfl⟩

/-- Extract a fixed-point-free adjacent involution from a P3-decomposition of `G`. -/
theorem exists_partner_of_p3 {V : Type*} {G : SimpleGraph V}
    (M : G.lineGraph.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ f : G.edgeSet → G.edgeSet,
      (∀ e, f (f e) = e) ∧ (∀ e, G.lineGraph.Adj e (f e)) := by
  rw [Subgraph.isPerfectMatching_iff] at hM
  let f : G.edgeSet → G.edgeSet := fun e => Classical.choose (hM e)
  have hf_adj : ∀ e, M.Adj e (f e) := fun e => (Classical.choose_spec (hM e)).1
  have hf_uniq : ∀ e w, M.Adj e w → w = f e := fun e w hw => (Classical.choose_spec (hM e)).2 w hw
  refine ⟨f, ?_, fun e => M.adj_sub (hf_adj e)⟩
  intro e
  exact (hf_uniq (f e) e (M.adj_symm (hf_adj e))).symm

/-- Build a crossed (when `isMirror = false`) or mirror (when `isMirror = true`) matching of
`L(F(k_L, k_R))` from P3-decompositions of the left and right blocks. -/
theorem exists_crossed_and_mirror_forms (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR) :
    (∃ M, IsCrossedForm kL kR hkL hkR M) ∧ (∃ M, IsMirrorForm kL kR hkL hkR M) := by
  classical
  obtain ⟨hcL, heL⟩ := blockGraph_connected_even kL hkL
  obtain ⟨hcR, heR⟩ := blockGraph_connected_even kR hkR
  obtain ⟨ML, hML⟩ := lem_p3 (blockGraph kL) hcL heL
  obtain ⟨MR, hMR⟩ := lem_p3 (blockGraph kR) hcR heR
  obtain ⟨pL, hpL_inv, hpL_adj⟩ := exists_partner_of_p3 ML hML
  obtain ⟨pR, hpR_inv, hpR_adj⟩ := exists_partner_of_p3 MR hMR
  let liftL : (blockGraph kL).edgeSet → (familyGraph kL kR).edgeSet :=
    fun e => ⟨e.val.map FVert.left, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b => exact he⟩
  let liftR : (blockGraph kR).edgeSet → (familyGraph kL kR).edgeSet :=
    fun e => ⟨e.val.map FVert.right, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b => exact he⟩
  have hliftL_inj : Function.Injective liftL := by
    intro e₁ e₂ h
    exact Subtype.ext (Sym2.map.injective (fun _ _ h' => FVert.left.inj h') (congrArg Subtype.val h))
  have hliftR_inj : Function.Injective liftR := by
    intro e₁ e₂ h
    exact Subtype.ext (Sym2.map.injective (fun _ _ h' => FVert.right.inj h') (congrArg Subtype.val h))
  have hliftL_in : ∀ e, liftL e ∈ leftBlockEdges kL kR := by
    intro e v hv
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [liftL, Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
  have hliftR_in : ∀ e, liftR e ∈ rightBlockEdges kL kR := by
    intro e v hv
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [liftR, Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
  have hliftL_adj : ∀ e, (familyGraph kL kR).lineGraph.Adj (liftL e) (liftL (pL e)) := by
    intro e
    have h := hpL_adj e
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h ⊢
    obtain ⟨hne, v, hv1, hv2⟩ := h
    refine ⟨fun heq => hne (hliftL_inj heq), FVert.left v, ?_, ?_⟩
    · exact Sym2.mem_map.mpr ⟨v, hv1, rfl⟩
    · exact Sym2.mem_map.mpr ⟨v, hv2, rfl⟩
  have hliftR_adj : ∀ e, (familyGraph kL kR).lineGraph.Adj (liftR e) (liftR (pR e)) := by
    intro e
    have h := hpR_adj e
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h ⊢
    obtain ⟨hne, v, hv1, hv2⟩ := h
    refine ⟨fun heq => hne (hliftR_inj heq), FVert.right v, ?_, ?_⟩
    · exact Sym2.mem_map.mpr ⟨v, hv1, rfl⟩
    · exact Sym2.mem_map.mpr ⟨v, hv2, rfl⟩
  -- Classify every edge of `familyGraph kL kR` into left block, right block, port, or middle
  let mkPartner (isMirror : Bool) (e : (familyGraph kL kR).edgeSet) : (familyGraph kL kR).edgeSet :=
    if hL : ∃ x, liftL x = e then liftL (pL (Classical.choose hL))
    else if hR : ∃ x, liftR x = e then liftR (pR (Classical.choose hR))
    else if e = leftPortEdge0 kL kR hkL then leftPortEdge1 kL kR hkL
    else if e = leftPortEdge1 kL kR hkL then leftPortEdge0 kL kR hkL
    else if e = leftPortEdge2 kL kR hkL then leftPortEdge3 kL kR hkL
    else if e = leftPortEdge3 kL kR hkL then leftPortEdge2 kL kR hkL
    else if e = rightPortEdge0 kL kR hkR then rightPortEdge1 kL kR hkR
    else if e = rightPortEdge1 kL kR hkR then rightPortEdge0 kL kR hkR
    else if e = rightPortEdge2 kL kR hkR then rightPortEdge3 kL kR hkR
    else if e = rightPortEdge3 kL kR hkR then rightPortEdge2 kL kR hkR
    else if isMirror = false then
      if e = midEdge46 kL kR then midEdge69 kL kR
      else if e = midEdge69 kL kR then midEdge46 kL kR
      else if e = midEdge56 kL kR then midEdge68 kL kR
      else if e = midEdge68 kL kR then midEdge56 kL kR
      else if e = midEdge47 kL kR then midEdge78 kL kR
      else if e = midEdge78 kL kR then midEdge47 kL kR
      else if e = midEdge57 kL kR then midEdge79 kL kR
      else midEdge57 kL kR
    else
      if e = midEdge46 kL kR then midEdge68 kL kR
      else if e = midEdge68 kL kR then midEdge46 kL kR
      else if e = midEdge56 kL kR then midEdge69 kL kR
      else if e = midEdge69 kL kR then midEdge56 kL kR
      else if e = midEdge47 kL kR then midEdge79 kL kR
      else if e = midEdge79 kL kR then midEdge47 kL kR
      else if e = midEdge57 kL kR then midEdge78 kL kR
      else midEdge57 kL kR
  have hclass : ∀ e : (familyGraph kL kR).edgeSet,
      (∃ x, liftL x = e) ∨ (∃ x, liftR x = e) ∨
      e = leftPortEdge0 kL kR hkL ∨ e = leftPortEdge1 kL kR hkL ∨
      e = leftPortEdge2 kL kR hkL ∨ e = leftPortEdge3 kL kR hkL ∨
      e = rightPortEdge0 kL kR hkR ∨ e = rightPortEdge1 kL kR hkR ∨
      e = rightPortEdge2 kL kR hkR ∨ e = rightPortEdge3 kL kR hkR ∨
      e = midEdge46 kL kR ∨ e = midEdge47 kL kR ∨ e = midEdge56 kL kR ∨ e = midEdge57 kL kR ∨
      e = midEdge68 kL kR ∨ e = midEdge69 kL kR ∨ e = midEdge78 kL kR ∨ e = midEdge79 kL kR := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u <;> cases v <;> simp only [familyGraph] at he
      all_goals try exact he.elim
      · left; exact ⟨⟨s(_, _), he⟩, rfl⟩
      · rcases he with h0 | h1
        · right; right; left; apply Subtype.ext; simp [leftPortEdge0, Fin.ext_iff, h0]
        · right; right; right; left; apply Subtype.ext; simp [leftPortEdge1, Fin.ext_iff, h1]
      · rcases he with h2 | h3
        · right; right; right; right; left; apply Subtype.ext; simp [leftPortEdge2, Fin.ext_iff, h2]
        · right; right; right; right; right; left; apply Subtype.ext; simp [leftPortEdge3, Fin.ext_iff, h3]
      · rcases he with h0 | h1
        · right; right; left; apply Subtype.ext; simp [leftPortEdge0, Fin.ext_iff, h0]
        · right; right; right; left; apply Subtype.ext; simp [leftPortEdge1, Fin.ext_iff, h1]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · rcases he with h2 | h3
        · right; right; right; right; left; apply Subtype.ext; simp [leftPortEdge2, Fin.ext_iff, h2]
        · right; right; right; right; right; left; apply Subtype.ext; simp [leftPortEdge3, Fin.ext_iff, h3]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))))))))))))))))
      · rcases he with h0 | h1
        · right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge0, Fin.ext_iff, h0]
        · right; right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge1, Fin.ext_iff, h1]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext Sym2.eq_swap)))))))))))))))))
      · rcases he with h2 | h3
        · right; right; right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge2, Fin.ext_iff, h2]
        · right; right; right; right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge3, Fin.ext_iff, h3]
      · rcases he with h0 | h1
        · right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge0, Fin.ext_iff, h0]
        · right; right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge1, Fin.ext_iff, h1]
      · rcases he with h2 | h3
        · right; right; right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge2, Fin.ext_iff, h2]
        · right; right; right; right; right; right; right; right; right; left; apply Subtype.ext; simp [rightPortEdge3, Fin.ext_iff, h3]
      · right; left; exact ⟨⟨s(_, _), he⟩, rfl⟩
  have hnot_L_of_not_in : ∀ e : (familyGraph kL kR).edgeSet, e ∉ leftBlockEdges kL kR → ¬ ∃ x, liftL x = e := by
    intro e hne ⟨x, hx⟩; exact hne (hx ▸ hliftL_in x)
  have hnot_R_of_not_in : ∀ e : (familyGraph kL kR).edgeSet, e ∉ rightBlockEdges kL kR → ¬ ∃ x, liftR x = e := by
    intro e hne ⟨x, hx⟩; exact hne (hx ▸ hliftR_in x)
  have hmk_liftL : ∀ isMirror x, mkPartner isMirror (liftL x) = liftL (pL x) := by
    intro isMirror x
    have hL : ∃ y, liftL y = liftL x := ⟨x, rfl⟩
    simp only [mkPartner, dite_eq_left hL]
    have hch : Classical.choose hL = x := hliftL_inj (Classical.choose_spec hL)
    rw [hch]
  have hmk_liftR : ∀ isMirror x, mkPartner isMirror (liftR x) = liftR (pR x) := by
    intro isMirror x
    have hnL : ¬ ∃ y, liftL y = liftR x := by
      rintro ⟨y, hy⟩
      have h1 := hliftL_in y
      rw [hy] at h1
      rcases x with ⟨x, hx⟩
      induction x using Sym2.ind with | _ a b =>
        obtain ⟨i, hi⟩ := h1 (.right a) (Sym2.mem_mk_left _ _)
        cases hi
    have hR : ∃ y, liftR y = liftR x := ⟨x, rfl⟩
    simp only [mkPartner, dite_eq_right hnL, dite_eq_left hR]
    have hch : Classical.choose hR = x := hliftR_inj (Classical.choose_spec hR)
    rw [hch]
  have hmk_nonblock : ∀ (isMirror : Bool) (e : (familyGraph kL kR).edgeSet),
      e ∉ leftBlockEdges kL kR → e ∉ rightBlockEdges kL kR →
      mkPartner isMirror e =
        if e = leftPortEdge0 kL kR hkL then leftPortEdge1 kL kR hkL
        else if e = leftPortEdge1 kL kR hkL then leftPortEdge0 kL kR hkL
        else if e = leftPortEdge2 kL kR hkL then leftPortEdge3 kL kR hkL
        else if e = leftPortEdge3 kL kR hkL then leftPortEdge2 kL kR hkL
        else if e = rightPortEdge0 kL kR hkR then rightPortEdge1 kL kR hkR
        else if e = rightPortEdge1 kL kR hkR then rightPortEdge0 kL kR hkR
        else if e = rightPortEdge2 kL kR hkR then rightPortEdge3 kL kR hkR
        else if e = rightPortEdge3 kL kR hkR then rightPortEdge2 kL kR hkR
        else if isMirror = false then
          if e = midEdge46 kL kR then midEdge69 kL kR
          else if e = midEdge69 kL kR then midEdge46 kL kR
          else if e = midEdge56 kL kR then midEdge68 kL kR
          else if e = midEdge68 kL kR then midEdge56 kL kR
          else if e = midEdge47 kL kR then midEdge78 kL kR
          else if e = midEdge78 kL kR then midEdge47 kL kR
          else if e = midEdge57 kL kR then midEdge79 kL kR
          else midEdge57 kL kR
        else
          if e = midEdge46 kL kR then midEdge68 kL kR
          else if e = midEdge68 kL kR then midEdge46 kL kR
          else if e = midEdge56 kL kR then midEdge69 kL kR
          else if e = midEdge69 kL kR then midEdge56 kL kR
          else if e = midEdge47 kL kR then midEdge79 kL kR
          else if e = midEdge79 kL kR then midEdge47 kL kR
          else if e = midEdge57 kL kR then midEdge78 kL kR
          else midEdge57 kL kR := by
    intro isMirror e hL hR
    simp only [mkPartner, dite_eq_right (hnot_L_of_not_in e hL), dite_eq_right (hnot_R_of_not_in e hR)]
  -- Helper proving non-membership in left/right block edges for edges touching a port or middle vertex
  have hnb : ∀ (u v : FVert kL kR) (h : s(u, v) ∈ (familyGraph kL kR).edgeSet),
      (∀ i, u ≠ .left i) → (∀ j, u ≠ .right j) →
      (⟨s(u, v), h⟩ : (familyGraph kL kR).edgeSet) ∉ leftBlockEdges kL kR ∧
      (⟨s(u, v), h⟩ : (familyGraph kL kR).edgeSet) ∉ rightBlockEdges kL kR := by
    intro u v h hL hR
    exact ⟨fun hl => by obtain ⟨i, hi⟩ := hl u (Sym2.mem_mk_left u v); exact hL i hi,
           fun hr => by obtain ⟨j, hj⟩ := hr u (Sym2.mem_mk_left u v); exact hR j hj⟩
  have hnb_l0 : leftPortEdge0 kL kR hkL ∉ leftBlockEdges kL kR ∧ leftPortEdge0 kL kR hkL ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_l1 : leftPortEdge1 kL kR hkL ∉ leftBlockEdges kL kR ∧ leftPortEdge1 kL kR hkL ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_l2 : leftPortEdge2 kL kR hkL ∉ leftBlockEdges kL kR ∧ leftPortEdge2 kL kR hkL ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_l3 : leftPortEdge3 kL kR hkL ∉ leftBlockEdges kL kR ∧ leftPortEdge3 kL kR hkL ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_r0 : rightPortEdge0 kL kR hkR ∉ leftBlockEdges kL kR ∧ rightPortEdge0 kL kR hkR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_r1 : rightPortEdge1 kL kR hkR ∉ leftBlockEdges kL kR ∧ rightPortEdge1 kL kR hkR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_r2 : rightPortEdge2 kL kR hkR ∉ leftBlockEdges kL kR ∧ rightPortEdge2 kL kR hkR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_r3 : rightPortEdge3 kL kR hkR ∉ leftBlockEdges kL kR ∧ rightPortEdge3 kL kR hkR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_46 : midEdge46 kL kR ∉ leftBlockEdges kL kR ∧ midEdge46 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_47 : midEdge47 kL kR ∉ leftBlockEdges kL kR ∧ midEdge47 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_56 : midEdge56 kL kR ∉ leftBlockEdges kL kR ∧ midEdge56 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_57 : midEdge57 kL kR ∉ leftBlockEdges kL kR ∧ midEdge57 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_68 : midEdge68 kL kR ∉ leftBlockEdges kL kR ∧ midEdge68 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_69 : midEdge69 kL kR ∉ leftBlockEdges kL kR ∧ midEdge69 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_78 : midEdge78 kL kR ∉ leftBlockEdges kL kR ∧ midEdge78 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hnb_79 : midEdge79 kL kR ∉ leftBlockEdges kL kR ∧ midEdge79 kL kR ∉ rightBlockEdges kL kR :=
    hnb _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hmk_l0 : ∀ m, mkPartner m (leftPortEdge0 kL kR hkL) = leftPortEdge1 kL kR hkL := fun m => by
    rw [hmk_nonblock m _ hnb_l0.1 hnb_l0.2]; simp
  have hmk_l1 : ∀ m, mkPartner m (leftPortEdge1 kL kR hkL) = leftPortEdge0 kL kR hkL := fun m => by
    rw [hmk_nonblock m _ hnb_l1.1 hnb_l1.2]; simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1]
  have hmk_l2 : ∀ m, mkPartner m (leftPortEdge2 kL kR hkL) = leftPortEdge3 kL kR hkL := fun m => by
    rw [hmk_nonblock m _ hnb_l2.1 hnb_l2.2]; simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2]
  have hmk_l3 : ∀ m, mkPartner m (leftPortEdge3 kL kR hkL) = leftPortEdge2 kL kR hkL := fun m => by
    rw [hmk_nonblock m _ hnb_l3.1 hnb_l3.2]; simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3]
  have hmk_r0 : ∀ m, mkPartner m (rightPortEdge0 kL kR hkR) = rightPortEdge1 kL kR hkR := fun m => by
    rw [hmk_nonblock m _ hnb_r0.1 hnb_r0.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0]
  have hmk_r1 : ∀ m, mkPartner m (rightPortEdge1 kL kR hkR) = rightPortEdge0 kL kR hkR := fun m => by
    rw [hmk_nonblock m _ hnb_r1.1 hnb_r1.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1]
  have hmk_r2 : ∀ m, mkPartner m (rightPortEdge2 kL kR hkR) = rightPortEdge3 kL kR hkR := fun m => by
    rw [hmk_nonblock m _ hnb_r2.1 hnb_r2.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2]
  have hmk_r3 : ∀ m, mkPartner m (rightPortEdge3 kL kR hkR) = rightPortEdge2 kL kR hkR := fun m => by
    rw [hmk_nonblock m _ hnb_r3.1 hnb_r3.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3]
  have hmk_c46 : mkPartner false (midEdge46 kL kR) = midEdge69 kL kR := by
    rw [hmk_nonblock false _ hnb_46.1 hnb_46.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46]
  have hmk_c69 : mkPartner false (midEdge69 kL kR) = midEdge46 kL kR := by
    rw [hmk_nonblock false _ hnb_69.1 hnb_69.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge69]
  have hmk_c56 : mkPartner false (midEdge56 kL kR) = midEdge68 kL kR := by
    rw [hmk_nonblock false _ hnb_56.1 hnb_56.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge69, midEdge56]
  have hmk_c68 : mkPartner false (midEdge68 kL kR) = midEdge56 kL kR := by
    rw [hmk_nonblock false _ hnb_68.1 hnb_68.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge69, midEdge56, midEdge68]
  have hmk_c47 : mkPartner false (midEdge47 kL kR) = midEdge78 kL kR := by
    rw [hmk_nonblock false _ hnb_47.1 hnb_47.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge69, midEdge56, midEdge68, midEdge47]
  have hmk_c78 : mkPartner false (midEdge78 kL kR) = midEdge47 kL kR := by
    rw [hmk_nonblock false _ hnb_78.1 hnb_78.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge69, midEdge56, midEdge68, midEdge47, midEdge78]
  have hmk_c57 : mkPartner false (midEdge57 kL kR) = midEdge79 kL kR := by
    rw [hmk_nonblock false _ hnb_57.1 hnb_57.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge69, midEdge56, midEdge68, midEdge47, midEdge78, midEdge57]
  have hmk_c79 : mkPartner false (midEdge79 kL kR) = midEdge57 kL kR := by
    rw [hmk_nonblock false _ hnb_79.1 hnb_79.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge69, midEdge56, midEdge68, midEdge47, midEdge78, midEdge57, midEdge79]
  have hmk_m46 : mkPartner true (midEdge46 kL kR) = midEdge68 kL kR := by
    rw [hmk_nonblock true _ hnb_46.1 hnb_46.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46]
  have hmk_m68 : mkPartner true (midEdge68 kL kR) = midEdge46 kL kR := by
    rw [hmk_nonblock true _ hnb_68.1 hnb_68.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge68]
  have hmk_m56 : mkPartner true (midEdge56 kL kR) = midEdge69 kL kR := by
    rw [hmk_nonblock true _ hnb_56.1 hnb_56.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge68, midEdge56]
  have hmk_m69 : mkPartner true (midEdge69 kL kR) = midEdge56 kL kR := by
    rw [hmk_nonblock true _ hnb_69.1 hnb_69.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge68, midEdge56, midEdge69]
  have hmk_m47 : mkPartner true (midEdge47 kL kR) = midEdge79 kL kR := by
    rw [hmk_nonblock true _ hnb_47.1 hnb_47.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge68, midEdge56, midEdge69, midEdge47]
  have hmk_m79 : mkPartner true (midEdge79 kL kR) = midEdge47 kL kR := by
    rw [hmk_nonblock true _ hnb_79.1 hnb_79.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge68, midEdge56, midEdge69, midEdge47, midEdge79]
  have hmk_m57 : mkPartner true (midEdge57 kL kR) = midEdge78 kL kR := by
    rw [hmk_nonblock true _ hnb_57.1 hnb_57.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge68, midEdge56, midEdge69, midEdge47, midEdge79, midEdge57]
  have hmk_m78 : mkPartner true (midEdge78 kL kR) = midEdge57 kL kR := by
    rw [hmk_nonblock true _ hnb_78.1 hnb_78.2]
    simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3, midEdge46, midEdge68, midEdge56, midEdge69, midEdge47, midEdge79, midEdge57, midEdge78]
  -- Helper proving all 4 `hmain` properties for a non-block matched pair `(e₁, e₂)` sharing vertex `w`
  have hpair_ok : ∀ (isMirror : Bool) (e₁ e₂ : (familyGraph kL kR).edgeSet) (w : FVert kL kR),
      (e₁ ∉ leftBlockEdges kL kR ∧ e₁ ∉ rightBlockEdges kL kR) →
      (e₂ ∉ leftBlockEdges kL kR ∧ e₂ ∉ rightBlockEdges kL kR) →
      mkPartner isMirror e₁ = e₂ → mkPartner isMirror e₂ = e₁ →
      e₁ ≠ e₂ → w ∈ (e₁ : Sym2 (FVert kL kR)) → w ∈ (e₂ : Sym2 (FVert kL kR)) →
      mkPartner isMirror (mkPartner isMirror e₁) = e₁ ∧
      (familyGraph kL kR).lineGraph.Adj e₁ (mkPartner isMirror e₁) ∧
      (e₁ ∈ leftBlockEdges kL kR ↔ mkPartner isMirror e₁ ∈ leftBlockEdges kL kR) ∧
      (e₁ ∈ rightBlockEdges kL kR ↔ mkPartner isMirror e₁ ∈ rightBlockEdges kL kR) := by
    intro isMirror e₁ e₂ w hn1 hn2 h12 h21 hne hw1 hw2
    rw [h12]
    refine ⟨h21, ?_, iff_of_false hn1.1 hn2.1, iff_of_false hn1.2 hn2.2⟩
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨hne, w, hw1, hw2⟩
  have hbuild : ∀ isMirror : Bool,
      (∀ e, mkPartner isMirror (mkPartner isMirror e) = e) ∧
      (∀ e, (familyGraph kL kR).lineGraph.Adj e (mkPartner isMirror e)) ∧
      (∀ e, (e ∈ leftBlockEdges kL kR ↔ mkPartner isMirror e ∈ leftBlockEdges kL kR) ∧
            (e ∈ rightBlockEdges kL kR ↔ mkPartner isMirror e ∈ rightBlockEdges kL kR)) := by
    intro isMirror
    have hmain : ∀ e,
        mkPartner isMirror (mkPartner isMirror e) = e ∧
        (familyGraph kL kR).lineGraph.Adj e (mkPartner isMirror e) ∧
        (e ∈ leftBlockEdges kL kR ↔ mkPartner isMirror e ∈ leftBlockEdges kL kR) ∧
        (e ∈ rightBlockEdges kL kR ↔ mkPartner isMirror e ∈ rightBlockEdges kL kR) := by
      intro e
      rcases hclass e with ⟨x, rfl⟩ | ⟨x, rfl⟩ |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨by rw [hmk_liftL, hmk_liftL, hpL_inv], by rw [hmk_liftL]; exact hliftL_adj x,
          ⟨fun _ => by rw [hmk_liftL]; exact hliftL_in _, fun _ => hliftL_in _⟩,
          ⟨(fun h => by
            exfalso; rcases x with ⟨x, hx⟩; induction x using Sym2.ind with | _ a b =>
              obtain ⟨j, hj⟩ := h (.left a) (Sym2.mem_mk_left _ _); cases hj),
           (fun h => by
            exfalso; rw [hmk_liftL] at h
            rcases hy' : pL x with ⟨y, hy⟩; rw [hy'] at h
            induction y using Sym2.ind with | _ a b =>
              obtain ⟨j, hj⟩ := h (.left a) (Sym2.mem_mk_left _ _); cases hj)⟩⟩
      · refine ⟨by rw [hmk_liftR, hmk_liftR, hpR_inv], by rw [hmk_liftR]; exact hliftR_adj x,
          ⟨(fun h => by
            exfalso; rcases x with ⟨x, hx⟩; induction x using Sym2.ind with | _ a b =>
              obtain ⟨i, hi⟩ := h (.right a) (Sym2.mem_mk_left _ _); cases hi),
           (fun h => by
            exfalso; rw [hmk_liftR] at h
            rcases hy' : pR x with ⟨y, hy⟩; rw [hy'] at h
            induction y using Sym2.ind with | _ a b =>
              obtain ⟨i, hi⟩ := h (.right a) (Sym2.mem_mk_left _ _); cases hi)⟩,
          ⟨fun _ => by rw [hmk_liftR]; exact hliftR_in _, fun _ => hliftR_in _⟩⟩
      · exact hpair_ok isMirror _ _ .portL0 hnb_l0 hnb_l1 (hmk_l0 isMirror) (hmk_l1 isMirror)
          (by simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hpair_ok isMirror _ _ .portL0 hnb_l1 hnb_l0 (hmk_l1 isMirror) (hmk_l0 isMirror)
          (by simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hpair_ok isMirror _ _ .portL1 hnb_l2 hnb_l3 (hmk_l2 isMirror) (hmk_l3 isMirror)
          (by simp [Subtype.ext_iff, leftPortEdge2, leftPortEdge3]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hpair_ok isMirror _ _ .portL1 hnb_l3 hnb_l2 (hmk_l3 isMirror) (hmk_l2 isMirror)
          (by simp [Subtype.ext_iff, leftPortEdge2, leftPortEdge3]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hpair_ok isMirror _ _ .portR0 hnb_r0 hnb_r1 (hmk_r0 isMirror) (hmk_r1 isMirror)
          (by simp [Subtype.ext_iff, rightPortEdge0, rightPortEdge1]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hpair_ok isMirror _ _ .portR0 hnb_r1 hnb_r0 (hmk_r1 isMirror) (hmk_r0 isMirror)
          (by simp [Subtype.ext_iff, rightPortEdge0, rightPortEdge1]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hpair_ok isMirror _ _ .portR1 hnb_r2 hnb_r3 (hmk_r2 isMirror) (hmk_r3 isMirror)
          (by simp [Subtype.ext_iff, rightPortEdge2, rightPortEdge3]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · exact hpair_ok isMirror _ _ .portR1 hnb_r3 hnb_r2 (hmk_r3 isMirror) (hmk_r2 isMirror)
          (by simp [Subtype.ext_iff, rightPortEdge2, rightPortEdge3]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid0 hnb_46 hnb_69 hmk_c46 hmk_c69
            (by simp [Subtype.ext_iff, midEdge46, midEdge69]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        · exact hpair_ok true _ _ .mid0 hnb_46 hnb_68 hmk_m46 hmk_m68
            (by simp [Subtype.ext_iff, midEdge46, midEdge68]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid1 hnb_47 hnb_78 hmk_c47 hmk_c78
            (by simp [Subtype.ext_iff, midEdge47, midEdge78]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        · exact hpair_ok true _ _ .mid1 hnb_47 hnb_79 hmk_m47 hmk_m79
            (by simp [Subtype.ext_iff, midEdge47, midEdge79]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid0 hnb_56 hnb_68 hmk_c56 hmk_c68
            (by simp [Subtype.ext_iff, midEdge56, midEdge68]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        · exact hpair_ok true _ _ .mid0 hnb_56 hnb_69 hmk_m56 hmk_m69
            (by simp [Subtype.ext_iff, midEdge56, midEdge69]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid1 hnb_57 hnb_79 hmk_c57 hmk_c79
            (by simp [Subtype.ext_iff, midEdge57, midEdge79]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        · exact hpair_ok true _ _ .mid1 hnb_57 hnb_78 hmk_m57 hmk_m78
            (by simp [Subtype.ext_iff, midEdge57, midEdge78]) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid0 hnb_68 hnb_56 hmk_c68 hmk_c56
            (by simp [Subtype.ext_iff, midEdge68, midEdge56]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · exact hpair_ok true _ _ .mid0 hnb_68 hnb_46 hmk_m68 hmk_m46
            (by simp [Subtype.ext_iff, midEdge68, midEdge46]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid0 hnb_69 hnb_46 hmk_c69 hmk_c46
            (by simp [Subtype.ext_iff, midEdge69, midEdge46]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · exact hpair_ok true _ _ .mid0 hnb_69 hnb_56 hmk_m69 hmk_m56
            (by simp [Subtype.ext_iff, midEdge69, midEdge56]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid1 hnb_78 hnb_47 hmk_c78 hmk_c47
            (by simp [Subtype.ext_iff, midEdge78, midEdge47]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · exact hpair_ok true _ _ .mid1 hnb_78 hnb_57 hmk_m78 hmk_m57
            (by simp [Subtype.ext_iff, midEdge78, midEdge57]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      · cases isMirror
        · exact hpair_ok false _ _ .mid1 hnb_79 hnb_57 hmk_c79 hmk_c57
            (by simp [Subtype.ext_iff, midEdge79, midEdge57]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · exact hpair_ok true _ _ .mid1 hnb_79 hnb_47 hmk_m79 hmk_m47
            (by simp [Subtype.ext_iff, midEdge79, midEdge47]) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    exact ⟨fun e => (hmain e).1, fun e => (hmain e).2.1, fun e => (hmain e).2.2⟩
  obtain ⟨hc_inv, hc_adj, hc_blk⟩ := hbuild false
  obtain ⟨hm_inv, hm_adj, hm_blk⟩ := hbuild true
  let Mc := matchingOfInvolution (mkPartner false) hc_inv hc_adj
  let Mm := matchingOfInvolution (mkPartner true) hm_inv hm_adj
  refine ⟨⟨Mc, matchingOfInvolution_isPerfectMatching _ hc_inv hc_adj,
            (hmk_l0 false).symm, (hmk_l2 false).symm, (hmk_r0 false).symm, (hmk_r2 false).symm,
            hmk_c46.symm, hmk_c56.symm, hmk_c47.symm, hmk_c57.symm,
            fun e₁ e₂ h => by subst h; exact hc_blk e₁⟩,
          ⟨Mm, matchingOfInvolution_isPerfectMatching _ hm_inv hm_adj,
            (hmk_l0 true).symm, (hmk_l2 true).symm, (hmk_r0 true).symm, (hmk_r2 true).symm,
            hmk_m46.symm, hmk_m56.symm, hmk_m47.symm, hmk_m57.symm,
            fun e₁ e₂ h => by subst h; exact hm_blk e₁⟩⟩

/-- Structural half of Theorem 1 (`thm:Fn`). -/
theorem familyGraph_structure (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR) :
    Fintype.card (FVert kL kR) = kL + kR + 6 ∧
    (familyGraph kL kR).IsRegularOfDegree 4 ∧
    (familyGraph kL kR).edgeFinset.card = 2 * (kL + kR + 6) ∧
    (familyGraph kL kR).IsHamiltonian ∧
    IsEulerianGraph (familyGraph kL kR) ∧
    (familyGraph kL kR).IsEdgeConnected 4 ∧
    (∃ M, IsCrossedForm kL kR hkL hkR M) ∧
    (∃ M, IsMirrorForm kL kR hkL hkR M) := by
  obtain ⟨h₁, h₂, hh₁, hh₂, hdisj, hcov⟩ := two_hamCycles_familyGraph kL kR hkL hkR
  obtain ⟨hreg, hedge⟩ := regular_and_edges_of_two_hamCycles h₁ h₂ hh₁ hh₂ hdisj hcov
  obtain ⟨hcr, hmr⟩ := exists_crossed_and_mirror_forms kL kR hkL hkR
  have hcard := card_FVert kL kR
  refine ⟨hcard, hreg, hcard ▸ hedge, hh₁.isHamiltonian,
    isEulerian_of_two_hamCycles h₁ h₂ hh₁ hh₂ hdisj hcov,
    isEdgeConnected_four_of_two_hamCycles h₁ h₂ hh₁ hh₂ hdisj,
    hcr, hmr⟩

end LineGraphPerfectMatchings
