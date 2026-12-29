/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.F14Certs
public import LineGraphPerfectMatchings.FamilyFailure

/-!
# Exact Matching Count and Classification for `F_14` (`LineGraphPerfectMatchings.F14Exact`)

Proves `prop_f14count` (Proposition 4) 100% inside the pure Lean 4 kernel (`0 sorry`,
`0 native_decide`, `0` external axioms):
- `L(F_14)` has exactly `353,280` perfect matchings (via exact block factorization into
  `128` side matchings across 8 even port subsets and `1,680` middle matchings);
- Exactly `128` perfect matchings lie in no Hamiltonian cycle of `L(F_14)`:
  the `64` crossed-form matchings and the `64` mirror-form matchings;
- All other `353,152` perfect matchings extend to a Hamiltonian cycle of `L(F_14)` via
  verified single-stretch gluing.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph F14

/-! ## Section 1: Concrete `Fin 28` encoding of `(familyGraph 4 4).edgeSet` -/

private def f14VertCode : FVert 4 4 → Nat
  | .left i => i.val
  | .portL0 => 4
  | .portL1 => 5
  | .mid0 => 6
  | .mid1 => 7
  | .portR0 => 8
  | .portR1 => 9
  | .right i => 10 + i.val

private theorem f14VertCode_injective : Function.Injective f14VertCode := by
  intro u v h
  cases u with
  | left i =>
    cases v with
    | left j => simp only [f14VertCode] at h; exact congrArg FVert.left (Fin.ext h)
    | right j => simp only [f14VertCode] at h; omega
    | _ => simp only [f14VertCode] at h; omega
  | right i =>
    cases v with
    | right j => simp only [f14VertCode] at h; exact congrArg FVert.right (Fin.ext (by omega))
    | left j => simp only [f14VertCode] at h; omega
    | _ => simp only [f14VertCode] at h; omega
  | portL0 | portL1 | mid0 | mid1 | portR0 | portR1 =>
    cases v with
    | left i => simp only [f14VertCode] at h; have := i.isLt; omega
    | _ => simp only [f14VertCode] at h; first | rfl | omega

private def f14Ends (i : Fin 28) : FVert 4 4 × FVert 4 4 :=
  match i.val with
  | 0 => (.left ⟨0, by omega⟩, .left ⟨1, by omega⟩)
  | 1 => (.left ⟨0, by omega⟩, .left ⟨2, by omega⟩)
  | 2 => (.left ⟨0, by omega⟩, .left ⟨3, by omega⟩)
  | 3 => (.left ⟨1, by omega⟩, .left ⟨2, by omega⟩)
  | 4 => (.left ⟨1, by omega⟩, .left ⟨3, by omega⟩)
  | 5 => (.left ⟨2, by omega⟩, .left ⟨3, by omega⟩)
  | 6 => (.portL0, .left ⟨0, by omega⟩)
  | 7 => (.portL0, .left ⟨1, by omega⟩)
  | 8 => (.portL1, .left ⟨2, by omega⟩)
  | 9 => (.portL1, .left ⟨3, by omega⟩)
  | 10 => (.portL0, .mid0)
  | 11 => (.portL0, .mid1)
  | 12 => (.portL1, .mid0)
  | 13 => (.portL1, .mid1)
  | 14 => (.mid0, .portR0)
  | 15 => (.mid0, .portR1)
  | 16 => (.mid1, .portR0)
  | 17 => (.mid1, .portR1)
  | 18 => (.portR0, .right ⟨0, by omega⟩)
  | 19 => (.portR0, .right ⟨1, by omega⟩)
  | 20 => (.portR1, .right ⟨2, by omega⟩)
  | 21 => (.portR1, .right ⟨3, by omega⟩)
  | 22 => (.right ⟨0, by omega⟩, .right ⟨1, by omega⟩)
  | 23 => (.right ⟨0, by omega⟩, .right ⟨2, by omega⟩)
  | 24 => (.right ⟨0, by omega⟩, .right ⟨3, by omega⟩)
  | 25 => (.right ⟨1, by omega⟩, .right ⟨2, by omega⟩)
  | 26 => (.right ⟨1, by omega⟩, .right ⟨3, by omega⟩)
  | _ => (.right ⟨2, by omega⟩, .right ⟨3, by omega⟩)

private def f14EndsNat (i : Nat) : Nat × Nat :=
  match i with
  | 0 => (0, 1)   | 1 => (0, 2)   | 2 => (0, 3)   | 3 => (1, 2)   | 4 => (1, 3)   | 5 => (2, 3)
  | 6 => (4, 0)   | 7 => (4, 1)   | 8 => (5, 2)   | 9 => (5, 3)
  | 10 => (4, 6)  | 11 => (4, 7)  | 12 => (5, 6)  | 13 => (5, 7)
  | 14 => (6, 8)  | 15 => (6, 9)  | 16 => (7, 8)  | 17 => (7, 9)
  | 18 => (8, 10) | 19 => (8, 11) | 20 => (9, 12) | 21 => (9, 13)
  | 22 => (10, 11) | 23 => (10, 12) | 24 => (10, 13)
  | 25 => (11, 12) | 26 => (11, 13) | 27 => (12, 13)
  | _ => (99, 99)

private def f14AdjBool (a b : Nat) : Bool :=
  if a == b then false
  else
    let p1 := f14EndsNat a
    let p2 := f14EndsNat b
    p1.1 == p2.1 || p1.1 == p2.2 || p1.2 == p2.1 || p1.2 == p2.2

private theorem nat_beq_comm (x y : Nat) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; simp
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem f14AdjBool_symm (a b : Nat) : f14AdjBool a b = f14AdjBool b a := by
  unfold f14AdjBool
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    cases ha : (f14EndsNat a).1 == (f14EndsNat b).1 <;>
    cases hb : (f14EndsNat a).1 == (f14EndsNat b).2 <;>
    cases hc : (f14EndsNat a).2 == (f14EndsNat b).1 <;>
    cases hd : (f14EndsNat a).2 == (f14EndsNat b).2 <;>
    simp_all [nat_beq_comm]

private theorem f14AdjBool_irrefl (a : Nat) : f14AdjBool a a = false := by
  simp [f14AdjBool]

private theorem f14EndsNat_eq (i : Fin 28) :
    f14EndsNat i.val = (f14VertCode (f14Ends i).1, f14VertCode (f14Ends i).2) := by
  fin_cases i <;> rfl

private def f14EdgeOfFin (i : Fin 28) : (familyGraph 4 4).edgeSet :=
  ⟨s((f14Ends i).1, (f14Ends i).2), by fin_cases i <;> decide⟩

private theorem f14EdgeOfFin_injective : Function.Injective f14EdgeOfFin := by
  have hnat : ∀ i j : Fin 28,
      (f14EndsNat i.val = f14EndsNat j.val ∨
       (f14EndsNat i.val).1 = (f14EndsNat j.val).2 ∧ (f14EndsNat i.val).2 = (f14EndsNat j.val).1) →
      i = j := by decide
  intro i j hij
  have hval := congrArg Subtype.val hij
  simp only [f14EdgeOfFin, Sym2.eq_iff] at hval
  apply hnat i j
  rw [f14EndsNat_eq i, f14EndsNat_eq j]
  rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]
  · right; exact ⟨congrArg f14VertCode h1, congrArg f14VertCode h2⟩

private noncomputable def f14EdgeEquiv : Fin 28 ≃ (familyGraph 4 4).edgeSet :=
  Equiv.ofBijective f14EdgeOfFin <| (Fintype.bijective_iff_injective_and_card _).mpr <| by
    refine ⟨f14EdgeOfFin_injective, ?_⟩
    have hcard := (familyGraph_structure 4 4 (Nat.le_refl 4) (Nat.le_refl 4)).2.2.1
    rw [Fintype.card_fin]
    have h2 : Fintype.card (familyGraph 4 4).edgeSet = (familyGraph 4 4).edgeFinset.card :=
      (Set.toFinset_card (familyGraph 4 4).edgeSet).symm
    omega

private theorem f14EdgeEquiv_apply (i : Fin 28) : f14EdgeEquiv i = f14EdgeOfFin i := rfl

private theorem f14Adj_iff (a b : Fin 28) :
    (familyGraph 4 4).lineGraph.Adj (f14EdgeEquiv a) (f14EdgeEquiv b) ↔
      f14AdjBool a.val b.val = true := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  simp only [f14AdjBool, f14EdgeEquiv_apply, f14EdgeOfFin]
  constructor
  · rintro ⟨hne, ⟨v, hv1, hv2⟩⟩
    have hne_ab : a ≠ b := fun h => hne (congrArg f14EdgeOfFin h)
    have hbeq : (a.val == b.val) = false := beq_false_of_ne (fun h => hne_ab (Fin.ext h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, f14EndsNat_eq]
    simp only [Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> simp [h]
  · intro h
    by_cases hab : a = b
    · subst hab; simp at h
    · have hbeq : (a.val == b.val) = false := beq_false_of_ne (fun h' => hab (Fin.ext h'))
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, f14EndsNat_eq,
        Bool.or_eq_true, beq_iff_eq] at h
      refine ⟨fun heq => hab (f14EdgeOfFin_injective heq), ?_⟩
      rcases h with ((h1 | h2) | h3) | h4
      · exact ⟨(f14Ends a).1, Sym2.mem_mk_left _ _, (f14VertCode_injective h1) ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨(f14Ends a).1, Sym2.mem_mk_left _ _, (f14VertCode_injective h2) ▸ Sym2.mem_mk_right _ _⟩
      · exact ⟨(f14Ends a).2, Sym2.mem_mk_right _ _, (f14VertCode_injective h3) ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨(f14Ends a).2, Sym2.mem_mk_right _ _, (f14VertCode_injective h4) ▸ Sym2.mem_mk_right _ _⟩

/-! ## Section 2: Generic `enumMatchings` completeness and bijection -/

private def IsMatchInv (adj : Nat → Nat → Bool) (vs : List Nat) (σ : Nat → Nat) : Prop :=
  (∀ x, x ∈ vs → σ x ∈ vs ∧ adj x (σ x) = true ∧ σ (σ x) = x) ∧
  (∀ x, x ∉ vs → σ x = x)

private def invOfPairs : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (a, b) :: rest, x => if x == a then b else if x == b then a else invOfPairs rest x

private def flatPairs (m : List (Nat × Nat)) : List Nat :=
  m.flatMap fun p => [p.1, p.2]

private def canonMatch : List Nat → (Nat → Nat) → List (Nat × Nat)
  | [], _ => []
  | u :: rest, σ => (u, σ u) :: canonMatch (rest.erase (σ u)) σ
termination_by vs _ => vs.length
decreasing_by
  exact Nat.lt_succ_of_le List.length_erase_le

private theorem canonMatch_congr (vs : List Nat) (σ₁ σ₂ : Nat → Nat)
    (h : ∀ x ∈ vs, σ₁ x = σ₂ x) :
    canonMatch vs σ₁ = canonMatch vs σ₂ := by
  match vs with
  | [] => simp [canonMatch]
  | u :: rest =>
    unfold canonMatch
    have hu : σ₁ u = σ₂ u := h u List.mem_cons_self
    rw [hu]
    congr 1
    exact canonMatch_congr (rest.erase (σ₂ u)) σ₁ σ₂
      (fun x hx => h x (List.mem_cons_of_mem u (List.mem_of_mem_erase hx)))
termination_by vs.length
decreasing_by
  exact Nat.lt_succ_of_le List.length_erase_le

private theorem enumMatchingsAux_eq (adj : Nat → Nat → Bool) :
    ∀ (n₁ n₂ : Nat) (vs : List Nat), vs.length ≤ n₁ → vs.length ≤ n₂ →
      enumMatchingsAux adj n₁ vs = enumMatchingsAux adj n₂ vs
  | n₁, n₂, [], _, _ => by cases n₁ <;> cases n₂ <;> rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, h2 => by simp at h2
  | n₁ + 1, n₂ + 1, u :: rest, h1, h2 => by
    simp only [enumMatchingsAux]
    congr 1; funext v
    split_ifs
    · congr 1
      have hle : (rest.erase v).length ≤ rest.length := List.length_erase_le
      exact enumMatchingsAux_eq adj n₁ n₂ (rest.erase v)
        (Nat.le_trans hle (Nat.le_of_succ_le_succ h1))
        (Nat.le_trans hle (Nat.le_of_succ_le_succ h2))
    · rfl

private theorem enumMatchings_nil (adj : Nat → Nat → Bool) :
    enumMatchings adj [] = [[]] := rfl

private theorem enumMatchings_cons (adj : Nat → Nat → Bool) (u : Nat) (rest : List Nat) :
    enumMatchings adj (u :: rest) =
      rest.flatMap fun v =>
        if adj u v then
          (enumMatchings adj (rest.erase v)).map fun m => (u, v) :: m
        else [] := by
  simp only [enumMatchings, List.length_cons, enumMatchingsAux]
  congr 1; funext v
  split_ifs
  · congr 1
    exact enumMatchingsAux_eq adj rest.length (rest.erase v).length (rest.erase v)
      List.length_erase_le (Nat.le_refl _)
  · rfl

private theorem enumMatchings_nodup (adj : Nat → Nat → Bool) (vs : List Nat) (hnd : vs.Nodup) :
    (enumMatchings adj vs).Nodup := by
  match vs with
  | [] => simp [enumMatchings_nil]
  | u :: rest =>
    rw [List.nodup_cons] at hnd
    rw [enumMatchings_cons, List.nodup_flatMap]
    refine ⟨fun v _ => ?_, ?_⟩
    · split_ifs
      · exact (enumMatchings_nodup adj (rest.erase v) (hnd.2.erase v)).map
          (fun _ _ h => (List.cons.inj h).2)
      · exact List.nodup_nil
    · refine hnd.2.imp_of_mem fun {v₁ v₂} _ _ hne => ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro m hm1 hm2
      split_ifs at hm1 with hadj1
      · split_ifs at hm2 with hadj2
        · simp only [List.mem_map] at hm1 hm2
          obtain ⟨m₁, _, rfl⟩ := hm1
          obtain ⟨m₂, _, heq⟩ := hm2
          exact hne ((Prod.mk.inj (List.cons.inj heq).1).2).symm
        · cases hm2
      · cases hm1
termination_by vs.length
decreasing_by
  exact Nat.lt_succ_of_le List.length_erase_le

private theorem mem_enumMatchings_spec (adj : Nat → Nat → Bool)
    (hsym : ∀ a b, adj a b = adj b a)
    (vs : List Nat) (hnd : vs.Nodup) (m : List (Nat × Nat))
    (hm : m ∈ enumMatchings adj vs) :
    IsMatchInv adj vs (invOfPairs m) ∧
    canonMatch vs (invOfPairs m) = m ∧
    (flatPairs m).Perm vs := by
  match vs with
  | [] =>
    simp only [enumMatchings_nil, List.mem_singleton] at hm
    subst hm
    exact ⟨⟨(fun _ h => by cases h), (fun _ _ => rfl)⟩, by simp [canonMatch], List.Perm.refl []⟩
  | u :: rest =>
    rw [List.nodup_cons] at hnd
    rw [enumMatchings_cons, List.mem_flatMap] at hm
    obtain ⟨v, hv_rest, hm'⟩ := hm
    split_ifs at hm' with hadj
    · simp only [List.mem_map] at hm'
      obtain ⟨m', hm'_mem, rfl⟩ := hm'
      obtain ⟨hinv', hcan', hperm'⟩ :=
        mem_enumMatchings_spec adj hsym (rest.erase v) (hnd.2.erase v) m' hm'_mem
      have huv : u ≠ v := fun h => hnd.1 (h ▸ hv_rest)
      have hu_nmem : u ∉ rest.erase v := fun h => hnd.1 (List.mem_of_mem_erase h)
      have hv_nmem : v ∉ rest.erase v := hnd.2.not_mem_erase
      have hinv_u : invOfPairs ((u, v) :: m') u = v := by simp [invOfPairs]
      have hinv_v : invOfPairs ((u, v) :: m') v = u := by
        simp [invOfPairs, beq_false_of_ne huv.symm]
      have hinv_other : ∀ x, x ≠ u → x ≠ v → invOfPairs ((u, v) :: m') x = invOfPairs m' x := by
        intro x hxu hxv
        simp [invOfPairs, beq_false_of_ne hxu, beq_false_of_ne hxv]
      have hinv : IsMatchInv adj (u :: rest) (invOfPairs ((u, v) :: m')) := by
        constructor
        · intro x hx
          by_cases hxu : x = u
          · rw [hxu]
            exact ⟨by rw [hinv_u]; exact List.mem_cons_of_mem u hv_rest, by rw [hinv_u]; exact hadj, by rw [hinv_u, hinv_v]⟩
          · by_cases hxv : x = v
            · rw [hxv]
              exact ⟨by rw [hinv_v]; exact List.mem_cons_self, by rw [hinv_v, hsym]; exact hadj, by rw [hinv_v, hinv_u]⟩
            · have hx_er : x ∈ rest.erase v := by
                rcases List.mem_cons.mp hx with rfl | hxr
                · exact (hxu rfl).elim
                · exact (List.mem_erase_of_ne hxv).mpr hxr
              obtain ⟨h1, h2, h3⟩ := hinv'.1 x hx_er
              have hsu : invOfPairs m' x ≠ u := fun h => hu_nmem (h ▸ h1)
              have hsv : invOfPairs m' x ≠ v := fun h => hv_nmem (h ▸ h1)
              rw [hinv_other x hxu hxv]
              refine ⟨List.mem_cons_of_mem u (List.mem_of_mem_erase h1), h2, ?_⟩
              rw [hinv_other _ hsu hsv, h3]
        · intro x hx
          have hxu : x ≠ u := fun h => hx (h ▸ List.mem_cons_self)
          have hxv : x ≠ v := fun h => hx (h ▸ List.mem_cons_of_mem u hv_rest)
          have hx_er : x ∉ rest.erase v := fun h => hx (List.mem_cons_of_mem u (List.mem_of_mem_erase h))
          rw [hinv_other x hxu hxv, hinv'.2 x hx_er]
      have hcan : canonMatch (u :: rest) (invOfPairs ((u, v) :: m')) = (u, v) :: m' := by
        unfold canonMatch
        rw [hinv_u]
        congr 1
        rw [canonMatch_congr (rest.erase v) (invOfPairs ((u, v) :: m')) (invOfPairs m')
          (fun x hx => hinv_other x (fun h => hu_nmem (h ▸ hx)) (fun h => hv_nmem (h ▸ hx)))]
        exact hcan'
      have hperm : (flatPairs ((u, v) :: m')).Perm (u :: rest) := by
        show (u :: v :: flatPairs m').Perm (u :: rest)
        exact (hperm'.cons v).cons u |>.trans ((List.perm_cons_erase hv_rest).symm.cons u)
      exact ⟨hinv, hcan, hperm⟩
    · cases hm'
termination_by vs.length
decreasing_by
  exact Nat.lt_succ_of_le List.length_erase_le

private theorem canonMatch_mem_enumMatchings (adj : Nat → Nat → Bool)
    (hirr : ∀ a, adj a a = false)
    (vs : List Nat) (hnd : vs.Nodup) (σ : Nat → Nat) (hσ : IsMatchInv adj vs σ) :
    canonMatch vs σ ∈ enumMatchings adj vs ∧ invOfPairs (canonMatch vs σ) = σ := by
  match vs with
  | [] =>
    refine ⟨by simp [canonMatch, enumMatchings_nil], ?_⟩
    funext x
    simp only [canonMatch, invOfPairs]
    exact (hσ.2 x (by simp)).symm
  | u :: rest =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hmem_su, hadj_su, hinv_su⟩ := hσ.1 u List.mem_cons_self
    have hsu_ne : σ u ≠ u := by
      intro h; rw [h, hirr] at hadj_su; cases hadj_su
    have hv_rest : σ u ∈ rest := by
      rcases List.mem_cons.mp hmem_su with h | h
      · exact (hsu_ne h).elim
      · exact h
    let v := σ u
    let σ' : Nat → Nat := fun x => if x = u ∨ x = v then x else σ x
    have hσ' : IsMatchInv adj (rest.erase v) σ' := by
      constructor
      · intro x hx
        have hxu : x ≠ u := fun h => hnd.1 (h ▸ List.mem_of_mem_erase hx)
        have hxv : x ≠ v := fun h => hnd.2.not_mem_erase (h ▸ hx)
        have hσx : σ' x = σ x := by simp [σ', hxu, hxv]
        obtain ⟨h1, h2, h3⟩ := hσ.1 x (List.mem_cons_of_mem u (List.mem_of_mem_erase hx))
        have hsxu : σ x ≠ u := by
          intro h; have := congrArg σ h; rw [h3] at this; exact hxv this
        have hsxv : σ x ≠ v := by
          intro h; have := congrArg σ h; rw [h3, hinv_su] at this; exact hxu this
        have h1_er : σ x ∈ rest.erase v := by
          rcases List.mem_cons.mp h1 with h | h
          · exact (hsxu h).elim
          · exact (List.mem_erase_of_ne hsxv).mpr h
        rw [hσx]
        exact ⟨h1_er, h2, by simp [σ', hsxu, hsxv, h3]⟩
      · intro x hx
        by_cases huv : x = u ∨ x = v
        · simp [σ', huv]
        · push Not at huv
          have hx_not : x ∉ u :: rest := by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hxr
            · exact huv.1 rfl
            · exact hx ((List.mem_erase_of_ne huv.2).mpr hxr)
          simp [σ', huv.1, huv.2, hσ.2 x hx_not]
    obtain ⟨hmem', hinv'⟩ :=
      canonMatch_mem_enumMatchings adj hirr (rest.erase v) (hnd.2.erase v) σ' hσ'
    have hcongr : canonMatch (rest.erase v) σ = canonMatch (rest.erase v) σ' :=
      canonMatch_congr (rest.erase v) σ σ' fun x hx => by
        have hxu : x ≠ u := fun h => hnd.1 (h ▸ List.mem_of_mem_erase hx)
        have hxv : x ≠ v := fun h => hnd.2.not_mem_erase (h ▸ hx)
        simp [σ', hxu, hxv]
    constructor
    · unfold canonMatch
      rw [enumMatchings_cons, hcongr, List.mem_flatMap]
      refine ⟨v, hv_rest, ?_⟩
      simp only [v, hadj_su, ↓reduceIte, List.mem_map]
      exact ⟨canonMatch (rest.erase v) σ', hmem', rfl⟩
    · funext x
      unfold canonMatch
      rw [hcongr]
      dsimp only [invOfPairs]
      by_cases hxu : x = u
      · subst hxu; simp
      · by_cases hxv : x = v
        · subst hxv; simp [v, beq_false_of_ne hsu_ne, hinv_su]
        · simp only [v, beq_false_of_ne hxu, beq_false_of_ne hxv, Bool.false_eq_true, ↓reduceIte]
          rw [hinv']
          simp [σ', hxu, hxv]
termination_by vs.length
decreasing_by
  exact Nat.lt_succ_of_le List.length_erase_le

private def matchInvEquivEnum (adj : Nat → Nat → Bool)
    (hsym : ∀ a b, adj a b = adj b a) (hirr : ∀ a, adj a a = false)
    (vs : List Nat) (hnd : vs.Nodup) :
    { σ : Nat → Nat // IsMatchInv adj vs σ } ≃ { m // m ∈ enumMatchings adj vs } where
  toFun s := ⟨canonMatch vs s.1, (canonMatch_mem_enumMatchings adj hirr vs hnd s.1 s.2).1⟩
  invFun m := ⟨invOfPairs m.1, (mem_enumMatchings_spec adj hsym vs hnd m.1 m.2).1⟩
  left_inv s := Subtype.ext (canonMatch_mem_enumMatchings adj hirr vs hnd s.1 s.2).2
  right_inv m := Subtype.ext (mem_enumMatchings_spec adj hsym vs hnd m.1 m.2).2.1

private theorem card_subtype_mem_nodup {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup) :
    Nat.card { x // x ∈ L } = L.length := by
  have h1 : Fintype.card { x // x ∈ L } = L.toFinset.card := by
    calc Fintype.card { x // x ∈ L }
        = Fintype.card { x // x ∈ L.toFinset } := Fintype.card_congr
            { toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
              invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
      _ = L.toFinset.card := Fintype.card_coe L.toFinset
  rw [Nat.card_eq_fintype_card, h1, List.toFinset_card_of_nodup hnd]

/-! ## Section 3: Bijection between perfect matchings of `L(F_14)` and involutions
pairing adjacent indices in `List.range 28` under `f14AdjBool` and fixing all other naturals -/

private noncomputable def pmEquivF14Inv :
    { M : (familyGraph 4 4).lineGraph.Subgraph // M.IsPerfectMatching } ≃
      { σ : Nat → Nat // IsMatchInv f14AdjBool (List.range 28) σ } where
  toFun M :=
    let hMu := Subgraph.isPerfectMatching_iff.mp M.2
    let σ : Nat → Nat := fun x =>
      if hx : x < 28 then
        (f14EdgeEquiv.symm (Classical.choose (hMu (f14EdgeEquiv ⟨x, hx⟩)))).val
      else x
    ⟨σ, by
      constructor
      · intro x hx
        have hxlt : x < 28 := List.mem_range.mp hx
        have hspec := Classical.choose_spec (hMu (f14EdgeEquiv ⟨x, hxlt⟩))
        let y := f14EdgeEquiv.symm (Classical.choose (hMu (f14EdgeEquiv ⟨x, hxlt⟩)))
        have hσx : σ x = y.val := by simp [σ, hxlt, y]
        have hylt : y.val < 28 := y.isLt
        have hadj : (familyGraph 4 4).lineGraph.Adj (f14EdgeEquiv ⟨x, hxlt⟩) (f14EdgeEquiv y) := by
          have := M.1.adj_sub hspec.1
          simpa [y] using this
        have hσy : σ y.val = x := by
          simp only [σ, hylt, ↓reduceDIte]
          have hchoose : Classical.choose (hMu (f14EdgeEquiv y)) = f14EdgeEquiv ⟨x, hxlt⟩ := by
            have hsym_adj : M.1.Adj (f14EdgeEquiv y) (f14EdgeEquiv ⟨x, hxlt⟩) := by
              have := M.1.adj_symm hspec.1
              simpa [y] using this
            exact ((Classical.choose_spec (hMu (f14EdgeEquiv y))).2 _ hsym_adj).symm
          rw [hchoose, Equiv.symm_apply_apply]
        exact ⟨List.mem_range.mpr (by rw [hσx]; exact hylt),
          by rw [hσx]; exact (f14Adj_iff ⟨x, hxlt⟩ y).mp hadj,
          by rw [hσx, hσy]⟩
      · intro x hx
        have hxge : ¬(x < 28) := fun h => hx (List.mem_range.mpr h)
        simp [σ, hxge]⟩
  invFun s :=
    let f : (familyGraph 4 4).edgeSet → (familyGraph 4 4).edgeSet := fun e =>
      let i := f14EdgeEquiv.symm e
      have hlt : s.1 i.val < 28 := List.mem_range.mp (s.2.1 i.val (List.mem_range.mpr i.isLt)).1
      f14EdgeEquiv ⟨s.1 i.val, hlt⟩
    have hf_inv : ∀ e, f (f e) = e := by
      intro e
      dsimp only [f]
      rw [Equiv.symm_apply_apply]
      dsimp only
      have heq := (s.2.1 (f14EdgeEquiv.symm e).val (List.mem_range.mpr (f14EdgeEquiv.symm e).isLt)).2.2
      calc f14EdgeEquiv ⟨s.1 (s.1 (f14EdgeEquiv.symm e).val), _⟩
          = f14EdgeEquiv (f14EdgeEquiv.symm e) := congrArg f14EdgeEquiv (Fin.ext heq)
        _ = e := Equiv.apply_symm_apply _ _
    have hf_adj : ∀ e, (familyGraph 4 4).lineGraph.Adj e (f e) := by
      intro e
      let i := f14EdgeEquiv.symm e
      have h1 := s.2.1 i.val (List.mem_range.mpr i.isLt)
      have hlt : s.1 i.val < 28 := List.mem_range.mp h1.1
      have hadj := (f14Adj_iff i ⟨s.1 i.val, hlt⟩).mpr h1.2.1
      simpa [f, i] using hadj
    ⟨matchingOfInvolution f hf_inv hf_adj,
     matchingOfInvolution_isPerfectMatching f hf_inv hf_adj⟩
  left_inv M := by
    have hMu := Subgraph.isPerfectMatching_iff.mp M.2
    apply Subtype.ext
    ext e₁ e₂
    · simp only [matchingOfInvolution, Set.mem_univ, true_iff]
      exact M.2.2 e₁
    · dsimp only [matchingOfInvolution]
      let i := f14EdgeEquiv.symm e₁
      have he₁ : f14EdgeEquiv i = e₁ := Equiv.apply_symm_apply _ _
      have hi : i.val < 28 := i.isLt
      change (e₂ = f14EdgeEquiv ⟨if hx : i.val < 28 then
          (f14EdgeEquiv.symm (Classical.choose (hMu (f14EdgeEquiv ⟨i.val, hx⟩)))).val else i.val, _⟩) ↔
        M.1.Adj e₁ e₂
      have heq_rhs : ∀ hlt, f14EdgeEquiv ⟨if hx : i.val < 28 then
          (f14EdgeEquiv.symm (Classical.choose (hMu (f14EdgeEquiv ⟨i.val, hx⟩)))).val else i.val, hlt⟩ =
          Classical.choose (hMu e₁) := by
        intro hlt
        have h1 : (⟨if hx : i.val < 28 then
            (f14EdgeEquiv.symm (Classical.choose (hMu (f14EdgeEquiv ⟨i.val, hx⟩)))).val else i.val, hlt⟩ : Fin 28) =
            f14EdgeEquiv.symm (Classical.choose (hMu e₁)) := by
          apply Fin.ext; dsimp only; simp only [hi, ↓reduceDIte]
          rw [show (⟨i.val, hi⟩ : Fin 28) = i from Fin.eta i hi, he₁]
        rw [h1, Equiv.apply_symm_apply]
      rw [heq_rhs]
      constructor
      · rintro rfl; exact (Classical.choose_spec (hMu e₁)).1
      · intro h; exact (Classical.choose_spec (hMu e₁)).2 e₂ h
  right_inv s := by
    apply Subtype.ext
    funext x
    by_cases hx : x < 28
    · simp only [hx, ↓reduceDIte]
      let e := f14EdgeEquiv ⟨x, hx⟩
      have hchoose : ∀ (partner : (familyGraph 4 4).edgeSet → (familyGraph 4 4).edgeSet)
          (hinv : ∀ w, partner (partner w) = w)
          (hadj : ∀ w, (familyGraph 4 4).lineGraph.Adj w (partner w)),
          Classical.choose ((Subgraph.isPerfectMatching_iff.mp
            (matchingOfInvolution_isPerfectMatching partner hinv hadj)) e) = partner e := by
        intro partner hinv hadj
        have hadj_e : (matchingOfInvolution partner hinv hadj).Adj e (partner e) := rfl
        exact ((Classical.choose_spec ((Subgraph.isPerfectMatching_iff.mp
          (matchingOfInvolution_isPerfectMatching partner hinv hadj)) e)).2 (partner e) hadj_e).symm
      rw [hchoose]
      simp only [e, Equiv.symm_apply_apply]
    · simp only [hx, ↓reduceDIte]
      exact (s.2.2 x (fun h => hx (List.mem_range.mp h))).symm

/-! ## Section 4: Exact block-factorization bijection -/

private def sideToF14L (e : Nat) : Nat := e
private def sideToF14R (e : Nat) : Nat := if e < 6 then e + 22 else e + 12
private def midToF14 (e : Nat) : Nat := if e < 4 then e + 6 else if e < 8 then e + 14 else e + 2

private def f14ToSideL (e : Nat) : Nat := e
private def f14ToSideR (e : Nat) : Nat := if 22 ≤ e then e - 22 else e - 12
private def f14ToMid (e : Nat) : Nat := if e < 10 then e - 6 else if e < 18 then e - 2 else e - 14

private theorem sideAdj_symm (a b : Nat) : sideAdj a b = sideAdj b a := by
  unfold sideAdj
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    cases ha : (sideEnds a).1 == (sideEnds b).1 <;>
    cases hb : (sideEnds a).1 == (sideEnds b).2 <;>
    cases hc : (sideEnds a).2 == (sideEnds b).1 <;>
    cases hd : (sideEnds a).2 == (sideEnds b).2 <;>
    simp_all [nat_beq_comm]

private theorem sideAdj_irrefl (a : Nat) : sideAdj a a = false := by simp [sideAdj]

private theorem midAdj_symm (a b : Nat) : midAdj a b = midAdj b a := by
  unfold midAdj
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    cases ha : (midEnds a).1 == (midEnds b).1 <;>
    cases hb : (midEnds a).1 == (midEnds b).2 <;>
    cases hc : (midEnds a).2 == (midEnds b).1 <;>
    cases hd : (midEnds a).2 == (midEnds b).2 <;>
    simp_all [nat_beq_comm]

private theorem midAdj_irrefl (a : Nat) : midAdj a a = false := by simp [midAdj]

private theorem sideVerts_nodup (s : Nat) (hs : s ∈ evenSubsets4) : (sideVerts s).Nodup := by
  have h : evenSubsets4.all (fun a => decide (sideVerts a).Nodup) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

private theorem midVerts_nodup (sL sR : Nat) (hL : sL ∈ evenSubsets4) (hR : sR ∈ evenSubsets4) :
    (midVerts sL sR).Nodup := by
  have h : evenSubsets4.all (fun a => evenSubsets4.all fun b => decide (midVerts a b).Nodup) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h sL hL) sR hR)

private theorem evenSubsets4_nodup : evenSubsets4.Nodup := by decide

-- Finite adjacency preservation facts (discharged cleanly in kernel by `decide`)
private theorem sideAdj_to_f14L :
    ∀ a : Fin 10, ∀ b : Fin 10, sideAdj a.val b.val = true →
      f14AdjBool (sideToF14L a.val) (sideToF14L b.val) = true := by decide

private theorem sideAdj_to_f14R :
    ∀ a : Fin 10, ∀ b : Fin 10, sideAdj a.val b.val = true →
      f14AdjBool (sideToF14R a.val) (sideToF14R b.val) = true := by decide

private theorem midAdj_to_f14 :
    ∀ a : Fin 16, ∀ b : Fin 16, midAdj a.val b.val = true →
      f14AdjBool (midToF14 a.val) (midToF14 b.val) = true := by decide

private theorem f14Adj_left_block_only :
    ∀ a : Fin 6, ∀ b : Fin 28, f14AdjBool a.val b.val = true →
      b.val < 6 ∨ (6 ≤ b.val ∧ b.val < 10) := by decide

private theorem f14Adj_right_block_only :
    ∀ a : Fin 28, ∀ b : Fin 28, 22 ≤ a.val → f14AdjBool a.val b.val = true →
      22 ≤ b.val ∨ (18 ≤ b.val ∧ b.val < 22) := by decide

private theorem f14Adj_mid_only :
    ∀ a : Fin 28, ∀ b : Fin 28, 10 ≤ a.val → a.val < 18 → f14AdjBool a.val b.val = true →
      6 ≤ b.val ∧ b.val < 22 := by decide

private theorem f14Adj_to_sideL :
    ∀ a : Fin 10, ∀ b : Fin 10, (a.val < 6 ∨ b.val < 6) →
      f14AdjBool a.val b.val = true → sideAdj a.val b.val = true := by decide

private theorem f14Adj_to_sideR :
    ∀ a : Fin 28, ∀ b : Fin 28, 18 ≤ a.val → 18 ≤ b.val → (22 ≤ a.val ∨ 22 ≤ b.val) →
      f14AdjBool a.val b.val = true → sideAdj (f14ToSideR a.val) (f14ToSideR b.val) = true := by decide

private theorem f14Adj_to_mid :
    ∀ a : Fin 28, ∀ b : Fin 28, 6 ≤ a.val → a.val < 22 → 6 ≤ b.val → b.val < 22 →
      f14AdjBool a.val b.val = true → midAdj (f14ToMid a.val) (f14ToMid b.val) = true := by decide

private theorem partition_f14_check :
    evenSubsets4.all (fun sL => evenSubsets4.all fun sR =>
      let L := (sideVerts sL).map sideToF14L ++ (midVerts sL sR).map midToF14 ++
        (sideVerts sR).map sideToF14R
      L.length == 28 && (List.range 28).all (fun x => L.contains x)) = true := by decide

private theorem partition_f14_perm (sL sR : Nat) (hL : sL ∈ evenSubsets4) (hR : sR ∈ evenSubsets4) :
    ((sideVerts sL).map sideToF14L ++ (midVerts sL sR).map midToF14 ++
      (sideVerts sR).map sideToF14R).Perm (List.range 28) := by
  let L := (sideVerts sL).map sideToF14L ++ (midVerts sL sR).map midToF14 ++
    (sideVerts sR).map sideToF14R
  have hchk := partition_f14_check
  rw [List.all_eq_true] at hchk
  have h1 := hchk sL hL
  rw [List.all_eq_true] at h1
  have h2 := h1 sR hR
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2
  have hlen : L.length = (List.range 28).length := by rw [List.length_range]; exact h2.1
  have hlen28 : L.length = 28 := h2.1
  have hsub : List.range 28 ⊆ L := fun x hx => h2.2 x hx
  have hnd_r : (List.range 28).Nodup := List.nodup_range
  -- Any list `L` of length 28 containing all elements of `List.range 28` is a permutation of it!
  have hnd_L : L.Nodup := by
    have hle1 : (List.range 28).toFinset.card ≤ L.toFinset.card :=
      Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
    have hle2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    rw [List.toFinset_card_of_nodup hnd_r, List.length_range] at hle1
    have hded_len : L.dedup.length = L.length := by
      have hcard_ded : L.dedup.length = L.toFinset.card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup L), List.toFinset_dedup]
      omega
    have hded_eq : L.dedup = L := L.dedup_sublist.eq_of_length hded_len
    exact hded_eq ▸ List.nodup_dedup L
  refine (List.perm_ext_iff_of_nodup hnd_L hnd_r).mpr fun x => ⟨fun hx => ?_, fun hx => hsub hx⟩
  by_contra hnot
  have hlt : (List.range 28).toFinset.card < L.toFinset.card :=
    Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
      ⟨fun y hy => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hy)),
       fun heq => hnot (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hx))⟩
  rw [List.toFinset_card_of_nodup hnd_r, List.toFinset_card_of_nodup hnd_L] at hlt
  omega

-- Helper: any finite set admitting a fixed-point-free involution has even cardinality
private theorem even_card_of_fpf_inv {α : Type*} [DecidableEq α] (S : Finset α) (σ : α → α)
    (hmem : ∀ x ∈ S, σ x ∈ S) (hne : ∀ x ∈ S, σ x ≠ x) (hinv : ∀ x ∈ S, σ (σ x) = x) :
    Even S.card := by
  suffices h : ∀ n, S.card ≤ n → Even S.card from h S.card (Nat.le_refl _)
  intro n
  induction n generalizing S with
  | zero =>
    intro hle; have : S.card = 0 := by omega
    rw [this]; exact ⟨0, rfl⟩
  | succ n ih =>
    intro hle
    by_cases hempty : S = ∅
    · rw [hempty, Finset.card_empty]; exact ⟨0, rfl⟩
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let v := σ u
      have hv : v ∈ S := hmem u hu
      have huv : u ≠ v := (hne u hu).symm
      let S' := (S.erase u).erase v
      have hcard : S.card = S'.card + 2 := by
        have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        have h1 := Finset.card_erase_add_one hv'
        have h2 := Finset.card_erase_add_one hu
        dsimp only [S']
        omega
      have hS'_even : Even S'.card := by
        apply ih S'
        · intro x hx
          have hx1 : x ≠ v := (Finset.mem_erase.mp hx).1
          have hx2 : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
          · intro h; apply hx2; calc x = σ (σ x) := (hinv x hxS).symm
              _ = σ v := by rw [h]
              _ = u := hinv u hu
          · intro h; apply hx1; calc x = σ (σ x) := (hinv x hxS).symm
              _ = σ u := by rw [h]
        · intro x hx; exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        · intro x hx; exact hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        · omega
      obtain ⟨k, hk⟩ := hS'_even
      exact ⟨k + 1, by omega⟩

private def maskL (σ : Nat → Nat) : Nat :=
  (if σ 6 < 6 then 1 else 0) + (if σ 7 < 6 then 2 else 0) +
  (if σ 8 < 6 then 4 else 0) + (if σ 9 < 6 then 8 else 0)

private def maskR (σ : Nat → Nat) : Nat :=
  (if 22 ≤ σ 18 then 1 else 0) + (if 22 ≤ σ 19 then 2 else 0) +
  (if 22 ≤ σ 20 then 4 else 0) + (if 22 ≤ σ 21 then 8 else 0)

private theorem mask_bit_iff (b0 b1 b2 b3 : Bool) (i : Fin 4) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
             (if b2 then 4 else 0) + (if b3 then 8 else 0)
    (((m >>> i.val) &&& 1) == 1) =
      match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases i <;> rfl

private theorem even_sideVerts_iff_mem (s : Fin 16) :
    (sideVerts s.val).length % 2 = 0 ↔ s.val ∈ evenSubsets4 := by
  fin_cases s <;> decide

private theorem maskL_mem_evenSubsets4 (σ : Nat → Nat)
    (hσ : IsMatchInv f14AdjBool (List.range 28) σ) :
    maskL σ ∈ evenSubsets4 := by
  have hlt16 : maskL σ < 16 := by unfold maskL; split_ifs <;> omega
  have hbit : ∀ i : Fin 4, (((maskL σ >>> i.val) &&& 1) == 1) = decide (σ (6 + i.val) < 6) := by
    intro i
    have h := mask_bit_iff (decide (σ 6 < 6)) (decide (σ 7 < 6)) (decide (σ 8 < 6)) (decide (σ 9 < 6)) i
    have hm : maskL σ = (if decide (σ 6 < 6) then 1 else 0) + (if decide (σ 7 < 6) then 2 else 0) +
        (if decide (σ 8 < 6) then 4 else 0) + (if decide (σ 9 < 6) then 8 else 0) := by
      unfold maskL; simp
    rw [hm]; fin_cases i <;> simpa using h
  have hmem_sv : ∀ x, x ∈ sideVerts (maskL σ) ↔ x < 6 ∨ (6 ≤ x ∧ x < 10 ∧ σ x < 6) := by
    intro x
    simp only [sideVerts, List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro (⟨i, ⟨hi, hbi⟩, rfl⟩ | hx)
      · have hilt : i < 4 := by simp at hi; omega
        have hb := hbit ⟨i, hilt⟩
        rw [hbi] at hb
        have hlt6 : σ (6 + i) < 6 := by simpa using hb.symm
        right; refine ⟨by omega, by omega, by simpa [Nat.add_comm] using hlt6⟩
      · left; simp at hx; omega
    · rintro (hx6 | ⟨h6, h10, hσx⟩)
      · right; simp; omega
      · left
        refine ⟨x - 6, ⟨by simp; omega, ?_⟩, by omega⟩
        have hb := hbit ⟨x - 6, by omega⟩
        have heq : 6 + (x - 6) = x := by omega
        rw [heq] at hb
        rw [hb, decide_eq_true_eq]
        exact hσx
  let S := (sideVerts (maskL σ)).toFinset
  have hev : Even S.card := by
    apply even_card_of_fpf_inv S σ
    · intro x hx
      rw [List.mem_toFinset, hmem_sv] at hx ⊢
      have hx28 : x ∈ List.range 28 := List.mem_range.mpr (by omega)
      obtain ⟨h1, h2, h3⟩ := hσ.1 x hx28
      have hσlt : σ x < 28 := List.mem_range.mp h1
      rcases hx with hx6 | ⟨h6, h10, hσ6⟩
      · have hcase := f14Adj_left_block_only ⟨x, hx6⟩ ⟨σ x, hσlt⟩ h2
        rcases hcase with hlt6 | ⟨h6', h10'⟩
        · exact Or.inl hlt6
        · exact Or.inr ⟨h6', h10', by rw [h3]; exact hx6⟩
      · exact Or.inl hσ6
    · intro x hx heq
      rw [List.mem_toFinset, hmem_sv] at hx
      have h2 := (hσ.1 x (List.mem_range.mpr (by omega))).2.1
      rw [heq, f14AdjBool_irrefl] at h2; cases h2
    · intro x hx
      rw [List.mem_toFinset, hmem_sv] at hx
      exact (hσ.1 x (List.mem_range.mpr (by omega))).2.2
  have hnd : (sideVerts (maskL σ)).Nodup := by
    have : ∀ s : Fin 16, (sideVerts s.val).Nodup := by decide
    exact this ⟨maskL σ, hlt16⟩
  rw [List.toFinset_card_of_nodup hnd] at hev
  obtain ⟨k, hk⟩ := hev
  exact (even_sideVerts_iff_mem ⟨maskL σ, hlt16⟩).mp (by dsimp only; omega)

private theorem maskR_mem_evenSubsets4 (σ : Nat → Nat)
    (hσ : IsMatchInv f14AdjBool (List.range 28) σ) :
    maskR σ ∈ evenSubsets4 := by
  have hlt16 : maskR σ < 16 := by unfold maskR; split_ifs <;> omega
  have hbit : ∀ i : Fin 4, (((maskR σ >>> i.val) &&& 1) == 1) = decide (22 ≤ σ (18 + i.val)) := by
    intro i
    have h := mask_bit_iff (decide (22 ≤ σ 18)) (decide (22 ≤ σ 19)) (decide (22 ≤ σ 20)) (decide (22 ≤ σ 21)) i
    have hm : maskR σ = (if decide (22 ≤ σ 18) then 1 else 0) + (if decide (22 ≤ σ 19) then 2 else 0) +
        (if decide (22 ≤ σ 20) then 4 else 0) + (if decide (22 ≤ σ 21) then 8 else 0) := by
      unfold maskR; simp
    rw [hm]; fin_cases i <;> simpa using h
  have hmem_sv : ∀ x, x ∈ (sideVerts (maskR σ)).map sideToF14R ↔
      (22 ≤ x ∧ x < 28) ∨ (18 ≤ x ∧ x < 22 ∧ 22 ≤ σ x) := by
    intro x
    simp only [List.mem_map, sideVerts, List.mem_append, List.mem_filter]
    constructor
    · rintro ⟨e, (⟨i, ⟨hi, hbi⟩, rfl⟩ | he6), rfl⟩
      · have hilt : i < 4 := by simp at hi; omega
        have hb := hbit ⟨i, hilt⟩
        rw [hbi] at hb
        have h22 : 22 ≤ σ (18 + i) := by simpa using hb.symm
        right; simp only [sideToF14R, show ¬(i + 6 < 6) by omega, ↓reduceIte]
        exact ⟨by omega, by omega, by simpa [show i + 6 + 12 = 18 + i by omega] using h22⟩
      · have hlt6 : e < 6 := by simp at he6; omega
        left; simp only [sideToF14R, hlt6, ↓reduceIte]; omega
    · rintro (⟨h22, h28⟩ | ⟨h18, h22, hσ22⟩)
      · refine ⟨x - 22, Or.inr (by simp; omega), ?_⟩
        simp only [sideToF14R, show x - 22 < 6 by omega, ↓reduceIte]; omega
      · refine ⟨x - 12, Or.inl ⟨x - 18, ⟨by simp; omega, ?_⟩, by omega⟩, ?_⟩
        · have hb := hbit ⟨x - 18, by omega⟩
          have heq : 18 + (x - 18) = x := by omega
          rw [heq] at hb
          rw [hb, decide_eq_true_eq]
          exact hσ22
        · simp only [sideToF14R, show ¬(x - 12 < 6) by omega, ↓reduceIte]; omega
  let S := ((sideVerts (maskR σ)).map sideToF14R).toFinset
  have hev : Even S.card := by
    apply even_card_of_fpf_inv S σ
    · intro x hx
      rw [List.mem_toFinset, hmem_sv] at hx ⊢
      have hx28 : x ∈ List.range 28 := List.mem_range.mpr (by omega)
      obtain ⟨h1, h2, h3⟩ := hσ.1 x hx28
      have hσlt : σ x < 28 := List.mem_range.mp h1
      rcases hx with ⟨h22, h28⟩ | ⟨h18, h22, hσ22⟩
      · have hcase := f14Adj_right_block_only ⟨x, by omega⟩ ⟨σ x, hσlt⟩ h22 h2
        rcases hcase with h22' | ⟨h18', h22'⟩
        · exact Or.inl ⟨h22', hσlt⟩
        · exact Or.inr ⟨h18', h22', by rw [h3]; exact h22⟩
      · exact Or.inl ⟨hσ22, hσlt⟩
    · intro x hx heq
      rw [List.mem_toFinset, hmem_sv] at hx
      have h2 := (hσ.1 x (List.mem_range.mpr (by omega))).2.1
      rw [heq, f14AdjBool_irrefl] at h2; cases h2
    · intro x hx
      rw [List.mem_toFinset, hmem_sv] at hx
      exact (hσ.1 x (List.mem_range.mpr (by omega))).2.2
  have hnd : ((sideVerts (maskR σ)).map sideToF14R).Nodup := by
    have : ∀ s : Fin 16, ((sideVerts s.val).map sideToF14R).Nodup := by decide
    exact this ⟨maskR σ, hlt16⟩
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hev
  obtain ⟨k, hk⟩ := hev
  exact (even_sideVerts_iff_mem ⟨maskR σ, hlt16⟩).mp (by dsimp only; omega)

-- Helper index round-trip facts (discharged by `decide`)
private theorem sideL_bounds :
    ∀ s : Fin 16, ∀ e ∈ sideVerts s.val, e < 10 ∧ sideToF14L e = e ∧ f14ToSideL e = e := by decide

private theorem sideR_bounds :
    ∀ s : Fin 16, ∀ e ∈ sideVerts s.val,
      e < 10 ∧ 18 ≤ sideToF14R e ∧ sideToF14R e < 28 ∧ f14ToSideR (sideToF14R e) = e := by decide

private theorem mid_bounds :
    ∀ sL : Fin 16, ∀ sR : Fin 16, ∀ e ∈ midVerts sL.val sR.val,
      e < 16 ∧ 6 ≤ midToF14 e ∧ midToF14 e < 22 ∧ f14ToMid (midToF14 e) = e := by decide

private theorem sideR_toF14_inv (x : Nat) (h18 : 18 ≤ x) (h28 : x < 28) :
    sideToF14R (f14ToSideR x) = x := by
  unfold sideToF14R f14ToSideR; split_ifs <;> omega

private theorem mid_toF14_inv (x : Nat) (h6 : 6 ≤ x) (h22 : x < 22) :
    midToF14 (f14ToMid x) = x := by
  unfold midToF14 f14ToMid; split_ifs <;> omega

-- Factorize a matching involution on `List.range 28` into `(sL, sR, σL, σM, σR)` and combine back!
private abbrev Even4 := { s : Nat // s ∈ evenSubsets4 }

private def factorInv (σ : Nat → Nat) (hσ : IsMatchInv f14AdjBool (List.range 28) σ) :
    Σ p : Even4 × Even4,
      { τ // IsMatchInv sideAdj (sideVerts p.1.1) τ } ×
      { τ // IsMatchInv midAdj (midVerts p.1.1 p.2.1) τ } ×
      { τ // IsMatchInv sideAdj (sideVerts p.2.1) τ } :=
  let sL : Even4 := ⟨maskL σ, maskL_mem_evenSubsets4 σ hσ⟩
  let sR : Even4 := ⟨maskR σ, maskR_mem_evenSubsets4 σ hσ⟩
  have hsL16 : sL.1 < 16 := by have := sL.2; simp [evenSubsets4] at this; omega
  have hsR16 : sR.1 < 16 := by have := sR.2; simp [evenSubsets4] at this; omega
  have hbitL : ∀ i : Fin 4, (((sL.1 >>> i.val) &&& 1) == 1) = decide (σ (6 + i.val) < 6) := by
    intro i
    have h := mask_bit_iff (decide (σ 6 < 6)) (decide (σ 7 < 6)) (decide (σ 8 < 6)) (decide (σ 9 < 6)) i
    have hm : sL.1 = (if decide (σ 6 < 6) then 1 else 0) + (if decide (σ 7 < 6) then 2 else 0) +
        (if decide (σ 8 < 6) then 4 else 0) + (if decide (σ 9 < 6) then 8 else 0) := by
      dsimp only [sL, maskL]; simp
    rw [hm]; fin_cases i <;> simpa using h
  have hbitR : ∀ i : Fin 4, (((sR.1 >>> i.val) &&& 1) == 1) = decide (22 ≤ σ (18 + i.val)) := by
    intro i
    have h := mask_bit_iff (decide (22 ≤ σ 18)) (decide (22 ≤ σ 19)) (decide (22 ≤ σ 20)) (decide (22 ≤ σ 21)) i
    have hm : sR.1 = (if decide (22 ≤ σ 18) then 1 else 0) + (if decide (22 ≤ σ 19) then 2 else 0) +
        (if decide (22 ≤ σ 20) then 4 else 0) + (if decide (22 ≤ σ 21) then 8 else 0) := by
      dsimp only [sR, maskR]; simp
    rw [hm]; fin_cases i <;> simpa using h
  have hmemL : ∀ x, x ∈ sideVerts sL.1 ↔ x < 6 ∨ (6 ≤ x ∧ x < 10 ∧ σ x < 6) := by
    intro x; simp only [sideVerts, List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro (⟨i, ⟨hi, hbi⟩, rfl⟩ | hx)
      · have hilt : i < 4 := by simp at hi; omega
        have hb := hbitL ⟨i, hilt⟩; rw [hbi] at hb
        right; refine ⟨by omega, by omega, by simpa [Nat.add_comm] using (by simpa using hb.symm : σ (6 + i) < 6)⟩
      · left; simp at hx; omega
    · rintro (hx6 | ⟨h6, h10, hσx⟩)
      · right; simp; omega
      · left; refine ⟨x - 6, ⟨by simp; omega, ?_⟩, by omega⟩
        have hb := hbitL ⟨x - 6, by omega⟩
        have heq : 6 + (x - 6) = x := by omega
        rw [heq] at hb; rw [hb, decide_eq_true_eq]; exact hσx
  have hmemR : ∀ e, e ∈ sideVerts sR.1 ↔
      e < 6 ∨ (6 ≤ e ∧ e < 10 ∧ 22 ≤ σ (e + 12)) := by
    intro e; simp only [sideVerts, List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro (⟨i, ⟨hi, hbi⟩, rfl⟩ | he6)
      · have hilt : i < 4 := by simp at hi; omega
        have hb := hbitR ⟨i, hilt⟩; rw [hbi] at hb
        right; refine ⟨by omega, by omega, by simpa [show i + 6 + 12 = 18 + i by omega] using (by simpa using hb.symm : 22 ≤ σ (18 + i))⟩
      · left; simp at he6; omega
    · rintro (he6 | ⟨h6, h10, hσ22⟩)
      · right; simp; omega
      · left; refine ⟨e - 6, ⟨by simp; omega, ?_⟩, by omega⟩
        have hb := hbitR ⟨e - 6, by omega⟩
        have heq : 18 + (e - 6) = e + 12 := by omega
        rw [heq] at hb; rw [hb, decide_eq_true_eq]; exact hσ22
  have hmemM : ∀ e, e ∈ midVerts sL.1 sR.1 ↔
      (e < 4 ∧ ¬(σ (e + 6) < 6)) ∨ (4 ≤ e ∧ e < 8 ∧ ¬(22 ≤ σ (e + 14))) ∨ (8 ≤ e ∧ e < 16) := by
    intro e; simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro ((⟨he4, hbe⟩ | ⟨j, ⟨hj, hbj⟩, rfl⟩) | he8)
      · have hilt : e < 4 := by simp at he4; omega
        have hb := hbitL ⟨e, hilt⟩
        have hfalse : (((sL.1 >>> e) &&& 1) == 1) = false := by
          have : ((sL.1 >>> e) &&& 1) = 0 := by simpa using hbe
          simp [this]
        rw [hfalse] at hb
        left; refine ⟨hilt, ?_⟩
        intro hlt; have : decide (σ (6 + e) < 6) = true := by simpa [Nat.add_comm] using hlt
        rw [this] at hb; cases hb
      · have hjlt : j < 4 := by simp at hj; omega
        have hb := hbitR ⟨j, hjlt⟩
        have hfalse : (((sR.1 >>> j) &&& 1) == 1) = false := by
          have : ((sR.1 >>> j) &&& 1) = 0 := by simpa using hbj
          simp [this]
        rw [hfalse] at hb
        right; left; refine ⟨by omega, by omega, ?_⟩
        intro h22; have : decide (22 ≤ σ (18 + j)) = true := by simpa [show j + 4 + 14 = 18 + j by omega] using h22
        rw [this] at hb; cases hb
      · right; right; simp at he8; omega
    · rintro (⟨he4, hnot⟩ | ⟨h4, h8, hnot⟩ | ⟨h8, h16⟩)
      · left; left; refine ⟨by simp; omega, ?_⟩
        have hb := hbitL ⟨e, he4⟩
        have hdec : decide (σ (6 + e) < 6) = false := by
          simp only [decide_eq_false_iff_not]; simpa [Nat.add_comm] using hnot
        rw [hdec] at hb
        have hle : (sL.1 >>> e) &&& 1 ≤ 1 := Nat.and_le_right
        have hne1 : ((sL.1 >>> e) &&& 1) ≠ 1 := by intro h; simp [h] at hb
        have h0 : (sL.1 >>> e) &&& 1 = 0 := by omega
        simp only [h0, beq_self_eq_true]
      · left; right; refine ⟨e - 4, ⟨by simp; omega, ?_⟩, by omega⟩
        have hb := hbitR ⟨e - 4, by omega⟩
        have hdec : decide (22 ≤ σ (18 + (e - 4))) = false := by
          simp only [decide_eq_false_iff_not]; simpa [show 18 + (e - 4) = e + 14 by omega] using hnot
        rw [hdec] at hb
        have hle : (sR.1 >>> (e - 4)) &&& 1 ≤ 1 := Nat.and_le_right
        have hne1 : ((sR.1 >>> (e - 4)) &&& 1) ≠ 1 := by intro h; simp [h] at hb
        have h0 : (sR.1 >>> (e - 4)) &&& 1 = 0 := by omega
        simp only [h0, beq_self_eq_true]
      · right; simp; omega
  let τL : Nat → Nat := fun e => if e ∈ sideVerts sL.1 then σ e else e
  let τR : Nat → Nat := fun e => if e ∈ sideVerts sR.1 then f14ToSideR (σ (sideToF14R e)) else e
  let τM : Nat → Nat := fun e => if e ∈ midVerts sL.1 sR.1 then f14ToMid (σ (midToF14 e)) else e
  have hτL : IsMatchInv sideAdj (sideVerts sL.1) τL := by
    constructor
    · intro x hx
      have hx' := (hmemL x).mp hx
      obtain ⟨h1, h2, h3⟩ := hσ.1 x (List.mem_range.mpr (by omega))
      have hσlt : σ x < 28 := List.mem_range.mp h1
      have hσ_mem : σ x ∈ sideVerts sL.1 := by
        rw [hmemL]
        rcases hx' with hx6 | ⟨_, _, hσ6⟩
        · rcases f14Adj_left_block_only ⟨x, hx6⟩ ⟨σ x, hσlt⟩ h2 with hlt6 | ⟨h6', h10'⟩
          · exact Or.inl hlt6
          · exact Or.inr ⟨h6', h10', by rw [h3]; exact hx6⟩
        · exact Or.inl hσ6
      have hσ10 : σ x < 10 := (sideL_bounds ⟨sL.1, hsL16⟩ (σ x) hσ_mem).1
      have hx_or : x < 6 ∨ σ x < 6 := by
        rcases hx' with hx6 | ⟨_, _, hσ6⟩
        · exact Or.inl hx6
        · exact Or.inr hσ6
      refine ⟨by simp only [τL, hx, ↓reduceIte]; exact hσ_mem,
              by simp only [τL, hx, ↓reduceIte]; exact f14Adj_to_sideL ⟨x, by omega⟩ ⟨σ x, hσ10⟩ hx_or h2,
              by simp only [τL, hx, ↓reduceIte, hσ_mem]; exact h3⟩
    · intro x hx; simp [τL, hx]
  have hτR : IsMatchInv sideAdj (sideVerts sR.1) τR := by
    constructor
    · intro x hx
      have hx' := (hmemR x).mp hx
      have hbd := sideR_bounds ⟨sR.1, hsR16⟩ x hx
      let fx := sideToF14R x
      obtain ⟨h1, h2, h3⟩ := hσ.1 fx (List.mem_range.mpr hbd.2.2.1)
      have hσlt : σ fx < 28 := List.mem_range.mp h1
      have hσ_in : (22 ≤ σ fx ∧ σ fx < 28) ∨ (18 ≤ σ fx ∧ σ fx < 22 ∧ 22 ≤ σ (σ fx)) := by
        rcases hx' with hx6 | ⟨h6, h10, hσ22⟩
        · have hfx22 : 22 ≤ fx := by dsimp only [fx, sideToF14R]; simp [hx6]
          rcases f14Adj_right_block_only ⟨fx, hbd.2.2.1⟩ ⟨σ fx, hσlt⟩ hfx22 h2 with h22' | ⟨h18', h22'⟩
          · exact Or.inl ⟨h22', hσlt⟩
          · exact Or.inr ⟨h18', h22', by rw [h3]; exact hfx22⟩
        · have hfx_eq : fx = x + 12 := by dsimp only [fx, sideToF14R]; simp [show ¬(x < 6) by omega]
          exact Or.inl ⟨by rw [hfx_eq]; exact hσ22, hσlt⟩
      have hσ_mem : f14ToSideR (σ fx) ∈ sideVerts sR.1 := by
        rw [hmemR]
        rcases hσ_in with ⟨h22', h28'⟩ | ⟨h18', h22', hσσ⟩
        · left; unfold f14ToSideR; simp [h22']; omega
        · right; unfold f14ToSideR; simp [show ¬(22 ≤ σ fx) by omega]
          exact ⟨by omega, by omega, by simpa [show σ fx - 12 + 12 = σ fx by omega] using hσσ⟩
      have h18_σ : 18 ≤ σ fx := by omega
      have h22_or : 22 ≤ fx ∨ 22 ≤ σ fx := by
        rcases hx' with hx6 | ⟨h6, h10, hσ22⟩
        · left; dsimp only [fx, sideToF14R]; simp [hx6]
        · right; have hfx_eq : fx = x + 12 := by dsimp only [fx, sideToF14R]; simp [show ¬(x < 6) by omega]
          rw [hfx_eq]; exact hσ22
      have hadj_r : sideAdj x (f14ToSideR (σ fx)) = true := by
        have h := f14Adj_to_sideR ⟨fx, hbd.2.2.1⟩ ⟨σ fx, hσlt⟩ hbd.2.1 h18_σ h22_or h2
        rwa [hbd.2.2.2] at h
      have hinv_r : f14ToSideR (σ (sideToF14R (f14ToSideR (σ fx)))) = x := by
        rw [sideR_toF14_inv (σ fx) h18_σ hσlt, h3, hbd.2.2.2]
      refine ⟨by simp only [τR, hx, ↓reduceIte]; exact hσ_mem,
              by simp only [τR, hx, ↓reduceIte]; exact hadj_r,
              by simp only [τR, hx, ↓reduceIte]; dsimp only [fx] at hσ_mem; simp only [hσ_mem, ↓reduceIte]; exact hinv_r⟩
    · intro x hx; simp [τR, hx]
  have hτM : IsMatchInv midAdj (midVerts sL.1 sR.1) τM := by
    constructor
    · intro x hx
      have hx' := (hmemM x).mp hx
      have hbd := mid_bounds ⟨sL.1, hsL16⟩ ⟨sR.1, hsR16⟩ x hx
      let fx := midToF14 x
      obtain ⟨h1, h2, h3⟩ := hσ.1 fx (List.mem_range.mpr (by omega))
      have hσlt : σ fx < 28 := List.mem_range.mp h1
      have hσ_notL : ¬(σ fx < 6) := by
        intro hlt6
        rcases hx' with ⟨hx4, hnot⟩ | ⟨h4, h8, _⟩ | ⟨h8, h16⟩
        · have hfx : fx = x + 6 := by dsimp only [fx, midToF14]; simp [hx4]
          exact hnot (hfx ▸ hlt6)
        · have hfx : fx = x + 14 := by dsimp only [fx, midToF14]; simp [show ¬(x < 4) by omega, h8]
          have hcase := f14Adj_left_block_only ⟨σ fx, hlt6⟩ ⟨fx, by omega⟩
            (by rw [f14AdjBool_symm]; exact h2)
          dsimp only at hcase; omega
        · have hfx : fx = x + 2 := by dsimp only [fx, midToF14]; simp [show ¬(x < 4) by omega, show ¬(x < 8) by omega]
          have hcase := f14Adj_mid_only ⟨fx, by omega⟩ ⟨σ fx, hσlt⟩ (by dsimp only; omega) (by dsimp only; omega) h2
          dsimp only at hcase; omega
      have hσ_notR : ¬(22 ≤ σ fx) := by
        intro h22
        rcases hx' with ⟨hx4, _⟩ | ⟨h4, h8, hnot⟩ | ⟨h8, h16⟩
        · have hfx : fx = x + 6 := by dsimp only [fx, midToF14]; simp [hx4]
          have hcase := f14Adj_right_block_only ⟨σ fx, hσlt⟩ ⟨fx, by omega⟩ h22
            (by rw [f14AdjBool_symm]; exact h2)
          dsimp only at hcase; omega
        · have hfx : fx = x + 14 := by dsimp only [fx, midToF14]; simp [show ¬(x < 4) by omega, h8]
          exact hnot (hfx ▸ h22)
        · have hfx : fx = x + 2 := by dsimp only [fx, midToF14]; simp [show ¬(x < 4) by omega, show ¬(x < 8) by omega]
          have hcase := f14Adj_mid_only ⟨fx, by omega⟩ ⟨σ fx, hσlt⟩ (by dsimp only; omega) (by dsimp only; omega) h2
          dsimp only at hcase; omega
      have hσ_rng : 6 ≤ σ fx ∧ σ fx < 22 := by omega
      have hσ_mem : f14ToMid (σ fx) ∈ midVerts sL.1 sR.1 := by
        rw [hmemM]
        by_cases h10 : σ fx < 10
        · left
          unfold f14ToMid; simp only [h10, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          have heq : σ fx - 6 + 6 = σ fx := by omega
          rw [heq, h3]; omega
        · by_cases h18 : σ fx < 18
          · right; right; unfold f14ToMid; simp [h10, h18]; omega
          · right; left
            unfold f14ToMid; simp only [h10, h18, ↓reduceIte]
            refine ⟨by omega, by omega, ?_⟩
            have heq : σ fx - 14 + 14 = σ fx := by omega
            rw [heq, h3]; omega
      have hadj_m : midAdj x (f14ToMid (σ fx)) = true := by
        have h := f14Adj_to_mid ⟨fx, by omega⟩ ⟨σ fx, hσlt⟩ hbd.2.1 hbd.2.2.1 hσ_rng.1 hσ_rng.2 h2
        rwa [hbd.2.2.2] at h
      have hinv_m : f14ToMid (σ (midToF14 (f14ToMid (σ fx)))) = x := by
        rw [mid_toF14_inv (σ fx) hσ_rng.1 hσ_rng.2, h3, hbd.2.2.2]
      refine ⟨by simp only [τM, hx, ↓reduceIte]; exact hσ_mem,
              by simp only [τM, hx, ↓reduceIte]; exact hadj_m,
              by simp only [τM, hx, ↓reduceIte]; dsimp only [fx] at hσ_mem; simp only [hσ_mem, ↓reduceIte]; exact hinv_m⟩
    · intro x hx; simp [τM, hx]
  ⟨(sL, sR), ⟨τL, hτL⟩, ⟨τM, hτM⟩, ⟨τR, hτR⟩⟩

private def combineInv (p : Even4 × Even4)
    (τL : { τ // IsMatchInv sideAdj (sideVerts p.1.1) τ })
    (τM : { τ // IsMatchInv midAdj (midVerts p.1.1 p.2.1) τ })
    (τR : { τ // IsMatchInv sideAdj (sideVerts p.2.1) τ }) :
    { σ : Nat → Nat // IsMatchInv f14AdjBool (List.range 28) σ } :=
  let sL := p.1.1
  let sR := p.2.1
  let L_ids := (sideVerts sL).map sideToF14L
  let M_ids := (midVerts sL sR).map midToF14
  let R_ids := (sideVerts sR).map sideToF14R
  have hperm := partition_f14_perm sL sR p.1.2 p.2.2
  have hnd : (L_ids ++ M_ids ++ R_ids).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hsL16 : sL < 16 := by have := p.1.2; simp [evenSubsets4] at this; omega
  have hsR16 : sR < 16 := by have := p.2.2; simp [evenSubsets4] at this; omega
  have hdisj_LM : ∀ x, x ∈ L_ids → x ∉ M_ids := by
    have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
    intro x hx hm; exact h1 x hx x hm rfl
  have hdisj_LR : ∀ x, x ∈ L_ids → x ∉ R_ids := by
    have h1 := (List.nodup_append.mp hnd).2.2
    intro x hx hr; exact h1 x (List.mem_append_left _ hx) x hr rfl
  have hdisj_MR : ∀ x, x ∈ M_ids → x ∉ R_ids := by
    have h1 := (List.nodup_append.mp hnd).2.2
    intro x hx hr; exact h1 x (List.mem_append_right _ hx) x hr rfl
  let σ : Nat → Nat := fun x =>
    if x ∈ L_ids then sideToF14L (τL.1 (f14ToSideL x))
    else if x ∈ M_ids then midToF14 (τM.1 (f14ToMid x))
    else if x ∈ R_ids then sideToF14R (τR.1 (f14ToSideR x))
    else x
  ⟨σ, by
    constructor
    · intro x hx
      have hmem_all : x ∈ L_ids ++ M_ids ++ R_ids := hperm.mem_iff.mpr hx
      simp only [List.mem_append] at hmem_all
      rcases hmem_all with (hxL | hxM) | hxR
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxL
        have hbd := sideL_bounds ⟨sL, hsL16⟩ e he
        obtain ⟨h1, h2, h3⟩ := τL.2.1 e he
        have hbd1 := sideL_bounds ⟨sL, hsL16⟩ (τL.1 e) h1
        have hσx : σ (sideToF14L e) = sideToF14L (τL.1 e) := by
          simp only [σ, hxL, ↓reduceIte]; rw [hbd.2.1, hbd.2.2]
        have hmem1 : sideToF14L (τL.1 e) ∈ L_ids := List.mem_map_of_mem h1
        rw [hσx]
        refine ⟨hperm.mem_iff.mp (List.mem_append_left _ (List.mem_append_left _ hmem1)),
          sideAdj_to_f14L ⟨e, hbd.1⟩ ⟨τL.1 e, hbd1.1⟩ h2, ?_⟩
        simp only [σ, hmem1, ↓reduceIte]; rw [hbd1.2.1, hbd1.2.2, h3]
      · have hnotL : x ∉ L_ids := fun h => hdisj_LM x h hxM
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxM
        have hbd := mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ e he
        obtain ⟨h1, h2, h3⟩ := τM.2.1 e he
        have hbd1 := mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ (τM.1 e) h1
        have hσx : σ (midToF14 e) = midToF14 (τM.1 e) := by
          simp only [σ, hnotL, hxM, ↓reduceIte]; rw [hbd.2.2.2]
        have hmem1 : midToF14 (τM.1 e) ∈ M_ids := List.mem_map_of_mem h1
        have hnotL1 : midToF14 (τM.1 e) ∉ L_ids := fun h => hdisj_LM _ h hmem1
        rw [hσx]
        refine ⟨hperm.mem_iff.mp (List.mem_append_left _ (List.mem_append_right _ hmem1)),
          midAdj_to_f14 ⟨e, hbd.1⟩ ⟨τM.1 e, hbd1.1⟩ h2, ?_⟩
        simp only [σ, hnotL1, hmem1, ↓reduceIte]; rw [hbd1.2.2.2, h3]
      · have hnotL : x ∉ L_ids := fun h => hdisj_LR x h hxR
        have hnotM : x ∉ M_ids := fun h => hdisj_MR x h hxR
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxR
        have hbd := sideR_bounds ⟨sR, hsR16⟩ e he
        obtain ⟨h1, h2, h3⟩ := τR.2.1 e he
        have hbd1 := sideR_bounds ⟨sR, hsR16⟩ (τR.1 e) h1
        have hσx : σ (sideToF14R e) = sideToF14R (τR.1 e) := by
          simp only [σ, hnotL, hnotM, hxR, ↓reduceIte]; rw [hbd.2.2.2]
        have hmem1 : sideToF14R (τR.1 e) ∈ R_ids := List.mem_map_of_mem h1
        have hnotL1 : sideToF14R (τR.1 e) ∉ L_ids := fun h => hdisj_LR _ h hmem1
        have hnotM1 : sideToF14R (τR.1 e) ∉ M_ids := fun h => hdisj_MR _ h hmem1
        rw [hσx]
        refine ⟨hperm.mem_iff.mp (List.mem_append_right _ hmem1),
          sideAdj_to_f14R ⟨e, hbd.1⟩ ⟨τR.1 e, hbd1.1⟩ h2, ?_⟩
        simp only [σ, hnotL1, hnotM1, hmem1, ↓reduceIte]; rw [hbd1.2.2.2, h3]
    · intro x hx
      have hnot : x ∉ L_ids ++ M_ids ++ R_ids := fun h => hx (hperm.mem_iff.mp h)
      simp only [List.mem_append, not_or] at hnot
      simp [σ, hnot.1.1, hnot.1.2, hnot.2]⟩

private theorem sideAdj_port_to_k4 :
    ∀ e : Fin 10, ∀ b : Fin 10, 6 ≤ e.val → sideAdj e.val b.val = true → b.val < 6 := by decide

private theorem midAdj_portL_not_k4 (e : Fin 16) (b : Fin 16) (_he : e.val < 4)
    (_h : midAdj e.val b.val = true) : ¬(midToF14 b.val < 6) := by
  have : ∀ x : Fin 16, 6 ≤ midToF14 x.val := by decide
  have := this b; omega

private theorem midAdj_portR_not_k4 (e : Fin 16) (b : Fin 16) (_he : 4 ≤ e.val) (_he8 : e.val < 8)
    (_h : midAdj e.val b.val = true) : ¬(22 ≤ midToF14 b.val) := by
  have : ∀ x : Fin 16, midToF14 x.val < 22 := by decide
  have := this b; omega

private def f14InvEquivFactor :
    { σ : Nat → Nat // IsMatchInv f14AdjBool (List.range 28) σ } ≃
      Σ p : Even4 × Even4,
        { τ // IsMatchInv sideAdj (sideVerts p.1.1) τ } ×
        { τ // IsMatchInv midAdj (midVerts p.1.1 p.2.1) τ } ×
        { τ // IsMatchInv sideAdj (sideVerts p.2.1) τ } where
  toFun s := factorInv s.1 s.2
  invFun x := combineInv x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv s := by
    apply Subtype.ext
    funext x
    dsimp only [factorInv, combineInv]
    set sL := maskL s.1
    set sR := maskR s.1
    have hsL : sL ∈ evenSubsets4 := maskL_mem_evenSubsets4 s.1 s.2
    have hsR : sR ∈ evenSubsets4 := maskR_mem_evenSubsets4 s.1 s.2
    have hsL16 : sL < 16 := by simp [evenSubsets4] at hsL; omega
    have hsR16 : sR < 16 := by simp [evenSubsets4] at hsR; omega
    have hperm := partition_f14_perm sL sR hsL hsR
    change (if x ∈ (sideVerts sL).map sideToF14L then
        sideToF14L (if f14ToSideL x ∈ sideVerts sL then s.1 (f14ToSideL x) else f14ToSideL x)
      else if x ∈ (midVerts sL sR).map midToF14 then
        midToF14 (if f14ToMid x ∈ midVerts sL sR then f14ToMid (s.1 (midToF14 (f14ToMid x))) else f14ToMid x)
      else if x ∈ (sideVerts sR).map sideToF14R then
        sideToF14R (if f14ToSideR x ∈ sideVerts sR then f14ToSideR (s.1 (sideToF14R (f14ToSideR x))) else f14ToSideR x)
      else x) = s.1 x
    by_cases hxL : x ∈ (sideVerts sL).map sideToF14L
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxL
      have hbd := sideL_bounds ⟨sL, hsL16⟩ e he
      simp only [hxL, ↓reduceIte]; rw [hbd.2.1, hbd.2.2]; simp only [he, ↓reduceIte]; rfl
    · by_cases hxM : x ∈ (midVerts sL sR).map midToF14
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxM
        have hbd := mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ e he
        simp only [hxL, hxM, ↓reduceIte]; rw [hbd.2.2.2]; simp only [he, ↓reduceIte]
        -- `s.1 (midToF14 e)` is in `6..21`!
        have h622 : 6 ≤ s.1 (midToF14 e) ∧ s.1 (midToF14 e) < 22 := by
          have hmem_e : midToF14 e ∈ List.range 28 := List.mem_range.mpr (by omega)
          have h1 := (s.2.1 (midToF14 e) hmem_e)
          have hlt28 : s.1 (midToF14 e) < 28 := List.mem_range.mp h1.1
          have hnotL : ¬(s.1 (midToF14 e) < 6) := by
            intro hlt6
            have he_mem : e ∈ midVerts sL sR := he
            by_cases he4 : e < 4
            · have hme : midToF14 e = e + 6 := by unfold midToF14; simp [he4]
              rw [hme] at hlt6
              have hbit := mask_bit_iff (decide (s.1 6 < 6)) (decide (s.1 7 < 6))
                (decide (s.1 8 < 6)) (decide (s.1 9 < 6)) ⟨e, he4⟩
              have hm : sL = (if decide (s.1 6 < 6) then 1 else 0) + (if decide (s.1 7 < 6) then 2 else 0) +
                  (if decide (s.1 8 < 6) then 4 else 0) + (if decide (s.1 9 < 6) then 8 else 0) := by
                dsimp only [sL, maskL]; simp
              have h0 : ((sL >>> e) &&& 1) = 0 := by
                simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter] at he_mem
                rcases he_mem with (⟨_, hb⟩ | ⟨j, _, hj⟩) | h8
                · simpa using hb
                · omega
                · simp at h8; omega
              dsimp only at hbit
              rw [← hm, h0] at hbit
              have hdec : decide (s.1 (6 + e) < 6) = true := by simpa [Nat.add_comm] using hlt6
              have he_cases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
              rcases he_cases with rfl | rfl | rfl | rfl <;> simp_all
            · have hcase := f14Adj_left_block_only ⟨s.1 (midToF14 e), hlt6⟩ ⟨midToF14 e, by omega⟩
                (by rw [f14AdjBool_symm]; exact h1.2.1)
              have : 10 ≤ midToF14 e := by unfold midToF14; split_ifs <;> omega
              dsimp only at hcase; omega
          have hnotR : ¬(22 ≤ s.1 (midToF14 e)) := by
            intro h22
            have he_mem : e ∈ midVerts sL sR := he
            by_cases he8 : 4 ≤ e ∧ e < 8
            · have hme : midToF14 e = e + 14 := by unfold midToF14; simp [show ¬(e < 4) by omega, he8.2]
              rw [hme] at h22
              have hbit := mask_bit_iff (decide (22 ≤ s.1 18)) (decide (22 ≤ s.1 19))
                (decide (22 ≤ s.1 20)) (decide (22 ≤ s.1 21)) ⟨e - 4, by omega⟩
              have hm : sR = (if decide (22 ≤ s.1 18) then 1 else 0) + (if decide (22 ≤ s.1 19) then 2 else 0) +
                  (if decide (22 ≤ s.1 20) then 4 else 0) + (if decide (22 ≤ s.1 21) then 8 else 0) := by
                dsimp only [sR, maskR]; simp
              have h0 : ((sR >>> (e - 4)) &&& 1) = 0 := by
                simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter] at he_mem
                rcases he_mem with (⟨h4', _⟩ | ⟨j, ⟨_, hb⟩, hj⟩) | h8
                · simp at h4'; omega
                · have hje : j = e - 4 := by omega
                  subst hje; simpa using hb
                · simp at h8; omega
              dsimp only at hbit
              rw [← hm, h0] at hbit
              have hdec : decide (22 ≤ s.1 (18 + (e - 4))) = true := by
                simpa [show 18 + (e - 4) = e + 14 by omega] using h22
              have : e - 4 = 0 ∨ e - 4 = 1 ∨ e - 4 = 2 ∨ e - 4 = 3 := by omega
              rcases this with h | h | h | h <;> (simp_all; omega)
            · have hcase := f14Adj_right_block_only ⟨s.1 (midToF14 e), hlt28⟩ ⟨midToF14 e, by omega⟩ h22
                (by rw [f14AdjBool_symm]; exact h1.2.1)
              have : midToF14 e < 18 := by unfold midToF14; split_ifs <;> omega
              dsimp only at hcase; omega
          omega
        exact mid_toF14_inv (s.1 (midToF14 e)) h622.1 h622.2
      · by_cases hxR : x ∈ (sideVerts sR).map sideToF14R
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxR
          have hbd := sideR_bounds ⟨sR, hsR16⟩ e he
          simp only [hxL, hxM, hxR, ↓reduceIte]; rw [hbd.2.2.2]; simp only [he, ↓reduceIte]
          have h1 := s.2.1 (sideToF14R e) (List.mem_range.mpr hbd.2.2.1)
          have hlt28 : s.1 (sideToF14R e) < 28 := List.mem_range.mp h1.1
          have h18 : 18 ≤ s.1 (sideToF14R e) := by
            by_cases he6 : e < 6
            · have h22 : 22 ≤ sideToF14R e := by unfold sideToF14R; simp [he6]
              have hcase := f14Adj_right_block_only ⟨sideToF14R e, hbd.2.2.1⟩ ⟨s.1 (sideToF14R e), hlt28⟩ h22 h1.2.1
              dsimp only at hcase; omega
            · have he_mem : e ∈ sideVerts sR := he
              simp only [sideVerts, List.mem_append, List.mem_map, List.mem_filter] at he_mem
              rcases he_mem with ⟨i, ⟨hi, hbi⟩, rfl⟩ | he6'
              · have hilt : i < 4 := by simp at hi; omega
                have hbit := mask_bit_iff (decide (22 ≤ s.1 18)) (decide (22 ≤ s.1 19))
                  (decide (22 ≤ s.1 20)) (decide (22 ≤ s.1 21)) ⟨i, hilt⟩
                have hm : sR = (if decide (22 ≤ s.1 18) then 1 else 0) + (if decide (22 ≤ s.1 19) then 2 else 0) +
                    (if decide (22 ≤ s.1 20) then 4 else 0) + (if decide (22 ≤ s.1 21) then 8 else 0) := by
                  dsimp only [sR, maskR]; simp
                dsimp only at hbit
                rw [← hm, hbi] at hbit
                have h22 : 22 ≤ s.1 (18 + i) := by
                  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                  rcases hi_cases with rfl | rfl | rfl | rfl <;> simp_all
                have heq : sideToF14R (i + 6) = 18 + i := by unfold sideToF14R; simp [show ¬(i + 6 < 6) by omega]; omega
                rw [heq]; omega
              · simp at he6'; omega
          exact sideR_toF14_inv (s.1 (sideToF14R e)) h18 hlt28
        · simp only [hxL, hxM, hxR, ↓reduceIte]
          have hnot28 : x ∉ List.range 28 := by
            intro h
            have hm := hperm.mem_iff.mpr h
            simp only [List.mem_append] at hm
            rcases hm with (h1 | h2) | h3
            · exact hxL h1
            · exact hxM h2
            · exact hxR h3
          exact (s.2.2 x hnot28).symm
  right_inv x := by
    rcases x with ⟨⟨sL, sR⟩, τL, τM, τR⟩
    have hsL16 : sL.1 < 16 := by have := sL.2; simp [evenSubsets4] at this; omega
    have hsR16 : sR.1 < 16 := by have := sR.2; simp [evenSubsets4] at this; omega
    let σ := (combineInv (sL, sR) τL τM τR).1
    have hperm := partition_f14_perm sL.1 sR.1 sL.2 sR.2
    have hnd := hperm.nodup_iff.mpr List.nodup_range
    have hdisj_LM : ∀ z, z ∈ (sideVerts sL.1).map sideToF14L → z ∉ (midVerts sL.1 sR.1).map midToF14 := by
      have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
      intro z hz hm; exact h1 z hz z hm rfl
    have hdisj_LR : ∀ z, z ∈ (sideVerts sL.1).map sideToF14L → z ∉ (sideVerts sR.1).map sideToF14R := by
      have h1 := (List.nodup_append.mp hnd).2.2
      intro z hz hr; exact h1 z (List.mem_append_left _ hz) z hr rfl
    have hdisj_MR : ∀ z, z ∈ (midVerts sL.1 sR.1).map midToF14 → z ∉ (sideVerts sR.1).map sideToF14R := by
      have h1 := (List.nodup_append.mp hnd).2.2
      intro z hz hr; exact h1 z (List.mem_append_right _ hz) z hr rfl
    -- Show `maskL σ = sL.1` and `maskR σ = sR.1`!
    have hL_act : ∀ i : Fin 4, σ (6 + i.val) < 6 ↔ ((sL.1 >>> i.val) &&& 1) = 1 := by
      intro i
      by_cases hbi : ((sL.1 >>> i.val) &&& 1) = 1
      · have he : 6 + i.val ∈ sideVerts sL.1 := by
          simp only [sideVerts, List.mem_append, List.mem_map, List.mem_filter]
          left; exact ⟨i.val, ⟨by fin_cases i <;> simp, by simp [hbi]⟩, by omega⟩
        have hmemL : 6 + i.val ∈ (sideVerts sL.1).map sideToF14L := List.mem_map_of_mem he
        have hσi : σ (6 + i.val) = τL.1 (6 + i.val) := by
          dsimp only [σ, combineInv]; simp only [hmemL, ↓reduceIte, sideToF14L, f14ToSideL]
        obtain ⟨h1, h2, _⟩ := τL.2.1 (6 + i.val) he
        have hbd1 := sideL_bounds ⟨sL.1, hsL16⟩ (τL.1 (6 + i.val)) h1
        have hlt6 := sideAdj_port_to_k4 ⟨6 + i.val, by omega⟩ ⟨τL.1 (6 + i.val), hbd1.1⟩ (by dsimp only; omega) h2
        dsimp only at hlt6
        exact ⟨fun _ => hbi, fun _ => hσi ▸ hlt6⟩
      · have hbi0 : ((sL.1 >>> i.val) &&& 1) = 0 := by
          have : (sL.1 >>> i.val) &&& 1 ≤ 1 := Nat.and_le_right; omega
        have heM : i.val ∈ midVerts sL.1 sR.1 := by
          simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter]
          left; left; exact ⟨by fin_cases i <;> simp, by simp [hbi0]⟩
        have hmemM : 6 + i.val ∈ (midVerts sL.1 sR.1).map midToF14 := by
          refine List.mem_map.mpr ⟨i.val, heM, ?_⟩
          unfold midToF14; simp [i.isLt]; omega
        have hnotL : 6 + i.val ∉ (sideVerts sL.1).map sideToF14L := fun h => hdisj_LM _ h hmemM
        have hσi : σ (6 + i.val) = midToF14 (τM.1 i.val) := by
          have hf : f14ToMid (6 + i.val) = i.val := by unfold f14ToMid; simp [show 6 + i.val < 10 by omega]
          dsimp only [σ, combineInv]; simp only [hnotL, hmemM, ↓reduceIte, hf]
        obtain ⟨h1, h2, _⟩ := τM.2.1 i.val heM
        have hbd1 := mid_bounds ⟨sL.1, hsL16⟩ ⟨sR.1, hsR16⟩ (τM.1 i.val) h1
        have hnot6 := midAdj_portL_not_k4 ⟨i.val, by omega⟩ ⟨τM.1 i.val, hbd1.1⟩ i.isLt h2
        dsimp only at hnot6
        exact ⟨fun h => (hnot6 (hσi ▸ h)).elim, fun h => (hbi h).elim⟩
    have hR_act : ∀ i : Fin 4, 22 ≤ σ (18 + i.val) ↔ ((sR.1 >>> i.val) &&& 1) = 1 := by
      intro i
      by_cases hbi : ((sR.1 >>> i.val) &&& 1) = 1
      · have he : 6 + i.val ∈ sideVerts sR.1 := by
          simp only [sideVerts, List.mem_append, List.mem_map, List.mem_filter]
          left; exact ⟨i.val, ⟨by fin_cases i <;> simp, by simp [hbi]⟩, by omega⟩
        have hmemR : 18 + i.val ∈ (sideVerts sR.1).map sideToF14R := by
          refine List.mem_map.mpr ⟨6 + i.val, he, ?_⟩
          unfold sideToF14R; simp [show ¬(6 + i.val < 6) by omega]; omega
        have hnotL : 18 + i.val ∉ (sideVerts sL.1).map sideToF14L := fun h => hdisj_LR _ h hmemR
        have hnotM : 18 + i.val ∉ (midVerts sL.1 sR.1).map midToF14 := fun h => hdisj_MR _ h hmemR
        have hσi : σ (18 + i.val) = sideToF14R (τR.1 (6 + i.val)) := by
          have hf : f14ToSideR (18 + i.val) = 6 + i.val := by
            unfold f14ToSideR; simp [show ¬(22 ≤ 18 + i.val) by omega]; omega
          dsimp only [σ, combineInv]; simp only [hnotL, hnotM, hmemR, ↓reduceIte, hf]
        obtain ⟨h1, h2, _⟩ := τR.2.1 (6 + i.val) he
        have hbd1 := sideR_bounds ⟨sR.1, hsR16⟩ (τR.1 (6 + i.val)) h1
        have hlt6 := sideAdj_port_to_k4 ⟨6 + i.val, by omega⟩ ⟨τR.1 (6 + i.val), hbd1.1⟩ (by dsimp only; omega) h2
        dsimp only at hlt6
        have h22 : 22 ≤ sideToF14R (τR.1 (6 + i.val)) := by unfold sideToF14R; simp [hlt6]
        exact ⟨fun _ => hbi, fun _ => hσi ▸ h22⟩
      · have hbi0 : ((sR.1 >>> i.val) &&& 1) = 0 := by
          have : (sR.1 >>> i.val) &&& 1 ≤ 1 := Nat.and_le_right; omega
        have heM : 4 + i.val ∈ midVerts sL.1 sR.1 := by
          simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter]
          left; right; exact ⟨i.val, ⟨by fin_cases i <;> simp, by simp [hbi0]⟩, by omega⟩
        have hmemM : 18 + i.val ∈ (midVerts sL.1 sR.1).map midToF14 := by
          refine List.mem_map.mpr ⟨4 + i.val, heM, ?_⟩
          unfold midToF14; simp [show ¬(4 + i.val < 4) by omega, show 4 + i.val < 8 by omega]; omega
        have hnotL : 18 + i.val ∉ (sideVerts sL.1).map sideToF14L := fun h => hdisj_LM _ h hmemM
        have hσi : σ (18 + i.val) = midToF14 (τM.1 (4 + i.val)) := by
          have hf : f14ToMid (18 + i.val) = 4 + i.val := by
            unfold f14ToMid; simp [show ¬(18 + i.val < 10) by omega, show ¬(18 + i.val < 18) by omega]; omega
          dsimp only [σ, combineInv]; simp only [hnotL, hmemM, ↓reduceIte, hf]
        obtain ⟨h1, h2, _⟩ := τM.2.1 (4 + i.val) heM
        have hbd1 := mid_bounds ⟨sL.1, hsL16⟩ ⟨sR.1, hsR16⟩ (τM.1 (4 + i.val)) h1
        have hnot22 := midAdj_portR_not_k4 ⟨4 + i.val, by omega⟩ ⟨τM.1 (4 + i.val), hbd1.1⟩
          (by dsimp only; omega) (by dsimp only; omega) h2
        dsimp only at hnot22
        exact ⟨fun h => (hnot22 (hσi ▸ h)).elim, fun h => (hbi h).elim⟩
    have hreconstruct : ∀ n : Fin 16,
        (if ((n.val >>> 0) &&& 1) = 1 then 1 else 0) +
        (if ((n.val >>> 1) &&& 1) = 1 then 2 else 0) +
        (if ((n.val >>> 2) &&& 1) = 1 then 4 else 0) +
        (if ((n.val >>> 3) &&& 1) = 1 then 8 else 0) = n.val := by decide
    have hmaskL : maskL σ = sL.1 := by
      unfold maskL
      have h0 : σ 6 < 6 ↔ ((sL.1 >>> 0) &&& 1) = 1 := hL_act ⟨0, by omega⟩
      have h1 : σ 7 < 6 ↔ ((sL.1 >>> 1) &&& 1) = 1 := hL_act ⟨1, by omega⟩
      have h2 : σ 8 < 6 ↔ ((sL.1 >>> 2) &&& 1) = 1 := hL_act ⟨2, by omega⟩
      have h3 : σ 9 < 6 ↔ ((sL.1 >>> 3) &&& 1) = 1 := hL_act ⟨3, by omega⟩
      simp only [h0, h1, h2, h3]
      exact hreconstruct ⟨sL.1, hsL16⟩
    have hmaskR : maskR σ = sR.1 := by
      unfold maskR
      have h0 : 22 ≤ σ 18 ↔ ((sR.1 >>> 0) &&& 1) = 1 := hR_act ⟨0, by omega⟩
      have h1 : 22 ≤ σ 19 ↔ ((sR.1 >>> 1) &&& 1) = 1 := hR_act ⟨1, by omega⟩
      have h2 : 22 ≤ σ 20 ↔ ((sR.1 >>> 2) &&& 1) = 1 := hR_act ⟨2, by omega⟩
      have h3 : 22 ≤ σ 21 ↔ ((sR.1 >>> 3) &&& 1) = 1 := hR_act ⟨3, by omega⟩
      simp only [h0, h1, h2, h3]
      exact hreconstruct ⟨sR.1, hsR16⟩
    have hp_eq : ((⟨maskL σ, maskL_mem_evenSubsets4 σ (combineInv (sL, sR) τL τM τR).2⟩ : Even4),
        (⟨maskR σ, maskR_mem_evenSubsets4 σ (combineInv (sL, sR) τL τM τR).2⟩ : Even4)) = (sL, sR) :=
      Prod.ext (Subtype.ext hmaskL) (Subtype.ext hmaskR)
    have hL_eq : (fun e => if e ∈ sideVerts sL.1 then σ e else e) = τL.1 := by
      funext e
      by_cases he : e ∈ sideVerts sL.1
      · have hmemL : e ∈ (sideVerts sL.1).map sideToF14L := List.mem_map_of_mem he
        simp only [he, ↓reduceIte]
        dsimp only [σ, combineInv]
        simp only [hmemL, ↓reduceIte, sideToF14L, f14ToSideL]
      · simp only [he, ↓reduceIte]; exact (τL.2.2 e he).symm
    have hM_eq : (fun e => if e ∈ midVerts sL.1 sR.1 then f14ToMid (σ (midToF14 e)) else e) = τM.1 := by
      funext e
      by_cases he : e ∈ midVerts sL.1 sR.1
      · have hbd := mid_bounds ⟨sL.1, hsL16⟩ ⟨sR.1, hsR16⟩ e he
        have hmemM : midToF14 e ∈ (midVerts sL.1 sR.1).map midToF14 := List.mem_map_of_mem he
        have hnotL : midToF14 e ∉ (sideVerts sL.1).map sideToF14L := fun h => hdisj_LM _ h hmemM
        have h1 := (τM.2.1 e he).1
        have hbd1 := mid_bounds ⟨sL.1, hsL16⟩ ⟨sR.1, hsR16⟩ (τM.1 e) h1
        simp only [he, ↓reduceIte]
        dsimp only [σ, combineInv]
        simp only [hnotL, hmemM, ↓reduceIte, hbd.2.2.2, hbd1.2.2.2]
      · simp only [he, ↓reduceIte]; exact (τM.2.2 e he).symm
    have hR_eq : (fun e => if e ∈ sideVerts sR.1 then f14ToSideR (σ (sideToF14R e)) else e) = τR.1 := by
      funext e
      by_cases he : e ∈ sideVerts sR.1
      · have hbd := sideR_bounds ⟨sR.1, hsR16⟩ e he
        have hmemR : sideToF14R e ∈ (sideVerts sR.1).map sideToF14R := List.mem_map_of_mem he
        have hnotL : sideToF14R e ∉ (sideVerts sL.1).map sideToF14L := fun h => hdisj_LR _ h hmemR
        have hnotM : sideToF14R e ∉ (midVerts sL.1 sR.1).map midToF14 := fun h => hdisj_MR _ h hmemR
        have h1 := (τR.2.1 e he).1
        have hbd1 := sideR_bounds ⟨sR.1, hsR16⟩ (τR.1 e) h1
        simp only [he, ↓reduceIte]
        dsimp only [σ, combineInv]
        simp only [hnotL, hnotM, hmemR, ↓reduceIte, hbd.2.2.2, hbd1.2.2.2]
      · simp only [he, ↓reduceIte]; exact (τR.2.2 e he).symm
    have hfinal : ∀ (p₁ p₂ : Even4 × Even4)
        (a₁ : { τ // IsMatchInv sideAdj (sideVerts p₁.1.1) τ })
        (b₁ : { τ // IsMatchInv midAdj (midVerts p₁.1.1 p₁.2.1) τ })
        (c₁ : { τ // IsMatchInv sideAdj (sideVerts p₁.2.1) τ })
        (a₂ : { τ // IsMatchInv sideAdj (sideVerts p₂.1.1) τ })
        (b₂ : { τ // IsMatchInv midAdj (midVerts p₂.1.1 p₂.2.1) τ })
        (c₂ : { τ // IsMatchInv sideAdj (sideVerts p₂.2.1) τ }),
        p₁ = p₂ → a₁.1 = a₂.1 → b₁.1 = b₂.1 → c₁.1 = c₂.1 →
        (⟨p₁, a₁, b₁, c₁⟩ : Σ p : Even4 × Even4,
          { τ // IsMatchInv sideAdj (sideVerts p.1.1) τ } ×
          { τ // IsMatchInv midAdj (midVerts p.1.1 p.2.1) τ } ×
          { τ // IsMatchInv sideAdj (sideVerts p.2.1) τ }) = ⟨p₂, a₂, b₂, c₂⟩ := by
      rintro p _ ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ ⟨c₁, hc₁⟩ ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩ ⟨c₂, hc₂⟩ rfl rfl rfl rfl
      rfl
    exact hfinal _ _ _ _ _ _ _ _ hp_eq
      (by change (fun e => if e ∈ sideVerts (maskL σ) then σ e else e) = τL.1; rw [hmaskL]; exact hL_eq)
      (by change (fun e => if e ∈ midVerts (maskL σ) (maskR σ) then f14ToMid (σ (midToF14 e)) else e) = τM.1; rw [hmaskL, hmaskR]; exact hM_eq)
      (by change (fun e => if e ∈ sideVerts (maskR σ) then f14ToSideR (σ (sideToF14R e)) else e) = τR.1; rw [hmaskR]; exact hR_eq)

/-- Full bijection from perfect matchings of `L(F_14)` to enumerated factorized triples. -/
private noncomputable def pmEquivEnumFactor :
    { M : (familyGraph 4 4).lineGraph.Subgraph // M.IsPerfectMatching } ≃
      Σ p : Even4 × Even4,
        { m // m ∈ enumMatchings sideAdj (sideVerts p.1.1) } ×
        { m // m ∈ enumMatchings midAdj (midVerts p.1.1 p.2.1) } ×
        { m // m ∈ enumMatchings sideAdj (sideVerts p.2.1) } :=
  (pmEquivF14Inv.trans f14InvEquivFactor).trans <|
    Equiv.sigmaCongrRight fun p =>
      (matchInvEquivEnum sideAdj sideAdj_symm sideAdj_irrefl (sideVerts p.1.1) (sideVerts_nodup p.1.1 p.1.2)).prodCongr <|
        (matchInvEquivEnum midAdj midAdj_symm midAdj_irrefl (midVerts p.1.1 p.2.1)
          (midVerts_nodup p.1.1 p.2.1 p.1.2 p.2.2)).prodCongr <|
        matchInvEquivEnum sideAdj sideAdj_symm sideAdj_irrefl (sideVerts p.2.1) (sideVerts_nodup p.2.1 p.2.2)

/-! ## Section 5: Characterization of crossed and mirror matchings under factorization -/

private theorem f14EdgeEquiv_ports_and_mid :
    f14EdgeEquiv ⟨6, by omega⟩ = leftPortEdge0 4 4 (Nat.le_refl 4) ∧
    f14EdgeEquiv ⟨7, by omega⟩ = leftPortEdge1 4 4 (Nat.le_refl 4) ∧
    f14EdgeEquiv ⟨8, by omega⟩ = leftPortEdge2 4 4 (Nat.le_refl 4) ∧
    f14EdgeEquiv ⟨9, by omega⟩ = leftPortEdge3 4 4 (Nat.le_refl 4) ∧
    f14EdgeEquiv ⟨10, by omega⟩ = midEdge46 4 4 ∧
    f14EdgeEquiv ⟨11, by omega⟩ = midEdge47 4 4 ∧
    f14EdgeEquiv ⟨12, by omega⟩ = midEdge56 4 4 ∧
    f14EdgeEquiv ⟨13, by omega⟩ = midEdge57 4 4 ∧
    f14EdgeEquiv ⟨14, by omega⟩ = midEdge68 4 4 ∧
    f14EdgeEquiv ⟨15, by omega⟩ = midEdge69 4 4 ∧
    f14EdgeEquiv ⟨16, by omega⟩ = midEdge78 4 4 ∧
    f14EdgeEquiv ⟨17, by omega⟩ = midEdge79 4 4 ∧
    f14EdgeEquiv ⟨18, by omega⟩ = rightPortEdge0 4 4 (Nat.le_refl 4) ∧
    f14EdgeEquiv ⟨19, by omega⟩ = rightPortEdge1 4 4 (Nat.le_refl 4) ∧
    f14EdgeEquiv ⟨20, by omega⟩ = rightPortEdge2 4 4 (Nat.le_refl 4) ∧
    f14EdgeEquiv ⟨21, by omega⟩ = rightPortEdge3 4 4 (Nat.le_refl 4) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem f14EdgeEquiv_leftBlock_iff (i : Fin 28) :
    f14EdgeEquiv i ∈ leftBlockEdges 4 4 ↔ i.val < 6 := by
  fin_cases i <;> simp [f14EdgeEquiv_apply, f14EdgeOfFin, f14Ends, leftBlockEdges, Sym2.mem_iff]

private theorem f14EdgeEquiv_rightBlock_iff (i : Fin 28) :
    f14EdgeEquiv i ∈ rightBlockEdges 4 4 ↔ 22 ≤ i.val := by
  fin_cases i <;> simp [f14EdgeEquiv_apply, f14EdgeOfFin, f14Ends, rightBlockEdges, Sym2.mem_iff]

private theorem pm_adj_iff_inv (M : (familyGraph 4 4).lineGraph.Subgraph) (hpm : M.IsPerfectMatching)
    (a b : Fin 28) :
    M.Adj (f14EdgeEquiv a) (f14EdgeEquiv b) ↔ (pmEquivF14Inv ⟨M, hpm⟩).1 a.val = b.val := by
  have hMu := Subgraph.isPerfectMatching_iff.mp hpm
  change M.Adj (f14EdgeEquiv a) (f14EdgeEquiv b) ↔
    (if hx : a.val < 28 then
      (f14EdgeEquiv.symm (Classical.choose (hMu (f14EdgeEquiv ⟨a.val, hx⟩)))).val else a.val) = b.val
  simp only [a.isLt, ↓reduceDIte]
  constructor
  · intro hadj
    have hch := (Classical.choose_spec (hMu (f14EdgeEquiv a))).2 (f14EdgeEquiv b) hadj
    rw [show (⟨a.val, a.isLt⟩ : Fin 28) = a from Fin.eta a a.isLt, ← hch, Equiv.symm_apply_apply]
  · intro heq
    rw [show (⟨a.val, a.isLt⟩ : Fin 28) = a from Fin.eta a a.isLt] at heq
    have hfin : f14EdgeEquiv.symm (Classical.choose (hMu (f14EdgeEquiv a))) = b := Fin.ext heq
    have hce : Classical.choose (hMu (f14EdgeEquiv a)) = f14EdgeEquiv b := by
      rw [← hfin, Equiv.apply_symm_apply]
    rw [← hce]
    exact (Classical.choose_spec (hMu (f14EdgeEquiv a))).1

private theorem isCrossedForm_iff_factor (M : (familyGraph 4 4).lineGraph.Subgraph)
    (hpm : M.IsPerfectMatching) :
    IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M ↔
      (pmEquivEnumFactor ⟨M, hpm⟩).1.1.1 = 0 ∧
      (pmEquivEnumFactor ⟨M, hpm⟩).1.2.1 = 0 ∧
      (pmEquivEnumFactor ⟨M, hpm⟩).2.2.1.1 = crossedMidList := by
  let σ := (pmEquivF14Inv ⟨M, hpm⟩).1
  have hσ := (pmEquivF14Inv ⟨M, hpm⟩).2
  have hp := f14EdgeEquiv_ports_and_mid
  constructor
  · intro hcr
    have h6 : σ 6 = 7 := (pm_adj_iff_inv M hpm ⟨6, by omega⟩ ⟨7, by omega⟩).mp
      (hp.1.symm ▸ hp.2.1.symm ▸ hcr.2.1)
    have h8 : σ 8 = 9 := (pm_adj_iff_inv M hpm ⟨8, by omega⟩ ⟨9, by omega⟩).mp
      (hp.2.2.1.symm ▸ hp.2.2.2.1.symm ▸ hcr.2.2.1)
    have h18 : σ 18 = 19 := (pm_adj_iff_inv M hpm ⟨18, by omega⟩ ⟨19, by omega⟩).mp
      (hp.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hcr.2.2.2.1)
    have h20 : σ 20 = 21 := (pm_adj_iff_inv M hpm ⟨20, by omega⟩ ⟨21, by omega⟩).mp
      (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm ▸ hcr.2.2.2.2.1)
    have h10 : σ 10 = 15 := (pm_adj_iff_inv M hpm ⟨10, by omega⟩ ⟨15, by omega⟩).mp
      (hp.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.1.symm ▸ hcr.2.2.2.2.2.1)
    have h12 : σ 12 = 14 := (pm_adj_iff_inv M hpm ⟨12, by omega⟩ ⟨14, by omega⟩).mp
      (hp.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.1.symm ▸ hcr.2.2.2.2.2.2.1)
    have h11 : σ 11 = 16 := (pm_adj_iff_inv M hpm ⟨11, by omega⟩ ⟨16, by omega⟩).mp
      (hp.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hcr.2.2.2.2.2.2.2.1)
    have h13 : σ 13 = 17 := (pm_adj_iff_inv M hpm ⟨13, by omega⟩ ⟨17, by omega⟩).mp
      (hp.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hcr.2.2.2.2.2.2.2.2.1)
    have h7 : σ 7 = 6 := by rw [← h6]; exact (hσ.1 6 (by simp)).2.2
    have h9 : σ 9 = 8 := by rw [← h8]; exact (hσ.1 8 (by simp)).2.2
    have h19 : σ 19 = 18 := by rw [← h18]; exact (hσ.1 18 (by simp)).2.2
    have h21 : σ 21 = 20 := by rw [← h20]; exact (hσ.1 20 (by simp)).2.2
    have hL0 : maskL σ = 0 := by simp [maskL, h6, h7, h8, h9]
    have hR0 : maskR σ = 0 := by simp [maskR, h18, h19, h20, h21]
    refine ⟨hL0, hR0, ?_⟩
    change canonMatch (midVerts (maskL σ) (maskR σ))
        (fun e => if e ∈ midVerts (maskL σ) (maskR σ) then f14ToMid (σ (midToF14 e)) else e) =
        crossedMidList
    rw [hL0, hR0]
    have hvals : ∀ e ∈ midVerts 0 0,
        (if e ∈ midVerts 0 0 then f14ToMid (σ (midToF14 e)) else e) =
        invOfPairs crossedMidList e := by
      intro e he
      simp only [he, ↓reduceIte]
      have h15 : σ 15 = 10 := by rw [← h10]; exact (hσ.1 10 (by simp)).2.2
      have h14 : σ 14 = 12 := by rw [← h12]; exact (hσ.1 12 (by simp)).2.2
      have h16 : σ 16 = 11 := by rw [← h11]; exact (hσ.1 11 (by simp)).2.2
      have h17 : σ 17 = 13 := by rw [← h13]; exact (hσ.1 13 (by simp)).2.2
      simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl | rfl | rfl) | (⟨j, ⟨rfl | rfl | rfl | rfl, _⟩, rfl⟩)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp [midToF14, f14ToMid, crossedMidList, invOfPairs, h6, h7, h8, h9, h10, h11, h12, h13,
          h14, h15, h16, h17, h18, h19, h20, h21]
    rw [canonMatch_congr (midVerts 0 0) _ (invOfPairs crossedMidList) hvals]
    exact (mem_enumMatchings_spec midAdj midAdj_symm (midVerts 0 0) (by decide) crossedMidList (by decide)).2.1
  · rintro ⟨hL0, hR0, hMid⟩
    have hσ_eq : (pmEquivF14Inv ⟨M, hpm⟩).1 =
        (combineInv (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1
          (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.1
          (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1
          (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.2).1 :=
      congrArg Subtype.val (f14InvEquivFactor.left_inv (pmEquivF14Inv ⟨M, hpm⟩)).symm
    have hτM_eq : (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.1 =
        invOfPairs crossedMidList := by
      have hinv := (canonMatch_mem_enumMatchings midAdj midAdj_irrefl
        (midVerts (maskL σ) (maskR σ))
        (midVerts_nodup _ _ (maskL_mem_evenSubsets4 σ hσ) (maskR_mem_evenSubsets4 σ hσ))
        _ (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.2).2
      rw [← hinv]
      exact congrArg invOfPairs hMid
    have hσ_mid : ∀ e : Fin 16, σ (midToF14 e.val) = midToF14 (invOfPairs crossedMidList e.val) := by
      intro e
      have h1 : e.val ∈ midVerts 0 0 := by fin_cases e <;> decide
      have h2 : midToF14 e.val ∈ (midVerts 0 0).map midToF14 := List.mem_map_of_mem h1
      have hnotL : midToF14 e.val ∉ (sideVerts 0).map sideToF14L := by fin_cases e <;> decide
      have hf : f14ToMid (midToF14 e.val) = e.val := by fin_cases e <;> decide
      change (pmEquivF14Inv ⟨M, hpm⟩).1 (midToF14 e.val) = _
      rw [hσ_eq]
      dsimp only [combineInv]
      change (if midToF14 e.val ∈ (sideVerts (maskL σ)).map sideToF14L then _
        else if midToF14 e.val ∈ (midVerts (maskL σ) (maskR σ)).map midToF14 then
          midToF14 ((f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.1 (f14ToMid (midToF14 e.val)))
        else _) = _
      rw [show maskL σ = 0 from hL0, show maskR σ = 0 from hR0, hτM_eq]
      simp [hnotL, h2, hf]
    have hadj_of_mid : ∀ (a b : Fin 28) (e : Fin 16),
        midToF14 e.val = a.val → midToF14 (invOfPairs crossedMidList e.val) = b.val →
        M.Adj (f14EdgeEquiv a) (f14EdgeEquiv b) := by
      intro a b e ha hb
      rw [pm_adj_iff_inv M hpm a b, ← ha, ← hb]
      exact hσ_mid e
    refine ⟨hpm,
      hp.1 ▸ hp.2.1 ▸ hadj_of_mid ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨0, by omega⟩ rfl rfl,
      hp.2.2.1 ▸ hp.2.2.2.1 ▸ hadj_of_mid ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨2, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨18, by omega⟩ ⟨19, by omega⟩ ⟨4, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hadj_of_mid ⟨20, by omega⟩ ⟨21, by omega⟩ ⟨6, by omega⟩ rfl rfl,
      hp.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨10, by omega⟩ ⟨15, by omega⟩ ⟨8, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨12, by omega⟩ ⟨14, by omega⟩ ⟨10, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨11, by omega⟩ ⟨16, by omega⟩ ⟨9, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨13, by omega⟩ ⟨17, by omega⟩ ⟨11, by omega⟩ rfl rfl, ?_⟩
    intro e₁ e₂ hM
    let a := f14EdgeEquiv.symm e₁
    let b := f14EdgeEquiv.symm e₂
    have he1 : e₁ = f14EdgeEquiv a := (Equiv.apply_symm_apply _ _).symm
    have he2 : e₂ = f14EdgeEquiv b := (Equiv.apply_symm_apply _ _).symm
    rw [he1, he2] at hM ⊢
    rw [pm_adj_iff_inv M hpm a b] at hM
    rw [f14EdgeEquiv_leftBlock_iff a, f14EdgeEquiv_leftBlock_iff b,
      f14EdgeEquiv_rightBlock_iff a, f14EdgeEquiv_rightBlock_iff b]
    have hσ_lt6 : ∀ i : Fin 28, i.val < 6 → σ i.val < 6 := by
      intro i hi
      have h1 := (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.1.2.1 i.val
        (by change i.val ∈ sideVerts (maskL σ); rw [show maskL σ = 0 from hL0]; simp [sideVerts]; omega)
      have hmem1 : (if i.val ∈ sideVerts (maskL σ) then σ i.val else i.val) ∈ sideVerts (maskL σ) := h1.1
      rw [show maskL σ = 0 from hL0] at hmem1
      have hi0 : i.val ∈ sideVerts 0 := by simp [sideVerts]; omega
      simp only [hi0, ↓reduceIte] at hmem1
      simp [sideVerts] at hmem1; omega
    have hσ_ge22 : ∀ i : Fin 28, 22 ≤ i.val → 22 ≤ σ i.val := by
      intro i hi
      have he : i.val - 22 ∈ sideVerts 0 := by simp [sideVerts]; omega
      have h1 := (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.2.2.1 (i.val - 22)
        (by change i.val - 22 ∈ sideVerts (maskR σ); rw [show maskR σ = 0 from hR0]; exact he)
      have hmem1 : (if i.val - 22 ∈ sideVerts (maskR σ) then f14ToSideR (σ (sideToF14R (i.val - 22))) else i.val - 22) ∈ sideVerts (maskR σ) := h1.1
      rw [show maskR σ = 0 from hR0] at hmem1
      have hfx : sideToF14R (i.val - 22) = i.val := by unfold sideToF14R; simp [show i.val - 22 < 6 by omega]; omega
      simp only [he, ↓reduceIte, hfx] at hmem1
      have hlt6 : f14ToSideR (σ i.val) < 6 := by simp [sideVerts] at hmem1; omega
      have hσlt : σ i.val < 28 := List.mem_range.mp (hσ.1 i.val (List.mem_range.mpr i.isLt)).1
      have h18 : 18 ≤ σ i.val := by
        have hcase := f14Adj_right_block_only i ⟨σ i.val, hσlt⟩ hi (hσ.1 i.val (List.mem_range.mpr i.isLt)).2.1
        dsimp only at hcase; omega
      unfold f14ToSideR at hlt6; split_ifs at hlt6 <;> omega
    have hba : σ b.val = a.val := by rw [← hM]; exact (hσ.1 a.val (List.mem_range.mpr a.isLt)).2.2
    exact ⟨⟨fun ha => hM ▸ hσ_lt6 a ha, fun hb => hba ▸ hσ_lt6 b hb⟩,
      ⟨fun ha => hM ▸ hσ_ge22 a ha, fun hb => hba ▸ hσ_ge22 b hb⟩⟩

private theorem isMirrorForm_iff_factor (M : (familyGraph 4 4).lineGraph.Subgraph)
    (hpm : M.IsPerfectMatching) :
    IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M ↔
      (pmEquivEnumFactor ⟨M, hpm⟩).1.1.1 = 0 ∧
      (pmEquivEnumFactor ⟨M, hpm⟩).1.2.1 = 0 ∧
      (pmEquivEnumFactor ⟨M, hpm⟩).2.2.1.1 = mirrorMidList := by
  let σ := (pmEquivF14Inv ⟨M, hpm⟩).1
  have hσ := (pmEquivF14Inv ⟨M, hpm⟩).2
  have hp := f14EdgeEquiv_ports_and_mid
  constructor
  · intro hmr
    have h6 : σ 6 = 7 := (pm_adj_iff_inv M hpm ⟨6, by omega⟩ ⟨7, by omega⟩).mp
      (hp.1.symm ▸ hp.2.1.symm ▸ hmr.2.1)
    have h8 : σ 8 = 9 := (pm_adj_iff_inv M hpm ⟨8, by omega⟩ ⟨9, by omega⟩).mp
      (hp.2.2.1.symm ▸ hp.2.2.2.1.symm ▸ hmr.2.2.1)
    have h18 : σ 18 = 19 := (pm_adj_iff_inv M hpm ⟨18, by omega⟩ ⟨19, by omega⟩).mp
      (hp.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hmr.2.2.2.1)
    have h20 : σ 20 = 21 := (pm_adj_iff_inv M hpm ⟨20, by omega⟩ ⟨21, by omega⟩).mp
      (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm ▸ hmr.2.2.2.2.1)
    have h10 : σ 10 = 14 := (pm_adj_iff_inv M hpm ⟨10, by omega⟩ ⟨14, by omega⟩).mp
      (hp.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.1.symm ▸ hmr.2.2.2.2.2.1)
    have h12 : σ 12 = 15 := (pm_adj_iff_inv M hpm ⟨12, by omega⟩ ⟨15, by omega⟩).mp
      (hp.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.1.symm ▸ hmr.2.2.2.2.2.2.1)
    have h11 : σ 11 = 17 := (pm_adj_iff_inv M hpm ⟨11, by omega⟩ ⟨17, by omega⟩).mp
      (hp.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hmr.2.2.2.2.2.2.2.1)
    have h13 : σ 13 = 16 := (pm_adj_iff_inv M hpm ⟨13, by omega⟩ ⟨16, by omega⟩).mp
      (hp.2.2.2.2.2.2.2.1.symm ▸ hp.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hmr.2.2.2.2.2.2.2.2.1)
    have h7 : σ 7 = 6 := by rw [← h6]; exact (hσ.1 6 (by simp)).2.2
    have h9 : σ 9 = 8 := by rw [← h8]; exact (hσ.1 8 (by simp)).2.2
    have h19 : σ 19 = 18 := by rw [← h18]; exact (hσ.1 18 (by simp)).2.2
    have h21 : σ 21 = 20 := by rw [← h20]; exact (hσ.1 20 (by simp)).2.2
    have hL0 : maskL σ = 0 := by simp [maskL, h6, h7, h8, h9]
    have hR0 : maskR σ = 0 := by simp [maskR, h18, h19, h20, h21]
    refine ⟨hL0, hR0, ?_⟩
    change canonMatch (midVerts (maskL σ) (maskR σ))
        (fun e => if e ∈ midVerts (maskL σ) (maskR σ) then f14ToMid (σ (midToF14 e)) else e) =
        mirrorMidList
    rw [hL0, hR0]
    have hvals : ∀ e ∈ midVerts 0 0,
        (if e ∈ midVerts 0 0 then f14ToMid (σ (midToF14 e)) else e) =
        invOfPairs mirrorMidList e := by
      intro e he
      simp only [he, ↓reduceIte]
      have h14 : σ 14 = 10 := by rw [← h10]; exact (hσ.1 10 (by simp)).2.2
      have h15 : σ 15 = 12 := by rw [← h12]; exact (hσ.1 12 (by simp)).2.2
      have h17 : σ 17 = 11 := by rw [← h11]; exact (hσ.1 11 (by simp)).2.2
      have h16 : σ 16 = 13 := by rw [← h13]; exact (hσ.1 13 (by simp)).2.2
      simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl | rfl | rfl) | (⟨j, ⟨rfl | rfl | rfl | rfl, _⟩, rfl⟩)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp [midToF14, f14ToMid, mirrorMidList, invOfPairs, h6, h7, h8, h9, h10, h11, h12, h13,
          h14, h15, h16, h17, h18, h19, h20, h21]
    rw [canonMatch_congr (midVerts 0 0) _ (invOfPairs mirrorMidList) hvals]
    exact (mem_enumMatchings_spec midAdj midAdj_symm (midVerts 0 0) (by decide) mirrorMidList (by decide)).2.1
  · rintro ⟨hL0, hR0, hMid⟩
    have hσ_eq : (pmEquivF14Inv ⟨M, hpm⟩).1 =
        (combineInv (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1
          (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.1
          (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1
          (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.2).1 :=
      congrArg Subtype.val (f14InvEquivFactor.left_inv (pmEquivF14Inv ⟨M, hpm⟩)).symm
    have hτM_eq : (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.1 =
        invOfPairs mirrorMidList := by
      have hinv := (canonMatch_mem_enumMatchings midAdj midAdj_irrefl
        (midVerts (maskL σ) (maskR σ))
        (midVerts_nodup _ _ (maskL_mem_evenSubsets4 σ hσ) (maskR_mem_evenSubsets4 σ hσ))
        _ (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.2).2
      rw [← hinv]
      exact congrArg invOfPairs hMid
    have hσ_mid : ∀ e : Fin 16, σ (midToF14 e.val) = midToF14 (invOfPairs mirrorMidList e.val) := by
      intro e
      have h1 : e.val ∈ midVerts 0 0 := by fin_cases e <;> decide
      have h2 : midToF14 e.val ∈ (midVerts 0 0).map midToF14 := List.mem_map_of_mem h1
      have hnotL : midToF14 e.val ∉ (sideVerts 0).map sideToF14L := by fin_cases e <;> decide
      have hf : f14ToMid (midToF14 e.val) = e.val := by fin_cases e <;> decide
      change (pmEquivF14Inv ⟨M, hpm⟩).1 (midToF14 e.val) = _
      rw [hσ_eq]
      dsimp only [combineInv]
      change (if midToF14 e.val ∈ (sideVerts (maskL σ)).map sideToF14L then _
        else if midToF14 e.val ∈ (midVerts (maskL σ) (maskR σ)).map midToF14 then
          midToF14 ((f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.1 (f14ToMid (midToF14 e.val)))
        else _) = _
      rw [show maskL σ = 0 from hL0, show maskR σ = 0 from hR0, hτM_eq]
      simp [hnotL, h2, hf]
    have hadj_of_mid : ∀ (a b : Fin 28) (e : Fin 16),
        midToF14 e.val = a.val → midToF14 (invOfPairs mirrorMidList e.val) = b.val →
        M.Adj (f14EdgeEquiv a) (f14EdgeEquiv b) := by
      intro a b e ha hb
      rw [pm_adj_iff_inv M hpm a b, ← ha, ← hb]
      exact hσ_mid e
    refine ⟨hpm,
      hp.1 ▸ hp.2.1 ▸ hadj_of_mid ⟨6, by omega⟩ ⟨7, by omega⟩ ⟨0, by omega⟩ rfl rfl,
      hp.2.2.1 ▸ hp.2.2.2.1 ▸ hadj_of_mid ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨2, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨18, by omega⟩ ⟨19, by omega⟩ ⟨4, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hadj_of_mid ⟨20, by omega⟩ ⟨21, by omega⟩ ⟨6, by omega⟩ rfl rfl,
      hp.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨10, by omega⟩ ⟨14, by omega⟩ ⟨8, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨12, by omega⟩ ⟨15, by omega⟩ ⟨10, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨11, by omega⟩ ⟨17, by omega⟩ ⟨9, by omega⟩ rfl rfl,
      hp.2.2.2.2.2.2.2.1 ▸ hp.2.2.2.2.2.2.2.2.2.2.1 ▸ hadj_of_mid ⟨13, by omega⟩ ⟨16, by omega⟩ ⟨11, by omega⟩ rfl rfl, ?_⟩
    intro e₁ e₂ hM
    let a := f14EdgeEquiv.symm e₁
    let b := f14EdgeEquiv.symm e₂
    have he1 : e₁ = f14EdgeEquiv a := (Equiv.apply_symm_apply _ _).symm
    have he2 : e₂ = f14EdgeEquiv b := (Equiv.apply_symm_apply _ _).symm
    rw [he1, he2] at hM ⊢
    rw [pm_adj_iff_inv M hpm a b] at hM
    rw [f14EdgeEquiv_leftBlock_iff a, f14EdgeEquiv_leftBlock_iff b,
      f14EdgeEquiv_rightBlock_iff a, f14EdgeEquiv_rightBlock_iff b]
    have hσ_lt6 : ∀ i : Fin 28, i.val < 6 → σ i.val < 6 := by
      intro i hi
      have h1 := (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.1.2.1 i.val
        (by change i.val ∈ sideVerts (maskL σ); rw [show maskL σ = 0 from hL0]; simp [sideVerts]; omega)
      have hmem1 : (if i.val ∈ sideVerts (maskL σ) then σ i.val else i.val) ∈ sideVerts (maskL σ) := h1.1
      rw [show maskL σ = 0 from hL0] at hmem1
      have hi0 : i.val ∈ sideVerts 0 := by simp [sideVerts]; omega
      simp only [hi0, ↓reduceIte] at hmem1
      simp [sideVerts] at hmem1; omega
    have hσ_ge22 : ∀ i : Fin 28, 22 ≤ i.val → 22 ≤ σ i.val := by
      intro i hi
      have he : i.val - 22 ∈ sideVerts 0 := by simp [sideVerts]; omega
      have h1 := (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.2.2.1 (i.val - 22)
        (by change i.val - 22 ∈ sideVerts (maskR σ); rw [show maskR σ = 0 from hR0]; exact he)
      have hmem1 : (if i.val - 22 ∈ sideVerts (maskR σ) then f14ToSideR (σ (sideToF14R (i.val - 22))) else i.val - 22) ∈ sideVerts (maskR σ) := h1.1
      rw [show maskR σ = 0 from hR0] at hmem1
      have hfx : sideToF14R (i.val - 22) = i.val := by unfold sideToF14R; simp [show i.val - 22 < 6 by omega]; omega
      simp only [he, ↓reduceIte, hfx] at hmem1
      have hlt6 : f14ToSideR (σ i.val) < 6 := by simp [sideVerts] at hmem1; omega
      have hσlt : σ i.val < 28 := List.mem_range.mp (hσ.1 i.val (List.mem_range.mpr i.isLt)).1
      have h18 : 18 ≤ σ i.val := by
        have hcase := f14Adj_right_block_only i ⟨σ i.val, hσlt⟩ hi (hσ.1 i.val (List.mem_range.mpr i.isLt)).2.1
        dsimp only at hcase; omega
      unfold f14ToSideR at hlt6; split_ifs at hlt6 <;> omega
    have hba : σ b.val = a.val := by rw [← hM]; exact (hσ.1 a.val (List.mem_range.mpr a.isLt)).2.2
    exact ⟨⟨fun ha => hM ▸ hσ_lt6 a ha, fun hb => hba ▸ hσ_lt6 b hb⟩,
      ⟨fun ha => hM ▸ hσ_ge22 a ha, fun hb => hba ▸ hσ_ge22 b hb⟩⟩

/-! ## Section 6: Soundness of pure-kernel gluing witnesses -> `HamCycleContains M` -/

private def revPairs (w : List (Nat × Nat)) : List (Nat × Nat) :=
  w.reverse.map fun p => (p.2, p.1)

private theorem lastPair_eq_getLast (p : Nat × Nat) (rest : List (Nat × Nat)) :
    lastPair p rest = (p :: rest).getLast (List.cons_ne_nil p rest) := by
  induction rest generalizing p with
  | nil => rfl
  | cons q tl ih => exact ih q

private theorem checkPairChain_append (adj : Nat → Nat → Bool)
    (_hsym : ∀ a b, adj a b = adj b a)
    (w : List (Nat × Nat)) (p : Nat × Nat) :
    checkPairChain adj (w ++ [p]) = true →
      checkPairChain adj w = true ∧
      match w with
      | [] => True
      | q :: tl => adj (lastPair q tl).2 p.1 = true := by
  induction w with
  | nil => intro _; exact ⟨rfl, trivial⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, checkPairChain, Bool.and_true, lastPair]
      intro h; exact ⟨trivial, h⟩
    | cons b tl =>
      simp only [List.cons_append, checkPairChain, Bool.and_eq_true]
      rintro ⟨hab, hrest⟩
      obtain ⟨h1, h2⟩ := ih hrest
      exact ⟨⟨hab, h1⟩, h2⟩

private theorem checkPairChain_revPairs (adj : Nat → Nat → Bool)
    (hsym : ∀ a b, adj a b = adj b a) (w : List (Nat × Nat)) :
    checkPairChain adj w = true → checkPairChain adj (revPairs w) = true := by
  induction w with
  | nil => intro _; rfl
  | cons a rest ih =>
    cases rest with
    | nil => intro _; rfl
    | cons b tl =>
      simp only [checkPairChain, Bool.and_eq_true]
      rintro ⟨hab, hrest⟩
      have hih := ih hrest
      -- `revPairs (a :: b :: tl) = revPairs (b :: tl) ++ [(a.2, a.1)]`
      have hrev : revPairs (a :: b :: tl) = revPairs (b :: tl) ++ [(a.2, a.1)] := by
        simp [revPairs]
      rw [hrev]
      -- Show appending `(a.2, a.1)` to `revPairs (b :: tl)` preserves `checkPairChain`!
      have hlast : ∀ (x : Nat × Nat) (l : List (Nat × Nat)),
          (revPairs (x :: l)).getLast (by simp [revPairs]) = (x.2, x.1) := by
        intro x l; simp [revPairs]
      have hsnoc : ∀ (l : List (Nat × Nat)) (hne : l ≠ []) (q : Nat × Nat),
          checkPairChain adj l = true → adj (l.getLast hne).2 q.1 = true →
          checkPairChain adj (l ++ [q]) = true := by
        intro l
        induction l with
        | nil => intro hne; exact (hne rfl).elim
        | cons u ul ihl =>
          cases ul with
          | nil =>
            intro _ q _ hq
            simp only [List.getLast_singleton] at hq
            simp [checkPairChain, hq]
          | cons v vl =>
            intro _ q hc hq
            simp only [List.cons_append, checkPairChain, Bool.and_eq_true] at hc ⊢
            exact ⟨hc.1, ihl (List.cons_ne_nil v vl) q hc.2 hq⟩
      refine hsnoc (revPairs (b :: tl)) (by simp [revPairs]) (a.2, a.1) hih ?_
      rw [hlast b tl, hsym]
      exact hab

private theorem checkSideWitness_rev (s : Nat) (m : List (Nat × Nat)) (a b : Nat)
    (w : List (Nat × Nat)) (h : checkSideWitness s m a b w = true) :
    checkSideWitness s m b a (revPairs w) = true := by
  cases w with
  | nil => simp [checkSideWitness] at h
  | cons p0 rest =>
    simp only [checkSideWitness, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hperm, hch⟩, ha⟩, hb⟩ := h
    have hrev_ne : revPairs (p0 :: rest) ≠ [] := by simp [revPairs]
    obtain ⟨q0, qtl, hrev_eq⟩ := List.exists_cons_of_ne_nil hrev_ne
    have hq0 : q0 = ((lastPair p0 rest).2, (lastPair p0 rest).1) := by
      have h1 : (revPairs (p0 :: rest)).head hrev_ne = q0 := by simp [hrev_eq]
      have h2 : (revPairs (p0 :: rest)).head hrev_ne =
          (((p0 :: rest).getLast (List.cons_ne_nil _ _)).2,
           ((p0 :: rest).getLast (List.cons_ne_nil _ _)).1) := by
        simp only [revPairs] at hrev_ne ⊢
        rw [List.head_map, List.head_reverse]
      rw [lastPair_eq_getLast, ← h2, h1]
    have hqlast : lastPair q0 qtl = (p0.2, p0.1) := by
      rw [lastPair_eq_getLast]
      have h1 : (q0 :: qtl).getLast (List.cons_ne_nil q0 qtl) =
          (revPairs (p0 :: rest)).getLast hrev_ne := by simp [hrev_eq]
      rw [h1]; simp [revPairs]
    rw [hrev_eq]
    simp only [checkSideWitness, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [checkOrientedPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.contains_eq_mem, Bool.or_eq_true, decide_eq_true_eq] at hperm ⊢
      refine ⟨by rw [← hrev_eq]; simp only [revPairs, List.length_map, List.length_reverse]; exact hperm.1, fun p hp => ?_⟩
      rw [← hrev_eq]
      rcases hperm.2 p hp with h1 | h2
      · right; simp only [revPairs, List.mem_map, List.mem_reverse]
        exact ⟨p, h1, rfl⟩
      · left; simp only [revPairs, List.mem_map, List.mem_reverse]
        exact ⟨(p.2, p.1), h2, rfl⟩
    · rw [← hrev_eq]
      exact checkPairChain_revPairs sideAdj sideAdj_symm (p0 :: rest) hch
    · rw [hq0]; exact hb
    · rw [hqlast]; exact ha

private theorem exists_sideWitness (s : Nat) (hs : s ∈ evenSubsets4)
    (m : List (Nat × Nat)) (hm : m ∈ enumMatchings sideAdj (sideVerts s))
    (a b : Nat) (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
    ∃ w, checkSideWitness s m a b w = true := by
  have hall := allSideCerts_ok
  rw [List.all_eq_true] at hall
  have hbk := hall s hs
  simp only [checkSideBucket, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbk
  obtain ⟨hlen, hzip⟩ := hbk
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  let ws := (sideCerts s)[i]'(by omega)
  have hmem_zip : (m, ws) ∈ (enumMatchings sideAdj (sideVerts s)).zip (sideCerts s) := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by rw [List.length_zip, ← hlen, Nat.min_self]; exact hi, ?_⟩
    simp [List.getElem_zip, hget, ws]
  have hws := hzip (m, ws) hmem_zip
  dsimp only at hws
  obtain ⟨hwlen, hwzip⟩ := hws
  have hep6 : endpointPairs6.length = 6 := rfl
  have hpick : ∀ x y : Nat, x < y → y < 4 → ∃ w, checkSideWitness s m x y w = true := by
    intro x y hxy hy
    have hmem_p : (x, y) ∈ endpointPairs6 := by simp [endpointPairs6]; omega
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hmem_p
    refine ⟨ws[j]'(by omega), ?_⟩
    have hmz : ((x, y), ws[j]'(by omega)) ∈ endpointPairs6.zip ws := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by rw [List.length_zip, hwlen, hep6, Nat.min_self]; omega, by simp [List.getElem_zip, hgetj]⟩
    exact hwzip _ hmz
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hpick a b hlt hb
  · obtain ⟨w, hw⟩ := hpick b a hgt ha
    exact ⟨revPairs w, checkSideWitness_rev s m b a w hw⟩

private theorem exists_midWitness (sL sR : Nat) (hL : sL ∈ evenSubsets4) (hR : sR ∈ evenSubsets4)
    (m : List (Nat × Nat)) (hm : m ∈ enumMatchings midAdj (midVerts sL sR))
    (hnot : ¬(sL = 0 ∧ sR = 0 ∧ (m = crossedMidList ∨ m = mirrorMidList))) :
    ∃ w, checkMidWitness sL sR m w = true := by
  have hall := allMidCerts_ok
  rw [List.all_eq_true] at hall
  have h1 := hall sL hL
  rw [List.all_eq_true] at h1
  have hbk := h1 sR hR
  simp only [checkMidBucket, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbk
  obtain ⟨hlen, hzip⟩ := hbk
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  let ow := (midCerts sL sR)[i]'(by omega)
  have hmem_zip : (m, ow) ∈ (enumMatchings midAdj (midVerts sL sR)).zip (midCerts sL sR) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip, ← hlen, Nat.min_self]; exact hi, by simp [List.getElem_zip, hget, ow]⟩
  have how := hzip (m, ow) hmem_zip
  cases ho : ow with
  | none =>
    rw [ho] at how
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at how
    exact (hnot ⟨how.1.1, how.1.2, how.2⟩).elim
  | some w =>
    rw [ho] at how
    exact ⟨w, how⟩

-- Soundness of `checkOrientedPerm`: if `flatPairs m` is `Nodup` and `checkOrientedPerm m w = true`,
-- then `flatPairs w` is a permutation of `flatPairs m` and every pair of `m` appears (oriented) in `w`.
private theorem orientedPerm_sound (m w : List (Nat × Nat))
    (hnd : (flatPairs m).Nodup) (h : checkOrientedPerm m w = true) :
    (flatPairs w).Perm (flatPairs m) ∧
    (∀ p ∈ m, p ∈ w ∨ (p.2, p.1) ∈ w) ∧
    (∀ p ∈ w, p ∈ m ∨ (p.2, p.1) ∈ m) := by
  simp only [checkOrientedPerm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨hlen, hall⟩ := h
  -- Define unordered canonical pair `{p.1, p.2} : Sym2 Nat`
  let toSym : Nat × Nat → Sym2 Nat := fun p => s(p.1, p.2)
  have hnd_sym : (m.map toSym).Nodup := by
    have haux : ∀ l : List (Nat × Nat), (flatPairs l).Nodup → (l.map toSym).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd'
        show (toSym a :: rest.map toSym).Nodup
        simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd'
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd'.2.2⟩
        intro hmem
        obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
        have ha1_mem : a.1 ∈ flatPairs rest := by
          simp only [flatPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨b, hb, ?_⟩
          have : a.1 ∈ s(b.1, b.2) := by
            rw [← show toSym b = s(b.1, b.2) from rfl, heq]
            exact Sym2.mem_mk_left a.1 a.2
          simpa [Sym2.mem_iff] using this
        exact hnd'.1 (List.mem_cons_of_mem a.2 ha1_mem)
    exact haux m hnd
  have hsub : m.map toSym ⊆ w.map toSym := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    rcases hall p hp with h1 | h2
    · exact List.mem_map.mpr ⟨p, h1, rfl⟩
    · exact List.mem_map.mpr ⟨(p.2, p.1), h2, Sym2.eq_swap⟩
  have hlen_sym : (w.map toSym).length = (m.map toSym).length := by simp [hlen]
  have hnd_w_sym : (w.map toSym).Nodup := by
    have hle1 : (m.map toSym).toFinset.card ≤ (w.map toSym).toFinset.card :=
      Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
    have hle2 : (w.map toSym).toFinset.card ≤ (w.map toSym).length := List.toFinset_card_le _
    rw [List.toFinset_card_of_nodup hnd_sym] at hle1
    have hcard_ded : (w.map toSym).dedup.length = (w.map toSym).toFinset.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
    have hded_len : (w.map toSym).dedup.length = (w.map toSym).length := by omega
    exact ((w.map toSym).dedup_sublist.eq_of_length hded_len) ▸ List.nodup_dedup _
  have hperm_sym : (w.map toSym).Perm (m.map toSym) := by
    refine (List.perm_ext_iff_of_nodup hnd_w_sym hnd_sym).mpr fun s => ⟨fun hs => ?_, fun hs => hsub hs⟩
    by_contra hnot
    have hlt : (m.map toSym).toFinset.card < (w.map toSym).toFinset.card :=
      Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
        ⟨fun y hy => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hy)),
         fun heq => hnot (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hs))⟩
    rw [List.toFinset_card_of_nodup hnd_sym, List.toFinset_card_of_nodup hnd_w_sym] at hlt
    omega
  -- From `(w.map toSym).Perm (m.map toSym)`, prove `(flatPairs w).Perm (flatPairs m)`!
  have hperm_flat : ∀ l₁ l₂ : List (Nat × Nat),
      (l₁.map toSym).Perm (l₂.map toSym) → (flatPairs l₁).Perm (flatPairs l₂) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hp
      have : l₂ = [] := by
        cases l₂ with | nil => rfl | cons _ _ => exact absurd hp.length_eq (by simp)
      subst this; exact List.Perm.refl []
    | cons a rest ih =>
      intro l₂ hp
      have ha_mem : toSym a ∈ l₂.map toSym := hp.mem_iff.mp List.mem_cons_self
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha_mem
      obtain ⟨l₂a, l₂b, rfl⟩ := List.append_of_mem hb
      have hp' : (rest.map toSym).Perm ((l₂a ++ l₂b).map toSym) := by
        have h1 : (l₂a ++ b :: l₂b).map toSym = (l₂a.map toSym) ++ toSym b :: (l₂b.map toSym) := by simp
        have h2 : ((l₂a ++ b :: l₂b).map toSym).Perm (toSym a :: (l₂a ++ l₂b).map toSym) := by
          rw [h1, hba, List.map_append]
          exact List.perm_middle
        exact (List.perm_cons _).mp (hp.trans h2)
      have hih := ih (l₂a ++ l₂b) hp'
      have hpair : ([a.1, a.2] : List Nat).Perm [b.1, b.2] := by
        simp only [toSym, Sym2.eq_iff] at hba
        rcases hba with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact List.Perm.swap _ _ []
      have hflat_split : flatPairs (l₂a ++ b :: l₂b) =
          flatPairs l₂a ++ [b.1, b.2] ++ flatPairs l₂b := by
        simp [flatPairs, List.flatMap_append]
      have hflat_ab : flatPairs (l₂a ++ l₂b) = flatPairs l₂a ++ flatPairs l₂b := by
        simp [flatPairs, List.flatMap_append]
      have hstep1 : (flatPairs (a :: rest)).Perm ([b.1, b.2] ++ (flatPairs l₂a ++ flatPairs l₂b)) := by
        have h := hpair.append hih
        rw [hflat_ab] at h
        exact h
      have hstep2 : ([b.1, b.2] ++ (flatPairs l₂a ++ flatPairs l₂b)).Perm
          (flatPairs l₂a ++ [b.1, b.2] ++ flatPairs l₂b) := by
        rw [← List.append_assoc]
        exact (List.perm_append_comm (l₁ := [b.1, b.2]) (l₂ := flatPairs l₂a)).append_right (flatPairs l₂b)
      rw [hflat_split]
      exact hstep1.trans hstep2
  refine ⟨hperm_flat w m hperm_sym, hall, fun p hp => ?_⟩
  have hs : toSym p ∈ m.map toSym := hperm_sym.mem_iff.mp (List.mem_map_of_mem hp)
  obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hs
  simp only [toSym, Sym2.eq_iff] at hqp
  rcases hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; have : q = p := Prod.ext h1 h2; rw [← this]; exact hq
  · right; have : q = (p.2, p.1) := Prod.ext h1 h2; rw [← this]; exact hq

-- Finite gluing boundary adjacency lemmas (discharged in kernel by `decide`!)
private theorem bridge_L_adj :
    evenSubsets4.all (fun sL =>
      ([0, 1, 2, 3] : List Nat).all fun a =>
        (sideVerts sL).all fun eL =>
          (midVerts sL 0).all fun eM =>
            if sideOkEnd sL a eL && canAttachL sL a eM then
              f14AdjBool (sideToF14L eL) (midToF14 eM)
            else true) = true := by decide

private theorem bridge_R_adj :
    evenSubsets4.all (fun sR =>
      ([0, 1, 2, 3] : List Nat).all fun a =>
        (sideVerts sR).all fun eR =>
          (midVerts 0 sR).all fun eM =>
            if sideOkEnd sR a eR && canAttachR sR a eM then
              f14AdjBool (sideToF14R eR) (midToF14 eM)
            else true) = true := by decide

private theorem bridge_L_adj_full (sL sR a eL eM : Nat)
    (hL : sL ∈ evenSubsets4) (_hR : sR ∈ evenSubsets4) (ha : a < 4)
    (heL : eL ∈ sideVerts sL) (heM : eM ∈ midVerts sL sR)
    (hok : sideOkEnd sL a eL = true) (hcan : canAttachL sL a eM = true) :
    f14AdjBool (sideToF14L eL) (midToF14 eM) = true := by
  have heM0 : eM ∈ midVerts sL 0 := by
    -- If `eM ∈ midVerts sL sR` and `canAttachL sL a eM = true`, then `eM ∉ {4,5,6,7}` (wait: `midVerts sL 0` CONTAINS ALL of `{4,5,6,7}`!).
    simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter] at heM ⊢
    rcases heM with (h1 | ⟨j, ⟨hj, _⟩, rfl⟩) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨j, ⟨hj, by simp⟩, rfl⟩)
    · exact Or.inr h3
  have h := bridge_L_adj
  rw [List.all_eq_true] at h
  have h1 := h sL hL; rw [List.all_eq_true] at h1
  have h2 := h1 a (by simp; omega); rw [List.all_eq_true] at h2
  have h3 := h2 eL heL; rw [List.all_eq_true] at h3
  have h4 := h3 eM heM0
  simpa [hok, hcan] using h4

private theorem bridge_R_adj_full (sL sR a eR eM : Nat)
    (_hL : sL ∈ evenSubsets4) (hR : sR ∈ evenSubsets4) (ha : a < 4)
    (heR : eR ∈ sideVerts sR) (heM : eM ∈ midVerts sL sR)
    (hok : sideOkEnd sR a eR = true) (hcan : canAttachR sR a eM = true) :
    f14AdjBool (sideToF14R eR) (midToF14 eM) = true := by
  have heM0 : eM ∈ midVerts 0 sR := by
    simp only [midVerts, List.mem_append, List.mem_map, List.mem_filter] at heM ⊢
    rcases heM with (⟨hi, _⟩ | h2) | h3
    · exact Or.inl (Or.inl ⟨hi, by simp⟩)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  have h := bridge_R_adj
  rw [List.all_eq_true] at h
  have h1 := h sR hR; rw [List.all_eq_true] at h1
  have h2 := h1 a (by simp; omega); rw [List.all_eq_true] at h2
  have h3 := h2 eR heR; rw [List.all_eq_true] at h3
  have h4 := h3 eM heM0
  simpa [hok, hcan] using h4

-- Helper: `IsChain` for `flatPairs w` under `adj`, plus exact first/last elements and pair membership
private theorem flatPairs_isChain (adj : Nat → Nat → Bool) (w : List (Nat × Nat))
    (hpair : ∀ p ∈ w, adj p.1 p.2 = true) (hch : checkPairChain adj w = true) :
    List.IsChain (fun x y => adj x y = true) (flatPairs w) := by
  induction w with
  | nil => simp [flatPairs]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [flatPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.isChain_cons_cons.mpr ⟨hpair a List.mem_cons_self, List.isChain_singleton _⟩
    | cons b tl =>
      simp only [checkPairChain, Bool.and_eq_true] at hch
      have hih := ih (fun p hp => hpair p (List.mem_cons_of_mem a hp)) hch.2
      simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append] at hih ⊢
      exact List.isChain_cons_cons.mpr ⟨hpair a List.mem_cons_self,
        List.isChain_cons_cons.mpr ⟨hch.1, hih⟩⟩

private theorem flatPairs_getLast (p0 : Nat × Nat) (rest : List (Nat × Nat)) :
    (flatPairs (p0 :: rest)).getLast (by simp [flatPairs]) = (lastPair p0 rest).2 := by
  induction rest generalizing p0 with
  | nil => simp [flatPairs, lastPair]
  | cons q tl ih =>
    simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append, lastPair]
    rw [List.getLast_cons (by simp), List.getLast_cons (by simp)]
    exact ih q

private theorem isChain_append_of_adj {α : Type*} {R : α → α → Prop}
    (L₁ L₂ : List α) (h1 : L₁ ≠ []) (h2 : L₂ ≠ [])
    (hc1 : List.IsChain R L₁) (hc2 : List.IsChain R L₂)
    (hlink : R (L₁.getLast h1) (L₂.head h2)) :
    List.IsChain R (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact (h1 rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => exact (h2 rfl).elim
      | cons b tl =>
        simp only [List.getLast_singleton, List.head_cons] at hlink
        exact List.isChain_cons_cons.mpr ⟨hlink, hc2⟩
    | cons b tl =>
      rw [List.isChain_cons_cons] at hc1
      simp only [List.cons_append]
      exact List.isChain_cons_cons.mpr ⟨hc1.1, ih (List.cons_ne_nil b tl) hc1.2
        (by simpa [List.getLast_cons (List.cons_ne_nil b tl)] using hlink)⟩

private theorem mem_listEdges_of_pair_in_flatPairs {α : Type*} (f : Nat → α)
    (w : List (Nat × Nat)) (u : α) (L : List α)
    (hsub : ∃ pre suf : List α, u :: L = pre ++ (flatPairs w).map f ++ suf)
    (p : Nat × Nat) (hp : p ∈ w) :
    s(f p.1, f p.2) ∈ listEdges u L := by
  obtain ⟨wa, wb, rfl⟩ := List.append_of_mem hp
  obtain ⟨pre, suf, heq⟩ := hsub
  have hflat : (flatPairs (wa ++ p :: wb)).map f =
      (flatPairs wa).map f ++ [f p.1, f p.2] ++ (flatPairs wb).map f := by
    simp [flatPairs, List.flatMap_append, List.map_append]
  rw [hflat] at heq
  let pre' := pre ++ (flatPairs wa).map f
  let suf' := (flatPairs wb).map f ++ suf
  have heq' : u :: L = pre' ++ f p.1 :: f p.2 :: suf' := by
    simpa [pre', suf', List.append_assoc] using heq
  rw [mem_listEdges_iff]
  refine ⟨pre'.length, by rw [heq']; simp, ?_⟩
  have h1 : (u :: L)[pre'.length]'(by rw [heq']; simp) = f p.1 := by
    simp [heq']
  have h2 : (u :: L)[pre'.length + 1]'(by rw [heq']; simp) = f p.2 := by
    have : pre'.length + 1 < (pre' ++ f p.1 :: f p.2 :: suf').length := by simp
    simp only [heq', List.getElem_append_right (by omega : pre'.length ≤ pre'.length + 1)]
    have : pre'.length + 1 - pre'.length = 1 := by omega
    simp [this]
  rw [h1, h2]

/-- Every non-crossed, non-mirror perfect matching of `L(F_14)` extends to a Hamiltonian cycle. -/
private theorem f14_non_failing_extends (M : (familyGraph 4 4).lineGraph.Subgraph)
    (hpm : M.IsPerfectMatching)
    (hnot_cr : ¬ IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M)
    (hnot_mr : ¬ IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M) :
    HamCycleContains M := by
  let fac := pmEquivEnumFactor ⟨M, hpm⟩
  let sL := fac.1.1.1
  let sR := fac.1.2.1
  have hsL : sL ∈ evenSubsets4 := fac.1.1.2
  have hsR : sR ∈ evenSubsets4 := fac.1.2.2
  have hsL16 : sL < 16 := by simp [evenSubsets4] at hsL; omega
  have hsR16 : sR < 16 := by simp [evenSubsets4] at hsR; omega
  let mL := fac.2.1.1
  let mM := fac.2.2.1.1
  let mR := fac.2.2.2.1
  have hmL : mL ∈ enumMatchings sideAdj (sideVerts sL) := fac.2.1.2
  have hmM : mM ∈ enumMatchings midAdj (midVerts sL sR) := fac.2.2.1.2
  have hmR : mR ∈ enumMatchings sideAdj (sideVerts sR) := fac.2.2.2.2
  have hnot_ex : ¬(sL = 0 ∧ sR = 0 ∧ (mM = crossedMidList ∨ mM = mirrorMidList)) := by
    rintro ⟨h0L, h0R, hcm | hcm⟩
    · exact hnot_cr ((isCrossedForm_iff_factor M hpm).mpr ⟨h0L, h0R, hcm⟩)
    · exact hnot_mr ((isMirrorForm_iff_factor M hpm).mpr ⟨h0L, h0R, hcm⟩)
  obtain ⟨wM, hwM⟩ := exists_midWitness sL sR hsL hsR mM hmM hnot_ex
  -- Extract valid fields of `wM`
  have hwM_copy := hwM
  unfold checkMidWitness at hwM_copy
  cases hs1 : wM.seg1 with
  | nil => rw [hs1] at hwM_copy; simp at hwM_copy
  | cons p1 t1 =>
    cases hs2 : wM.seg2 with
    | nil => rw [hs1, hs2] at hwM_copy; simp at hwM_copy
    | cons p2 t2 =>
      rw [hs1, hs2] at hwM_copy
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwM_copy
      obtain ⟨⟨⟨⟨⟨⟨haL, hbL⟩, hneL⟩, haR⟩, hbR⟩, hneR⟩,
        ⟨⟨⟨⟨⟨⟨hpermM, hch1⟩, hch2⟩, hattLa⟩, hattLb⟩, hattRa⟩, hattRb⟩⟩ := hwM_copy
      obtain ⟨wL, hwL⟩ := exists_sideWitness sL hsL mL hmL wM.aL wM.bL haL hbL hneL
      obtain ⟨wR, hwR⟩ := exists_sideWitness sR hsR mR hmR wM.aR wM.bR haR hbR hneR
      cases hwL_eq : wL with
      | nil => rw [hwL_eq] at hwL; simp [checkSideWitness] at hwL
      | cons qL tL =>
        cases hwR_eq : wR with
        | nil => rw [hwR_eq] at hwR; simp [checkSideWitness] at hwR
        | cons qR tR =>
          rw [hwL_eq] at hwL; rw [hwR_eq] at hwR
          simp only [checkSideWitness, Bool.and_eq_true] at hwL hwR
          obtain ⟨⟨⟨hpermL, hchL⟩, hokLa⟩, hokLb⟩ := hwL
          obtain ⟨⟨⟨hpermR, hchR⟩, hokRa⟩, hokRb⟩ := hwR
          -- Specs of `mL, mM, mR`
          obtain ⟨hinvL, _, hflatL_perm⟩ :=
            mem_enumMatchings_spec sideAdj sideAdj_symm (sideVerts sL) (sideVerts_nodup sL hsL) mL hmL
          obtain ⟨hinvM, _, hflatM_perm⟩ :=
            mem_enumMatchings_spec midAdj midAdj_symm (midVerts sL sR) (midVerts_nodup sL sR hsL hsR) mM hmM
          obtain ⟨hinvR, _, hflatR_perm⟩ :=
            mem_enumMatchings_spec sideAdj sideAdj_symm (sideVerts sR) (sideVerts_nodup sR hsR) mR hmR
          have hndL : (flatPairs mL).Nodup := hflatL_perm.nodup_iff.mpr (sideVerts_nodup sL hsL)
          have hndM : (flatPairs mM).Nodup := hflatM_perm.nodup_iff.mpr (midVerts_nodup sL sR hsL hsR)
          have hndR : (flatPairs mR).Nodup := hflatR_perm.nodup_iff.mpr (sideVerts_nodup sR hsR)
          obtain ⟨hwpL_perm, hwpL_all, hwpL_mem⟩ := orientedPerm_sound mL (qL :: tL) hndL hpermL
          obtain ⟨hwpM_perm, hwpM_all, hwpM_mem⟩ :=
            orientedPerm_sound mM ((p1 :: t1) ++ (p2 :: t2)) hndM hpermM
          obtain ⟨hwpR_perm, hwpR_all, hwpR_mem⟩ := orientedPerm_sound mR (qR :: tR) hndR hpermR
          -- Build the 28-element Nat cyclic list `C_nat`
          let segL := (flatPairs (qL :: tL)).map sideToF14L
          let seg1 := (flatPairs (p1 :: t1)).map midToF14
          let segR := (flatPairs (qR :: tR)).map sideToF14R
          let seg2 := (flatPairs (p2 :: t2)).map midToF14
          let C_nat := segL ++ seg1 ++ segR ++ seg2
          -- Prove `C_nat.Perm (List.range 28)`!
          have hC_perm : C_nat.Perm (List.range 28) := by
            have h1 : segL.Perm ((sideVerts sL).map sideToF14L) :=
              (hwpL_perm.trans hflatL_perm).map sideToF14L
            have h2 : (seg1 ++ seg2).Perm ((midVerts sL sR).map midToF14) := by
              have hflat_app : flatPairs ((p1 :: t1) ++ (p2 :: t2)) =
                  flatPairs (p1 :: t1) ++ flatPairs (p2 :: t2) := by
                simp [flatPairs, List.flatMap_append]
              have h := (hwpM_perm.trans hflatM_perm).map midToF14
              rw [hflat_app, List.map_append] at h
              exact h
            have h3 : segR.Perm ((sideVerts sR).map sideToF14R) :=
              (hwpR_perm.trans hflatR_perm).map sideToF14R
            have hswap : C_nat.Perm (segL ++ (seg1 ++ seg2) ++ segR) := by
              dsimp only [C_nat]
              have hA : (segL ++ seg1 ++ segR ++ seg2) = segL ++ (seg1 ++ (segR ++ seg2)) := by
                simp [List.append_assoc]
              have hB : segL ++ (seg1 ++ seg2) ++ segR = segL ++ (seg1 ++ (seg2 ++ segR)) := by
                simp [List.append_assoc]
              rw [hA, hB]
              exact (List.perm_append_comm.append_left seg1).append_left segL
            exact hswap.trans (((h1.append h2).append h3).trans (partition_f14_perm sL sR hsL hsR))
          have hC_lt28 : ∀ x ∈ C_nat, x < 28 := fun x hx => List.mem_range.mp (hC_perm.mem_iff.mp hx)
          -- Helper: pair endpoints satisfy `adj` and membership
          have hpair_sideL : ∀ p ∈ qL :: tL, sideAdj p.1 p.2 = true := by
            intro p hp
            have hm_adj : ∀ q ∈ mL, sideAdj q.1 q.2 = true := by
              intro q hq
              have hq1 : q.1 ∈ sideVerts sL :=
                hflatL_perm.mem_iff.mp (by simp only [flatPairs, List.mem_flatMap]; exact ⟨q, hq, by simp⟩)
              have heq_q2 : invOfPairs mL q.1 = q.2 := by
                have hnd_q := hndL
                clear hnd_q
                -- From `q ∈ mL` and `(flatPairs mL).Nodup`, `invOfPairs mL q.1 = q.2`!
                have haux : ∀ l : List (Nat × Nat), (flatPairs l).Nodup → ∀ r ∈ l, invOfPairs l r.1 = r.2 := by
                  intro l
                  induction l with
                  | nil => intro _ _ hr; cases hr
                  | cons a tl ihl =>
                    intro hnd' r hr
                    simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd'
                    rcases List.mem_cons.mp hr with rfl | hrt
                    · simp [invOfPairs]
                    · have hr1_mem : r.1 ∈ flatPairs tl := by
                        simp only [flatPairs, List.mem_flatMap]; exact ⟨r, hrt, by simp⟩
                      have hne1 : r.1 ≠ a.1 := fun h => hnd'.1 (List.mem_cons_of_mem a.2 (h ▸ hr1_mem))
                      have hne2 : r.1 ≠ a.2 := fun h => hnd'.2.1 (h ▸ hr1_mem)
                      simp [invOfPairs, beq_false_of_ne hne1, beq_false_of_ne hne2, ihl hnd'.2.2 r hrt]
                exact haux mL hndL q hq
              rw [← heq_q2]; exact (hinvL.1 q.1 hq1).2.1
            rcases hwpL_mem p hp with h1 | h2
            · exact hm_adj p h1
            · rw [sideAdj_symm]; exact hm_adj (p.2, p.1) h2
          have hpair_sideR : ∀ p ∈ qR :: tR, sideAdj p.1 p.2 = true := by
            intro p hp
            have hm_adj : ∀ q ∈ mR, sideAdj q.1 q.2 = true := by
              intro q hq
              have hq1 : q.1 ∈ sideVerts sR :=
                hflatR_perm.mem_iff.mp (by simp only [flatPairs, List.mem_flatMap]; exact ⟨q, hq, by simp⟩)
              have haux : ∀ l : List (Nat × Nat), (flatPairs l).Nodup → ∀ r ∈ l, invOfPairs l r.1 = r.2 := by
                intro l; induction l with
                | nil => intro _ _ hr; cases hr
                | cons a tl ihl =>
                  intro hnd' r hr
                  simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd'
                  rcases List.mem_cons.mp hr with rfl | hrt
                  · simp [invOfPairs]
                  · have hr1_mem : r.1 ∈ flatPairs tl := by
                      simp only [flatPairs, List.mem_flatMap]; exact ⟨r, hrt, by simp⟩
                    have hne1 : r.1 ≠ a.1 := fun h => hnd'.1 (List.mem_cons_of_mem a.2 (h ▸ hr1_mem))
                    have hne2 : r.1 ≠ a.2 := fun h => hnd'.2.1 (h ▸ hr1_mem)
                    simp [invOfPairs, beq_false_of_ne hne1, beq_false_of_ne hne2, ihl hnd'.2.2 r hrt]
              rw [← haux mR hndR q hq]; exact (hinvR.1 q.1 hq1).2.1
            rcases hwpR_mem p hp with h1 | h2
            · exact hm_adj p h1
            · rw [sideAdj_symm]; exact hm_adj (p.2, p.1) h2
          have hpair_mid : ∀ p ∈ (p1 :: t1) ++ (p2 :: t2), midAdj p.1 p.2 = true := by
            intro p hp
            have hm_adj : ∀ q ∈ mM, midAdj q.1 q.2 = true := by
              intro q hq
              have hq1 : q.1 ∈ midVerts sL sR :=
                hflatM_perm.mem_iff.mp (by simp only [flatPairs, List.mem_flatMap]; exact ⟨q, hq, by simp⟩)
              have haux : ∀ l : List (Nat × Nat), (flatPairs l).Nodup → ∀ r ∈ l, invOfPairs l r.1 = r.2 := by
                intro l; induction l with
                | nil => intro _ _ hr; cases hr
                | cons a tl ihl =>
                  intro hnd' r hr
                  simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd'
                  rcases List.mem_cons.mp hr with rfl | hrt
                  · simp [invOfPairs]
                  · have hr1_mem : r.1 ∈ flatPairs tl := by
                      simp only [flatPairs, List.mem_flatMap]; exact ⟨r, hrt, by simp⟩
                    have hne1 : r.1 ≠ a.1 := fun h => hnd'.1 (List.mem_cons_of_mem a.2 (h ▸ hr1_mem))
                    have hne2 : r.1 ≠ a.2 := fun h => hnd'.2.1 (h ▸ hr1_mem)
                    simp [invOfPairs, beq_false_of_ne hne1, beq_false_of_ne hne2, ihl hnd'.2.2 r hrt]
              rw [← haux mM hndM q hq]; exact (hinvM.1 q.1 hq1).2.1
            rcases hwpM_mem p hp with h1 | h2
            · exact hm_adj p h1
            · rw [midAdj_symm]; exact hm_adj (p.2, p.1) h2
          -- Lift `List.IsChain` to `f14AdjBool` for each of the 4 segments
          have hmap_chain : ∀ {f : Nat → Nat} {R : Nat → Nat → Prop} (l : List Nat),
              List.IsChain R l → (∀ a b, a ∈ l → b ∈ l → R a b → f14AdjBool (f a) (f b) = true) →
              List.IsChain (fun x y => f14AdjBool x y = true) (l.map f) := by
            intro f R l
            induction l with
            | nil => intro _ _; simp
            | cons a rest ih =>
              cases rest with
              | nil => intro _ _; simp
              | cons b tl =>
                intro hc himp
                rw [List.isChain_cons_cons] at hc
                simp only [List.map_cons, List.isChain_cons_cons]
                refine ⟨himp a b List.mem_cons_self (List.mem_cons_of_mem a List.mem_cons_self) hc.1,
                  ih hc.2 (fun x y hx hy hr => himp x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hr)⟩
          have hcL : List.IsChain (fun x y => f14AdjBool x y = true) segL := by
            apply hmap_chain _ (flatPairs_isChain sideAdj (qL :: tL) hpair_sideL hchL)
            intro a b ha hb hr
            have ha' : a ∈ sideVerts sL := hflatL_perm.mem_iff.mp (hwpL_perm.mem_iff.mp ha)
            have hb' : b ∈ sideVerts sL := hflatL_perm.mem_iff.mp (hwpL_perm.mem_iff.mp hb)
            exact sideAdj_to_f14L ⟨a, (sideL_bounds ⟨sL, hsL16⟩ a ha').1⟩
              ⟨b, (sideL_bounds ⟨sL, hsL16⟩ b hb').1⟩ hr
          have hc1 : List.IsChain (fun x y => f14AdjBool x y = true) seg1 := by
            apply hmap_chain _ (flatPairs_isChain midAdj (p1 :: t1)
              (fun p hp => hpair_mid p (List.mem_append_left _ hp)) hch1)
            intro a b ha hb hr
            have ha' : a ∈ midVerts sL sR := hflatM_perm.mem_iff.mp (hwpM_perm.mem_iff.mp
              (by simp only [flatPairs, List.flatMap_append, List.mem_append]; exact Or.inl ha))
            have hb' : b ∈ midVerts sL sR := hflatM_perm.mem_iff.mp (hwpM_perm.mem_iff.mp
              (by simp only [flatPairs, List.flatMap_append, List.mem_append]; exact Or.inl hb))
            exact midAdj_to_f14 ⟨a, (mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ a ha').1⟩
              ⟨b, (mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ b hb').1⟩ hr
          have hcR : List.IsChain (fun x y => f14AdjBool x y = true) segR := by
            apply hmap_chain _ (flatPairs_isChain sideAdj (qR :: tR) hpair_sideR hchR)
            intro a b ha hb hr
            have ha' : a ∈ sideVerts sR := hflatR_perm.mem_iff.mp (hwpR_perm.mem_iff.mp ha)
            have hb' : b ∈ sideVerts sR := hflatR_perm.mem_iff.mp (hwpR_perm.mem_iff.mp hb)
            exact sideAdj_to_f14R ⟨a, (sideR_bounds ⟨sR, hsR16⟩ a ha').1⟩
              ⟨b, (sideR_bounds ⟨sR, hsR16⟩ b hb').1⟩ hr
          have hc2 : List.IsChain (fun x y => f14AdjBool x y = true) seg2 := by
            apply hmap_chain _ (flatPairs_isChain midAdj (p2 :: t2)
              (fun p hp => hpair_mid p (List.mem_append_right _ hp)) hch2)
            intro a b ha hb hr
            have ha' : a ∈ midVerts sL sR := hflatM_perm.mem_iff.mp (hwpM_perm.mem_iff.mp
              (by simp only [flatPairs, List.flatMap_append, List.mem_append]; exact Or.inr ha))
            have hb' : b ∈ midVerts sL sR := hflatM_perm.mem_iff.mp (hwpM_perm.mem_iff.mp
              (by simp only [flatPairs, List.flatMap_append, List.mem_append]; exact Or.inr hb))
            exact midAdj_to_f14 ⟨a, (mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ a ha').1⟩
              ⟨b, (mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ b hb').1⟩ hr
          -- 4 boundary links: `segL.last → seg1.head`, `seg1.last → segR.head`, `segR.last → seg2.head`, `seg2.last → segL.head`
          have hsegL_ne : segL ≠ [] := by simp [segL, flatPairs]
          have hseg1_ne : seg1 ≠ [] := by simp [seg1, flatPairs]
          have hsegR_ne : segR ≠ [] := by simp [segR, flatPairs]
          have hseg2_ne : seg2 ≠ [] := by simp [seg2, flatPairs]
          have hlink_L1 : f14AdjBool (segL.getLast hsegL_ne) (seg1.head hseg1_ne) = true := by
            have hlast : segL.getLast hsegL_ne = sideToF14L (lastPair qL tL).2 := by
              simp only [segL, List.getLast_map, flatPairs_getLast]
            have hhd : seg1.head hseg1_ne = midToF14 p1.1 := by simp [seg1, flatPairs]
            rw [hlast, hhd]
            have heL : (lastPair qL tL).2 ∈ sideVerts sL := by
              rw [← hflatL_perm.mem_iff, ← hwpL_perm.mem_iff, ← flatPairs_getLast]
              exact List.getLast_mem _
            have heM : p1.1 ∈ midVerts sL sR := by
              rw [← hflatM_perm.mem_iff, ← hwpM_perm.mem_iff]
              simp [flatPairs]
            exact bridge_L_adj_full sL sR wM.bL _ _ hsL hsR hbL heL heM hokLb hattLb
          have hlink_1R : f14AdjBool (seg1.getLast hseg1_ne) (segR.head hsegR_ne) = true := by
            have hlast : seg1.getLast hseg1_ne = midToF14 (lastPair p1 t1).2 := by
              simp only [seg1, List.getLast_map, flatPairs_getLast]
            have hhd : segR.head hsegR_ne = sideToF14R qR.1 := by simp [segR, flatPairs]
            rw [hlast, hhd, f14AdjBool_symm]
            have heR : qR.1 ∈ sideVerts sR := by
              rw [← hflatR_perm.mem_iff, ← hwpR_perm.mem_iff]
              simp [flatPairs]
            have heM : (lastPair p1 t1).2 ∈ midVerts sL sR := by
              rw [← hflatM_perm.mem_iff, ← hwpM_perm.mem_iff]
              simp only [flatPairs, List.flatMap_append, List.mem_append]
              left; rw [← flatPairs_getLast]; exact List.getLast_mem _
            exact bridge_R_adj_full sL sR wM.aR _ _ hsL hsR haR heR heM hokRa hattRa
          have hlink_R2 : f14AdjBool (segR.getLast hsegR_ne) (seg2.head hseg2_ne) = true := by
            have hlast : segR.getLast hsegR_ne = sideToF14R (lastPair qR tR).2 := by
              simp only [segR, List.getLast_map, flatPairs_getLast]
            have hhd : seg2.head hseg2_ne = midToF14 p2.1 := by simp [seg2, flatPairs]
            rw [hlast, hhd]
            have heR : (lastPair qR tR).2 ∈ sideVerts sR := by
              rw [← hflatR_perm.mem_iff, ← hwpR_perm.mem_iff, ← flatPairs_getLast]
              exact List.getLast_mem _
            have heM : p2.1 ∈ midVerts sL sR := by
              rw [← hflatM_perm.mem_iff, ← hwpM_perm.mem_iff]
              simp [flatPairs]
            exact bridge_R_adj_full sL sR wM.bR _ _ hsL hsR hbR heR heM hokRb hattRb
          have hlink_2L : f14AdjBool (seg2.getLast hseg2_ne) (segL.head hsegL_ne) = true := by
            have hlast : seg2.getLast hseg2_ne = midToF14 (lastPair p2 t2).2 := by
              simp only [seg2, List.getLast_map, flatPairs_getLast]
            have hhd : segL.head hsegL_ne = sideToF14L qL.1 := by simp [segL, flatPairs]
            rw [hlast, hhd, f14AdjBool_symm]
            have heL : qL.1 ∈ sideVerts sL := by
              rw [← hflatL_perm.mem_iff, ← hwpL_perm.mem_iff]
              simp [flatPairs]
            have heM : (lastPair p2 t2).2 ∈ midVerts sL sR := by
              rw [← hflatM_perm.mem_iff, ← hwpM_perm.mem_iff]
              simp only [flatPairs, List.flatMap_append, List.mem_append]
              right; rw [← flatPairs_getLast]; exact List.getLast_mem _
            exact bridge_L_adj_full sL sR wM.aL _ _ hsL hsR haL heL heM hokLa hattLa
          -- Combine all 4 segments + closing edge into a cyclic `IsChain`
          have hC_ne : C_nat ≠ [] := by simp [C_nat, hsegL_ne]
          have hC_chain : List.IsChain (fun x y => f14AdjBool x y = true) (C_nat ++ [C_nat.head hC_ne]) := by
            have hcL1 : List.IsChain (fun x y => f14AdjBool x y = true) (segL ++ seg1) :=
              isChain_append_of_adj segL seg1 hsegL_ne hseg1_ne hcL hc1 hlink_L1
            have hcL1R : List.IsChain (fun x y => f14AdjBool x y = true) ((segL ++ seg1) ++ segR) :=
              isChain_append_of_adj (segL ++ seg1) segR (by simp [hsegL_ne]) hsegR_ne hcL1 hcR
                (by rw [List.getLast_append_of_ne_nil _ hseg1_ne]; exact hlink_1R)
            have hcAll : List.IsChain (fun x y => f14AdjBool x y = true) C_nat :=
              isChain_append_of_adj ((segL ++ seg1) ++ segR) seg2 (by simp [hsegL_ne]) hseg2_ne hcL1R hc2
                (by rw [List.getLast_append_of_ne_nil _ hsegR_ne]; exact hlink_R2)
            refine isChain_append_of_adj C_nat [C_nat.head hC_ne] hC_ne (List.cons_ne_nil _ _) hcAll
              (List.isChain_singleton _) ?_
            have hlastC : C_nat.getLast hC_ne = seg2.getLast hseg2_ne := by
              dsimp only [C_nat]
              exact List.getLast_append_of_ne_nil _ hseg2_ne
            have hhdC : C_nat.head hC_ne = segL.head hsegL_ne := by
              have hC_right : C_nat = segL ++ (seg1 ++ segR ++ seg2) := by simp [C_nat, List.append_assoc]
              simp only [hC_right, List.head_append_of_ne_nil hsegL_ne]
            simpa [hlastC, hhdC] using hlink_2L
          -- Map `C_nat` to `(familyGraph 4 4).edgeSet` via `toEdge : Nat → (familyGraph 4 4).edgeSet`
          let toEdge : Nat → (familyGraph 4 4).edgeSet := fun n =>
            if hn : n < 28 then f14EdgeEquiv ⟨n, hn⟩ else f14EdgeEquiv ⟨0, by omega⟩
          let C_edge := C_nat.map toEdge
          have hCe_ne : C_edge ≠ [] := by simp [C_edge, hC_ne]
          let u0 := C_edge.head hCe_ne
          let L0 := C_edge.tail
          have hcons : u0 :: L0 = C_edge := List.cons_head_tail hCe_ne
          have hCe_chain : List.IsChain (familyGraph 4 4).lineGraph.Adj (u0 :: (L0 ++ [u0])) := by
            have heq_l : u0 :: (L0 ++ [u0]) = (C_nat ++ [C_nat.head hC_ne]).map toEdge := by
              rw [← List.cons_append, hcons, List.map_append, List.map_singleton]
              simp only [u0, C_edge, List.head_map]
            rw [heq_l]
            have haux : ∀ l : List Nat, (∀ x ∈ l, x < 28) →
                List.IsChain (fun x y => f14AdjBool x y = true) l →
                List.IsChain (familyGraph 4 4).lineGraph.Adj (l.map toEdge) := by
              intro l
              induction l with
              | nil => intro _ _; simp
              | cons a rest ih =>
                cases rest with
                | nil => intro _ _; simp
                | cons b tl =>
                  intro hlt hc
                  rw [List.isChain_cons_cons] at hc
                  simp only [List.map_cons, List.isChain_cons_cons]
                  have ha : a < 28 := hlt a List.mem_cons_self
                  have hb : b < 28 := hlt b (List.mem_cons_of_mem a List.mem_cons_self)
                  refine ⟨?_, ih (fun x hx => hlt x (List.mem_cons_of_mem a hx)) hc.2⟩
                  simp only [toEdge, ha, hb, ↓reduceDIte]
                  exact (f14Adj_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr hc.1
            apply haux _ (fun x hx => ?_) hC_chain
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hC_lt28 x hx
            · exact hC_lt28 _ (List.head_mem hC_ne)
          have hCe_nodup : (u0 :: L0).Nodup := by
            rw [hcons]
            have hndC : C_nat.Nodup := hC_perm.nodup_iff.mpr List.nodup_range
            refine hndC.map_on fun a ha b hb hab => ?_
            have ha' := hC_lt28 a ha
            have hb' := hC_lt28 b hb
            simp only [toEdge, ha', hb', ↓reduceDIte] at hab
            exact congrArg Fin.val (f14EdgeEquiv.injective hab)
          have hCe_mem : ∀ e : (familyGraph 4 4).edgeSet, e ∈ u0 :: L0 := by
            intro e
            rw [hcons, List.mem_map]
            let i := f14EdgeEquiv.symm e
            refine ⟨i.val, hC_perm.mem_iff.mpr (List.mem_range.mpr i.isLt), ?_⟩
            simp [toEdge, i.isLt, i]
          have hL0_len : 2 ≤ L0.length := by
            have h1 : (u0 :: L0).length = 28 := by rw [hcons, List.length_map, hC_perm.length_eq, List.length_range]
            simp at h1; omega
          let p := closedWalkOfList u0 L0 hCe_chain
          have hp_hc : p.IsHamiltonianCycle :=
            closedWalkOfList_isHamiltonianCycle u0 L0 hL0_len hCe_chain hCe_nodup hCe_mem
          refine ⟨u0, p, hp_hc, ?_⟩
          -- Show `M.edgeSet ⊆ p.edgeSet`: every `M`-edge belongs to `mL`, `mM`, or `mR`,
          -- hence appears as a consecutive pair in `segL`, `seg1 ++ seg2`, or `segR`!
          intro e he
          induction e using Sym2.ind with | _ e₁ e₂ =>
          rw [Subgraph.mem_edgeSet] at he
          let a := f14EdgeEquiv.symm e₁
          let b := f14EdgeEquiv.symm e₂
          have he₁ : e₁ = f14EdgeEquiv a := (Equiv.apply_symm_apply _ _).symm
          have he₂ : e₂ = f14EdgeEquiv b := (Equiv.apply_symm_apply _ _).symm
          rw [he₁, he₂] at he ⊢
          have hσ_ab : (pmEquivF14Inv ⟨M, hpm⟩).1 a.val = b.val := (pm_adj_iff_inv M hpm a b).mp he
          -- Relate `(a.val, b.val)` to a pair in `qL :: tL`, `(p1 :: t1) ++ (p2 :: t2)`, or `qR :: tR`!
          have hpair_in_inv : ∀ (adj' : Nat → Nat → Bool) (hsym' : ∀ x y, adj' x y = adj' y x)
              (vs' : List Nat) (hnd' : vs'.Nodup) (m' : List (Nat × Nat))
              (hm' : m' ∈ enumMatchings adj' vs') (x y : Nat),
              x ∈ vs' → invOfPairs m' x = y → (x, y) ∈ m' ∨ (y, x) ∈ m' := by
            intro adj' hsym' vs' hnd' m' hm' x y hx hxy
            have hpm' := (mem_enumMatchings_spec adj' hsym' vs' hnd' m' hm').2.2
            have hnd_m' := hpm'.nodup_iff.mpr hnd'
            have hx_flat : x ∈ flatPairs m' := hpm'.mem_iff.mpr hx
            simp only [flatPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx_flat
            obtain ⟨q, hq, hx_q⟩ := hx_flat
            have haux : ∀ l : List (Nat × Nat), (flatPairs l).Nodup → ∀ r ∈ l,
                invOfPairs l r.1 = r.2 ∧ invOfPairs l r.2 = r.1 := by
              intro l; induction l with
              | nil => intro _ _ hr; cases hr
              | cons c tl ihl =>
                intro hnd'' r hr
                simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd''
                have hcne : c.1 ≠ c.2 := fun h => hnd''.1 (h ▸ List.mem_cons_self)
                rcases List.mem_cons.mp hr with rfl | hrt
                · simp [invOfPairs, beq_false_of_ne hcne.symm]
                · have hr1_mem : r.1 ∈ flatPairs tl := by
                    simp only [flatPairs, List.mem_flatMap]; exact ⟨r, hrt, by simp⟩
                  have hr2_mem : r.2 ∈ flatPairs tl := by
                    simp only [flatPairs, List.mem_flatMap]; exact ⟨r, hrt, by simp⟩
                  have h11 : r.1 ≠ c.1 := fun h => hnd''.1 (List.mem_cons_of_mem c.2 (h ▸ hr1_mem))
                  have h12 : r.1 ≠ c.2 := fun h => hnd''.2.1 (h ▸ hr1_mem)
                  have h21 : r.2 ≠ c.1 := fun h => hnd''.1 (List.mem_cons_of_mem c.2 (h ▸ hr2_mem))
                  have h22 : r.2 ≠ c.2 := fun h => hnd''.2.1 (h ▸ hr2_mem)
                  simp [invOfPairs, beq_false_of_ne h11, beq_false_of_ne h12,
                    beq_false_of_ne h21, beq_false_of_ne h22, ihl hnd''.2.2 r hrt]
            obtain ⟨h1, h2⟩ := haux m' hnd_m' q hq
            rcases hx_q with rfl | rfl
            · left; rw [← hxy, h1]; exact hq
            · right; rw [← hxy, h2]; exact hq
          have hσ_eq : (pmEquivF14Inv ⟨M, hpm⟩).1 =
              (combineInv (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1
                (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.1
                (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1
                (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.2).1 :=
            congrArg Subtype.val (f14InvEquivFactor.left_inv (pmEquivF14Inv ⟨M, hpm⟩)).symm
          have hτL_eq : (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.1.1 = invOfPairs mL :=
            (canonMatch_mem_enumMatchings sideAdj sideAdj_irrefl (sideVerts sL) (sideVerts_nodup sL hsL) _
              (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.1.2).2.symm
          have hτM_eq : (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.1 = invOfPairs mM :=
            (canonMatch_mem_enumMatchings midAdj midAdj_irrefl (midVerts sL sR) (midVerts_nodup sL sR hsL hsR) _
              (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.1.2).2.symm
          have hτR_eq : (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.2.1 = invOfPairs mR :=
            (canonMatch_mem_enumMatchings sideAdj sideAdj_irrefl (sideVerts sR) (sideVerts_nodup sR hsR) _
              (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).2.2.2.2).2.symm
          -- Membership in `p.edgeSet` reduces to `listEdges u0 (L0 ++ [u0])`
          rw [Walk.mem_edgeSet, closedWalkOfList_edges]
          have hpart := (partition_f14_perm sL sR hsL hsR).mem_iff.mpr (List.mem_range.mpr a.isLt)
          have hnd_part := (partition_f14_perm sL sR hsL hsR).nodup_iff.mpr List.nodup_range
          simp only [List.mem_append] at hpart
          rcases hpart with (haL' | haM') | haR'
          · -- Left side pair
            obtain ⟨x, hx, hxa⟩ := List.mem_map.mp haL'
            have hbdx := sideL_bounds ⟨sL, hsL16⟩ x hx
            have hσx : b.val = sideToF14L (invOfPairs mL x) := by
              rw [← hσ_ab, hσ_eq]
              dsimp only [combineInv]
              simp only [show (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1.1.1 = sL from rfl,
                haL', ↓reduceIte]
              rw [← hxa, hbdx.2.1, hbdx.2.2, hτL_eq]
            have hmem_mL := hpair_in_inv sideAdj sideAdj_symm (sideVerts sL) (sideVerts_nodup sL hsL) mL hmL
              x (invOfPairs mL x) hx rfl
            have hmem_wL : (x, invOfPairs mL x) ∈ qL :: tL ∨ (invOfPairs mL x, x) ∈ qL :: tL := by
              rcases hmem_mL with h1 | h2
              · exact hwpL_all _ h1
              · rcases hwpL_all _ h2 with h | h
                · exact Or.inr h
                · exact Or.inl h
            have hsubL : ∃ pre suf, u0 :: (L0 ++ [u0]) =
                pre ++ (flatPairs (qL :: tL)).map (toEdge ∘ sideToF14L) ++ suf := by
              refine ⟨[], (seg1 ++ segR ++ seg2).map toEdge ++ [u0], ?_⟩
              rw [← List.cons_append, hcons]
              simp [C_edge, C_nat, segL, List.map_map, List.append_assoc]
            have hto_a : toEdge (sideToF14L x) = f14EdgeEquiv a := by
              simp only [hxa, toEdge, a.isLt, ↓reduceDIte]
            have hto_b : toEdge (sideToF14L (invOfPairs mL x)) = f14EdgeEquiv b := by
              simp only [← hσx, toEdge, b.isLt, ↓reduceDIte]
            rcases hmem_wL with hp | hp
            · have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ sideToF14L) (qL :: tL) u0 (L0 ++ [u0]) hsubL _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem
            · rw [Sym2.eq_swap]
              have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ sideToF14L) (qL :: tL) u0 (L0 ++ [u0]) hsubL _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem
          · -- Middle pair (in `p1 :: t1` or `p2 :: t2`)
            have hnotL : a.val ∉ (sideVerts sL).map sideToF14L := by
              have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd_part).1).2.2
              intro h; exact h1 _ h _ haM' rfl
            obtain ⟨x, hx, hxa⟩ := List.mem_map.mp haM'
            have hbdx := mid_bounds ⟨sL, hsL16⟩ ⟨sR, hsR16⟩ x hx
            have hσx : b.val = midToF14 (invOfPairs mM x) := by
              rw [← hσ_ab, hσ_eq]
              dsimp only [combineInv]
              simp only [show (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1.1.1 = sL from rfl,
                show (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1.2.1 = sR from rfl,
                hnotL, haM', ↓reduceIte]
              rw [← hxa, hbdx.2.2.2, hτM_eq]
            have hmem_mM := hpair_in_inv midAdj midAdj_symm (midVerts sL sR) (midVerts_nodup sL sR hsL hsR)
              mM hmM x (invOfPairs mM x) hx rfl
            have hmem_wM : (x, invOfPairs mM x) ∈ (p1 :: t1) ++ (p2 :: t2) ∨
                (invOfPairs mM x, x) ∈ (p1 :: t1) ++ (p2 :: t2) := by
              rcases hmem_mM with h1 | h2
              · exact hwpM_all _ h1
              · rcases hwpM_all _ h2 with h | h
                · exact Or.inr h
                · exact Or.inl h
            have hsub1 : ∃ pre suf, u0 :: (L0 ++ [u0]) =
                pre ++ (flatPairs (p1 :: t1)).map (toEdge ∘ midToF14) ++ suf := by
              refine ⟨segL.map toEdge, (segR ++ seg2).map toEdge ++ [u0], ?_⟩
              rw [← List.cons_append, hcons]
              simp [C_edge, C_nat, seg1, List.map_map, List.append_assoc]
            have hsub2 : ∃ pre suf, u0 :: (L0 ++ [u0]) =
                pre ++ (flatPairs (p2 :: t2)).map (toEdge ∘ midToF14) ++ suf := by
              refine ⟨(segL ++ seg1 ++ segR).map toEdge, [u0], ?_⟩
              rw [← List.cons_append, hcons]
              simp [C_edge, C_nat, seg2, List.map_map, List.append_assoc]
            have hto_a : toEdge (midToF14 x) = f14EdgeEquiv a := by
              simp only [hxa, toEdge, a.isLt, ↓reduceDIte]
            have hto_b : toEdge (midToF14 (invOfPairs mM x)) = f14EdgeEquiv b := by
              simp only [← hσx, toEdge, b.isLt, ↓reduceDIte]
            simp only [List.mem_append] at hmem_wM
            rcases hmem_wM with (hp | hp) | (hp | hp)
            · have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ midToF14) (p1 :: t1) u0 (L0 ++ [u0]) hsub1 _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem
            · have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ midToF14) (p2 :: t2) u0 (L0 ++ [u0]) hsub2 _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem
            · rw [Sym2.eq_swap]
              have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ midToF14) (p1 :: t1) u0 (L0 ++ [u0]) hsub1 _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem
            · rw [Sym2.eq_swap]
              have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ midToF14) (p2 :: t2) u0 (L0 ++ [u0]) hsub2 _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem
          · -- Right side pair
            have hnotL : a.val ∉ (sideVerts sL).map sideToF14L := by
              have h1 := (List.nodup_append.mp hnd_part).2.2
              intro h; exact h1 _ (List.mem_append_left _ h) _ haR' rfl
            have hnotM : a.val ∉ (midVerts sL sR).map midToF14 := by
              have h1 := (List.nodup_append.mp hnd_part).2.2
              intro h; exact h1 _ (List.mem_append_right _ h) _ haR' rfl
            obtain ⟨x, hx, hxa⟩ := List.mem_map.mp haR'
            have hbdx := sideR_bounds ⟨sR, hsR16⟩ x hx
            have hσx : b.val = sideToF14R (invOfPairs mR x) := by
              rw [← hσ_ab, hσ_eq]
              dsimp only [combineInv]
              simp only [show (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1.1.1 = sL from rfl,
                show (f14InvEquivFactor (pmEquivF14Inv ⟨M, hpm⟩)).1.2.1 = sR from rfl,
                hnotL, hnotM, haR', ↓reduceIte]
              rw [← hxa, hbdx.2.2.2, hτR_eq]
            have hmem_mR := hpair_in_inv sideAdj sideAdj_symm (sideVerts sR) (sideVerts_nodup sR hsR) mR hmR
              x (invOfPairs mR x) hx rfl
            have hmem_wR : (x, invOfPairs mR x) ∈ qR :: tR ∨ (invOfPairs mR x, x) ∈ qR :: tR := by
              rcases hmem_mR with h1 | h2
              · exact hwpR_all _ h1
              · rcases hwpR_all _ h2 with h | h
                · exact Or.inr h
                · exact Or.inl h
            have hsubR : ∃ pre suf, u0 :: (L0 ++ [u0]) =
                pre ++ (flatPairs (qR :: tR)).map (toEdge ∘ sideToF14R) ++ suf := by
              refine ⟨(segL ++ seg1).map toEdge, seg2.map toEdge ++ [u0], ?_⟩
              rw [← List.cons_append, hcons]
              simp [C_edge, C_nat, segR, List.map_map, List.append_assoc]
            have hto_a : toEdge (sideToF14R x) = f14EdgeEquiv a := by
              simp only [hxa, toEdge, a.isLt, ↓reduceDIte]
            have hto_b : toEdge (sideToF14R (invOfPairs mR x)) = f14EdgeEquiv b := by
              simp only [← hσx, toEdge, b.isLt, ↓reduceDIte]
            rcases hmem_wR with hp | hp
            · have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ sideToF14R) (qR :: tR) u0 (L0 ++ [u0]) hsubR _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem
            · rw [Sym2.eq_swap]
              have hmem := mem_listEdges_of_pair_in_flatPairs (toEdge ∘ sideToF14R) (qR :: tR) u0 (L0 ++ [u0]) hsubR _ hp
              dsimp only [Function.comp_apply] at hmem
              rwa [hto_a, hto_b] at hmem

/-! ## Section 7: Proposition 4 (`prop_f14count`) -/

private theorem card_sum_list_nodup {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f : { x // x ∈ L } → ℕ) (g : α → ℕ) (hfg : ∀ x : { x // x ∈ L }, f x = g x.1) :
    ∑ x : { x // x ∈ L }, f x = (L.map g).sum := by
  have h1 : ∑ x : { x // x ∈ L }, f x = ∑ x ∈ L.toFinset, g x := by
    rw [← Finset.sum_coe_sort L.toFinset g]
    refine Fintype.sum_equiv
      ({ toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
         invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : { x // x ∈ L } ≃ { x // x ∈ L.toFinset })
      f (fun x => g x.1) (fun x => hfg x)
  rw [h1, List.sum_toFinset _ hnd]

private noncomputable def eqFixedMid
    (P : (familyGraph 4 4).lineGraph.Subgraph → Prop)
    (midL : List (Nat × Nat))
    (h0_mem : (0 : Nat) ∈ evenSubsets4)
    (hmid_mem : midL ∈ enumMatchings midAdj (midVerts 0 0))
    (hpm_of : ∀ M, P M → M.IsPerfectMatching)
    (hiff : ∀ M (hpm : M.IsPerfectMatching), P M ↔
      (pmEquivEnumFactor ⟨M, hpm⟩).1.1.1 = 0 ∧
      (pmEquivEnumFactor ⟨M, hpm⟩).1.2.1 = 0 ∧
      (pmEquivEnumFactor ⟨M, hpm⟩).2.2.1.1 = midL) :
    { M : (familyGraph 4 4).lineGraph.Subgraph // P M } ≃
      { m // m ∈ enumMatchings sideAdj (sideVerts 0) } ×
      { m // m ∈ enumMatchings sideAdj (sideVerts 0) } :=
  let s0 : Even4 := ⟨0, h0_mem⟩
  { toFun := fun M =>
      let fac := pmEquivEnumFactor ⟨M.1, hpm_of M.1 M.2⟩
      have h := (hiff M.1 (hpm_of M.1 M.2)).mp M.2
      (⟨fac.2.1.1, by rw [← h.1]; exact fac.2.1.2⟩,
       ⟨fac.2.2.2.1, by rw [← h.2.1]; exact fac.2.2.2.2⟩)
    invFun := fun p =>
      let M := pmEquivEnumFactor.symm ⟨(s0, s0), p.1, ⟨midL, hmid_mem⟩, p.2⟩
      have heq : pmEquivEnumFactor ⟨M.1, M.2⟩ = ⟨(s0, s0), p.1, ⟨midL, hmid_mem⟩, p.2⟩ := by
        rw [Subtype.eta]
        exact pmEquivEnumFactor.apply_symm_apply _
      ⟨M.1, (hiff M.1 M.2).mpr ⟨by rw [heq], by rw [heq], by rw [heq]⟩⟩
    left_inv := fun M => by
      apply Subtype.ext
      dsimp only
      have h := (hiff M.1 (hpm_of M.1 M.2)).mp M.2
      have hfac_aux : ∀ (x : Σ p : Even4 × Even4,
            { m // m ∈ enumMatchings sideAdj (sideVerts p.1.1) } ×
            { m // m ∈ enumMatchings midAdj (midVerts p.1.1 p.2.1) } ×
            { m // m ∈ enumMatchings sideAdj (sideVerts p.2.1) })
          (hx : x.1.1.1 = 0 ∧ x.1.2.1 = 0 ∧ x.2.2.1.1 = midL),
          x = ⟨(s0, s0),
            ⟨x.2.1.1, by dsimp only [s0]; rw [← hx.1]; exact x.2.1.2⟩,
            ⟨midL, hmid_mem⟩,
            ⟨x.2.2.2.1, by dsimp only [s0]; rw [← hx.2.1]; exact x.2.2.2.2⟩⟩ := by
        rintro ⟨⟨a, b⟩, mL, mM, mR⟩ ⟨ha, hb, hm⟩
        have ha' : a = s0 := Subtype.ext ha
        have hb' : b = s0 := Subtype.ext hb
        subst ha' hb'
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext hm) (Subtype.ext rfl))
      have hfac := hfac_aux (pmEquivEnumFactor ⟨M.1, hpm_of M.1 M.2⟩) h
      have hsym := congrArg pmEquivEnumFactor.symm hfac.symm
      rw [Equiv.symm_apply_apply] at hsym
      exact congrArg Subtype.val hsym
    right_inv := fun p => by
      rcases p with ⟨mL, mR⟩
      let M := pmEquivEnumFactor.symm ⟨(s0, s0), mL, ⟨midL, hmid_mem⟩, mR⟩
      have heq : ∀ hpm', pmEquivEnumFactor ⟨M.1, hpm'⟩ = ⟨(s0, s0), mL, ⟨midL, hmid_mem⟩, mR⟩ :=
        fun _ => by rw [Subtype.eta]; exact pmEquivEnumFactor.apply_symm_apply _
      apply Prod.ext
      · apply Subtype.ext
        change (pmEquivEnumFactor ⟨M.1, _⟩).2.1.1 = mL.1
        rw [heq]
      · apply Subtype.ext
        change (pmEquivEnumFactor ⟨M.1, _⟩).2.2.2.1 = mR.1
        rw [heq] }

/-- Proposition 4 (`prop:f14count`): Exact matching count and failing-matching classification
for `F_14 = F(4, 4)`. -/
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
  -- 1. Exact classification of failing matchings
  have hclass : ∀ M : (familyGraph 4 4).lineGraph.Subgraph, M.IsPerfectMatching →
      (¬ HamCycleContains M ↔
        IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M ∨
        IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M) := by
    intro M hpm
    constructor
    · intro hfail
      by_contra hnot
      push Not at hnot
      exact hfail (f14_non_failing_extends M hpm hnot.1 hnot.2)
    · intro hform
      exact lem_middle 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M hform
  -- 2. Total count `= 353,280`
  have htotal : Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph // M.IsPerfectMatching } = 353280 := by
    rw [Nat.card_congr pmEquivEnumFactor, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hpt : ∀ sL : Even4, ∑ sR : Even4,
        Fintype.card { m // m ∈ enumMatchings sideAdj (sideVerts sL.1) } *
        (Fintype.card { m // m ∈ enumMatchings midAdj (midVerts sL.1 sR.1) } *
         Fintype.card { m // m ∈ enumMatchings sideAdj (sideVerts sR.1) }) =
        (evenSubsets4.map fun r =>
          (enumMatchings sideAdj (sideVerts sL.1)).length *
          (enumMatchings midAdj (midVerts sL.1 r)).length *
          (enumMatchings sideAdj (sideVerts r)).length).sum := by
      intro sL
      refine card_sum_list_nodup evenSubsets4 evenSubsets4_nodup _ _ fun sR => ?_
      have h1 : Fintype.card { m // m ∈ enumMatchings sideAdj (sideVerts sL.1) } =
          (enumMatchings sideAdj (sideVerts sL.1)).length := by
        rw [← Nat.card_eq_fintype_card]
        exact card_subtype_mem_nodup (enumMatchings_nodup sideAdj (sideVerts sL.1) (sideVerts_nodup sL.1 sL.2))
      have h2 : Fintype.card { m // m ∈ enumMatchings midAdj (midVerts sL.1 sR.1) } =
          (enumMatchings midAdj (midVerts sL.1 sR.1)).length := by
        rw [← Nat.card_eq_fintype_card]
        exact card_subtype_mem_nodup (enumMatchings_nodup midAdj (midVerts sL.1 sR.1) (midVerts_nodup sL.1 sR.1 sL.2 sR.2))
      have h3 : Fintype.card { m // m ∈ enumMatchings sideAdj (sideVerts sR.1) } =
          (enumMatchings sideAdj (sideVerts sR.1)).length := by
        rw [← Nat.card_eq_fintype_card]
        exact card_subtype_mem_nodup (enumMatchings_nodup sideAdj (sideVerts sR.1) (sideVerts_nodup sR.1 sR.2))
      rw [h1, h2, h3, Nat.mul_assoc]
    rw [card_sum_list_nodup evenSubsets4 evenSubsets4_nodup _
      (fun l => (evenSubsets4.map fun r =>
        (enumMatchings sideAdj (sideVerts l)).length *
        (enumMatchings midAdj (midVerts l r)).length *
        (enumMatchings sideAdj (sideVerts r)).length).sum) hpt]
    exact total_f14_count_exact
  -- 3. Crossed count `= 64`
  have h0_mem : (0 : Nat) ∈ evenSubsets4 := by simp [evenSubsets4]
  have hcr_mem : crossedMidList ∈ enumMatchings midAdj (midVerts 0 0) := by decide
  have hmr_mem : mirrorMidList ∈ enumMatchings midAdj (midVerts 0 0) := by decide
  let eqCrossed := eqFixedMid
    (fun M => IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M)
    crossedMidList h0_mem hcr_mem (fun _ h => h.1) isCrossedForm_iff_factor
  have hcard_cr : Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph //
      IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } = 64 := by
    rw [Nat.card_congr eqCrossed, Nat.card_prod,
      card_subtype_mem_nodup (enumMatchings_nodup sideAdj (sideVerts 0) (sideVerts_nodup 0 h0_mem)),
      sideCount_0_exact]
  -- 4. Mirror count `= 64`
  let eqMirror := eqFixedMid
    (fun M => IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M)
    mirrorMidList h0_mem hmr_mem (fun _ h => h.1) isMirrorForm_iff_factor
  have hcard_mr : Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph //
      IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } = 64 := by
    rw [Nat.card_congr eqMirror, Nat.card_prod,
      card_subtype_mem_nodup (enumMatchings_nodup sideAdj (sideVerts 0) (sideVerts_nodup 0 h0_mem)),
      sideCount_0_exact]
  -- 5. Total failing count `= 64 + 64 = 128` (disjoint sum of crossed and mirror)
  have hdisj_cm : ∀ M, IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M →
      ¬ IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M := by
    intro M hcr hmr
    have h1 := ((isCrossedForm_iff_factor M hcr.1).mp hcr).2.2
    have h2 := ((isMirrorForm_iff_factor M hmr.1).mp hmr).2.2
    have hne : crossedMidList ≠ mirrorMidList := by decide
    exact hne (h1.symm.trans h2)
  classical
  let eqFail : { M : (familyGraph 4 4).lineGraph.Subgraph //
      M.IsPerfectMatching ∧ ¬ HamCycleContains M } ≃
      { M // IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } ⊕
      { M // IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } :=
    { toFun := fun M =>
        if hcr : IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M.1 then
          Sum.inl ⟨M.1, hcr⟩
        else
          Sum.inr ⟨M.1, ((hclass M.1 M.2.1).mp M.2.2).resolve_left hcr⟩
      invFun := fun s =>
        match s with
        | Sum.inl M => ⟨M.1, M.2.1, (hclass M.1 M.2.1).mpr (Or.inl M.2)⟩
        | Sum.inr M => ⟨M.1, M.2.1, (hclass M.1 M.2.1).mpr (Or.inr M.2)⟩
      left_inv := fun M => by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s => by
        cases s with
        | inl M => simp [M.2]
        | inr M =>
          have hncr : ¬ IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M.1 :=
            fun h => hdisj_cm M.1 h M.2
          simp [hncr] }
  have hcard_fail : Nat.card { M : (familyGraph 4 4).lineGraph.Subgraph //
      M.IsPerfectMatching ∧ ¬ HamCycleContains M } = 128 := by
    have : Finite { M // IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } :=
      Finite.of_equiv _ eqCrossed.symm
    have : Finite { M // IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M } :=
      Finite.of_equiv _ eqMirror.symm
    rw [Nat.card_congr eqFail, Nat.card_sum, hcard_cr, hcard_mr]
  exact ⟨htotal, hcard_fail, hcard_cr, hcard_mr, hclass⟩

end LineGraphPerfectMatchings
