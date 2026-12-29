/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.FamilyStructure

/-!
# Failure of Crossed and Mirror Matchings (`LineGraphPerfectMatchings.FamilyFailure`)

Proves:
- `hamCycle_pair_list`: every Hamiltonian cycle of `H` containing a perfect matching `M`
  decomposes (after rotation) into a cyclic list of `M`-matched pairs.
- `lem_run` (Lemma 7): each side (`E_L` and `E_R`) forms one contiguous stretch of any
  Hamiltonian cycle of `L(F(k_L, k_R))` containing a matching of port-block form, beginning and
  ending with the two port pairs and flanked by middle edges at distinct ports.
- `lem_middle` (Lemma 8): no Hamiltonian cycle of `L(F(k_L, k_R))` contains a crossed or mirror
  matching (using `side_stretch_of_two_port_pairs` on both sides and checking the six units
  by `cases isMirror <;> rfl` in `no_six_unit_cycle`).
- `thm_Fn` (Theorem 1): complete assembly of structure and failure for `F(k_L, k_R)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph

/-! ## Cyclic adjacency and pair decomposition of a Hamiltonian cycle containing `M` -/

/-- Rotating a Hamiltonian cycle to `u` moves the prefix before `u` to the end of the
vertex list once the repeated final vertex is omitted. -/
theorem rotate_support_dropLast {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u : V} (p : G.Walk v v) (hp : p.IsHamiltonianCycle)
    (l₁ l₂ : List V) (hsplit : p.support.dropLast = l₁ ++ u :: l₂) :
    (p.rotate u (by
      have hmem : u ∈ p.support.dropLast := by rw [hsplit]; simp
      have happ := support_eq_dropLast_append_singleton p
      rw [happ]; exact List.mem_append_left _ hmem)).support.dropLast =
    u :: l₂ ++ l₁ := by
  have hu : u ∈ p.support := by
    have hmem : u ∈ p.support.dropLast := by rw [hsplit]; simp
    rw [support_eq_dropLast_append_singleton p]; exact List.mem_append_left _ hmem
  have hnd : p.support.dropLast.Nodup := hamCycle_dropLast_nodup hp
  have hnd_split : (l₁ ++ u :: l₂).Nodup := hsplit ▸ hnd
  have hu_not_l1 : u ∉ l₁ := by
    rw [List.nodup_append] at hnd_split
    intro h
    exact hnd_split.2.2 u h u List.mem_cons_self rfl
  -- Check `takeUntil` and `dropUntil` supports via `take_spec` and `support_takeUntil`
  have hsupp : p.support = l₁ ++ u :: (l₂ ++ [v]) := by
    rw [support_eq_dropLast_append_singleton p, hsplit]
    simp [List.append_assoc]
  have hspec : (p.takeUntil u hu).append (p.dropUntil u hu) = p := Walk.take_spec p hu
  have htake_nd : ∀ x ∈ (p.takeUntil u hu).support.dropLast, x ≠ u := by
    intro x hx hxu
    subst x
    have h1 := Walk.count_support_takeUntil_eq_one p hu
    have hlast : (p.takeUntil u hu).support.getLast (Walk.support_ne_nil _) = u :=
      Walk.getLast_support _
    have happ : (p.takeUntil u hu).support = (p.takeUntil u hu).support.dropLast ++ [u] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil _), hlast]
    rw [happ, List.count_append, List.count_singleton_self] at h1
    have hpos : 0 < (p.takeUntil u hu).support.dropLast.count u := List.count_pos_iff.mpr hx
    omega
  -- Compare `p.support = (p.takeUntil u hu).support.dropLast ++ (p.dropUntil u hu).support`
  -- with `p.support = l₁ ++ (u :: (l₂ ++ [v]))`: since `u ∉ l₁`, `u ∉ takeUntil.dropLast`,
  -- and `(p.dropUntil u hu).support` starts with `u`, the two decompositions MUST coincide!
  have hwalk_split : p.support = (p.takeUntil u hu).support.dropLast ++ (p.dropUntil u hu).support := by
    have h1 : p.support = (p.takeUntil u hu).support ++ (p.dropUntil u hu).support.tail :=
      (congrArg Walk.support hspec.symm).trans (Walk.support_append _ _)
    have h2 : (p.takeUntil u hu).support = (p.takeUntil u hu).support.dropLast ++ [u] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil _), Walk.getLast_support]
    have h3 : (p.dropUntil u hu).support = u :: (p.dropUntil u hu).support.tail :=
      support_eq_cons_tail _
    exact h1.trans ((congrArg (· ++ _) h2).trans
      ((List.append_assoc _ _ _).trans (congrArg ((p.takeUntil u hu).support.dropLast ++ ·) h3.symm)))
  have hsplit_uniq : ∀ (a b c d : List V) (x : V),
      x ∉ a → x ∉ c → a ++ x :: b = c ++ x :: d → a = c ∧ b = d := by
    intro a
    induction a with
    | nil =>
      intro b c d x _ hxc heq
      cases c with
      | nil => simp at heq; exact ⟨rfl, heq⟩
      | cons y ys =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact (hxc (heq.1 ▸ List.mem_cons_self)).elim
    | cons y ys ih =>
      intro b c d x hxa hxc heq
      cases c with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact (hxa (heq.1.symm ▸ List.mem_cons_self)).elim
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        have ⟨h1, h2⟩ := ih b zs d x (fun h => hxa (List.mem_cons_of_mem _ h))
          (fun h => hxc (List.mem_cons_of_mem _ h)) hrest
        exact ⟨congrArg (List.cons y) h1, h2⟩
  have hdrop_cons : (p.dropUntil u hu).support = u :: (p.dropUntil u hu).support.tail :=
    support_eq_cons_tail _
  rw [hdrop_cons] at hwalk_split
  obtain ⟨htake_eq, hdrop_tail⟩ := hsplit_uniq _ _ l₁ (l₂ ++ [v]) u
    (fun h => htake_nd u h rfl) hu_not_l1 (hwalk_split.symm.trans hsupp)
  have hrot_supp : (p.rotate u hu).support = (u :: l₂ ++ l₁) ++ [u] := by
    rw [Walk.rotate, Walk.support_append, hdrop_cons, hdrop_tail]
    have htake_full : (p.takeUntil u hu).support = l₁ ++ [u] := by
      conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil _), Walk.getLast_support, htake_eq]
    cases l₁ with
    | nil =>
      have huv : v = u := by
        have h1 := support_eq_cons_tail (p.takeUntil u hu)
        rw [htake_full] at h1
        simp only [List.nil_append, List.cons.injEq] at h1
        exact h1.1.symm
      rw [htake_full, huv]; simp
    | cons w ws =>
      have hwv : w = v := by
        have h1 := support_eq_cons_tail (p.takeUntil u hu)
        rw [htake_full] at h1
        simp only [List.cons_append, List.cons.injEq] at h1
        exact h1.1
      rw [htake_full, hwv]
      simp [List.append_assoc]
  have h3 : (p.rotate u hu).support.dropLast ++ [u] = (u :: l₂ ++ l₁) ++ [u] := by
    rw [← support_eq_dropLast_append_singleton (p.rotate u hu), hrot_supp]
  exact List.append_inj_left' h3 rfl

/-- If `s(a, b) ∈ p.edgeSet` for a Hamiltonian cycle `p : H.Walk v v`, then `a` and `b`
are cyclically adjacent in `p.support.dropLast`. -/
theorem mem_edgeSet_iff_cycAdj {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {v : W} (p : H.Walk v v) (hp : p.IsHamiltonianCycle) (a b : W) :
    s(a, b) ∈ p.edgeSet ↔
      let L := p.support.dropLast
      ∃ (i : ℕ) (hi : i < L.length),
        let j := (i + 1) % L.length
        have hj : j < L.length := Nat.mod_lt _ (by omega)
        (L[i]'hi = a ∧ L[j]'hj = b) ∨ (L[i]'hi = b ∧ L[j]'hj = a) := by
  dsimp only
  set L := p.support.dropLast with hL_def
  have hlen_pos : 0 < L.length := by
    have h := congrArg List.length (support_eq_dropLast_append_singleton p)
    simp only [List.length_append, List.length_singleton, Walk.length_support] at h
    have h3 := hp.isCycle.three_le_length
    rw [← hL_def] at h
    omega
  -- Relate `p.edges` to adjacent pairs in `p.support = L ++ [v]`
  have hedges_supp : ∀ {x y : W} (w : H.Walk x y) (e : Sym2 W),
      e ∈ w.edges ↔
        ∃ (i : ℕ) (hi : i + 1 < w.support.length),
          e = s(w.support[i]'(by omega), w.support[i + 1]'hi) := by
    intro x y w e
    induction w with
    | nil => simp
    | @cons x₁ x₂ x₃ h₁₂ rest ih =>
      simp only [Walk.edges_cons, List.mem_cons, Walk.support_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · refine ⟨0, by simp, ?_⟩
          have hhd := support_eq_cons_tail rest
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [List.getElem_of_eq hhd _]; rfl
        · exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, rfl⟩
      · rintro ⟨i, hi, he⟩
        cases i with
        | zero =>
          left
          have hhd := support_eq_cons_tail rest
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
          rw [List.getElem_of_eq hhd _] at he
          exact he
        | succ j =>
          right
          exact ⟨j, by simpa using Nat.lt_of_succ_lt_succ hi, by simpa using he⟩
  rw [Walk.mem_edgeSet, hedges_supp]
  have hsupp : p.support = L ++ [v] := support_eq_dropLast_append_singleton p
  have hL0 : L[0]'hlen_pos = v := by
    have h1 := congrArg (fun l => l[0]?) hsupp
    rw [support_eq_cons_tail p, List.getElem?_cons_zero,
      List.getElem?_append_left hlen_pos, List.getElem?_eq_getElem hlen_pos] at h1
    exact (Option.some.inj h1).symm
  constructor
  · rintro ⟨i, hi, heq⟩
    have hi_lt : i < L.length := by
      have hlen := congrArg List.length hsupp
      simp only [List.length_append, List.length_singleton] at hlen; omega
    refine ⟨i, hi_lt, ?_⟩
    have hleft : p.support[i]'(by omega) = L[i]'hi_lt := by
      simp [hsupp, List.getElem_append_left hi_lt]
    have hright : p.support[i + 1]'hi = L[(i + 1) % L.length]'(Nat.mod_lt _ hlen_pos) := by
      by_cases hlast : i + 1 = L.length
      · have hmod : (i + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
        simp only [hsupp, hlast, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton]
        simpa [hmod] using hL0.symm
      · have hlt : i + 1 < L.length := by omega
        have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
        simp only [hsupp, List.getElem_append_left hlt, hmod]
    rw [hleft, hright, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro ⟨i, hi, hcas⟩
    have hiL : i < L.length := hi
    change (L[i]'hiL = a ∧ L[(i + 1) % L.length]'(Nat.mod_lt _ hlen_pos) = b) ∨
      (L[i]'hiL = b ∧ L[(i + 1) % L.length]'(Nat.mod_lt _ hlen_pos) = a) at hcas
    have hi_supp : i + 1 < p.support.length := by
      have hlen := congrArg List.length hsupp
      simp only [List.length_append, List.length_singleton] at hlen; omega
    refine ⟨i, hi_supp, ?_⟩
    have hleft : p.support[i]'(by omega) = L[i]'hiL := by
      simp [hsupp, List.getElem_append_left hiL]
    have hright : p.support[i + 1]'hi_supp = L[(i + 1) % L.length]'(Nat.mod_lt _ hlen_pos) := by
      by_cases hlast : i + 1 = L.length
      · have hmod : (i + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
        simp only [hsupp, hlast, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton]
        simpa [hmod] using hL0.symm
      · have hlt : i + 1 < L.length := by omega
        have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
        simp only [hsupp, List.getElem_append_left hlt, hmod]
    rw [hleft, hright]
    rcases hcas with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-- If `a` is adjacent to `b` in a Hamiltonian cycle `p` with `L := p.support.dropLast` and
`L[i] = a`, then `b` is either `L[(i + 1) % L.length]` or `L[(i + L.length - 1) % L.length]`. -/
theorem cycAdj_neighbors {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {v : W} (p : H.Walk v v) (hp : p.IsHamiltonianCycle)
    (i : ℕ) (hi : i < p.support.dropLast.length) (b : W)
    (hedge : s(p.support.dropLast[i]'hi, b) ∈ p.edgeSet) :
    b = p.support.dropLast[(i + 1) % p.support.dropLast.length]'(Nat.mod_lt _ (by omega)) ∨
    b = p.support.dropLast[(i + p.support.dropLast.length - 1) % p.support.dropLast.length]'(Nat.mod_lt _ (by omega)) := by
  let L := p.support.dropLast
  have hi' : i < L.length := hi
  have hnd : L.Nodup := hamCycle_dropLast_nodup hp
  have hinj : ∀ j k (hj : j < L.length) (hk : k < L.length), L[j]'hj = L[k]'hk → j = k := by
    intro j k hj hk h
    exact Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) h)
  rw [mem_edgeSet_iff_cycAdj p hp] at hedge
  obtain ⟨j, hj, hcas⟩ := hedge
  have hlen : 0 < L.length := by omega
  rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hji : j = i := hinj j i hj hi' h1
    left; subst hji; exact h2.symm
  · have hj1i : (j + 1) % L.length = i := hinj _ i (Nat.mod_lt _ hlen) hi' h2
    have hj_eq : j = (i + L.length - 1) % L.length := by
      by_cases hlast : j + 1 = L.length
      · have hi0 : i = 0 := by rw [← hj1i, hlast, Nat.mod_self]
        rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hj_lt : j < L.length := hj
        have hi_eq : i = j + 1 := by rw [← hj1i, Nat.mod_eq_of_lt (by omega)]
        rw [hi_eq]
        have : j + 1 + L.length - 1 = j + L.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    right; subst hj_eq; exact h1.symm

/-- Any Hamiltonian cycle `p` containing a perfect matching `M` rotates to a cyclic list
of `M`-matched pairs `ps : List (W × W)`. -/
theorem hamCycle_pair_list {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (M : H.Subgraph) (hM : M.IsPerfectMatching)
    {v : W} (p : H.Walk v v) (hp : p.IsHamiltonianCycle) (hsub : M.edgeSet ⊆ p.edgeSet) :
    ∃ (u : W) (hu : u ∈ p.support) (ps : List (W × W)),
      (p.rotate u hu).support.dropLast = ps.flatMap (fun ab => [ab.1, ab.2]) ∧
      (∀ ab ∈ ps, M.Adj ab.1 ab.2) ∧
      (ps ≠ []) ∧
      (∀ (i : ℕ) (hi : i < ps.length),
        H.Adj (ps[i]'hi).2 (ps[(i + 1) % ps.length]'(Nat.mod_lt _ (by omega))).1) := by
  -- Find `u` matched with its immediate successor in `p.rotate u hu`
  have hM_uniq : ∀ w, ∃! w', M.Adj w w' := (Subgraph.isPerfectMatching_iff).mp hM
  obtain ⟨v', hv'_adj, _⟩ := hM_uniq v
  have hv'_edge : s(v, v') ∈ p.edgeSet := hsub hv'_adj
  have hlen_p : 3 ≤ p.support.dropLast.length := by
    have h := congrArg List.length (support_eq_dropLast_append_singleton p)
    simp only [List.length_append, List.length_singleton, Walk.length_support] at h
    have h3 := hp.isCycle.three_le_length
    omega
  have hp0 : p.support.dropLast[0]'(by omega) = v := by
    have hsupp := support_eq_dropLast_append_singleton p
    have h1 := congrArg (fun l => l[0]?) hsupp
    conv_lhs at h1 => rw [support_eq_cons_tail p]
    rw [List.getElem?_cons_zero,
      List.getElem?_append_left (by omega : 0 < p.support.dropLast.length),
      List.getElem?_eq_getElem (by omega : 0 < p.support.dropLast.length)] at h1
    exact (Option.some.inj h1).symm
  have hv'_nb := cycAdj_neighbors p hp 0 (by omega) v' (by simpa [hp0] using hv'_edge)
  -- Pick `u` and `hu` such that `L := (p.rotate u hu).support.dropLast` starts with `u :: u' :: ...` where `M.Adj u u'`
  have hstart : ∃ (u : W) (hu : u ∈ p.support),
      let L := (p.rotate u hu).support.dropLast
      ∃ (u' : W) (rest : List W), L = u :: u' :: rest ∧ M.Adj u u' := by
    rcases hv'_nb with hsucc | hpred
    · refine ⟨v, Walk.start_mem_support p, ?_⟩
      cases hdl : p.support.dropLast with
      | nil => rw [hdl] at hlen_p; simp at hlen_p
      | cons a tl =>
        cases tl with
        | nil => rw [hdl] at hlen_p; simp at hlen_p
        | cons b rest =>
          have ha : a = v := by simpa [hdl] using hp0
          have hb : b = v' := by
            simp only [hdl, List.length_cons, Nat.zero_add,
              Nat.mod_eq_of_lt (by omega : 1 < rest.length + 1 + 1),
              List.getElem_cons_succ, List.getElem_cons_zero] at hsucc
            exact hsucc.symm
          subst ha hb
          have hrot_dl := rotate_support_dropLast p hp [] (b :: rest) (by simpa using hdl)
          exact ⟨b, rest, by simpa using hrot_dl, hv'_adj⟩
    · -- `v'` is the last element of `p.support.dropLast`: rotate to `v'`!
      have hv'_last : p.support.dropLast = p.support.dropLast.dropLast ++ [v'] := by
        have hne : p.support.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
        conv_lhs => rw [← List.dropLast_append_getLast hne]
        congr 1
        rw [List.getLast_eq_getElem]
        have hmod : (0 + p.support.dropLast.length - 1) % p.support.dropLast.length =
            p.support.dropLast.length - 1 := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        simpa [hmod] using hpred.symm
      have hv'_supp : v' ∈ p.support := hp.mem_support v'
      have hrot_dl := rotate_support_dropLast p hp p.support.dropLast.dropLast [] hv'_last
      refine ⟨v', hv'_supp, ?_⟩
      cases hdl : p.support.dropLast.dropLast with
      | nil =>
        have hlen1 := congrArg List.length hv'_last
        rw [hdl] at hlen1
        simp only [List.nil_append, List.length_singleton] at hlen1
        omega
      | cons a rest =>
        have ha : a = v := by
          have := congrArg List.head? hv'_last
          rw [hdl] at this
          have hhd0 : p.support.dropLast.head? = some v := by
            rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)), List.head_eq_getElem]
            exact congrArg some hp0
          rw [hhd0] at this; simp at this; exact this.symm
        subst ha
        refine ⟨a, rest, ?_, M.adj_symm hv'_adj⟩
        simpa [hdl] using hrot_dl
  obtain ⟨u, hu, u', rest₀, hL_start, huu'⟩ := hstart
  let q := p.rotate u hu
  have hq : q.IsHamiltonianCycle := hp.rotate hu
  have hq_sub : M.edgeSet ⊆ q.edgeSet := by rw [edgeSet_rotate]; exact hsub
  let L := q.support.dropLast
  have hL_eq : L = u :: u' :: rest₀ := hL_start
  have hL_nd : L.Nodup := hamCycle_dropLast_nodup hq
  have hL_len : 3 ≤ L.length := by
    have hlen1 := congrArg List.length (support_eq_dropLast_append_singleton q)
    simp only [List.length_append, List.length_singleton, Walk.length_support] at hlen1
    have h3 := hq.isCycle.three_le_length
    change q.length + 1 = L.length + 1 at hlen1
    omega
  -- Induct on the bound `n` for the suffix length, keeping the prefix in whole pairs of `M`.
  have hdecomp : ∀ (n : ℕ) (pref suff : List W),
      L = pref ++ suff →
      suff.length ≤ n →
      (∃ pref_ps : List (W × W), pref = pref_ps.flatMap (fun ab => [ab.1, ab.2]) ∧
        ∀ ab ∈ pref_ps, M.Adj ab.1 ab.2) →
      ∃ suff_ps : List (W × W), suff = suff_ps.flatMap (fun ab => [ab.1, ab.2]) ∧
        ∀ ab ∈ suff_ps, M.Adj ab.1 ab.2 := by
    intro n
    induction n with
    | zero =>
      intro pref suff _ hlen _
      have hs : suff = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hs; exact ⟨[], rfl, by simp⟩
    | succ n ih =>
      intro pref suff hEq hlen ⟨pref_ps, hpref_eq, hpref_adj⟩
      cases suff with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons a tl =>
        -- Show `a`'s M-partner cannot be the cyclic predecessor of `a` in `L`!
        have hi_lt : pref.length < L.length := by rw [hEq]; simp
        have hLa : L[pref.length]'hi_lt = a := by simp [hEq]
        obtain ⟨b, hab, hb_uniq⟩ := hM_uniq a
        have hb_nb := cycAdj_neighbors q hq pref.length hi_lt b (by rw [hLa]; exact hq_sub hab)
        have hnot_pred : b ≠ L[(pref.length + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
          intro hpred
          cases pref_ps with
          | nil =>
            -- `pref = []`, so `a = u`, and `u` is matched with `u' = L[1]`, which is ≠ `L[L.length - 1]` since `L.length ≥ 3`!
            have hpref_nil : pref = [] := hpref_eq
            have hau : a = u := by
              have h1 := hEq; rw [hpref_nil, hL_eq] at h1; simp at h1; exact h1.1.symm
            have hbu' : b = u' := (hb_uniq u' (hau ▸ huu')).symm
            have hu'1 : u' = L[1]'(by omega) := by simp [hL_eq]
            have hlast : (pref.length + L.length - 1) % L.length = L.length - 1 := by
              rw [hpref_nil]; simp [Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)]
            have hEqIdx := List.nodup_iff_injective_getElem.mp hL_nd
              (a₁ := ⟨1, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩)
              (by dsimp only; rw [← hu'1, ← hbu', hpred]; simp only [hlast])
            have hval := Fin.ext_iff.mp hEqIdx
            dsimp only at hval
            omega
          | cons xy rest_ps =>
            -- `pref` is nonempty and ends with `(c, d)` where `M.Adj c d` (`c` is at `pref.length - 2`, `d` is at `pref.length - 1`)!
            have hpref_len : 2 ≤ pref.length := by rw [hpref_eq]; simp
            let lastPair := (xy :: rest_ps).getLast (List.cons_ne_nil _ _)
            have hlast_mem : lastPair ∈ xy :: rest_ps := List.getLast_mem _
            have hcd_adj : M.Adj lastPair.1 lastPair.2 := hpref_adj lastPair hlast_mem
            have hpref_end : pref = (xy :: rest_ps).dropLast.flatMap (fun ab => [ab.1, ab.2]) ++
                [lastPair.1, lastPair.2] := by
              rw [hpref_eq]
              conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil xy rest_ps)]
              simp [List.flatMap_append, lastPair]
            have hmod : (pref.length + L.length - 1) % L.length = pref.length - 1 := by
              have : pref.length + L.length - 1 = (pref.length - 1) + L.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hL_pred : L[(pref.length + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) = lastPair.2 := by
              have hidx : L[pref.length - 1]'(by omega) = lastPair.2 := by
                have hlp : pref.length = ((xy :: rest_ps).dropLast.flatMap (fun ab => [ab.1, ab.2])).length + 2 := by
                  rw [hpref_end]; simp
                have h1 : L[pref.length - 1]'(by omega) = pref[pref.length - 1]'(by omega) := by
                  calc L[pref.length - 1]'(by omega)
                      = (pref ++ a :: tl)[pref.length - 1]'(by rw [← hEq]; omega) := List.getElem_of_eq hEq _
                    _ = pref[pref.length - 1]'(by omega) := List.getElem_append_left (by omega)
                rw [h1]
                have hidx2 : pref.length - 1 = ((xy :: rest_ps).dropLast.flatMap (fun ab => [ab.1, ab.2])).length + 1 := by omega
                calc pref[pref.length - 1]'(by omega)
                    = ((xy :: rest_ps).dropLast.flatMap (fun ab => [ab.1, ab.2]) ++ [lastPair.1, lastPair.2])[pref.length - 1]'(by rw [← hpref_end]; omega) :=
                        List.getElem_of_eq hpref_end _
                  _ = ([lastPair.1, lastPair.2])[pref.length - 1 - ((xy :: rest_ps).dropLast.flatMap (fun ab => [ab.1, ab.2])).length]'(by rw [List.length_cons, List.length_singleton]; omega) :=
                        List.getElem_append_right (by omega)
                  _ = lastPair.2 := by simp [hidx2]
              simpa [hmod] using hidx
            rw [hL_pred] at hpred
            -- Now `M.Adj a lastPair.2` AND `M.Adj lastPair.1 lastPair.2`, so `a = lastPair.1`!
            have ha_eq_c : a = lastPair.1 := by
              obtain ⟨w, _, hw_uniq⟩ := hM_uniq lastPair.2
              have h1 := hw_uniq a (M.adj_symm (hpred ▸ hab))
              have h2 := hw_uniq lastPair.1 (M.adj_symm hcd_adj)
              exact h1.trans h2.symm
            -- But `lastPair.1 ∈ pref` and `a ∉ pref` since `L = pref ++ a :: tl` is `Nodup`!
            have hnd2 := hEq ▸ hL_nd
            rw [List.nodup_append] at hnd2
            have hc_in_pref : lastPair.1 ∈ pref := by rw [hpref_end]; simp
            exact hnd2.2.2 lastPair.1 hc_in_pref a List.mem_cons_self ha_eq_c.symm
        have hb_succ : b = L[(pref.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) :=
          hb_nb.resolve_right hnot_pred
        -- Could `tl = []`? If `tl = []`, then `(pref.length + 1) % L.length = 0`, so `b = u` (`M.Adj a u`),
        -- contradicting `M.Adj u u'` (since `a ≠ u'` as `L.length ≥ 3`)!
        cases tl with
        | nil =>
          exfalso
          have hlen_eq : pref.length + 1 = L.length := by rw [hEq]; simp
          have hb_u : b = u := by
            have hmod : (pref.length + 1) % L.length = 0 := by rw [hlen_eq, Nat.mod_self]
            have hL0 : L[0]'(by omega) = u := by simp [hL_eq]
            simpa [hmod, hL0] using hb_succ
          have ha_u' : a = u' := by
            obtain ⟨w, _, hw_uniq⟩ := hM_uniq u
            exact (hw_uniq a (M.adj_symm (hb_u ▸ hab))).trans (hw_uniq u' huu').symm
          -- `a = L[pref.length]` and `u' = L[1]`, impossible since `pref.length = L.length - 1 ≥ 2 > 1`!
          have hu'1 : u' = L[1]'(by omega) := by simp [hL_eq]
          have hEqIdx := List.nodup_iff_injective_getElem.mp hL_nd
            (a₁ := ⟨pref.length, hi_lt⟩) (a₂ := ⟨1, by omega⟩) (by dsimp only; rw [hLa, ← hu'1, ha_u'])
          have hval := Fin.ext_iff.mp hEqIdx
          dsimp only at hval
          omega
        | cons c rest' =>
          have hlt2 : pref.length + 1 < L.length := by rw [hEq]; simp
          have hbc : b = c := by
            have hmod : (pref.length + 1) % L.length = pref.length + 1 := Nat.mod_eq_of_lt hlt2
            have hLc : L[pref.length + 1]'hlt2 = c := by
              simp [hEq, List.getElem_append_right (by omega : pref.length ≤ pref.length + 1)]
            simpa [hmod, hLc] using hb_succ
          subst hbc
          have hEq' : L = (pref ++ [a, b]) ++ rest' := by rw [hEq]; simp [List.append_assoc]
          have hpref' : ∃ ps' : List (W × W), pref ++ [a, b] = ps'.flatMap (fun ab => [ab.1, ab.2]) ∧
              ∀ ab ∈ ps', M.Adj ab.1 ab.2 := by
            refine ⟨pref_ps ++ [(a, b)], by simp [hpref_eq, List.flatMap_append], ?_⟩
            intro ab hab'
            rcases List.mem_append.mp hab' with h1 | h2
            · exact hpref_adj ab h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hab
          obtain ⟨rest_ps, hrest_eq, hrest_adj⟩ := ih (pref ++ [a, b]) rest' hEq' (by simp at hlen; omega) hpref'
          refine ⟨(a, b) :: rest_ps, by simp [hrest_eq], ?_⟩
          intro ab hab'
          rcases List.mem_cons.mp hab' with rfl | h2
          · exact hab
          · exact hrest_adj ab h2
  obtain ⟨ps, hps_eq, hps_adj⟩ := hdecomp L.length [] L (by simp) le_rfl ⟨[], rfl, by simp⟩
  have hps_ne : ps ≠ [] := by
    intro hemp; rw [hemp] at hps_eq; simp at hps_eq
    have : L.length = 0 := by rw [hps_eq]; rfl
    omega
  -- Helper: `(ps.flatMap (fun ab => [ab.1, ab.2])).length = 2 * ps.length` and indexing
  have hflat_len : ∀ l : List (W × W), (l.flatMap (fun ab => [ab.1, ab.2])).length = 2 * l.length := by
    intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
  have hflat_even : ∀ (l : List (W × W)) (i : ℕ) (hi : i < l.length),
      (l.flatMap (fun ab => [ab.1, ab.2]))[2 * i]'(by rw [hflat_len]; omega) = (l[i]'hi).1 := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ m =>
        have hstep : 2 * (m + 1) = 2 * m + 2 := by omega
        simpa [hstep] using ih m (by simpa using Nat.lt_of_succ_lt_succ hi)
  have hflat_odd : ∀ (l : List (W × W)) (i : ℕ) (hi : i < l.length),
      (l.flatMap (fun ab => [ab.1, ab.2]))[2 * i + 1]'(by rw [hflat_len]; omega) = (l[i]'hi).2 := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ m =>
        have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        simpa [hstep] using ih m (by simpa using Nat.lt_of_succ_lt_succ hi)
  refine ⟨u, hu, ps, hps_eq, hps_adj, hps_ne, ?_⟩
  intro i hi
  have hch : List.IsChain H.Adj (L ++ [u]) := hamCycle_isChain_support q
  have hLlen : L.length = 2 * ps.length := by rw [hps_eq, hflat_len]
  have hstep_adj : ∀ k (hk : k < L.length),
      H.Adj (L[k]'hk) (L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro k hk
    have h1 := List.isChain_iff_getElem.mp hch k (by simp; omega)
    have hleft : (L ++ [u])[k]'(by simp; omega) = L[k]'hk := List.getElem_append_left hk
    have hright : (L ++ [u])[k + 1]'(by simp; omega) = L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
      by_cases hlast : k + 1 = L.length
      · have hmod : (k + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
        have hL0 : L[0]'(by omega) = u := by simp [hL_eq]
        simp only [hlast, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        simpa [hmod] using hL0.symm
      · have hlt : k + 1 < L.length := by omega
        simp [List.getElem_append_left hlt, Nat.mod_eq_of_lt hlt]
    rw [hleft, hright] at h1
    exact h1
  have h2i : 2 * i + 1 < L.length := by omega
  have hraw := hstep_adj (2 * i + 1) h2i
  have hcur : L[2 * i + 1]'h2i = (ps[i]'hi).2 := by
    simpa [hps_eq] using hflat_odd ps i hi
  have hnxt_idx : (2 * i + 1 + 1) % L.length = 2 * ((i + 1) % ps.length) := by
    rw [hLlen]
    by_cases hlast : i + 1 = ps.length
    · rw [hlast, Nat.mod_self]; have : 2 * i + 1 + 1 = 2 * ps.length := by omega
      rw [this, Nat.mod_self]
    · have hlt : i + 1 < ps.length := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 2 * i + 1 + 1 < 2 * ps.length)]
      omega
  have hps_pos : 0 < ps.length := List.length_pos_iff.mpr hps_ne
  have hnxt : L[(2 * i + 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
      (ps[(i + 1) % ps.length]'(Nat.mod_lt _ hps_pos)).1 := by
    have h2 := hflat_even ps ((i + 1) % ps.length) (Nat.mod_lt _ hps_pos)
    calc L[(2 * i + 1 + 1) % L.length]'(Nat.mod_lt _ (by omega))
        = (ps.flatMap (fun ab => [ab.1, ab.2]))[(2 * i + 1 + 1) % L.length]'(by rw [← hps_eq]; exact Nat.mod_lt _ (by omega)) :=
            List.getElem_of_eq hps_eq _
      _ = (ps.flatMap (fun ab => [ab.1, ab.2]))[2 * ((i + 1) % ps.length)]'(by rw [hflat_len]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hps_pos) (by omega)) := by
            congr 1
      _ = (ps[(i + 1) % ps.length]'(Nat.mod_lt _ hps_pos)).1 := h2
  rw [hcur, hnxt] at hraw
  exact hraw

/-! ## Generic "one stretch per side" lemma (`side_stretch_of_two_port_pairs`) -/

/-- Let `ps` be a cyclic list of pairs with no repeated vertex in its flattening and with
the last vertex of each pair adjacent to the first of the next. Suppose `S` is closed under
pairing, with a pair outside and a non-port pair inside. If only the two distinct port pairs
`P0` and `P1` can meet the outside from within `S`, some rotation starts with all the pairs
in `S` in one stretch, beginning with one port pair and ending with the other. -/
private theorem side_stretch_of_two_port_pairs {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (ps : List (W × W)) (hps_ne : ps ≠ [])
    (hflat_nd : (ps.flatMap (fun ab => [ab.1, ab.2])).Nodup)
    (hcyc : ∀ (i : ℕ) (hi : i < ps.length),
      H.Adj (ps[i]'hi).2 (ps[(i + 1) % ps.length]'(Nat.mod_lt _ (by omega))).1)
    (S : Set W) (P0 P1 : Sym2 W) (_hPne : P0 ≠ P1)
    (hclosed : ∀ ab ∈ ps, ab.1 ∈ S ↔ ab.2 ∈ S)
    (hout : ∃ ab ∈ ps, ab.1 ∉ S)
    (hinner : ∃ ab ∈ ps, ab.1 ∈ S ∧ s(ab.1, ab.2) ≠ P0 ∧ s(ab.1, ab.2) ≠ P1)
    (hbdry : ∀ ab ∈ ps, ab.1 ∈ S → ∀ c, c ∉ S → (H.Adj c ab.1 ∨ H.Adj ab.2 c) →
      s(ab.1, ab.2) = P0 ∨ s(ab.1, ab.2) = P1) :
    ∃ (k : ℕ) (s_ps t_ps : List (W × W)),
      k < ps.length ∧
      ps.drop k ++ ps.take k = s_ps ++ t_ps ∧
      (∀ ab ∈ s_ps, ab.1 ∈ S ∧ ab.2 ∈ S) ∧
      (∀ ab ∈ t_ps, ab.1 ∉ S ∧ ab.2 ∉ S) ∧
      (∃ (pA pB : W × W) (mid_ps : List (W × W)),
        s_ps = pA :: (mid_ps ++ [pB]) ∧
        ({s(pA.1, pA.2), s(pB.1, pB.2)} : Set (Sym2 W)) = {P0, P1} ∧
        ∃ (tA tB : W × W) (t_mid : List (W × W)),
          (t_ps = tA :: t_mid ++ [tB] ∨ (t_ps = [tA] ∧ tB = tA)) ∧
          H.Adj tB.2 pA.1 ∧ H.Adj pB.2 tA.1) := by
  classical
  have hlen_pos : 0 < ps.length := List.length_pos_iff.mpr hps_ne
  -- Helper: distinct indices in `ps` have distinct unordered pairs `s(ab.1, ab.2)`!
  have hpair_inj : ∀ i j (hi : i < ps.length) (hj : j < ps.length),
      s((ps[i]'hi).1, (ps[i]'hi).2) = s((ps[j]'hj).1, (ps[j]'hj).2) → i = j := by
    intro i j hi hj heq
    have hflat_len : ∀ l : List (W × W), (l.flatMap (fun ab => [ab.1, ab.2])).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    have hfe : ∀ (l : List (W × W)) (m : ℕ) (hm : m < l.length),
        (l.flatMap (fun ab => [ab.1, ab.2]))[2 * m]'(by rw [hflat_len]; omega) = (l[m]'hm).1 := by
      intro l; induction l with
      | nil => intro m hm; simp at hm
      | cons x xs ih =>
        intro m hm; cases m with
        | zero => rfl
        | succ r => simpa [show 2 * (r + 1) = 2 * r + 2 by omega] using ih r (by simpa using Nat.lt_of_succ_lt_succ hm)
    have hfo : ∀ (l : List (W × W)) (m : ℕ) (hm : m < l.length),
        (l.flatMap (fun ab => [ab.1, ab.2]))[2 * m + 1]'(by rw [hflat_len]; omega) = (l[m]'hm).2 := by
      intro l; induction l with
      | nil => intro m hm; simp at hm
      | cons x xs ih =>
        intro m hm; cases m with
        | zero => rfl
        | succ r => simpa [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using ih r (by simpa using Nat.lt_of_succ_lt_succ hm)
    have hinj := List.nodup_iff_injective_getElem.mp hflat_nd
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hfin := hinj (a₁ := ⟨2 * i, by rw [hflat_len]; omega⟩) (a₂ := ⟨2 * j, by rw [hflat_len]; omega⟩)
        (by dsimp only; rw [hfe ps i hi, hfe ps j hj]; exact h1)
      have hval := Fin.ext_iff.mp hfin; dsimp only at hval; omega
    · have hfin := hinj (a₁ := ⟨2 * i, by rw [hflat_len]; omega⟩) (a₂ := ⟨2 * j + 1, by rw [hflat_len]; omega⟩)
        (by dsimp only; rw [hfe ps i hi, hfo ps j hj]; exact h1)
      have hval := Fin.ext_iff.mp hfin; dsimp only at hval; omega
  -- Find an index `k < ps.length` where `ps[k].1 ∈ S` and predecessor `ps[(k + n - 1) % n].1 ∉ S`
  have hexists_entry : ∃ k, ∃ (hk : k < ps.length),
      (ps[k]'hk).1 ∈ S ∧
      (ps[(k + ps.length - 1) % ps.length]'(Nat.mod_lt _ hlen_pos)).1 ∉ S := by
    obtain ⟨ab_out, hab_out_mem, hab_out_nS⟩ := hout
    obtain ⟨ab_in, hab_in_mem, hab_in_S, _, _⟩ := hinner
    obtain ⟨i_out, hi_out, rfl⟩ := List.getElem_of_mem hab_out_mem
    obtain ⟨i_in, hi_in, rfl⟩ := List.getElem_of_mem hab_in_mem
    -- Walk forward from `i_out` until hitting `S` (at most `ps.length` steps!)
    have hstep : ∀ d : ℕ,
        (ps[(i_out + d) % ps.length]'(Nat.mod_lt _ hlen_pos)).1 ∈ S →
        ∃ m < d,
          (ps[(i_out + m) % ps.length]'(Nat.mod_lt _ hlen_pos)).1 ∉ S ∧
          (ps[(i_out + (m + 1)) % ps.length]'(Nat.mod_lt _ hlen_pos)).1 ∈ S := by
      intro d
      induction d with
      | zero =>
        intro h
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi_out] at h
        exact (hab_out_nS h).elim
      | succ d ih =>
        intro h
        by_cases hd : (ps[(i_out + d) % ps.length]'(Nat.mod_lt _ hlen_pos)).1 ∈ S
        · obtain ⟨m, hmd, h1, h2⟩ := ih hd
          exact ⟨m, by omega, h1, h2⟩
        · exact ⟨d, Nat.lt_succ_self d, hd, h⟩
    let d0 := (i_in + ps.length - i_out) % ps.length
    have hd0_hit : (i_out + d0) % ps.length = i_in := by
      dsimp only [d0]
      rw [Nat.add_mod_mod]
      have : i_out + (i_in + ps.length - i_out) = i_in + ps.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_in]
    obtain ⟨m, _, hm_out, hm_in⟩ := hstep d0 (by simpa [hd0_hit] using hab_in_S)
    let k := (i_out + (m + 1)) % ps.length
    have hk : k < ps.length := Nat.mod_lt _ hlen_pos
    have hpred_eq : (k + ps.length - 1) % ps.length = (i_out + m) % ps.length := by
      dsimp only [k]
      by_cases hz : (i_out + (m + 1)) % ps.length = 0
      · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hdiv : ps.length ∣ i_out + (m + 1) := Nat.dvd_of_mod_eq_zero hz
        obtain ⟨q, hq⟩ := hdiv
        have hqpos : 1 ≤ q := by
          rcases q with _ | q'
          · omega
          · omega
        have heq : i_out + m = ps.length * (q - 1) + (ps.length - 1) := by
          have : ps.length * q = ps.length * (q - 1) + ps.length := by
            cases q with | zero => omega | succ q' => simp [Nat.mul_succ]
          omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · have hpos : 0 < (i_out + (m + 1)) % ps.length := Nat.pos_of_ne_zero hz
        have heq : (i_out + (m + 1)) % ps.length + ps.length - 1 =
            ((i_out + (m + 1)) % ps.length - 1) + ps.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmod1 : (i_out + (m + 1)) % ps.length = ((i_out + m) % ps.length + 1) % ps.length := by
          rw [show i_out + (m + 1) = (i_out + m) + 1 by omega, Nat.mod_add_mod]
        by_cases hlt : (i_out + m) % ps.length + 1 < ps.length
        · rw [hmod1, Nat.mod_eq_of_lt hlt]; omega
        · have : (i_out + m) % ps.length + 1 = ps.length := by
            have := Nat.mod_lt (i_out + m) hlen_pos; omega
          rw [hmod1, this, Nat.mod_self] at hz
          exact (hz rfl).elim
    exact ⟨k, hk, hm_in, by simpa [hpred_eq] using hm_out⟩
  obtain ⟨k, hk, hk_in, hk_pred_out⟩ := hexists_entry
  let qs := ps.drop k ++ ps.take k
  have hqs_len : qs.length = ps.length := by simp [qs]; omega
  have hmod_wrap : ∀ (a : ℕ), ps.length ≤ a → a < 2 * ps.length → a % ps.length = a - ps.length := by
    intro a hlo hhi
    exact (congrArg (· % ps.length) (show a = (a - ps.length) + ps.length by omega)).trans
      (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
  have hqs_get : ∀ (j : ℕ) (hj : j < qs.length),
      qs[j]'hj = ps[(k + j) % ps.length]'(Nat.mod_lt _ hlen_pos) := by
    intro j hj
    have hj' : j < ps.length := hqs_len ▸ hj
    dsimp only [qs]
    by_cases h1 : j < (ps.drop k).length
    · rw [List.getElem_append_left h1, List.getElem_drop]
      have hlt : k + j < ps.length := by simp at h1; omega
      simp [Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right (Nat.not_lt.mp h1), List.getElem_take]
      have hge : ps.length ≤ k + j := by simp at h1; omega
      have hmod : (k + j) % ps.length = k + j - ps.length := hmod_wrap (k + j) hge (by omega)
      simp only [hmod]
      congr 1; simp only [List.length_drop]; omega
  have hqs_cyc : ∀ (j : ℕ) (hj : j < qs.length),
      H.Adj (qs[j]'hj).2 (qs[(j + 1) % qs.length]'(Nat.mod_lt _ (by omega))).1 := by
    intro j hj
    rw [hqs_get j hj, hqs_get ((j + 1) % qs.length) (Nat.mod_lt _ (by omega))]
    have hidx : (k + (j + 1) % qs.length) % ps.length = ((k + j) % ps.length + 1) % ps.length := by
      rw [hqs_len, Nat.add_mod_mod, Nat.mod_add_mod, show k + (j + 1) = k + j + 1 by omega]
    simpa [hidx] using hcyc ((k + j) % ps.length) (Nat.mod_lt _ hlen_pos)
  have hqs_perm : qs.Perm ps := List.perm_append_comm.trans (by simp [List.take_append_drop])
  have hqs_inj : ∀ i j (hi : i < qs.length) (hj : j < qs.length),
      s((qs[i]'hi).1, (qs[i]'hi).2) = s((qs[j]'hj).1, (qs[j]'hj).2) → i = j := by
    intro i j hi hj heq
    rw [hqs_get i hi, hqs_get j hj] at heq
    have hmod_eq := hpair_inj _ _ (Nat.mod_lt _ hlen_pos) (Nat.mod_lt _ hlen_pos) heq
    have hi' : i < ps.length := hqs_len ▸ hi
    have hj' : j < ps.length := hqs_len ▸ hj
    by_cases h1 : k + i < ps.length <;> by_cases h2 : k + j < ps.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt h1, hmod_wrap (k + j) (by omega) (by omega)] at hmod_eq; omega
    · rw [hmod_wrap (k + i) (by omega) (by omega), Nat.mod_eq_of_lt h2] at hmod_eq; omega
    · rw [hmod_wrap (k + i) (by omega) (by omega), hmod_wrap (k + j) (by omega) (by omega)] at hmod_eq; omega
  -- `qs[0]` is in `S` and `qs[qs.length - 1]` is outside `S`!
  have hqs0_in : (qs[0]'(by omega)).1 ∈ S := by
    rw [hqs_get 0 (by omega)]; simpa [Nat.mod_eq_of_lt hk] using hk_in
  have hqs_last_out : (qs[qs.length - 1]'(by omega)).1 ∉ S := by
    rw [hqs_get (qs.length - 1) (by omega)]
    have hidx : (k + (qs.length - 1)) % ps.length = (k + ps.length - 1) % ps.length := by
      rw [hqs_len]; congr 1; omega
    simpa [hidx] using hk_pred_out
  -- Split `qs` into maximal prefix `s_ps` of `S`-pairs followed by `t_ps`
  let s_ps := qs.takeWhile (fun ab => decide (ab.1 ∈ S))
  let t_ps := qs.dropWhile (fun ab => decide (ab.1 ∈ S))
  have hs_in : ∀ ab ∈ s_ps, ab.1 ∈ S := by
    suffices h : ∀ (l : List (W × W)) (ab : W × W),
        ab ∈ l.takeWhile (fun ab => decide (ab.1 ∈ S)) → ab.1 ∈ S from h qs
    intro l ab hab
    induction l with
    | nil => simp at hab
    | cons a as ih =>
      simp only [List.takeWhile_cons] at hab
      by_cases ha : a.1 ∈ S
      · simp only [ha, decide_true, ↓reduceIte, List.mem_cons] at hab
        rcases hab with rfl | hab'
        · exact ha
        · exact ih hab'
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hab
  have hqs_split : qs = s_ps ++ t_ps := List.takeWhile_append_dropWhile.symm
  have hs_ne : s_ps ≠ [] := by
    cases hq0 : qs with
    | nil => rw [hq0] at hqs_len; simp at hqs_len; omega
    | cons x xs =>
      have hx : x.1 ∈ S := by simpa [hq0] using hqs0_in
      simp [s_ps, hq0, hx]
  have ht_ne : t_ps ≠ [] := by
    intro ht_nil
    have hlast_mem : qs[qs.length - 1]'(by omega) ∈ s_ps := by
      have : qs = s_ps := by simpa [ht_nil] using hqs_split
      rw [← this]; exact List.getElem_mem _
    exact hqs_last_out (hs_in _ hlast_mem)
  -- Helper: any boundary index `j` (`qs[j] ∈ S` and adjacent to `∉ S`) has `s(qs[j].1, qs[j].2) ∈ {P0, P1}`
  have hqs_bdry : ∀ j (hj : j < qs.length), (qs[j]'hj).1 ∈ S →
      ((qs[(j + qs.length - 1) % qs.length]'(Nat.mod_lt _ (by omega))).1 ∉ S ∨
       (qs[(j + 1) % qs.length]'(Nat.mod_lt _ (by omega))).1 ∉ S) →
      s((qs[j]'hj).1, (qs[j]'hj).2) = P0 ∨ s((qs[j]'hj).1, (qs[j]'hj).2) = P1 := by
    intro j hj hjS hnb
    have hj_mem : qs[j]'hj ∈ ps := hqs_perm.mem_iff.mp (List.getElem_mem _)
    rcases hnb with hprev | hnext
    · have hpr_mem : qs[(j + qs.length - 1) % qs.length]'(Nat.mod_lt _ (by omega)) ∈ ps :=
        hqs_perm.mem_iff.mp (List.getElem_mem _)
      have hpr2_nS : (qs[(j + qs.length - 1) % qs.length]'(Nat.mod_lt _ (by omega))).2 ∉ S :=
        fun h => hprev ((hclosed _ hpr_mem).mpr h)
      have hadj := hqs_cyc ((j + qs.length - 1) % qs.length) (Nat.mod_lt _ (by omega))
      have hback : ((j + qs.length - 1) % qs.length + 1) % qs.length = j := by
        rw [Nat.mod_add_mod]
        have : j + qs.length - 1 + 1 = j + qs.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hadj' : H.Adj (qs[(j + qs.length - 1) % qs.length]'(Nat.mod_lt _ (by omega))).2 (qs[j]'hj).1 := by
        simpa [hback] using hadj
      exact hbdry _ hj_mem hjS _ hpr2_nS (Or.inl hadj')
    · have hadj := hqs_cyc j hj
      exact hbdry _ hj_mem hjS _ hnext (Or.inr hadj)
  -- `qs[0]` and `qs[s_ps.length - 1]` are boundary pairs, hence in `{P0, P1}`!
  have hs_lt_qs : s_ps.length < qs.length := by
    have := congrArg List.length hqs_split
    have ht_pos : 0 < t_ps.length := List.length_pos_iff.mpr ht_ne
    simp at this; omega
  have hqs_s_out : (qs[s_ps.length]'hs_lt_qs).1 ∉ S := by
    have htd : qs[s_ps.length]'hs_lt_qs = t_ps[0]'(List.length_pos_iff.mpr ht_ne) := by
      simp [hqs_split]
    rw [htd]
    have hhd := List.head_dropWhile_not (p := fun ab : W × W => decide (ab.1 ∈ S)) (l := qs) ht_ne
    rw [List.head_eq_getElem] at hhd
    exact of_decide_eq_false hhd
  have h0_port : s((qs[0]'(by omega)).1, (qs[0]'(by omega)).2) = P0 ∨
      s((qs[0]'(by omega)).1, (qs[0]'(by omega)).2) = P1 := by
    apply hqs_bdry 0 (by omega) hqs0_in
    left
    have hmod : (0 + qs.length - 1) % qs.length = qs.length - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    simpa [hmod] using hqs_last_out
  have hs1_in : (qs[s_ps.length - 1]'(by omega)).1 ∈ S := by
    have : qs[s_ps.length - 1]'(by omega) = s_ps[s_ps.length - 1]'(by have := List.length_pos_iff.mpr hs_ne; omega) := by
      simp [hqs_split, List.getElem_append_left (by have := List.length_pos_iff.mpr hs_ne; omega : s_ps.length - 1 < s_ps.length)]
    rw [this]; exact hs_in _ (List.getElem_mem _)
  have hs1_port : s((qs[s_ps.length - 1]'(by omega)).1, (qs[s_ps.length - 1]'(by omega)).2) = P0 ∨
      s((qs[s_ps.length - 1]'(by omega)).1, (qs[s_ps.length - 1]'(by omega)).2) = P1 := by
    apply hqs_bdry (s_ps.length - 1) (by omega) hs1_in
    right
    have hmod : (s_ps.length - 1 + 1) % qs.length = s_ps.length := by
      have h1 : s_ps.length - 1 + 1 = s_ps.length := by have := List.length_pos_iff.mpr hs_ne; omega
      rw [h1, Nat.mod_eq_of_lt hs_lt_qs]
    simpa [hmod] using hqs_s_out
  -- Show EVERY pair in `t_ps` is OUTSIDE `S`!
  have ht_out : ∀ ab ∈ t_ps, ab.1 ∉ S := by
    by_contra hnot
    have hex : ∃ j, ∃ (hj : j < t_ps.length), (t_ps[j]'hj).1 ∈ S := by
      by_contra hnone
      apply hnot; intro ab hab habS
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hab
      exact hnone ⟨j, hj, habS⟩
    -- Take the FIRST index `j₁ < t_ps.length` with `t_ps[j₁] ∈ S`, and the LAST `j₂` of its stretch!
    have hfirst : ∃ j₁, ∃ (hj₁ : j₁ < t_ps.length), 0 < j₁ ∧
        (t_ps[j₁]'hj₁).1 ∈ S ∧ (t_ps[j₁ - 1]'(by omega)).1 ∉ S := by
      obtain ⟨j, hj, hjS⟩ := hex
      induction j with
      | zero =>
        exfalso
        have hhd := List.head_dropWhile_not (p := fun ab : W × W => decide (ab.1 ∈ S)) (l := qs) ht_ne
        rw [List.head_eq_getElem] at hhd
        exact of_decide_eq_false hhd hjS
      | succ m ih =>
        by_cases hm : (t_ps[m]'(by omega)).1 ∈ S
        · exact ih (by omega) hm
        · exact ⟨m + 1, hj, by omega, hjS, hm⟩
    obtain ⟨j₁, hj₁, hj₁_pos, hj₁_in, hj₁_prev_out⟩ := hfirst
    have hlast_t : (t_ps[t_ps.length - 1]'(by have := List.length_pos_iff.mpr ht_ne; omega)).1 ∉ S := by
      have heq : qs[qs.length - 1]'(by omega) = t_ps[t_ps.length - 1]'(by have := List.length_pos_iff.mpr ht_ne; omega) := by
        have hidx : qs.length - 1 = s_ps.length + (t_ps.length - 1) := by
          rw [hqs_split, List.length_append]; have := List.length_pos_iff.mpr ht_ne; omega
        simp only [hidx]
        simp only [hqs_split, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact heq ▸ hqs_last_out
    have hlast_in : ∃ j₂, ∃ (hj₂ : j₂ < t_ps.length), j₁ ≤ j₂ ∧ ∃ (hj2_lt : j₂ + 1 < t_ps.length),
        (t_ps[j₂]'hj₂).1 ∈ S ∧ (t_ps[j₂ + 1]'hj2_lt).1 ∉ S := by
      have hstep : ∀ d : ℕ, ∀ (j : ℕ) (hj : j < t_ps.length), j₁ ≤ j → (t_ps[j]'hj).1 ∈ S →
          t_ps.length - 1 - j ≤ d →
          ∃ j₂, ∃ (hj₂ : j₂ < t_ps.length), j₁ ≤ j₂ ∧ ∃ (hj2_lt : j₂ + 1 < t_ps.length),
            (t_ps[j₂]'hj₂).1 ∈ S ∧ (t_ps[j₂ + 1]'hj2_lt).1 ∉ S := by
        intro d
        induction d with
        | zero =>
          intro j hj _ hjS hle
          have hjeq : j = t_ps.length - 1 := by omega
          exact (hlast_t (hjeq ▸ hjS)).elim
        | succ d ih =>
          intro j hj hj1le hjS hle
          by_cases hlast : j = t_ps.length - 1
          · exact (hlast_t (hlast ▸ hjS)).elim
          · by_cases hnxt : (t_ps[j + 1]'(by omega)).1 ∈ S
            · exact ih (j + 1) (by omega) (by omega) hnxt (by omega)
            · exact ⟨j, hj, hj1le, by omega, hjS, hnxt⟩
      exact hstep (t_ps.length - 1 - j₁) j₁ hj₁ le_rfl hj₁_in le_rfl
    obtain ⟨j₂, hj₂, hj12, hj2_lt, hj₂_in, hj₂_next_out⟩ := hlast_in
    have hqs_prev_t : ∀ (j : ℕ) (hj : j < t_ps.length), 0 < j →
        qs[(s_ps.length + j + qs.length - 1) % qs.length]'(Nat.mod_lt _ (by omega)) =
        t_ps[j - 1]'(by omega) := by
      intro j hj hjpos
      have hlen_qs : qs.length = s_ps.length + t_ps.length := by rw [hqs_split, List.length_append]
      have hmod : (s_ps.length + j + qs.length - 1) % qs.length = s_ps.length + (j - 1) := by
        have : s_ps.length + j + qs.length - 1 = (s_ps.length + (j - 1)) + qs.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      simp only [hqs_split, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hj1_port : s((qs[s_ps.length + j₁]'(by rw [hqs_split, List.length_append]; omega)).1,
        (qs[s_ps.length + j₁]'(by rw [hqs_split, List.length_append]; omega)).2) = P0 ∨
      s((qs[s_ps.length + j₁]'(by rw [hqs_split, List.length_append]; omega)).1,
        (qs[s_ps.length + j₁]'(by rw [hqs_split, List.length_append]; omega)).2) = P1 := by
      have hidx_lt : s_ps.length + j₁ < qs.length := by rw [hqs_split, List.length_append]; omega
      apply hqs_bdry (s_ps.length + j₁) hidx_lt
      · simpa [hqs_split] using hj₁_in
      · left; rw [hqs_prev_t j₁ hj₁ hj₁_pos]; exact hj₁_prev_out
    have hj2_port : s((qs[s_ps.length + j₂]'(by rw [hqs_split, List.length_append]; omega)).1,
        (qs[s_ps.length + j₂]'(by rw [hqs_split, List.length_append]; omega)).2) = P0 ∨
      s((qs[s_ps.length + j₂]'(by rw [hqs_split, List.length_append]; omega)).1,
        (qs[s_ps.length + j₂]'(by rw [hqs_split, List.length_append]; omega)).2) = P1 := by
      have hidx_lt : s_ps.length + j₂ < qs.length := by rw [hqs_split, List.length_append]; omega
      apply hqs_bdry (s_ps.length + j₂) hidx_lt
      · simpa [hqs_split] using hj₂_in
      · right
        have hmod : (s_ps.length + j₂ + 1) % qs.length = s_ps.length + (j₂ + 1) := by
          rw [Nat.mod_eq_of_lt (by rw [hqs_split, List.length_append]; omega)]; omega
        have hget : qs[(s_ps.length + j₂ + 1) % qs.length]'(Nat.mod_lt _ (by omega)) =
            t_ps[j₂ + 1]'hj2_lt := by
          simp only [hmod]
          simp only [hqs_split, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rw [hget]; exact hj₂_next_out
    have hs_pos : 0 < s_ps.length := List.length_pos_iff.mpr hs_ne
    have hidx1_lt : s_ps.length + j₁ < qs.length := by rw [hqs_split, List.length_append]; omega
    have hidx2_lt : s_ps.length + j₂ < qs.length := by rw [hqs_split, List.length_append]; omega
    -- Pigeonhole on `{P0, P1}` forces `s_ps.length = 1` AND `j₁ = j₂`!
    have hs_eq1 : s_ps.length = 1 := by
      by_contra hne1
      have hgt : 0 < s_ps.length - 1 := by omega
      rcases h0_port with h0 | h0 <;> rcases hs1_port with h1 | h1 <;> rcases hj1_port with h2 | h2
      · have := hqs_inj 0 (s_ps.length - 1) (by omega) (by omega) (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length - 1) (by omega) (by omega) (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h2.symm); omega
      · have := hqs_inj (s_ps.length - 1) (s_ps.length + j₁) (by omega) hidx1_lt (h1.trans h2.symm); omega
      · have := hqs_inj (s_ps.length - 1) (s_ps.length + j₁) (by omega) hidx1_lt (h1.trans h2.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h2.symm); omega
      · have := hqs_inj 0 (s_ps.length - 1) (by omega) (by omega) (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length - 1) (by omega) (by omega) (h0.trans h1.symm); omega
    have hj12_eq : j₁ = j₂ := by
      by_contra hne12
      rcases h0_port with h0 | h0 <;> rcases hj1_port with h1 | h1 <;> rcases hj2_port with h2 | h2
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₂) (by omega) hidx2_lt (h0.trans h2.symm); omega
      · have := hqs_inj (s_ps.length + j₁) (s_ps.length + j₂) hidx1_lt hidx2_lt (h1.trans h2.symm); omega
      · have := hqs_inj (s_ps.length + j₁) (s_ps.length + j₂) hidx1_lt hidx2_lt (h1.trans h2.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₂) (by omega) hidx2_lt (h0.trans h2.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
    obtain ⟨ab_in, hab_in_mem, hab_in_S, hneP0, hneP1⟩ := hinner
    obtain ⟨idx, hidx, hab_eq⟩ := List.getElem_of_mem (hqs_perm.mem_iff.mpr hab_in_mem)
    have hidx_ge1 : 1 ≤ idx := by
      by_contra h0; have hi0 : idx = 0 := by omega
      subst hi0; rw [hab_eq] at h0_port
      rcases h0_port with h | h <;> [exact hneP0 h; exact hneP1 h]
    have hidx_ne_j1 : idx ≠ s_ps.length + j₁ := by
      intro heq
      have hqeq : qs[s_ps.length + j₁]'hidx1_lt = ab_in := by
        simpa [heq] using hab_eq
      rw [hqeq] at hj1_port
      rcases hj1_port with h | h <;> [exact hneP0 h; exact hneP1 h]
    have hjt_lt : idx - s_ps.length < t_ps.length := by rw [hqs_split, List.length_append] at hidx; omega
    have hjt_in : (t_ps[idx - s_ps.length]'hjt_lt).1 ∈ S := by
      have heq : qs[idx]'hidx = t_ps[idx - s_ps.length]'hjt_lt := by
        simp [hqs_split, List.getElem_append_right (by omega : s_ps.length ≤ idx)]
      rw [← heq, hab_eq]; exact hab_in_S
    have hgt_j1 : j₁ < idx - s_ps.length := by
      by_contra hle
      have hlt : idx - s_ps.length < j₁ := by omega
      have hback : ∀ (m : ℕ) (hm : m < t_ps.length), (t_ps[m]'hm).1 ∈ S →
          ∃ j₃, ∃ (hj₃ : j₃ < t_ps.length), 0 < j₃ ∧ j₃ ≤ m ∧
            (t_ps[j₃]'hj₃).1 ∈ S ∧ (t_ps[j₃ - 1]'(by omega)).1 ∉ S := by
        intro m
        induction m with
        | zero =>
          intro hm h0S
          have hhd := List.head_dropWhile_not (p := fun ab : W × W => decide (ab.1 ∈ S)) (l := qs) ht_ne
          rw [List.head_eq_getElem] at hhd
          exact (of_decide_eq_false hhd h0S).elim
        | succ r ih =>
          intro hm hrS
          by_cases hprev : (t_ps[r]'(by omega)).1 ∈ S
          · obtain ⟨j₃, hj₃, hpos, hle', h1, h2⟩ := ih (by omega) hprev
            exact ⟨j₃, hj₃, hpos, by omega, h1, h2⟩
          · exact ⟨r + 1, hm, by omega, le_rfl, hrS, hprev⟩
      obtain ⟨j₃, hj₃, hj₃_pos, hj₃_le, hj₃_in, hj₃_prev_out⟩ := hback (idx - s_ps.length) hjt_lt hjt_in
      have hidx3_lt : s_ps.length + j₃ < qs.length := by rw [hqs_split, List.length_append]; omega
      have hj3_port : s((qs[s_ps.length + j₃]'hidx3_lt).1, (qs[s_ps.length + j₃]'hidx3_lt).2) = P0 ∨
          s((qs[s_ps.length + j₃]'hidx3_lt).1, (qs[s_ps.length + j₃]'hidx3_lt).2) = P1 := by
        apply hqs_bdry (s_ps.length + j₃) hidx3_lt
        · simpa [hqs_split] using hj₃_in
        · left; rw [hqs_prev_t j₃ hj₃ hj₃_pos]; exact hj₃_prev_out
      rcases h0_port with h0 | h0 <;> rcases hj1_port with h1 | h1 <;> rcases hj3_port with h3 | h3
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₃) (by omega) hidx3_lt (h0.trans h3.symm); omega
      · have := hqs_inj (s_ps.length + j₁) (s_ps.length + j₃) hidx1_lt hidx3_lt (h1.trans h3.symm); omega
      · have := hqs_inj (s_ps.length + j₁) (s_ps.length + j₃) hidx1_lt hidx3_lt (h1.trans h3.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₃) (by omega) hidx3_lt (h0.trans h3.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
      · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
    have hj1_next_out : (t_ps[j₁ + 1]'(by omega)).1 ∉ S := by simpa [← hj12_eq] using hj₂_next_out
    have hback2 : ∀ (m : ℕ) (hm : m < t_ps.length), j₁ + 1 < m → (t_ps[m]'hm).1 ∈ S →
        ∃ j₃, ∃ (hj₃ : j₃ < t_ps.length), j₁ + 1 < j₃ ∧
          (t_ps[j₃]'hj₃).1 ∈ S ∧ (t_ps[j₃ - 1]'(by omega)).1 ∉ S := by
      intro m
      induction m with
      | zero => intro _ hlt _; omega
      | succ r ih =>
        intro hm hlt hrS
        by_cases hprev : (t_ps[r]'(by omega)).1 ∈ S
        · by_cases hreq : r = j₁ + 1
          · exact (hj1_next_out (by simpa [hreq] using hprev)).elim
          · exact ih (by omega) (by omega) hprev
        · exact ⟨r + 1, hm, hlt, hrS, hprev⟩
    have hneq_j1p1 : idx - s_ps.length ≠ j₁ + 1 := fun h => hj1_next_out (by simpa [h] using hjt_in)
    obtain ⟨j₃, hj₃, hj₃_gt, hj₃_in, hj₃_prev_out⟩ :=
      hback2 (idx - s_ps.length) hjt_lt (by omega) hjt_in
    have hidx3_lt : s_ps.length + j₃ < qs.length := by rw [hqs_split, List.length_append]; omega
    have hj3_port : s((qs[s_ps.length + j₃]'hidx3_lt).1, (qs[s_ps.length + j₃]'hidx3_lt).2) = P0 ∨
        s((qs[s_ps.length + j₃]'hidx3_lt).1, (qs[s_ps.length + j₃]'hidx3_lt).2) = P1 := by
      apply hqs_bdry (s_ps.length + j₃) hidx3_lt
      · simpa [hqs_split] using hj₃_in
      · left; rw [hqs_prev_t j₃ hj₃ (by omega)]; exact hj₃_prev_out
    rcases h0_port with h0 | h0 <;> rcases hj1_port with h1 | h1 <;> rcases hj3_port with h3 | h3
    · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
    · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
    · have := hqs_inj 0 (s_ps.length + j₃) (by omega) hidx3_lt (h0.trans h3.symm); omega
    · have := hqs_inj (s_ps.length + j₁) (s_ps.length + j₃) hidx1_lt hidx3_lt (h1.trans h3.symm); omega
    · have := hqs_inj (s_ps.length + j₁) (s_ps.length + j₃) hidx1_lt hidx3_lt (h1.trans h3.symm); omega
    · have := hqs_inj 0 (s_ps.length + j₃) (by omega) hidx3_lt (h0.trans h3.symm); omega
    · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
    · have := hqs_inj 0 (s_ps.length + j₁) (by omega) hidx1_lt (h0.trans h1.symm); omega
  -- Now `s_ps` contains ALL `S`-pairs (including the inner pair `ab_in`!), so `s_ps.length ≥ 2`,
  -- `s_ps.head` and `s_ps.getLast` are distinct indices in `{P0, P1}`, hence `{head, last} = {P0, P1}`!
  have hs_ge2 : 2 ≤ s_ps.length := by
    obtain ⟨ab_in, hab_in_mem, hab_in_S, hneP0, hneP1⟩ := hinner
    have hab_qs : ab_in ∈ s_ps ++ t_ps := hqs_split ▸ hqs_perm.mem_iff.mpr hab_in_mem
    have hab_s : ab_in ∈ s_ps := (List.mem_append.mp hab_qs).resolve_right (fun h => ht_out ab_in h hab_in_S)
    by_contra hlt2
    have hlen1 : s_ps.length = 1 := by have := List.length_pos_iff.mpr hs_ne; omega
    cases hs : s_ps with
    | nil => exact hs_ne hs
    | cons x xs =>
      cases xs with
      | cons _ _ => rw [hs] at hlen1; simp at hlen1
      | nil =>
        rw [hs, List.mem_singleton] at hab_s
        subst hab_s
        have hq0 : qs[0]'(by omega) = ab_in := by simp [hqs_split, hs]
        rw [hq0] at h0_port
        rcases h0_port with h | h <;> [exact hneP0 h; exact hneP1 h]
  refine ⟨k, s_ps, t_ps, hk, hqs_split, ?_, ?_, ?_⟩
  · intro ab hab
    have h1 := hs_in ab hab
    have hmem : ab ∈ ps := hqs_perm.mem_iff.mp (hqs_split.symm ▸ List.mem_append_left _ hab)
    exact ⟨h1, (hclosed ab hmem).mp h1⟩
  · intro ab hab
    have h1 := ht_out ab hab
    have hmem : ab ∈ ps := hqs_perm.mem_iff.mp (hqs_split.symm ▸ List.mem_append_right _ hab)
    exact ⟨h1, fun h2 => h1 ((hclosed ab hmem).mpr h2)⟩
  · -- Decompose `s_ps = pA :: (mid_ps ++ [pB])` and `t_ps`
    cases hs : s_ps with
    | nil => exact (hs_ne hs).elim
    | cons pA srest =>
      have hsrest_ne : srest ≠ [] := by
        intro h; rw [hs, h] at hs_ge2; simp at hs_ge2
      let pB := srest.getLast hsrest_ne
      let mid_ps := srest.dropLast
      have hs_eq : s_ps = pA :: (mid_ps ++ [pB]) := by
        rw [hs, List.dropLast_append_getLast hsrest_ne]
      have hq0 : qs[0]'(by omega) = pA := by simp [hqs_split, hs]
      have hqs1 : qs[s_ps.length - 1]'(by omega) = pB := by
        have h1 : s_ps[s_ps.length - 1]'(by omega) = pB := by
          have := List.getLast_eq_getElem (l := s_ps) hs_ne
          have hlast : s_ps.getLast hs_ne = pB := by simp [hs, pB, hsrest_ne]
          exact this.symm.trans hlast
        simpa [hqs_split, List.getElem_append_left (by omega : s_ps.length - 1 < s_ps.length)] using h1
      have hA_port : s(pA.1, pA.2) = P0 ∨ s(pA.1, pA.2) = P1 := hq0 ▸ h0_port
      have hB_port : s(pB.1, pB.2) = P0 ∨ s(pB.1, pB.2) = P1 := hqs1 ▸ hs1_port
      have hAB_ne : s(pA.1, pA.2) ≠ s(pB.1, pB.2) := by
        intro heq
        have := hqs_inj 0 (s_ps.length - 1) (by omega) (by omega) (by rw [hq0, hqs1]; exact heq)
        omega
      have hset_eq : ({s(pA.1, pA.2), s(pB.1, pB.2)} : Set (Sym2 W)) = {P0, P1} := by
        rcases hA_port with hA | hA <;> rcases hB_port with hB | hB
        · exact (hAB_ne (hA.trans hB.symm)).elim
        · rw [hA, hB]
        · rw [hA, hB, Set.pair_comm]
        · exact (hAB_ne (hA.trans hB.symm)).elim
      refine ⟨pA, pB, mid_ps, hs.symm.trans hs_eq, hset_eq, ?_⟩
      cases ht : t_ps with
      | nil => exact (ht_ne ht).elim
      | cons tA trest =>
        have hq_tA : qs[s_ps.length]'hs_lt_qs = tA := by simp [hqs_split, ht]
        have hadj_BA : H.Adj pB.2 tA.1 := by
          have h1 := hqs_cyc (s_ps.length - 1) (by omega)
          have hmod : (s_ps.length - 1 + 1) % qs.length = s_ps.length := by
            have : s_ps.length - 1 + 1 = s_ps.length := by omega
            rw [this, Nat.mod_eq_of_lt hs_lt_qs]
          simpa [hqs1, hmod, hq_tA] using h1
        cases trest with
        | nil =>
          have hq_last : qs[qs.length - 1]'(by omega) = tA := by
            have hlen : qs.length = s_ps.length + 1 := by rw [hqs_split, ht]; simp
            simpa [hlen] using hq_tA
          have hadj_tA_pA : H.Adj tA.2 pA.1 := by
            have h1 := hqs_cyc (qs.length - 1) (by omega)
            have hmod : (qs.length - 1 + 1) % qs.length = 0 := by
              have : qs.length - 1 + 1 = qs.length := by omega
              rw [this, Nat.mod_self]
            simpa [hq_last, hmod, hq0] using h1
          exact ⟨tA, tA, [], Or.inr ⟨rfl, rfl⟩, hadj_tA_pA, hadj_BA⟩
        | cons t2 trest' =>
          let tB := (t2 :: trest').getLast (List.cons_ne_nil _ _)
          let t_mid := (t2 :: trest').dropLast
          have ht_eq : tA :: t2 :: trest' = tA :: t_mid ++ [tB] := by
            simp only [List.cons_append, List.cons.injEq, true_and]
            exact (List.dropLast_append_getLast (List.cons_ne_nil t2 trest')).symm
          have hq_last : qs[qs.length - 1]'(by omega) = tB := by
            have htlast : t_ps[t_ps.length - 1]'(by rw [ht]; simp) = tB := by
              have h1 := List.getLast_eq_getElem (l := t_ps) ht_ne
              have h2 : t_ps.getLast ht_ne = tB := by simp [ht, tB]
              exact h1.symm.trans h2
            have hget : qs[qs.length - 1]'(by omega) = t_ps[t_ps.length - 1]'(by rw [ht]; simp) := by
              have hidx : qs.length - 1 = s_ps.length + (t_ps.length - 1) := by
                rw [hqs_split, List.length_append, ht]; simp
              simp only [hidx]
              simp only [hqs_split, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hget.trans htlast
          have hadj_tB_pA : H.Adj tB.2 pA.1 := by
            have h1 := hqs_cyc (qs.length - 1) (by omega)
            have hmod : (qs.length - 1 + 1) % qs.length = 0 := by
              have : qs.length - 1 + 1 = qs.length := by omega
              rw [this, Nat.mod_self]
            simpa [hq_last, hmod, hq0] using h1
          exact ⟨tA, tB, t_mid, Or.inl ht_eq, hadj_tB_pA, hadj_BA⟩

/-! ## Edge classification helpers on `F(k_L, k_R)` -/

private theorem leftSide_block_exists (kL kR : ℕ) (hkL : 4 ≤ kL) :
    ∃ e : (familyGraph kL kR).edgeSet, e ∈ leftBlockEdges kL kR := by
  have hadj : (blockGraph kL).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    change blockAdj kL ⟨0, by omega⟩ ⟨2, by omega⟩
    unfold blockAdj
    dsimp only
    refine ⟨by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
    by_cases h4 : kL = 4
    · exact Or.inl h4
    · refine Or.inr ⟨Or.inr (Or.inl ?_), by omega⟩
      have : 2 + kL - 0 = 2 + kL := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨s(.left ⟨0, by omega⟩, .left ⟨2, by omega⟩), hadj⟩, ?_⟩
  intro v hv
  simp only [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem rightSide_block_exists (kL kR : ℕ) (hkR : 4 ≤ kR) :
    ∃ e : (familyGraph kL kR).edgeSet, e ∈ rightBlockEdges kL kR := by
  have hadj : (blockGraph kR).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    change blockAdj kR ⟨0, by omega⟩ ⟨2, by omega⟩
    unfold blockAdj
    dsimp only
    refine ⟨by intro h; have := congrArg Fin.val h; simp at this, ?_⟩
    by_cases h4 : kR = 4
    · exact Or.inl h4
    · refine Or.inr ⟨Or.inr (Or.inl ?_), by omega⟩
      have : 2 + kR - 0 = 2 + kR := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨s(.right ⟨0, by omega⟩, .right ⟨2, by omega⟩), hadj⟩, ?_⟩
  intro v hv
  simp only [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem leftSide_adj_outside {kL kR : ℕ} (hkL : 4 ≤ kL)
    (e c : (familyGraph kL kR).edgeSet)
    (he : e ∈ leftSideEdges kL kR) (hc : c ∉ leftSideEdges kL kR)
    (hadj : (familyGraph kL kR).lineGraph.Adj e c) :
    ((e = leftPortEdge0 kL kR hkL ∨ e = leftPortEdge1 kL kR hkL) ∧
      c ∈ middleEdgesSet kL kR ∧ FVert.portL0 ∈ (c : Sym2 (FVert kL kR))) ∨
    ((e = leftPortEdge2 kL kR hkL ∨ e = leftPortEdge3 kL kR hkL) ∧
      c ∈ middleEdgesSet kL kR ∧ FVert.portL1 ∈ (c : Sym2 (FVert kL kR))) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨_, v, hve, hvc⟩ := hadj
  have hv_not_left : ∀ i : Fin kL, v ≠ .left i := by
    intro i hi; exact hc ⟨i, hi ▸ hvc⟩
  rcases e with ⟨e, he_adj⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hve' : v = x ∨ v = y := by simpa [Sym2.mem_iff] using hve
    obtain ⟨i, hi⟩ := he
    have hi' : .left i = x ∨ .left i = y := by simpa [Sym2.mem_iff] using hi
    have hc_mid_L0 : FVert.portL0 ∈ (c : Sym2 (FVert kL kR)) → c ∈ middleEdgesSet kL kR := by
      intro hmem
      rcases c with ⟨c, hc_adj⟩
      induction c using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hmem
        cases a <;> cases b <;> simp only [familyGraph] at hc_adj
        all_goals try exact hc_adj.elim
        all_goals rcases hmem with h1 | h1 <;> try cases h1
        · exact (hc ⟨_, Sym2.mem_mk_left _ _⟩).elim
        · exact (hc ⟨_, Sym2.mem_mk_right _ _⟩).elim
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · left; exact Subtype.ext Sym2.eq_swap
        · right; left; exact Subtype.ext Sym2.eq_swap
    have hc_mid_L1 : FVert.portL1 ∈ (c : Sym2 (FVert kL kR)) → c ∈ middleEdgesSet kL kR := by
      intro hmem
      rcases c with ⟨c, hc_adj⟩
      induction c using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hmem
        cases a <;> cases b <;> simp only [familyGraph] at hc_adj
        all_goals try exact hc_adj.elim
        all_goals rcases hmem with h1 | h1 <;> try cases h1
        · exact (hc ⟨_, Sym2.mem_mk_left _ _⟩).elim
        · exact (hc ⟨_, Sym2.mem_mk_right _ _⟩).elim
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; left; exact Subtype.ext Sym2.eq_swap
        · right; right; right; left; exact Subtype.ext Sym2.eq_swap
    cases x <;> cases y <;> simp only [familyGraph] at he_adj
    all_goals try exact he_adj.elim
    · rcases hve' with rfl | rfl <;> exact (hv_not_left _ rfl).elim
    · have hv_eq : v = .portL0 := hve'.resolve_left (hv_not_left _)
      subst hv_eq
      left
      refine ⟨?_, hc_mid_L0 hvc, hvc⟩
      rcases he_adj with h0 | h1
      · left; apply Subtype.ext; simp [leftPortEdge0, Fin.ext_iff, h0]
      · right; apply Subtype.ext; simp [leftPortEdge1, Fin.ext_iff, h1]
    · have hv_eq : v = .portL1 := hve'.resolve_left (hv_not_left _)
      subst hv_eq
      right
      refine ⟨?_, hc_mid_L1 hvc, hvc⟩
      rcases he_adj with h2 | h3
      · left; apply Subtype.ext; simp [leftPortEdge2, Fin.ext_iff, h2]
      · right; apply Subtype.ext; simp [leftPortEdge3, Fin.ext_iff, h3]
    · have hv_eq : v = .portL0 := hve'.resolve_right (hv_not_left _)
      subst hv_eq
      left
      refine ⟨?_, hc_mid_L0 hvc, hvc⟩
      rcases he_adj with h0 | h1
      · left; apply Subtype.ext; simp [leftPortEdge0, Fin.ext_iff, h0]
      · right; apply Subtype.ext; simp [leftPortEdge1, Fin.ext_iff, h1]
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · have hv_eq : v = .portL1 := hve'.resolve_right (hv_not_left _)
      subst hv_eq
      right
      refine ⟨?_, hc_mid_L1 hvc, hvc⟩
      rcases he_adj with h2 | h3
      · left; apply Subtype.ext; simp [leftPortEdge2, Fin.ext_iff, h2]
      · right; apply Subtype.ext; simp [leftPortEdge3, Fin.ext_iff, h3]
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h

private theorem rightSide_adj_outside {kL kR : ℕ} (hkR : 4 ≤ kR)
    (e c : (familyGraph kL kR).edgeSet)
    (he : e ∈ rightSideEdges kL kR) (hc : c ∉ rightSideEdges kL kR)
    (hadj : (familyGraph kL kR).lineGraph.Adj e c) :
    ((e = rightPortEdge0 kL kR hkR ∨ e = rightPortEdge1 kL kR hkR) ∧
      c ∈ middleEdgesSet kL kR ∧ FVert.portR0 ∈ (c : Sym2 (FVert kL kR))) ∨
    ((e = rightPortEdge2 kL kR hkR ∨ e = rightPortEdge3 kL kR hkR) ∧
      c ∈ middleEdgesSet kL kR ∧ FVert.portR1 ∈ (c : Sym2 (FVert kL kR))) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨_, v, hve, hvc⟩ := hadj
  have hv_not_right : ∀ i : Fin kR, v ≠ .right i := by
    intro i hi; exact hc ⟨i, hi ▸ hvc⟩
  rcases e with ⟨e, he_adj⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hve' : v = x ∨ v = y := by simpa [Sym2.mem_iff] using hve
    obtain ⟨i, hi⟩ := he
    have hi' : .right i = x ∨ .right i = y := by simpa [Sym2.mem_iff] using hi
    have hc_mid_R0 : FVert.portR0 ∈ (c : Sym2 (FVert kL kR)) → c ∈ middleEdgesSet kL kR := by
      intro hmem
      rcases c with ⟨c, hc_adj⟩
      induction c using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hmem
        cases a <;> cases b <;> simp only [familyGraph] at hc_adj
        all_goals try exact hc_adj.elim
        all_goals rcases hmem with h1 | h1 <;> try cases h1
        · right; right; right; right; left; rfl
        · right; right; right; right; right; right; left; rfl
        · right; right; right; right; left; exact Subtype.ext Sym2.eq_swap
        · right; right; right; right; right; right; left; exact Subtype.ext Sym2.eq_swap
        · exact (hc ⟨_, Sym2.mem_mk_right _ _⟩).elim
        · exact (hc ⟨_, Sym2.mem_mk_left _ _⟩).elim
    have hc_mid_R1 : FVert.portR1 ∈ (c : Sym2 (FVert kL kR)) → c ∈ middleEdgesSet kL kR := by
      intro hmem
      rcases c with ⟨c, hc_adj⟩
      induction c using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hmem
        cases a <;> cases b <;> simp only [familyGraph] at hc_adj
        all_goals try exact hc_adj.elim
        all_goals rcases hmem with h1 | h1 <;> try cases h1
        · right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; right; rfl
        · right; right; right; right; right; left; exact Subtype.ext Sym2.eq_swap
        · right; right; right; right; right; right; right; exact Subtype.ext Sym2.eq_swap
        · exact (hc ⟨_, Sym2.mem_mk_right _ _⟩).elim
        · exact (hc ⟨_, Sym2.mem_mk_left _ _⟩).elim
    cases x <;> cases y <;> simp only [familyGraph] at he_adj
    all_goals try exact he_adj.elim
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · have hv_eq : v = .portR0 := hve'.resolve_right (hv_not_right _)
      subst hv_eq
      left
      refine ⟨?_, hc_mid_R0 hvc, hvc⟩
      rcases he_adj with h0 | h1
      · left; apply Subtype.ext; simp [rightPortEdge0, Fin.ext_iff, h0]
      · right; apply Subtype.ext; simp [rightPortEdge1, Fin.ext_iff, h1]
    · rcases hi' with h | h <;> cases h
    · rcases hi' with h | h <;> cases h
    · have hv_eq : v = .portR1 := hve'.resolve_right (hv_not_right _)
      subst hv_eq
      right
      refine ⟨?_, hc_mid_R1 hvc, hvc⟩
      rcases he_adj with h2 | h3
      · left; apply Subtype.ext; simp [rightPortEdge2, Fin.ext_iff, h2]
      · right; apply Subtype.ext; simp [rightPortEdge3, Fin.ext_iff, h3]
    · have hv_eq : v = .portR0 := hve'.resolve_left (hv_not_right _)
      subst hv_eq
      left
      refine ⟨?_, hc_mid_R0 hvc, hvc⟩
      rcases he_adj with h0 | h1
      · left; apply Subtype.ext; simp [rightPortEdge0, Fin.ext_iff, h0]
      · right; apply Subtype.ext; simp [rightPortEdge1, Fin.ext_iff, h1]
    · have hv_eq : v = .portR1 := hve'.resolve_left (hv_not_right _)
      subst hv_eq
      right
      refine ⟨?_, hc_mid_R1 hvc, hvc⟩
      rcases he_adj with h2 | h3
      · left; apply Subtype.ext; simp [rightPortEdge2, Fin.ext_iff, h2]
      · right; apply Subtype.ext; simp [rightPortEdge3, Fin.ext_iff, h3]
    · rcases hve' with rfl | rfl <;> exact (hv_not_right _ rfl).elim

/-! ## Proof of Lemma 7 (`lem:run`) -/

private theorem form_extract {kL kR : ℕ} {hkL : 4 ≤ kL} {hkR : 4 ≤ kR}
    {M : (familyGraph kL kR).lineGraph.Subgraph}
    (hform : IsCrossedForm kL kR hkL hkR M ∨ IsMirrorForm kL kR hkL hkR M) :
    IsPortBlockForm kL kR hkL hkR M := by
  rcases hform with h | h
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem side_closed_of_form {kL kR : ℕ} {hkL : 4 ≤ kL} {hkR : 4 ≤ kR}
    {M : (familyGraph kL kR).lineGraph.Subgraph}
    (hform : IsPortBlockForm kL kR hkL hkR M) :
    (∀ e₁ e₂, M.Adj e₁ e₂ → (e₁ ∈ leftSideEdges kL kR ↔ e₂ ∈ leftSideEdges kL kR)) ∧
    (∀ e₁ e₂, M.Adj e₁ e₂ → (e₁ ∈ rightSideEdges kL kR ↔ e₂ ∈ rightSideEdges kL kR)) := by
  obtain ⟨hpm, hL01, hL23, hR01, hR23, hblk⟩ := hform
  have huniq := (Subgraph.isPerfectMatching_iff).mp hpm
  have hL_char : ∀ e : (familyGraph kL kR).edgeSet, e ∈ leftSideEdges kL kR ↔
      e ∈ leftBlockEdges kL kR ∨
      e = leftPortEdge0 kL kR hkL ∨ e = leftPortEdge1 kL kR hkL ∨
      e = leftPortEdge2 kL kR hkL ∨ e = leftPortEdge3 kL kR hkL := by
    intro e
    constructor
    · intro ⟨i, hi⟩
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff] at hi
        cases u <;> cases v <;> simp only [familyGraph] at he
        all_goals try exact he.elim
        · left; intro w hw; simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
        · rcases he with h0 | h1
          · right; left; apply Subtype.ext; simp [leftPortEdge0, Fin.ext_iff, h0]
          · right; right; left; apply Subtype.ext; simp [leftPortEdge1, Fin.ext_iff, h1]
        · rcases he with h2 | h3
          · right; right; right; left; apply Subtype.ext; simp [leftPortEdge2, Fin.ext_iff, h2]
          · right; right; right; right; apply Subtype.ext; simp [leftPortEdge3, Fin.ext_iff, h3]
        · rcases he with h0 | h1
          · right; left; apply Subtype.ext; simp [leftPortEdge0, Fin.ext_iff, h0]
          · right; right; left; apply Subtype.ext; simp [leftPortEdge1, Fin.ext_iff, h1]
        all_goals first
          | (rcases he with h2 | h3
             · right; right; right; left; apply Subtype.ext; simp [leftPortEdge2, Fin.ext_iff, h2]
             · right; right; right; right; apply Subtype.ext; simp [leftPortEdge3, Fin.ext_iff, h3])
          | (rcases hi with h | h <;> cases h)
    · rintro (hb | rfl | rfl | rfl | rfl)
      · rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
          obtain ⟨i, hi⟩ := hb u (Sym2.mem_mk_left u v)
          exact ⟨i, hi ▸ Sym2.mem_mk_left u v⟩
      · exact ⟨⟨0, lt_of_four_le_0 hkL⟩, Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨1, lt_of_four_le_1 hkL⟩, Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨2, lt_of_four_le_2 hkL⟩, Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨3, lt_of_four_le_3 hkL⟩, Sym2.mem_mk_right _ _⟩
  have hR_char : ∀ e : (familyGraph kL kR).edgeSet, e ∈ rightSideEdges kL kR ↔
      e ∈ rightBlockEdges kL kR ∨
      e = rightPortEdge0 kL kR hkR ∨ e = rightPortEdge1 kL kR hkR ∨
      e = rightPortEdge2 kL kR hkR ∨ e = rightPortEdge3 kL kR hkR := by
    intro e
    constructor
    · intro ⟨i, hi⟩
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff] at hi
        cases u <;> cases v <;> simp only [familyGraph] at he
        all_goals try exact he.elim
        all_goals first
          | (left; intro w hw; simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩)
          | (rcases he with h0 | h1
             · right; left; apply Subtype.ext; simp [rightPortEdge0, Fin.ext_iff, h0]
             · right; right; left; apply Subtype.ext; simp [rightPortEdge1, Fin.ext_iff, h1])
          | (rcases he with h2 | h3
             · right; right; right; left; apply Subtype.ext; simp [rightPortEdge2, Fin.ext_iff, h2]
             · right; right; right; right; apply Subtype.ext; simp [rightPortEdge3, Fin.ext_iff, h3])
          | (rcases hi with h | h <;> cases h)
    · rintro (hb | rfl | rfl | rfl | rfl)
      · rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
          obtain ⟨i, hi⟩ := hb u (Sym2.mem_mk_left u v)
          exact ⟨i, hi ▸ Sym2.mem_mk_left u v⟩
      · exact ⟨⟨0, lt_of_four_le_0 hkR⟩, Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨1, lt_of_four_le_1 hkR⟩, Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨2, lt_of_four_le_2 hkR⟩, Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨3, lt_of_four_le_3 hkR⟩, Sym2.mem_mk_right _ _⟩
  have hpartner_eq : ∀ a b c, M.Adj a b → M.Adj a c → b = c := by
    intro a b c h1 h2
    obtain ⟨w, _, hw⟩ := huniq a
    exact (hw b h1).trans (hw c h2).symm
  refine ⟨fun e₁ e₂ h12 => ?_, fun e₁ e₂ h12 => ?_⟩
  · rw [hL_char e₁, hL_char e₂]
    constructor
    · rintro (hb | rfl | rfl | rfl | rfl)
      · exact Or.inl ((hblk e₁ e₂ h12).1.mp hb)
      · exact Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ h12 hL01)))
      · exact Or.inr (Or.inl (hpartner_eq _ _ _ h12 (M.adj_symm hL01)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hpartner_eq _ _ _ h12 hL23))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ h12 (M.adj_symm hL23)))))
    · rintro (hb | rfl | rfl | rfl | rfl)
      · exact Or.inl ((hblk e₁ e₂ h12).1.mpr hb)
      · exact Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ (M.adj_symm h12) hL01)))
      · exact Or.inr (Or.inl (hpartner_eq _ _ _ (M.adj_symm h12) (M.adj_symm hL01)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hpartner_eq _ _ _ (M.adj_symm h12) hL23))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ (M.adj_symm h12) (M.adj_symm hL23)))))
  · rw [hR_char e₁, hR_char e₂]
    constructor
    · rintro (hb | rfl | rfl | rfl | rfl)
      · exact Or.inl ((hblk e₁ e₂ h12).2.mp hb)
      · exact Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ h12 hR01)))
      · exact Or.inr (Or.inl (hpartner_eq _ _ _ h12 (M.adj_symm hR01)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hpartner_eq _ _ _ h12 hR23))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ h12 (M.adj_symm hR23)))))
    · rintro (hb | rfl | rfl | rfl | rfl)
      · exact Or.inl ((hblk e₁ e₂ h12).2.mpr hb)
      · exact Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ (M.adj_symm h12) hR01)))
      · exact Or.inr (Or.inl (hpartner_eq _ _ _ (M.adj_symm h12) (M.adj_symm hR01)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hpartner_eq _ _ _ (M.adj_symm h12) hR23))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hpartner_eq _ _ _ (M.adj_symm h12) (M.adj_symm hR23)))))

/-- Rotating `p` to `u₀` and then rotating the resulting cycle to `u` gives the exact same
`support.dropLast` as rotating `p` directly to `u`. -/
theorem rotate_rotate_dropLast {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₀ u : V} (p : G.Walk v v) (hp : p.IsHamiltonianCycle)
    (hu₀ : u₀ ∈ p.support)
    (l₁ l₂ : List V) (hsplit : (p.rotate u₀ hu₀).support.dropLast = l₁ ++ u :: l₂) :
    ∃ hu : u ∈ p.support, (p.rotate u hu).support.dropLast = u :: l₂ ++ l₁ := by
  have hmem_u₀ : u₀ ∈ p.support.dropLast := hamCycle_mem_dropLast hp u₀
  obtain ⟨d₁, d₂, hd_eq⟩ := List.append_of_mem hmem_u₀
  have hq0_dl : (p.rotate u₀ hu₀).support.dropLast = u₀ :: d₂ ++ d₁ :=
    rotate_support_dropLast p hp d₁ d₂ hd_eq
  have hu_mem : u ∈ u₀ :: d₂ ++ d₁ := by rw [← hq0_dl, hsplit]; simp
  have hnd : (u₀ :: d₂ ++ d₁).Nodup := hq0_dl ▸ hamCycle_dropLast_nodup (hp.rotate hu₀)
  have hsplit_uniq : ∀ (a b c d : List V),
      u ∉ a → u ∉ c → a ++ u :: b = c ++ u :: d → a = c ∧ b = d := by
    intro a
    induction a with
    | nil =>
      intro b c d _ huc heq
      cases c with
      | nil => simp at heq; exact ⟨rfl, heq⟩
      | cons y ys =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact (huc (heq.1 ▸ List.mem_cons_self)).elim
    | cons y ys ih =>
      intro b c d hua huc heq
      cases c with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact (hua (heq.1.symm ▸ List.mem_cons_self)).elim
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        have ⟨h1, h2⟩ := ih b zs d (fun h => hua (List.mem_cons_of_mem _ h))
          (fun h => huc (List.mem_cons_of_mem _ h)) hrest
        exact ⟨congrArg (List.cons y) h1, h2⟩
  have hu_not_l1 : u ∉ l₁ := by
    have hnd2 := hsplit ▸ hamCycle_dropLast_nodup (hp.rotate hu₀)
    rw [List.nodup_append] at hnd2
    intro h; exact hnd2.2.2 u h u List.mem_cons_self rfl
  simp only [List.cons_append, List.mem_cons, List.mem_append] at hu_mem
  rcases hu_mem with rfl | hu_d2 | hu_d1
  · have hEq : l₁ ++ u :: l₂ = [] ++ u :: (d₂ ++ d₁) := by rw [← hsplit, hq0_dl]; simp
    obtain ⟨rfl, rfl⟩ := hsplit_uniq l₁ l₂ [] (d₂ ++ d₁) hu_not_l1 (by simp) hEq
    exact ⟨hu₀, by simpa using hq0_dl⟩
  · obtain ⟨x, y, rfl⟩ := List.append_of_mem hu_d2
    have hEq : l₁ ++ u :: l₂ = (u₀ :: x) ++ u :: (y ++ d₁) := by
      rw [← hsplit, hq0_dl]; simp [List.append_assoc]
    have hu_not_ux : u ∉ u₀ :: x := by
      have hnd2 : ((u₀ :: x) ++ u :: (y ++ d₁)).Nodup := by simpa [List.append_assoc] using hnd
      rw [List.nodup_append] at hnd2
      intro h; exact hnd2.2.2 u h u List.mem_cons_self rfl
    obtain ⟨rfl, rfl⟩ := hsplit_uniq l₁ l₂ (u₀ :: x) (y ++ d₁) hu_not_l1 hu_not_ux hEq
    have hp_split : p.support.dropLast = (d₁ ++ u₀ :: x) ++ u :: y := by
      rw [hd_eq]; simp [List.append_assoc]
    refine ⟨hp.mem_support u, ?_⟩
    simpa [List.append_assoc] using rotate_support_dropLast p hp (d₁ ++ u₀ :: x) y hp_split
  · obtain ⟨x, y, rfl⟩ := List.append_of_mem hu_d1
    have hEq : l₁ ++ u :: l₂ = (u₀ :: d₂ ++ x) ++ u :: y := by
      rw [← hsplit, hq0_dl]; simp [List.append_assoc]
    have hu_not_udx : u ∉ u₀ :: d₂ ++ x := by
      have hnd2 : ((u₀ :: d₂ ++ x) ++ u :: y).Nodup := by simpa [List.append_assoc] using hnd
      rw [List.nodup_append] at hnd2
      intro h; exact hnd2.2.2 u h u List.mem_cons_self rfl
    obtain ⟨rfl, rfl⟩ := hsplit_uniq l₁ l₂ (u₀ :: d₂ ++ x) y hu_not_l1 hu_not_udx hEq
    have hp_split : p.support.dropLast = x ++ u :: (l₂ ++ u₀ :: d₂) := by
      rw [hd_eq]; simp [List.append_assoc]
    refine ⟨hp.mem_support u, ?_⟩
    simpa [List.append_assoc] using rotate_support_dropLast p hp x (l₂ ++ u₀ :: d₂) hp_split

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
  have ⟨hpm, hL01, hL23, hR01, hR23, _⟩ := hform
  obtain ⟨hL_cl, hR_cl⟩ := side_closed_of_form hform
  have huniq := (Subgraph.isPerfectMatching_iff).mp hpm
  have hpartner_eq : ∀ a b c, M.Adj a b → M.Adj a c → b = c := by
    intro a b c h1 h2
    obtain ⟨w, _, hw⟩ := huniq a
    exact (hw b h1).trans (hw c h2).symm
  obtain ⟨u₀, hu₀, ps, hps_dl, hps_adj, hps_ne, hps_cyc⟩ := hamCycle_pair_list M hpm p hp hM
  let q₀ := p.rotate u₀ hu₀
  have hq₀ : q₀.IsHamiltonianCycle := hp.rotate hu₀
  have hflat_nd : (ps.flatMap (fun ab => [ab.1, ab.2])).Nodup := hps_dl ▸ hamCycle_dropLast_nodup hq₀
  have hmem_ps : ∀ e : (familyGraph kL kR).edgeSet, ∃ ab ∈ ps, ab.1 = e ∨ ab.2 = e := by
    intro e
    have hmem := hamCycle_mem_dropLast hq₀ e
    rw [hps_dl, List.mem_flatMap] at hmem
    obtain ⟨ab, hab, h⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> [exact ⟨ab, hab, Or.inl rfl⟩; exact ⟨ab, hab, Or.inr rfl⟩]
  have hrot_ps : ∀ (k : ℕ) (hk : k < ps.length) (s_ps t_ps : List _),
      ps.drop k ++ ps.take k = s_ps ++ t_ps →
      s_ps ≠ [] →
      ∃ (u : (familyGraph kL kR).edgeSet) (hu : u ∈ p.support),
        (p.rotate u hu).support.dropLast =
          s_ps.flatMap (fun ab => [ab.1, ab.2]) ++ t_ps.flatMap (fun ab => [ab.1, ab.2]) := by
    intro k hk s_ps t_ps hrot hs_ne
    have hdrop_ne : ps.drop k ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    cases hdk : ps.drop k with
    | nil => exact (hdrop_ne hdk).elim
    | cons p0 drest =>
      have hps_eq : ps = ps.take k ++ p0 :: drest := by
        rw [← hdk, List.take_append_drop]
      have hsplit : q₀.support.dropLast =
          (ps.take k).flatMap (fun ab => [ab.1, ab.2]) ++
            p0.1 :: (p0.2 :: drest.flatMap (fun ab => [ab.1, ab.2])) := by
        dsimp only [q₀]; rw [hps_dl]; conv_lhs => rw [hps_eq]
        rw [List.flatMap_append]; simp
      obtain ⟨hu, hrot_dl⟩ := rotate_rotate_dropLast p hp hu₀ _ _ hsplit
      refine ⟨p0.1, hu, ?_⟩
      rw [hrot_dl]
      have h1 : p0.1 :: (p0.2 :: drest.flatMap (fun ab => [ab.1, ab.2])) ++
          (ps.take k).flatMap (fun ab => [ab.1, ab.2]) =
          (ps.drop k ++ ps.take k).flatMap (fun ab => [ab.1, ab.2]) := by
        rw [hdk, List.flatMap_append]; simp
      rw [h1, hrot, List.flatMap_append]
  -- Split off the first and last vertices after flattening `t_ps`, handling a single pair separately.
  have hflat_split_ge2 : ∀ (tA tB : (familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet)
      (t_mid : List ((familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet)),
      ∃ rest : List (familyGraph kL kR).edgeSet,
        (tA :: t_mid ++ [tB]).flatMap (fun ab => [ab.1, ab.2]) = tA.1 :: rest ++ [tB.2] := by
    intro tA tB t_mid
    refine ⟨tA.2 :: t_mid.flatMap (fun ab => [ab.1, ab.2]) ++ [tB.1], ?_⟩
    simp [List.flatMap_append]
  have hflat_split_1 : ∀ (tA : (familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet),
      ∃ rest : List (familyGraph kL kR).edgeSet,
        ([tA]).flatMap (fun ab => [ab.1, ab.2]) = tA.1 :: rest ++ [tA.2] := by
    intro tA; exact ⟨[], by simp⟩
  constructor
  · -- Left side `leftSideEdges`
    let P0 := s(leftPortEdge0 kL kR hkL, leftPortEdge1 kL kR hkL)
    let P1 := s(leftPortEdge2 kL kR hkL, leftPortEdge3 kL kR hkL)
    have hPne : P0 ≠ P1 := by
      simp [P0, P1, Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3]
    have hout : ∃ ab ∈ ps, ab.1 ∉ leftSideEdges kL kR := by
      obtain ⟨ab, hab, h⟩ := hmem_ps (midEdge46 kL kR)
      have hmid_nL : midEdge46 kL kR ∉ leftSideEdges kL kR := by
        rintro ⟨i, hi⟩
        simp only [midEdge46, Sym2.mem_iff] at hi
        rcases hi with h1 | h1 <;> cases h1
      refine ⟨ab, hab, ?_⟩
      rcases h with h1 | h2
      · rw [h1]; exact hmid_nL
      · intro hIn; exact hmid_nL (h2 ▸ (hL_cl ab.1 ab.2 (hps_adj ab hab)).mp hIn)
    have hinner : ∃ ab ∈ ps, ab.1 ∈ leftSideEdges kL kR ∧ s(ab.1, ab.2) ≠ P0 ∧ s(ab.1, ab.2) ≠ P1 := by
      obtain ⟨eb, heb⟩ := leftSide_block_exists kL kR hkL
      obtain ⟨ab, hab, h⟩ := hmem_ps eb
      have heb_in : eb ∈ leftSideEdges kL kR := by
        rcases eb with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
          obtain ⟨i, hi⟩ := heb a (Sym2.mem_mk_left a b)
          exact ⟨i, hi ▸ Sym2.mem_mk_left a b⟩
      have hab1_in : ab.1 ∈ leftSideEdges kL kR := by
        rcases h with h1 | h2
        · rw [h1]; exact heb_in
        · exact (hL_cl ab.1 ab.2 (hps_adj ab hab)).mpr (h2 ▸ heb_in)
      have hne_port : ∀ e₀ : (familyGraph kL kR).edgeSet, e₀ ∈ leftBlockEdges kL kR →
          e₀ ≠ leftPortEdge0 kL kR hkL ∧ e₀ ≠ leftPortEdge1 kL kR hkL ∧
          e₀ ≠ leftPortEdge2 kL kR hkL ∧ e₀ ≠ leftPortEdge3 kL kR hkL := by
        intro e₀ he₀
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portL0 (Sym2.mem_mk_left _ _); cases hi
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portL0 (Sym2.mem_mk_left _ _); cases hi
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portL1 (Sym2.mem_mk_left _ _); cases hi
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portL1 (Sym2.mem_mk_left _ _); cases hi
      obtain ⟨h0, h1, h2, h3⟩ := hne_port eb heb
      refine ⟨ab, hab, hab1_in, ?_, ?_⟩
      · intro hP; simp only [P0, Sym2.eq_iff] at hP
        rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
        · exact h0 (ha1.symm.trans a)
        · exact h1 (ha1.symm.trans a)
        · exact h1 (ha2.symm.trans b)
        · exact h0 (ha2.symm.trans b)
      · intro hP; simp only [P1, Sym2.eq_iff] at hP
        rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
        · exact h2 (ha1.symm.trans a)
        · exact h3 (ha1.symm.trans a)
        · exact h3 (ha2.symm.trans b)
        · exact h2 (ha2.symm.trans b)
    have hbdry : ∀ ab ∈ ps, ab.1 ∈ leftSideEdges kL kR → ∀ c, c ∉ leftSideEdges kL kR →
        ((familyGraph kL kR).lineGraph.Adj c ab.1 ∨ (familyGraph kL kR).lineGraph.Adj ab.2 c) →
        s(ab.1, ab.2) = P0 ∨ s(ab.1, ab.2) = P1 := by
      intro ab hab hab1 c hc hadj
      have hab2 : ab.2 ∈ leftSideEdges kL kR := (hL_cl ab.1 ab.2 (hps_adj ab hab)).mp hab1
      have hMab := hps_adj ab hab
      rcases hadj with hca | hac
      · rcases leftSide_adj_outside hkL ab.1 c hab1 hc ((familyGraph kL kR).lineGraph.symm.symm _ _ hca) with
          ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
        · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) hL01; rw [h01, hp2]
        · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) (M.adj_symm hL01); rw [h01, hp2, Sym2.eq_swap]
        · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) hL23; rw [h23, hp2]
        · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) (M.adj_symm hL23); rw [h23, hp2, Sym2.eq_swap]
      · rcases leftSide_adj_outside hkL ab.2 c hab2 hc hac with
          ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
        · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) hL01; rw [h01, hp1, Sym2.eq_swap]
        · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) (M.adj_symm hL01); rw [h01, hp1]
        · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) hL23; rw [h23, hp1, Sym2.eq_swap]
        · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) (M.adj_symm hL23); rw [h23, hp1]
    obtain ⟨k, s_ps, t_ps, hk, hrot, hs_in, ht_out, pA, pB, mid_ps, hs_eq, hAB_set,
      tA, tB, t_mid, ht_cas, hadj_bA, hadj_Ba⟩ :=
      side_stretch_of_two_port_pairs ps hps_ne hflat_nd hps_cyc (leftSideEdges kL kR) P0 P1 hPne
        (fun ab hab => hL_cl ab.1 ab.2 (hps_adj ab hab)) hout hinner hbdry
    have hs_ne : s_ps ≠ [] := by rw [hs_eq]; simp
    obtain ⟨u, hu, hrot_dl⟩ := hrot_ps k hk s_ps t_ps hrot hs_ne
    have hrest_ex : ∃ rest, t_ps.flatMap (fun ab => [ab.1, ab.2]) = tA.1 :: rest ++ [tB.2] := by
      rcases ht_cas with ht_eq | ⟨ht_eq, rfl⟩
      · rw [ht_eq]; exact hflat_split_ge2 tA tB t_mid
      · rw [ht_eq]; exact hflat_split_1 tB
    obtain ⟨rest, hrest_eq⟩ := hrest_ex
    have hs_flat : s_ps.flatMap (fun ab => [ab.1, ab.2]) =
        [pA.1, pA.2] ++ mid_ps.flatMap (fun ab => [ab.1, ab.2]) ++ [pB.1, pB.2] := by
      rw [hs_eq]; simp [List.flatMap_append]
    have hrot_dl' : (p.rotate u hu).support.dropLast =
        ([pA.1, pA.2] ++ mid_ps.flatMap (fun ab => [ab.1, ab.2]) ++ [pB.1, pB.2]) ++ (tA.1 :: rest ++ [tB.2]) := by
      rw [hrot_dl, hs_flat, hrest_eq]
    have hs_iff : ∀ e, e ∈ ([pA.1, pA.2] ++ mid_ps.flatMap (fun ab => [ab.1, ab.2]) ++ [pB.1, pB.2]) ↔
        e ∈ leftSideEdges kL kR := by
      intro e
      rw [← hs_flat, List.mem_flatMap]
      constructor
      · rintro ⟨ab, hab, hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (hs_in ab hab).1
        · exact (hs_in ab hab).2
      · intro heS
        have hmem_dl := hamCycle_mem_dropLast (hp.rotate hu) e
        rw [hrot_dl, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hmem_dl
        rcases hmem_dl with h1 | ⟨ab, hab, hm⟩
        · exact h1
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact (ht_out ab hab).1 heS
          · exact (ht_out ab hab).2 heS
    -- Deduce `tB.2` and `tA.1` are middle edges at distinct left ports!
    have hpA_in : pA.1 ∈ leftSideEdges kL kR := (hs_in pA (by rw [hs_eq]; simp)).1
    have hpB_in : pB.2 ∈ leftSideEdges kL kR := (hs_in pB (by rw [hs_eq]; simp)).2
    have htB_out : tB.2 ∉ leftSideEdges kL kR := by
      rcases ht_cas with ht_eq | ⟨ht_eq, hBA⟩
      · exact (ht_out tB (by rw [ht_eq]; simp)).2
      · exact (ht_out tB (by rw [ht_eq, hBA]; simp)).2
    have htA_out : tA.1 ∉ leftSideEdges kL kR := by
      rcases ht_cas with ht_eq | ⟨ht_eq, _⟩
      · exact (ht_out tA (by rw [ht_eq]; simp)).1
      · exact (ht_out tA (by rw [ht_eq]; simp)).1
    have hcaseA := leftSide_adj_outside hkL pA.1 tB.2 hpA_in htB_out
      ((familyGraph kL kR).lineGraph.symm.symm _ _ hadj_bA)
    have hcaseB := leftSide_adj_outside hkL pB.2 tA.1 hpB_in htA_out hadj_Ba
    have hpA_mem : pA ∈ ps := by
      have : pA ∈ ps.drop k ++ ps.take k := by rw [hrot, hs_eq]; simp
      exact (List.perm_append_comm.trans (by simp [List.take_append_drop])).mem_iff.mp this
    have hpB_mem : pB ∈ ps := by
      have : pB ∈ ps.drop k ++ ps.take k := by rw [hrot, hs_eq]; simp
      exact (List.perm_append_comm.trans (by simp [List.take_append_drop])).mem_iff.mp this
    have hAB_ne : s(pA.1, pA.2) ≠ s(pB.1, pB.2) := by
      intro heq
      have h1 : P0 ∈ ({s(pA.1, pA.2), s(pB.1, pB.2)} : Set _) := hAB_set.symm ▸ Set.mem_insert P0 _
      have h2 : P1 ∈ ({s(pA.1, pA.2), s(pB.1, pB.2)} : Set _) := hAB_set.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton P1)
      rw [heq] at h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at h1 h2
      exact hPne (h1.trans h2.symm)
    refine ⟨u, hu, pA.1, pA.2, pB.1, pB.2, tB.2, tA.1, mid_ps.flatMap (fun ab => [ab.1, ab.2]), rest,
      hrot_dl', hs_iff, hAB_set, ?_, ?_, ?_⟩
    · rcases hcaseA with ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩ <;> exact hmid
    · rcases hcaseB with ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩ <;> exact hmid
    · rcases hcaseA with ⟨hA01, _, hbL0⟩ | ⟨hA23, _, hbL1⟩ <;>
      rcases hcaseB with ⟨hB01, _, haL0⟩ | ⟨hB23, _, haL1⟩
      · exfalso
        have hAeq : s(pA.1, pA.2) = P0 := by
          rcases hA01 with h | h
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) hL01; rw [h, hp2]
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) (M.adj_symm hL01); rw [h, hp2, Sym2.eq_swap]
        have hBeq : s(pB.1, pB.2) = P0 := by
          rcases hB01 with h | h
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) hL01; rw [h, hp1, Sym2.eq_swap]
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) (M.adj_symm hL01); rw [h, hp1]
        exact hAB_ne (hAeq.trans hBeq.symm)
      · exact Or.inl ⟨hbL0, haL1⟩
      · exact Or.inr ⟨hbL1, haL0⟩
      · exfalso
        have hAeq : s(pA.1, pA.2) = P1 := by
          rcases hA23 with h | h
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) hL23; rw [h, hp2]
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) (M.adj_symm hL23); rw [h, hp2, Sym2.eq_swap]
        have hBeq : s(pB.1, pB.2) = P1 := by
          rcases hB23 with h | h
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) hL23; rw [h, hp1, Sym2.eq_swap]
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) (M.adj_symm hL23); rw [h, hp1]
        exact hAB_ne (hAeq.trans hBeq.symm)
  · -- Right side `rightSideEdges` (completely symmetric!)
    let P0 := s(rightPortEdge0 kL kR hkR, rightPortEdge1 kL kR hkR)
    let P1 := s(rightPortEdge2 kL kR hkR, rightPortEdge3 kL kR hkR)
    have hPne : P0 ≠ P1 := by
      simp [P0, P1, Subtype.ext_iff, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3]
    have hout : ∃ ab ∈ ps, ab.1 ∉ rightSideEdges kL kR := by
      obtain ⟨ab, hab, h⟩ := hmem_ps (midEdge46 kL kR)
      have hmid_nR : midEdge46 kL kR ∉ rightSideEdges kL kR := by
        rintro ⟨i, hi⟩
        simp only [midEdge46, Sym2.mem_iff] at hi
        rcases hi with h1 | h1 <;> cases h1
      refine ⟨ab, hab, ?_⟩
      rcases h with h1 | h2
      · rw [h1]; exact hmid_nR
      · intro hIn; exact hmid_nR (h2 ▸ (hR_cl ab.1 ab.2 (hps_adj ab hab)).mp hIn)
    have hinner : ∃ ab ∈ ps, ab.1 ∈ rightSideEdges kL kR ∧ s(ab.1, ab.2) ≠ P0 ∧ s(ab.1, ab.2) ≠ P1 := by
      obtain ⟨eb, heb⟩ := rightSide_block_exists kL kR hkR
      obtain ⟨ab, hab, h⟩ := hmem_ps eb
      have heb_in : eb ∈ rightSideEdges kL kR := by
        rcases eb with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
          obtain ⟨i, hi⟩ := heb a (Sym2.mem_mk_left a b)
          exact ⟨i, hi ▸ Sym2.mem_mk_left a b⟩
      have hab1_in : ab.1 ∈ rightSideEdges kL kR := by
        rcases h with h1 | h2
        · rw [h1]; exact heb_in
        · exact (hR_cl ab.1 ab.2 (hps_adj ab hab)).mpr (h2 ▸ heb_in)
      have hne_port : ∀ e₀ : (familyGraph kL kR).edgeSet, e₀ ∈ rightBlockEdges kL kR →
          e₀ ≠ rightPortEdge0 kL kR hkR ∧ e₀ ≠ rightPortEdge1 kL kR hkR ∧
          e₀ ≠ rightPortEdge2 kL kR hkR ∧ e₀ ≠ rightPortEdge3 kL kR hkR := by
        intro e₀ he₀
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portR0 (Sym2.mem_mk_left _ _); cases hi
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portR0 (Sym2.mem_mk_left _ _); cases hi
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portR1 (Sym2.mem_mk_left _ _); cases hi
        · rw [h] at he₀; obtain ⟨_, hi⟩ := he₀ .portR1 (Sym2.mem_mk_left _ _); cases hi
      obtain ⟨h0, h1, h2, h3⟩ := hne_port eb heb
      refine ⟨ab, hab, hab1_in, ?_, ?_⟩
      · intro hP; simp only [P0, Sym2.eq_iff] at hP
        rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
        · exact h0 (ha1.symm.trans a)
        · exact h1 (ha1.symm.trans a)
        · exact h1 (ha2.symm.trans b)
        · exact h0 (ha2.symm.trans b)
      · intro hP; simp only [P1, Sym2.eq_iff] at hP
        rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
        · exact h2 (ha1.symm.trans a)
        · exact h3 (ha1.symm.trans a)
        · exact h3 (ha2.symm.trans b)
        · exact h2 (ha2.symm.trans b)
    have hbdry : ∀ ab ∈ ps, ab.1 ∈ rightSideEdges kL kR → ∀ c, c ∉ rightSideEdges kL kR →
        ((familyGraph kL kR).lineGraph.Adj c ab.1 ∨ (familyGraph kL kR).lineGraph.Adj ab.2 c) →
        s(ab.1, ab.2) = P0 ∨ s(ab.1, ab.2) = P1 := by
      intro ab hab hab1 c hc hadj
      have hab2 : ab.2 ∈ rightSideEdges kL kR := (hR_cl ab.1 ab.2 (hps_adj ab hab)).mp hab1
      have hMab := hps_adj ab hab
      rcases hadj with hca | hac
      · rcases rightSide_adj_outside hkR ab.1 c hab1 hc ((familyGraph kL kR).lineGraph.symm.symm _ _ hca) with
          ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
        · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) hR01; rw [h01, hp2]
        · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) (M.adj_symm hR01); rw [h01, hp2, Sym2.eq_swap]
        · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) hR23; rw [h23, hp2]
        · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) (M.adj_symm hR23); rw [h23, hp2, Sym2.eq_swap]
      · rcases rightSide_adj_outside hkR ab.2 c hab2 hc hac with
          ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
        · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) hR01; rw [h01, hp1, Sym2.eq_swap]
        · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) (M.adj_symm hR01); rw [h01, hp1]
        · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) hR23; rw [h23, hp1, Sym2.eq_swap]
        · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) (M.adj_symm hR23); rw [h23, hp1]
    obtain ⟨k, s_ps, t_ps, hk, hrot, hs_in, ht_out, pA, pB, mid_ps, hs_eq, hAB_set,
      tA, tB, t_mid, ht_cas, hadj_bA, hadj_Ba⟩ :=
      side_stretch_of_two_port_pairs ps hps_ne hflat_nd hps_cyc (rightSideEdges kL kR) P0 P1 hPne
        (fun ab hab => hR_cl ab.1 ab.2 (hps_adj ab hab)) hout hinner hbdry
    have hs_ne : s_ps ≠ [] := by rw [hs_eq]; simp
    obtain ⟨u, hu, hrot_dl⟩ := hrot_ps k hk s_ps t_ps hrot hs_ne
    have hrest_ex : ∃ rest, t_ps.flatMap (fun ab => [ab.1, ab.2]) = tA.1 :: rest ++ [tB.2] := by
      rcases ht_cas with ht_eq | ⟨ht_eq, rfl⟩
      · rw [ht_eq]; exact hflat_split_ge2 tA tB t_mid
      · rw [ht_eq]; exact hflat_split_1 tB
    obtain ⟨rest, hrest_eq⟩ := hrest_ex
    have hs_flat : s_ps.flatMap (fun ab => [ab.1, ab.2]) =
        [pA.1, pA.2] ++ mid_ps.flatMap (fun ab => [ab.1, ab.2]) ++ [pB.1, pB.2] := by
      rw [hs_eq]; simp [List.flatMap_append]
    have hrot_dl' : (p.rotate u hu).support.dropLast =
        ([pA.1, pA.2] ++ mid_ps.flatMap (fun ab => [ab.1, ab.2]) ++ [pB.1, pB.2]) ++ (tA.1 :: rest ++ [tB.2]) := by
      rw [hrot_dl, hs_flat, hrest_eq]
    have hs_iff : ∀ e, e ∈ ([pA.1, pA.2] ++ mid_ps.flatMap (fun ab => [ab.1, ab.2]) ++ [pB.1, pB.2]) ↔
        e ∈ rightSideEdges kL kR := by
      intro e
      rw [← hs_flat, List.mem_flatMap]
      constructor
      · rintro ⟨ab, hab, hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact (hs_in ab hab).1
        · exact (hs_in ab hab).2
      · intro heS
        have hmem_dl := hamCycle_mem_dropLast (hp.rotate hu) e
        rw [hrot_dl, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hmem_dl
        rcases hmem_dl with h1 | ⟨ab, hab, hm⟩
        · exact h1
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact (ht_out ab hab).1 heS
          · exact (ht_out ab hab).2 heS
    have hpA_in : pA.1 ∈ rightSideEdges kL kR := (hs_in pA (by rw [hs_eq]; simp)).1
    have hpB_in : pB.2 ∈ rightSideEdges kL kR := (hs_in pB (by rw [hs_eq]; simp)).2
    have htB_out : tB.2 ∉ rightSideEdges kL kR := by
      rcases ht_cas with ht_eq | ⟨ht_eq, hBA⟩
      · exact (ht_out tB (by rw [ht_eq]; simp)).2
      · exact (ht_out tB (by rw [ht_eq, hBA]; simp)).2
    have htA_out : tA.1 ∉ rightSideEdges kL kR := by
      rcases ht_cas with ht_eq | ⟨ht_eq, _⟩
      · exact (ht_out tA (by rw [ht_eq]; simp)).1
      · exact (ht_out tA (by rw [ht_eq]; simp)).1
    have hcaseA := rightSide_adj_outside hkR pA.1 tB.2 hpA_in htB_out
      ((familyGraph kL kR).lineGraph.symm.symm _ _ hadj_bA)
    have hcaseB := rightSide_adj_outside hkR pB.2 tA.1 hpB_in htA_out hadj_Ba
    have hpA_mem : pA ∈ ps := by
      have : pA ∈ ps.drop k ++ ps.take k := by rw [hrot, hs_eq]; simp
      exact (List.perm_append_comm.trans (by simp [List.take_append_drop])).mem_iff.mp this
    have hpB_mem : pB ∈ ps := by
      have : pB ∈ ps.drop k ++ ps.take k := by rw [hrot, hs_eq]; simp
      exact (List.perm_append_comm.trans (by simp [List.take_append_drop])).mem_iff.mp this
    have hAB_ne : s(pA.1, pA.2) ≠ s(pB.1, pB.2) := by
      intro heq
      have h1 : P0 ∈ ({s(pA.1, pA.2), s(pB.1, pB.2)} : Set _) := hAB_set.symm ▸ Set.mem_insert P0 _
      have h2 : P1 ∈ ({s(pA.1, pA.2), s(pB.1, pB.2)} : Set _) := hAB_set.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton P1)
      rw [heq] at h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at h1 h2
      exact hPne (h1.trans h2.symm)
    refine ⟨u, hu, pA.1, pA.2, pB.1, pB.2, tB.2, tA.1, mid_ps.flatMap (fun ab => [ab.1, ab.2]), rest,
      hrot_dl', hs_iff, hAB_set, ?_, ?_, ?_⟩
    · rcases hcaseA with ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩ <;> exact hmid
    · rcases hcaseB with ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩ <;> exact hmid
    · rcases hcaseA with ⟨hA01, _, hbR0⟩ | ⟨hA23, _, hbR1⟩ <;>
      rcases hcaseB with ⟨hB01, _, haR0⟩ | ⟨hB23, _, haR1⟩
      · exfalso
        have hAeq : s(pA.1, pA.2) = P0 := by
          rcases hA01 with h | h
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) hR01; rw [h, hp2]
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) (M.adj_symm hR01); rw [h, hp2, Sym2.eq_swap]
        have hBeq : s(pB.1, pB.2) = P0 := by
          rcases hB01 with h | h
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) hR01; rw [h, hp1, Sym2.eq_swap]
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) (M.adj_symm hR01); rw [h, hp1]
        exact hAB_ne (hAeq.trans hBeq.symm)
      · exact Or.inl ⟨hbR0, haR1⟩
      · exact Or.inr ⟨hbR1, haR0⟩
      · exfalso
        have hAeq : s(pA.1, pA.2) = P1 := by
          rcases hA23 with h | h
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) hR23; rw [h, hp2]
          · have hp2 := hpartner_eq _ _ _ (h ▸ hps_adj pA hpA_mem) (M.adj_symm hR23); rw [h, hp2, Sym2.eq_swap]
        have hBeq : s(pB.1, pB.2) = P1 := by
          rcases hB23 with h | h
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) hR23; rw [h, hp1, Sym2.eq_swap]
          · have hp1 := hpartner_eq _ _ _ (M.adj_symm (h ▸ hps_adj pB hpB_mem)) (M.adj_symm hR23); rw [h, hp1]
        exact hAB_ne (hAeq.trans hBeq.symm)

/-! ## Proof of Lemma 8 (`lem:middle`) via finite 6-unit cycle check -/

private inductive MidEdge6 where
  | e46 | e47 | e56 | e57 | e68 | e69 | e78 | e79
  deriving DecidableEq

private def midVerts : MidEdge6 → Fin 6 × Fin 6
  | .e46 => (0, 2) | .e47 => (0, 3) | .e56 => (1, 2) | .e57 => (1, 3)
  | .e68 => (2, 4) | .e69 => (2, 5) | .e78 => (3, 4) | .e79 => (3, 5)

private def midHasPort (e : MidEdge6) (p : Fin 6) : Bool :=
  let (a, b) := midVerts e
  decide (a = p ∨ b = p)

private def midEdgesShare (e₁ e₂ : MidEdge6) : Bool :=
  let (a, b) := midVerts e₁
  let (c, d) := midVerts e₂
  decide (e₁ ≠ e₂ ∧ (a = c ∨ a = d ∨ b = c ∨ b = d))

private inductive Unit6 where
  | uL | uR | p1 | p2 | p3 | p4
  deriving DecidableEq

private def midPairOf (isMirror : Bool) : Unit6 → Option (MidEdge6 × MidEdge6)
  | .p1 => some (if isMirror then (.e46, .e68) else (.e46, .e69))
  | .p2 => some (if isMirror then (.e56, .e69) else (.e56, .e68))
  | .p3 => some (if isMirror then (.e47, .e79) else (.e47, .e78))
  | .p4 => some (if isMirror then (.e57, .e78) else (.e57, .e79))
  | _   => none

private def orientedMid (isMirror : Bool) (u : Unit6) (fl : Bool) : Option (MidEdge6 × MidEdge6) :=
  (midPairOf isMirror u).map fun (a, b) => if fl then (b, a) else (a, b)

/-- Compatibility of two consecutive oriented units in the 6-unit collapsed cycle. -/
private def unitCompat (isMirror : Bool) (u₁ u₂ : Unit6 × Bool) : Bool :=
  match u₁.1, u₂.1 with
  | .uL, .uL => false
  | .uL, .uR => false
  | .uR, .uL => false
  | .uR, .uR => false
  | .uL, _ =>
    let exitPort : Fin 6 := if u₁.2 then 0 else 1
    match orientedMid isMirror u₂.1 u₂.2 with
    | some (eIn, _) => midHasPort eIn exitPort
    | none => false
  | .uR, _ =>
    let exitPort : Fin 6 := if u₁.2 then 4 else 5
    match orientedMid isMirror u₂.1 u₂.2 with
    | some (eIn, _) => midHasPort eIn exitPort
    | none => false
  | _, .uL =>
    let enterPort : Fin 6 := if u₂.2 then 1 else 0
    match orientedMid isMirror u₁.1 u₁.2 with
    | some (_, eOut) => midHasPort eOut enterPort
    | none => false
  | _, .uR =>
    let enterPort : Fin 6 := if u₂.2 then 5 else 4
    match orientedMid isMirror u₁.1 u₁.2 with
    | some (_, eOut) => midHasPort eOut enterPort
    | none => false
  | _, _ =>
    match orientedMid isMirror u₁.1 u₁.2, orientedMid isMirror u₂.1 u₂.2 with
    | some (_, eOut), some (eIn, _) => midEdgesShare eOut eIn
    | _, _ => false

private def canClose6Aux (isMirror : Bool) (cur start : Unit6 × Bool) : ℕ → List Unit6 → Bool
  | _, [] => unitCompat isMirror cur start
  | 0, _ :: _ => false
  | n + 1, rem =>
    rem.any fun nxt =>
      [false, true].any fun fl =>
        unitCompat isMirror cur (nxt, fl) && canClose6Aux isMirror (nxt, fl) start n (rem.erase nxt)

private def canClose6 (isMirror : Bool) (cur start : Unit6 × Bool) (rem : List Unit6) : Bool :=
  canClose6Aux isMirror cur start rem.length rem

private theorem no_six_unit_cycle (isMirror : Bool) :
    [false, true].any (fun fl =>
      canClose6 isMirror (.uL, fl) (.uL, fl) [.uR, .p1, .p2, .p3, .p4]) = false := by
  cases isMirror <;> rfl

private theorem canClose6Aux_of_path (isMirror : Bool) (start : Unit6 × Bool) :
    ∀ (n : ℕ) (rem : List Unit6) (path : List (Unit6 × Bool)) (cur : Unit6 × Bool),
      rem.length ≤ n →
      (path.map Prod.fst).Perm rem →
      (∀ (i : ℕ) (hi : i < (cur :: path).length),
        let a := (cur :: path)[i]'hi
        let b := if h : i + 1 < (cur :: path).length then (cur :: path)[i + 1]'h else start
        unitCompat isMirror a b = true) →
      canClose6Aux isMirror cur start n rem = true
  | _, [], path, cur, _, hperm, hchain => by
      have hnil : path = [] := by
        have hlen := hperm.length_eq
        simp only [List.length_map, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero hlen
      subst hnil
      have h0 := hchain 0 (by simp)
      simpa [canClose6Aux] using h0
  | 0, _ :: _, _, _, hle, _, _ => by simp at hle
  | n + 1, r :: rs, path, cur, hle, hperm, hchain => by
      cases path with
      | nil =>
        have hlen := hperm.length_eq; simp at hlen
      | cons nxt rest =>
        have hnxt_mem : nxt.1 ∈ r :: rs := hperm.mem_iff.mp List.mem_cons_self
        have hstep0 : unitCompat isMirror cur nxt = true := by
          have h0 := hchain 0 (by simp)
          simpa using h0
        have hperm' : (rest.map Prod.fst).Perm ((r :: rs).erase nxt.1) := by
          have h1 : (nxt.1 :: rest.map Prod.fst).Perm (nxt.1 :: (r :: rs).erase nxt.1) :=
            hperm.trans (List.perm_cons_erase hnxt_mem)
          exact (List.perm_cons nxt.1).mp h1
        have hlen_er : ((r :: rs).erase nxt.1).length ≤ n := by
          have h1 := List.length_erase_of_mem hnxt_mem
          simp only [List.length_cons] at hle h1
          omega
        have hih := canClose6Aux_of_path isMirror start n ((r :: rs).erase nxt.1) rest nxt hlen_er hperm' (fun i hi => by
          have hi' : i + 1 < (cur :: nxt :: rest).length := Nat.succ_lt_succ hi
          have h := hchain (i + 1) hi'
          by_cases hlt : i + 1 < (nxt :: rest).length
          · simpa [hlt, Nat.succ_lt_succ hlt] using h
          · have hlt' : ¬ (i + 1 + 1 < (cur :: nxt :: rest).length) := by simp at hlt ⊢; omega
            simpa [hlt, hlt'] using h)
        unfold canClose6Aux
        rw [List.any_eq_true]
        refine ⟨nxt.1, hnxt_mem, ?_⟩
        rw [List.any_eq_true]
        refine ⟨nxt.2, by cases nxt.2 <;> simp, ?_⟩
        simp [hstep0, hih]

private theorem canClose6_of_path (isMirror : Bool) (start : Unit6 × Bool)
    (rem : List Unit6) (path : List (Unit6 × Bool)) (cur : Unit6 × Bool)
    (hperm : (path.map Prod.fst).Perm rem)
    (hchain : ∀ (i : ℕ) (hi : i < (cur :: path).length),
      let a := (cur :: path)[i]'hi
      let b := if h : i + 1 < (cur :: path).length then (cur :: path)[i + 1]'h else start
      unitCompat isMirror a b = true) :
    canClose6 isMirror cur start rem = true :=
  canClose6Aux_of_path isMirror start rem.length rem path cur le_rfl hperm hchain

private def midEdgeCode (kL kR : ℕ) (e : (familyGraph kL kR).edgeSet) : MidEdge6 :=
  if e = midEdge46 kL kR then .e46
  else if e = midEdge47 kL kR then .e47
  else if e = midEdge56 kL kR then .e56
  else if e = midEdge57 kL kR then .e57
  else if e = midEdge68 kL kR then .e68
  else if e = midEdge69 kL kR then .e69
  else if e = midEdge78 kL kR then .e78
  else .e79

private theorem midEdgeCode_46 (kL kR : ℕ) : midEdgeCode kL kR (midEdge46 kL kR) = .e46 := by
  simp [midEdgeCode]

private theorem midEdgeCode_47 (kL kR : ℕ) : midEdgeCode kL kR (midEdge47 kL kR) = .e47 := by
  simp [midEdgeCode, Subtype.ext_iff, midEdge46, midEdge47]

private theorem midEdgeCode_56 (kL kR : ℕ) : midEdgeCode kL kR (midEdge56 kL kR) = .e56 := by
  simp [midEdgeCode, Subtype.ext_iff, midEdge46, midEdge47, midEdge56]

private theorem midEdgeCode_57 (kL kR : ℕ) : midEdgeCode kL kR (midEdge57 kL kR) = .e57 := by
  simp [midEdgeCode, Subtype.ext_iff, midEdge46, midEdge47, midEdge56, midEdge57]

private theorem midEdgeCode_68 (kL kR : ℕ) : midEdgeCode kL kR (midEdge68 kL kR) = .e68 := by
  simp [midEdgeCode, Subtype.ext_iff, midEdge46, midEdge47, midEdge56, midEdge57, midEdge68]

private theorem midEdgeCode_69 (kL kR : ℕ) : midEdgeCode kL kR (midEdge69 kL kR) = .e69 := by
  simp [midEdgeCode, Subtype.ext_iff, midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69]

private theorem midEdgeCode_78 (kL kR : ℕ) : midEdgeCode kL kR (midEdge78 kL kR) = .e78 := by
  simp [midEdgeCode, Subtype.ext_iff, midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78]

private theorem midEdgeCode_79 (kL kR : ℕ) : midEdgeCode kL kR (midEdge79 kL kR) = .e79 := by
  simp [midEdgeCode, Subtype.ext_iff, midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79]

private def midEdgeOfCode (kL kR : ℕ) : MidEdge6 → (familyGraph kL kR).edgeSet
  | .e46 => midEdge46 kL kR
  | .e47 => midEdge47 kL kR
  | .e56 => midEdge56 kL kR
  | .e57 => midEdge57 kL kR
  | .e68 => midEdge68 kL kR
  | .e69 => midEdge69 kL kR
  | .e78 => midEdge78 kL kR
  | .e79 => midEdge79 kL kR

private theorem midEdgeOfCode_code {kL kR : ℕ} {e : (familyGraph kL kR).edgeSet}
    (he : e ∈ middleEdgesSet kL kR) :
    midEdgeOfCode kL kR (midEdgeCode kL kR e) = e := by
  simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [midEdgeCode_46]; rfl
  · rw [midEdgeCode_47]; rfl
  · rw [midEdgeCode_56]; rfl
  · rw [midEdgeCode_57]; rfl
  · rw [midEdgeCode_68]; rfl
  · rw [midEdgeCode_69]; rfl
  · rw [midEdgeCode_78]; rfl
  · rw [midEdgeCode_79]; rfl

private theorem midEdgeCode_inj {kL kR : ℕ} {x y : (familyGraph kL kR).edgeSet}
    (hx : x ∈ middleEdgesSet kL kR) (hy : y ∈ middleEdgesSet kL kR)
    (hxy : midEdgeCode kL kR x = midEdgeCode kL kR y) : x = y := by
  rw [← midEdgeOfCode_code hx, ← midEdgeOfCode_code hy, hxy]

private def midCodeToUnit (isMirror : Bool) : MidEdge6 → Unit6 × Bool
  | .e46 => (.p1, false)
  | .e56 => (.p2, false)
  | .e47 => (.p3, false)
  | .e57 => (.p4, false)
  | .e68 => if isMirror then (.p1, true) else (.p2, true)
  | .e69 => if isMirror then (.p2, true) else (.p1, true)
  | .e78 => if isMirror then (.p4, true) else (.p3, true)
  | .e79 => if isMirror then (.p3, true) else (.p4, true)

private theorem midCodeToUnit_eq_of_orientedMid (isMirror : Bool) (u : Unit6) (fl : Bool)
    (c₁ c₂ : MidEdge6) (hu : u = .p1 ∨ u = .p2 ∨ u = .p3 ∨ u = .p4)
    (hor : orientedMid isMirror u fl = some (c₁, c₂)) :
    midCodeToUnit isMirror c₁ = (u, fl) := by
  rcases hu with rfl | rfl | rfl | rfl <;> cases fl <;> cases isMirror <;>
    simp [orientedMid, midPairOf] at hor <;> rcases hor with ⟨rfl, rfl⟩ <;> rfl

private theorem midEdge_not_leftSide {kL kR : ℕ} {e : (familyGraph kL kR).edgeSet}
    (he : e ∈ middleEdgesSet kL kR) : e ∉ leftSideEdges kL kR := by
  simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rintro ⟨_, hi⟩
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79, Sym2.mem_iff] at hi

private theorem midEdge_not_rightSide {kL kR : ℕ} {e : (familyGraph kL kR).edgeSet}
    (he : e ∈ middleEdgesSet kL kR) : e ∉ rightSideEdges kL kR := by
  simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rintro ⟨_, hi⟩
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79, Sym2.mem_iff] at hi

private theorem midEdge_adj_share {kL kR : ℕ} {e₁ e₂ : (familyGraph kL kR).edgeSet}
    (hm1 : e₁ ∈ middleEdgesSet kL kR) (hm2 : e₂ ∈ middleEdgesSet kL kR)
    (hadj : (familyGraph kL kR).lineGraph.Adj e₁ e₂) :
    midEdgesShare (midEdgeCode kL kR e₁) (midEdgeCode kL kR e₂) = true := by
  rw [← midEdgeOfCode_code hm1, ← midEdgeOfCode_code hm2] at hadj
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  generalize midEdgeCode kL kR e₁ = c₁ at hadj ⊢
  generalize midEdgeCode kL kR e₂ = c₂ at hadj ⊢
  cases c₁ <;> cases c₂
  all_goals first
    | rfl
    | exact (hadj.1 rfl).elim
    | (exfalso; obtain ⟨_, w, hw1, hw2⟩ := hadj;
       simp [midEdgeOfCode, midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79, Sym2.mem_iff] at hw1 hw2;
       rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> cases h)

private theorem leftSide_adj_midPort {kL kR : ℕ} (hkL : 4 ≤ kL)
    (e eM : (familyGraph kL kR).edgeSet)
    (heS : e ∈ leftSideEdges kL kR) (heM : eM ∈ middleEdgesSet kL kR)
    (hadj : (familyGraph kL kR).lineGraph.Adj e eM) :
    ((e = leftPortEdge0 kL kR hkL ∨ e = leftPortEdge1 kL kR hkL) ∧ midHasPort (midEdgeCode kL kR eM) 0 = true) ∨
    ((e = leftPortEdge2 kL kR hkL ∨ e = leftPortEdge3 kL kR hkL) ∧ midHasPort (midEdgeCode kL kR eM) 1 = true) := by
  rcases leftSide_adj_outside hkL e eM heS (midEdge_not_leftSide heM) hadj with ⟨h01, _, hmem⟩ | ⟨h23, _, hmem⟩
  · left; refine ⟨h01, ?_⟩
    rw [← midEdgeOfCode_code heM] at hmem
    cases h : midEdgeCode kL kR eM <;> rw [h] at hmem
    all_goals first | rfl | (simp [midEdgeOfCode, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79, Sym2.mem_iff] at hmem)
  · right; refine ⟨h23, ?_⟩
    rw [← midEdgeOfCode_code heM] at hmem
    cases h : midEdgeCode kL kR eM <;> rw [h] at hmem
    all_goals first | rfl | (simp [midEdgeOfCode, midEdge46, midEdge47, midEdge68, midEdge69, midEdge78, midEdge79, Sym2.mem_iff] at hmem)

private theorem rightSide_adj_midPort {kL kR : ℕ} (hkR : 4 ≤ kR)
    (e eM : (familyGraph kL kR).edgeSet)
    (heS : e ∈ rightSideEdges kL kR) (heM : eM ∈ middleEdgesSet kL kR)
    (hadj : (familyGraph kL kR).lineGraph.Adj e eM) :
    ((e = rightPortEdge0 kL kR hkR ∨ e = rightPortEdge1 kL kR hkR) ∧ midHasPort (midEdgeCode kL kR eM) 4 = true) ∨
    ((e = rightPortEdge2 kL kR hkR ∨ e = rightPortEdge3 kL kR hkR) ∧ midHasPort (midEdgeCode kL kR eM) 5 = true) := by
  rcases rightSide_adj_outside hkR e eM heS (midEdge_not_rightSide heM) hadj with ⟨h01, _, hmem⟩ | ⟨h23, _, hmem⟩
  · left; refine ⟨h01, ?_⟩
    rw [← midEdgeOfCode_code heM] at hmem
    cases h : midEdgeCode kL kR eM <;> rw [h] at hmem
    all_goals first | rfl | (simp [midEdgeOfCode, midEdge46, midEdge47, midEdge56, midEdge57, midEdge69, midEdge79, Sym2.mem_iff] at hmem)
  · right; refine ⟨h23, ?_⟩
    rw [← midEdgeOfCode_code heM] at hmem
    cases h : midEdgeCode kL kR eM <;> rw [h] at hmem
    all_goals first | rfl | (simp [midEdgeOfCode, midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge78, Sym2.mem_iff] at hmem)

private theorem no_four_seg_middle_cycle {kL kR : ℕ} (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
    (isMirror flL flR : Bool)
    (qs sL sR m₁ m₂ : List ((familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet))
    (pLA pLB pRA pRB : (familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet)
    (hqs_eq_4 : qs = sL ++ m₁ ++ sR ++ m₂)
    (hqs_cyc : ∀ (i : ℕ) (hi : i < qs.length),
      (familyGraph kL kR).lineGraph.Adj (qs[i]'hi).2 (qs[(i + 1) % qs.length]'(Nat.mod_lt _ (by omega))).1)
    (hsL_pos : 0 < sL.length) (hsR_pos : 0 < sR.length)
    (hsL_head : sL[0]'hsL_pos = pLA) (hsL_last : sL[sL.length - 1]'(by omega) = pLB)
    (hsR_head : sR[0]'hsR_pos = pRA) (hsR_last : sR[sR.length - 1]'(by omega) = pRB)
    (hpLA_in : pLA.1 ∈ leftSideEdges kL kR) (hpLB_in : pLB.2 ∈ leftSideEdges kL kR)
    (hpRA_in : pRA.1 ∈ rightSideEdges kL kR) (hpRB_in : pRB.2 ∈ rightSideEdges kL kR)
    (hL_ports :
      (flL = false → (pLA.1 = leftPortEdge0 kL kR hkL ∨ pLA.1 = leftPortEdge1 kL kR hkL) ∧
                     (pLB.2 = leftPortEdge2 kL kR hkL ∨ pLB.2 = leftPortEdge3 kL kR hkL)) ∧
      (flL = true  → (pLA.1 = leftPortEdge2 kL kR hkL ∨ pLA.1 = leftPortEdge3 kL kR hkL) ∧
                     (pLB.2 = leftPortEdge0 kL kR hkL ∨ pLB.2 = leftPortEdge1 kL kR hkL)))
    (hR_ports :
      (flR = false → (pRA.1 = rightPortEdge0 kL kR hkR ∨ pRA.1 = rightPortEdge1 kL kR hkR) ∧
                     (pRB.2 = rightPortEdge2 kL kR hkR ∨ pRB.2 = rightPortEdge3 kL kR hkR)) ∧
      (flR = true  → (pRA.1 = rightPortEdge2 kL kR hkR ∨ pRA.1 = rightPortEdge3 kL kR hkR) ∧
                     (pRB.2 = rightPortEdge0 kL kR hkR ∨ pRB.2 = rightPortEdge1 kL kR hkR)))
    (hLR_not_adj : ∀ eL eR : (familyGraph kL kR).edgeSet,
      eL ∈ leftSideEdges kL kR → eR ∈ rightSideEdges kL kR →
      ¬ (familyGraph kL kR).lineGraph.Adj eL eR)
    (htoUnit_spec : ∀ ab ∈ m₁ ++ m₂,
      orientedMid isMirror (midCodeToUnit isMirror (midEdgeCode kL kR ab.1)).1
        (midCodeToUnit isMirror (midEdgeCode kL kR ab.1)).2 =
        some (midEdgeCode kL kR ab.1, midEdgeCode kL kR ab.2) ∧
      ((midCodeToUnit isMirror (midEdgeCode kL kR ab.1)).1 = .p1 ∨
       (midCodeToUnit isMirror (midEdgeCode kL kR ab.1)).1 = .p2 ∨
       (midCodeToUnit isMirror (midEdgeCode kL kR ab.1)).1 = .p3 ∨
       (midCodeToUnit isMirror (midEdgeCode kL kR ab.1)).1 = .p4) ∧
      ab.1 ∈ middleEdgesSet kL kR ∧ ab.2 ∈ middleEdgesSet kL kR)
    (hperm_path5 : (((m₁.map (fun ab : (familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet =>
          midCodeToUnit isMirror (midEdgeCode kL kR ab.1)) ++ [(Unit6.uR, flR)]) ++
        m₂.map (fun ab : (familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet =>
          midCodeToUnit isMirror (midEdgeCode kL kR ab.1))).map Prod.fst).Perm
      [.uR, .p1, .p2, .p3, .p4]) :
    False := by
  let toMidCode := midEdgeCode kL kR
  let toUnit (ab : (familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet) : Unit6 × Bool :=
    midCodeToUnit isMirror (toMidCode ab.1)
  let path5 : List (Unit6 × Bool) := (m₁.map toUnit ++ [(Unit6.uR, flR)]) ++ m₂.map toUnit
  -- Both `m₁` and `m₂` must be nonempty
  have hm1_ne : m₁ ≠ [] := by
    intro hm1
    have hadj := hqs_cyc (sL.length - 1) (by rw [hqs_eq_4]; simp; omega)
    have hcur : qs[sL.length - 1]'(by rw [hqs_eq_4]; simp; omega) = pLB := by
      have : qs = sL ++ (m₁ ++ sR ++ m₂) := by simp [hqs_eq_4, List.append_assoc]
      simp [this, List.getElem_append_left (by omega : sL.length - 1 < sL.length), hsL_last]
    have hnxt_idx : (sL.length - 1 + 1) % qs.length = sL.length := by
      have : sL.length - 1 + 1 = sL.length := by omega
      rw [this, Nat.mod_eq_of_lt (by rw [hqs_eq_4]; simp; omega)]
    have hnxt : qs[(sL.length - 1 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) = pRA := by
      have hq' : qs = sL ++ (sR ++ m₂) := by simp [hqs_eq_4, hm1, List.append_assoc]
      simp only [hnxt_idx]
      simp only [hq', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_append_left hsR_pos, hsR_head]
    rw [hcur, hnxt] at hadj
    exact hLR_not_adj pLB.2 pRA.1 hpLB_in hpRA_in hadj
  have hm2_ne : m₂ ≠ [] := by
    intro hm2
    have hadj := hqs_cyc (qs.length - 1) (by rw [hqs_eq_4]; simp; omega)
    have hcur : qs[qs.length - 1]'(by rw [hqs_eq_4]; simp; omega) = pRB := by
      have h1 : qs = (sL ++ m₁) ++ sR := by simp [hqs_eq_4, hm2]
      have hlen : qs.length = (sL ++ m₁).length + sR.length := by rw [h1, List.length_append]
      calc qs[qs.length - 1]'(by rw [hqs_eq_4]; simp; omega)
          = ((sL ++ m₁) ++ sR)[qs.length - 1]'(by rw [← h1, hqs_eq_4]; simp; omega) := List.getElem_of_eq h1 _
        _ = sR[qs.length - 1 - (sL ++ m₁).length]'(by omega) := List.getElem_append_right (by omega)
        _ = sR[sR.length - 1]'(by omega) := by congr 1; omega
        _ = pRB := hsR_last
    have hnxt_idx : (qs.length - 1 + 1) % qs.length = 0 := by
      have : qs.length - 1 + 1 = qs.length := by rw [hqs_eq_4]; simp; omega
      rw [this, Nat.mod_self]
    have hnxt : qs[(qs.length - 1 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) = pLA := by
      have hq' : qs = sL ++ (m₁ ++ sR ++ m₂) := by simp [hqs_eq_4, List.append_assoc]
      simp only [hnxt_idx]
      simp only [hq', List.getElem_append_left hsL_pos, hsL_head]
    rw [hcur, hnxt] at hadj
    exact hLR_not_adj pLA.1 pRB.2 hpLA_in hpRB_in ((familyGraph kL kR).lineGraph.symm.symm _ _ hadj)
  have hmid_compat : ∀ ab₁ ab₂, ab₁ ∈ m₁ ++ m₂ → ab₂ ∈ m₁ ++ m₂ →
      (familyGraph kL kR).lineGraph.Adj ab₁.2 ab₂.1 →
      unitCompat isMirror (toUnit ab₁) (toUnit ab₂) = true := by
    intro ab₁ ab₂ h1 h2 hadj
    obtain ⟨hor1, hu1, _, hm12⟩ := htoUnit_spec ab₁ h1
    obtain ⟨hor2, hu2, hm21, _⟩ := htoUnit_spec ab₂ h2
    have hsh := midEdge_adj_share hm12 hm21 hadj
    rcases hu1 with h1u | h1u | h1u | h1u <;> rcases hu2 with h2u | h2u | h2u | h2u <;>
      (rw [h1u] at hor1; rw [h2u] at hor2; simp [unitCompat, toUnit, toMidCode, h1u, h2u, hor1, hor2, hsh])
  have hm1_pos : 0 < m₁.length := List.length_pos_iff.mpr hm1_ne
  have hm2_pos : 0 < m₂.length := List.length_pos_iff.mpr hm2_ne
  have huL_m1 : unitCompat isMirror (.uL, flL) (toUnit (m₁[0]'hm1_pos)) = true := by
    have hadj := hqs_cyc (sL.length - 1) (by rw [hqs_eq_4]; simp; omega)
    have hcur : qs[sL.length - 1]'(by rw [hqs_eq_4]; simp; omega) = pLB := by
      have : qs = sL ++ (m₁ ++ sR ++ m₂) := by simp [hqs_eq_4, List.append_assoc]
      simp [this, List.getElem_append_left (by omega : sL.length - 1 < sL.length), hsL_last]
    have hnxt_idx : (sL.length - 1 + 1) % qs.length = sL.length := by
      have : sL.length - 1 + 1 = sL.length := by omega
      rw [this, Nat.mod_eq_of_lt (by rw [hqs_eq_4]; simp; omega)]
    have hnxt : qs[(sL.length - 1 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) = m₁[0]'hm1_pos := by
      have hq' : qs = sL ++ (m₁ ++ (sR ++ m₂)) := by simp [hqs_eq_4, List.append_assoc]
      simp only [hnxt_idx]
      simp only [hq', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_append_left hm1_pos]
    rw [hcur, hnxt] at hadj
    obtain ⟨hor, hu, hm1, _⟩ := htoUnit_spec (m₁[0]'hm1_pos) (List.mem_append_left _ (List.getElem_mem _))
    have hp := leftSide_adj_midPort hkL pLB.2 (m₁[0]'hm1_pos).1 hpLB_in hm1 hadj
    cases hfl : flL
    · have hB := (hL_ports.1 hfl).2
      have hport1 : midHasPort (toMidCode (m₁[0]'hm1_pos).1) 1 = true := by
        rcases hp with ⟨h01, _⟩ | ⟨_, hp1⟩
        · exfalso; rcases hB with hB | hB <;> rcases h01 with h01 | h01 <;>
            (rw [hB] at h01; simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3] at h01)
        · exact hp1
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport1])
    · have hB := (hL_ports.2 hfl).2
      have hport0 : midHasPort (toMidCode (m₁[0]'hm1_pos).1) 0 = true := by
        rcases hp with ⟨_, hp0⟩ | ⟨h23, _⟩
        · exact hp0
        · exfalso; rcases hB with hB | hB <;> rcases h23 with h23 | h23 <;>
            (rw [hB] at h23; simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3] at h23)
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport0])
  have hm1_uR : unitCompat isMirror (toUnit (m₁[m₁.length - 1]'(by omega))) (.uR, flR) = true := by
    have hadj := hqs_cyc (sL.length + m₁.length - 1) (by rw [hqs_eq_4]; simp; omega)
    have hcur : qs[sL.length + m₁.length - 1]'(by rw [hqs_eq_4]; simp; omega) = m₁[m₁.length - 1]'(by omega) := by
      have hq1 : qs = (sL ++ m₁) ++ (sR ++ m₂) := by simp [hqs_eq_4]
      calc qs[sL.length + m₁.length - 1]'(by rw [hqs_eq_4]; simp; omega)
          = ((sL ++ m₁) ++ (sR ++ m₂))[sL.length + m₁.length - 1]'(by rw [← hq1, hqs_eq_4]; simp; omega) := List.getElem_of_eq hq1 _
        _ = (sL ++ m₁)[sL.length + m₁.length - 1]'(by simp; omega) := List.getElem_append_left (by simp; omega)
        _ = m₁[sL.length + m₁.length - 1 - sL.length]'(by omega) := List.getElem_append_right (by omega)
        _ = m₁[m₁.length - 1]'(by omega) := by congr 1; omega
    have hnxt_idx : (sL.length + m₁.length - 1 + 1) % qs.length = sL.length + m₁.length := by
      have : sL.length + m₁.length - 1 + 1 = sL.length + m₁.length := by omega
      rw [this, Nat.mod_eq_of_lt (by rw [hqs_eq_4]; simp; omega)]
    have hnxt : qs[(sL.length + m₁.length - 1 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) = pRA := by
      have hq1 : qs = (sL ++ m₁) ++ (sR ++ m₂) := by simp [hqs_eq_4]
      simp only [hnxt_idx]
      simp only [hq1, List.getElem_append_right (by simp : (sL ++ m₁).length ≤ sL.length + m₁.length),
        List.length_append, Nat.sub_self, List.getElem_append_left hsR_pos, hsR_head]
    rw [hcur, hnxt] at hadj
    obtain ⟨hor, hu, _, hm2⟩ := htoUnit_spec (m₁[m₁.length - 1]'(by omega)) (List.mem_append_left _ (List.getElem_mem _))
    have hp := rightSide_adj_midPort hkR pRA.1 (m₁[m₁.length - 1]'(by omega)).2 hpRA_in hm2
      ((familyGraph kL kR).lineGraph.symm.symm _ _ hadj)
    cases hfl : flR
    · have hA := (hR_ports.1 hfl).1
      have hport4 : midHasPort (toMidCode (m₁[m₁.length - 1]'(by omega)).2) 4 = true := by
        rcases hp with ⟨_, hp4⟩ | ⟨h23, _⟩
        · exact hp4
        · exfalso; rcases hA with hA | hA <;> rcases h23 with h23 | h23 <;>
            (rw [hA] at h23; simp [Subtype.ext_iff, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3] at h23)
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport4])
    · have hA := (hR_ports.2 hfl).1
      have hport5 : midHasPort (toMidCode (m₁[m₁.length - 1]'(by omega)).2) 5 = true := by
        rcases hp with ⟨h01, _⟩ | ⟨_, hp5⟩
        · exfalso; rcases hA with hA | hA <;> rcases h01 with h01 | h01 <;>
            (rw [hA] at h01; simp [Subtype.ext_iff, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3] at h01)
        · exact hp5
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport5])
  have huR_m2 : unitCompat isMirror (.uR, flR) (toUnit (m₂[0]'hm2_pos)) = true := by
    have hadj := hqs_cyc (sL.length + m₁.length + sR.length - 1) (by rw [hqs_eq_4]; simp; omega)
    have hcur : qs[sL.length + m₁.length + sR.length - 1]'(by rw [hqs_eq_4]; simp; omega) = pRB := by
      have hq' : qs = (sL ++ m₁ ++ sR) ++ m₂ := by simp [hqs_eq_4]
      calc qs[sL.length + m₁.length + sR.length - 1]'(by rw [hqs_eq_4]; simp; omega)
          = ((sL ++ m₁ ++ sR) ++ m₂)[sL.length + m₁.length + sR.length - 1]'(by simp; omega) := List.getElem_of_eq hq' _
        _ = (sL ++ m₁ ++ sR)[sL.length + m₁.length + sR.length - 1]'(by simp; omega) := List.getElem_append_left (by simp; omega)
        _ = sR[sL.length + m₁.length + sR.length - 1 - (sL ++ m₁).length]'(by simp; omega) := List.getElem_append_right (by simp; omega)
        _ = sR[sR.length - 1]'(by omega) := by congr 1; simp; omega
        _ = pRB := hsR_last
    have hnxt_idx : (sL.length + m₁.length + sR.length - 1 + 1) % qs.length = sL.length + m₁.length + sR.length := by
      have : sL.length + m₁.length + sR.length - 1 + 1 = sL.length + m₁.length + sR.length := by omega
      rw [this, Nat.mod_eq_of_lt (by rw [hqs_eq_4]; simp; omega)]
    have hnxt : qs[(sL.length + m₁.length + sR.length - 1 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) = m₂[0]'hm2_pos := by
      have hq' : qs = (sL ++ m₁ ++ sR) ++ m₂ := by simp [hqs_eq_4]
      calc qs[(sL.length + m₁.length + sR.length - 1 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega))
          = qs[sL.length + m₁.length + sR.length]'(by rw [hqs_eq_4]; simp; omega) := by congr 1
        _ = ((sL ++ m₁ ++ sR) ++ m₂)[sL.length + m₁.length + sR.length]'(by simp; omega) := List.getElem_of_eq hq' _
        _ = m₂[sL.length + m₁.length + sR.length - (sL ++ m₁ ++ sR).length]'(by simp; omega) :=
              List.getElem_append_right (by simp; omega)
        _ = m₂[0]'hm2_pos := by congr 1; simp; omega
    rw [hcur, hnxt] at hadj
    obtain ⟨hor, hu, hm1, _⟩ := htoUnit_spec (m₂[0]'hm2_pos) (List.mem_append_right _ (List.getElem_mem _))
    have hp := rightSide_adj_midPort hkR pRB.2 (m₂[0]'hm2_pos).1 hpRB_in hm1 hadj
    cases hfl : flR
    · have hB := (hR_ports.1 hfl).2
      have hport5 : midHasPort (toMidCode (m₂[0]'hm2_pos).1) 5 = true := by
        rcases hp with ⟨h01, _⟩ | ⟨_, hp5⟩
        · exfalso; rcases hB with hB | hB <;> rcases h01 with h01 | h01 <;>
            (rw [hB] at h01; simp [Subtype.ext_iff, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3] at h01)
        · exact hp5
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport5])
    · have hB := (hR_ports.2 hfl).2
      have hport4 : midHasPort (toMidCode (m₂[0]'hm2_pos).1) 4 = true := by
        rcases hp with ⟨_, hp4⟩ | ⟨h23, _⟩
        · exact hp4
        · exfalso; rcases hB with hB | hB <;> rcases h23 with h23 | h23 <;>
            (rw [hB] at h23; simp [Subtype.ext_iff, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3] at h23)
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport4])
  have hm2_uL : unitCompat isMirror (toUnit (m₂[m₂.length - 1]'(by omega))) (.uL, flL) = true := by
    have hadj := hqs_cyc (qs.length - 1) (by rw [hqs_eq_4]; simp; omega)
    have hcur : qs[qs.length - 1]'(by rw [hqs_eq_4]; simp; omega) = m₂[m₂.length - 1]'(by omega) := by
      have hq' : qs = (sL ++ m₁ ++ sR) ++ m₂ := by simp [hqs_eq_4]
      have hlen : qs.length = (sL ++ m₁ ++ sR).length + m₂.length := by rw [hq', List.length_append]
      calc qs[qs.length - 1]'(by rw [hqs_eq_4]; simp; omega)
          = ((sL ++ m₁ ++ sR) ++ m₂)[qs.length - 1]'(by rw [← hq', hqs_eq_4]; simp; omega) := List.getElem_of_eq hq' _
        _ = m₂[qs.length - 1 - (sL ++ m₁ ++ sR).length]'(by omega) := List.getElem_append_right (by omega)
        _ = m₂[m₂.length - 1]'(by omega) := by congr 1; omega
    have hnxt_idx : (qs.length - 1 + 1) % qs.length = 0 := by
      have : qs.length - 1 + 1 = qs.length := by rw [hqs_eq_4]; simp; omega
      rw [this, Nat.mod_self]
    have hnxt : qs[(qs.length - 1 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) = pLA := by
      have hq' : qs = sL ++ (m₁ ++ sR ++ m₂) := by simp [hqs_eq_4]
      simp only [hnxt_idx]
      simp only [hq', List.getElem_append_left hsL_pos, hsL_head]
    rw [hcur, hnxt] at hadj
    obtain ⟨hor, hu, _, hm2⟩ := htoUnit_spec (m₂[m₂.length - 1]'(by omega)) (List.mem_append_right _ (List.getElem_mem _))
    have hp := leftSide_adj_midPort hkL pLA.1 (m₂[m₂.length - 1]'(by omega)).2 hpLA_in hm2
      ((familyGraph kL kR).lineGraph.symm.symm _ _ hadj)
    cases hfl : flL
    · have hA := (hL_ports.1 hfl).1
      have hport0 : midHasPort (toMidCode (m₂[m₂.length - 1]'(by omega)).2) 0 = true := by
        rcases hp with ⟨_, hp0⟩ | ⟨h23, _⟩
        · exact hp0
        · exfalso; rcases hA with hA | hA <;> rcases h23 with h23 | h23 <;>
            (rw [hA] at h23; simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3] at h23)
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport0])
    · have hA := (hL_ports.2 hfl).1
      have hport1 : midHasPort (toMidCode (m₂[m₂.length - 1]'(by omega)).2) 1 = true := by
        rcases hp with ⟨h01, _⟩ | ⟨_, hp1⟩
        · exfalso; rcases hA with hA | hA <;> rcases h01 with h01 | h01 <;>
            (rw [hA] at h01; simp [Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3] at h01)
        · exact hp1
      rcases hu with hu | hu | hu | hu <;> (rw [hu] at hor; simp [unitCompat, toUnit, toMidCode, hu, hor, hport1])
  have hcan : canClose6 isMirror (.uL, flL) (.uL, flL) [.uR, .p1, .p2, .p3, .p4] = true := by
    apply canClose6_of_path isMirror (.uL, flL) [.uR, .p1, .p2, .p3, .p4] path5 (.uL, flL) hperm_path5
    intro i hi
    have hlen_c : ((.uL, flL) :: path5).length = 1 + m₁.length + 1 + m₂.length := by
      simp [path5]; omega
    by_cases hi0 : i = 0
    · subst hi0
      have hlt : 1 < ((.uL, flL) :: path5).length := by omega
      simp only [hlt, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ]
      have hp0 : path5[0]'(by simp [path5]) = toUnit (m₁[0]'hm1_pos) := by
        simp [path5, List.getElem_append_left (by simp; omega : 0 < (m₁.map toUnit).length)]
      rw [hp0]; exact huL_m1
    · by_cases hi1 : i < m₁.length
      · have hlt : i + 1 < ((.uL, flL) :: path5).length := by omega
        simp only [hlt, ↓reduceDIte]
        have ha : ((.uL, flL) :: path5)[i]'hi = toUnit (m₁[i - 1]'(by omega)) := by
          have hi_eq : i = (i - 1) + 1 := by omega
          calc ((.uL, flL) :: path5)[i]'hi
              = ((.uL, flL) :: path5)[(i - 1) + 1]'(by omega) := by congr 1
            _ = path5[i - 1]'(by simp [path5]; omega) := rfl
            _ = toUnit (m₁[i - 1]'(by omega)) := by
                simp [path5, List.getElem_append_left (by simp; omega : i - 1 < (m₁.map toUnit).length)]
        have hb : ((.uL, flL) :: path5)[i + 1]'hlt = toUnit (m₁[i]'hi1) := by
          rw [List.getElem_cons_succ]
          simp [path5, List.getElem_append_left (by simp; omega : i < (m₁.map toUnit).length)]
        rw [ha, hb]
        apply hmid_compat _ _ (List.mem_append_left _ (List.getElem_mem _)) (List.mem_append_left _ (List.getElem_mem _))
        have hadj := hqs_cyc (sL.length + (i - 1)) (by rw [hqs_eq_4]; simp; omega)
        have hq1 : qs = (sL ++ m₁) ++ (sR ++ m₂) := by simp [hqs_eq_4]
        have hcur : qs[sL.length + (i - 1)]'(by rw [hqs_eq_4]; simp; omega) = m₁[i - 1]'(by omega) := by
          calc qs[sL.length + (i - 1)]'(by rw [hqs_eq_4]; simp; omega)
              = ((sL ++ m₁) ++ (sR ++ m₂))[sL.length + (i - 1)]'(by simp; omega) := List.getElem_of_eq hq1 _
            _ = (sL ++ m₁)[sL.length + (i - 1)]'(by simp; omega) := List.getElem_append_left (by simp; omega)
            _ = m₁[sL.length + (i - 1) - sL.length]'(by omega) := List.getElem_append_right (by omega)
            _ = m₁[i - 1]'(by omega) := by congr 1; omega
        have hnxt_idx : (sL.length + (i - 1) + 1) % qs.length = sL.length + i := by
          have : sL.length + (i - 1) + 1 = sL.length + i := by omega
          rw [this, Nat.mod_eq_of_lt (by rw [hqs_eq_4]; simp; omega)]
        have hnxt : qs[(sL.length + (i - 1) + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) = m₁[i]'hi1 := by
          calc qs[(sL.length + (i - 1) + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega))
              = qs[sL.length + i]'(by rw [hqs_eq_4]; simp; omega) := by congr 1
            _ = ((sL ++ m₁) ++ (sR ++ m₂))[sL.length + i]'(by simp; omega) := List.getElem_of_eq hq1 _
            _ = (sL ++ m₁)[sL.length + i]'(by simp; omega) := List.getElem_append_left (by simp; omega)
            _ = m₁[sL.length + i - sL.length]'(by omega) := List.getElem_append_right (by omega)
            _ = m₁[i]'hi1 := by congr 1; omega
        simpa [hcur, hnxt] using hadj
      · by_cases hi2 : i = m₁.length
        · subst hi2
          have hlt : m₁.length + 1 < ((.uL, flL) :: path5).length := by omega
          simp only [hlt, ↓reduceDIte]
          have ha : ((.uL, flL) :: path5)[m₁.length]'hi = toUnit (m₁[m₁.length - 1]'(by omega)) := by
            have hi_eq : m₁.length = (m₁.length - 1) + 1 := by omega
            calc ((.uL, flL) :: path5)[m₁.length]'hi
                = ((.uL, flL) :: path5)[(m₁.length - 1) + 1]'(by omega) := by congr 1
              _ = path5[m₁.length - 1]'(by simp [path5]; omega) := rfl
              _ = toUnit (m₁[m₁.length - 1]'(by omega)) := by
                  simp [path5, List.getElem_append_left (by simp; omega : m₁.length - 1 < (m₁.map toUnit).length)]
          have hb : ((.uL, flL) :: path5)[m₁.length + 1]'hlt = (.uR, flR) := by
            rw [List.getElem_cons_succ]
            simp [path5]
          rw [ha, hb]; exact hm1_uR
        · by_cases hi3 : i = m₁.length + 1
          · subst hi3
            have hlt : m₁.length + 1 + 1 < ((.uL, flL) :: path5).length := by omega
            simp only [hlt, ↓reduceDIte]
            have ha : ((.uL, flL) :: path5)[m₁.length + 1]'hi = (.uR, flR) := by
              rw [List.getElem_cons_succ]
              simp [path5]
            have hb : ((.uL, flL) :: path5)[m₁.length + 1 + 1]'hlt = toUnit (m₂[0]'hm2_pos) := by
              rw [List.getElem_cons_succ]
              simp [path5]
            rw [ha, hb]; exact huR_m2
          · by_cases hi4 : i + 1 < ((.uL, flL) :: path5).length
            · simp only [hi4, ↓reduceDIte]
              have hk1 : i - (m₁.length + 2) < m₂.length := by omega
              have hk2 : i - (m₁.length + 2) + 1 < m₂.length := by omega
              have ha : ((.uL, flL) :: path5)[i]'hi = toUnit (m₂[i - (m₁.length + 2)]'hk1) := by
                have hi_eq : i = (i - 1) + 1 := by omega
                calc ((.uL, flL) :: path5)[i]'hi
                    = ((.uL, flL) :: path5)[(i - 1) + 1]'(by omega) := by congr 1
                  _ = path5[i - 1]'(by simp [path5]; omega) := rfl
                  _ = (m₂.map toUnit)[i - 1 - (m₁.map toUnit ++ [(Unit6.uR, flR)]).length]'(by simp; omega) :=
                        List.getElem_append_right (by simp; omega)
                  _ = toUnit (m₂[i - (m₁.length + 2)]'hk1) := by rw [List.getElem_map]; congr 2; simp; omega
              have hb : ((.uL, flL) :: path5)[i + 1]'hi4 = toUnit (m₂[i - (m₁.length + 2) + 1]'hk2) := by
                calc ((.uL, flL) :: path5)[i + 1]'hi4
                    = path5[i]'(by simp [path5]; omega) := rfl
                  _ = (m₂.map toUnit)[i - (m₁.map toUnit ++ [(Unit6.uR, flR)]).length]'(by simp; omega) :=
                        List.getElem_append_right (by simp; omega)
                  _ = toUnit (m₂[i - (m₁.length + 2) + 1]'hk2) := by rw [List.getElem_map]; congr 2; simp; omega
              rw [ha, hb]
              apply hmid_compat _ _ (List.mem_append_right _ (List.getElem_mem _)) (List.mem_append_right _ (List.getElem_mem _))
              let idx2 := i - (m₁.length + 2)
              have hadj := hqs_cyc (sL.length + m₁.length + sR.length + idx2) (by rw [hqs_eq_4]; simp; omega)
              have hq' : qs = (sL ++ m₁ ++ sR) ++ m₂ := by simp [hqs_eq_4]
              have hcur : qs[sL.length + m₁.length + sR.length + idx2]'(by rw [hqs_eq_4]; simp; omega) = m₂[idx2]'hk1 := by
                calc qs[sL.length + m₁.length + sR.length + idx2]'(by rw [hqs_eq_4]; simp; omega)
                    = ((sL ++ m₁ ++ sR) ++ m₂)[sL.length + m₁.length + sR.length + idx2]'(by simp; omega) := List.getElem_of_eq hq' _
                  _ = m₂[sL.length + m₁.length + sR.length + idx2 - (sL ++ m₁ ++ sR).length]'(by simp; omega) := List.getElem_append_right (by simp; omega)
                  _ = m₂[idx2]'hk1 := by congr 1; simp; omega
              have hnxt_idx : (sL.length + m₁.length + sR.length + idx2 + 1) % qs.length =
                  sL.length + m₁.length + sR.length + (idx2 + 1) := by
                rw [Nat.mod_eq_of_lt (by rw [hqs_eq_4]; simp; omega)]; omega
              have hnxt : qs[(sL.length + m₁.length + sR.length + idx2 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega)) =
                  m₂[idx2 + 1]'hk2 := by
                calc qs[(sL.length + m₁.length + sR.length + idx2 + 1) % qs.length]'(Nat.mod_lt _ (by rw [hqs_eq_4]; simp; omega))
                    = qs[sL.length + m₁.length + sR.length + (idx2 + 1)]'(by rw [hqs_eq_4]; simp; omega) := by congr 1
                  _ = ((sL ++ m₁ ++ sR) ++ m₂)[sL.length + m₁.length + sR.length + (idx2 + 1)]'(by simp; omega) := List.getElem_of_eq hq' _
                  _ = m₂[sL.length + m₁.length + sR.length + (idx2 + 1) - (sL ++ m₁ ++ sR).length]'(by simp; omega) := List.getElem_append_right (by simp; omega)
                  _ = m₂[idx2 + 1]'hk2 := by congr 1; simp; omega
              simpa [hcur, hnxt] using hadj
            · simp only [hi4, ↓reduceDIte]
              have ha : ((.uL, flL) :: path5)[i]'hi = toUnit (m₂[m₂.length - 1]'(by omega)) := by
                have hi_eq : i = (i - 1) + 1 := by omega
                calc ((.uL, flL) :: path5)[i]'hi
                    = ((.uL, flL) :: path5)[(i - 1) + 1]'(by omega) := by congr 1
                  _ = path5[i - 1]'(by simp [path5]; omega) := rfl
                  _ = (m₂.map toUnit)[i - 1 - (m₁.map toUnit ++ [(Unit6.uR, flR)]).length]'(by simp; omega) :=
                        List.getElem_append_right (by simp; omega)
                  _ = toUnit (m₂[m₂.length - 1]'(by omega)) := by rw [List.getElem_map]; congr 2; simp; omega
              rw [ha]; exact hm2_uL
  have hfalse := no_six_unit_cycle isMirror
  have htrue : [false, true].any (fun fl =>
      canClose6 isMirror (.uL, fl) (.uL, fl) [.uR, .p1, .p2, .p3, .p4]) = true := by
    rw [List.any_eq_true]
    exact ⟨flL, by cases flL <;> simp, hcan⟩
  rw [htrue] at hfalse
  cases hfalse

/-- Lemma 8 (`lem:middle`): No Hamiltonian cycle of `L(F(k_L, k_R))` contains a perfect
matching of crossed or mirror form. -/
theorem lem_middle (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
    (M : (familyGraph kL kR).lineGraph.Subgraph)
    (hform : IsCrossedForm kL kR hkL hkR M ∨ IsMirrorForm kL kR hkL hkR M) :
    ¬ HamCycleContains M := by
  classical
  rintro ⟨v, p, hp, hM⟩
  obtain ⟨hpm, hL01, hL23, hR01, hR23, _⟩ := form_extract hform
  obtain ⟨hL_cl, hR_cl⟩ := side_closed_of_form (form_extract hform)
  have huniq := (Subgraph.isPerfectMatching_iff).mp hpm
  have hpartner_eq : ∀ a b c, M.Adj a b → M.Adj a c → b = c := by
    intro a b c h1 h2
    obtain ⟨w, _, hw⟩ := huniq a
    exact (hw b h1).trans (hw c h2).symm
  -- Determine `isMirror : Bool` and the 4 middle pairs
  let isMirror : Bool := if M.Adj (midEdge46 kL kR) (midEdge68 kL kR) then true else false
  have hmid_pairs :
      (isMirror = false →
        M.Adj (midEdge46 kL kR) (midEdge69 kL kR) ∧ M.Adj (midEdge56 kL kR) (midEdge68 kL kR) ∧
        M.Adj (midEdge47 kL kR) (midEdge78 kL kR) ∧ M.Adj (midEdge57 kL kR) (midEdge79 kL kR)) ∧
      (isMirror = true →
        M.Adj (midEdge46 kL kR) (midEdge68 kL kR) ∧ M.Adj (midEdge56 kL kR) (midEdge69 kL kR) ∧
        M.Adj (midEdge47 kL kR) (midEdge79 kL kR) ∧ M.Adj (midEdge57 kL kR) (midEdge78 kL kR)) := by
    rcases hform with hc | hm
    · have hnot : ¬ M.Adj (midEdge46 kL kR) (midEdge68 kL kR) := by
        intro hbad
        have heq := hpartner_eq _ _ _ hc.2.2.2.2.2.1 hbad
        simp [Subtype.ext_iff, midEdge69, midEdge68] at heq
      have hfl : isMirror = false := by simp [isMirror, hnot]
      exact ⟨fun _ => ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1⟩,
             (fun h => by rw [hfl] at h; cases h)⟩
    · have htr : isMirror = true := by simp [isMirror, hm.2.2.2.2.2.1]
      exact ⟨(fun h => by rw [htr] at h; cases h),
             fun _ => ⟨hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1⟩⟩
  -- Use `hamCycle_pair_list` + `side_stretch_of_two_port_pairs` on LEFT side, then locate RIGHT side inside `t_ps`!
  obtain ⟨u₀, hu₀, ps, hps_dl, hps_adj, hps_ne, hps_cyc⟩ := hamCycle_pair_list M hpm p hp hM
  let q₀ := p.rotate u₀ hu₀
  have hq₀ : q₀.IsHamiltonianCycle := hp.rotate hu₀
  have hflat_nd : (ps.flatMap (fun ab => [ab.1, ab.2])).Nodup := hps_dl ▸ hamCycle_dropLast_nodup hq₀
  have hmem_ps : ∀ e : (familyGraph kL kR).edgeSet, ∃ ab ∈ ps, ab.1 = e ∨ ab.2 = e := by
    intro e
    have hmem := hamCycle_mem_dropLast hq₀ e
    rw [hps_dl, List.mem_flatMap] at hmem
    obtain ⟨ab, hab, h⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> [exact ⟨ab, hab, Or.inl rfl⟩; exact ⟨ab, hab, Or.inr rfl⟩]
  -- Apply `side_stretch_of_two_port_pairs` to `leftSideEdges` to get `qsL = sL ++ tL`
  let PL0 := s(leftPortEdge0 kL kR hkL, leftPortEdge1 kL kR hkL)
  let PL1 := s(leftPortEdge2 kL kR hkL, leftPortEdge3 kL kR hkL)
  have hPLne : PL0 ≠ PL1 := by
    simp [PL0, PL1, Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3]
  have houtL : ∃ ab ∈ ps, ab.1 ∉ leftSideEdges kL kR := by
    obtain ⟨ab, hab, h⟩ := hmem_ps (midEdge46 kL kR)
    have hm : midEdge46 kL kR ∉ leftSideEdges kL kR := by rintro ⟨_, hi⟩; simp [midEdge46, Sym2.mem_iff] at hi
    refine ⟨ab, hab, ?_⟩
    rcases h with h1 | h2
    · rw [h1]; exact hm
    · exact fun hIn => hm (h2 ▸ (hL_cl _ _ (hps_adj ab hab)).mp hIn)
  have hinnerL : ∃ ab ∈ ps, ab.1 ∈ leftSideEdges kL kR ∧ s(ab.1, ab.2) ≠ PL0 ∧ s(ab.1, ab.2) ≠ PL1 := by
    obtain ⟨eb, heb⟩ := leftSide_block_exists kL kR hkL
    obtain ⟨ab, hab, h⟩ := hmem_ps eb
    have heb_in : eb ∈ leftSideEdges kL kR := by
      rcases eb with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
        obtain ⟨i, hi⟩ := heb a (Sym2.mem_mk_left a b); exact ⟨i, hi ▸ Sym2.mem_mk_left a b⟩
    have hab1 : ab.1 ∈ leftSideEdges kL kR := by
      rcases h with h1 | h2
      · rw [h1]; exact heb_in
      · exact (hL_cl _ _ (hps_adj ab hab)).mpr (h2 ▸ heb_in)
    have hne_p : eb ≠ leftPortEdge0 kL kR hkL ∧ eb ≠ leftPortEdge1 kL kR hkL ∧
        eb ≠ leftPortEdge2 kL kR hkL ∧ eb ≠ leftPortEdge3 kL kR hkL := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portL0 (Sym2.mem_mk_left _ _); cases hi
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portL0 (Sym2.mem_mk_left _ _); cases hi
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portL1 (Sym2.mem_mk_left _ _); cases hi
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portL1 (Sym2.mem_mk_left _ _); cases hi
    refine ⟨ab, hab, hab1, ?_, ?_⟩
    · intro hP; simp only [PL0, Sym2.eq_iff] at hP
      rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
      · exact hne_p.1 (ha1.symm.trans a)
      · exact hne_p.2.1 (ha1.symm.trans a)
      · exact hne_p.2.1 (ha2.symm.trans b)
      · exact hne_p.1 (ha2.symm.trans b)
    · intro hP; simp only [PL1, Sym2.eq_iff] at hP
      rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
      · exact hne_p.2.2.1 (ha1.symm.trans a)
      · exact hne_p.2.2.2 (ha1.symm.trans a)
      · exact hne_p.2.2.2 (ha2.symm.trans b)
      · exact hne_p.2.2.1 (ha2.symm.trans b)
  have hbdryL : ∀ ab ∈ ps, ab.1 ∈ leftSideEdges kL kR → ∀ c, c ∉ leftSideEdges kL kR →
      ((familyGraph kL kR).lineGraph.Adj c ab.1 ∨ (familyGraph kL kR).lineGraph.Adj ab.2 c) →
      s(ab.1, ab.2) = PL0 ∨ s(ab.1, ab.2) = PL1 := by
    intro ab hab hab1 c hc hadj
    have hab2 := (hL_cl _ _ (hps_adj ab hab)).mp hab1
    have hMab := hps_adj ab hab
    rcases hadj with hca | hac
    · rcases leftSide_adj_outside hkL ab.1 c hab1 hc ((familyGraph kL kR).lineGraph.symm.symm _ _ hca) with
        ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
      · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) hL01; rw [h01, hp2]
      · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) (M.adj_symm hL01); rw [h01, hp2, Sym2.eq_swap]
      · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) hL23; rw [h23, hp2]
      · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) (M.adj_symm hL23); rw [h23, hp2, Sym2.eq_swap]
    · rcases leftSide_adj_outside hkL ab.2 c hab2 hc hac with
        ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
      · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) hL01; rw [h01, hp1, Sym2.eq_swap]
      · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) (M.adj_symm hL01); rw [h01, hp1]
      · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) hL23; rw [h23, hp1, Sym2.eq_swap]
      · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) (M.adj_symm hL23); rw [h23, hp1]
  obtain ⟨kL_rot, sL, tL, hkL_rot, hrotL, hsL_in, htL_out, pLA, pLB, midL, hsL_eq, hLAB_set,
    _, _, _, _, _, _⟩ :=
    side_stretch_of_two_port_pairs ps hps_ne hflat_nd hps_cyc (leftSideEdges kL kR) PL0 PL1 hPLne
      (fun ab hab => hL_cl ab.1 ab.2 (hps_adj ab hab)) houtL hinnerL hbdryL
  -- Now work on `qs := sL ++ tL` (which is `ps.drop kL_rot ++ ps.take kL_rot`)!
  let qs := sL ++ tL
  have hqs_perm : qs.Perm ps := by
    have h1 : qs = ps.drop kL_rot ++ ps.take kL_rot := hrotL.symm
    rw [h1]; exact List.perm_append_comm.trans (by simp [List.take_append_drop])
  have hqs_ne : qs ≠ [] := by
    intro h; have hlen := hqs_perm.length_eq; rw [h] at hlen
    exact hps_ne (List.eq_nil_of_length_eq_zero hlen.symm)
  have hqs_flat_nd : (qs.flatMap (fun ab => [ab.1, ab.2])).Nodup := by
    have hperm_flat : (qs.flatMap (fun ab => [ab.1, ab.2])).Perm (ps.flatMap (fun ab => [ab.1, ab.2])) :=
      hqs_perm.flatMap (fun _ _ => List.Perm.refl _)
    exact hperm_flat.nodup_iff.mpr hflat_nd
  have hqs_adj : ∀ ab ∈ qs, M.Adj ab.1 ab.2 := fun ab hab => hps_adj ab (hqs_perm.mem_iff.mp hab)
  have hqs_cyc : ∀ (i : ℕ) (hi : i < qs.length),
      (familyGraph kL kR).lineGraph.Adj (qs[i]'hi).2 (qs[(i + 1) % qs.length]'(Nat.mod_lt _ (by omega))).1 := by
    have hlen_pos : 0 < ps.length := List.length_pos_iff.mpr hps_ne
    have hqslen : qs.length = ps.length := hqs_perm.length_eq
    have hget : ∀ (j : ℕ) (hj : j < qs.length),
        qs[j]'hj = ps[(kL_rot + j) % ps.length]'(Nat.mod_lt _ hlen_pos) := by
      intro j hj
      have hj' : j < ps.length := hqslen ▸ hj
      have h1 : qs = ps.drop kL_rot ++ ps.take kL_rot := hrotL.symm
      by_cases hlt : j < (ps.drop kL_rot).length
      · simp only [h1, List.getElem_append_left hlt, List.getElem_drop]
        congr 1; simp at hlt; exact (Nat.mod_eq_of_lt (by omega)).symm
      · simp only [h1, List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_take]
        congr 1; simp at hlt
        have hmod : (kL_rot + j) % ps.length = kL_rot + j - ps.length :=
          (congrArg (· % ps.length) (show kL_rot + j = (kL_rot + j - ps.length) + ps.length by omega)).trans
            (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        simp only [List.length_drop]; rw [hmod]; omega
    intro i hi
    rw [hget i hi, hget ((i + 1) % qs.length) (Nat.mod_lt _ (by omega))]
    have hidx : (kL_rot + (i + 1) % qs.length) % ps.length = ((kL_rot + i) % ps.length + 1) % ps.length := by
      rw [hqslen, Nat.add_mod_mod, Nat.mod_add_mod, show kL_rot + (i + 1) = kL_rot + i + 1 by omega]
    simpa [hidx] using hps_cyc ((kL_rot + i) % ps.length) (Nat.mod_lt _ hlen_pos)
  -- Apply `side_stretch_of_two_port_pairs` to `rightSideEdges` on `qs`!
  let PR0 := s(rightPortEdge0 kL kR hkR, rightPortEdge1 kL kR hkR)
  let PR1 := s(rightPortEdge2 kL kR hkR, rightPortEdge3 kL kR hkR)
  have hPRne : PR0 ≠ PR1 := by
    simp [PR0, PR1, Subtype.ext_iff, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3]
  have houtR : ∃ ab ∈ qs, ab.1 ∉ rightSideEdges kL kR := by
    obtain ⟨ab, hab, h⟩ := hmem_ps (midEdge46 kL kR)
    have hm : midEdge46 kL kR ∉ rightSideEdges kL kR := by rintro ⟨_, hi⟩; simp [midEdge46, Sym2.mem_iff] at hi
    refine ⟨ab, hqs_perm.mem_iff.mpr hab, ?_⟩
    rcases h with h1 | h2
    · rw [h1]; exact hm
    · exact fun hIn => hm (h2 ▸ (hR_cl _ _ (hps_adj ab hab)).mp hIn)
  have hinnerR : ∃ ab ∈ qs, ab.1 ∈ rightSideEdges kL kR ∧ s(ab.1, ab.2) ≠ PR0 ∧ s(ab.1, ab.2) ≠ PR1 := by
    obtain ⟨eb, heb⟩ := rightSide_block_exists kL kR hkR
    obtain ⟨ab, hab, h⟩ := hmem_ps eb
    have heb_in : eb ∈ rightSideEdges kL kR := by
      rcases eb with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
        obtain ⟨i, hi⟩ := heb a (Sym2.mem_mk_left a b); exact ⟨i, hi ▸ Sym2.mem_mk_left a b⟩
    have hab1 : ab.1 ∈ rightSideEdges kL kR := by
      rcases h with h1 | h2
      · rw [h1]; exact heb_in
      · exact (hR_cl _ _ (hps_adj ab hab)).mpr (h2 ▸ heb_in)
    have hne_p : eb ≠ rightPortEdge0 kL kR hkR ∧ eb ≠ rightPortEdge1 kL kR hkR ∧
        eb ≠ rightPortEdge2 kL kR hkR ∧ eb ≠ rightPortEdge3 kL kR hkR := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portR0 (Sym2.mem_mk_left _ _); cases hi
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portR0 (Sym2.mem_mk_left _ _); cases hi
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portR1 (Sym2.mem_mk_left _ _); cases hi
      · rw [h] at heb; obtain ⟨_, hi⟩ := heb .portR1 (Sym2.mem_mk_left _ _); cases hi
    refine ⟨ab, hqs_perm.mem_iff.mpr hab, hab1, ?_, ?_⟩
    · intro hP; simp only [PR0, Sym2.eq_iff] at hP
      rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
      · exact hne_p.1 (ha1.symm.trans a)
      · exact hne_p.2.1 (ha1.symm.trans a)
      · exact hne_p.2.1 (ha2.symm.trans b)
      · exact hne_p.1 (ha2.symm.trans b)
    · intro hP; simp only [PR1, Sym2.eq_iff] at hP
      rcases h with ha1 | ha2 <;> rcases hP with ⟨a, b⟩ | ⟨a, b⟩
      · exact hne_p.2.2.1 (ha1.symm.trans a)
      · exact hne_p.2.2.2 (ha1.symm.trans a)
      · exact hne_p.2.2.2 (ha2.symm.trans b)
      · exact hne_p.2.2.1 (ha2.symm.trans b)
  have hbdryR : ∀ ab ∈ qs, ab.1 ∈ rightSideEdges kL kR → ∀ c, c ∉ rightSideEdges kL kR →
      ((familyGraph kL kR).lineGraph.Adj c ab.1 ∨ (familyGraph kL kR).lineGraph.Adj ab.2 c) →
      s(ab.1, ab.2) = PR0 ∨ s(ab.1, ab.2) = PR1 := by
    intro ab hab hab1 c hc hadj
    have hab2 := (hR_cl _ _ (hqs_adj ab hab)).mp hab1
    have hMab := hqs_adj ab hab
    rcases hadj with hca | hac
    · rcases rightSide_adj_outside hkR ab.1 c hab1 hc ((familyGraph kL kR).lineGraph.symm.symm _ _ hca) with
        ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
      · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) hR01; rw [h01, hp2]
      · left; have hp2 := hpartner_eq _ _ _ (h01 ▸ hMab) (M.adj_symm hR01); rw [h01, hp2, Sym2.eq_swap]
      · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) hR23; rw [h23, hp2]
      · right; have hp2 := hpartner_eq _ _ _ (h23 ▸ hMab) (M.adj_symm hR23); rw [h23, hp2, Sym2.eq_swap]
    · rcases rightSide_adj_outside hkR ab.2 c hab2 hc hac with
        ⟨h01 | h01, _⟩ | ⟨h23 | h23, _⟩
      · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) hR01; rw [h01, hp1, Sym2.eq_swap]
      · left; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h01 ▸ hMab)) (M.adj_symm hR01); rw [h01, hp1]
      · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) hR23; rw [h23, hp1, Sym2.eq_swap]
      · right; have hp1 := hpartner_eq _ _ _ (M.adj_symm (h23 ▸ hMab)) (M.adj_symm hR23); rw [h23, hp1]
  obtain ⟨kR_rot, sR, tR, hkR_rot, hrotR, hsR_in, htR_out, pRA, pRB, midR, hsR_eq, hRAB_set,
    _, _, _, _, _, _⟩ :=
    side_stretch_of_two_port_pairs qs hqs_ne hqs_flat_nd hqs_cyc (rightSideEdges kL kR) PR0 PR1 hPRne
      (fun ab hab => hR_cl ab.1 ab.2 (hqs_adj ab hab)) houtR hinnerR hbdryR
  -- Since `leftSideEdges` and `rightSideEdges` are disjoint, `sR` sits strictly inside `tL`!
  have hLR_disj : ∀ e : (familyGraph kL kR).edgeSet, e ∈ leftSideEdges kL kR → e ∉ rightSideEdges kL kR := by
    rintro ⟨e, he⟩ ⟨i, hi⟩ ⟨j, hj⟩
    induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.mem_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with h | h
      · cases h
      · rw [← h] at he; exact he
      · rw [← h] at he; exact he
      · cases h
  have hsL_not_R : ∀ ab ∈ sL, ab.1 ∉ rightSideEdges kL kR := fun ab hab => hLR_disj _ (hsL_in ab hab).1
  have hkR_ge : sL.length ≤ kR_rot := by
    by_contra hlt
    have hlt' : kR_rot < sL.length := by omega
    have hmem_sL : qs[kR_rot]'hkR_rot ∈ sL := by
      simp [qs, List.getElem_append_left hlt']
    have hmem_sR : qs[kR_rot]'hkR_rot ∈ sR := by
      have h1 : (qs.drop kR_rot ++ qs.take kR_rot)[0]'(by simp; omega) = qs[kR_rot]'hkR_rot := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_drop]; simp
      rw [← h1]
      have hsR_pos : 0 < sR.length := by rw [hsR_eq]; simp
      have h2 : (sR ++ tR)[0]'(by simp; omega) = sR[0]'hsR_pos := List.getElem_append_left hsR_pos
      have : (qs.drop kR_rot ++ qs.take kR_rot)[0]'(by simp; omega) = sR[0]'hsR_pos := by
        simpa [hrotR] using h2
      rw [this]; exact List.getElem_mem _
    exact hsL_not_R _ hmem_sL (hsR_in _ hmem_sR).1
  have hsR_le : sR.length ≤ qs.length - kR_rot := by
    by_contra hgt
    have hlt : qs.length - kR_rot < sR.length := by omega
    -- Then `(qs.drop kR_rot ++ qs.take kR_rot)[qs.length - kR_rot] = qs[0] ∈ sL` lies in `sR`, contradiction!
    have hsL_pos : 0 < sL.length := by rw [hsL_eq]; simp
    have hq0_sL : qs[0]'(by simp [qs]; omega) ∈ sL := by simp [qs, List.getElem_append_left hsL_pos]
    have hidx_len : (qs.drop kR_rot).length = qs.length - kR_rot := List.length_drop
    have hq0_eq : (qs.drop kR_rot ++ qs.take kR_rot)[qs.length - kR_rot]'(by simp; omega) =
        qs[0]'(by simp [qs]; omega) := by
      rw [List.getElem_append_right (by omega), List.getElem_take]; simp [hidx_len]
    have hq0_sR : (qs.drop kR_rot ++ qs.take kR_rot)[qs.length - kR_rot]'(by simp; omega) ∈ sR := by
      have : (sR ++ tR)[qs.length - kR_rot]'(by rw [← hrotR]; simp; omega) = sR[qs.length - kR_rot]'hlt :=
        List.getElem_append_left hlt
      have heq : (qs.drop kR_rot ++ qs.take kR_rot)[qs.length - kR_rot]'(by simp; omega) = sR[qs.length - kR_rot]'hlt := by
        simpa [hrotR] using this
      rw [heq]; exact List.getElem_mem _
    exact hsL_not_R _ hq0_sL (hsR_in _ (hq0_eq ▸ hq0_sR)).1
  -- Therefore `tL = m₁ ++ sR ++ m₂`!
  let m₁ := tL.take (kR_rot - sL.length)
  let m₂ := tL.drop (kR_rot - sL.length + sR.length)
  have htL_split : tL = m₁ ++ sR ++ m₂ := by
    have hdrop_eq : qs.drop kR_rot = sR ++ m₂ := by
      have h1 : qs.drop kR_rot = tL.drop (kR_rot - sL.length) := by
        dsimp only [qs]
        rw [List.drop_append]
        have : sL.drop kR_rot = [] := List.drop_eq_nil_of_le hkR_ge
        simp [this]
      have h2 : (qs.drop kR_rot).take sR.length = sR := by
        have h3 := congrArg (List.take sR.length) hrotR
        rw [List.take_append_of_le_length (by simp; omega), List.take_left] at h3
        exact h3
      have h4 : (qs.drop kR_rot).drop sR.length = m₂ := by
        rw [h1, List.drop_drop]
      conv_lhs => rw [← List.take_append_drop sR.length (qs.drop kR_rot), h2, h4]
    have h1 : tL = m₁ ++ tL.drop (kR_rot - sL.length) := (List.take_append_drop _ _).symm
    have h2 : tL.drop (kR_rot - sL.length) = qs.drop kR_rot := by
      dsimp only [qs]; rw [List.drop_append]; simp [List.drop_eq_nil_of_le hkR_ge]
    rw [h1, h2, hdrop_eq, List.append_assoc]
  -- Every pair in `m₁ ++ m₂` is outside BOTH `leftSideEdges` and `rightSideEdges`, hence is one of the 4 middle pairs!
  let toMidCode := midEdgeCode kL kR
  let toUnit (ab : (familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet) : Unit6 × Bool :=
    midCodeToUnit isMirror (toMidCode ab.1)
  have hmid_unit : ∀ ab ∈ m₁ ++ m₂,
      ∃ (u : Unit6) (fl : Bool),
        (u = .p1 ∨ u = .p2 ∨ u = .p3 ∨ u = .p4) ∧
        orientedMid isMirror u fl = some (toMidCode ab.1, toMidCode ab.2) ∧
        ab.1 ∈ middleEdgesSet kL kR ∧ ab.2 ∈ middleEdgesSet kL kR := by
    intro ab hab
    have hab_tL : ab ∈ tL := by
      rw [htL_split]
      rcases List.mem_append.mp hab with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    have hab_qs : ab ∈ qs := List.mem_append_right _ hab_tL
    have hab_notL : ab.1 ∉ leftSideEdges kL kR := (htL_out ab hab_tL).1
    have hab_notR : ab.1 ∉ rightSideEdges kL kR := by
      have hab_tR : ab ∈ tR := by
        have hperm_qs : (sL ++ m₁ ++ sR ++ m₂) = qs := by simp [qs, htL_split, List.append_assoc]
        have hdrop : qs.drop kR_rot = sR ++ m₂ := by
          have : sL.length + m₁.length = kR_rot := by
            have hl1 : kR_rot - sL.length ≤ tL.length := by
              have : qs.length = sL.length + tL.length := List.length_append
              omega
            simp [m₁, List.length_take, Nat.min_eq_left hl1]; omega
          have hqeq : qs = (sL ++ m₁) ++ (sR ++ m₂) := by simp [qs, htL_split, List.append_assoc]
          rw [hqeq, List.drop_append_of_le_length (by simp; omega)]
          simp [this]
        have htake : qs.take kR_rot = sL ++ m₁ := by
          have : sL.length + m₁.length = kR_rot := by
            have hl1 : kR_rot - sL.length ≤ tL.length := by
              have : qs.length = sL.length + tL.length := List.length_append
              omega
            simp [m₁, List.length_take, Nat.min_eq_left hl1]; omega
          have hqeq : qs = (sL ++ m₁) ++ (sR ++ m₂) := by simp [qs, htL_split, List.append_assoc]
          rw [hqeq, List.take_append_of_le_length (by simp; omega)]
          have : (sL ++ m₁).length = kR_rot := by simp [this]
          rw [← this, List.take_length]
        have htR_eq : tR = m₂ ++ sL ++ m₁ := by
          have h1 : sR ++ tR = sR ++ (m₂ ++ sL ++ m₁) := by
            rw [← hrotR, hdrop, htake]; simp [List.append_assoc]
          exact List.append_cancel_left h1
        rw [htR_eq]
        rcases List.mem_append.mp hab with h1 | h2
        · exact List.mem_append_right _ h1
        · exact List.mem_append_left _ (List.mem_append_left _ h2)
      exact (htR_out ab hab_tR).1
    -- Any edge outside `leftSideEdges` and `rightSideEdges` is one of the 8 middle edges!
    have he1_mid : ab.1 ∈ middleEdgesSet kL kR := by
      rcases ab with ⟨⟨e, he⟩, _⟩
      induction e using Sym2.ind with
      | _ x y =>
        cases x <;> cases y <;> simp only [familyGraph] at he
        all_goals try exact he.elim
        all_goals first
          | exact (hab_notL ⟨_, Sym2.mem_mk_left _ _⟩).elim
          | exact (hab_notL ⟨_, Sym2.mem_mk_right _ _⟩).elim
          | exact (hab_notR ⟨_, Sym2.mem_mk_left _ _⟩).elim
          | exact (hab_notR ⟨_, Sym2.mem_mk_right _ _⟩).elim
          | (simp [middleEdgesSet, Subtype.ext_iff, midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79])
    have hMab := hqs_adj ab hab_qs
    have hcase_mid : ∀ (u : Unit6) (fl : Bool) (e1 e2 : (familyGraph kL kR).edgeSet),
        ab.1 = e1 → M.Adj e1 e2 →
        (u = .p1 ∨ u = .p2 ∨ u = .p3 ∨ u = .p4) →
        orientedMid isMirror u fl = some (toMidCode e1, toMidCode e2) →
        e2 ∈ middleEdgesSet kL kR →
        ∃ (u : Unit6) (fl : Bool),
          (u = .p1 ∨ u = .p2 ∨ u = .p3 ∨ u = .p4) ∧
          orientedMid isMirror u fl = some (toMidCode ab.1, toMidCode ab.2) ∧
          ab.1 ∈ middleEdgesSet kL kR ∧ ab.2 ∈ middleEdgesSet kL kR := by
      intro u fl e1 e2 h1 h12 hu hor he2m
      have h2 : ab.2 = e2 := hpartner_eq _ _ _ (h1 ▸ hMab) h12
      exact ⟨u, fl, hu, by rw [h1, h2]; exact hor, he1_mid, h2 ▸ he2m⟩
    simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff] at he1_mid
    cases hm_bool : isMirror
    · rw [← hm_bool]
      obtain ⟨h1, h2, h3, h4⟩ := hmid_pairs.1 hm_bool
      rcases he1_mid with he | he | he | he | he | he | he | he
      · exact hcase_mid .p1 false _ _ he h1 (Or.inl rfl) (by simp [toMidCode, midEdgeCode_46, midEdgeCode_69, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p3 false _ _ he h3 (Or.inr (Or.inr (Or.inl rfl))) (by simp [toMidCode, midEdgeCode_47, midEdgeCode_78, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p2 false _ _ he h2 (Or.inr (Or.inl rfl)) (by simp [toMidCode, midEdgeCode_56, midEdgeCode_68, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p4 false _ _ he h4 (Or.inr (Or.inr (Or.inr rfl))) (by simp [toMidCode, midEdgeCode_57, midEdgeCode_79, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p2 true _ _ he (M.adj_symm h2) (Or.inr (Or.inl rfl)) (by simp [toMidCode, midEdgeCode_68, midEdgeCode_56, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p1 true _ _ he (M.adj_symm h1) (Or.inl rfl) (by simp [toMidCode, midEdgeCode_69, midEdgeCode_46, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p3 true _ _ he (M.adj_symm h3) (Or.inr (Or.inr (Or.inl rfl))) (by simp [toMidCode, midEdgeCode_78, midEdgeCode_47, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p4 true _ _ he (M.adj_symm h4) (Or.inr (Or.inr (Or.inr rfl))) (by simp [toMidCode, midEdgeCode_79, midEdgeCode_57, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
    · rw [← hm_bool]
      obtain ⟨h1, h2, h3, h4⟩ := hmid_pairs.2 hm_bool
      rcases he1_mid with he | he | he | he | he | he | he | he
      · exact hcase_mid .p1 false _ _ he h1 (Or.inl rfl) (by simp [toMidCode, midEdgeCode_46, midEdgeCode_68, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p3 false _ _ he h3 (Or.inr (Or.inr (Or.inl rfl))) (by simp [toMidCode, midEdgeCode_47, midEdgeCode_79, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p2 false _ _ he h2 (Or.inr (Or.inl rfl)) (by simp [toMidCode, midEdgeCode_56, midEdgeCode_69, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p4 false _ _ he h4 (Or.inr (Or.inr (Or.inr rfl))) (by simp [toMidCode, midEdgeCode_57, midEdgeCode_78, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p1 true _ _ he (M.adj_symm h1) (Or.inl rfl) (by simp [toMidCode, midEdgeCode_68, midEdgeCode_46, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p2 true _ _ he (M.adj_symm h2) (Or.inr (Or.inl rfl)) (by simp [toMidCode, midEdgeCode_69, midEdgeCode_56, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p4 true _ _ he (M.adj_symm h4) (Or.inr (Or.inr (Or.inr rfl))) (by simp [toMidCode, midEdgeCode_78, midEdgeCode_57, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
      · exact hcase_mid .p3 true _ _ he (M.adj_symm h3) (Or.inr (Or.inr (Or.inl rfl))) (by simp [toMidCode, midEdgeCode_79, midEdgeCode_47, orientedMid, midPairOf, hm_bool]) (by simp [middleEdgesSet])
  -- Orientation flags for `uL` and `uR`: `flL = false` iff `pLA` is `PL0` (so `uL` enters at port 4 and exits at port 5)
  let flL : Bool := decide (s(pLA.1, pLA.2) = PL1)
  let flR : Bool := decide (s(pRA.1, pRA.2) = PR1)
  let path5 : List (Unit6 × Bool) := m₁.map toUnit ++ [(.uR, flR)] ++ m₂.map toUnit
  -- Every middle pair in `m₁ ++ m₂` maps to its exact `orientedMid`
  have htoUnit_spec : ∀ ab ∈ m₁ ++ m₂,
      orientedMid isMirror (toUnit ab).1 (toUnit ab).2 = some (toMidCode ab.1, toMidCode ab.2) ∧
      ((toUnit ab).1 = .p1 ∨ (toUnit ab).1 = .p2 ∨ (toUnit ab).1 = .p3 ∨ (toUnit ab).1 = .p4) ∧
      ab.1 ∈ middleEdgesSet kL kR ∧ ab.2 ∈ middleEdgesSet kL kR := by
    intro ab hab
    obtain ⟨u, fl, hu, hor, hm1, hm2⟩ := hmid_unit ab hab
    have hEq : toUnit ab = (u, fl) :=
      midCodeToUnit_eq_of_orientedMid isMirror u fl (toMidCode ab.1) (toMidCode ab.2) hu hor
    rw [hEq]
    exact ⟨hor, hu, hm1, hm2⟩
  -- No left-side edge is adjacent to any right-side edge, so BOTH `m₁` and `m₂` are nonempty!
  have hLR_not_adj : ∀ eL eR : (familyGraph kL kR).edgeSet,
      eL ∈ leftSideEdges kL kR → eR ∈ rightSideEdges kL kR →
      ¬ (familyGraph kL kR).lineGraph.Adj eL eR := by
    intro eL eR hL hR hadj
    have hR_nL : eR ∉ leftSideEdges kL kR := fun h => hLR_disj eR h hR
    rcases leftSide_adj_outside hkL eL eR hL hR_nL hadj with ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩
    · exact midEdge_not_rightSide hmid hR
    · exact midEdge_not_rightSide hmid hR
  -- Show `(path5.map Prod.fst).Perm [.uR, .p1, .p2, .p3, .p4]`
  have hperm_mid : ((m₁ ++ m₂).map (fun ab => (toUnit ab).1)).Perm [.p1, .p2, .p3, .p4] := by
    have hnd_u : ((m₁ ++ m₂).map (fun ab => (toUnit ab).1)).Nodup := by
      have hm_sub : (m₁ ++ m₂).Sublist qs := by
        have h1 : qs = sL ++ (m₁ ++ (sR ++ m₂)) := by simp [qs, htL_split, List.append_assoc]
        rw [h1]
        exact (List.Sublist.append_left (List.sublist_append_right sR m₂) m₁).trans
          (List.sublist_append_right sL _)
      have hnd_m_flat : ((m₁ ++ m₂).flatMap (fun ab => [ab.1, ab.2])).Nodup :=
        hqs_flat_nd.sublist (hm_sub.flatMap _)
      rw [List.nodup_map_iff_inj_on (by
        have hflat_nd_pair : (m₁ ++ m₂).Nodup := by
          refine List.nodup_iff_injective_getElem.mpr (fun i j hij => ?_)
          have hfl : ∀ l : List ((familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet),
              (l.flatMap (fun ab => [ab.1, ab.2])).length = 2 * l.length := by
            intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
          have hfe : ∀ (l : List ((familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet)) (k : ℕ) (hk : k < l.length),
              (l.flatMap (fun ab => [ab.1, ab.2]))[2 * k]'(by rw [hfl]; omega) = (l[k]'hk).1 := by
            intro l; induction l with
            | nil => intro k hk; simp at hk
            | cons _ _ ih => intro k hk; cases k with | zero => rfl | succ r => simpa [show 2 * (r + 1) = 2 * r + 2 by omega] using ih r (by simpa using Nat.lt_of_succ_lt_succ hk)
          have h1 := List.nodup_iff_injective_getElem.mp hnd_m_flat
            (a₁ := ⟨2 * i.val, by rw [hfl]; omega⟩) (a₂ := ⟨2 * j.val, by rw [hfl]; omega⟩)
            (by dsimp only; rw [hfe _ i.val i.isLt, hfe _ j.val j.isLt]; exact congrArg Prod.fst hij)
          have hv := Fin.ext_iff.mp h1; dsimp only at hv; ext; omega
        exact hflat_nd_pair)]
      intro a ha b hb heq
      by_contra hne
      obtain ⟨ha_or, _, ha1m, _⟩ := htoUnit_spec a ha
      obtain ⟨hb_or, _, hb1m, _⟩ := htoUnit_spec b hb
      have hshare : a.1 = b.1 ∨ a.1 = b.2 := by
        rw [heq] at ha_or
        cases hfb : (toUnit b).2 <;> cases hfa : (toUnit a).2
        all_goals
          simp only [hfa, hfb, orientedMid] at ha_or hb_or
          cases hmp : midPairOf isMirror (toUnit b).1 with
          | none => simp [hmp] at hb_or
          | some pq =>
            simp only [hmp, Option.map_some, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at ha_or hb_or
            first
            | (left; exact midEdgeCode_inj ha1m hb1m (ha_or.1.symm.trans hb_or.1))
            | (right; exact midEdgeCode_inj ha1m (htoUnit_spec b hb).2.2.2 (ha_or.1.symm.trans hb_or.2))
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hij : i ≠ j := fun h => hne (by subst h; rfl)
      have hfl : ∀ l : List ((familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet),
          (l.flatMap (fun ab => [ab.1, ab.2])).length = 2 * l.length := by
        intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
      have hfe : ∀ (l : List ((familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet)) (k : ℕ) (hk : k < l.length),
          (l.flatMap (fun ab => [ab.1, ab.2]))[2 * k]'(by rw [hfl]; omega) = (l[k]'hk).1 := by
        intro l; induction l with
        | nil => intro k hk; simp at hk
        | cons _ _ ih => intro k hk; cases k with | zero => rfl | succ r => simpa [show 2 * (r + 1) = 2 * r + 2 by omega] using ih r (by simpa using Nat.lt_of_succ_lt_succ hk)
      have hfo : ∀ (l : List ((familyGraph kL kR).edgeSet × (familyGraph kL kR).edgeSet)) (k : ℕ) (hk : k < l.length),
          (l.flatMap (fun ab => [ab.1, ab.2]))[2 * k + 1]'(by rw [hfl]; omega) = (l[k]'hk).2 := by
        intro l; induction l with
        | nil => intro k hk; simp at hk
        | cons _ _ ih => intro k hk; cases k with | zero => rfl | succ r => simpa [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using ih r (by simpa using Nat.lt_of_succ_lt_succ hk)
      rcases hshare with h1 | h2
      · have hfin := List.nodup_iff_injective_getElem.mp hnd_m_flat
          (a₁ := ⟨2 * i, by rw [hfl]; omega⟩) (a₂ := ⟨2 * j, by rw [hfl]; omega⟩)
          (by dsimp only; rw [hfe _ i hi, hfe _ j hj, h1])
        have hv := Fin.ext_iff.mp hfin; dsimp only at hv; omega
      · have hfin := List.nodup_iff_injective_getElem.mp hnd_m_flat
          (a₁ := ⟨2 * i, by rw [hfl]; omega⟩) (a₂ := ⟨2 * j + 1, by rw [hfl]; omega⟩)
          (by dsimp only; rw [hfe _ i hi, hfo _ j hj, h2])
        have hv := Fin.ext_iff.mp hfin; dsimp only at hv; omega
    have hmem_all : ∀ u : Unit6, u ∈ (m₁ ++ m₂).map (fun ab => (toUnit ab).1) ↔
        u ∈ ([.p1, .p2, .p3, .p4] : List Unit6) := by
      intro u
      constructor
      · intro hu
        rw [List.mem_map] at hu
        obtain ⟨ab, hab, rfl⟩ := hu
        rcases (htoUnit_spec ab hab).2.1 with h | h | h | h <;> simp [h]
      · intro hu
        have hfind : ∀ eM : (familyGraph kL kR).edgeSet, eM ∈ middleEdgesSet kL kR →
            ∃ ab ∈ m₁ ++ m₂, ab.1 = eM ∨ ab.2 = eM := by
          intro eM heM
          obtain ⟨ab, hab, h⟩ := hmem_ps eM
          have hab_qs : ab ∈ qs := hqs_perm.mem_iff.mpr hab
          have heM_nL : eM ∉ leftSideEdges kL kR := midEdge_not_leftSide heM
          have heM_nR : eM ∉ rightSideEdges kL kR := midEdge_not_rightSide heM
          have hab_not_sL : ab ∉ sL := fun hs => by
            rcases h with h1 | h2
            · exact heM_nL (h1 ▸ (hsL_in ab hs).1)
            · exact heM_nL (h2 ▸ (hsL_in ab hs).2)
          have hab_not_sR : ab ∉ sR := fun hs => by
            rcases h with h1 | h2
            · exact heM_nR (h1 ▸ (hsR_in ab hs).1)
            · exact heM_nR (h2 ▸ (hsR_in ab hs).2)
          have hab_tL : ab ∈ tL := (List.mem_append.mp hab_qs).resolve_left hab_not_sL
          rw [htL_split] at hab_tL
          simp only [List.mem_append] at hab_tL
          refine ⟨ab, ?_, h⟩
          rcases hab_tL with (h1 | hR) | h2
          · exact List.mem_append_left _ h1
          · exact (hab_not_sR hR).elim
          · exact List.mem_append_right _ h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · obtain ⟨ab, hab, h⟩ := hfind (midEdge46 kL kR) (by simp [middleEdgesSet])
          rw [List.mem_map]; refine ⟨ab, hab, ?_⟩
          have hMab := hqs_adj ab (by rw [show qs = sL ++ (m₁ ++ sR ++ m₂) by rw [← htL_split]]; rcases List.mem_append.mp hab with h' | h' <;> simp [h'])
          rcases h with h1 | h2
          · simp [toUnit, toMidCode, h1, midEdgeCode_46, midCodeToUnit]
          · cases hm_b : isMirror
            · have he1 : ab.1 = midEdge69 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.1 hm_b).1
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_69, midCodeToUnit]
            · have he1 : ab.1 = midEdge68 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.2 hm_b).1
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_68, midCodeToUnit]
        · obtain ⟨ab, hab, h⟩ := hfind (midEdge56 kL kR) (by simp [middleEdgesSet])
          rw [List.mem_map]; refine ⟨ab, hab, ?_⟩
          have hMab := hqs_adj ab (by rw [show qs = sL ++ (m₁ ++ sR ++ m₂) by rw [← htL_split]]; rcases List.mem_append.mp hab with h' | h' <;> simp [h'])
          rcases h with h1 | h2
          · simp [toUnit, toMidCode, h1, midEdgeCode_56, midCodeToUnit]
          · cases hm_b : isMirror
            · have he1 : ab.1 = midEdge68 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.1 hm_b).2.1
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_68, midCodeToUnit]
            · have he1 : ab.1 = midEdge69 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.2 hm_b).2.1
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_69, midCodeToUnit]
        · obtain ⟨ab, hab, h⟩ := hfind (midEdge47 kL kR) (by simp [middleEdgesSet])
          rw [List.mem_map]; refine ⟨ab, hab, ?_⟩
          have hMab := hqs_adj ab (by rw [show qs = sL ++ (m₁ ++ sR ++ m₂) by rw [← htL_split]]; rcases List.mem_append.mp hab with h' | h' <;> simp [h'])
          rcases h with h1 | h2
          · simp [toUnit, toMidCode, h1, midEdgeCode_47, midCodeToUnit]
          · cases hm_b : isMirror
            · have he1 : ab.1 = midEdge78 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.1 hm_b).2.2.1
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_78, midCodeToUnit]
            · have he1 : ab.1 = midEdge79 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.2 hm_b).2.2.1
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_79, midCodeToUnit]
        · obtain ⟨ab, hab, h⟩ := hfind (midEdge57 kL kR) (by simp [middleEdgesSet])
          rw [List.mem_map]; refine ⟨ab, hab, ?_⟩
          have hMab := hqs_adj ab (by rw [show qs = sL ++ (m₁ ++ sR ++ m₂) by rw [← htL_split]]; rcases List.mem_append.mp hab with h' | h' <;> simp [h'])
          rcases h with h1 | h2
          · simp [toUnit, toMidCode, h1, midEdgeCode_57, midCodeToUnit]
          · cases hm_b : isMirror
            · have he1 : ab.1 = midEdge79 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.1 hm_b).2.2.2
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_79, midCodeToUnit]
            · have he1 : ab.1 = midEdge78 kL kR := hpartner_eq _ _ _ (M.adj_symm (h2 ▸ hMab)) (hmid_pairs.2 hm_b).2.2.2
              simp [toUnit, toMidCode, he1, hm_b, midEdgeCode_78, midCodeToUnit]
    exact (List.perm_ext_iff_of_nodup hnd_u (by decide)).mpr hmem_all
  have hperm_path5 : (path5.map Prod.fst).Perm [.uR, .p1, .p2, .p3, .p4] := by
    have h1 : path5.map Prod.fst = m₁.map (fun ab => (toUnit ab).1) ++ [Unit6.uR] ++ m₂.map (fun ab => (toUnit ab).1) := by
      simp [path5, List.map_map, Function.comp_def]
    rw [h1]
    have h2 : (m₁.map (fun ab => (toUnit ab).1) ++ [Unit6.uR] ++ m₂.map (fun ab => (toUnit ab).1)).Perm
        (Unit6.uR :: (m₁ ++ m₂).map (fun ab => (toUnit ab).1)) := by
      rw [List.map_append]
      have ha : (m₁.map (fun ab => (toUnit ab).1) ++ [Unit6.uR]).Perm (Unit6.uR :: m₁.map (fun ab => (toUnit ab).1)) :=
        List.perm_append_singleton _ _
      exact ha.append_right _
    exact h2.trans (hperm_mid.cons Unit6.uR)
  -- Verify consecutive `unitCompat` along `(.uL, flL) :: path5`, then apply `canClose6_of_path`!
  have hqs_eq_4 : qs = sL ++ m₁ ++ sR ++ m₂ := by simp [qs, htL_split, List.append_assoc]
  have hsL_pos : 0 < sL.length := by rw [hsL_eq]; simp
  have hsR_pos : 0 < sR.length := by rw [hsR_eq]; simp
  have hsL_head : sL[0]'hsL_pos = pLA := by simp [hsL_eq]
  have hsL_last : sL[sL.length - 1]'(by omega) = pLB := by
    have h1 := List.getLast_eq_getElem (l := sL) (by rw [hsL_eq]; simp)
    have h2 : sL.getLast (by rw [hsL_eq]; simp) = pLB := by simp [hsL_eq]
    exact h1.symm.trans h2
  have hsR_head : sR[0]'hsR_pos = pRA := by simp [hsR_eq]
  have hsR_last : sR[sR.length - 1]'(by omega) = pRB := by
    have h1 := List.getLast_eq_getElem (l := sR) (by rw [hsR_eq]; simp)
    have h2 : sR.getLast (by rw [hsR_eq]; simp) = pRB := by simp [hsR_eq]
    exact h1.symm.trans h2
  -- Extract port identities for `pLA, pLB` from `hLAB_set` and `flL`, and for `pRA, pRB` from `hRAB_set` and `flR`
  have hL_ports :
      (flL = false → (pLA.1 = leftPortEdge0 kL kR hkL ∨ pLA.1 = leftPortEdge1 kL kR hkL) ∧
                     (pLB.2 = leftPortEdge2 kL kR hkL ∨ pLB.2 = leftPortEdge3 kL kR hkL)) ∧
      (flL = true  → (pLA.1 = leftPortEdge2 kL kR hkL ∨ pLA.1 = leftPortEdge3 kL kR hkL) ∧
                     (pLB.2 = leftPortEdge0 kL kR hkL ∨ pLB.2 = leftPortEdge1 kL kR hkL)) := by
    have hA_in : s(pLA.1, pLA.2) = PL0 ∨ s(pLA.1, pLA.2) = PL1 := by
      have : s(pLA.1, pLA.2) ∈ ({PL0, PL1} : Set _) := hLAB_set ▸ Set.mem_insert _ _
      simpa using this
    have hB_in : s(pLB.1, pLB.2) = PL0 ∨ s(pLB.1, pLB.2) = PL1 := by
      have : s(pLB.1, pLB.2) ∈ ({PL0, PL1} : Set _) := hLAB_set ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      simpa using this
    have hAB_ne : s(pLA.1, pLA.2) ≠ s(pLB.1, pLB.2) := by
      intro heq
      have h1 : PL0 ∈ ({s(pLA.1, pLA.2), s(pLB.1, pLB.2)} : Set _) := hLAB_set.symm ▸ Set.mem_insert PL0 _
      have h2 : PL1 ∈ ({s(pLA.1, pLA.2), s(pLB.1, pLB.2)} : Set _) := hLAB_set.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton PL1)
      rw [heq] at h1 h2; simp at h1 h2; exact hPLne (h1.trans h2.symm)
    constructor <;> intro hfl
    · have hA1 : s(pLA.1, pLA.2) ≠ PL1 := by simp [flL] at hfl; exact hfl
      have hA0 : s(pLA.1, pLA.2) = PL0 := hA_in.resolve_right hA1
      have hB1 : s(pLB.1, pLB.2) = PL1 := hB_in.resolve_left (fun h => hAB_ne (hA0.trans h.symm))
      rw [Sym2.eq_iff] at hA0 hB1
      exact ⟨by rcases hA0 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h],
             by rcases hB1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]⟩
    · have hA1 : s(pLA.1, pLA.2) = PL1 := by simp [flL] at hfl; exact hfl
      have hB0 : s(pLB.1, pLB.2) = PL0 := hB_in.resolve_right (fun h => hAB_ne (hA1.trans h.symm))
      rw [Sym2.eq_iff] at hA1 hB0
      exact ⟨by rcases hA1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h],
             by rcases hB0 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]⟩
  have hR_ports :
      (flR = false → (pRA.1 = rightPortEdge0 kL kR hkR ∨ pRA.1 = rightPortEdge1 kL kR hkR) ∧
                     (pRB.2 = rightPortEdge2 kL kR hkR ∨ pRB.2 = rightPortEdge3 kL kR hkR)) ∧
      (flR = true  → (pRA.1 = rightPortEdge2 kL kR hkR ∨ pRA.1 = rightPortEdge3 kL kR hkR) ∧
                     (pRB.2 = rightPortEdge0 kL kR hkR ∨ pRB.2 = rightPortEdge1 kL kR hkR)) := by
    have hA_in : s(pRA.1, pRA.2) = PR0 ∨ s(pRA.1, pRA.2) = PR1 := by
      have : s(pRA.1, pRA.2) ∈ ({PR0, PR1} : Set _) := hRAB_set ▸ Set.mem_insert _ _
      simpa using this
    have hB_in : s(pRB.1, pRB.2) = PR0 ∨ s(pRB.1, pRB.2) = PR1 := by
      have : s(pRB.1, pRB.2) ∈ ({PR0, PR1} : Set _) := hRAB_set ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      simpa using this
    have hAB_ne : s(pRA.1, pRA.2) ≠ s(pRB.1, pRB.2) := by
      intro heq
      have h1 : PR0 ∈ ({s(pRA.1, pRA.2), s(pRB.1, pRB.2)} : Set _) := hRAB_set.symm ▸ Set.mem_insert PR0 _
      have h2 : PR1 ∈ ({s(pRA.1, pRA.2), s(pRB.1, pRB.2)} : Set _) := hRAB_set.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton PR1)
      rw [heq] at h1 h2; simp at h1 h2; exact hPRne (h1.trans h2.symm)
    constructor <;> intro hfl
    · have hA1 : s(pRA.1, pRA.2) ≠ PR1 := by simp [flR] at hfl; exact hfl
      have hA0 : s(pRA.1, pRA.2) = PR0 := hA_in.resolve_right hA1
      have hB1 : s(pRB.1, pRB.2) = PR1 := hB_in.resolve_left (fun h => hAB_ne (hA0.trans h.symm))
      rw [Sym2.eq_iff] at hA0 hB1
      exact ⟨by rcases hA0 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h],
             by rcases hB1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]⟩
    · have hA1 : s(pRA.1, pRA.2) = PR1 := by simp [flR] at hfl; exact hfl
      have hB0 : s(pRB.1, pRB.2) = PR0 := hB_in.resolve_right (fun h => hAB_ne (hA1.trans h.symm))
      rw [Sym2.eq_iff] at hA1 hB0
      exact ⟨by rcases hA1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h],
             by rcases hB0 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]⟩
  exact no_four_seg_middle_cycle hkL hkR isMirror flL flR qs sL sR m₁ m₂ pLA pLB pRA pRB
    hqs_eq_4 hqs_cyc hsL_pos hsR_pos hsL_head hsL_last hsR_head hsR_last
    (hsL_in pLA (by rw [hsL_eq]; simp)).1 (hsL_in pLB (by rw [hsL_eq]; simp)).2
    (hsR_in pRA (by rw [hsR_eq]; simp)).1 (hsR_in pRB (by rw [hsR_eq]; simp)).2
    hL_ports hR_ports hLR_not_adj htoUnit_spec (by simpa [path5, List.append_assoc] using hperm_path5)

/-- Theorem 1 (`thm:Fn`): Complete structure and PMH failure theorem for `F(k_L, k_R)`. -/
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
  obtain ⟨hcard, hreg, hedge, hham, heul, hec, hcr, hmr⟩ := familyGraph_structure kL kR hkL hkR
  have hfail : ∀ M, (IsCrossedForm kL kR hkL hkR M ∨ IsMirrorForm kL kR hkL hkR M) → ¬ HamCycleContains M :=
    fun M hform => lem_middle kL kR hkL hkR M hform
  have hnoPMH : ¬ HasPMHProperty (familyGraph kL kR).lineGraph := by
    intro hpmh
    obtain ⟨M, hM⟩ := hcr
    exact hfail M (Or.inl hM) (hpmh.2 M hM.1)
  exact ⟨hcard, hreg, hedge, hham, heul, hec, hcr, hmr, hfail, hnoPMH⟩

end LineGraphPerfectMatchings
