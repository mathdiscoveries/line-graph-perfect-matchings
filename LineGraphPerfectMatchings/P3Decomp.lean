/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings.Defs

/-!
# P3-Decompositions and Eulerian Circuits (`LineGraphPerfectMatchings.P3Decomp`)

Proves:
- `lem_p3`: every finite connected graph with an even number of edges has a P3-decomposition
  (perfect matching of its line graph), via parity-flipping edge-centre assignments along walks.
- `matchingOfInvolution`: constructs a perfect matching of `L(G)` from a fixed-point-free
  adjacent involution on `G.edgeSet`.
- `exists_isEulerian_of_even_degree`: Euler's theorem (finite connected graph with all degrees
  even has a closed Eulerian walk), via Hierholzer's maximal closed-trail splicing.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings

open SimpleGraph

/-! ## Perfect matchings from involutions -/

/-- Build a spanning 1-regular subgraph (perfect matching) from a fixed-point-free
adjacent involution on `H`. -/
def matchingOfInvolution {W : Type*} {H : SimpleGraph W}
    (partner : W → W)
    (hinv : ∀ w, partner (partner w) = w)
    (hadj : ∀ w, H.Adj w (partner w)) :
    H.Subgraph where
  verts := Set.univ
  Adj u v := v = partner u
  adj_sub := by
    rintro u v rfl
    exact hadj u
  edge_vert := by
    intro _ _ _
    trivial
  symm := ⟨by
    rintro u v rfl
    exact (hinv u).symm⟩

theorem matchingOfInvolution_isPerfectMatching {W : Type*} {H : SimpleGraph W}
    (partner : W → W)
    (hinv : ∀ w, partner (partner w) = w)
    (hadj : ∀ w, H.Adj w (partner w)) :
    (matchingOfInvolution partner hinv hadj).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro w
  exact ⟨partner w, rfl, fun _ hu => hu⟩

/-! ## Pairing an even finite set -/

theorem exists_involution_of_even_card {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card = 2 * n →
      ∃ f : α → α,
        (∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧ f (f x) = x) ∧
        (∀ x ∉ s, f x = x)
  | 0, s, hcard => by
      have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨id, ?_, fun _ _ => rfl⟩
      intro x hx
      simp [hempty] at hx
  | n + 1, s, hcard => by
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      have hcard1 : (s.erase a).card = 2 * n + 1 := by
        rw [Finset.card_erase_of_mem ha]; omega
      have hne2 : (s.erase a).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hne2
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbs : b ∈ s := (Finset.mem_erase.mp hb).2
      let s' := (s.erase a).erase b
      have hcard' : s'.card = 2 * n := by
        dsimp only [s']
        rw [Finset.card_erase_of_mem hb, hcard1]; omega
      obtain ⟨f', hf'in, hf'out⟩ := exists_involution_of_even_card n s' hcard'
      let f : α → α := fun x => if x = a then b else if x = b then a else f' x
      refine ⟨f, ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · subst hxa
          have hfa : f x = b := by simp [f]
          have hfb : f b = x := by simp [f, hba]
          exact ⟨hfa ▸ hbs, hfa ▸ hba, by rw [hfa, hfb]⟩
        · by_cases hxb : x = b
          · subst hxb
            have hfb : f x = a := by simp [f, hba]
            have hfa : f a = x := by simp [f]
            exact ⟨hfb ▸ ha, hfb ▸ hba.symm, by rw [hfb, hfa]⟩
          · have hxs' : x ∈ s' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            obtain ⟨hfx_in, hfx_ne, hfx_inv⟩ := hf'in x hxs'
            have hfx_ne_b : f' x ≠ b := (Finset.mem_erase.mp hfx_in).1
            have hfx_ne_a : f' x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hfx_in).2).1
            have hfx_s : f' x ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hfx_in).2).2
            refine ⟨?_, ?_, ?_⟩
            · simpa [f, hxa, hxb] using hfx_s
            · simpa [f, hxa, hxb] using hfx_ne
            · simp [f, hxa, hxb, hfx_ne_a, hfx_ne_b, hfx_inv]
      · intro x hx
        have hxa : x ≠ a := fun h => hx (h ▸ ha)
        have hxb : x ≠ b := fun h => hx (h ▸ hbs)
        have hxs' : x ∉ s' := fun h => hx (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
        simp [f, hxa, hxb, hf'out x hxs']

/-! ## Proof of Lemma 5 (`lem:p3`) -/

private theorem edge_has_end {V : Type*} (e : Sym2 V) : ∃ v : V, v ∈ e :=
  Sym2.ind (fun u _ => ⟨u, Sym2.mem_mk_left u _⟩) e

private theorem edge_other_end {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) {u : V}
    (hu : u ∈ (e : Sym2 V)) : ∃ v : V, v ≠ u ∧ (e : Sym2 V) = s(u, v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj he
    rw [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨b, hab.symm, rfl⟩
    · exact ⟨a, hab, Sym2.eq_swap⟩

/-- Count of edges assigned to centre `v` under `c`. -/
private def centreCount {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.edgeSet → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e : G.edgeSet => c e = v)).card

/-- Set of vertices with odd `centreCount`. -/
private def oddCentres {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.edgeSet → V) : Finset V :=
  Finset.univ.filter (fun v : V => Odd (centreCount c v))

private theorem sum_centreCount {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.edgeSet → V) :
    ∑ v : V, centreCount c v = G.edgeFinset.card := by
  have h1 : ∑ v : V, centreCount c v = Fintype.card G.edgeSet := by
    unfold centreCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hxy (h1.symm.trans h2)
  rw [h1]
  exact (Set.toFinset_card G.edgeSet).symm

private theorem even_card_oddCentres {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (heven : Even G.edgeFinset.card) (c : G.edgeSet → V) :
    Even (oddCentres c).card := by
  have hsum : (∑ v : V, centreCount c v) % 2 = 0 := by
    rw [sum_centreCount]
    rcases heven with ⟨m, hm⟩
    omega
  have hmod : (∑ v : V, centreCount c v) % 2 = (oddCentres c).card % 2 := by
    have hstep : ∀ s : Finset V,
        (∑ v ∈ s, centreCount c v) % 2 = (s.filter (fun v => Odd (centreCount c v))).card % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        by_cases ho : Odd (centreCount c a)
        · have hnot : a ∉ s.filter (fun v => Odd (centreCount c v)) :=
            fun h => ha (Finset.mem_filter.mp h).1
          simp only [ho, ↓reduceIte]
          rw [Finset.card_insert_of_notMem hnot]
          rcases ho with ⟨k, hk⟩
          omega
        · simp only [ho, ↓reduceIte]
          have hev : Even (centreCount c a) := Nat.not_odd_iff_even.mp ho
          rcases hev with ⟨k, hk⟩
          omega
    simpa [oddCentres] using hstep Finset.univ
  have hzero : (oddCentres c).card % 2 = 0 := hmod.symm.trans hsum
  exact Nat.even_iff.mpr hzero

/-- Flip a single edge `e = s(u, v)` to toggle parities at `u` and `v`. -/
private theorem flip_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : G.edgeSet → V) (hc : ∀ e : G.edgeSet, c e ∈ (e : Sym2 V))
    {u v : V} (huv : G.Adj u v) :
    ∃ c' : G.edgeSet → V,
      (∀ e : G.edgeSet, c' e ∈ (e : Sym2 V)) ∧
      (∀ w, Odd (centreCount c' w) ↔
        if w = u ∨ w = v then ¬ Odd (centreCount c w) else Odd (centreCount c w)) := by
  let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
  have hne : u ≠ v := G.ne_of_adj huv
  let target : V := if c e₀ = u then v else u
  have hce₀_cases : c e₀ = u ∨ c e₀ = v := by
    have hmem := hc e₀
    simpa [e₀, Sym2.mem_iff] using hmem
  let c' : G.edgeSet → V := fun e => if e = e₀ then target else c e
  refine ⟨c', ?_, ?_⟩
  · intro e
    by_cases he : e = e₀
    · subst he
      simp only [c', ↓reduceIte, target, e₀]
      split_ifs <;> simp [Sym2.mem_iff]
    · simp [c', he, hc e]
  · intro w
    have hdiff : ∀ a b : V, a ≠ b → c e₀ = a → target = b →
        (∀ x, centreCount c' x =
          if x = a then centreCount c x - 1
          else if x = b then centreCount c x + 1
          else centreCount c x) ∧
        1 ≤ centreCount c a := by
      intro a b hab hca htb
      have ha_mem : e₀ ∈ Finset.univ.filter (fun e : G.edgeSet => c e = a) := by
        simp [hca]
      have ha_pos : 1 ≤ centreCount c a := Finset.card_pos.mpr ⟨e₀, ha_mem⟩
      refine ⟨fun x => ?_, ha_pos⟩
      by_cases hxa : x = a
      · subst hxa
        have hfilt : Finset.univ.filter (fun e : G.edgeSet => c' e = x) =
            (Finset.univ.filter (fun e : G.edgeSet => c e = x)).erase e₀ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, c']
          by_cases he : e = e₀
          · subst he; simp [htb, hab.symm]
          · simp [he]
        simp only [centreCount, ↓reduceIte, hfilt, Finset.card_erase_of_mem ha_mem]
      · by_cases hxb : x = b
        · subst hxb
          have hnotmem : e₀ ∉ Finset.univ.filter (fun e : G.edgeSet => c e = x) := by
            simp [hca, hab]
          have hfilt : Finset.univ.filter (fun e : G.edgeSet => c' e = x) =
              insert e₀ (Finset.univ.filter (fun e : G.edgeSet => c e = x)) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, c']
            by_cases he : e = e₀
            · subst he; simp [htb]
            · simp [he]
          simp only [centreCount, hxa, ↓reduceIte, hfilt,
            Finset.card_insert_of_notMem hnotmem]
        · have hfilt : Finset.univ.filter (fun e : G.edgeSet => c' e = x) =
              Finset.univ.filter (fun e : G.edgeSet => c e = x) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, c']
            by_cases he : e = e₀
            · subst he; simp [htb, hca, Ne.symm hxa, Ne.symm hxb]
            · simp [he]
          simp only [centreCount, hxa, hxb, ↓reduceIte, hfilt]
    rcases hce₀_cases with hcu | hcv
    · have htb : target = v := by simp [target, hcu]
      obtain ⟨hcnt, hpos⟩ := hdiff u v hne hcu htb
      have hw := hcnt w
      by_cases hwu : w = u
      · subst hwu
        simp only [↓reduceIte, true_or] at hw ⊢
        rw [hw, Nat.odd_iff, Nat.odd_iff]
        omega
      · by_cases hwv : w = v
        · subst hwv
          simp only [hwu, ↓reduceIte, or_true] at hw ⊢
          rw [hw, Nat.odd_iff, Nat.odd_iff]
          omega
        · simp only [hwu, hwv, or_self, ↓reduceIte] at hw ⊢
          rw [hw]
    · have hcu : c e₀ ≠ u := fun h => hne (h.symm.trans hcv)
      have htb : target = u := by simp [target, hcu]
      obtain ⟨hcnt, hpos⟩ := hdiff v u hne.symm hcv htb
      have hw := hcnt w
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte, or_true] at hw ⊢
        rw [hw, Nat.odd_iff, Nat.odd_iff]
        omega
      · by_cases hwu : w = u
        · subst hwu
          simp only [hwv, ↓reduceIte, true_or] at hw ⊢
          rw [hw, Nat.odd_iff, Nat.odd_iff]
          omega
        · simp only [hwv, hwu, or_self, ↓reduceIte] at hw ⊢
          rw [hw]

/-- Flipping along any walk `w : G.Walk a b` toggles parity ONLY at `a` and `b`
(or nowhere if `a = b`). -/
private theorem flip_walk {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (p : G.Walk a b) :
    ∀ c : G.edgeSet → V, (∀ e : G.edgeSet, c e ∈ (e : Sym2 V)) →
      ∃ c' : G.edgeSet → V,
        (∀ e : G.edgeSet, c' e ∈ (e : Sym2 V)) ∧
        (∀ w, Odd (centreCount c' w) ↔
          if a = b then Odd (centreCount c w)
          else if w = a ∨ w = b then ¬ Odd (centreCount c w)
          else Odd (centreCount c w)) := by
  induction p with
  | nil =>
    intro c hc
    exact ⟨c, hc, fun w => by simp⟩
  | @cons x y z hxy rest ih =>
    intro c hc
    obtain ⟨c₁, hc₁, hpar₁⟩ := flip_edge c hc hxy
    obtain ⟨c₂, hc₂, hpar₂⟩ := ih c₁ hc₁
    refine ⟨c₂, hc₂, fun w => ?_⟩
    have h1 := hpar₁ w
    have h2 := hpar₂ w
    have hne : x ≠ y := G.ne_of_adj hxy
    rw [h2]
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte, hne]
      exact h1
    · by_cases hxz : x = z
      · subst hxz
        simp only [hyz, ↓reduceIte]
        by_cases h : w = x ∨ w = y
        · have h' : w = y ∨ w = x := h.symm
          simp only [h, h', ↓reduceIte] at h1 ⊢
          rw [h1, Classical.not_not]
        · have h' : ¬(w = y ∨ w = x) := fun hh => h hh.symm
          simp only [h, h', ↓reduceIte] at h1 ⊢
          exact h1
      · simp only [hyz, hxz, ↓reduceIte]
        by_cases hwx : w = x
        · have hwy : w ≠ y := fun h => hne (hwx.symm.trans h)
          have hwz : w ≠ z := fun h => hxz (hwx.symm.trans h)
          have ha : w = x ∨ w = y := Or.inl hwx
          have hb : ¬(w = y ∨ w = z) := fun h => h.elim hwy hwz
          have hc : w = x ∨ w = z := Or.inl hwx
          simp only [ha, hb, hc, ↓reduceIte] at h1 ⊢
          exact h1
        · by_cases hwy : w = y
          · have hwz : w ≠ z := fun h => hyz (hwy.symm.trans h)
            have ha : w = x ∨ w = y := Or.inr hwy
            have hb : w = y ∨ w = z := Or.inl hwy
            have hc : ¬(w = x ∨ w = z) := fun h => h.elim hwx hwz
            simp only [ha, hb, hc, ↓reduceIte] at h1 ⊢
            rw [h1, Classical.not_not]
          · by_cases hwz : w = z
            · have ha : ¬(w = x ∨ w = y) := fun h => h.elim hwx hwy
              have hb : w = y ∨ w = z := Or.inr hwz
              have hc : w = x ∨ w = z := Or.inr hwz
              simp only [ha, hb, hc, ↓reduceIte] at h1 ⊢
              rw [h1]
            · have ha : ¬(w = x ∨ w = y) := fun h => h.elim hwx hwy
              have hb : ¬(w = y ∨ w = z) := fun h => h.elim hwy hwz
              have hc : ¬(w = x ∨ w = z) := fun h => h.elim hwx hwz
              simp only [ha, hb, hc, ↓reduceIte] at h1 ⊢
              exact h1

/-- Every finite connected graph with an even number of edges admits an edge-centre assignment
in which every vertex receives an even number of edges. -/
private theorem exists_even_centre_assignment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : Even G.edgeFinset.card) :
    ∃ c : G.edgeSet → V,
      (∀ e : G.edgeSet, c e ∈ (e : Sym2 V)) ∧ (∀ v, Even (centreCount c v)) := by
  have hstep : ∀ n : ℕ, ∀ c : G.edgeSet → V, (∀ e : G.edgeSet, c e ∈ (e : Sym2 V)) →
      (oddCentres c).card ≤ n →
      ∃ c' : G.edgeSet → V,
        (∀ e : G.edgeSet, c' e ∈ (e : Sym2 V)) ∧ (∀ v, Even (centreCount c' v)) := by
    intro n
    induction n with
    | zero =>
      intro c hc hle
      have hempty : oddCentres c = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      refine ⟨c, hc, fun v => ?_⟩
      by_contra hnot
      have ho : Odd (centreCount c v) := Nat.not_even_iff_odd.mp hnot
      have hmem : v ∈ oddCentres c := by simp [oddCentres, ho]
      simp [hempty] at hmem
    | succ n ih =>
      intro c hc hle
      by_cases hzero : (oddCentres c).card = 0
      · exact ih c hc (by omega)
      · have hev_odd : Even (oddCentres c).card := even_card_oddCentres heven c
        have hge2 : 2 ≤ (oddCentres c).card := by
          rcases hev_odd with ⟨m, hm⟩; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (oddCentres c).card)
        obtain ⟨p⟩ := hconn.preconnected a b
        obtain ⟨c₁, hc₁, hpar₁⟩ := flip_walk p c hc
        have hsub : oddCentres c₁ = ((oddCentres c).erase a).erase b := by
          ext w
          simp only [oddCentres, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, hpar₁ w, hab, ↓reduceIte]
          by_cases hwa : w = a
          · subst hwa
            have hoa : Odd (centreCount c w) := (Finset.mem_filter.mp ha).2
            simp [hoa]
          · by_cases hwb : w = b
            · subst hwb
              have hob : Odd (centreCount c w) := (Finset.mem_filter.mp hb).2
              simp [hob]
            · simp [hwa, hwb]
        have hcard1 : (oddCentres c₁).card ≤ n := by
          rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
            Finset.card_erase_of_mem ha]
          omega
        exact ih c₁ hc₁ hcard1
  let c₀ : G.edgeSet → V := fun e => Classical.choose (edge_has_end (e : Sym2 V))
  have hc₀ : ∀ e : G.edgeSet, c₀ e ∈ (e : Sym2 V) :=
    fun e => Classical.choose_spec (edge_has_end (e : Sym2 V))
  exact hstep (oddCentres c₀).card c₀ hc₀ le_rfl

/-- Lemma 5 (`lem:p3`): Every finite connected graph with an even number of edges has a
P3-decomposition. -/
theorem lem_p3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : Even G.edgeFinset.card) :
    ∃ M : G.lineGraph.Subgraph, IsP3Decomposition G M := by
  obtain ⟨c, hc_mem, hc_even⟩ := exists_even_centre_assignment G hconn heven
  have hpair : ∀ v : V,
      ∃ f : G.edgeSet → G.edgeSet,
        (∀ e ∈ Finset.univ.filter (fun e : G.edgeSet => c e = v),
          f e ∈ Finset.univ.filter (fun e : G.edgeSet => c e = v) ∧ f e ≠ e ∧ f (f e) = e) ∧
        (∀ e ∉ Finset.univ.filter (fun e : G.edgeSet => c e = v), f e = e) := by
    intro v
    rcases hc_even v with ⟨m, hm⟩
    exact exists_involution_of_even_card m _ (by unfold centreCount at hm; omega)
  choose fv hfv_in _ using hpair
  let partner : G.edgeSet → G.edgeSet := fun e => fv (c e) e
  have hpartner_in : ∀ e : G.edgeSet,
      c (partner e) = c e ∧ partner e ≠ e ∧ partner (partner e) = e := by
    intro e
    have he_mem : e ∈ Finset.univ.filter (fun e' : G.edgeSet => c e' = c e) := by simp
    obtain ⟨h1, h2, h3⟩ := hfv_in (c e) e he_mem
    have hc_eq : c (partner e) = c e := (Finset.mem_filter.mp h1).2
    refine ⟨hc_eq, h2, ?_⟩
    dsimp only [partner]
    rw [hc_eq]
    exact h3
  have hadj : ∀ e : G.edgeSet, G.lineGraph.Adj e (partner e) := by
    intro e
    obtain ⟨hc_eq, hne, _⟩ := hpartner_in e
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨hne.symm, c e, hc_mem e, hc_eq ▸ hc_mem (partner e)⟩
  refine ⟨matchingOfInvolution partner (fun e => (hpartner_in e).2.2) hadj, ?_⟩
  exact matchingOfInvolution_isPerfectMatching partner (fun e => (hpartner_in e).2.2) hadj

/-! ## Euler's Theorem (Hierholzer maximal closed-trail splicing) -/

/-- Number of edges in a walk `p` incident to `w`. -/
private def walkIncCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (w : V) : ℕ :=
  (p.edges.filter (fun e => decide (w ∈ e))).length

private theorem walkIncCount_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (w : V) :
    walkIncCount p w % 2 = ((if w = u then 1 else 0) + (if w = v then 1 else 0)) % 2 := by
  induction p with
  | nil =>
    simp only [walkIncCount, Walk.edges_nil, List.filter_nil, List.length_nil]
    split_ifs <;> omega
  | @cons a b c hab rest ih =>
    have hne : a ≠ b := G.ne_of_adj hab
    have hstep : walkIncCount (Walk.cons hab rest) w =
        (if w = a ∨ w = b then 1 else 0) + walkIncCount rest w := by
      unfold walkIncCount
      simp only [Walk.edges_cons, List.filter_cons, Sym2.mem_iff]
      split_ifs <;> simp_all [Nat.add_comm]
    rw [hstep]
    have hba : b ≠ a := hne.symm
    by_cases hwa : w = a
    · subst hwa
      simp only [true_or, hne, ↓reduceIte] at ih ⊢
      omega
    · by_cases hwb : w = b
      · subst hwb
        simp only [or_true, hba, ↓reduceIte] at ih ⊢
        omega
      · simp only [hwa, hwb, or_self, ↓reduceIte] at ih ⊢
        simpa using ih

private theorem even_walkIncCount_closed {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (w : V) : Even (walkIncCount p w) := by
  have h := walkIncCount_parity p w
  rw [Nat.even_iff, h]
  split_ifs <;> omega

private theorem odd_walkIncCount_open {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (huv : u ≠ v) : Odd (walkIncCount p v) := by
  have h := walkIncCount_parity p v
  rw [Nat.odd_iff, h]
  simp [huv.symm]

/-- For a trail `p`, the edges of `p` incident to `w` correspond bijectively to the
neighbors `y` of `w` with `s(w, y) ∈ p.edges`. -/
private theorem card_used_neighbors_eq_walkIncCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) (ht : p.IsTrail) (w : V) :
    ((G.neighborFinset w).filter (fun y => s(w, y) ∈ p.edges)).card = walkIncCount p w := by
  have hnodup : (p.edges.filter (fun e => decide (w ∈ e))).Nodup :=
    ht.edges_nodup.filter _
  rw [walkIncCount, ← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun y _ => s(w, y)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, mem_neighborFinset] at hy
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Sym2.mem_iff, true_or,
      and_true]
    exact hy.2
  · intro y₁ hy₁ y₂ _ heq
    have hwy1 : G.Adj w y₁ := (mem_neighborFinset G w y₁).mp (Finset.mem_filter.mp hy₁).1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact (G.ne_of_adj hwy1 h2.symm).elim
  · intro e he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    have hedge : e ∈ G.edgeSet := p.edges_subset_edgeSet he.1
    obtain ⟨y, _, heq⟩ := edge_other_end ⟨e, hedge⟩ he.2
    refine ⟨y, ?_, heq.symm⟩
    simp only [Finset.mem_filter, mem_neighborFinset]
    refine ⟨?_, heq ▸ he.1⟩
    rw [← SimpleGraph.mem_edgeSet, ← heq]
    exact hedge

private theorem degree_deleteEdges_trail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) (ht : p.IsTrail) (w : V)
    [DecidableRel (G.deleteEdges p.edgeSet).Adj] :
    (G.deleteEdges p.edgeSet).degree w + walkIncCount p w = G.degree w := by
  rw [← card_used_neighbors_eq_walkIncCount p ht w, SimpleGraph.degree, SimpleGraph.degree]
  have hpart : (G.deleteEdges p.edgeSet).neighborFinset w =
      (G.neighborFinset w).filter (fun y => s(w, y) ∉ p.edges) := by
    ext y
    simp [mem_neighborFinset, Walk.mem_edgeSet]
  rw [hpart]
  have hdisj : Disjoint ((G.neighborFinset w).filter (fun y => s(w, y) ∉ p.edges))
      ((G.neighborFinset w).filter (fun y => s(w, y) ∈ p.edges)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : (G.neighborFinset w).filter (fun y => s(w, y) ∉ p.edges) ∪
      (G.neighborFinset w).filter (fun y => s(w, y) ∈ p.edges) = G.neighborFinset w := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hm : s(w, y) ∈ p.edges <;> simp [hm]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Every trail in a finite graph has length at most `G.edgeFinset.card`. -/
private theorem trail_length_le_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) (ht : p.IsTrail) :
    p.length ≤ G.edgeFinset.card := by
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hlen : p.length = p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup ht.edges_nodup, Walk.length_edges]
  rw [hlen]
  exact Finset.card_le_card hsub

/-- In a finite graph where every vertex has even degree, any vertex with an incident edge
belongs to a non-nil closed trail. -/
private theorem exists_nonnil_closed_trail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (heven : ∀ w : V, Even (G.degree w)) {u v : V} (huv : G.Adj u v) :
    ∃ c : G.Walk u u, c.IsTrail ∧ ¬ c.Nil := by
  classical
  let S : Finset ℕ := (Finset.range (G.edgeFinset.card + 1)).filter
    (fun k => ∃ (x : V) (p : G.Walk u x), p.IsTrail ∧ p.length = k)
  have h1_mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hcard_pos : 0 < G.edgeFinset.card :=
      Finset.card_pos.mpr ⟨s(u, v), (mem_edgeFinset).mpr huv⟩
    refine ⟨by omega, v, Walk.cons huv Walk.nil, ?_, rfl⟩
    simp [Walk.isTrail_def]
  have hSne : S.Nonempty := ⟨1, h1_mem⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  have hm_ge1 : 1 ≤ m := Finset.le_max' S 1 h1_mem
  simp only [S, Finset.mem_filter, Finset.mem_range] at hm_mem
  obtain ⟨_, x, p, hp_trail, hp_len⟩ := hm_mem
  by_cases hxu : x = u
  · subst hxu
    refine ⟨p, hp_trail, ?_⟩
    intro hnil
    cases p with
    | nil => simp at hp_len; omega
    | cons _ _ => cases hnil
  · exfalso
    have hodd : Odd (walkIncCount p x) := odd_walkIncCount_open p (Ne.symm hxu)
    have hdeg_eq := degree_deleteEdges_trail p hp_trail x
    have hdeg_ev := heven x
    have hrem_pos : 0 < (G.deleteEdges p.edgeSet).degree x := by
      rcases hodd with ⟨a, ha⟩
      rcases hdeg_ev with ⟨b, hb⟩
      omega
    have hne_nb : ((G.deleteEdges p.edgeSet).neighborFinset x).Nonempty :=
      Finset.card_pos.mp hrem_pos
    obtain ⟨y, hy⟩ := hne_nb
    rw [mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hy
    have hxy : G.Adj x y := hy.1
    have hnot_mem : s(x, y) ∉ p.edges := by
      simpa [Walk.mem_edgeSet] using hy.2
    let p' : G.Walk u y := p.append (Walk.cons hxy Walk.nil)
    have hp'_trail : p'.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_append]
      simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_append, hp_trail.edges_nodup,
        List.nodup_singleton, true_and, List.mem_singleton]
      intro e he1 e' he2 heq
      subst he2 heq
      exact hnot_mem he1
    have hp'_len : p'.length = m + 1 := by
      simp [p', hp_len]
    have hle_m : m + 1 ≤ m := by
      apply Finset.le_max' S (m + 1)
      simp only [S, Finset.mem_filter, Finset.mem_range]
      have hbd := trail_length_le_card_edges p' hp'_trail
      exact ⟨by omega, y, p', hp'_trail, hp'_len⟩
    omega

/-- If every edge in `E` has both endpoints in `s`, a walk from `a ∈ s` to a vertex `b`
incident to an edge outside `E` lets us find such an edge incident to a vertex in `s`. -/
private theorem exists_boundary_edge_of_walk {V : Type*} {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (s : Set V) (E : Set (Sym2 V))
    (hs_edge : ∀ e ∈ E, ∀ x ∈ e, x ∈ s)
    (ha : a ∈ s) (hb_edge : ∃ y, G.Adj b y ∧ s(b, y) ∉ E) :
    ∃ z ∈ s, ∃ y, G.Adj z y ∧ s(z, y) ∉ E := by
  induction q with
  | nil => exact ⟨_, ha, hb_edge⟩
  | @cons u v w huv rest ih =>
    by_cases hv : v ∈ s
    · exact ih hv hb_edge
    · refine ⟨u, ha, v, huv, ?_⟩
      intro hmem
      exact hv (hs_edge _ hmem v (Sym2.mem_mk_right u v))

/-- Euler's theorem: every finite connected simple graph in which every vertex has even degree
is Eulerian (admits a closed walk visiting every edge exactly once). -/
theorem exists_isEulerian_of_even_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : ∀ v : V, Even (G.degree v)) :
    IsEulerianGraph G := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let S : Finset ℕ := (Finset.range (G.edgeFinset.card + 1)).filter
    (fun k => ∃ t : G.Walk v₀ v₀, t.IsTrail ∧ t.length = k)
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _, Walk.nil, Walk.IsTrail.nil, rfl⟩
  have hSne : S.Nonempty := ⟨0, h0_mem⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hm_mem
  obtain ⟨_, t, ht_trail, ht_len⟩ := hm_mem
  refine ⟨v₀, t, ?_⟩
  rw [Walk.isEulerian_iff]
  refine ⟨ht_trail, fun e he => ?_⟩
  by_contra hnot
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := he
    obtain ⟨q⟩ := hconn.preconnected v₀ x
    have hsupp_edge : ∀ e' ∈ t.edgeSet, ∀ u ∈ e', u ∈ t.support := by
      intro e' he' u hu
      exact Walk.mem_support_of_mem_edges (by simpa [Walk.mem_edgeSet] using he') hu
    obtain ⟨z, hz_supp, y', hzy', hzy'_not⟩ :=
      exists_boundary_edge_of_walk q { u | u ∈ t.support } t.edgeSet hsupp_edge
        (Walk.start_mem_support t) ⟨y, hxy, by simpa [Walk.mem_edgeSet] using hnot⟩
    let G' := G.deleteEdges t.edgeSet
    have hG'_even : ∀ w : V, Even (G'.degree w) := by
      intro w
      have hdeg := degree_deleteEdges_trail t ht_trail w
      have hw_ev := heven w
      have ht_ev := even_walkIncCount_closed t w
      rcases hw_ev with ⟨a, ha⟩
      rcases ht_ev with ⟨b, hb⟩
      change Even ((G.deleteEdges t.edgeSet).degree w)
      exact ⟨a - b, by omega⟩
    have hzy'_G' : G'.Adj z y' := SimpleGraph.deleteEdges_adj.mpr ⟨hzy', hzy'_not⟩
    obtain ⟨c, hc_trail, hc_nonnil⟩ := exists_nonnil_closed_trail hG'_even hzy'_G'
    let cG : G.Walk z z := c.transfer G (fun e' he' => by
      have hsub : e' ∈ G'.edgeSet := c.edges_subset_edgeSet he'
      rw [SimpleGraph.edgeSet_deleteEdges] at hsub
      exact hsub.1)
    have hcG_trail : cG.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_transfer]
      exact hc_trail.edges_nodup
    have hcG_disj : ∀ e' ∈ cG.edges, e' ∉ t.edges := by
      intro e' he'
      rw [Walk.edges_transfer] at he'
      have hdel : e' ∈ G'.edgeSet := c.edges_subset_edgeSet he'
      rw [SimpleGraph.edgeSet_deleteEdges] at hdel
      simpa [Walk.mem_edgeSet] using hdel.2
    let t₁ := t.takeUntil z hz_supp
    let t₂ := t.dropUntil z hz_supp
    have htspec : t₁.append t₂ = t := Walk.take_spec t hz_supp
    let t' : G.Walk v₀ v₀ := t₁.append (cG.append t₂)
    have ht'_trail : t'.IsTrail := by
      rw [Walk.isTrail_def]
      have ht_edges : t.edges = t₁.edges ++ t₂.edges := by
        rw [← Walk.edges_append, htspec]
      have ht_nd : (t₁.edges ++ t₂.edges).Nodup := ht_edges ▸ ht_trail.edges_nodup
      rw [List.nodup_append] at ht_nd
      simp only [t', Walk.edges_append, List.nodup_append, ht_nd.1, hcG_trail.edges_nodup,
        ht_nd.2.1, true_and]
      refine ⟨?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ heq
        subst heq
        exact hcG_disj e₁ he₁ (ht_edges ▸ List.mem_append_right _ he₂)
      · intro e₁ he₁ e₂ he₂ heq
        subst heq
        rcases List.mem_append.mp he₂ with hec | het2
        · exact hcG_disj e₁ hec (ht_edges ▸ List.mem_append_left _ he₁)
        · exact ht_nd.2.2 e₁ he₁ e₁ het2 rfl
    have hc_pos : 0 < c.length := by
      cases c with
      | nil => exact (hc_nonnil Walk.Nil.nil).elim
      | cons _ _ => simp
    have ht'_len : t'.length = m + c.length := by
      have h12 : t₁.length + t₂.length = t.length := by
        rw [← Walk.length_append, htspec]
      simp only [t', cG, Walk.length_append, Walk.length_transfer]
      omega
    have hle_m : m + c.length ≤ m := by
      apply Finset.le_max' S (m + c.length)
      simp only [S, Finset.mem_filter, Finset.mem_range]
      have hbd := trail_length_le_card_edges t' ht'_trail
      exact ⟨by omega, t', ht'_trail, ht'_len⟩
    omega

end LineGraphPerfectMatchings
