/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LineGraphPerfectMatchings

/-!
# Sanity Tests and Kernel-Bound Hypothesis-Satisfiability Witnesses (`LineGraphPerfectMatchings.Sanity`)

Affirmative and negative tests of the definitions, with planted mutants for `blockGraph 5`
and `ringH`. The tested definitions include
`IsEulerianGraph`, `IsP3Decomposition`, `HamCycleContains`, `HasPMHProperty`,
`blockGraph`, `familyGraph`, `ringH`, `ringB`, `ringQ`, `hubGraph`, `ringBlockGraph`,
`ringGraph`, and `IsHubForm`. Three affirmative tests show that `L(F_14)` has matchings
satisfying `IsPortBlockForm`, `IsCrossedForm`, and `IsMirrorForm`. Three negative tests show
that the empty subgraph of `L(F_14)` fails each of them.
The witness for `lem_run` uses a port-block matching on `L(F_14)`, and the witness for
`lem_middle` uses a crossed matching on the same graph.
This file also gives kernel-checked witnesses for the seven target statements in
`Challenge.lean` with outer hypotheses.

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace LineGraphPerfectMatchings.Sanity

open SimpleGraph

/-! ## Small test graphs (`C_4` and `K_3`) for calibrating `HasPMHProperty` and `lem_cut` -/

/-- The 4-cycle `C_4` on `Fin 4`: `0-1-2-3-0`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel c4Graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

def c4e01 : c4Graph.edgeSet := ⟨s(0, 1), by decide⟩
def c4e12 : c4Graph.edgeSet := ⟨s(1, 2), by decide⟩
def c4e23 : c4Graph.edgeSet := ⟨s(2, 3), by decide⟩
def c4e30 : c4Graph.edgeSet := ⟨s(3, 0), by decide⟩

/-- Positive calibration of `HamCycleContains` on `L(C_4) ≅ C_4`, also providing the explicit
Hamiltonian cycle of `L(C_4)` used by `c4_lineGraph_has_PMH` and `lem_cut_nonvacuous`. -/
theorem c4_lineGraph_hamCycle_contains_bot :
    HamCycleContains (⊥ : c4Graph.lineGraph.Subgraph) ∧
    ∃ p : c4Graph.lineGraph.Walk c4e01 c4e01,
      p.IsHamiltonianCycle ∧
      p.edgeSet = {s(c4e01, c4e12), s(c4e12, c4e23), s(c4e23, c4e30), s(c4e30, c4e01)} := by
  have c4_edgeSet_mem : ∀ e : c4Graph.edgeSet, e ∈ [c4e01, c4e12, c4e23, c4e30] := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [c4Graph] at he
    all_goals simp [c4e01, c4e12, c4e23, c4e30]
  have h1 : c4Graph.lineGraph.Adj c4e01 c4e12 :=
    ⟨by decide, ⟨1, by simp [c4e01], by simp [c4e12]⟩⟩
  have h2 : c4Graph.lineGraph.Adj c4e12 c4e23 :=
    ⟨by decide, ⟨2, by simp [c4e12], by simp [c4e23]⟩⟩
  have h3 : c4Graph.lineGraph.Adj c4e23 c4e30 :=
    ⟨by decide, ⟨3, by simp [c4e23], by simp [c4e30]⟩⟩
  have h4 : c4Graph.lineGraph.Adj c4e30 c4e01 :=
    ⟨by decide, ⟨0, by simp [c4e30], by simp [c4e01]⟩⟩
  have hchain : List.IsChain c4Graph.lineGraph.Adj
      (c4e01 :: ([c4e12, c4e23, c4e30] ++ [c4e01])) := by
    simp [h1, h2, h3, h4]
  have hnodup : ([c4e01, c4e12, c4e23, c4e30] : List c4Graph.edgeSet).Nodup := by decide
  let p := closedWalkOfList c4e01 [c4e12, c4e23, c4e30] hchain
  have hp : p.IsHamiltonianCycle :=
    closedWalkOfList_isHamiltonianCycle c4e01 [c4e12, c4e23, c4e30] (by decide) hchain
      hnodup c4_edgeSet_mem
  have hpe : p.edgeSet = {s(c4e01, c4e12), s(c4e12, c4e23), s(c4e23, c4e30), s(c4e30, c4e01)} := by
    ext e
    simp [p, Walk.mem_edgeSet, closedWalkOfList_edges, listEdges]
  exact ⟨⟨c4e01, p, hp, by simp⟩, p, hp, hpe⟩

/-- Positive calibration of `HasPMHProperty`: `L(C_4) ≅ C_4` has the PMH-property! -/
theorem c4_lineGraph_has_PMH : HasPMHProperty c4Graph.lineGraph := by
  have c4_edgeSet_mem : ∀ e : c4Graph.edgeSet, e ∈ [c4e01, c4e12, c4e23, c4e30] := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [c4Graph] at he
    all_goals simp [c4e01, c4e12, c4e23, c4e30]
  obtain ⟨_, p, hp, hpe⟩ := c4_lineGraph_hamCycle_contains_bot
  have hM0_exists : ∃ M : c4Graph.lineGraph.Subgraph, M.IsPerfectMatching := by
    let f : c4Graph.edgeSet → c4Graph.edgeSet := fun e =>
      if e = c4e01 then c4e12 else if e = c4e12 then c4e01
      else if e = c4e23 then c4e30 else c4e23
    have hf_inv : ∀ e, f (f e) = e := by
      intro e
      have hm := c4_edgeSet_mem e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    have hf_adj : ∀ e, c4Graph.lineGraph.Adj e (f e) := by
      have hf1 : f c4e01 = c4e12 := by decide
      have hf2 : f c4e12 = c4e01 := by decide
      have hf3 : f c4e23 = c4e30 := by decide
      have hf4 : f c4e30 = c4e23 := by decide
      intro e
      have hm := c4_edgeSet_mem e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [hf1]; exact ⟨by decide, ⟨1, by simp [c4e01], by simp [c4e12]⟩⟩
      · rw [hf2]; exact ⟨by decide, ⟨1, by simp [c4e12], by simp [c4e01]⟩⟩
      · rw [hf3]; exact ⟨by decide, ⟨3, by simp [c4e23], by simp [c4e30]⟩⟩
      · rw [hf4]; exact ⟨by decide, ⟨3, by simp [c4e30], by simp [c4e23]⟩⟩
    exact ⟨matchingOfInvolution f hf_inv hf_adj,
      matchingOfInvolution_isPerfectMatching f hf_inv hf_adj⟩
  refine ⟨hM0_exists, fun M hM => ⟨c4e01, p, hp, ?_⟩⟩
  intro e he
  induction e using Sym2.ind with | _ a b =>
  rw [Subgraph.mem_edgeSet] at he
  have hadj := M.adj_sub he
  have ha := c4_edgeSet_mem a
  have hb := c4_edgeSet_mem b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rw [hpe]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hadj.1 rfl).elim
    | decide
    | (exfalso; obtain ⟨v, hv1, hv2⟩ := hadj.2; fin_cases v <;> simp [c4e01, c4e12, c4e23, c4e30] at hv1 hv2)

/-- Negative calibration of `HasPMHProperty`: `L(K_3)` has 3 vertices (odd), hence no perfect
matching, so `HasPMHProperty` is NOT vacuously true for `L(K_3)`. -/
theorem k3_lineGraph_not_PMH : ¬ HasPMHProperty (⊤ : SimpleGraph (Fin 3)).lineGraph := by
  rintro ⟨⟨M, hM⟩, _⟩
  classical
  have hcard3 : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by decide
  have hMu := Subgraph.isPerfectMatching_iff.mp hM
  -- Any perfect matching pairs vertices into disjoint pairs, so vertex count is even; 3 is odd.
  let f : (⊤ : SimpleGraph (Fin 3)).edgeSet → (⊤ : SimpleGraph (Fin 3)).edgeSet := fun e =>
    Classical.choose (hMu e)
  have hf_adj : ∀ e, M.Adj e (f e) := fun e => (Classical.choose_spec (hMu e)).1
  have hf_ne : ∀ e, f e ≠ e := fun e he => (M.adj_sub (hf_adj e)).1 he.symm
  have hf_inv : ∀ e, f (f e) = e := fun e =>
    ((Classical.choose_spec (hMu (f e))).2 e (M.adj_symm (hf_adj e))).symm
  -- Enumerate the 3 edges of `K_3` directly and contradict fixed-point-free involution!
  let e0 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let e1 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
  let e2 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  have hmem : ∀ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, e = e0 ∨ e = e1 ∨ e = e2 := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp at he
    all_goals simp [e0, e1, e2]
  rcases hmem (f e0) with h0 | h0 | h0
  · exact hf_ne e0 h0
  · have h1 : f e1 = e0 := by rw [← h0, hf_inv]
    rcases hmem (f e2) with h2 | h2 | h2
    · have := congrArg f h2; rw [hf_inv, h0] at this; exact (by decide : e2 ≠ e1) this
    · have := congrArg f h2; rw [hf_inv, h1] at this; exact (by decide : e2 ≠ e0) this
    · exact hf_ne e2 h2
  · have h1 : f e2 = e0 := by rw [← h0, hf_inv]
    rcases hmem (f e1) with h2 | h2 | h2
    · have := congrArg f h2; rw [hf_inv, h0] at this; exact (by decide : e1 ≠ e2) this
    · exact hf_ne e1 h2
    · have := congrArg f h2; rw [hf_inv, h1] at this; exact (by decide : e1 ≠ e0) this

/-! ## Affirmative, negative, and planted-mutant tests for custom `Defs` -/

/-- Affirmative test: `B_4 = K_4` includes edge `{0, 1}` and `{2, 3}`, whereas `B_5` deletes both. -/
theorem blockGraph_four_vs_five :
    (blockGraph 4).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    (blockGraph 4).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ ∧
    ¬ (blockGraph 5).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    ¬ (blockGraph 5).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ ∧
    (blockGraph 5).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  decide

/-- Planted mutant for `blockGraph 5`: omits deleting `{2, 3}` and disagrees with `blockGraph 5`. -/
abbrev blockGraphMutant5Adj (i j : Fin 5) : Prop :=
  i ≠ j ∧
  ((j.val + 5 - i.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 2 ∨
   (i.val + 5 - j.val) % 5 = 1 ∨ (i.val + 5 - j.val) % 5 = 2) ∧
  ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))

theorem mutant_blockGraph5_rejected :
    ¬ (blockGraph 5).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ ∧
    blockGraphMutant5Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  decide

/-- Affirmative and negative tests for `familyGraph 4 4` (`F_14`): order 14, port & middle edges. -/
theorem familyGraph_f14_checks :
    Fintype.card (FVert 4 4) = 14 ∧
    (familyGraph 4 4).Adj .portL0 (.left ⟨0, by decide⟩) ∧
    ¬ (familyGraph 4 4).Adj .portL0 (.left ⟨2, by decide⟩) ∧
    (familyGraph 4 4).Adj .mid0 .portR1 ∧
    ¬ (familyGraph 4 4).Adj .mid0 .mid1 := by
  refine ⟨by rw [card_FVert], by decide, by decide, by decide, by decide⟩

/-- Affirmative and negative tests for `ringH`, `ringB`, `ringQ`, `hubGraph`, `ringBlockGraph`
at `r = 5` (`r % 4 = 1`) and `r = 7` (`r % 4 = 3`). -/
theorem ring_params_checks :
    ringH 5 = 4 ∧ ringB 5 = 6 ∧ ringQ 5 = 1 ∧
    ringH 7 = 8 ∧ ringB 7 = 10 ∧ ringQ 7 = 2 ∧
    (hubGraph 5).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    ¬ (hubGraph 7).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    (hubGraph 7).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    ¬ (ringBlockGraph 7).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    (ringBlockGraph 7).Adj ⟨0, by decide⟩ ⟨3, by decide⟩ := by
  decide

/-- Planted mutant for `ringH`: omits the `r % 4 = 3` branch and disagrees at `r = 7`. -/
def ringHMutant (r : ℕ) : ℕ := r - 1

theorem mutant_ringH_rejected : ringH 7 = 8 ∧ ringHMutant 7 ≠ 8 := by decide

/-! ## Witnesses for the seven target statements in `Challenge.lean` with outer hypotheses -/

/-- Hypothesis-satisfiability witness for `lem_p3`: `K_4` is connected and has 6 (even) edges. -/
theorem lem_p3_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (_ : G.Connected) (_ : Even G.edgeFinset.card), True := by
  refine ⟨Fin 4, inferInstance, inferInstance, blockGraph 4, inferInstance, ?_, ?_, trivial⟩
  · have : Nonempty (Fin 4) := ⟨0⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact (show (blockGraph 4).Adj u v by fin_cases u <;> fin_cases v <;> simp_all [blockGraph, blockAdj]).reachable
  · exact ⟨3, by decide⟩

/-- Hypothesis-satisfiability witness for `lem_paths`: `k = 4`. -/
theorem lem_paths_nonvacuous : ∃ (k : ℕ) (_ : 4 ≤ k), True :=
  ⟨4, Nat.le_refl 4, trivial⟩

/-- Hypothesis-satisfiability witness for `lem_run`: explicit port-block matching on `F_14` that is neither
crossed nor mirror (pairing middle edges `(46,47), (56,57), (68,69), (78,79)`), hence extends
to a real Hamiltonian cycle `p` of `L(F_14)` containing `M` by `prop_f14count`! -/
theorem lem_run_nonvacuous :
    ∃ (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
      (M : (familyGraph kL kR).lineGraph.Subgraph)
      (_ : IsPortBlockForm kL kR hkL hkR M)
      (v : (familyGraph kL kR).edgeSet) (p : (familyGraph kL kR).lineGraph.Walk v v)
      (_ : p.IsHamiltonianCycle) (_ : M.edgeSet ⊆ p.edgeSet), True := by
  -- Build a concrete port-block matching `M` on `F_14` using `lem_p3` on `K_4` + non-crossed middle pairs
  obtain ⟨M0, hM0_cr⟩ := (thm_Fn 4 4 (Nat.le_refl 4) (Nat.le_refl 4)).2.2.2.2.2.2.1
  -- Swap the 4 middle pairs of `M0` to `(46,47), (56,57), (68,69), (78,79)`, keeping left/right/port pairs!
  let m46 := midEdge46 4 4; let m47 := midEdge47 4 4
  let m56 := midEdge56 4 4; let m57 := midEdge57 4 4
  let m68 := midEdge68 4 4; let m69 := midEdge69 4 4
  let m78 := midEdge78 4 4; let m79 := midEdge79 4 4
  have hM0_u := Subgraph.isPerfectMatching_iff.mp hM0_cr.1
  let f : (familyGraph 4 4).edgeSet → (familyGraph 4 4).edgeSet := fun e =>
    if e = m46 then m47 else if e = m47 then m46
    else if e = m56 then m57 else if e = m57 then m56
    else if e = m68 then m69 else if e = m69 then m68
    else if e = m78 then m79 else if e = m79 then m78
    else Classical.choose (hM0_u e)
  have hmid_ne : ∀ e, e ∉ middleEdgesSet 4 4 → Classical.choose (hM0_u e) ∉ middleEdgesSet 4 4 := by
    intro e hne hmem
    have hadj : M0.Adj (Classical.choose (hM0_u e)) e := M0.adj_symm (Classical.choose_spec (hM0_u e)).1
    have huniq := fun a b c (h1 : M0.Adj a b) (h2 : M0.Adj a c) =>
      ((Classical.choose_spec (hM0_u a)).2 b h1).trans ((Classical.choose_spec (hM0_u a)).2 c h2).symm
    simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] at hadj
    · exact hne (by rw [huniq _ _ _ hadj hM0_cr.2.2.2.2.2.1]; simp [middleEdgesSet])
    · exact hne (by rw [huniq _ _ _ hadj hM0_cr.2.2.2.2.2.2.2.1]; simp [middleEdgesSet])
    · exact hne (by rw [huniq _ _ _ hadj hM0_cr.2.2.2.2.2.2.1]; simp [middleEdgesSet])
    · exact hne (by rw [huniq _ _ _ hadj hM0_cr.2.2.2.2.2.2.2.2.1]; simp [middleEdgesSet])
    · exact hne (by rw [huniq _ _ _ hadj (M0.adj_symm hM0_cr.2.2.2.2.2.2.1)]; simp [middleEdgesSet])
    · exact hne (by rw [huniq _ _ _ hadj (M0.adj_symm hM0_cr.2.2.2.2.2.1)]; simp [middleEdgesSet])
    · exact hne (by rw [huniq _ _ _ hadj (M0.adj_symm hM0_cr.2.2.2.2.2.2.2.1)]; simp [middleEdgesSet])
    · exact hne (by rw [huniq _ _ _ hadj (M0.adj_symm hM0_cr.2.2.2.2.2.2.2.2.1)]; simp [middleEdgesSet])
  have hfm46 : f m46 = m47 := by simp only [f, ↓reduceIte]
  have hfm47 : f m47 = m46 := by simp only [f, show m47 ≠ m46 by decide, ↓reduceIte]
  have hfm56 : f m56 = m57 := by simp only [f, show m56 ≠ m46 by decide, show m56 ≠ m47 by decide, ↓reduceIte]
  have hfm57 : f m57 = m56 := by simp only [f, show m57 ≠ m46 by decide, show m57 ≠ m47 by decide, show m57 ≠ m56 by decide, ↓reduceIte]
  have hfm68 : f m68 = m69 := by simp only [f, show m68 ≠ m46 by decide, show m68 ≠ m47 by decide, show m68 ≠ m56 by decide, show m68 ≠ m57 by decide, ↓reduceIte]
  have hfm69 : f m69 = m68 := by simp only [f, show m69 ≠ m46 by decide, show m69 ≠ m47 by decide, show m69 ≠ m56 by decide, show m69 ≠ m57 by decide, show m69 ≠ m68 by decide, ↓reduceIte]
  have hfm78 : f m78 = m79 := by simp only [f, show m78 ≠ m46 by decide, show m78 ≠ m47 by decide, show m78 ≠ m56 by decide, show m78 ≠ m57 by decide, show m78 ≠ m68 by decide, show m78 ≠ m69 by decide, ↓reduceIte]
  have hfm79 : f m79 = m78 := by simp only [f, show m79 ≠ m46 by decide, show m79 ≠ m47 by decide, show m79 ≠ m56 by decide, show m79 ≠ m57 by decide, show m79 ≠ m68 by decide, show m79 ≠ m69 by decide, show m79 ≠ m78 by decide, ↓reduceIte]
  have hf_inv : ∀ e, f (f e) = e := by
    intro e
    by_cases h1 : e = m46; · subst h1; rw [hfm46, hfm47]
    by_cases h2 : e = m47; · subst h2; rw [hfm47, hfm46]
    by_cases h3 : e = m56; · subst h3; rw [hfm56, hfm57]
    by_cases h4 : e = m57; · subst h4; rw [hfm57, hfm56]
    by_cases h5 : e = m68; · subst h5; rw [hfm68, hfm69]
    by_cases h6 : e = m69; · subst h6; rw [hfm69, hfm68]
    by_cases h7 : e = m78; · subst h7; rw [hfm78, hfm79]
    by_cases h8 : e = m79; · subst h8; rw [hfm79, hfm78]
    have hnot : e ∉ middleEdgesSet 4 4 := by
      simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hfe : f e = Classical.choose (hM0_u e) := by simp [f, h1, h2, h3, h4, h5, h6, h7, h8]
    have hnot2 := hmid_ne e hnot
    simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot2
    rw [hfe]
    dsimp only [f, m46, m47, m56, m57, m68, m69, m78, m79]
    simp only [hnot2.1, hnot2.2.1, hnot2.2.2.1, hnot2.2.2.2.1, hnot2.2.2.2.2.1,
      hnot2.2.2.2.2.2.1, hnot2.2.2.2.2.2.2.1, hnot2.2.2.2.2.2.2.2, ↓reduceIte]
    exact ((Classical.choose_spec (hM0_u (Classical.choose (hM0_u e)))).2 e
      (M0.adj_symm (Classical.choose_spec (hM0_u e)).1)).symm
  have hf_adj : ∀ e, (familyGraph 4 4).lineGraph.Adj e (f e) := by
    intro e
    by_cases h1 : e = m46; · subst h1; simp only [f, ↓reduceIte]; exact ⟨by decide, ⟨.portL0, by simp [m46, midEdge46], by simp [m47, midEdge47]⟩⟩
    by_cases h2 : e = m47; · subst h2; simp only [f, h1, ↓reduceIte]; exact ⟨by decide, ⟨.portL0, by simp [m47, midEdge47], by simp [m46, midEdge46]⟩⟩
    by_cases h3 : e = m56; · subst h3; simp only [f, h1, h2, ↓reduceIte]; exact ⟨by decide, ⟨.portL1, by simp [m56, midEdge56], by simp [m57, midEdge57]⟩⟩
    by_cases h4 : e = m57; · subst h4; simp only [f, h1, h2, h3, ↓reduceIte]; exact ⟨by decide, ⟨.portL1, by simp [m57, midEdge57], by simp [m56, midEdge56]⟩⟩
    by_cases h5 : e = m68; · subst h5; simp only [f, h1, h2, h3, h4, ↓reduceIte]; exact ⟨by decide, ⟨.mid0, by simp [m68, midEdge68], by simp [m69, midEdge69]⟩⟩
    by_cases h6 : e = m69; · subst h6; simp only [f, h1, h2, h3, h4, h5, ↓reduceIte]; exact ⟨by decide, ⟨.mid0, by simp [m69, midEdge69], by simp [m68, midEdge68]⟩⟩
    by_cases h7 : e = m78; · subst h7; simp only [f, h1, h2, h3, h4, h5, h6, ↓reduceIte]; exact ⟨by decide, ⟨.mid1, by simp [m78, midEdge78], by simp [m79, midEdge79]⟩⟩
    by_cases h8 : e = m79; · subst h8; simp only [f, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]; exact ⟨by decide, ⟨.mid1, by simp [m79, midEdge79], by simp [m78, midEdge78]⟩⟩
    simp only [f, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
    exact M0.adj_sub (Classical.choose_spec (hM0_u e)).1
  let M := matchingOfInvolution f hf_inv hf_adj
  have hM_pm : M.IsPerfectMatching := matchingOfInvolution_isPerfectMatching f hf_inv hf_adj
  have hM_pb : IsPortBlockForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M := by
    have hch : ∀ a b, M0.Adj a b → Classical.choose (hM0_u a) = b := fun a b h =>
      ((Classical.choose_spec (hM0_u a)).2 b h).symm
    have hf_of_not : ∀ e, e ∉ middleEdgesSet 4 4 → f e = Classical.choose (hM0_u e) := by
      intro e hne
      simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      dsimp only [f, m46, m47, m56, m57, m68, m69, m78, m79]
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, ↓reduceIte]
    refine ⟨hM_pm, ?_, ?_, ?_, ?_, ?_⟩
    · show leftPortEdge1 4 4 (Nat.le_refl 4) = f (leftPortEdge0 4 4 (Nat.le_refl 4))
      rw [hf_of_not _ (by simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide)]
      exact (hch _ _ hM0_cr.2.1).symm
    · show leftPortEdge3 4 4 (Nat.le_refl 4) = f (leftPortEdge2 4 4 (Nat.le_refl 4))
      rw [hf_of_not _ (by simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide)]
      exact (hch _ _ hM0_cr.2.2.1).symm
    · show rightPortEdge1 4 4 (Nat.le_refl 4) = f (rightPortEdge0 4 4 (Nat.le_refl 4))
      rw [hf_of_not _ (by simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide)]
      exact (hch _ _ hM0_cr.2.2.2.1).symm
    · show rightPortEdge3 4 4 (Nat.le_refl 4) = f (rightPortEdge2 4 4 (Nat.le_refl 4))
      rw [hf_of_not _ (by simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide)]
      exact (hch _ _ hM0_cr.2.2.2.2.1).symm
    · intro e₁ e₂ h12
      change e₂ = f e₁ at h12
      subst h12
      have hmid_not_L : ∀ m ∈ middleEdgesSet 4 4, m ∉ leftBlockEdges 4 4 := by
        intro m hm hL
        simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, h⟩ := hL .portL0 (by simp [midEdge46]); cases h
        · obtain ⟨_, h⟩ := hL .portL0 (by simp [midEdge47]); cases h
        · obtain ⟨_, h⟩ := hL .portL1 (by simp [midEdge56]); cases h
        · obtain ⟨_, h⟩ := hL .portL1 (by simp [midEdge57]); cases h
        · obtain ⟨_, h⟩ := hL .mid0 (by simp [midEdge68]); cases h
        · obtain ⟨_, h⟩ := hL .mid0 (by simp [midEdge69]); cases h
        · obtain ⟨_, h⟩ := hL .mid1 (by simp [midEdge78]); cases h
        · obtain ⟨_, h⟩ := hL .mid1 (by simp [midEdge79]); cases h
      have hmid_not_R : ∀ m ∈ middleEdgesSet 4 4, m ∉ rightBlockEdges 4 4 := by
        intro m hm hR
        simp only [middleEdgesSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, h⟩ := hR .portL0 (by simp [midEdge46]); cases h
        · obtain ⟨_, h⟩ := hR .portL0 (by simp [midEdge47]); cases h
        · obtain ⟨_, h⟩ := hR .portL1 (by simp [midEdge56]); cases h
        · obtain ⟨_, h⟩ := hR .portL1 (by simp [midEdge57]); cases h
        · obtain ⟨_, h⟩ := hR .mid0 (by simp [midEdge68]); cases h
        · obtain ⟨_, h⟩ := hR .mid0 (by simp [midEdge69]); cases h
        · obtain ⟨_, h⟩ := hR .mid1 (by simp [midEdge78]); cases h
        · obtain ⟨_, h⟩ := hR .mid1 (by simp [midEdge79]); cases h
      have hboth : ∀ a b, a ∈ middleEdgesSet 4 4 → b ∈ middleEdgesSet 4 4 →
          (a ∈ leftBlockEdges 4 4 ↔ b ∈ leftBlockEdges 4 4) ∧
          (a ∈ rightBlockEdges 4 4 ↔ b ∈ rightBlockEdges 4 4) :=
        fun a b ha hb => ⟨iff_of_false (hmid_not_L a ha) (hmid_not_L b hb),
          iff_of_false (hmid_not_R a ha) (hmid_not_R b hb)⟩
      by_cases h1 : e₁ = m46; · subst h1; rw [hfm46]; exact hboth _ _ (by simp [m46, middleEdgesSet]) (by simp [m47, middleEdgesSet])
      by_cases h2 : e₁ = m47; · subst h2; rw [hfm47]; exact hboth _ _ (by simp [m47, middleEdgesSet]) (by simp [m46, middleEdgesSet])
      by_cases h3 : e₁ = m56; · subst h3; rw [hfm56]; exact hboth _ _ (by simp [m56, middleEdgesSet]) (by simp [m57, middleEdgesSet])
      by_cases h4 : e₁ = m57; · subst h4; rw [hfm57]; exact hboth _ _ (by simp [m57, middleEdgesSet]) (by simp [m56, middleEdgesSet])
      by_cases h5 : e₁ = m68; · subst h5; rw [hfm68]; exact hboth _ _ (by simp [m68, middleEdgesSet]) (by simp [m69, middleEdgesSet])
      by_cases h6 : e₁ = m69; · subst h6; rw [hfm69]; exact hboth _ _ (by simp [m69, middleEdgesSet]) (by simp [m68, middleEdgesSet])
      by_cases h7 : e₁ = m78; · subst h7; rw [hfm78]; exact hboth _ _ (by simp [m78, middleEdgesSet]) (by simp [m79, middleEdgesSet])
      by_cases h8 : e₁ = m79; · subst h8; rw [hfm79]; exact hboth _ _ (by simp [m79, middleEdgesSet]) (by simp [m78, middleEdgesSet])
      simp only [f, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
      exact hM0_cr.2.2.2.2.2.2.2.2.2 e₁ _ (Classical.choose_spec (hM0_u e₁)).1
  have hnot_cr : ¬ IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M := by
    intro hcr
    have h1 : m69 = f m46 := hcr.2.2.2.2.2.1
    have hne : m47 ≠ m69 := by decide
    exact hne (hfm46.symm.trans h1.symm)
  have hnot_mr : ¬ IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M := by
    intro hmr
    have h1 : m68 = f m46 := hmr.2.2.2.2.2.1
    have hne : m47 ≠ m68 := by decide
    exact hne (hfm46.symm.trans h1.symm)
  have hext : HamCycleContains M := by
    by_contra hno
    exact (prop_f14count.2.2.2.2 M hM_pm).mp hno |>.elim hnot_cr hnot_mr
  obtain ⟨v, p, hp, hMsub⟩ := hext
  exact ⟨4, 4, Nat.le_refl 4, Nat.le_refl 4, M, hM_pb, v, p, hp, hMsub, trivial⟩

/-- Hypothesis-satisfiability witness for `lem_middle`: `F_14` with a crossed-form matching. -/
theorem lem_middle_nonvacuous :
    ∃ (kL kR : ℕ) (hkL : 4 ≤ kL) (hkR : 4 ≤ kR)
      (M : (familyGraph kL kR).lineGraph.Subgraph)
      (_ : IsCrossedForm kL kR hkL hkR M ∨ IsMirrorForm kL kR hkL hkR M), True := by
  obtain ⟨M, hM⟩ := (thm_Fn 4 4 (Nat.le_refl 4) (Nat.le_refl 4)).2.2.2.2.2.2.1
  exact ⟨4, 4, Nat.le_refl 4, Nat.le_refl 4, M, Or.inl hM, trivial⟩

/-- Hypothesis-satisfiability witness for `thm_Fn`: `k_L = 4, k_R = 4`. -/
theorem thm_Fn_nonvacuous : ∃ (kL kR : ℕ) (_ : 4 ≤ kL) (_ : 4 ≤ kR), True :=
  ⟨4, 4, Nat.le_refl 4, Nat.le_refl 4, trivial⟩

/-- Hypothesis-satisfiability witness for `lem_cut`: `C_4` split across `{s(1,2), s(3,0)}` into `{0,1}` and `{2,3}`. -/
theorem lem_cut_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (e f : G.edgeSet) (_ : e ≠ f) (X Y : Set V)
      (_ : Disjoint X Y) (_ : X ∪ Y = Set.univ) (_ : X.Nonempty) (_ : Y.Nonempty)
      (_ : ∀ u v : V,
        (G.deleteEdges {(e : Sym2 V), (f : Sym2 V)}).Reachable u v ↔
          (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y))
      (_ : ∃ u ∈ X, ∃ v ∈ X, G.Adj u v)
      (_ : ∃ u ∈ Y, ∃ v ∈ Y, G.Adj u v)
      (v : G.edgeSet) (p : G.lineGraph.Walk v v) (_ : p.IsHamiltonianCycle), True := by
  obtain ⟨_, p, hp, _⟩ := c4_lineGraph_hamCycle_contains_bot
  let X : Set (Fin 4) := {0, 1}
  let Y : Set (Fin 4) := {2, 3}
  have hcomp : ∀ u v : Fin 4,
      (c4Graph.deleteEdges {(c4e12 : Sym2 (Fin 4)), (c4e30 : Sym2 (Fin 4))}).Reachable u v ↔
        (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y) := by
    let G' := c4Graph.deleteEdges {(c4e12 : Sym2 (Fin 4)), (c4e30 : Sym2 (Fin 4))}
    have h01 : G'.Adj 0 1 := SimpleGraph.deleteEdges_adj.mpr ⟨by decide, by simp [c4e12, c4e30]⟩
    have h23 : G'.Adj 2 3 := SimpleGraph.deleteEdges_adj.mpr ⟨by decide, by simp [c4e12, c4e30]⟩
    have hno : ∀ a b : Fin 4, G'.Adj a b → (a ∈ X ↔ b ∈ X) := by
      intro a b h
      rw [SimpleGraph.deleteEdges_adj] at h
      obtain ⟨hab, hnd⟩ := h
      fin_cases a <;> fin_cases b <;> simp [c4Graph] at hab
      all_goals try (exfalso; apply hnd; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
      all_goals simp [X]
    intro u v
    constructor
    · rintro ⟨w⟩
      have hpres : ∀ {a b : Fin 4}, G'.Walk a b → (a ∈ X ↔ b ∈ X) := by
        intro a b w'; induction w' with
        | nil => exact Iff.rfl
        | cons h _ ih => exact (hno _ _ h).trans ih
      have hiff := hpres w
      fin_cases u <;> fin_cases v <;> simp [X, Y] at hiff ⊢
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · fin_cases u <;> fin_cases v <;> simp [X] at hu hv
        · exact Reachable.refl 0
        · exact h01.reachable
        · exact h01.reachable.symm
        · exact Reachable.refl 1
      · fin_cases u <;> fin_cases v <;> simp [Y] at hu hv
        · exact Reachable.refl 2
        · exact h23.reachable
        · exact h23.reachable.symm
        · exact Reachable.refl 3
  refine ⟨Fin 4, inferInstance, inferInstance, c4Graph, inferInstance,
    c4e12, c4e30, by decide, X, Y, ?_, ?_, ⟨0, by simp [X]⟩, ⟨2, by simp [Y]⟩,
    hcomp, ⟨0, by simp [X], 1, by simp [X], by decide⟩,
    ⟨2, by simp [Y], 3, by simp [Y], by decide⟩, c4e01, p, hp, trivial⟩
  · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp [X, Y] at hx hy
  · ext x; fin_cases x <;> simp [X, Y]

/-- Hypothesis-satisfiability witness for `thm_ring`: `r = 5`. -/
theorem thm_ring_nonvacuous : ∃ (r : ℕ) (_ : 5 ≤ r) (_ : r % 4 ≠ 0), True :=
  ⟨5, Nat.le_refl 5, by decide, trivial⟩

/-! ## Additional affirmative and negative tests of the definitions in `Defs.lean` -/

theorem isP3Decomp_c4_aff : ∃ M, IsP3Decomposition c4Graph M :=
  c4_lineGraph_has_PMH.1

theorem isP3Decomp_bot_neg : ¬ IsP3Decomposition c4Graph (⊥ : c4Graph.lineGraph.Subgraph) := by
  intro h
  obtain ⟨w, hw, _⟩ := (Subgraph.isPerfectMatching_iff.mp h) c4e01
  exact hw

theorem not_all_crossed_hamCycleContains :
    ¬ ∀ M : (familyGraph 4 4).lineGraph.Subgraph,
      IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M → HamCycleContains M := by
  intro h
  obtain ⟨M, hM⟩ := (thm_Fn 4 4 (Nat.le_refl 4) (Nat.le_refl 4)).2.2.2.2.2.2.1
  exact lem_middle 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M (Or.inl hM) (h M hM)

theorem isCrossedForm_f14_aff :
    ∃ M, IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M :=
  (thm_Fn 4 4 (Nat.le_refl 4) (Nat.le_refl 4)).2.2.2.2.2.2.1

theorem isMirrorForm_f14_aff :
    ∃ M, IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M :=
  (thm_Fn 4 4 (Nat.le_refl 4) (Nat.le_refl 4)).2.2.2.2.2.2.2.1

theorem isPortBlockForm_f14_aff :
    ∃ M, IsPortBlockForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) M := by
  obtain ⟨M, h⟩ := isCrossedForm_f14_aff
  exact ⟨M, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem bot_not_portBlockForm :
    ¬ IsPortBlockForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) (⊥ : (familyGraph 4 4).lineGraph.Subgraph) :=
  fun h => h.2.1

theorem bot_not_crossedForm :
    ¬ IsCrossedForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) (⊥ : (familyGraph 4 4).lineGraph.Subgraph) :=
  fun h => h.2.1

theorem bot_not_mirrorForm :
    ¬ IsMirrorForm 4 4 (Nat.le_refl 4) (Nat.le_refl 4) (⊥ : (familyGraph 4 4).lineGraph.Subgraph) :=
  fun h => h.2.1

theorem isEulerian_f14_aff : IsEulerianGraph (familyGraph 4 4) :=
  (thm_Fn 4 4 (Nat.le_refl 4) (Nat.le_refl 4)).2.2.2.2.1

theorem isEulerian_k2_neg : ¬ IsEulerianGraph (⊤ : SimpleGraph (Fin 2)) := by
  rintro ⟨v, w, hw⟩
  have hpar : ∀ {a b : Fin 2} (p : (⊤ : SimpleGraph (Fin 2)).Walk a b),
      p.length % 2 = if a = b then 0 else 1 := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have hne : x ≠ y := hxy
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all <;> omega
  have hev : w.length % 2 = 0 := by simpa using hpar w
  have hcount : List.count s((0 : Fin 2), 1) w.edges = 1 := hw s(0, 1) (by decide)
  have huniq : ∀ e ∈ w.edges, e = s((0 : Fin 2), 1) := by
    intro e he
    have hadj : e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet := Walk.edges_subset_edgeSet w he
    induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  have hlen1 : w.edges.length = 1 := by
    have hcl := List.count_eq_length.mpr (fun e he => (huniq e he).symm)
    omega
  rw [Walk.length_edges] at hlen1
  omega

theorem blockGraph5_not_adj_01 : ¬ (blockGraph 5).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
theorem blockAdj_4_aff : blockAdj 4 ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
theorem blockAdj_5_neg : ¬ blockAdj 5 ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

theorem familyGraph_not_adj_neg : ¬ (familyGraph 4 4).Adj FVert.mid0 FVert.mid1 := by decide
theorem familyAdj_aff : familyAdj 4 4 FVert.mid0 FVert.portR1 := trivial
theorem familyAdj_neg : ¬ familyAdj 4 4 FVert.mid0 FVert.mid1 := id

theorem fvert_ctorIdx_aff : FVert.ctorIdx (FVert.mid0 (kL := 4) (kR := 4)) = 3 := rfl
theorem fvert_ctorIdx_neg : FVert.ctorIdx (FVert.mid0 (kL := 4) (kR := 4)) ≠ 4 := by decide

theorem fvert_equivSum_aff : FVert.equivSum 4 4 FVert.portL0 = Sum.inr (Sum.inl 0) := rfl
theorem fvert_equivSum_neg : FVert.equivSum 4 4 FVert.portL0 ≠ Sum.inr (Sum.inl 1) := by decide

theorem fvert_decEq_aff :
    (instDecidableEqFVert.decEq (FVert.mid0 (kL := 4) (kR := 4)) FVert.mid0).decide = true := rfl
theorem fvert_decEq_neg :
    (instDecidableEqFVert.decEq (FVert.mid0 (kL := 4) (kR := 4)) FVert.mid1).decide ≠ true := by decide

theorem leftPortEdges_mem_leftSide_aff :
    leftPortEdge0 4 4 (Nat.le_refl 4) ∈ leftSideEdges 4 4 ∧
    leftPortEdge1 4 4 (Nat.le_refl 4) ∈ leftSideEdges 4 4 ∧
    leftPortEdge2 4 4 (Nat.le_refl 4) ∈ leftSideEdges 4 4 ∧
    leftPortEdge3 4 4 (Nat.le_refl 4) ∈ leftSideEdges 4 4 :=
  ⟨⟨⟨0, by decide⟩, by simp [leftPortEdge0]⟩,
   ⟨⟨1, by decide⟩, by simp [leftPortEdge1]⟩,
   ⟨⟨2, by decide⟩, by simp [leftPortEdge2]⟩,
   ⟨⟨3, by decide⟩, by simp [leftPortEdge3]⟩⟩

theorem rightPortEdges_mem_rightSide_aff :
    rightPortEdge0 4 4 (Nat.le_refl 4) ∈ rightSideEdges 4 4 ∧
    rightPortEdge1 4 4 (Nat.le_refl 4) ∈ rightSideEdges 4 4 ∧
    rightPortEdge2 4 4 (Nat.le_refl 4) ∈ rightSideEdges 4 4 ∧
    rightPortEdge3 4 4 (Nat.le_refl 4) ∈ rightSideEdges 4 4 :=
  ⟨⟨⟨0, by decide⟩, by simp [rightPortEdge0]⟩,
   ⟨⟨1, by decide⟩, by simp [rightPortEdge1]⟩,
   ⟨⟨2, by decide⟩, by simp [rightPortEdge2]⟩,
   ⟨⟨3, by decide⟩, by simp [rightPortEdge3]⟩⟩

theorem midEdges_mem_middleSet_aff :
    midEdge46 4 4 ∈ middleEdgesSet 4 4 ∧ midEdge47 4 4 ∈ middleEdgesSet 4 4 ∧
    midEdge56 4 4 ∈ middleEdgesSet 4 4 ∧ midEdge57 4 4 ∈ middleEdgesSet 4 4 ∧
    midEdge68 4 4 ∈ middleEdgesSet 4 4 ∧ midEdge69 4 4 ∈ middleEdgesSet 4 4 ∧
    midEdge78 4 4 ∈ middleEdgesSet 4 4 ∧ midEdge79 4 4 ∈ middleEdgesSet 4 4 := by
  simp [middleEdgesSet]

theorem blockEdges_mem_aff :
    (⟨s(FVert.left ⟨0, by decide⟩, FVert.left ⟨1, by decide⟩), by decide⟩ : (familyGraph 4 4).edgeSet) ∈ leftBlockEdges 4 4 ∧
    (⟨s(FVert.right ⟨0, by decide⟩, FVert.right ⟨1, by decide⟩), by decide⟩ : (familyGraph 4 4).edgeSet) ∈ rightBlockEdges 4 4 := by
  constructor
  · intro v hv; simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩
  · intro v hv; simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

theorem leftPortEdges_not_middle_neg :
    ¬ (leftPortEdge0 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4 ∨
       leftPortEdge1 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4 ∨
       leftPortEdge2 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4 ∨
       leftPortEdge3 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4) := by
  rintro (h | h | h | h) <;>
    simp [middleEdgesSet, Subtype.ext_iff, leftPortEdge0, leftPortEdge1, leftPortEdge2, leftPortEdge3,
      midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79] at h

theorem rightPortEdges_not_middle_neg :
    ¬ (rightPortEdge0 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4 ∨
       rightPortEdge1 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4 ∨
       rightPortEdge2 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4 ∨
       rightPortEdge3 4 4 (Nat.le_refl 4) ∈ middleEdgesSet 4 4) := by
  rintro (h | h | h | h) <;>
    simp [middleEdgesSet, Subtype.ext_iff, rightPortEdge0, rightPortEdge1, rightPortEdge2, rightPortEdge3,
      midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79] at h

theorem midEdges_not_leftSide_neg :
    ¬ (midEdge46 4 4 ∈ leftSideEdges 4 4 ∨ midEdge47 4 4 ∈ leftSideEdges 4 4 ∨
       midEdge56 4 4 ∈ leftSideEdges 4 4 ∨ midEdge57 4 4 ∈ leftSideEdges 4 4 ∨
       midEdge68 4 4 ∈ leftSideEdges 4 4 ∨ midEdge69 4 4 ∈ leftSideEdges 4 4 ∨
       midEdge78 4 4 ∈ leftSideEdges 4 4 ∨ midEdge79 4 4 ∈ leftSideEdges 4 4) := by
  rintro (h | h | h | h | h | h | h | h) <;>
    (obtain ⟨i, hi⟩ := h; simp [midEdge46, midEdge47, midEdge56, midEdge57, midEdge68, midEdge69, midEdge78, midEdge79] at hi)

theorem leftPort0_not_rightSide_neg :
    ¬ (leftPortEdge0 4 4 (Nat.le_refl 4) ∈ rightSideEdges 4 4) := by
  rintro ⟨i, hi⟩; simp [leftPortEdge0] at hi

theorem leftPort0_not_leftBlock_neg :
    ¬ (leftPortEdge0 4 4 (Nat.le_refl 4) ∈ leftBlockEdges 4 4) := by
  intro h; obtain ⟨_, hc⟩ := h .portL0 (by simp [leftPortEdge0]); cases hc

theorem rightPort0_not_rightBlock_neg :
    ¬ (rightPortEdge0 4 4 (Nat.le_refl 4) ∈ rightBlockEdges 4 4) := by
  intro h; obtain ⟨_, hc⟩ := h .portR0 (by simp [rightPortEdge0]); cases hc

theorem ringH_5_ne_6 : ringH 5 ≠ 6 := by decide
theorem ringB_5_ne_7 : ringB 5 ≠ 7 := by decide
theorem ringQ_5_ne_2 : ringQ 5 ≠ 2 := by decide

theorem hubGraph_7_not_adj_01 : ¬ (hubGraph 7).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
theorem hubAdj_5_aff : hubAdj 5 ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
theorem hubAdj_7_neg : ¬ hubAdj 7 ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

theorem ringBlockGraph_7_not_adj_02 : ¬ (ringBlockGraph 7).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by decide
theorem ringBlockAdj_7_aff : ringBlockAdj 7 ⟨0, by decide⟩ ⟨3, by decide⟩ := by decide
theorem ringBlockAdj_7_neg : ¬ ringBlockAdj 7 ⟨0, by decide⟩ ⟨2, by decide⟩ := by decide

theorem rvert_equivSum_aff :
    RVert.equivSum 5 (RVert.hub ⟨0, by decide⟩) = Sum.inl ⟨0, by decide⟩ := rfl
theorem rvert_equivSum_neg :
    RVert.equivSum 5 (RVert.hub ⟨0, by decide⟩) ≠ Sum.inl ⟨1, by decide⟩ := by decide

theorem rvert_decEq_aff :
    (instDecidableEqRVert.decEq (RVert.hub (r := 5) ⟨0, by decide⟩) (RVert.hub ⟨0, by decide⟩)).decide = true := rfl
theorem rvert_decEq_neg :
    (instDecidableEqRVert.decEq (RVert.hub (r := 5) ⟨0, by decide⟩) (RVert.hub ⟨1, by decide⟩)).decide ≠ true := by decide

theorem prevHub_5_aff : prevHub 5 ⟨0, by decide⟩ = ⟨3, by decide⟩ := by decide
theorem prevHub_5_neg : prevHub 5 ⟨0, by decide⟩ ≠ ⟨0, by decide⟩ := by decide

theorem ringGraph_5_adj_aff :
    (ringGraph 5).Adj (RVert.hub ⟨0, by decide⟩) (RVert.blk ⟨0, by decide⟩ ⟨0, by decide⟩) := by decide
theorem ringGraph_5_not_adj_neg :
    ¬ (ringGraph 5).Adj (RVert.hub ⟨0, by decide⟩) (RVert.blk ⟨1, by decide⟩ ⟨0, by decide⟩) := by decide

theorem ringAdj_5_aff :
    ringAdj 5 (RVert.hub ⟨0, by decide⟩) (RVert.blk ⟨0, by decide⟩ ⟨0, by decide⟩) :=
  ringGraph_5_adj_aff
theorem ringAdj_5_neg :
    ¬ ringAdj 5 (RVert.hub ⟨0, by decide⟩) (RVert.blk ⟨1, by decide⟩ ⟨0, by decide⟩) :=
  ringGraph_5_not_adj_neg

theorem ringCutEdgeIn_mem_aff :
    RVert.hub ⟨0, by decide⟩ ∈ ((ringCutEdgeIn 5 (Nat.le_refl 5) ⟨0, by decide⟩ : (ringGraph 5).edgeSet) : Sym2 (RVert 5)) := by
  simp [ringCutEdgeIn]

theorem ringCutEdgeOut_mem_aff :
    RVert.hub ⟨0, by decide⟩ ∈ ((ringCutEdgeOut 5 (Nat.le_refl 5) ⟨0, by decide⟩ : (ringGraph 5).edgeSet) : Sym2 (RVert 5)) := by
  simp [ringCutEdgeOut]

theorem ringCutEdges_ne_neg :
    ringCutEdgeIn 5 (Nat.le_refl 5) ⟨0, by decide⟩ ≠ ringCutEdgeOut 5 (Nat.le_refl 5) ⟨0, by decide⟩ := by decide

theorem ringHubEdges_aff :
    (⟨s(RVert.hub ⟨0, by decide⟩, RVert.hub ⟨1, by decide⟩), by decide⟩ : (ringGraph 5).edgeSet) ∈ ringHubEdges 5 := by
  intro v hv; simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

theorem ringHubEdges_neg :
    ¬ (ringCutEdgeOut 5 (Nat.le_refl 5) ⟨0, by decide⟩ ∈ ringHubEdges 5) := by
  intro h; obtain ⟨_, hc⟩ := h (RVert.blk ⟨0, by decide⟩ ⟨0, by decide⟩) (by simp [ringCutEdgeOut]); cases hc

theorem ringBlockEdges_aff :
    (⟨s(RVert.blk ⟨0, by decide⟩ ⟨0, by decide⟩, RVert.blk ⟨0, by decide⟩ ⟨2, by decide⟩), by decide⟩ : (ringGraph 5).edgeSet) ∈
      ringBlockEdges 5 ⟨0, by decide⟩ := by
  intro v hv; simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩

theorem ringBlockEdges_neg :
    ¬ (ringCutEdgeOut 5 (Nat.le_refl 5) ⟨0, by decide⟩ ∈ ringBlockEdges 5 ⟨0, by decide⟩) := by
  intro h; obtain ⟨_, hc⟩ := h (RVert.hub ⟨0, by decide⟩) (by simp [ringCutEdgeOut]); cases hc

theorem isHubForm_5_aff : ∃ M, IsHubForm 5 (Nat.le_refl 5) M :=
  (thm_ring 5 (Nat.le_refl 5) (by decide)).2.2.2.1

theorem isHubForm_bot_neg : ¬ IsHubForm 5 (Nat.le_refl 5) (⊥ : (ringGraph 5).lineGraph.Subgraph) :=
  fun h => h.2.1 ⟨0, by decide⟩

/-! ## Tests for `Limits.lean` -/

theorem insideEdges_block4_aff :
    (⟨s(0, 1), by decide⟩ : (blockGraph 4).edgeSet) ∈ insideEdges (blockGraph 4) {0, 1} := by
  simp [insideEdges]
theorem insideEdges_block4_neg :
    ¬ (⟨s(1, 2), by decide⟩ : (blockGraph 4).edgeSet) ∈ insideEdges (blockGraph 4) {0, 1} := by
  simp [insideEdges]
theorem crossingEdges_block4_aff :
    (⟨s(1, 2), by decide⟩ : (blockGraph 4).edgeSet) ∈ crossingEdges (blockGraph 4) {0, 1} := by
  simp [crossingEdges]
theorem crossingEdges_block4_neg :
    ¬ (⟨s(0, 1), by decide⟩ : (blockGraph 4).edgeSet) ∈ crossingEdges (blockGraph 4) {0, 1} := by
  simp [crossingEdges]

/-- Hypothesis-satisfiability witness for `two_edge_cut_parity` with a perfect matching: a block of
the `8`-regular graph `ringGraph 8`. -/
theorem two_edge_cut_parity_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (r : ℕ) (_ : G.IsRegularOfDegree r) (_ : 4 ∣ r) (X : Finset V)
      (_ : (crossingEdges G (X : Set V)).ncard = 2)
      (M : G.lineGraph.Subgraph) (_ : M.IsPerfectMatching), True := by
  have h8 : 5 ≤ 8 := by decide
  have heven : Even (ringGraph 8).edgeFinset.card := by
    have hsum := (ringGraph 8).sum_degrees_eq_twice_card_edges
    have hcard : Fintype.card (RVert 8) = 70 := by
      rw [Fintype.card_congr (RVert.equivSum 8)]
      simp [ringH, ringB]
    rw [Finset.sum_congr rfl (fun v _ => ringGraph_regular h8 v), Finset.sum_const,
      Finset.card_univ, hcard, smul_eq_mul] at hsum
    exact ⟨140, by omega⟩
  obtain ⟨M, hM⟩ := lem_p3 (ringGraph 8) (ringGraph_connected h8) heven
  exact ⟨RVert 8, inferInstance, inferInstance, ringGraph 8, inferInstance, 8,
    ringGraph_regular h8, ⟨2, rfl⟩, _, ringBlock_crossing_ncard h8 ⟨0, ringH_pos h8⟩, M, hM, trivial⟩

end LineGraphPerfectMatchings.Sanity
