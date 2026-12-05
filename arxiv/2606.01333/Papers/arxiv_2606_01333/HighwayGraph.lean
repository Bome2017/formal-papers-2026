module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Gold, "Adversarial Configurations for
   the ReCom Transition Function", arXiv:2606.01333, https://arxiv.org/abs/2606.01333. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_01333/README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide
public import Papers.arxiv_2606_01333.ContractionDeletion

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Highway Graph, Two-Rung Obstruction, and Uniform Spanning Tree Bounds

This module formalizes Sections 3, 4, and 5 of Micah Gold's *"Adversarial Configurations for the
ReCom Transition Function"* (`arXiv:2606.01333`):

- **Definition 3 (`def:highway`)**: `HighwayGraph`, assembling three pairwise-disjoint connected
  regions `R_L, R_R, R_T` satisfying the size bound
  `|V(R_i)| < (1/2 - ε) N - (2(2m + 1) + 1)`, a `2 × (2m + 1)` ladder `L`, and a single tendril
  vertex `v_T` joining the bottom vertex of the central column to `R_T`.
- **Remark 4 (`rem:block-mass`)**: region-mass consequences, showing that no balanced half can lie
  in `R_i ∪ L ∪ {v_T}`, that an `ε`-balanced tree cut cannot split `R_T`, and that it must split
  at least one of `R_L` or `R_R`.
- **Lemma 5 (`lem:two-rungs-bad`)**: any spanning tree `T` of `H_m` with `|R_T^L| ≥ 2` and
  `|R_T^R| ≥ 2` admits no edge `e ∈ T` whose removal splits `T` into two `ε`-balanced components.
- **Lemma 6 (`lem:few-rungs-rare`)**: a uniform spanning tree `T` of `H_m` satisfies
  `ℙ[|R_T^L| ≤ 1 ∨ |R_T^R| ≤ 1] ≤ 2 (8/9)^⌊m/2⌋`.
- **Corollary 7 (`cor:no-balanced-cut`)**: a uniform spanning tree `T` of `H_m` admits an
  `ε`-balanced cut with probability at most `2 (8/9)^⌊m/2⌋`.
-/

public section

open Finset

namespace Papers.arxiv_2606_01333

section HighwayDefinition

/-- **Definition 3 (`def:highway`)**: A **highway graph** `H_m` on a finite vertex type `V` with
ladder half-length `m ≥ 1` and balance tolerance `ε ∈ [0, 1/12)`.

Row `0` of `ladder` is the bottom rail (carrying the tendril `v_T` at the central column `m`) and
row `1` is the top rail. Columns `0, …, m - 1` form the left half, column `m` is the central
column, and columns `m + 1, …, 2m` form the right half. -/
structure HighwayGraph (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) (ε : ℝ) where
  /-- Underlying simple graph `H_m`. -/
  graph : SimpleGraph V
  /-- Positive ladder half-length `m ≥ 1`. -/
  m_pos : 0 < m
  /-- Nonnegative balance tolerance `0 ≤ ε`. -/
  eps_nonneg : 0 ≤ ε
  /-- Upper bound `ε < 1 / 12`. -/
  eps_lt : ε < 1 / 12
  /-- Left region `R_L`. -/
  regionL : Finset V
  /-- Right region `R_R`. -/
  regionR : Finset V
  /-- Tethered region `R_T`. -/
  regionT : Finset V
  /-- Embedding of the `2 × (2m + 1)` ladder `L` into `V`. -/
  ladder : Fin 2 × Fin (2 * m + 1) ↪ V
  /-- The single tendril vertex `v_T`. -/
  tendril : V
  /-- Boundary vertices of `R_L` attached to the left end column `(r, 0)` of `L`. -/
  attachL : Fin 2 → V
  /-- Boundary vertices of `R_R` attached to the right end column `(r, 2m)` of `L`. -/
  attachR : Fin 2 → V
  /-- Boundary vertex of `R_T` attached to the tendril vertex `v_T`. -/
  attachT : V
  /-- `R_L` induces a connected subgraph. -/
  regionL_connected : (graph.induce (regionL : Set V)).Connected
  /-- `R_R` induces a connected subgraph. -/
  regionR_connected : (graph.induce (regionR : Set V)).Connected
  /-- `R_T` induces a connected subgraph. -/
  regionT_connected : (graph.induce (regionT : Set V)).Connected
  /-- Left attachment vertices lie in `R_L`. -/
  attachL_mem : ∀ r : Fin 2, attachL r ∈ regionL
  /-- Right attachment vertices lie in `R_R`. -/
  attachR_mem : ∀ r : Fin 2, attachR r ∈ regionR
  /-- Tendril attachment vertex lies in `R_T`. -/
  attachT_mem : attachT ∈ regionT
  /-- `R_L` and `R_R` are disjoint. -/
  disjoint_LR : Disjoint regionL regionR
  /-- `R_L` and `R_T` are disjoint. -/
  disjoint_LT : Disjoint regionL regionT
  /-- `R_R` and `R_T` are disjoint. -/
  disjoint_RT : Disjoint regionR regionT
  /-- The ladder is disjoint from `R_L`. -/
  ladder_notMem_L : ∀ p, ladder p ∉ regionL
  /-- The ladder is disjoint from `R_R`. -/
  ladder_notMem_R : ∀ p, ladder p ∉ regionR
  /-- The ladder is disjoint from `R_T`. -/
  ladder_notMem_T : ∀ p, ladder p ∉ regionT
  /-- The tendril is outside `R_L`. -/
  tendril_notMem_L : tendril ∉ regionL
  /-- The tendril is outside `R_R`. -/
  tendril_notMem_R : tendril ∉ regionR
  /-- The tendril is outside `R_T`. -/
  tendril_notMem_T : tendril ∉ regionT
  /-- The tendril is disjoint from the ladder. -/
  ladder_ne_tendril : ∀ p, ladder p ≠ tendril
  /-- Every vertex belongs to `R_L`, `R_R`, `R_T`, `L`, or `{v_T}`. -/
  cover : ∀ v : V,
    v ∈ regionL ∨ v ∈ regionR ∨ v ∈ regionT ∨ (∃ p, ladder p = v) ∨ v = tendril
  /-- Exact adjacency of ladder vertices: rung, rail(s), end attachments, and central tendril. -/
  ladder_adj_iff : ∀ (p : Fin 2 × Fin (2 * m + 1)) (w : V),
    graph.Adj (ladder p) w ↔
      (∃ r' : Fin 2, r' ≠ p.1 ∧ w = ladder (r', p.2)) ∨
      (∃ j' : Fin (2 * m + 1),
        (j'.val + 1 = p.2.val ∨ p.2.val + 1 = j'.val) ∧ w = ladder (p.1, j')) ∨
      (p.2.val = 0 ∧ w = attachL p.1) ∨
      (p.2.val = 2 * m ∧ w = attachR p.1) ∨
      (p.1 = 0 ∧ p.2.val = m ∧ w = tendril)
  /-- Exact adjacency of the tendril vertex `v_T`: joined only to `(0, m)` and `attachT`. -/
  tendril_adj_iff : ∀ w : V,
    graph.Adj tendril w ↔ w = ladder (0, ⟨m, by omega⟩) ∨ w = attachT
  /-- No direct edges between `R_L` and `R_R`. -/
  no_direct_LR : ∀ u ∈ regionL, ∀ v ∈ regionR, ¬graph.Adj u v
  /-- No direct edges between `R_L` and `R_T`. -/
  no_direct_LT : ∀ u ∈ regionL, ∀ v ∈ regionT, ¬graph.Adj u v
  /-- No direct edges between `R_R` and `R_T`. -/
  no_direct_RT : ∀ u ∈ regionR, ∀ v ∈ regionT, ¬graph.Adj u v
  /-- Size bound on `R_L`: `|V(R_L)| < (1/2 - ε) N - (2(2m + 1) + 1)`. -/
  regionL_card_lt :
    (regionL.card : ℝ) < (1 / 2 - ε) * (Fintype.card V : ℝ) - ((2 * (2 * m + 1) + 1 : ℕ) : ℝ)
  /-- Size bound on `R_R`: `|V(R_R)| < (1/2 - ε) N - (2(2m + 1) + 1)`. -/
  regionR_card_lt :
    (regionR.card : ℝ) < (1 / 2 - ε) * (Fintype.card V : ℝ) - ((2 * (2 * m + 1) + 1 : ℕ) : ℝ)
  /-- Size bound on `R_T`: `|V(R_T)| < (1/2 - ε) N - (2(2m + 1) + 1)`. -/
  regionT_card_lt :
    (regionT.card : ℝ) < (1 / 2 - ε) * (Fintype.card V : ℝ) - ((2 * (2 * m + 1) + 1 : ℕ) : ℝ)

namespace HighwayGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {ε : ℝ} (H : HighwayGraph V m ε)

/-- The finite set of ladder vertices `V(L)`. -/
def ladderVerts : Finset V :=
  Finset.univ.map H.ladder

/-- The highway corridor `L ∪ {v_T}`. -/
def corridor : Finset V :=
  insert H.tendril H.ladderVerts

theorem card_ladderVerts : H.ladderVerts.card = 2 * (2 * m + 1) := by
  simp [ladderVerts]

theorem card_corridor : H.corridor.card = 2 * (2 * m + 1) + 1 := by
  have hnot : H.tendril ∉ H.ladderVerts := by
    simp only [ladderVerts, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact H.ladder_ne_tendril
  rw [corridor, Finset.card_insert_of_notMem hnot, card_ladderVerts]

/-- The rung edge in column `j : Fin (2 * m + 1)` of the ladder. -/
def rungEdge (j : Fin (2 * m + 1)) : Sym2 V :=
  s(H.ladder (0, j), H.ladder (1, j))

theorem rung_adj (j : Fin (2 * m + 1)) :
    H.graph.Adj (H.ladder (0, j)) (H.ladder (1, j)) := by
  rw [H.ladder_adj_iff]
  exact Or.inl ⟨1, show (1 : Fin 2) ≠ 0 by decide, rfl⟩

theorem rail_adj (r : Fin 2) {j₁ j₂ : Fin (2 * m + 1)} (h : j₁.val + 1 = j₂.val) :
    H.graph.Adj (H.ladder (r, j₁)) (H.ladder (r, j₂)) := by
  rw [H.ladder_adj_iff]
  exact Or.inr (Or.inl ⟨j₂, Or.inr h, rfl⟩)

/-- Every highway graph `H_m` is connected. -/
theorem connected : H.graph.Connected := by
  have : Nonempty V := ⟨H.tendril⟩
  have hreach_rail : ∀ (r : Fin 2) (j : Fin (2 * m + 1)),
      H.graph.Reachable (H.ladder (r, ⟨0, by omega⟩)) (H.ladder (r, j)) := by
    intro r ⟨j, hj⟩
    induction j with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hk : k < 2 * m + 1 := by omega
      exact (ih hk).trans (H.rail_adj r (j₁ := ⟨k, hk⟩) (j₂ := ⟨k + 1, hj⟩) rfl).reachable
  have hreach_ladder : ∀ p : Fin 2 × Fin (2 * m + 1),
      H.graph.Reachable (H.ladder (0, ⟨0, by omega⟩)) (H.ladder p) := by
    intro ⟨r, j⟩
    fin_cases r
    · exact hreach_rail 0 j
    · exact (hreach_rail 0 j).trans (H.rung_adj j).reachable
  have hreach_tendril :
      H.graph.Reachable (H.ladder (0, ⟨0, by omega⟩)) H.tendril := by
    refine (hreach_ladder (0, ⟨m, by omega⟩)).trans ?_
    refine SimpleGraph.Adj.reachable ?_
    rw [H.ladder_adj_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  have hreach_from_base : ∀ v : V,
      H.graph.Reachable (H.ladder (0, ⟨0, by omega⟩)) v := by
    intro v
    rcases H.cover v with hvL | hvR | hvT | ⟨p, rfl⟩ | rfl
    · have hadj : H.graph.Adj (H.ladder (0, ⟨0, by omega⟩)) (H.attachL 0) := by
        rw [H.ladder_adj_iff]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hsub := H.regionL_connected.preconnected ⟨H.attachL 0, H.attachL_mem 0⟩ ⟨v, hvL⟩
      have hmap : H.graph.Reachable (H.attachL 0) v :=
        hsub.map (SimpleGraph.Embedding.induce (H.regionL : Set V)).toHom
      exact hadj.reachable.trans hmap
    · have hadj : H.graph.Adj (H.ladder (0, ⟨2 * m, by omega⟩)) (H.attachR 0) := by
        rw [H.ladder_adj_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hsub := H.regionR_connected.preconnected ⟨H.attachR 0, H.attachR_mem 0⟩ ⟨v, hvR⟩
      have hmap : H.graph.Reachable (H.attachR 0) v :=
        hsub.map (SimpleGraph.Embedding.induce (H.regionR : Set V)).toHom
      exact ((hreach_ladder (0, ⟨2 * m, by omega⟩)).trans hadj.reachable).trans hmap
    · have hadj : H.graph.Adj H.tendril H.attachT := by
        rw [H.tendril_adj_iff]
        exact Or.inr rfl
      have hsub := H.regionT_connected.preconnected ⟨H.attachT, H.attachT_mem⟩ ⟨v, hvT⟩
      have hmap : H.graph.Reachable H.attachT v :=
        hsub.map (SimpleGraph.Embedding.induce (H.regionT : Set V)).toHom
      exact (hreach_tendril.trans hadj.reachable).trans hmap
    · exact hreach_ladder p
    · exact hreach_tendril
  exact SimpleGraph.Connected.mk fun u v =>
    (hreach_from_base u).symm.trans (hreach_from_base v)

/-- Every ladder vertex in the left half or right half (i.e. with column `j ≠ m`) has degree
strictly equal to `3` in `H_m`. -/
theorem degree_ladder_eq_three [DecidableRel H.graph.Adj]
    (r : Fin 2) (j : Fin (2 * m + 1)) (hjm : j.val ≠ m) :
    H.graph.degree (H.ladder (r, j)) = 3 := by
  classical
  have hm := H.m_pos
  let r' : Fin 2 := if r = 0 then 1 else 0
  have hr'_ne : r' ≠ r := by fin_cases r <;> decide
  have hr'_only : ∀ x : Fin 2, x ≠ r ↔ x = r' := by
    intro x; fin_cases r <;> fin_cases x <;> decide
  let leftNbr : V :=
    if h0 : j.val = 0 then H.attachL r else H.ladder (r, ⟨j.val - 1, by omega⟩)
  let rightNbr : V :=
    if h2m : j.val = 2 * m then H.attachR r else H.ladder (r, ⟨j.val + 1, by omega⟩)
  let rungNbr : V := H.ladder (r', j)
  have hS : H.graph.neighborFinset (H.ladder (r, j)) = {rungNbr, leftNbr, rightNbr} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, H.ladder_adj_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨x, hxr, rfl⟩ | ⟨j', hj', rfl⟩ | ⟨h0, rfl⟩ | ⟨h2m, rfl⟩ | ⟨_, hEq, _⟩)
      · left; simp [rungNbr, (hr'_only x).mp hxr]
      · rcases hj' with hlt | hgt
        · right; left
          have h0 : j.val ≠ 0 := by omega
          have hjEq : j' = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [leftNbr, h0, hjEq]
        · right; right
          have h2m : j.val ≠ 2 * m := by omega
          have hjEq : j' = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [rightNbr, h2m, hjEq]
      · right; left; simp [leftNbr, h0]
      · right; right; simp [rightNbr, h2m]
      · exact absurd hEq hjm
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨r', hr'_ne, rfl⟩
      · by_cases h0 : j.val = 0
        · simp [leftNbr, h0]
        · simp only [leftNbr, h0, ↓reduceDIte]
          exact Or.inr (Or.inl ⟨⟨j.val - 1, by omega⟩, Or.inl (by dsimp; omega), rfl⟩)
      · by_cases h2m : j.val = 2 * m
        · simp [rightNbr, h2m]
        · simp only [rightNbr, h2m, ↓reduceDIte]
          exact Or.inr (Or.inl ⟨⟨j.val + 1, by omega⟩, Or.inr rfl, rfl⟩)
  have hne1 : rungNbr ≠ leftNbr := by
    by_cases h0 : j.val = 0
    · simp only [rungNbr, leftNbr, h0, ↓reduceDIte]
      intro h
      exact H.ladder_notMem_L (r', j) (h ▸ H.attachL_mem r)
    · simp only [rungNbr, leftNbr, h0, ↓reduceDIte]
      intro h
      exact hr'_ne (congr_arg Prod.fst (H.ladder.injective h))
  have hne2 : rungNbr ≠ rightNbr := by
    by_cases h2m : j.val = 2 * m
    · simp only [rungNbr, rightNbr, h2m, ↓reduceDIte]
      intro h
      exact H.ladder_notMem_R (r', j) (h ▸ H.attachR_mem r)
    · simp only [rungNbr, rightNbr, h2m, ↓reduceDIte]
      intro h
      exact hr'_ne (congr_arg Prod.fst (H.ladder.injective h))
  have hne3 : leftNbr ≠ rightNbr := by
    by_cases h0 : j.val = 0
    · have h0_ne : ¬((0 : ℕ) = 2 * m) := by omega
      simp only [leftNbr, rightNbr, h0, h0_ne, ↓reduceDIte]
      intro h
      exact H.ladder_notMem_L (r, ⟨0 + 1, by omega⟩) (h.symm ▸ H.attachL_mem r)
    · by_cases h2m : j.val = 2 * m
      · have h2m_ne : ¬(2 * m = 0) := by omega
        simp only [leftNbr, rightNbr, h2m, h2m_ne, ↓reduceDIte]
        intro h
        exact H.ladder_notMem_R (r, ⟨2 * m - 1, by omega⟩) (h ▸ H.attachR_mem r)
      · simp only [leftNbr, rightNbr, h0, h2m, ↓reduceDIte]
        intro h
        have hEq := congr_arg (fun p => p.2.val) (H.ladder.injective h)
        dsimp at hEq
        omega
  rw [SimpleGraph.degree, hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hne3]
  · simp [hne1, hne2]

/-- The set of left-half rung columns `j ∈ {0, …, m - 1}` present in a spanning tree `T`. -/
noncomputable def leftHalfRungs (T : SimpleGraph V) : Finset (Fin (2 * m + 1)) := by
  classical
  exact Finset.univ.filter fun j => j.val < m ∧ T.Adj (H.ladder (0, j)) (H.ladder (1, j))

/-- The set of right-half rung columns `j ∈ {m + 1, …, 2m}` present in a spanning tree `T`. -/
noncomputable def rightHalfRungs (T : SimpleGraph V) : Finset (Fin (2 * m + 1)) := by
  classical
  exact Finset.univ.filter fun j => m < j.val ∧ T.Adj (H.ladder (0, j)) (H.ladder (1, j))

/-- An `ε`-balanced 2-partition `{A, Aᶜ}` of `H_m` (Section 3, Remark 4 convention):
`|A|, |Aᶜ| ∈ [(1/2 - ε) N, (1/2 + ε) N]`. -/
def IsEpsBalancedTwoPartition (_H : HighwayGraph V m ε) (A : Finset V) : Prop :=
  (1 / 2 - ε) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
    (A.card : ℝ) ≤ (1 / 2 + ε) * (Fintype.card V : ℝ)

theorem isEpsBalancedTwoPartition_iff (A : Finset V) :
    H.IsEpsBalancedTwoPartition A ↔
      (1 / 2 - ε) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
        (A.card : ℝ) ≤ (1 / 2 + ε) * (Fintype.card V : ℝ) := Iff.rfl

/-- A spanning tree `T` of `H_m` **admits an `ε`-balanced cut** if removing some edge `s(u, v)` of
`T` yields two components `edgeSide T u v` and `edgeSide T v u` forming an `ε`-balanced
2-partition of `V`. -/
def AdmitsEpsBalancedCut (H : HighwayGraph V m ε) (T : SimpleGraph V) : Prop :=
  ∃ u v : V, T.Adj u v ∧ H.IsEpsBalancedTwoPartition (SimpleGraph.edgeSide T u v)

theorem admitsEpsBalancedCut_iff (T : SimpleGraph V) :
    H.AdmitsEpsBalancedCut T ↔
      ∃ u v : V, T.Adj u v ∧ H.IsEpsBalancedTwoPartition (SimpleGraph.edgeSide T u v) := Iff.rfl

section RemarkBlockMass

/-- **Remark 4 (`rem:block-mass`, part 1)**: appending the entire highway corridor `L ∪ {v_T}` to
any single region `R_i` falls strictly short of `(1/2 - ε) N`. -/
theorem card_regionL_union_corridor_lt :
    ((H.regionL ∪ H.corridor).card : ℝ) < (1 / 2 - ε) * (Fintype.card V : ℝ) := by
  have hle : (H.regionL ∪ H.corridor).card ≤ H.regionL.card + H.corridor.card :=
    Finset.card_union_le _ _
  have hle' : ((H.regionL ∪ H.corridor).card : ℝ) ≤
      (H.regionL.card : ℝ) + ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := by
    rw [← H.card_corridor]; exact_mod_cast hle
  linarith [H.regionL_card_lt]

theorem card_regionR_union_corridor_lt :
    ((H.regionR ∪ H.corridor).card : ℝ) < (1 / 2 - ε) * (Fintype.card V : ℝ) := by
  have hle : (H.regionR ∪ H.corridor).card ≤ H.regionR.card + H.corridor.card :=
    Finset.card_union_le _ _
  have hle' : ((H.regionR ∪ H.corridor).card : ℝ) ≤
      (H.regionR.card : ℝ) + ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := by
    rw [← H.card_corridor]; exact_mod_cast hle
  linarith [H.regionR_card_lt]

theorem card_regionT_union_corridor_lt :
    ((H.regionT ∪ H.corridor).card : ℝ) < (1 / 2 - ε) * (Fintype.card V : ℝ) := by
  have hle : (H.regionT ∪ H.corridor).card ≤ H.regionT.card + H.corridor.card :=
    Finset.card_union_le _ _
  have hle' : ((H.regionT ∪ H.corridor).card : ℝ) ≤
      (H.regionT.card : ℝ) + ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := by
    rw [← H.card_corridor]; exact_mod_cast hle
  linarith [H.regionT_card_lt]

theorem compl_isEpsBalancedTwoPartition {A : Finset V} (hA : H.IsEpsBalancedTwoPartition A) :
    H.IsEpsBalancedTwoPartition Aᶜ := by
  have hsum : (A.card : ℝ) + (Aᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl A
  constructor <;> linarith [hA.1, hA.2]

theorem not_subset_regionL_union_corridor {A : Finset V} (hA : H.IsEpsBalancedTwoPartition A) :
    ¬A ⊆ H.regionL ∪ H.corridor := by
  intro hsub
  have hle : (A.card : ℝ) ≤ ((H.regionL ∪ H.corridor).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  linarith [hA.1, H.card_regionL_union_corridor_lt]

theorem not_subset_regionR_union_corridor {A : Finset V} (hA : H.IsEpsBalancedTwoPartition A) :
    ¬A ⊆ H.regionR ∪ H.corridor := by
  intro hsub
  have hle : (A.card : ℝ) ≤ ((H.regionR ∪ H.corridor).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  linarith [hA.1, H.card_regionR_union_corridor_lt]

theorem not_subset_regionT_union_corridor {A : Finset V} (hA : H.IsEpsBalancedTwoPartition A) :
    ¬A ⊆ H.regionT ∪ H.corridor := by
  intro hsub
  have hle : (A.card : ℝ) ≤ ((H.regionT ∪ H.corridor).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  linarith [hA.1, H.card_regionT_union_corridor_lt]

/-- Every balanced side intersects `R_R ∪ R_T`, `R_L ∪ R_T`, and `R_L ∪ R_R`. -/
theorem exists_mem_regionR_or_regionT {A : Finset V} (hA : H.IsEpsBalancedTwoPartition A) :
    ∃ x ∈ A, x ∈ H.regionR ∨ x ∈ H.regionT := by
  by_contra h
  push Not at h
  apply H.not_subset_regionL_union_corridor hA
  intro x hx
  rcases H.cover x with hL | hR | hT | ⟨p, rfl⟩ | rfl
  · exact Finset.mem_union_left _ hL
  · exact absurd hR (h x hx).1
  · exact absurd hT (h x hx).2
  · exact Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

theorem exists_mem_regionL_or_regionT {A : Finset V} (hA : H.IsEpsBalancedTwoPartition A) :
    ∃ x ∈ A, x ∈ H.regionL ∨ x ∈ H.regionT := by
  by_contra h
  push Not at h
  apply H.not_subset_regionR_union_corridor hA
  intro x hx
  rcases H.cover x with hL | hR | hT | ⟨p, rfl⟩ | rfl
  · exact absurd hL (h x hx).1
  · exact Finset.mem_union_left _ hR
  · exact absurd hT (h x hx).2
  · exact Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

omit [Fintype V] [DecidableEq V] in
/-- Helper: any walk in a graph from a vertex in `U` to a vertex outside `U` crosses an edge
leaving `U`. -/
private theorem exists_adj_leaving_of_reachable {G : SimpleGraph V} {U : Finset V} {x y : V}
    (hreach : G.Reachable x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ a b : V, a ∈ U ∧ b ∉ U ∧ G.Adj a b ∧ G.Reachable x a ∧ G.Reachable x b := by
  classical
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact absurd hx hy
  | @cons a c b hac q ih =>
    by_cases hc : c ∈ U
    · obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ := ih hc hy
      exact ⟨u, v, hu, hv, huv, hac.reachable.trans hcu, hac.reachable.trans hcv⟩
    · exact ⟨a, c, hx, hc, hac, SimpleGraph.Reachable.refl a, hac.reachable⟩

/-- **Remark 4 (`rem:block-mass`, part 2)**: an `ε`-balanced tree cut of `H_m` cannot split `R_T`
because `R_T` connects to the rest of `H_m` through the single tendril vertex `v_T`. -/
theorem regionT_not_split {T : SimpleGraph V} (hTle : T ≤ H.graph) (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v)
    (hbal : H.IsEpsBalancedTwoPartition (SimpleGraph.edgeSide T u v)) :
    H.regionT ⊆ SimpleGraph.edgeSide T u v ∨ H.regionT ⊆ SimpleGraph.edgeSide T v u := by
  set S₁ := SimpleGraph.edgeSide T u v
  set S₂ := SimpleGraph.edgeSide T v u
  have hS₂ : S₂ = S₁ᶜ := SimpleGraph.edgeSide_swap hT huv
  have hbal₂ : H.IsEpsBalancedTwoPartition S₂ := hS₂ ▸ H.compl_isEpsBalancedTwoPartition hbal
  have hno_cross : ∀ x ∈ H.regionT, ∀ y ∉ H.regionT, H.graph.Adj x y → y = H.tendril := by
    intro x hx y hy hxy
    rcases H.cover y with hL | hR | hT' | ⟨p, rfl⟩ | rfl
    · exact absurd hxy.symm (H.no_direct_LT y hL x hx)
    · exact absurd hxy.symm (H.no_direct_RT y hR x hx)
    · exact absurd hT' hy
    · exfalso
      rw [SimpleGraph.adj_comm, H.ladder_adj_iff] at hxy
      rcases hxy with ⟨r', _, hxEq⟩ | ⟨j', _, hxEq⟩ | ⟨_, hxEq⟩ | ⟨_, hxEq⟩ | ⟨_, _, hxEq⟩
      · exact H.ladder_notMem_T (r', p.2) (hxEq ▸ hx)
      · exact H.ladder_notMem_T (p.1, j') (hxEq ▸ hx)
      · exact Finset.disjoint_left.mp H.disjoint_LT (hxEq ▸ H.attachL_mem p.1) hx
      · exact Finset.disjoint_left.mp H.disjoint_RT (hxEq ▸ H.attachR_mem p.1) hx
      · exact H.tendril_notMem_T (hxEq ▸ hx)
    · rfl
  by_cases ht : H.tendril ∈ S₁
  · left
    intro x hx
    by_contra hx1
    have hx2 : x ∈ S₂ := (SimpleGraph.mem_edgeSide_swap hT huv x).mpr hx1
    have hnot_sub : ¬S₂ ⊆ H.regionT := fun hsub =>
      H.not_subset_regionT_union_corridor hbal₂ (hsub.trans Finset.subset_union_left)
    obtain ⟨y, hy2, hyT⟩ := Finset.not_subset.mp hnot_sub
    have hreach_del : (T.deleteEdges {s(v, u)}).Reachable x y :=
      (SimpleGraph.mem_edgeSide.mp hx2).symm.trans (SimpleGraph.mem_edgeSide.mp hy2)
    obtain ⟨a, b, haT, hbT, hab, _, hxb⟩ :=
      exists_adj_leaving_of_reachable hreach_del hx hyT
    have habH : H.graph.Adj a b := hTle ((SimpleGraph.deleteEdges_le _) hab)
    have hb_tend : b = H.tendril := hno_cross a haT b hbT habH
    have hb2 : b ∈ S₂ :=
      SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hx2).trans hxb)
    rw [hb_tend] at hb2
    exact ((SimpleGraph.mem_edgeSide_swap hT huv H.tendril).mp hb2) ht
  · right
    intro x hx
    by_contra hx2
    have hx1 : x ∈ S₁ := by
      have := (SimpleGraph.mem_edgeSide_swap hT huv x).not.mp hx2
      push Not at this; exact this
    have hnot_sub : ¬S₁ ⊆ H.regionT := fun hsub =>
      H.not_subset_regionT_union_corridor hbal (hsub.trans Finset.subset_union_left)
    obtain ⟨y, hy1, hyT⟩ := Finset.not_subset.mp hnot_sub
    have hreach_del : (T.deleteEdges {s(u, v)}).Reachable x y :=
      (SimpleGraph.mem_edgeSide.mp hx1).symm.trans (SimpleGraph.mem_edgeSide.mp hy1)
    obtain ⟨a, b, haT, hbT, hab, _, hxb⟩ :=
      exists_adj_leaving_of_reachable hreach_del hx hyT
    have habH : H.graph.Adj a b := hTle ((SimpleGraph.deleteEdges_le _) hab)
    have hb_tend : b = H.tendril := hno_cross a haT b hbT habH
    have hb1 : b ∈ S₁ :=
      SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hx1).trans hxb)
    rw [hb_tend] at hb1
    exact ht hb1

/-- **Remark 4 (`rem:block-mass`, part 3)**: any `ε`-balanced tree cut of `H_m` must split at least
one of `R_L` or `R_R` between the two components `S₁ = edgeSide T u v` and `S₂ = edgeSide T v u`.
-/
theorem exists_regionL_or_regionR_split {T : SimpleGraph V} (hTle : T ≤ H.graph) (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v)
    (hbal : H.IsEpsBalancedTwoPartition (SimpleGraph.edgeSide T u v)) :
    ((H.regionL ∩ SimpleGraph.edgeSide T u v).Nonempty ∧
      (H.regionL ∩ SimpleGraph.edgeSide T v u).Nonempty) ∨
    ((H.regionR ∩ SimpleGraph.edgeSide T u v).Nonempty ∧
      (H.regionR ∩ SimpleGraph.edgeSide T v u).Nonempty) := by
  set S₁ := SimpleGraph.edgeSide T u v
  set S₂ := SimpleGraph.edgeSide T v u
  have hS₂ : S₂ = S₁ᶜ := SimpleGraph.edgeSide_swap hT huv
  have hbal₂ : H.IsEpsBalancedTwoPartition S₂ := hS₂ ▸ H.compl_isEpsBalancedTwoPartition hbal
  have hmem_or : ∀ x : V, x ∈ S₁ ∨ x ∈ S₂ := fun x => by
    by_cases hx : x ∈ S₁
    · exact Or.inl hx
    · exact Or.inr ((SimpleGraph.mem_edgeSide_swap hT huv x).mpr hx)
  have hdisj : Disjoint S₁ S₂ := by
    rw [hS₂]; exact disjoint_compl_right
  by_contra h
  rcases not_or.mp h with ⟨hL_not, hR_not⟩
  have hL_intact : H.regionL ⊆ S₁ ∨ H.regionL ⊆ S₂ := by
    by_cases h1 : (H.regionL ∩ S₁).Nonempty
    · left
      have h2 : H.regionL ∩ S₂ = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hne => hL_not ⟨h1, hne⟩
      intro x hx
      rcases hmem_or x with hx1 | hx2
      · exact hx1
      · exfalso
        have : x ∈ H.regionL ∩ S₂ := Finset.mem_inter.mpr ⟨hx, hx2⟩
        rw [h2] at this; exact Finset.notMem_empty x this
    · right
      have h1e : H.regionL ∩ S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      intro x hx
      rcases hmem_or x with hx1 | hx2
      · exfalso
        have : x ∈ H.regionL ∩ S₁ := Finset.mem_inter.mpr ⟨hx, hx1⟩
        rw [h1e] at this; exact Finset.notMem_empty x this
      · exact hx2
  have hR_intact : H.regionR ⊆ S₁ ∨ H.regionR ⊆ S₂ := by
    by_cases h1 : (H.regionR ∩ S₁).Nonempty
    · left
      have h2 : H.regionR ∩ S₂ = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun hne => hR_not ⟨h1, hne⟩
      intro x hx
      rcases hmem_or x with hx1 | hx2
      · exact hx1
      · exfalso
        have : x ∈ H.regionR ∩ S₂ := Finset.mem_inter.mpr ⟨hx, hx2⟩
        rw [h2] at this; exact Finset.notMem_empty x this
    · right
      have h1e : H.regionR ∩ S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      intro x hx
      rcases hmem_or x with hx1 | hx2
      · exfalso
        have : x ∈ H.regionR ∩ S₁ := Finset.mem_inter.mpr ⟨hx, hx1⟩
        rw [h1e] at this; exact Finset.notMem_empty x this
      · exact hx2
  have hT_intact := H.regionT_not_split hTle hT huv hbal
  have hside_sub : ∀ (S : Finset V) (R : Finset V),
      (∀ x ∈ S, x ∈ R ∨ x ∈ H.corridor) → S ⊆ R ∪ H.corridor := by
    intro S R hSR x hx
    exact Finset.mem_union.mpr (hSR x hx)
  have hcor : ∀ x : V, x ∉ H.regionL → x ∉ H.regionR → x ∉ H.regionT → x ∈ H.corridor := by
    intro x hL hR hT'
    rcases H.cover x with h1 | h2 | h3 | ⟨p, rfl⟩ | rfl
    · exact absurd h1 hL
    · exact absurd h2 hR
    · exact absurd h3 hT'
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    · exact Finset.mem_insert_self _ _
  rcases hL_intact with hL1 | hL2 <;> rcases hR_intact with hR1 | hR2 <;>
    rcases hT_intact with hT1 | hT2
  · exact H.not_subset_regionL_union_corridor hbal₂ (hside_sub S₂ H.regionL fun x hx =>
      Or.inr (hcor x (fun h => Finset.disjoint_left.mp hdisj (hL1 h) hx)
        (fun h => Finset.disjoint_left.mp hdisj (hR1 h) hx)
        (fun h => Finset.disjoint_left.mp hdisj (hT1 h) hx)))
  · exact H.not_subset_regionT_union_corridor hbal₂ (hside_sub S₂ H.regionT fun x hx =>
      if hxT : x ∈ H.regionT then Or.inl hxT
      else Or.inr (hcor x (fun h => Finset.disjoint_left.mp hdisj (hL1 h) hx)
        (fun h => Finset.disjoint_left.mp hdisj (hR1 h) hx) hxT))
  · exact H.not_subset_regionR_union_corridor hbal₂ (hside_sub S₂ H.regionR fun x hx =>
      if hxR : x ∈ H.regionR then Or.inl hxR
      else Or.inr (hcor x (fun h => Finset.disjoint_left.mp hdisj (hL1 h) hx) hxR
        (fun h => Finset.disjoint_left.mp hdisj (hT1 h) hx)))
  · exact H.not_subset_regionL_union_corridor hbal (hside_sub S₁ H.regionL fun x hx =>
      if hxL : x ∈ H.regionL then Or.inl hxL
      else Or.inr (hcor x hxL (fun h => Finset.disjoint_left.mp hdisj hx (hR2 h))
        (fun h => Finset.disjoint_left.mp hdisj hx (hT2 h))))
  · exact H.not_subset_regionL_union_corridor hbal₂ (hside_sub S₂ H.regionL fun x hx =>
      if hxL : x ∈ H.regionL then Or.inl hxL
      else Or.inr (hcor x hxL (fun h => Finset.disjoint_left.mp hdisj (hR1 h) hx)
        (fun h => Finset.disjoint_left.mp hdisj (hT1 h) hx)))
  · exact H.not_subset_regionR_union_corridor hbal (hside_sub S₁ H.regionR fun x hx =>
      if hxR : x ∈ H.regionR then Or.inl hxR
      else Or.inr (hcor x (fun h => Finset.disjoint_left.mp hdisj hx (hL2 h)) hxR
        (fun h => Finset.disjoint_left.mp hdisj hx (hT2 h))))
  · exact H.not_subset_regionT_union_corridor hbal (hside_sub S₁ H.regionT fun x hx =>
      if hxT : x ∈ H.regionT then Or.inl hxT
      else Or.inr (hcor x (fun h => Finset.disjoint_left.mp hdisj hx (hL2 h))
        (fun h => Finset.disjoint_left.mp hdisj hx (hR2 h)) hxT))
  · exact H.not_subset_regionL_union_corridor hbal (hside_sub S₁ H.regionL fun x hx =>
      Or.inr (hcor x (fun h => Finset.disjoint_left.mp hdisj hx (hL2 h))
        (fun h => Finset.disjoint_left.mp hdisj hx (hR2 h))
        (fun h => Finset.disjoint_left.mp hdisj hx (hT2 h))))

end RemarkBlockMass

section TwoRungsObstruction

/-- **Lemma 5 (`lem:two-rungs-bad`)**: If `T` is a spanning tree of `H_m` with `|R_T^L| ≥ 2` and
`|R_T^R| ≥ 2`, then there is no edge `e ∈ T` whose removal splits `T` into two `ε`-balanced
components. -/
theorem not_admitsEpsBalancedCut_of_two_rungs {T : SimpleGraph V}
    (hTle : T ≤ H.graph) (hT : T.IsTree)
    (hL : 2 ≤ (H.leftHalfRungs T).card) (hR : 2 ≤ (H.rightHalfRungs T).card) :
    ¬H.AdmitsEpsBalancedCut T := by
  classical
  rintro ⟨u, v, huv, hbal⟩
  set S₁ := SimpleGraph.edgeSide T u v
  set S₂ := SimpleGraph.edgeSide T v u
  have hS₂ : S₂ = S₁ᶜ := SimpleGraph.edgeSide_swap hT huv
  have hbal₂ : H.IsEpsBalancedTwoPartition S₂ := hS₂ ▸ H.compl_isEpsBalancedTwoPartition hbal
  have hdisj : Disjoint S₁ S₂ := by rw [hS₂]; exact disjoint_compl_right
  -- Helper: if a 2-element cut `{a, b}` separates `S₁` and `S₂` individually from their own
  -- endpoints, then `a` and `b` lie on opposite sides of `T - s(u, v)`, forcing `s(a, b) = s(u, v)`
  -- whenever `T.Adj a b`.
  have hedge_eq_cut : ∀ {a b : V}, T.Adj a b →
      (a ∈ S₁ ∨ b ∈ S₁) → (a ∈ S₂ ∨ b ∈ S₂) → s(a, b) = s(u, v) := by
    intro a b hab h1 h2
    by_contra hne
    have hdel : (T.deleteEdges {s(u, v)}).Adj a b := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hab, hne⟩
    have hsame : a ∈ S₁ ↔ b ∈ S₁ := by
      constructor
      · intro ha
        exact SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp ha).trans hdel.reachable)
      · intro hb
        exact SimpleGraph.mem_edgeSide.mpr
          ((SimpleGraph.mem_edgeSide.mp hb).trans hdel.symm.reachable)
    have hboth1 : a ∈ S₁ ∧ b ∈ S₁ := by
      rcases h1 with ha | hb
      · exact ⟨ha, hsame.mp ha⟩
      · exact ⟨hsame.mpr hb, hb⟩
    rcases h2 with ha2 | hb2
    · exact Finset.disjoint_left.mp hdisj hboth1.1 ha2
    · exact Finset.disjoint_left.mp hdisj hboth1.2 hb2
  rcases H.exists_regionL_or_regionR_split hTle hT huv hbal with
    ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ | ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  · -- Left region `R_L` is split: every left-half rung in `T` must equal `s(u, v)`.
    obtain ⟨y₁, hy₁S, hy₁RT⟩ := H.exists_mem_regionR_or_regionT hbal
    obtain ⟨y₂, hy₂S, hy₂RT⟩ := H.exists_mem_regionR_or_regionT hbal₂
    have hleft_unique : ∀ j ∈ H.leftHalfRungs T,
        H.rungEdge j = s(u, v) := by
      intro j hj
      have hj' : j.val < m ∧ T.Adj (H.ladder (0, j)) (H.ladder (1, j)) := by
        simpa [leftHalfRungs] using hj
      -- Prefix set `U_j := R_L ∪ { ladder (r, c) | c < j }`
      let U : Finset V :=
        H.regionL ∪ (Finset.univ.filter fun p : Fin 2 × Fin (2 * m + 1) => p.2.val < j.val).map
          H.ladder
      have hleave : ∀ a ∈ U, ∀ b ∉ U, H.graph.Adj a b →
          b = H.ladder (0, j) ∨ b = H.ladder (1, j) := by
        intro a ha b hb hab
        rcases Finset.mem_union.mp ha with haL | haLad
        · rcases H.cover b with hbL | hbR | hbT | ⟨⟨rb, jb⟩, rfl⟩ | rfl
          · exact absurd (Finset.mem_union_left _ hbL) hb
          · exact absurd hab (H.no_direct_LR a haL b hbR)
          · exact absurd hab (H.no_direct_LT a haL b hbT)
          · rw [SimpleGraph.adj_comm, H.ladder_adj_iff] at hab
            dsimp only at hab
            rcases hab with ⟨r', _, haEq⟩ | ⟨j', _, haEq⟩ | ⟨hjb0, _⟩ | ⟨_, haEq⟩ | ⟨_, _, haEq⟩
            · exact absurd (haEq ▸ haL) (H.ladder_notMem_L _)
            · exact absurd (haEq ▸ haL) (H.ladder_notMem_L _)
            · have hjeq : jb = j := by
                by_contra hne
                have hne' : jb.val ≠ j.val := fun h => hne (Fin.ext h)
                have hlt : jb.val < j.val := by omega
                apply hb
                exact Finset.mem_union_right _
                  (Finset.mem_map.mpr ⟨(rb, jb), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                    rfl⟩)
              subst hjeq
              fin_cases rb
              · exact Or.inl rfl
              · exact Or.inr rfl
            · exact absurd haL (Finset.disjoint_right.mp H.disjoint_LR (haEq ▸ H.attachR_mem rb))
            · exact absurd (haEq ▸ haL) H.tendril_notMem_L
          · rw [SimpleGraph.adj_comm, H.tendril_adj_iff] at hab
            rcases hab with haEq | haEq
            · exact absurd (haEq ▸ haL) (H.ladder_notMem_L _)
            · exact absurd haL (Finset.disjoint_right.mp H.disjoint_LT (haEq ▸ H.attachT_mem))
        · rcases Finset.mem_map.mp haLad with ⟨⟨ra, ja⟩, hja_mem, rfl⟩
          have hja_lt : ja.val < j.val := (Finset.mem_filter.mp hja_mem).2
          rw [H.ladder_adj_iff] at hab
          dsimp only at hab
          rcases hab with ⟨r', _, rfl⟩ | ⟨jb, hjb, rfl⟩ | ⟨_, rfl⟩ | ⟨h2m, _⟩ | ⟨_, hmEq, _⟩
          · exact absurd (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨(r', ja), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja_lt⟩,
                rfl⟩)) hb
          · by_cases hlt : jb.val < j.val
            · exact absurd (Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨(ra, jb), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                  rfl⟩)) hb
            · have hjeq : jb = j := Fin.ext (by omega)
              subst hjeq
              fin_cases ra
              · exact Or.inl rfl
              · exact Or.inr rfl
          · exact absurd (Finset.mem_union_left _ (H.attachL_mem ra)) hb
          · omega
          · omega
      have hx₁U : x₁ ∈ U := Finset.mem_union_left _ (Finset.mem_inter.mp hx₁).1
      have hx₂U : x₂ ∈ U := Finset.mem_union_left _ (Finset.mem_inter.mp hx₂).1
      have hy_notU : ∀ y, (y ∈ H.regionR ∨ y ∈ H.regionT) → y ∉ U := by
        intro y hy hyU
        rcases Finset.mem_union.mp hyU with hyL | hyLad
        · rcases hy with hyR | hyT
          · exact Finset.disjoint_left.mp H.disjoint_LR hyL hyR
          · exact Finset.disjoint_left.mp H.disjoint_LT hyL hyT
        · rcases Finset.mem_map.mp hyLad with ⟨p, _, rfl⟩
          rcases hy with hyR | hyT
          · exact H.ladder_notMem_R p hyR
          · exact H.ladder_notMem_T p hyT
      have hreach₁ : (T.deleteEdges {s(u, v)}).Reachable x₁ y₁ :=
        (SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₁).2).symm.trans
          (SimpleGraph.mem_edgeSide.mp hy₁S)
      obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, _, hx₁b₁⟩ :=
        exists_adj_leaving_of_reachable hreach₁ hx₁U (hy_notU y₁ hy₁RT)
      have hb₁_mem : b₁ ∈ S₁ := SimpleGraph.mem_edgeSide.mpr
        ((SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₁).2).trans hx₁b₁)
      have hb₁_col := hleave a₁ ha₁ b₁ hb₁ (hTle ((SimpleGraph.deleteEdges_le _) hab₁))
      have hhit₁ : H.ladder (0, j) ∈ S₁ ∨ H.ladder (1, j) ∈ S₁ := by
        rcases hb₁_col with rfl | rfl
        · exact Or.inl hb₁_mem
        · exact Or.inr hb₁_mem
      have hreach₂ : (T.deleteEdges {s(v, u)}).Reachable x₂ y₂ :=
        (SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₂).2).symm.trans
          (SimpleGraph.mem_edgeSide.mp hy₂S)
      obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, _, hx₂b₂⟩ :=
        exists_adj_leaving_of_reachable hreach₂ hx₂U (hy_notU y₂ hy₂RT)
      have hb₂_mem : b₂ ∈ S₂ := SimpleGraph.mem_edgeSide.mpr
        ((SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₂).2).trans hx₂b₂)
      have hb₂_col := hleave a₂ ha₂ b₂ hb₂ (hTle ((SimpleGraph.deleteEdges_le _) hab₂))
      have hhit₂ : H.ladder (0, j) ∈ S₂ ∨ H.ladder (1, j) ∈ S₂ := by
        rcases hb₂_col with rfl | rfl
        · exact Or.inl hb₂_mem
        · exact Or.inr hb₂_mem
      exact hedge_eq_cut hj'.2 hhit₁ hhit₂
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (H.leftHalfRungs T).card)
    have hEq : H.rungEdge j₁ = H.rungEdge j₂ :=
      (hleft_unique j₁ hj₁).trans (hleft_unique j₂ hj₂).symm
    simp only [rungEdge, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact hne (congr_arg Prod.snd (H.ladder.injective h0))
    · exact hne (congr_arg Prod.snd (H.ladder.injective h0))
  · -- Symmetric case: right region `R_R` is split; every right-half rung in `T` equals `s(u, v)`.
    obtain ⟨y₁, hy₁S, hy₁LT⟩ := H.exists_mem_regionL_or_regionT hbal
    obtain ⟨y₂, hy₂S, hy₂LT⟩ := H.exists_mem_regionL_or_regionT hbal₂
    have hright_unique : ∀ j ∈ H.rightHalfRungs T,
        H.rungEdge j = s(u, v) := by
      intro j hj
      have hj' : m < j.val ∧ T.Adj (H.ladder (0, j)) (H.ladder (1, j)) := by
        simpa [rightHalfRungs] using hj
      -- Suffix set `W_j := R_R ∪ { ladder (r, c) | j < c }`
      let W : Finset V :=
        H.regionR ∪ (Finset.univ.filter fun p : Fin 2 × Fin (2 * m + 1) => j.val < p.2.val).map
          H.ladder
      have hleave : ∀ a ∈ W, ∀ b ∉ W, H.graph.Adj a b →
          b = H.ladder (0, j) ∨ b = H.ladder (1, j) := by
        intro a ha b hb hab
        rcases Finset.mem_union.mp ha with haR | haLad
        · rcases H.cover b with hbL | hbR | hbT | ⟨⟨rb, jb⟩, rfl⟩ | rfl
          · exact absurd hab.symm (H.no_direct_LR b hbL a haR)
          · exact absurd (Finset.mem_union_left _ hbR) hb
          · exact absurd hab (H.no_direct_RT a haR b hbT)
          · rw [SimpleGraph.adj_comm, H.ladder_adj_iff] at hab
            dsimp only at hab
            rcases hab with ⟨r', _, haEq⟩ | ⟨j', _, haEq⟩ | ⟨_, haEq⟩ | ⟨hjb2m, _⟩ | ⟨_, _, haEq⟩
            · exact absurd (haEq ▸ haR) (H.ladder_notMem_R _)
            · exact absurd (haEq ▸ haR) (H.ladder_notMem_R _)
            · exact absurd haR (Finset.disjoint_left.mp H.disjoint_LR (haEq ▸ H.attachL_mem rb))
            · have hjeq : jb = j := by
                by_contra hne
                have hne' : jb.val ≠ j.val := fun h => hne (Fin.ext h)
                have hgt : j.val < jb.val := by omega
                apply hb
                exact Finset.mem_union_right _
                  (Finset.mem_map.mpr ⟨(rb, jb), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
                    rfl⟩)
              subst hjeq
              fin_cases rb
              · exact Or.inl rfl
              · exact Or.inr rfl
            · exact absurd (haEq ▸ haR) H.tendril_notMem_R
          · rw [SimpleGraph.adj_comm, H.tendril_adj_iff] at hab
            rcases hab with haEq | haEq
            · exact absurd (haEq ▸ haR) (H.ladder_notMem_R _)
            · exact absurd haR (Finset.disjoint_right.mp H.disjoint_RT (haEq ▸ H.attachT_mem))
        · rcases Finset.mem_map.mp haLad with ⟨⟨ra, ja⟩, hja_mem, rfl⟩
          have hja_gt : j.val < ja.val := (Finset.mem_filter.mp hja_mem).2
          rw [H.ladder_adj_iff] at hab
          dsimp only at hab
          rcases hab with ⟨r', _, rfl⟩ | ⟨jb, hjb, rfl⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨_, hmEq, _⟩
          · exact absurd (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨(r', ja), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja_gt⟩,
                rfl⟩)) hb
          · by_cases hgt : j.val < jb.val
            · exact absurd (Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨(ra, jb), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
                  rfl⟩)) hb
            · have hjeq : jb = j := Fin.ext (by omega)
              subst hjeq
              fin_cases ra
              · exact Or.inl rfl
              · exact Or.inr rfl
          · omega
          · exact absurd (Finset.mem_union_left _ (H.attachR_mem ra)) hb
          · omega
      have hx₁W : x₁ ∈ W := Finset.mem_union_left _ (Finset.mem_inter.mp hx₁).1
      have hx₂W : x₂ ∈ W := Finset.mem_union_left _ (Finset.mem_inter.mp hx₂).1
      have hy_notW : ∀ y, (y ∈ H.regionL ∨ y ∈ H.regionT) → y ∉ W := by
        intro y hy hyW
        rcases Finset.mem_union.mp hyW with hyR | hyLad
        · rcases hy with hyL | hyT
          · exact Finset.disjoint_left.mp H.disjoint_LR hyL hyR
          · exact Finset.disjoint_left.mp H.disjoint_RT hyR hyT
        · rcases Finset.mem_map.mp hyLad with ⟨p, _, rfl⟩
          rcases hy with hyL | hyT
          · exact H.ladder_notMem_L p hyL
          · exact H.ladder_notMem_T p hyT
      have hreach₁ : (T.deleteEdges {s(u, v)}).Reachable x₁ y₁ :=
        (SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₁).2).symm.trans
          (SimpleGraph.mem_edgeSide.mp hy₁S)
      obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, _, hx₁b₁⟩ :=
        exists_adj_leaving_of_reachable hreach₁ hx₁W (hy_notW y₁ hy₁LT)
      have hb₁_mem : b₁ ∈ S₁ := SimpleGraph.mem_edgeSide.mpr
        ((SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₁).2).trans hx₁b₁)
      have hb₁_col := hleave a₁ ha₁ b₁ hb₁ (hTle ((SimpleGraph.deleteEdges_le _) hab₁))
      have hhit₁ : H.ladder (0, j) ∈ S₁ ∨ H.ladder (1, j) ∈ S₁ := by
        rcases hb₁_col with rfl | rfl
        · exact Or.inl hb₁_mem
        · exact Or.inr hb₁_mem
      have hreach₂ : (T.deleteEdges {s(v, u)}).Reachable x₂ y₂ :=
        (SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₂).2).symm.trans
          (SimpleGraph.mem_edgeSide.mp hy₂S)
      obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, _, hx₂b₂⟩ :=
        exists_adj_leaving_of_reachable hreach₂ hx₂W (hy_notW y₂ hy₂LT)
      have hb₂_mem : b₂ ∈ S₂ := SimpleGraph.mem_edgeSide.mpr
        ((SimpleGraph.mem_edgeSide.mp (Finset.mem_inter.mp hx₂).2).trans hx₂b₂)
      have hb₂_col := hleave a₂ ha₂ b₂ hb₂ (hTle ((SimpleGraph.deleteEdges_le _) hab₂))
      have hhit₂ : H.ladder (0, j) ∈ S₂ ∨ H.ladder (1, j) ∈ S₂ := by
        rcases hb₂_col with rfl | rfl
        · exact Or.inl hb₂_mem
        · exact Or.inr hb₂_mem
      exact hedge_eq_cut hj'.2 hhit₁ hhit₂
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (H.rightHalfRungs T).card)
    have hEq : H.rungEdge j₁ = H.rungEdge j₂ :=
      (hright_unique j₁ hj₁).trans (hright_unique j₂ hj₂).symm
    simp only [rungEdge, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact hne (congr_arg Prod.snd (H.ladder.injective h0))
    · exact hne (congr_arg Prod.snd (H.ladder.injective h0))

end TwoRungsObstruction

section FewRungsProbBound

private noncomputable def halfRungs (offset : ℕ) (T : SimpleGraph V) :
    Finset (Fin (2 * m + 1)) := by
  classical
  exact Finset.univ.filter fun j =>
    offset ≤ j.val ∧ j.val < offset + m ∧ T.Adj (H.ladder (0, j)) (H.ladder (1, j))

/-- Helper bound for one half of the ladder (either left offset `0` or right offset `m + 1`):
the probability that a uniform spanning tree contains at most `1` rung in that half is at most
`(8 / 9) ^ (m / 2)`. -/
private theorem prob_half_rungs_le_one (offset : ℕ)
    (hoff : offset = 0 ∨ offset = m + 1) :
    (#((simpleSpanningTrees H.graph).filter fun T => (H.halfRungs offset T).card ≤ 1) : ℝ) ≤
      ((8 : ℝ) / 9) ^ (m / 2) * (#(simpleSpanningTrees H.graph) : ℝ) := by
  classical
  have hm := H.m_pos
  let ends := simpleGraphEnds H.graph
  have hconn' : (Cslib.Multigraph.toSimpleGraph ends).Connected := by
    rw [toSimpleGraph_simpleGraphEnds]; exact H.connected
  -- Build the `m / 2` disjoint pairs of rungs at columns `offset + 2*i` and `offset + 2*i + 1`.
  let col1 (i : Fin (m / 2)) : Fin (2 * m + 1) := ⟨offset + 2 * i.val, by omega⟩
  let col2 (i : Fin (m / 2)) : Fin (2 * m + 1) := ⟨offset + 2 * i.val + 1, by omega⟩
  let e1 (i : Fin (m / 2)) : H.graph.edgeSet :=
    ⟨H.rungEdge (col1 i), H.graph.mem_edgeSet.mpr (H.rung_adj (col1 i))⟩
  let e2 (i : Fin (m / 2)) : H.graph.edgeSet :=
    ⟨H.rungEdge (col2 i), H.graph.mem_edgeSet.mpr (H.rung_adj (col2 i))⟩
  let pairs : Fin (m / 2) → (H.graph.edgeSet × V × V) × (H.graph.edgeSet × V × V) := fun i =>
    ((e1 i, H.ladder (0, col1 i), H.ladder (1, col1 i)),
     (e2 i, H.ladder (0, col2 i), H.ladder (1, col2 i)))
  have hcol_ne_m : ∀ (i : Fin (m / 2)), (col1 i).val ≠ m ∧ (col2 i).val ≠ m := by
    intro i; rcases hoff with rfl | rfl <;> constructor <;> simp [col1, col2] <;> omega
  have hbound := card_spanningTrees_no_disjoint_pair_le (m / 2) ends hconn' pairs
    (fun i => ⟨rfl, rfl⟩)
    (fun i => by
      constructor
      · rw [multigraphDeg_simpleGraphEnds, H.degree_ladder_eq_three 0 (col1 i) (hcol_ne_m i).1]
      · rw [multigraphDeg_simpleGraphEnds, H.degree_ladder_eq_three 0 (col2 i) (hcol_ne_m i).2])
    (fun p q h => by
      cases p with | mk pi pj =>
      cases q with | mk qi qj =>
      fin_cases pj <;> fin_cases qj <;>
        (dsimp [pairs, col1, col2] at h;
         have hinj := H.ladder.injective h;
         have h1 := congr_arg Prod.fst hinj;
         have h2 := congr_arg (fun x => x.2.val) hinj;
         dsimp at h1 h2;
         first
         | exact absurd h1 (by decide)
         | omega
         | (have : pi = qi := Fin.ext (by omega); subst this; rfl)))
  -- Any spanning tree with `≤ 1` rung in `[offset, offset + m)` cannot contain both rungs of
  -- any pair `(e1 i, e2 i)`.
  have hcard_eq : #(multigraphSpanningTrees ends) = #(simpleSpanningTrees H.graph) := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (multigraphSpanningTreesEquivSimple H.graph)
  have hcard_le :
      #((simpleSpanningTrees H.graph).filter fun T => (H.halfRungs offset T).card ≤ 1) ≤
      #((multigraphSpanningTrees ends).filter fun F =>
          ∀ i : Fin (m / 2), ¬((pairs i).1.1 ∈ F ∧ (pairs i).2.1 ∈ F)) := by
    refine Finset.card_le_card_of_injOn
      (fun T =>
        if hT : T ∈ simpleSpanningTrees H.graph then
          ((multigraphSpanningTreesEquivSimple H.graph).symm ⟨T, hT⟩).1
        else ∅) ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTst, hTcard⟩
      simp only [Finset.mem_coe, Finset.mem_filter, hTst, ↓reduceDIte]
      set F := ((multigraphSpanningTreesEquivSimple H.graph).symm ⟨T, hTst⟩).1
      have hFmem : F ∈ multigraphSpanningTrees ends :=
        ((multigraphSpanningTreesEquivSimple H.graph).symm ⟨T, hTst⟩).2
      have hTeq : SimpleGraph.fromEdgeSet (Subtype.val '' (F : Set H.graph.edgeSet)) = T := by
        rw [← multigraphSpanningTreesEquivSimple_apply_val H.graph
          ((multigraphSpanningTreesEquivSimple H.graph).symm ⟨T, hTst⟩)]
        exact congr_arg Subtype.val
          ((multigraphSpanningTreesEquivSimple H.graph).apply_symm_apply ⟨T, hTst⟩)
      refine ⟨hFmem, fun i ⟨h1, h2⟩ => ?_⟩
      have hadj1 : T.Adj (H.ladder (0, col1 i)) (H.ladder (1, col1 i)) := by
        rw [← T.mem_edgeSet, ← hTeq, (mem_multigraphSpanningTrees.mp hFmem).edgeSet_fromEdgeSet]
        exact ⟨e1 i, h1, rfl⟩
      have hadj2 : T.Adj (H.ladder (0, col2 i)) (H.ladder (1, col2 i)) := by
        rw [← T.mem_edgeSet, ← hTeq, (mem_multigraphSpanningTrees.mp hFmem).edgeSet_fromEdgeSet]
        exact ⟨e2 i, h2, rfl⟩
      have hmem1 : col1 i ∈ H.halfRungs offset T := by
        rw [halfRungs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [col1], by simp [col1]; omega, hadj1⟩
      have hmem2 : col2 i ∈ H.halfRungs offset T := by
        rw [halfRungs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [col2]; omega, by simp [col2]; omega, hadj2⟩
      have hne_col : col1 i ≠ col2 i := fun h => by
        have := congr_arg Fin.val h; simp [col1, col2] at this
      have htwo : 2 ≤ (H.halfRungs offset T).card :=
        Finset.one_lt_card.mpr ⟨col1 i, hmem1, col2 i, hmem2, hne_col⟩
      omega
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 := (Finset.mem_filter.mp hT₁).1
      have h2 := (Finset.mem_filter.mp hT₂).1
      simp only [h1, h2, ↓reduceDIte] at hEq
      have h := (multigraphSpanningTreesEquivSimple H.graph).symm.injective (Subtype.ext hEq)
      exact congr_arg Subtype.val h
  rw [← hcard_eq]
  exact le_trans (Nat.cast_le.mpr hcard_le) hbound

/-- **Lemma 6 (`lem:few-rungs-rare`)**: For a uniform spanning tree `T` of `H_m`,
`ℙ[|R_T^L| ≤ 1 ∨ |R_T^R| ≤ 1] ≤ 2 (8/9)^⌊m/2⌋`. -/
theorem prob_few_rungs_le :
    ((simpleUniformSpanningTreePMF H.connected).toOuterMeasure
      {T : SimpleGraph V | (H.leftHalfRungs T).card ≤ 1 ∨ (H.rightHalfRungs T).card ≤ 1}).toReal ≤
      2 * ((8 : ℝ) / 9) ^ (m / 2) := by
  classical
  have hL := H.prob_half_rungs_le_one 0 (Or.inl rfl)
  have hR := H.prob_half_rungs_le_one (m + 1) (Or.inr rfl)
  have hL_eq : ∀ T : SimpleGraph V, H.halfRungs 0 T = H.leftHalfRungs T := by
    intro T; ext j; simp [halfRungs, leftHalfRungs]
  have hR_eq : ∀ T : SimpleGraph V, H.halfRungs (m + 1) T = H.rightHalfRungs T := by
    intro T; ext j
    simp only [halfRungs, rightHalfRungs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by omega, ?_⟩
    · exact h2.2
    · exact ⟨by omega, h2⟩
  simp_rw [hL_eq] at hL
  simp_rw [hR_eq] at hR
  set E_or : Finset (SimpleGraph V) :=
    (simpleSpanningTrees H.graph).filter fun T =>
      (H.leftHalfRungs T).card ≤ 1 ∨ (H.rightHalfRungs T).card ≤ 1
  have hsub_union : E_or ⊆
      ((simpleSpanningTrees H.graph).filter fun T => (H.leftHalfRungs T).card ≤ 1) ∪
      ((simpleSpanningTrees H.graph).filter fun T => (H.rightHalfRungs T).card ≤ 1) := by
    intro T hT
    simp only [E_or, Finset.mem_filter, Finset.mem_union] at hT ⊢
    rcases hT.2 with h1 | h2
    · exact Or.inl ⟨hT.1, h1⟩
    · exact Or.inr ⟨hT.1, h2⟩
  have hcard_union :
      (#E_or : ℝ) ≤ 2 * ((8 : ℝ) / 9) ^ (m / 2) * (#(simpleSpanningTrees H.graph) : ℝ) := by
    have h1 : #E_or ≤
        #((simpleSpanningTrees H.graph).filter fun T => (H.leftHalfRungs T).card ≤ 1) +
        #((simpleSpanningTrees H.graph).filter fun T => (H.rightHalfRungs T).card ≤ 1) :=
      (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
    have h1' : (#E_or : ℝ) ≤
        (#((simpleSpanningTrees H.graph).filter fun T => (H.leftHalfRungs T).card ≤ 1) : ℝ) +
        (#((simpleSpanningTrees H.graph).filter fun T => (H.rightHalfRungs T).card ≤ 1) : ℝ) := by
      exact_mod_cast h1
    linarith
  have htot_pos : (0 : ℝ) < (#(simpleSpanningTrees H.graph) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (simpleSpanningTrees_nonempty H.connected))
  have heval :
      ((simpleUniformSpanningTreePMF H.connected).toOuterMeasure
          {T : SimpleGraph V |
            (H.leftHalfRungs T).card ≤ 1 ∨ (H.rightHalfRungs T).card ≤ 1}).toReal =
        (#E_or : ℝ) / (#(simpleSpanningTrees H.graph) : ℝ) := by
    rw [simpleUniformSpanningTreePMF_toOuterMeasure_toReal]
    congr 2
  rw [heval, div_le_iff₀ htot_pos]
  exact hcard_union

/-- **Corollary 7 (`cor:no-balanced-cut`)**: For a uniform spanning tree `T` of `H_m`,
`ℙ[T admits an ε-balanced cut] ≤ 2 (8/9)^⌊m/2⌋`. -/
theorem prob_admitsEpsBalancedCut_le :
    ((simpleUniformSpanningTreePMF H.connected).toOuterMeasure
      {T : SimpleGraph V | H.AdmitsEpsBalancedCut T}).toReal ≤
      2 * ((8 : ℝ) / 9) ^ (m / 2) := by
  classical
  set p := simpleUniformSpanningTreePMF H.connected
  have hle : p.toOuterMeasure {T : SimpleGraph V | H.AdmitsEpsBalancedCut T} ≤
      p.toOuterMeasure
        {T : SimpleGraph V | (H.leftHalfRungs T).card ≤ 1 ∨ (H.rightHalfRungs T).card ≤ 1} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum (fun T => ?_)
    by_cases hmem : T ∈ simpleSpanningTrees H.graph
    · by_cases hcut : H.AdmitsEpsBalancedCut T
      · have hT := mem_simpleSpanningTrees.mp hmem
        have hfew : (H.leftHalfRungs T).card ≤ 1 ∨ (H.rightHalfRungs T).card ≤ 1 := by
          by_contra h
          push Not at h
          exact H.not_admitsEpsBalancedCut_of_two_rungs hT.1 hT.2 (by omega) (by omega) hcut
        simp [Set.indicator_of_mem, hcut, hfew]
      · simp [Set.indicator_of_notMem, hcut]
    · have hp0 : p T = 0 := by rw [simpleUniformSpanningTreePMF_apply]; simp [hmem]
      simp [Set.indicator, hp0]
  have hne_top :
      p.toOuterMeasure
        {T : SimpleGraph V | (H.leftHalfRungs T).card ≤ 1 ∨ (H.rightHalfRungs T).card ≤ 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc p.toOuterMeasure _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by rw [PMF.toOuterMeasure_apply]; simpa only [Set.indicator_univ] using p.tsum_coe
  exact le_trans (ENNReal.toReal_mono hne_top hle) H.prob_few_rungs_le

end FewRungsProbBound

end HighwayGraph

end HighwayDefinition

end Papers.arxiv_2606_01333
