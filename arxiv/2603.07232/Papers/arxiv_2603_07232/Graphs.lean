/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Ummer Mushtaq, Leonardo de
   Lima, "On distance integral and distance Laplacian integral graphs", arXiv:2603.07232,
   https://arxiv.org/abs/2603.07232. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07232/README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.GroupTheory.Quotient.SurfaceRACG
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Graph Constructions, Connectivity, Distances, and Transmissions for `arXiv:2603.07232`

This module defines the four finite simple graph families studied in Pirzada–Mushtaq–de Lima
(`arXiv:2603.07232`, "On distance integral and distance Laplacian integral graphs") on canonical
`SimpleGraph` carriers and establishes their connectivity, all-pairs shortest-path distances, and
vertex transmissions:

1. **Generalized wheel graphs** `W_{m,n} = \overline{K_m} \nabla C_n` (`generalizedWheelGraph`).
2. **Extended generalized wheel graphs** `EGW(a, m, n) = a\overline{K_m} \nabla C_n`
   (`extendedGeneralizedWheelGraph`), together with the canonical graph isomorphism
   `EGW(a, m, n) \simeq_g W_{am, n}` (`extendedGeneralizedWheelIso`).
3. **Complete-bipartite–cycle joins** `K_{p,p} \nabla C_n` (`bipartiteCycleJoinGraph`).
4. **Dumbbell graphs of generalized wheels** `\mathbf{DB}(W_{m,n})` (`dumbbellWheelGraph`),
   formed by taking two disjoint copies of `W_{m,n}` and adding a matching between their
   corresponding `m`-vertex independent sets.

## Main declarations

- `Papers.arxiv_2603_07232.generalizedWheelGraph`
- `Papers.arxiv_2603_07232.extendedGeneralizedWheelGraph`,
  `Papers.arxiv_2603_07232.extendedGeneralizedWheelIso`
- `Papers.arxiv_2603_07232.bipartiteCycleJoinGraph`
- `Papers.arxiv_2603_07232.dumbbellWheelGraph`
- `Papers.arxiv_2603_07232.connected_join`, `Papers.arxiv_2603_07232.dist_join`
- Connectivity, exact `dist`, and exact `transmission` theorems for all four graph families.

## Source correspondence

Corresponds to Section 1 (definitions of `W_{m,n}` and `DB(W_{m,n})`), Section 2 (distance
matrices of `W_{m,n}`, `EGW(a, m, n)`, `K_{p,p} \nabla C_n`, and `DB(W_{m,n})`), and Section 3
(transmissions of `DB(W_{m,n})`) of `main_after_referee.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2603_07232

/-! ### 1. General Join Connectivity and Distance Formula -/

section JoinMetric

variable {V W : Type*}

/-- The complete join of two nonempty simple graphs is connected. -/
theorem connected_join [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rcases x with u | w <;> rcases y with u' | w'
  · exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl_inr u w₀))
      (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inr_inl w₀ u'))
  · exact SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl_inr u w')
  · exact SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inr_inl w u')
  · exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inr_inl w v₀))
      (SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl_inr v₀ w'))

/-- Two distinct non-adjacent vertices in the join of two nonempty simple graphs have extended
distance `2`. -/
theorem edist_join_of_ne_of_not_adj [Nonempty V] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) {x y : V ⊕ W} (hxy : x ≠ y) (hadj : ¬ (G.join H).Adj x y) :
    (G.join H).edist x y = 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hcomm : ((G.join H).commonNeighbors x y).Nonempty := by
    rcases x with u | w <;> rcases y with u' | w'
    · refine ⟨.inr w₀, ?_⟩
      rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨by simp, by simp⟩
    · exact absurd (SimpleGraph.join_adj_inl_inr u w') hadj
    · exact absurd (SimpleGraph.join_adj_inr_inl w u') hadj
    · refine ⟨.inl v₀, ?_⟩
      rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨by simp, by simp⟩
  exact SimpleGraph.edist_eq_two_iff.mpr ⟨hxy, hadj, hcomm⟩

/-- Every pair of vertices in the join of two nonempty simple graphs has distance `0`, `1`, or
`2`. -/
theorem dist_join [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq (V ⊕ W)] [DecidableRel (G.join H).Adj] (x y : V ⊕ W) :
    (G.join H).dist x y = if x = y then 0 else if (G.join H).Adj x y then 1 else 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : (G.join H).Adj x y
    · simp [hxy, hadj]
    · simp only [hxy, ↓reduceIte, hadj]
      have hcoe : ((G.join H).dist x y : ℕ∞) = 2 :=
        (SimpleGraph.Reachable.coe_dist_eq_edist ((connected_join G H) x y)).trans
          (edist_join_of_ne_of_not_adj G H hxy hadj)
      exact_mod_cast hcoe

end JoinMetric

/-! ### 2. Generalized Wheel Graphs `W_{m,n} = \overline{K_m} \nabla C_n` -/

section GeneralizedWheel

/-- The generalized wheel graph `W_{m,n} = \overline{K_m} \nabla C_n` on `Fin m ⊕ Fin n`. -/
def generalizedWheelGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) :=
  (⊥ : SimpleGraph (Fin m)).join (SimpleGraph.cycleGraph n)

theorem generalizedWheelGraph_def (m n : ℕ) :
    generalizedWheelGraph m n = (⊥ : SimpleGraph (Fin m)).join (SimpleGraph.cycleGraph n) := rfl

instance instDecidableRelGeneralizedWheelGraphAdj (m n : ℕ) :
    DecidableRel (generalizedWheelGraph m n).Adj :=
  SimpleGraph.instDecidableRelJoinAdj (⊥ : SimpleGraph (Fin m)) (SimpleGraph.cycleGraph n)

@[simp]
theorem generalizedWheelGraph_adj_inl_inl (m n : ℕ) (i j : Fin m) :
    ¬ (generalizedWheelGraph m n).Adj (.inl i) (.inl j) := by
  simp [generalizedWheelGraph_def]

@[simp]
theorem generalizedWheelGraph_adj_inl_inr (m n : ℕ) (i : Fin m) (j : Fin n) :
    (generalizedWheelGraph m n).Adj (.inl i) (.inr j) := by
  simp [generalizedWheelGraph_def]

@[simp]
theorem generalizedWheelGraph_adj_inr_inl (m n : ℕ) (j : Fin n) (i : Fin m) :
    (generalizedWheelGraph m n).Adj (.inr j) (.inl i) := by
  simp [generalizedWheelGraph_def]

@[simp, grind =]
theorem generalizedWheelGraph_adj_inr_inr (m n : ℕ) (u v : Fin n) :
    (generalizedWheelGraph m n).Adj (.inr u) (.inr v) ↔ (SimpleGraph.cycleGraph n).Adj u v :=
  Iff.rfl

/-- `W_{m,n}` is connected whenever `1 ≤ m` and `1 ≤ n`. -/
theorem connected_generalizedWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (generalizedWheelGraph m n).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact connected_join _ _

/-- Exact all-pairs shortest-path distance in `W_{m,n}` when `1 ≤ m` and `1 ≤ n`. -/
theorem dist_generalizedWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x y : Fin m ⊕ Fin n) :
    (generalizedWheelGraph m n).dist x y =
      if x = y then 0 else if (generalizedWheelGraph m n).Adj x y then 1 else 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact dist_join _ _ x y

/-- Every vertex in the independent set `\overline{K_m}` of `W_{m,n}` has transmission
`2 * (m - 1) + n` when `1 ≤ m` and `1 ≤ n`. -/
theorem transmission_generalizedWheelGraph_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Fin m) :
    (generalizedWheelGraph m n).transmission (.inl i) = 2 * (m - 1) + n := by
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have h1 : ∑ j : Fin m, (generalizedWheelGraph m n).dist (.inl i) (.inl j) = 2 * (m - 1) := by
    have hterm : ∀ j : Fin m,
        (generalizedWheelGraph m n).dist (.inl i) (.inl j) = if i = j then 0 else 2 := fun j ↦ by
      rw [dist_generalizedWheelGraph hm hn]
      simp [Sum.inl.injEq]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      smul_eq_mul]
    have hcard : (Finset.univ.filter fun j : Fin m ↦ ¬ i = j).card = m - 1 := by
      have hf : (Finset.univ.filter fun j : Fin m ↦ ¬ i = j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard, mul_comm]
  have h2 : ∑ j : Fin n, (generalizedWheelGraph m n).dist (.inl i) (.inr j) = n := by
    have hterm : ∀ j : Fin n, (generalizedWheelGraph m n).dist (.inl i) (.inr j) = 1 := fun j ↦ by
      rw [dist_generalizedWheelGraph hm hn]; simp
    simp [hterm]
  rw [h1, h2]

private lemma sum_dist_cycle_in_join {V : Type*} [Nonempty V] (G : SimpleGraph V)
    {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    ∑ v : Fin n, (G.join (SimpleGraph.cycleGraph n)).dist (.inr u) (.inr v) = 2 * n - 4 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hterm : ∀ v : Fin n, (G.join (SimpleGraph.cycleGraph n)).dist (.inr u) (.inr v) =
      if u = v then 0 else if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2 := fun v ↦ by
    rw [dist_join]; simp [Sum.inr.injEq]
  simp_rw [hterm]
  have hu : ∑ v : Fin n, (if u = v then 0 else
        if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2) =
      ∑ v ∈ Finset.univ.erase u,
        (if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [(Finset.mem_erase.mp hv).1.symm]
  rw [hu]
  let nbr := (SimpleGraph.cycleGraph n).neighborFinset u
  have hnbr_sub : nbr ⊆ Finset.univ.erase u := by
    intro v hv
    have hadj : (SimpleGraph.cycleGraph n).Adj u v :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    exact Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ v⟩
  have hnbr_card : nbr.card = 2 := by
    obtain ⟨m₀, rfl⟩ : ∃ m₀, n = m₀ + 3 := ⟨n - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  have hsplit := Finset.sum_sdiff hnbr_sub (f := fun v ↦
    if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2)
  have h1 : ∑ v ∈ nbr, (if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2) = 2 := by
    have hcongr : ∑ v ∈ nbr, (if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2) =
        ∑ _v ∈ nbr, 1 := Finset.sum_congr rfl fun v hv ↦ by
      simp [(SimpleGraph.mem_neighborFinset _ _ _).mp hv]
    rw [hcongr, Finset.sum_const, hnbr_card, smul_eq_mul, mul_one]
  have h2 : ∑ v ∈ (Finset.univ.erase u) \ nbr,
      (if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2) = 2 * (n - 3) := by
    have hcongr : ∑ v ∈ (Finset.univ.erase u) \ nbr,
          (if (SimpleGraph.cycleGraph n).Adj u v then 1 else 2) =
        ∑ _v ∈ (Finset.univ.erase u) \ nbr, 2 := Finset.sum_congr rfl fun v hv ↦ by
      have hnot : ¬ (SimpleGraph.cycleGraph n).Adj u v := fun hadj ↦
        (Finset.mem_sdiff.mp hv).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
      simp [hnot]
    rw [hcongr, Finset.sum_const, Finset.card_sdiff_of_subset hnbr_sub,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      hnbr_card, smul_eq_mul]
    omega
  rw [← hsplit, h1, h2]
  omega

/-- Every vertex in the cycle `C_n` of `W_{m,n}` has transmission `m + 2 * n - 4` when `1 ≤ m` and
`3 ≤ n`. -/
theorem transmission_generalizedWheelGraph_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (u : Fin n) :
    (generalizedWheelGraph m n).transmission (.inr u) = m + 2 * n - 4 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin m, (generalizedWheelGraph m n).dist (.inr u) (.inl i) = m := by
    have hterm : ∀ i : Fin m, (generalizedWheelGraph m n).dist (.inr u) (.inl i) = 1 := fun i ↦ by
      rw [dist_generalizedWheelGraph hm (by omega)]; simp
    simp [hterm]
  have h2 : ∑ v : Fin n, (generalizedWheelGraph m n).dist (.inr u) (.inr v) = 2 * n - 4 :=
    sum_dist_cycle_in_join (⊥ : SimpleGraph (Fin m)) hn u
  rw [h1, h2]
  omega

end GeneralizedWheel

/-! ### 3. Extended Generalized Wheel Graphs `EGW(a,m,n) = a\overline{K_m} \nabla C_n` -/

section ExtendedGeneralizedWheel

/-- The extended generalized wheel graph `EGW(a, m, n) = a\overline{K_m} \nabla C_n`, modeled
directly as the join of `a` disjoint copies of `\overline{K_m}` (via `SimpleGraph.sigmaGraph`)
with `cycleGraph n`. -/
def extendedGeneralizedWheelGraph (a m n : ℕ) : SimpleGraph ((Σ _ : Fin a, Fin m) ⊕ Fin n) :=
  (SimpleGraph.sigmaGraph fun _ : Fin a ↦ (⊥ : SimpleGraph (Fin m))).join
    (SimpleGraph.cycleGraph n)

theorem extendedGeneralizedWheelGraph_def (a m n : ℕ) :
    extendedGeneralizedWheelGraph a m n =
      (SimpleGraph.sigmaGraph fun _ : Fin a ↦ (⊥ : SimpleGraph (Fin m))).join
        (SimpleGraph.cycleGraph n) := rfl

instance instDecidableRelExtendedGeneralizedWheelGraphAdj (a m n : ℕ) :
    DecidableRel (extendedGeneralizedWheelGraph a m n).Adj := fun x y ↦ by
  rcases x with ⟨i, u⟩ | u <;> rcases y with ⟨j, v⟩ | v
  · exact isFalse fun h ↦
      let ⟨_, hadj⟩ := (SimpleGraph.sigmaGraph_def _ _ _).mp h
      hadj
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable ((SimpleGraph.cycleGraph n).Adj u v))

/-- Canonical graph isomorphism `EGW(a, m, n) \simeq_g W_{am, n}`. -/
def extendedGeneralizedWheelIso (a m n : ℕ) :
    extendedGeneralizedWheelGraph a m n ≃g generalizedWheelGraph (a * m) n where
  toEquiv := ((Equiv.sigmaEquivProd (Fin a) (Fin m)).trans finProdFinEquiv).sumCongr
    (Equiv.refl (Fin n))
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩ | u <;> rcases y with ⟨j, v⟩ | v
    · constructor
      · intro h
        exact absurd h (generalizedWheelGraph_adj_inl_inl (a * m) n _ _)
      · intro h
        exact False.elim ((SimpleGraph.sigmaGraph_def _ _ _).mp h).2
    · exact iff_of_true (generalizedWheelGraph_adj_inl_inr (a * m) n _ v)
        (SimpleGraph.join_adj_inl_inr _ _)
    · exact iff_of_true (generalizedWheelGraph_adj_inr_inl (a * m) n u _)
        (SimpleGraph.join_adj_inr_inl _ _)
    · rfl

/-- `EGW(a, m, n)` is connected whenever `1 ≤ a`, `1 ≤ m`, and `1 ≤ n`. -/
theorem connected_extendedGeneralizedWheelGraph {a m n : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hn : 1 ≤ n) : (extendedGeneralizedWheelGraph a m n).Connected := by
  have : Nonempty (Σ _ : Fin a, Fin m) := ⟨⟨⟨0, ha⟩, ⟨0, hm⟩⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact connected_join _ _

/-- Exact all-pairs shortest-path distance in `EGW(a, m, n)` when `1 ≤ a`, `1 ≤ m`, `1 ≤ n`. -/
theorem dist_extendedGeneralizedWheelGraph {a m n : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x y : (Σ _ : Fin a, Fin m) ⊕ Fin n) :
    (extendedGeneralizedWheelGraph a m n).dist x y =
      if x = y then 0 else if (extendedGeneralizedWheelGraph a m n).Adj x y then 1 else 2 := by
  have : Nonempty (Σ _ : Fin a, Fin m) := ⟨⟨⟨0, ha⟩, ⟨0, hm⟩⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : (extendedGeneralizedWheelGraph a m n).Adj x y
    · simp [hxy, hadj]
    · simp only [hxy, ↓reduceIte, hadj]
      have hcoe : ((extendedGeneralizedWheelGraph a m n).dist x y : ℕ∞) = 2 :=
        (SimpleGraph.Reachable.coe_dist_eq_edist
            ((connected_extendedGeneralizedWheelGraph ha hm hn) x y)).trans
          (edist_join_of_ne_of_not_adj _ _ hxy hadj)
      exact_mod_cast hcoe

/-- Every vertex in `a\overline{K_m}` of `EGW(a, m, n)` has transmission `2 * (a * m - 1) + n`
when `1 ≤ a`, `1 ≤ m`, and `1 ≤ n`. -/
theorem transmission_extendedGeneralizedWheelGraph_inl {a m n : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (x : Σ _ : Fin a, Fin m) :
    (extendedGeneralizedWheelGraph a m n).transmission (.inl x) = 2 * (a * m - 1) + n := by
  rw [← (extendedGeneralizedWheelIso a m n).transmission_eq (.inl x)]
  exact transmission_generalizedWheelGraph_inl (Nat.mul_pos ha hm) hn _

/-- Every vertex in `C_n` of `EGW(a, m, n)` has transmission `a * m + 2 * n - 4` when `1 ≤ a`,
`1 ≤ m`, and `3 ≤ n`. -/
theorem transmission_extendedGeneralizedWheelGraph_inr {a m n : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hn : 3 ≤ n) (u : Fin n) :
    (extendedGeneralizedWheelGraph a m n).transmission (.inr u) = a * m + 2 * n - 4 := by
  rw [← (extendedGeneralizedWheelIso a m n).transmission_eq (.inr u)]
  exact transmission_generalizedWheelGraph_inr (Nat.mul_pos ha hm) hn u

end ExtendedGeneralizedWheel

/-! ### 4. Complete-Bipartite–Cycle Joins `K_{p,p} \nabla C_n` -/

section BipartiteCycleJoin

/-- The join graph `K_{p,p} \nabla C_n` on `(Fin p ⊕ Fin p) ⊕ Fin n`. -/
def bipartiteCycleJoinGraph (p n : ℕ) : SimpleGraph ((Fin p ⊕ Fin p) ⊕ Fin n) :=
  (completeBipartiteGraph (Fin p) (Fin p)).join (SimpleGraph.cycleGraph n)

theorem bipartiteCycleJoinGraph_def (p n : ℕ) :
    bipartiteCycleJoinGraph p n =
      (completeBipartiteGraph (Fin p) (Fin p)).join (SimpleGraph.cycleGraph n) := rfl

instance instDecidableRelBipartiteCycleJoinGraphAdj (p n : ℕ) :
    DecidableRel (bipartiteCycleJoinGraph p n).Adj := fun x y ↦ by
  rcases x with (i | i) | u <;> rcases y with (j | j) | v
  · exact isFalse (by simp [bipartiteCycleJoinGraph_def])
  · exact isTrue (by simp [bipartiteCycleJoinGraph_def])
  · exact isTrue trivial
  · exact isTrue (by simp [bipartiteCycleJoinGraph_def])
  · exact isFalse (by simp [bipartiteCycleJoinGraph_def])
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable ((SimpleGraph.cycleGraph n).Adj u v))

@[simp]
theorem bipartiteCycleJoinGraph_adj_inl_inl_inl_inl (p n : ℕ) (i j : Fin p) :
    ¬ (bipartiteCycleJoinGraph p n).Adj (.inl (.inl i)) (.inl (.inl j)) := by
  simp [bipartiteCycleJoinGraph_def]

@[simp]
theorem bipartiteCycleJoinGraph_adj_inl_inr_inl_inr (p n : ℕ) (i j : Fin p) :
    ¬ (bipartiteCycleJoinGraph p n).Adj (.inl (.inr i)) (.inl (.inr j)) := by
  simp [bipartiteCycleJoinGraph_def]

@[simp]
theorem bipartiteCycleJoinGraph_adj_inl_inl_inl_inr (p n : ℕ) (i j : Fin p) :
    (bipartiteCycleJoinGraph p n).Adj (.inl (.inl i)) (.inl (.inr j)) := by
  simp [bipartiteCycleJoinGraph_def]

@[simp]
theorem bipartiteCycleJoinGraph_adj_inl_inr_inl_inl (p n : ℕ) (i j : Fin p) :
    (bipartiteCycleJoinGraph p n).Adj (.inl (.inr i)) (.inl (.inl j)) := by
  simp [bipartiteCycleJoinGraph_def]

@[simp]
theorem bipartiteCycleJoinGraph_adj_inl_inr (p n : ℕ) (x : Fin p ⊕ Fin p) (u : Fin n) :
    (bipartiteCycleJoinGraph p n).Adj (.inl x) (.inr u) := by
  simp [bipartiteCycleJoinGraph_def]

@[simp]
theorem bipartiteCycleJoinGraph_adj_inr_inl (p n : ℕ) (u : Fin n) (x : Fin p ⊕ Fin p) :
    (bipartiteCycleJoinGraph p n).Adj (.inr u) (.inl x) := by
  simp [bipartiteCycleJoinGraph_def]

@[simp, grind =]
theorem bipartiteCycleJoinGraph_adj_inr_inr (p n : ℕ) (u v : Fin n) :
    (bipartiteCycleJoinGraph p n).Adj (.inr u) (.inr v) ↔ (SimpleGraph.cycleGraph n).Adj u v :=
  Iff.rfl

/-- `K_{p,p} \nabla C_n` is connected whenever `1 ≤ p` and `1 ≤ n`. -/
theorem connected_bipartiteCycleJoinGraph {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (bipartiteCycleJoinGraph p n).Connected := by
  have : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0, hp⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact connected_join _ _

/-- Exact all-pairs shortest-path distance in `K_{p,p} \nabla C_n` when `1 ≤ p` and `1 ≤ n`. -/
theorem dist_bipartiteCycleJoinGraph {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (x y : (Fin p ⊕ Fin p) ⊕ Fin n) :
    (bipartiteCycleJoinGraph p n).dist x y =
      if x = y then 0 else if (bipartiteCycleJoinGraph p n).Adj x y then 1 else 2 := by
  have : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0, hp⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : (bipartiteCycleJoinGraph p n).Adj x y
    · simp [hxy, hadj]
    · simp only [hxy, ↓reduceIte, hadj]
      have hcoe : ((bipartiteCycleJoinGraph p n).dist x y : ℕ∞) = 2 :=
        (SimpleGraph.Reachable.coe_dist_eq_edist
            ((connected_bipartiteCycleJoinGraph hp hn) x y)).trans
          (edist_join_of_ne_of_not_adj _ _ hxy hadj)
      exact_mod_cast hcoe

private lemma sum_dist_same_part_bipartite {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (f : Fin p → Fin p ⊕ Fin p) (hf : Function.Injective f)
    (hnadj : ∀ i j : Fin p, ¬ (bipartiteCycleJoinGraph p n).Adj (.inl (f i)) (.inl (f j)))
    (i : Fin p) :
    ∑ j : Fin p, (bipartiteCycleJoinGraph p n).dist (.inl (f i)) (.inl (f j)) = 2 * (p - 1) := by
  have hterm : ∀ j : Fin p,
      (bipartiteCycleJoinGraph p n).dist (.inl (f i)) (.inl (f j)) =
        if i = j then 0 else 2 := fun j ↦ by
    rw [dist_bipartiteCycleJoinGraph hp hn]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (.inl (f i) : (Fin p ⊕ Fin p) ⊕ Fin n) ≠ .inl (f j) := fun h ↦
        hij (hf (Sum.inl.inj h))
      simp [hij, hne, hnadj i j]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter fun j : Fin p ↦ ¬ i = j).card = p - 1 := by
    have hf' : (Finset.univ.filter fun j : Fin p ↦ ¬ i = j) = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [hf', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hcard, mul_comm]

/-- Every vertex of `K_{p,p}` in `K_{p,p} \nabla C_n` has transmission `3 * p + n - 2` when
`1 ≤ p` and `1 ≤ n`. -/
theorem transmission_bipartiteCycleJoinGraph_inl {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (x : Fin p ⊕ Fin p) :
    (bipartiteCycleJoinGraph p n).transmission (.inl x) = 3 * p + n - 2 := by
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have h1 : ∑ y : Fin p ⊕ Fin p, (bipartiteCycleJoinGraph p n).dist (.inl x) (.inl y) =
      3 * p - 2 := by
    rw [Fintype.sum_sum_type]
    rcases x with i | i
    · have hl := sum_dist_same_part_bipartite hp hn Sum.inl Sum.inl_injective
        (fun a b ↦ bipartiteCycleJoinGraph_adj_inl_inl_inl_inl p n a b) i
      have hr : ∑ j : Fin p,
          (bipartiteCycleJoinGraph p n).dist (.inl (.inl i)) (.inl (.inr j)) = p := by
        have hterm : ∀ j : Fin p,
            (bipartiteCycleJoinGraph p n).dist (.inl (.inl i)) (.inl (.inr j)) = 1 := fun j ↦ by
          rw [dist_bipartiteCycleJoinGraph hp hn]; simp
        simp [hterm]
      rw [hl, hr]; omega
    · have hl : ∑ j : Fin p,
          (bipartiteCycleJoinGraph p n).dist (.inl (.inr i)) (.inl (.inl j)) = p := by
        have hterm : ∀ j : Fin p,
            (bipartiteCycleJoinGraph p n).dist (.inl (.inr i)) (.inl (.inl j)) = 1 := fun j ↦ by
          rw [dist_bipartiteCycleJoinGraph hp hn]; simp
        simp [hterm]
      have hr := sum_dist_same_part_bipartite hp hn Sum.inr Sum.inr_injective
        (fun a b ↦ bipartiteCycleJoinGraph_adj_inl_inr_inl_inr p n a b) i
      rw [hl, hr]; omega
  have h2 : ∑ v : Fin n, (bipartiteCycleJoinGraph p n).dist (.inl x) (.inr v) = n := by
    have hterm : ∀ v : Fin n, (bipartiteCycleJoinGraph p n).dist (.inl x) (.inr v) = 1 := fun v ↦ by
      rw [dist_bipartiteCycleJoinGraph hp hn]; simp
    simp [hterm]
  rw [h1, h2]
  omega

/-- Every vertex of `C_n` in `K_{p,p} \nabla C_n` has transmission `2 * p + 2 * n - 4` when
`1 ≤ p` and `3 ≤ n`. -/
theorem transmission_bipartiteCycleJoinGraph_inr {p n : ℕ} (hp : 1 ≤ p) (hn : 3 ≤ n) (u : Fin n) :
    (bipartiteCycleJoinGraph p n).transmission (.inr u) = 2 * p + 2 * n - 4 := by
  have : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0, hp⟩⟩
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin p ⊕ Fin p, (bipartiteCycleJoinGraph p n).dist (.inr u) (.inl x) = 2 * p := by
    have hterm : ∀ x : Fin p ⊕ Fin p,
        (bipartiteCycleJoinGraph p n).dist (.inr u) (.inl x) = 1 := fun x ↦ by
      rw [dist_bipartiteCycleJoinGraph hp (by omega)]; simp
    simp [hterm]; omega
  have h2 : ∑ v : Fin n, (bipartiteCycleJoinGraph p n).dist (.inr u) (.inr v) = 2 * n - 4 :=
    sum_dist_cycle_in_join (completeBipartiteGraph (Fin p) (Fin p)) hn u
  rw [h1, h2]
  omega

end BipartiteCycleJoin

/-! ### 5. Dumbbell Graphs `\mathbf{DB}(W_{m,n})` -/

section DumbbellWheel

/-- The dumbbell graph `\mathbf{DB}(W_{m,n})` on `(Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)`, formed by
joining two copies of the generalized wheel `W_{m,n}` via a matching between their corresponding
`m`-vertex independent sets. -/
def dumbbellWheelGraph (m n : ℕ) : SimpleGraph ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) where
  Adj
    | .inl x, .inl y => (generalizedWheelGraph m n).Adj x y
    | .inr x, .inr y => (generalizedWheelGraph m n).Adj x y
    | .inl (.inl i), .inr (.inl j) => i = j
    | .inr (.inl i), .inl (.inl j) => i = j
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v)
    · exact (generalizedWheelGraph m n).adj_symm h
    · exact (generalizedWheelGraph m n).adj_symm h
    · exact h.symm
    · exact h
    · exact (generalizedWheelGraph m n).adj_symm h
    · exact (generalizedWheelGraph m n).adj_symm h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact (generalizedWheelGraph m n).adj_symm h
    · exact (generalizedWheelGraph m n).adj_symm h
    · exact h
    · exact h
    · exact (generalizedWheelGraph m n).adj_symm h
    · exact (generalizedWheelGraph m n).adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | x <;> exact (generalizedWheelGraph m n).loopless.irrefl x h⟩

instance instDecidableRelDumbbellWheelGraphAdj (m n : ℕ) :
    DecidableRel (dumbbellWheelGraph m n).Adj := fun x y ↦ by
  rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v)
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inl i) (.inl j)))
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inl i) (.inr v)))
  · exact inferInstanceAs (Decidable (i = j))
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inr u) (.inl j)))
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inr u) (.inr v)))
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (i = j))
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inl i) (.inl j)))
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inl i) (.inr v)))
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inr u) (.inl j)))
  · exact inferInstanceAs (Decidable ((generalizedWheelGraph m n).Adj (.inr u) (.inr v)))

@[simp, grind =]
theorem dumbbellWheelGraph_adj_inl_inl (m n : ℕ) (x y : Fin m ⊕ Fin n) :
    (dumbbellWheelGraph m n).Adj (.inl x) (.inl y) ↔ (generalizedWheelGraph m n).Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem dumbbellWheelGraph_adj_inr_inr (m n : ℕ) (x y : Fin m ⊕ Fin n) :
    (dumbbellWheelGraph m n).Adj (.inr x) (.inr y) ↔ (generalizedWheelGraph m n).Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem dumbbellWheelGraph_adj_inl_inl_inr_inl (m n : ℕ) (i j : Fin m) :
    (dumbbellWheelGraph m n).Adj (.inl (.inl i)) (.inr (.inl j)) ↔ i = j := Iff.rfl

@[simp, grind =]
theorem dumbbellWheelGraph_adj_inr_inl_inl_inl (m n : ℕ) (i j : Fin m) :
    (dumbbellWheelGraph m n).Adj (.inr (.inl i)) (.inl (.inl j)) ↔ i = j := Iff.rfl

@[simp]
theorem dumbbellWheelGraph_adj_inl_inl_inr_inr (m n : ℕ) (i : Fin m) (u : Fin n) :
    ¬ (dumbbellWheelGraph m n).Adj (.inl (.inl i)) (.inr (.inr u)) := id

@[simp]
theorem dumbbellWheelGraph_adj_inl_inr_inr_inl (m n : ℕ) (u : Fin n) (i : Fin m) :
    ¬ (dumbbellWheelGraph m n).Adj (.inl (.inr u)) (.inr (.inl i)) := id

@[simp]
theorem dumbbellWheelGraph_adj_inl_inr_inr_inr (m n : ℕ) (u v : Fin n) :
    ¬ (dumbbellWheelGraph m n).Adj (.inl (.inr u)) (.inr (.inr v)) := id

@[simp]
theorem dumbbellWheelGraph_adj_inr_inr_inl_inl (m n : ℕ) (u : Fin n) (i : Fin m) :
    ¬ (dumbbellWheelGraph m n).Adj (.inr (.inr u)) (.inl (.inl i)) := id

@[simp]
theorem dumbbellWheelGraph_adj_inr_inl_inl_inr (m n : ℕ) (i : Fin m) (u : Fin n) :
    ¬ (dumbbellWheelGraph m n).Adj (.inr (.inl i)) (.inl (.inr u)) := id

@[simp]
theorem dumbbellWheelGraph_adj_inr_inr_inl_inr (m n : ℕ) (u v : Fin n) :
    ¬ (dumbbellWheelGraph m n).Adj (.inr (.inr u)) (.inl (.inr v)) := id

/-- `\mathbf{DB}(W_{m,n})` is connected whenever `1 ≤ m` and `1 ≤ n`. -/
theorem connected_dumbbellWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (dumbbellWheelGraph m n).Connected := by
  have : Nonempty ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) := ⟨.inl (.inl ⟨0, hm⟩)⟩
  let hW := connected_generalizedWheelGraph hm hn
  let i₀ : Fin m := ⟨0, hm⟩
  let embL : generalizedWheelGraph m n →g dumbbellWheelGraph m n :=
    ⟨Sum.inl, fun hadj ↦ hadj⟩
  let embR : generalizedWheelGraph m n →g dumbbellWheelGraph m n :=
    ⟨Sum.inr, fun hadj ↦ hadj⟩
  have hbridge : (dumbbellWheelGraph m n).Reachable (.inl (.inl i₀)) (.inr (.inl i₀)) :=
    SimpleGraph.Adj.reachable (by simp)
  refine ⟨fun x y ↦ ?_⟩
  rcases x with x | x <;> rcases y with y | y
  · exact (hW x y).map embL
  · exact ((hW x (.inl i₀)).map embL).trans (hbridge.trans ((hW (.inl i₀) y).map embR))
  · exact ((hW x (.inl i₀)).map embR).trans (hbridge.symm.trans ((hW (.inl i₀) y).map embL))
  · exact (hW x y).map embR

private lemma dist_dumbbell_same_copy_le_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x y : Fin m ⊕ Fin n) :
    (dumbbellWheelGraph m n).dist (.inl x) (.inl y) =
      if x = y then 0 else if (generalizedWheelGraph m n).Adj x y then 1 else 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : (generalizedWheelGraph m n).Adj x y
    · simp [hxy, hadj]
    · simp only [hxy, ↓reduceIte, hadj]
      have hcomm : ((dumbbellWheelGraph m n).commonNeighbors (.inl x) (.inl y)).Nonempty := by
        rcases x with i | u <;> rcases y with j | v
        · refine ⟨.inl (.inr ⟨0, hn⟩), ?_⟩
          rw [SimpleGraph.mem_commonNeighbors]
          exact ⟨by simp, by simp⟩
        · exact absurd (generalizedWheelGraph_adj_inl_inr m n i v) hadj
        · exact absurd (generalizedWheelGraph_adj_inr_inl m n u j) hadj
        · refine ⟨.inl (.inl ⟨0, hm⟩), ?_⟩
          rw [SimpleGraph.mem_commonNeighbors]
          exact ⟨by simp, by simp⟩
      have hed : (dumbbellWheelGraph m n).edist (.inl x) (.inl y) = 2 :=
        SimpleGraph.edist_eq_two_iff.mpr ⟨by simp [hxy], by simpa, hcomm⟩
      have hcoe : ((dumbbellWheelGraph m n).dist (.inl x) (.inl y) : ℕ∞) = 2 :=
        (SimpleGraph.Reachable.coe_dist_eq_edist
          ((connected_dumbbellWheelGraph hm hn) (.inl x) (.inl y))).trans hed
      exact_mod_cast hcoe

private lemma dist_dumbbell_inr_same_copy_le_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x y : Fin m ⊕ Fin n) :
    (dumbbellWheelGraph m n).dist (.inr x) (.inr y) =
      if x = y then 0 else if (generalizedWheelGraph m n).Adj x y then 1 else 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : (generalizedWheelGraph m n).Adj x y
    · simp [hxy, hadj]
    · simp only [hxy, ↓reduceIte, hadj]
      have hcomm : ((dumbbellWheelGraph m n).commonNeighbors (.inr x) (.inr y)).Nonempty := by
        rcases x with i | u <;> rcases y with j | v
        · refine ⟨.inr (.inr ⟨0, hn⟩), ?_⟩
          rw [SimpleGraph.mem_commonNeighbors]
          exact ⟨by simp, by simp⟩
        · exact absurd (generalizedWheelGraph_adj_inl_inr m n i v) hadj
        · exact absurd (generalizedWheelGraph_adj_inr_inl m n u j) hadj
        · refine ⟨.inr (.inl ⟨0, hm⟩), ?_⟩
          rw [SimpleGraph.mem_commonNeighbors]
          exact ⟨by simp, by simp⟩
      have hed : (dumbbellWheelGraph m n).edist (.inr x) (.inr y) = 2 :=
        SimpleGraph.edist_eq_two_iff.mpr ⟨by simp [hxy], by simpa, hcomm⟩
      have hcoe : ((dumbbellWheelGraph m n).dist (.inr x) (.inr y) : ℕ∞) = 2 :=
        (SimpleGraph.Reachable.coe_dist_eq_edist
          ((connected_dumbbellWheelGraph hm hn) (.inr x) (.inr y))).trans hed
      exact_mod_cast hcoe

private lemma dist_dumbbell_inl_inl_inr_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i j : Fin m) :
    (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inl j)) =
      if i = j then 1 else 3 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    let u₀ : Fin n := ⟨0, hn⟩
    let w : (dumbbellWheelGraph m n).Walk (.inl (.inl i)) (.inr (.inl j)) :=
      SimpleGraph.Walk.cons
        (by simp : (dumbbellWheelGraph m n).Adj (.inl (.inl i)) (.inl (.inr u₀)))
        (SimpleGraph.Walk.cons
          (by simp : (dumbbellWheelGraph m n).Adj (.inl (.inr u₀)) (.inl (.inl j)))
          (SimpleGraph.Walk.cons
            (by simp : (dumbbellWheelGraph m n).Adj (.inl (.inl j)) (.inr (.inl j))) .nil))
    have hle : (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inl j)) ≤ 3 :=
      (SimpleGraph.dist_le w).trans_eq rfl
    have hgt : 2 < (dumbbellWheelGraph m n).edist (.inl (.inl i)) (.inr (.inl j)) := by
      refine SimpleGraph.two_lt_edist_iff.mpr ⟨by simp, by simp [hij], ?_⟩
      ext z
      simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz1 hz2
      rcases z with (k | u) | (k | u)
      · simp at hz1
      · simp at hz2
      · simp only [dumbbellWheelGraph_adj_inl_inl_inr_inl] at hz1
        subst hz1
        simp only [dumbbellWheelGraph_adj_inr_inr, generalizedWheelGraph_adj_inl_inl] at hz2
      · simp at hz1
    have hlt : 2 < (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inl j)) := by
      rw [← ENat.natCast_lt_natCast, SimpleGraph.Reachable.coe_dist_eq_edist
        ((connected_dumbbellWheelGraph hm hn) _ _)]
      exact hgt
    omega

private lemma dist_dumbbell_inl_inl_inr_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : Fin m) (u : Fin n) :
    (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inr u)) = 2 := by
  have hcomm : ((dumbbellWheelGraph m n).commonNeighbors (.inl (.inl i))
      (.inr (.inr u))).Nonempty := by
    refine ⟨.inr (.inl i), ?_⟩
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨by simp, by simp⟩
  have hed : (dumbbellWheelGraph m n).edist (.inl (.inl i)) (.inr (.inr u)) = 2 :=
    SimpleGraph.edist_eq_two_iff.mpr ⟨by simp, by simp, hcomm⟩
  have hcoe : ((dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inr u)) : ℕ∞) = 2 :=
    (SimpleGraph.Reachable.coe_dist_eq_edist
      ((connected_dumbbellWheelGraph hm hn) _ _)).trans hed
  exact_mod_cast hcoe

private lemma dist_dumbbell_inl_inr_inr_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u : Fin n) (i : Fin m) :
    (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inl i)) = 2 := by
  have hcomm : ((dumbbellWheelGraph m n).commonNeighbors (.inl (.inr u))
      (.inr (.inl i))).Nonempty := by
    refine ⟨.inl (.inl i), ?_⟩
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨by simp, by simp⟩
  have hed : (dumbbellWheelGraph m n).edist (.inl (.inr u)) (.inr (.inl i)) = 2 :=
    SimpleGraph.edist_eq_two_iff.mpr ⟨by simp, by simp, hcomm⟩
  have hcoe : ((dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inl i)) : ℕ∞) = 2 :=
    (SimpleGraph.Reachable.coe_dist_eq_edist
      ((connected_dumbbellWheelGraph hm hn) _ _)).trans hed
  exact_mod_cast hcoe

private lemma dist_dumbbell_inl_inr_inr_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u v : Fin n) :
    (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inr v)) = 3 := by
  let i₀ : Fin m := ⟨0, hm⟩
  let w : (dumbbellWheelGraph m n).Walk (.inl (.inr u)) (.inr (.inr v)) :=
    SimpleGraph.Walk.cons (by simp)
      (SimpleGraph.Walk.cons (by simp : (dumbbellWheelGraph m n).Adj (.inl (.inl i₀))
        (.inr (.inl i₀)))
        (SimpleGraph.Walk.cons (by simp) .nil))
  have hle : (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inr v)) ≤ 3 :=
    (SimpleGraph.dist_le w).trans_eq rfl
  have hgt : 2 < (dumbbellWheelGraph m n).edist (.inl (.inr u)) (.inr (.inr v)) := by
    refine SimpleGraph.two_lt_edist_iff.mpr ⟨by simp, by simp, ?_⟩
    ext z
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz1 hz2
    rcases z with (k | _) | (k | _) <;> simp_all
  have hlt : 2 < (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inr v)) := by
    rw [← ENat.natCast_lt_natCast, SimpleGraph.Reachable.coe_dist_eq_edist
      ((connected_dumbbellWheelGraph hm hn) _ _)]
    exact hgt
  omega

/-- Exact all-pairs shortest-path distance in `\mathbf{DB}(W_{m,n})` when `1 ≤ m` and `1 ≤ n`. -/
theorem dist_dumbbellWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x y : (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) :
    (dumbbellWheelGraph m n).dist x y =
      match x, y with
      | .inl a, .inl b =>
          if a = b then 0 else if (generalizedWheelGraph m n).Adj a b then 1 else 2
      | .inr a, .inr b =>
          if a = b then 0 else if (generalizedWheelGraph m n).Adj a b then 1 else 2
      | .inl (.inl i), .inr (.inl j) => if i = j then 1 else 3
      | .inr (.inl i), .inl (.inl j) => if j = i then 1 else 3
      | .inl (.inl _), .inr (.inr _) => 2
      | .inr (.inr _), .inl (.inl _) => 2
      | .inl (.inr _), .inr (.inl _) => 2
      | .inr (.inl _), .inl (.inr _) => 2
      | .inl (.inr _), .inr (.inr _) => 3
      | .inr (.inr _), .inl (.inr _) => 3 := by
  rcases x with (i | u) | (i | u) <;> rcases y with (j | v) | (j | v)
  · exact dist_dumbbell_same_copy_le_two hm hn (.inl i) (.inl j)
  · exact dist_dumbbell_same_copy_le_two hm hn (.inl i) (.inr v)
  · exact dist_dumbbell_inl_inl_inr_inl hm hn i j
  · exact dist_dumbbell_inl_inl_inr_inr hm hn i v
  · exact dist_dumbbell_same_copy_le_two hm hn (.inr u) (.inl j)
  · exact dist_dumbbell_same_copy_le_two hm hn (.inr u) (.inr v)
  · exact dist_dumbbell_inl_inr_inr_inl hm hn u j
  · exact dist_dumbbell_inl_inr_inr_inr hm hn u v
  · rw [SimpleGraph.dist_comm]
    exact dist_dumbbell_inl_inl_inr_inl hm hn j i
  · rw [SimpleGraph.dist_comm]
    exact dist_dumbbell_inl_inr_inr_inl hm hn v i
  · exact dist_dumbbell_inr_same_copy_le_two hm hn (.inl i) (.inl j)
  · exact dist_dumbbell_inr_same_copy_le_two hm hn (.inl i) (.inr v)
  · rw [SimpleGraph.dist_comm]
    exact dist_dumbbell_inl_inl_inr_inr hm hn j u
  · rw [SimpleGraph.dist_comm]
    exact dist_dumbbell_inl_inr_inr_inr hm hn v u
  · exact dist_dumbbell_inr_same_copy_le_two hm hn (.inr u) (.inl j)
  · exact dist_dumbbell_inr_same_copy_le_two hm hn (.inr u) (.inr v)

private lemma sum_cycle_dist_eq_two_mul_sub_four {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (u : Fin n) :
    ∑ v : Fin n,
      (if (Sum.inr u : Fin m ⊕ Fin n) = .inr v then 0
        else if (generalizedWheelGraph m n).Adj (.inr u) (.inr v) then 1 else 2) =
      2 * n - 4 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcongr : ∀ v : Fin n,
      (if (Sum.inr u : Fin m ⊕ Fin n) = .inr v then 0
        else if (generalizedWheelGraph m n).Adj (.inr u) (.inr v) then 1 else 2) =
      (generalizedWheelGraph m n).dist (.inr u) (.inr v) := fun v ↦ by
    rw [dist_generalizedWheelGraph hm (by omega)]
  simp_rw [hcongr]
  exact sum_dist_cycle_in_join (⊥ : SimpleGraph (Fin m)) hn u

/-- Every vertex in `\overline{K_m}` of the first copy of `\mathbf{DB}(W_{m,n})` has transmission
`5 * m + 3 * n - 4` when `1 ≤ m` and `1 ≤ n`. -/
theorem transmission_dumbbellWheelGraph_inl_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Fin m) :
    (dumbbellWheelGraph m n).transmission (.inl (.inl i)) = 5 * m + 3 * n - 4 := by
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hLL : ∑ j : Fin m, (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inl (.inl j)) =
      2 * (m - 1) := by
    have hterm : ∀ j : Fin m,
        (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inl (.inl j)) =
          if i = j then 0 else 2 := fun j ↦ by
      rw [dist_dumbbellWheelGraph hm hn]; simp [Sum.inl.injEq]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      smul_eq_mul]
    have hf : (Finset.univ.filter fun j : Fin m ↦ ¬ i = j) = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      mul_comm]
  have hLC : ∑ v : Fin n, (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inl (.inr v)) = n := by
    have hterm : ∀ v : Fin n,
        (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inl (.inr v)) = 1 := fun v ↦ by
      rw [dist_dumbbellWheelGraph hm hn]; simp
    simp [hterm]
  have hLR : ∑ j : Fin m, (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inl j)) =
      3 * (m - 1) + 1 := by
    have hterm : ∀ j : Fin m,
        (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inl j)) =
          if i = j then 1 else 3 := fun j ↦ by
      rw [dist_dumbbellWheelGraph hm hn]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    have h1 : (Finset.univ.filter fun j : Fin m ↦ i = j).card = 1 := by
      have hf : (Finset.univ.filter fun j : Fin m ↦ i = j) = {i} := by
        ext j; simp [eq_comm]
      rw [hf, Finset.card_singleton]
    have h2 : (Finset.univ.filter fun j : Fin m ↦ ¬ i = j).card = m - 1 := by
      have hf : (Finset.univ.filter fun j : Fin m ↦ ¬ i = j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]; omega
  have hLCR : ∑ v : Fin n, (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inr v)) =
      2 * n := by
    have hterm : ∀ v : Fin n,
        (dumbbellWheelGraph m n).dist (.inl (.inl i)) (.inr (.inr v)) = 2 := fun v ↦ by
      rw [dist_dumbbellWheelGraph hm hn]
    simp [hterm, mul_comm]
  rw [hLL, hLC, hLR, hLCR]
  omega

/-- Every vertex in `\overline{K_m}` of the second copy of `\mathbf{DB}(W_{m,n})` has
transmission `5 * m + 3 * n - 4` when `1 ≤ m` and `1 ≤ n`. -/
theorem transmission_dumbbellWheelGraph_inr_inl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (i : Fin m) :
    (dumbbellWheelGraph m n).transmission (.inr (.inl i)) = 5 * m + 3 * n - 4 := by
  let swap : dumbbellWheelGraph m n ≃g dumbbellWheelGraph m n :=
    { toEquiv := Equiv.sumComm _ _
      map_rel_iff' := by
        rintro ((a | a) | (a | a)) ((b | b) | (b | b)) <;> simp }
  have heq := swap.transmission_eq (.inl (.inl i))
  simpa [swap] using heq.trans (transmission_dumbbellWheelGraph_inl_inl hm hn i)

/-- Every vertex in `C_n` of the first copy of `\mathbf{DB}(W_{m,n})` has transmission
`3 * m + 5 * n - 4` when `1 ≤ m` and `3 ≤ n`. -/
theorem transmission_dumbbellWheelGraph_inl_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (u : Fin n) :
    (dumbbellWheelGraph m n).transmission (.inl (.inr u)) = 3 * m + 5 * n - 4 := by
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hCL : ∑ j : Fin m, (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inl (.inl j)) = m := by
    have hterm : ∀ j : Fin m,
        (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inl (.inl j)) = 1 := fun j ↦ by
      rw [dist_dumbbellWheelGraph hm (by omega)]; simp
    simp [hterm]
  have hCC : ∑ v : Fin n, (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inl (.inr v)) =
      2 * n - 4 := by
    have hterm : ∀ v : Fin n,
        (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inl (.inr v)) =
          if (Sum.inr u : Fin m ⊕ Fin n) = .inr v then 0
          else if (generalizedWheelGraph m n).Adj (.inr u) (.inr v) then 1 else 2 := fun v ↦ by
      rw [dist_dumbbellWheelGraph hm (by omega)]
    simp_rw [hterm]
    exact sum_cycle_dist_eq_two_mul_sub_four hm hn u
  have hCR : ∑ j : Fin m, (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inl j)) =
      2 * m := by
    have hterm : ∀ j : Fin m,
        (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inl j)) = 2 := fun j ↦ by
      rw [dist_dumbbellWheelGraph hm (by omega)]
    simp [hterm, mul_comm]
  have hCRC : ∑ v : Fin n, (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inr v)) =
      3 * n := by
    have hterm : ∀ v : Fin n,
        (dumbbellWheelGraph m n).dist (.inl (.inr u)) (.inr (.inr v)) = 3 := fun v ↦ by
      rw [dist_dumbbellWheelGraph hm (by omega)]
    simp [hterm, mul_comm]
  rw [hCL, hCC, hCR, hCRC]
  omega

/-- Every vertex in `C_n` of the second copy of `\mathbf{DB}(W_{m,n})` has transmission
`3 * m + 5 * n - 4` when `1 ≤ m` and `3 ≤ n`. -/
theorem transmission_dumbbellWheelGraph_inr_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (u : Fin n) :
    (dumbbellWheelGraph m n).transmission (.inr (.inr u)) = 3 * m + 5 * n - 4 := by
  let swap : dumbbellWheelGraph m n ≃g dumbbellWheelGraph m n :=
    { toEquiv := Equiv.sumComm _ _
      map_rel_iff' := by
        rintro ((a | a) | (a | a)) ((b | b) | (b | b)) <;> simp }
  have heq := swap.transmission_eq (.inl (.inr u))
  simpa [swap] using heq.trans (transmission_dumbbellWheelGraph_inl_inr hm hn u)

end DumbbellWheel

end Papers.arxiv_2603_07232
