module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.TriangleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 2: The Pivot Step in the Absence of Good Clusters

This file proves Theorem 2 (`thm:pivot-without-good-clusters`), the unconditional ACN08
`3`-approximation bound, the sharper `3 - (9/8) ε^2 / (ε^2 + 1)` single-step bound used in
Theorem 1, the small-graph (`|S| ≤ 3`) single-step bound, and the concrete `K_7 - K_3`
counterexample to the literal coefficient `6` in Lemma `lem:g-ge-r3` (`arXiv:2603.12052`).
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section PivotWithoutGoodTheorems

variable {V : Type*} [DecidableEq V]

/-- **Unconditional ACN08 3-approximation for a single pivot step**:
For every active set `S`, `E[ALG_t] ≤ 3 E[OPT_t]`. -/
theorem pivot_step_le_three_opt_on (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    expectedPivotAlgCostOn G S ≤ 3 * expectedPivotOptDecrOn G S := by
  obtain ⟨P, hP, _⟩ := exists_isOptimalClusteringOn G S
  have h1 := cost_ge_alg_on G S
  have h2 := g_le_opt_on G hP
  have h3 := cost_to_ri G S P
  have h4 := sum_g_ge_a_add_three_symm G S P
  have htri : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ)) ≤
      3 * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) := by
    have hnat : ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, triCost G u v w ≤
        3 * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w := by omega
    exact_mod_cast hnat
  have hinv_nonneg : (0 : ℝ) ≤ (6 * (#S : ℝ))⁻¹ := by positivity
  calc
    expectedPivotAlgCostOn G S
        ≤ (6 * (#S : ℝ))⁻¹ * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ) := h1
    _ ≤ (6 * (#S : ℝ))⁻¹ * (3 * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) :=
          mul_le_mul_of_nonneg_left htri hinv_nonneg
    _ = 3 * ((6 * (#S : ℝ))⁻¹ * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) := by ring
    _ ≤ 3 * expectedPivotOptDecrOn G S := by linarith

/-- **Theorem `thm:pivot-without-good-clusters` (L177–182)** on any active subset `S`:
If an optimal clustering `P` of `S` contains no `ε^2`-good-on-average clusters (for `ε ≥ 0`),
then a single uniform pivot step satisfies
`E[ALG_t] ≤ (3 - ε^2 / ((5/6) ε^2 + 1)) E[OPT_t]`. -/
theorem pivot_without_good_clusters_on (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {P : Finpartition S} (hP : IsOptimalClusteringOn G S P)
    {ε : ℝ} (hnoGood : ∀ C ∈ P.parts, ¬ IsAvgGoodClusterOn G S (ε ^ 2) C) :
    expectedPivotAlgCostOn G S ≤
      (3 - ε ^ 2 / ((5 / 6 : ℝ) * ε ^ 2 + 1)) * expectedPivotOptDecrOn G S := by
  have h1 := cost_ge_alg_on G S
  have h2 := g_le_opt_on G hP
  have h3 := cost_to_ri G S P
  have hr := r1r2r3_bound G S P
  have hg3 := g_ge_r3_repaired G S P
  have hg2 := g_ge_r2 G S P
  have hg1 := g_ge_r1 G S P
  have hsplit := sum_amortGOn_split G S P
  -- Let `x u = |C \ N(u)|`, `y u = |N(u) \ C|`, `z u = x u + y u = |N(u) ∆ C|`.
  set D : ℝ := ∑ C ∈ P.parts, ∑ u ∈ C,
    (3 * (#(C \ closedNeighborOn G S u) : ℝ) ^ 2 +
     4 * (#(C \ closedNeighborOn G S u) : ℝ) * (#(closedNeighborOn G S u \ C) : ℝ) +
     2 * (#(closedNeighborOn G S u \ C) : ℝ) ^ 2)
  set A : ℝ := ∑ C ∈ P.parts, ∑ u ∈ C,
    (3 * (#(closedNeighborOn G S u \ C) : ℝ) ^ 2 +
     6 * (#C : ℝ) * (#(closedNeighborOn G S u \ C) : ℝ) +
     3 * (#C : ℝ) * (#(C \ closedNeighborOn G S u) : ℝ) +
     3 * (#(C \ closedNeighborOn G S u) : ℝ) * (#(closedNeighborOn G S u \ C) : ℝ))
  have hA_bound : (aPPM G S P : ℝ) ≤ A := by
    have h := (Nat.cast_le (α := ℝ)).mpr hr
    push_cast at h
    exact h
  have hg_bound : (aPPM G S P : ℝ) + D ≤ ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ) := by
    have hnat : aPPM G S P +
        ∑ C ∈ P.parts, ∑ u ∈ C,
          (3 * #(C \ closedNeighborOn G S u) ^ 2 +
           4 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) +
           2 * #(closedNeighborOn G S u \ C) ^ 2) ≤
        ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, amortGOn G P u v w := by
      have ha : aPPM G S P = r3PPM G S P + (r2PPM G S P + s2MPP G S P) +
          (r1PPM G S P + s1PMP G S P) := aPPM_eq_add G S P
      have hD_nat :
          (3 * ∑ C ∈ P.parts, ∑ u ∈ C, #(C \ closedNeighborOn G S u) ^ 2) +
          (4 * ∑ C ∈ P.parts, ∑ u ∈ C,
            #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C)) +
          (2 * ∑ C ∈ P.parts, ∑ u ∈ C, #(closedNeighborOn G S u \ C) ^ 2) =
          ∑ C ∈ P.parts, ∑ u ∈ C,
            (3 * #(C \ closedNeighborOn G S u) ^ 2 +
             4 * #(C \ closedNeighborOn G S u) * #(closedNeighborOn G S u \ C) +
             2 * #(closedNeighborOn G S u \ C) ^ 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      omega
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at h
    exact h
  set S_sq : ℝ := ∑ C ∈ P.parts, ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ) ^ 2
  set M_lin : ℝ := ∑ C ∈ P.parts, (#C : ℝ) * ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)
  have hsymm_card : ∀ C : Finset V, ∀ u : V,
      (#(closedNeighborOn G S u ∆ C) : ℝ) =
        (#(C \ closedNeighborOn G S u) : ℝ) + (#(closedNeighborOn G S u \ C) : ℝ) := by
    intro C u
    have hnat : #(closedNeighborOn G S u ∆ C) =
        #(C \ closedNeighborOn G S u) + #(closedNeighborOn G S u \ C) := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, add_comm]
    exact_mod_cast hnat
  have h3D : 6 * S_sq ≤ 3 * D := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [hsymm_card C u]
    nlinarith [sq_nonneg (#(C \ closedNeighborOn G S u) : ℝ)]
  have hAD : A + D ≤ 5 * S_sq + 6 * M_lin := by
    have hM_expand : 6 * M_lin =
        ∑ C ∈ P.parts, ∑ u ∈ C, 6 * (#C : ℝ) * (#(closedNeighborOn G S u ∆ C) : ℝ) := by
      simp only [M_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hM_expand]
    simp only [A, D, S_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
    rw [hsymm_card C u]
    have hx : (0 : ℝ) ≤ #(C \ closedNeighborOn G S u) := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ #(closedNeighborOn G S u \ C) := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
    nlinarith
  set S_cs : ℝ := ∑ C ∈ P.parts,
    (#C : ℝ)⁻¹ * (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ^ 2
  have hCS : S_cs ≤ S_sq :=
    Finset.sum_le_sum fun C _ ↦ avg_sqr C (fun u ↦ (#(closedNeighborOn G S u ∆ C) : ℝ))
  have hden_pos : (0 : ℝ) < (5 / 6 : ℝ) * ε ^ 2 + 1 := by positivity
  set δ : ℝ := ε ^ 2 / ((5 / 6 : ℝ) * ε ^ 2 + 1)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 6 / 5 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg ε]
  have hper_cluster : ∀ C ∈ P.parts,
      δ * (5 * ((#C : ℝ)⁻¹ * (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ^ 2) +
           6 * ((#C : ℝ) * ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ))) ≤
      6 * ((#C : ℝ)⁻¹ * (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ^ 2) := by
    intro C hC
    set L : ℝ := ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)
    have hCpos : (0 : ℝ) < (#C : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (P.nonempty_of_mem_parts hC))
    have hnot : ¬ (L ≤ ε ^ 2 * (#C : ℝ) ^ 2) := by
      simpa only [isAvgGoodClusterOn_iff] using hnoGood C hC
    have hLgt : ε ^ 2 * (#C : ℝ) ^ 2 < L := not_le.mp hnot
    have hLpos : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hkey : δ * (5 * L + 6 * (#C : ℝ) ^ 2) ≤ 6 * L := by
      have heq : δ * (5 * L + 6 * (#C : ℝ) ^ 2) =
          ε ^ 2 * (5 * L + 6 * (#C : ℝ) ^ 2) / ((5 / 6 : ℝ) * ε ^ 2 + 1) := by
        simp only [δ]; ring
      rw [heq, div_le_iff₀ hden_pos]
      nlinarith
    have hmul : δ * (5 * ((#C : ℝ)⁻¹ * L ^ 2) + 6 * ((#C : ℝ) * L)) =
        ((#C : ℝ)⁻¹ * L) * (δ * (5 * L + 6 * (#C : ℝ) ^ 2)) := by
      field_simp
    have hmul2 : 6 * ((#C : ℝ)⁻¹ * L ^ 2) = ((#C : ℝ)⁻¹ * L) * (6 * L) := by
      field_simp
    rw [hmul, hmul2]
    exact mul_le_mul_of_nonneg_left hkey (mul_nonneg (inv_nonneg.mpr hCpos.le) hLpos)
  have hsum_cl : δ * (5 * S_cs + 6 * M_lin) ≤ 6 * S_cs := by
    have h := Finset.sum_le_sum hper_cluster
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hS_step : δ * (5 * S_sq + 6 * M_lin) ≤ 6 * S_sq := by
    nlinarith [hCS, hδ_le]
  have hmain_AD : δ * (A + D) ≤ 3 * D := by
    calc
      δ * (A + D) ≤ δ * (5 * S_sq + 6 * M_lin) := mul_le_mul_of_nonneg_left hAD hδ_nonneg
      _ ≤ 6 * S_sq := hS_step
      _ ≤ 3 * D := h3D
  have hmain_aD : 3 * (aPPM G S P : ℝ) ≤ (3 - δ) * ((aPPM G S P : ℝ) + D) := by
    have hδ3 : 0 ≤ 3 - δ := by linarith
    nlinarith [hA_bound, hmain_AD, hδ_nonneg]
  have htri : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ)) ≤
      (3 - δ) * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) := by
    have h3R : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ)) ≤ 3 * (aPPM G S P : ℝ) := by
      exact_mod_cast h3
    have hδ3 : 0 ≤ 3 - δ := by linarith
    calc
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ))
          ≤ 3 * (aPPM G S P : ℝ) := h3R
      _ ≤ (3 - δ) * ((aPPM G S P : ℝ) + D) := hmain_aD
      _ ≤ (3 - δ) * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) :=
            mul_le_mul_of_nonneg_left hg_bound hδ3
  have hinv_nonneg : (0 : ℝ) ≤ (6 * (#S : ℝ))⁻¹ := by positivity
  have hδ3 : 0 ≤ 3 - δ := by linarith
  calc
    expectedPivotAlgCostOn G S
        ≤ (6 * (#S : ℝ))⁻¹ * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ) := h1
    _ ≤ (6 * (#S : ℝ))⁻¹ * ((3 - δ) * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) :=
          mul_le_mul_of_nonneg_left htri hinv_nonneg
    _ = (3 - δ) * ((6 * (#S : ℝ))⁻¹ * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) := by
          ring
    _ ≤ (3 - δ) * expectedPivotOptDecrOn G S :=
          mul_le_mul_of_nonneg_left h2 hδ3

/-- **Theorem `thm:pivot-without-good-clusters` (L177–182)** on the full graph `G`, including the
exact work bound `O(∑_{v ∈ C} d(v))` for removing pivot cluster `C = N(p)`. -/
theorem pivot_without_good_clusters (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalClustering G P)
    {ε : ℝ} (hnoGood : ∀ C ∈ P.parts, ¬ IsAvgGoodCluster G (ε ^ 2) C) :
    expectedPivotAlgCost G ≤
      (3 - ε ^ 2 / ((5 / 6 : ℝ) * ε ^ 2 + 1)) * expectedPivotOptDecr G ∧
      ∀ p : V, pivotStepWorkOn G Finset.univ p =
        ∑ v ∈ closedNeighborFinset G p, closedDegree G v := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [expectedPivotAlgCost_eq_on, expectedPivotOptDecr_eq_on]
    exact pivot_without_good_clusters_on G ((isOptimalClustering_iff G).mp hP)
      (fun C hC ↦ (isAvgGoodCluster_iff G (ε ^ 2) C).not.mp (hnoGood C hC))
  · rw [pivotStepWorkOn_eq]
    have hN : closedNeighborOn G Finset.univ p = closedNeighborFinset G p := by
      ext v; simp [mem_closedNeighborOn, mem_closedNeighborFinset]
    rw [hN]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [closedDegreeOn_eq_card, closedDegree_eq_card]
    congr 1; ext w; simp [mem_closedNeighborOn, mem_closedNeighborFinset]

/-- **Sharper single-step pivot bound** using `sum_g_ge_a_add_three_symm`:
If an optimal clustering `P` of `S` contains no `ε^2`-good-on-average clusters (for `ε ≥ 0`),
then `E[ALG_t] ≤ (3 - (9 / 8) * ε^2 / (ε^2 + 1)) E[OPT_t]`.
At `ε = 0.0287`, `3 - (9/8) * 0.0287^2 / (0.0287^2 + 1) < 2.999075 < 2.9991`, which enables
proving Theorem 1 (`thm:alg-approx-ratio`) with the exact literal constant `2.9991`. -/
theorem pivot_without_good_clusters_tight_on (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {P : Finpartition S} (hP : IsOptimalClusteringOn G S P)
    {ε : ℝ} (hnoGood : ∀ C ∈ P.parts, ¬ IsAvgGoodClusterOn G S (ε ^ 2) C) :
    expectedPivotAlgCostOn G S ≤
      (3 - (9 / 8 : ℝ) * ε ^ 2 / (ε ^ 2 + 1)) * expectedPivotOptDecrOn G S := by
  have h1 := cost_ge_alg_on G S
  have h2 := g_le_opt_on G hP
  have h3 := cost_to_ri G S P
  have hr := r1r2r3_bound G S P
  have hgs := sum_g_ge_a_add_three_symm G S P
  set D : ℝ := ∑ C ∈ P.parts, ∑ u ∈ C,
    (3 * (#(C \ closedNeighborOn G S u) : ℝ) ^ 2 +
     3 * (#(C \ closedNeighborOn G S u) : ℝ) * (#(closedNeighborOn G S u \ C) : ℝ) +
     3 * (#(closedNeighborOn G S u \ C) : ℝ) ^ 2)
  set A : ℝ := ∑ C ∈ P.parts, ∑ u ∈ C,
    (3 * (#(closedNeighborOn G S u \ C) : ℝ) ^ 2 +
     6 * (#C : ℝ) * (#(closedNeighborOn G S u \ C) : ℝ) +
     3 * (#C : ℝ) * (#(C \ closedNeighborOn G S u) : ℝ) +
     3 * (#(C \ closedNeighborOn G S u) : ℝ) * (#(closedNeighborOn G S u \ C) : ℝ))
  have hA_bound : (aPPM G S P : ℝ) ≤ A := by
    have h := (Nat.cast_le (α := ℝ)).mpr hr
    push_cast at h
    exact h
  have hg_bound : (aPPM G S P : ℝ) + D ≤ ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hgs
    push_cast at h
    exact h
  set S_sq : ℝ := ∑ C ∈ P.parts, ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ) ^ 2
  set M_lin : ℝ := ∑ C ∈ P.parts, (#C : ℝ) * ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)
  have hsymm_card : ∀ C : Finset V, ∀ u : V,
      (#(closedNeighborOn G S u ∆ C) : ℝ) =
        (#(C \ closedNeighborOn G S u) : ℝ) + (#(closedNeighborOn G S u \ C) : ℝ) := by
    intro C u
    have hnat : #(closedNeighborOn G S u ∆ C) =
        #(C \ closedNeighborOn G S u) + #(closedNeighborOn G S u \ C) := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, add_comm]
    exact_mod_cast hnat
  have h3D : (27 / 4 : ℝ) * S_sq ≤ 3 * D := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [hsymm_card C u]
    nlinarith [sq_nonneg
      ((#(C \ closedNeighborOn G S u) : ℝ) - (#(closedNeighborOn G S u \ C) : ℝ))]
  have hAD : A + D ≤ 6 * S_sq + 6 * M_lin := by
    have hM_expand : 6 * M_lin =
        ∑ C ∈ P.parts, ∑ u ∈ C, 6 * (#C : ℝ) * (#(closedNeighborOn G S u ∆ C) : ℝ) := by
      simp only [M_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hM_expand]
    simp only [A, D, S_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
    rw [hsymm_card C u]
    have hx : (0 : ℝ) ≤ #(C \ closedNeighborOn G S u) := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ #(closedNeighborOn G S u \ C) := Nat.cast_nonneg _
    have hc : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
    nlinarith
  set S_cs : ℝ := ∑ C ∈ P.parts,
    (#C : ℝ)⁻¹ * (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ^ 2
  have hCS : S_cs ≤ S_sq :=
    Finset.sum_le_sum fun C _ ↦ avg_sqr C (fun u ↦ (#(closedNeighborOn G S u ∆ C) : ℝ))
  have hden_pos : (0 : ℝ) < ε ^ 2 + 1 := by positivity
  set δ : ℝ := (9 / 8 : ℝ) * ε ^ 2 / (ε ^ 2 + 1)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 9 / 8 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg ε]
  have hper_cluster : ∀ C ∈ P.parts,
      δ * (6 * ((#C : ℝ)⁻¹ * (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ^ 2) +
           6 * ((#C : ℝ) * ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ))) ≤
      (27 / 4 : ℝ) * ((#C : ℝ)⁻¹ * (∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)) ^ 2) := by
    intro C hC
    set L : ℝ := ∑ u ∈ C, (#(closedNeighborOn G S u ∆ C) : ℝ)
    have hCpos : (0 : ℝ) < (#C : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (P.nonempty_of_mem_parts hC))
    have hLgt : ε ^ 2 * (#C : ℝ) ^ 2 < L :=
      not_le.mp (by simpa only [isAvgGoodClusterOn_iff] using hnoGood C hC)
    have hLpos : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hkey : δ * (6 * L + 6 * (#C : ℝ) ^ 2) ≤ (27 / 4 : ℝ) * L := by
      have heq : δ * (6 * L + 6 * (#C : ℝ) ^ 2) =
          (9 / 8 : ℝ) * ε ^ 2 * (6 * L + 6 * (#C : ℝ) ^ 2) / (ε ^ 2 + 1) := by
        simp only [δ]; ring
      rw [heq, div_le_iff₀ hden_pos]
      nlinarith
    have hmul : δ * (6 * ((#C : ℝ)⁻¹ * L ^ 2) + 6 * ((#C : ℝ) * L)) =
        ((#C : ℝ)⁻¹ * L) * (δ * (6 * L + 6 * (#C : ℝ) ^ 2)) := by
      field_simp
    have hmul2 : (27 / 4 : ℝ) * ((#C : ℝ)⁻¹ * L ^ 2) =
        ((#C : ℝ)⁻¹ * L) * ((27 / 4 : ℝ) * L) := by
      field_simp
    rw [hmul, hmul2]
    exact mul_le_mul_of_nonneg_left hkey (mul_nonneg (inv_nonneg.mpr hCpos.le) hLpos)
  have hsum_cl : δ * (6 * S_cs + 6 * M_lin) ≤ (27 / 4 : ℝ) * S_cs := by
    have h := Finset.sum_le_sum hper_cluster
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hS_step : δ * (6 * S_sq + 6 * M_lin) ≤ (27 / 4 : ℝ) * S_sq := by
    nlinarith [hCS, hδ_le]
  have hmain_AD : δ * (A + D) ≤ 3 * D := by
    calc
      δ * (A + D) ≤ δ * (6 * S_sq + 6 * M_lin) := mul_le_mul_of_nonneg_left hAD hδ_nonneg
      _ ≤ (27 / 4 : ℝ) * S_sq := hS_step
      _ ≤ 3 * D := h3D
  have hmain_aD : 3 * (aPPM G S P : ℝ) ≤ (3 - δ) * ((aPPM G S P : ℝ) + D) := by
    nlinarith [hA_bound, hmain_AD, hδ_nonneg]
  have htri : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ)) ≤
      (3 - δ) * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) := by
    have h3R : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ)) ≤ 3 * (aPPM G S P : ℝ) := by
      exact_mod_cast h3
    have hδ3 : 0 ≤ 3 - δ := by linarith
    calc
      (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ))
          ≤ 3 * (aPPM G S P : ℝ) := h3R
      _ ≤ (3 - δ) * ((aPPM G S P : ℝ) + D) := hmain_aD
      _ ≤ (3 - δ) * (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) :=
            mul_le_mul_of_nonneg_left hg_bound hδ3
  have hinv_nonneg : (0 : ℝ) ≤ (6 * (#S : ℝ))⁻¹ := by positivity
  have hδ3 : 0 ≤ 3 - δ := by linarith
  calc
    expectedPivotAlgCostOn G S
        ≤ (6 * (#S : ℝ))⁻¹ * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (triCost G u v w : ℝ) := h1
    _ ≤ (6 * (#S : ℝ))⁻¹ * ((3 - δ) * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) :=
          mul_le_mul_of_nonneg_left htri hinv_nonneg
    _ = (3 - δ) * ((6 * (#S : ℝ))⁻¹ * ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, (amortGOn G P u v w : ℝ)) := by
          ring
    _ ≤ (3 - δ) * expectedPivotOptDecrOn G S :=
          mul_le_mul_of_nonneg_left h2 hδ3

/-- On any active set `S` of size at most `3`, a single uniform pivot step satisfies
`E[ALG_t] ≤ E[OPT_t]` (since `S` has at most one unordered `++-` triangle, and removing any
pivot neighborhood leaves at most 1 vertex with `0` optimal cost). -/
theorem pivot_step_le_one_opt_of_card_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hcard : #S ≤ 3) :
    expectedPivotAlgCostOn G S ≤ expectedPivotOptDecrOn G S := by
  rw [expectedPivotAlgCostOn_eq, expectedPivotOptDecrOn_eq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  -- Compare `∑_p stepAlgCostOn` and `∑_p stepOptDecrOn` via `triCost`!
  have hnat : ∑ p ∈ S, stepAlgCostOn G S (closedNeighborOn G S p) ≤
      ∑ p ∈ S, stepOptDecrOn G S (closedNeighborOn G S p) := by
    by_cases hbad : ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, isBadTri G u v w
    · obtain ⟨u, hu, v, hv, w, hw, htri⟩ := hbad
      have ⟨huv, hvw, hwu, _⟩ := htri
      have hS_eq : S = {u, v, w} := by
        have hsub : ({u, v, w} : Finset V) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3 : #({u, v, w} : Finset V) = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
          simp [huv, hwu.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- On `{u, v, w}` with a `++-` triangle, `optCostOn = 1`, `stepAlgCostOn = 1` and
      -- `stepOptDecrOn = 1` for every `p ∈ {u, v, w}`!
      have hopt_ge_one : 1 ≤ optCostOn G S := by
        obtain ⟨P, _, hPcost⟩ := exists_isOptimalClusteringOn G S
        rw [← hPcost]
        suffices 0 < orderedDisagreeCostOn G S P by
          have h2 := two_mul_clusteringCostOn G S P; omega
        have hdis : ∃ a ∈ S, ∃ b ∈ S, pairDisagree G P a b := by
          rcases htri.2.2.2 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
          · by_cases p1 : P.part u = P.part v
            · by_cases p2 : P.part v = P.part w
              · exact ⟨w, hw, u, hu, hwu, Or.inr ⟨e3, (p1.trans p2).symm⟩⟩
              · exact ⟨v, hv, w, hw, hvw, Or.inl ⟨e2, p2⟩⟩
            · exact ⟨u, hu, v, hv, huv, Or.inl ⟨e1, p1⟩⟩
          · by_cases p1 : P.part u = P.part v
            · by_cases p2 : P.part u = P.part w
              · exact ⟨v, hv, w, hw, hvw, Or.inr ⟨e2, p1.symm.trans p2⟩⟩
              · exact ⟨u, hu, w, hw, hwu.symm, Or.inl ⟨e3.symm, p2⟩⟩
            · exact ⟨u, hu, v, hv, huv, Or.inl ⟨e1, p1⟩⟩
          · by_cases p1 : P.part v = P.part w
            · by_cases p2 : P.part w = P.part u
              · exact ⟨u, hu, v, hv, huv, Or.inr ⟨e1, (p1.trans p2).symm⟩⟩
              · exact ⟨w, hw, u, hu, hwu, Or.inl ⟨e3, p2⟩⟩
            · exact ⟨v, hv, w, hw, hvw, Or.inl ⟨e2, p1⟩⟩
        obtain ⟨a, ha, b, hb, hab⟩ := hdis
        have hpos : 0 < #{x ∈ S | pairDisagree G P a x} :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
        rw [orderedDisagreeCostOn_eq_sum]
        exact lt_of_lt_of_le hpos
          (Finset.single_le_sum (f := fun u ↦ #{v ∈ S | pairDisagree G P u v})
            (fun _ _ ↦ Nat.zero_le _) ha)
      have hdecr_ge_one : ∀ p ∈ S, 1 ≤ stepOptDecrOn G S (closedNeighborOn G S p) := by
        intro p hp
        -- Every `p ∈ {u, v, w}` has at least one neighbor in `{u, v, w}`!
        have hdeg_ge_two : 2 ≤ #(closedNeighborOn G S p) := by
          have hp_mem : u = p ∨ v = p ∨ w = p := by
            rw [hS_eq] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> tauto
          rcases htri.2.2.2 with ⟨e1, e2, _⟩ | ⟨e1, _, e3⟩ | ⟨_, e2, e3⟩ <;>
            rcases hp_mem with rfl | rfl | rfl
          · exact Finset.one_lt_card.mpr ⟨u, mem_closedNeighborOn_self hu,
              v, mem_closedNeighborOn.mpr ⟨hv, Or.inr e1⟩, huv⟩
          · exact Finset.one_lt_card.mpr ⟨v, mem_closedNeighborOn_self hv,
              u, mem_closedNeighborOn.mpr ⟨hu, Or.inr e1.symm⟩, huv.symm⟩
          · exact Finset.one_lt_card.mpr ⟨w, mem_closedNeighborOn_self hw,
              v, mem_closedNeighborOn.mpr ⟨hv, Or.inr e2.symm⟩, hvw.symm⟩
          · exact Finset.one_lt_card.mpr ⟨u, mem_closedNeighborOn_self hu,
              v, mem_closedNeighborOn.mpr ⟨hv, Or.inr e1⟩, huv⟩
          · exact Finset.one_lt_card.mpr ⟨v, mem_closedNeighborOn_self hv,
              u, mem_closedNeighborOn.mpr ⟨hu, Or.inr e1.symm⟩, huv.symm⟩
          · exact Finset.one_lt_card.mpr ⟨w, mem_closedNeighborOn_self hw,
              u, mem_closedNeighborOn.mpr ⟨hu, Or.inr e3⟩, hwu⟩
          · exact Finset.one_lt_card.mpr ⟨u, mem_closedNeighborOn_self hu,
              w, mem_closedNeighborOn.mpr ⟨hw, Or.inr e3.symm⟩, hwu.symm⟩
          · exact Finset.one_lt_card.mpr ⟨v, mem_closedNeighborOn_self hv,
              w, mem_closedNeighborOn.mpr ⟨hw, Or.inr e2⟩, hvw⟩
          · exact Finset.one_lt_card.mpr ⟨w, mem_closedNeighborOn_self hw,
              v, mem_closedNeighborOn.mpr ⟨hv, Or.inr e2.symm⟩, hvw.symm⟩
        have hrem_le_one : #(S \ closedNeighborOn G S p) ≤ 1 := by
          have := Finset.card_sdiff_add_card_eq_card
            (closedNeighborOn_subset : closedNeighborOn G S p ⊆ S)
          omega
        have hopt_rem : optCostOn G (S \ closedNeighborOn G S p) = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrem_le_one with h0 | h1
          · rw [Finset.card_eq_zero.mp h0, optCostOn_empty]
          · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
            rw [hx, optCostOn_singleton]
        rw [stepOptDecrOn_eq_sub, hopt_rem]
        omega
      -- Total `∑_p stepAlgCostOn = (1/6) * ∑ triCost = (1/6) * 3 * 6 = 3 ≤ ∑_p 1`!
      have htri_le : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, triCost G a b c ≤ 18 := by
        have hle_pt : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
            triCost G a b c ≤ if a ≠ b ∧ b ≠ c ∧ c ≠ a then 3 else 0 := by
          intro a _ b _ c _
          exact triCost_le_three G a b c
        have h1 := Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
          Finset.sum_le_sum fun c hc ↦ hle_pt a ha b hb c hc
        have h2 : ∑ a ∈ ({u, v, w} : Finset V), ∑ b ∈ ({u, v, w} : Finset V),
            ∑ c ∈ ({u, v, w} : Finset V), (if a ≠ b ∧ b ≠ c ∧ c ≠ a then 3 else 0) = 18 := by
          simp [huv, hvw, hwu, Ne.symm huv, Ne.symm hvw, Ne.symm hwu]
        rw [hS_eq] at h1 ⊢
        omega
      have halg_sum := sum_triCost_eq_six_mul_sum_stepAlgCostOn G S
      have hopt_sum : 3 ≤ ∑ p ∈ S, stepOptDecrOn G S (closedNeighborOn G S p) := by
        calc
          3 = ∑ _p ∈ S, 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one, hS_eq,
                  Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hvw]
          _ ≤ ∑ p ∈ S, stepOptDecrOn G S (closedNeighborOn G S p) :=
                Finset.sum_le_sum hdecr_ge_one
      omega
    · have hzero : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, triCost G a b c = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦
          Finset.sum_eq_zero fun c hc ↦ ?_
        have hn : ¬ isBadTri G a b c := fun h ↦ hbad ⟨a, ha, b, hb, c, hc, h⟩
        simp [triCost_eq, hn]
      have halg_sum := sum_triCost_eq_six_mul_sum_stepAlgCostOn G S
      omega
  exact_mod_cast hnat

end PivotWithoutGoodTheorems

section CounterexampleLemmaGGeR3

/-- The graph `K_7 - K_3` on `Fin 7` (complete graph on 7 vertices minus the triangle on
`{0, 1, 2}`): a concrete counterexample to the literal coefficient `6` in Lemma `lem:g-ge-r3`
(L433). -/
def k7MinusK3 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun ⟨hv, hu⟩ ↦ h ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Decidability of adjacency for `k7MinusK3`. -/
instance instDecidableRelK7MinusK3 : DecidableRel k7MinusK3.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3)))

/-- Adjacency characterization of `k7MinusK3`. -/
theorem k7MinusK3_adj_iff (u v : Fin 7) :
    k7MinusK3.Adj u v ↔ u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) :=
  Iff.rfl

private def k7AdjBool (u v : Fin 7) : Bool :=
  decide (u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3))

private def k7ClosedN (u : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter fun v ↦ v = u ∨ (u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3))

private theorem k7_closedNeighborOn_eq (u : Fin 7) :
    closedNeighborOn k7MinusK3 Finset.univ u = k7ClosedN u := by
  ext v; simp [mem_closedNeighborOn, k7ClosedN, k7MinusK3]

private theorem k7_closedNeighborFinset_eq (u : Fin 7) :
    closedNeighborFinset k7MinusK3 u = k7ClosedN u := by
  ext v; simp [mem_closedNeighborFinset, k7ClosedN, k7MinusK3]

private theorem k7_parts_top :
    (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts = {Finset.univ} := by
  have hne : ((⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts).Nonempty :=
    Finpartition.parts_nonempty _ Finset.univ_nonempty.ne_empty
  have hsub : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts ⊆ {Finset.univ} :=
    Finpartition.parts_top_subset _
  exact (Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨hne, fun X hX ↦ Finset.mem_singleton.mp (hsub hX)⟩)

private theorem k7_part_top (u : Fin 7) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part u = Finset.univ :=
  Finpartition.part_eq_of_mem (⊤ : Finpartition (Finset.univ : Finset (Fin 7)))
    (by rw [k7_parts_top]; exact Finset.mem_singleton_self _) (Finset.mem_univ u)

private def k7AmortG (u v w : Fin 7) : ℕ :=
  if u ≠ v ∧ v ≠ w ∧ w ≠ u then
    let e1 := k7AdjBool u v
    let e2 := k7AdjBool v w
    let e3 := k7AdjBool w u
    if !e1 && !e2 && !e3 then 3
    else if (e1 && !e2 && !e3) || (!e1 && e2 && !e3) || (!e1 && !e2 && e3) then 1
    else (if !e2 && (e1 || e3) then 1 else 0) +
         (if !e3 && (e1 || e2) then 1 else 0) +
         (if !e1 && (e3 || e2) then 1 else 0)
  else if u = v ∧ v = w then 0
  else if u = v then if !k7AdjBool u w then 2 else 0
  else if !k7AdjBool u v then 2 else 0

private theorem k7_amortGOn_eq (u v w : Fin 7) :
    amortGOn k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) u v w =
      k7AmortG u v w := by
  have hp1 : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part u =
      (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part v := by
    rw [k7_part_top, k7_part_top]
  have hp2 : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part v =
      (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part w := by
    rw [k7_part_top, k7_part_top]
  have hp3 : (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part w =
      (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part u := by
    rw [k7_part_top, k7_part_top]
  have hdis : ∀ a b : Fin 7, a ≠ b →
      (pairDisagree k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) a b ↔
        (!k7AdjBool a b) = true) := by
    intro a b hab
    rw [pairDisagree_iff]
    simp [hab, k7_part_top, k7AdjBool, k7MinusK3]
  by_cases hd : u ≠ v ∧ v ≠ w ∧ w ≠ u
  · obtain ⟨huv, hvw, hwu⟩ := hd
    rw [amortGOn_of_same_part k7MinusK3 ⊤ huv hvw hwu hp1 hp2,
      optvOn_of_distinct k7MinusK3 ⊤ huv hvw hwu]
    unfold k7AmortG
    have hd' : u ≠ v ∧ v ≠ w ∧ w ≠ u := ⟨huv, hvw, hwu⟩
    simp only [hd', ↓reduceIte]
    have ha : ∀ a b : Fin 7, k7MinusK3.Adj a b ↔ k7AdjBool a b = true := fun a b ↦ by
      unfold k7AdjBool k7MinusK3
      exact (decide_eq_true_iff (p := a ≠ b ∧ ¬ (a.val < 3 ∧ b.val < 3))).symm
    have ha1 := ha u v
    have ha2 := ha v w
    have ha3 := ha w u
    have ha1' : k7MinusK3.Adj v u ↔ k7AdjBool u v = true := by
      rw [k7MinusK3.adj_comm]; exact ha1
    have ha2' : k7MinusK3.Adj w v ↔ k7AdjBool v w = true := by
      rw [k7MinusK3.adj_comm]; exact ha2
    have ha3' : k7MinusK3.Adj u w ↔ k7AdjBool w u = true := by
      rw [k7MinusK3.adj_comm]; exact ha3
    have hd1 : pairDisagree k7MinusK3 ⊤ v w ↔ (!k7AdjBool v w) = true := hdis v w hvw
    have hd2 : pairDisagree k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) u w ↔
        (!k7AdjBool w u) = true := by
      have hcomm : pairDisagree k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) u w ↔
          pairDisagree k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) w u :=
        ⟨pairDisagree_symm, pairDisagree_symm⟩
      rw [hcomm]; exact hdis w u hwu
    have hd3 : pairDisagree k7MinusK3 ⊤ u v ↔ (!k7AdjBool u v) = true := hdis u v huv
    simp only [ha1, ha2, ha3, ha1', ha2', ha3', hd1, hd2, hd3,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true,
      and_assoc, or_assoc]
    split_ifs <;> rfl
  · have hnc : ¬ (u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
        (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part u =
        (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part v ∧
        (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part v =
        (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).part w) :=
      fun h ↦ hd ⟨h.1, h.2.1, h.2.2.1⟩
    rw [amortGOn_of_not_same_part k7MinusK3 ⊤ hnc]
    unfold k7AmortG
    simp only [hd, ↓reduceIte]
    by_cases huv : u = v
    · subst huv
      by_cases huw : u = w
      · subst huw; simp [optvOn_diag]
      · rw [optvOn_of_eq_left k7MinusK3 ⊤ huw]
        simp [huw, hdis u w huw]
    · by_cases hvw : v = w
      · subst hvw
        rw [optvOn_of_eq_right k7MinusK3 ⊤ huv]
        simp [huv, hdis u v huv]
      · have hwu : w = u := by tauto
        subst hwu
        rw [optvOn_of_eq_ends k7MinusK3 ⊤ huv]
        simp [huv, hdis w v huv]

/-- The single-cluster partition `⊤` of `Fin 7` is an optimal clustering of `K_7 - K_3` (with
optimal cost `3`). -/
theorem top_isOptimal_k7MinusK3 :
    IsOptimalClustering k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) := by
  rw [isOptimalClustering_iff, isOptimalClusteringOn_iff]
  intro Q
  -- Cost of `⊤` is `3` (the 3 missing edges inside `{0, 1, 2}`).
  have htop_cost : clusteringCostOn k7MinusK3 Finset.univ
      (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) = 3 := by
    have h2 := two_mul_clusteringCostOn_eq_sum_symmDiff k7MinusK3 Finset.univ
      (⊤ : Finpartition (Finset.univ : Finset (Fin 7)))
    rw [k7_parts_top, Finset.sum_singleton] at h2
    simp_rw [k7_closedNeighborOn_eq] at h2
    have hval : ∑ u : Fin 7, #(k7ClosedN u ∆ (Finset.univ : Finset (Fin 7))) = 6 := by decide
    omega
  change clusteringCostOn k7MinusK3 Finset.univ ⊤ ≤ clusteringCostOn k7MinusK3 Finset.univ Q
  rw [htop_cost]
  -- If `Q = ⊤`, cost is `3`; otherwise `Q` splits `Fin 7` into `≥ 2` clusters and cuts `≥ 4` edges!
  by_cases hQ : Q = ⊤
  · subst hQ; rw [htop_cost]
  · -- Pick any part `A ∈ Q.parts` with `1 ≤ #A ≤ 3` (since `Q ≠ ⊤`, `Q` has `≥ 2` parts,
    -- so the smallest part has size `≤ 3`).
    have hge2 : 2 ≤ #Q.parts := by
      by_contra hlt
      have hpos : 0 < #Q.parts :=
        Finset.card_pos.mpr (Q.parts_nonempty Finset.univ_nonempty.ne_empty)
      have h1 : #Q.parts = 1 := by omega
      obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
      have hA_eq : A = Finset.univ := by
        have := Q.biUnion_parts
        rw [hA, Finset.singleton_biUnion, id_eq] at this
        exact this
      apply hQ
      ext B
      simp only [hA, Finset.mem_singleton, hA_eq, k7_parts_top]
    have hex_small : ∃ A ∈ Q.parts, 1 ≤ #A ∧ #A ≤ 3 := by
      by_contra hno
      push Not at hno
      have hge4 : ∀ A ∈ Q.parts, 4 ≤ #A := fun A hA ↦
        hno A hA (Finset.card_pos.mpr (Q.nonempty_of_mem_parts hA))
      have hsum := Q.sum_card_parts
      have hlb : 8 ≤ ∑ A ∈ Q.parts, #A := by
        calc
          8 = 2 * 4 := by norm_num
          _ ≤ #Q.parts * 4 := Nat.mul_le_mul_right 4 hge2
          _ = ∑ _A ∈ Q.parts, 4 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ A ∈ Q.parts, #A := Finset.sum_le_sum hge4
      have hcard7 : #(Finset.univ : Finset (Fin 7)) = 7 := by decide
      omega
    obtain ⟨A, hA, hA1, hA3⟩ := hex_small
    -- Any subset `A ⊆ Fin 7` with `1 ≤ #A ≤ 3` has at least `4` edges to `univ \ A` in `K_7 - K_3`!
    have hdeg5 : ∀ u : Fin 7, 5 ≤ #(closedNeighborFinset k7MinusK3 u) := by
      intro u; rw [k7_closedNeighborFinset_eq]; revert u; decide
    have h4 : 4 ≤ ∑ u ∈ A, #(closedNeighborFinset k7MinusK3 u \ A) := by
      have hpt : ∀ u ∈ A, 5 - #A ≤ #(closedNeighborFinset k7MinusK3 u \ A) := by
        intro u _
        have h1 := hdeg5 u
        have h2 : #(closedNeighborFinset k7MinusK3 u) ≤
            #(closedNeighborFinset k7MinusK3 u \ A) + #A := by
          have := Finset.card_sdiff_add_card_inter (closedNeighborFinset k7MinusK3 u) A
          have := Finset.card_le_card (Finset.inter_subset_right
            (s₁ := closedNeighborFinset k7MinusK3 u) (s₂ := A))
          omega
        omega
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_const, smul_eq_mul] at hsum
      have hmul : 4 ≤ #A * (5 - #A) := by
        rcases (by omega : #A = 1 ∨ #A = 2 ∨ #A = 3) with h | h | h <;> rw [h] <;> norm_num
      omega
    have hord_ge : 8 ≤ orderedDisagreeCostOn k7MinusK3 Finset.univ Q := by
      rw [orderedDisagreeCostOn_eq_sum_symmDiff]
      -- `A` contributes `≥ 4`, and `univ \ A` contributes the symmetric `≥ 4` edges back to `A`!
      have hA_contrib : 4 ≤ ∑ u ∈ A, #(closedNeighborFinset k7MinusK3 u ∆ A) := by
        calc
          4 ≤ ∑ u ∈ A, #(closedNeighborFinset k7MinusK3 u \ A) := h4
          _ ≤ ∑ u ∈ A, #(closedNeighborFinset k7MinusK3 u ∆ A) := by
                refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_card ?_
                rw [symmDiff_def]; exact Finset.subset_union_left
      have hrest_contrib : 4 ≤ ∑ B ∈ Q.parts.erase A,
          ∑ u ∈ B, #(closedNeighborFinset k7MinusK3 u ∆ B) := by
        have hsym : ∑ u ∈ A, #(closedNeighborFinset k7MinusK3 u \ A) =
            ∑ v ∈ Finset.univ \ A, #(closedNeighborFinset k7MinusK3 v ∩ A) := by
          have hL : ∑ u ∈ A, #(closedNeighborFinset k7MinusK3 u \ A) =
              ∑ u ∈ A, ∑ v ∈ Finset.univ \ A,
                if v ∈ closedNeighborFinset k7MinusK3 u then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext v; simp [Finset.mem_filter, Finset.mem_sdiff, and_comm]
          have hR : ∑ v ∈ Finset.univ \ A, #(closedNeighborFinset k7MinusK3 v ∩ A) =
              ∑ v ∈ Finset.univ \ A, ∑ u ∈ A,
                if u ∈ closedNeighborFinset k7MinusK3 v then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
          rw [hL, hR, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [mem_closedNeighborFinset_comm]
        have hbi : (Q.parts.erase A).biUnion id = Finset.univ \ A := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨B, ⟨hBA, hBQ⟩, hxB⟩ hxA
            exact hBA (Q.eq_of_mem_parts hBQ hA hxB hxA)
          · intro hxA
            exact ⟨Q.part x, ⟨fun h ↦ hxA (h ▸ Q.mem_part (Finset.mem_univ x)),
              Q.part_mem.mpr (Finset.mem_univ x)⟩, Q.mem_part (Finset.mem_univ x)⟩
        have hdisj : ((Q.parts.erase A : Finset (Finset (Fin 7))) :
            Set (Finset (Fin 7))).PairwiseDisjoint id :=
          Q.supIndep.pairwiseDisjoint.subset (Finset.erase_subset A Q.parts)
        calc
          4 ≤ ∑ u ∈ A, #(closedNeighborFinset k7MinusK3 u \ A) := h4
          _ = ∑ v ∈ Finset.univ \ A, #(closedNeighborFinset k7MinusK3 v ∩ A) := hsym
          _ = ∑ B ∈ Q.parts.erase A, ∑ v ∈ B, #(closedNeighborFinset k7MinusK3 v ∩ A) := by
                rw [← hbi, Finset.sum_biUnion hdisj]; rfl
          _ ≤ ∑ B ∈ Q.parts.erase A, ∑ v ∈ B, #(closedNeighborFinset k7MinusK3 v ∆ B) := by
                refine Finset.sum_le_sum fun B hB ↦ Finset.sum_le_sum fun v _ ↦ ?_
                refine Finset.card_le_card fun x hx ↦ ?_
                have hBA : B ≠ A := (Finset.mem_erase.mp hB).1
                have hBQ : B ∈ Q.parts := (Finset.mem_erase.mp hB).2
                have hxN : x ∈ closedNeighborFinset k7MinusK3 v := (Finset.mem_inter.mp hx).1
                have hxA : x ∈ A := (Finset.mem_inter.mp hx).2
                have hxB : x ∉ B := fun h ↦ hBA (Q.eq_of_mem_parts hBQ hA h hxA)
                exact Finset.mem_symmDiff.mpr (Or.inl ⟨hxN, hxB⟩)
      have htot := Finset.add_sum_erase Q.parts
        (fun C ↦ ∑ u ∈ C, #(closedNeighborFinset k7MinusK3 u ∆ C)) hA
      have heq_f : ∀ C ∈ Q.parts,
          (∑ u ∈ C, #(closedNeighborOn k7MinusK3 Finset.univ u ∆ C)) =
          (∑ u ∈ C, #(closedNeighborFinset k7MinusK3 u ∆ C)) := fun C _ ↦
        Finset.sum_congr rfl fun u _ ↦ by
          rw [k7_closedNeighborOn_eq, k7_closedNeighborFinset_eq]
      rw [Finset.sum_congr rfl heq_f]
      omega
    have h2 := two_mul_clusteringCostOn k7MinusK3 Finset.univ Q
    omega

/-- **Counterexample to the literal coefficient `6` in Lemma `lem:g-ge-r3` (L433)**:
On `G = K_7 - K_3` with optimal clustering `P = ⊤`, `r_3^{++-} = 72` and
`6 ∑_{u ∈ C} |C \ N(u)|^2 = 72`, so the literal RHS is `144`, whereas
`∑_{C ∈ P} ∑_{u, v, w ∈ C} g(u, v, w) = 126 < 144` (and even `6 |V| E[OPT_t] = 126 < 144`). -/
theorem counterexample_g_ge_r3_coeff_six :
    IsOptimalClustering k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) ∧
    (∑ C ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts,
      ∑ u ∈ C, ∑ v ∈ C, ∑ w ∈ C,
        amortGOn k7MinusK3 (⊤ : Finpartition (Finset.univ : Finset (Fin 7))) u v w) <
      r3PPM k7MinusK3 Finset.univ ⊤ +
        6 * ∑ C ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 7))).parts,
          ∑ u ∈ C, #(C \ closedNeighborOn k7MinusK3 Finset.univ u) ^ 2 := by
  refine ⟨top_isOptimal_k7MinusK3, ?_⟩
  rw [r3PPM_eq, k7_parts_top]
  simp_rw [Finset.sum_singleton, k7_amortGOn_eq, k7_closedNeighborOn_eq]
  have hL : ∑ u : Fin 7, ∑ v : Fin 7, ∑ w : Fin 7, k7AmortG u v w = 126 := by decide
  have hR1 : ∑ u : Fin 7, ∑ v : Fin 7, ∑ w : Fin 7,
      (if isBadTri k7MinusK3 u v w then 1 else 0) = 72 := by
    have ha : ∀ a b : Fin 7, k7MinusK3.Adj a b ↔ k7AdjBool a b = true := fun a b ↦ by
      unfold k7AdjBool k7MinusK3
      exact (decide_eq_true_iff (p := a ≠ b ∧ ¬ (a.val < 3 ∧ b.val < 3))).symm
    have hbt : ∀ u v w : Fin 7, isBadTri k7MinusK3 u v w ↔
        (u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
          ((k7AdjBool u v && k7AdjBool v w && !k7AdjBool w u) ||
           (k7AdjBool u v && !k7AdjBool v w && k7AdjBool w u) ||
           (!k7AdjBool u v && k7AdjBool v w && k7AdjBool w u)) = true) := by
      intro u v w
      simp only [isBadTri_iff, ha, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.not_eq_true, and_assoc, or_assoc]
    simp_rw [hbt]
    decide
  have hR2 : ∑ u : Fin 7, #((Finset.univ : Finset (Fin 7)) \ k7ClosedN u) ^ 2 = 12 := by decide
  rw [hL, hR1, hR2]
  omega

end CounterexampleLemmaGGeR3

end Papers.arxiv_2603_12052

end

