module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Module

/-!
# Erosion Gap, Hilbert Radius, and Macbeath-to-Hilbert Containment

This module proves the three geometric preliminary lemmas from Section 2 of
Abdelkader and Mount, *"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`):
- Lemma 2.1 (`erosion_gap`): the Hausdorff distance between `K` and `K_δ` lies in `[δ, δ/γ]`.
- Lemma 2.2 (`hilbert_radius`): `K_δ ⊆ B_K(O, (1/2) ln (1/(δγ))) ⊆ K`.
- Lemma 2.3 (`macbeath_to_hilbert`):
  `B_K(x, (1/2) ln (1 + λ)) ⊆ M^λ_K(x) ⊆ B_K(x, (1/2) ln ((1 + λ)/(1 - λ)))`.

We also prove two direct consequences used in later sections:
- `hilbertBall_subset_macbeathRegion`: `B_K(x, r) ⊆ M^{e^{2r} - 1}_K(x)` for all `r ≥ 0`.
- `hilbertBall_origin_subset_smul`: `B_K(O, r) ⊆ (1 - e^{-2r}) K` for all `r ≥ 0`.

## Main results

* `Papers.arxiv_2607_28885.closedBall_subset_of_mem_erosion`
* `Papers.arxiv_2607_28885.erosion_gap`
* `Papers.arxiv_2607_28885.hilbert_radius`
* `Papers.arxiv_2607_28885.macbeath_to_hilbert`
* `Papers.arxiv_2607_28885.hilbertBall_subset_macbeathRegion`
* `Papers.arxiv_2607_28885.hilbertBall_origin_subset_smul`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology
open scoped Pointwise

/-! ### Section 2.2: Preconditioning, Perturbation, and Erosion -/

/-- Every point of the `δ`-erosion `K_δ` has the closed Euclidean ball of radius `δ` around it
contained inside `K`. -/
theorem closedBall_subset_of_mem_erosion {d : ℕ} {γ δ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hδ0 : 0 < δ) (hδ : 2 * δ ≤ γ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ erosion γ δ K) :
    Metric.closedBall y δ ⊆ (K : Set _) := by
  rcases mem_erosion_iff.1 hy with ⟨k, hk, rfl⟩
  intro z hz
  set α : ℝ := 2 * δ / γ
  have hα0 : 0 < α := div_pos (by linarith) hK.γ_pos
  have hα1 : α ≤ 1 := (div_le_one hK.γ_pos).2 hδ
  have hz' : ‖z - (1 - α) • k‖ ≤ δ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  set w : EuclideanSpace ℝ (Fin d) := α⁻¹ • (z - (1 - α) • k)
  have hw : w ∈ (K : Set _) := by
    apply hK.closedBall_subset
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hα0.le)]
    calc α⁻¹ * ‖z - (1 - α) • k‖ ≤ α⁻¹ * δ := by gcongr
      _ = γ / 2 := by dsimp [α]; field_simp [hK.γ_pos.ne', hδ0.ne']
  have hcomb : (1 - α) • k + α • w = z := by
    simp [w, smul_smul, mul_inv_cancel₀ hα0.ne']
  rw [← hcomb]
  exact K.convex hk hw (sub_nonneg.2 hα1) hα0.le (by ring)

/-- Every point of `K_δ` is at Euclidean distance at least `δ` from every boundary point of `K`. -/
theorem le_norm_sub_of_mem_frontier_of_mem_erosion {d : ℕ} {γ δ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hδ0 : 0 < δ) (hδ : 2 * δ ≤ γ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (K : Set _)) (hy : y ∈ erosion γ δ K) :
    δ ≤ ‖x - y‖ := by
  by_contra hlt
  push Not at hlt
  have hball : Metric.ball y δ ⊆ (K : Set _) :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_of_mem_erosion hK hδ0 hδ hy)
  have hint : x ∈ interior (K : Set _) :=
    mem_interior.2 ⟨Metric.ball y δ, hball, isOpen_ball,
      by simpa [Metric.mem_ball, dist_eq_norm] using hlt⟩
  exact hx.2 hint

/-- **Lemma 2.1 (`erosion_gap.lem`)**: For a `γ`-canonical convex body `K ⊆ ℝᵈ` (`d ≥ 1`) and
`0 < δ ≤ γ/2`, the Hausdorff distance between `K` and its `δ`-erosion `K_δ` is at least `δ`
and at most `δ / γ`. -/
theorem erosion_gap {d : ℕ} (hd : 1 ≤ d) {γ δ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hδ0 : 0 < δ) (hδ : 2 * δ ≤ γ) :
    δ ≤ Metric.hausdorffDist (K : Set _) (erosion γ δ K) ∧
      Metric.hausdorffDist (K : Set _) (erosion γ δ K) ≤ δ / γ := by
  have hγ := hK.γ_pos
  have hsub : erosion γ δ K ⊆ (K : Set _) := erosion_subset hK.zero_mem hγ hδ0.le hδ
  have hEdist_le : Metric.hausdorffEDist (K : Set _) (erosion γ δ K) ≤
      ENNReal.ofReal (δ / γ) := by
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · intro x hx
      refine ⟨(1 - 2 * δ / γ) • x, mem_erosion_iff.2 ⟨x, hx, rfl⟩, ?_⟩
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : x - (1 - 2 * δ / γ) • x = (2 * δ / γ) • x := by
        rw [sub_smul, one_smul]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hγ.le)]
      calc (2 * δ / γ) * ‖x‖ ≤ (2 * δ / γ) * (1 / 2) := by gcongr; exact hK.norm_le_half hx
        _ = δ / γ := by ring
    · intro y hy
      exact ⟨y, hsub hy, by simp⟩
  have hne_top : Metric.hausdorffEDist (K : Set _) (erosion γ δ K) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEdist_le
  constructor
  · let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : e ≠ 0 := by
      intro h0
      have hnorm : ‖e‖ = 0 := by rw [h0, norm_zero]
      simp [e] at hnorm
    set x₀ : EuclideanSpace ℝ (Fin d) := 0 + rayExit K 0 e • e
    have hx₀_K : x₀ ∈ (K : Set _) := add_rayExit_smul_mem hK.zero_mem he
    have hx₀_fr : x₀ ∈ frontier (K : Set _) := add_rayExit_smul_mem_frontier hK.zero_mem he
    have hinf : ENNReal.ofReal δ ≤ Metric.infEDist x₀ (erosion γ δ K) := by
      rw [Metric.le_infEDist]
      intro y hy
      rw [edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal
        (le_norm_sub_of_mem_frontier_of_mem_erosion hK hδ0 hδ hx₀_fr hy)
    have hle : ENNReal.ofReal δ ≤ Metric.hausdorffEDist (K : Set _) (erosion γ δ K) :=
      hinf.trans (Metric.infEDist_le_hausdorffEDist_of_mem hx₀_K)
    rw [Metric.hausdorffDist]
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).1 hle
  · rw [Metric.hausdorffDist]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hδ0.le hγ.le) hEdist_le

/-- **Lemma 2.2 (`hilbert-radius.lem`)**: Given a convex body `K` in `γ`-canonical form and
`0 < δ ≤ γ / 2`, `K_δ ⊆ B_K(O, (1/2) ln (1 / (δ γ))) ⊆ K`. -/
theorem hilbert_radius {d : ℕ} {γ δ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hδ0 : 0 < δ) (hδ : 2 * δ ≤ γ) :
    erosion γ δ K ⊆ hilbertBall K 0 ((1 / 2) * Real.log (1 / (δ * γ))) ∧
      hilbertBall K 0 ((1 / 2) * Real.log (1 / (δ * γ))) ⊆ (K : Set _) := by
  refine ⟨?_, hilbertBall_subset K 0 _⟩
  intro x hx
  have hγ := hK.γ_pos
  have hγ1 := hK.γ_le_one
  have hx_int : x ∈ interior (K : Set _) := by
    have hball : Metric.ball x δ ⊆ (K : Set _) :=
      Metric.ball_subset_closedBall.trans (closedBall_subset_of_mem_erosion hK hδ0 hδ hx)
    exact mem_interior.2 ⟨Metric.ball x δ, hball, isOpen_ball, Metric.mem_ball_self hδ0⟩
  refine mem_hilbertBall_iff.2 ⟨hx_int, ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp only [hilbertDist_self]
    have hdg : δ * γ ≤ 1 / 2 := by nlinarith
    have hgt1 : 1 ≤ 1 / (δ * γ) := by
      rw [one_le_div (mul_pos hδ0 hγ)]
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg hgt1)
  · have hform := hilbertDist_eq_half_log_cross_ratio hK.zero_mem_interior hx_int (Ne.symm hx0)
    simp only [zero_add, zero_sub, sub_zero] at hform
    rw [hform]
    set O' : EuclideanSpace ℝ (Fin d) := rayExit K 0 (-x) • (-x)
    set x' : EuclideanSpace ℝ (Fin d) := rayExit K 0 x • x
    have hO'_fr : O' ∈ frontier (K : Set _) := by
      simpa [O'] using add_rayExit_smul_mem_frontier hK.zero_mem (neg_ne_zero.2 hx0)
    have hx'_fr : x' ∈ frontier (K : Set _) := by
      simpa [x'] using add_rayExit_smul_mem_frontier hK.zero_mem hx0
    have hO'_K : O' ∈ (K : Set _) := by
      simpa [O'] using add_rayExit_smul_mem hK.zero_mem (neg_ne_zero.2 hx0)
    have hx'_K : x' ∈ (K : Set _) := by
      simpa [x'] using add_rayExit_smul_mem hK.zero_mem hx0
    have hx_K : x ∈ (K : Set _) := interior_subset hx_int
    have h1 : ‖O' - x‖ ≤ 1 := by
      calc ‖O' - x‖ ≤ ‖O'‖ + ‖x‖ := norm_sub_le O' x
        _ ≤ 1 / 2 + 1 / 2 := add_le_add (hK.norm_le_half hO'_K) (hK.norm_le_half hx_K)
        _ = 1 := by norm_num
    have h2 : δ ≤ ‖x - x'‖ := by
      rw [norm_sub_rev]
      exact le_norm_sub_of_mem_frontier_of_mem_erosion hK hδ0 hδ hx'_fr hx
    have h3 : γ / 2 ≤ ‖O'‖ := hK.half_γ_le_norm_of_mem_frontier hO'_fr
    have h4 : ‖-x'‖ ≤ 1 / 2 := by
      simpa using hK.norm_le_half hx'_K
    have hO'0_pos : 0 < ‖O'‖ := lt_of_lt_of_le (half_pos hγ) h3
    have hxx'_pos : 0 < ‖x - x'‖ := lt_of_lt_of_le hδ0 h2
    have hO'x_pos : 0 < ‖O' - x‖ := by
      have htm : 0 < rayExit K 0 (-x) := rayExit_pos hK.zero_mem_interior (neg_ne_zero.2 hx0)
      have heq : O' - x = (-(rayExit K 0 (-x) + 1)) • x := by dsimp [O']; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      exact mul_pos (by linarith) (norm_pos_iff.2 hx0)
    have h0x'_pos : 0 < ‖-x'‖ := by
      have htp : 0 < rayExit K 0 x := rayExit_pos hK.zero_mem_interior hx0
      have heq : -x' = (-rayExit K 0 x) • x := by dsimp [x']; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos htp]
      exact mul_pos htp (norm_pos_iff.2 hx0)
    have hprod_pos : 0 < (‖O' - x‖ / ‖O'‖) * (‖-x'‖ / ‖x - x'‖) := by positivity
    have hprod_le : (‖O' - x‖ / ‖O'‖) * (‖-x'‖ / ‖x - x'‖) ≤ 1 / (δ * γ) := by
      calc (‖O' - x‖ / ‖O'‖) * (‖-x'‖ / ‖x - x'‖)
          = (‖O' - x‖ / ‖x - x'‖) * (‖-x'‖ / ‖O'‖) := by ring
        _ ≤ (1 / δ) * ((1 / 2) / (γ / 2)) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact div_le_div₀ zero_le_one h1 hδ0 h2
            · exact div_le_div₀ (by norm_num) h4 (half_pos hγ) h3
        _ = 1 / (δ * γ) := by field_simp [hδ0.ne', hγ.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hprod_pos hprod_le) (by norm_num)

/-! ### Section 2.3: Macbeath Regions and Hilbert Balls -/

/-- **Lemma 2.3 (`macbeath-to-hilbert.lem`)**: For any convex body `K ⊆ ℝᵈ`, any `x ∈ int(K)`,
and any `0 ≤ λ < 1`,
`B_K(x, (1/2) ln (1 + λ)) ⊆ M^λ_K(x) ⊆ B_K(x, (1/2) ln ((1 + λ)/(1 - λ)))`. -/
theorem macbeath_to_hilbert {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    hilbertBall K x ((1 / 2) * Real.log (1 + lam)) ⊆ macbeathRegion K lam x ∧
      macbeathRegion K lam x ⊆ hilbertBall K x ((1 / 2) * Real.log ((1 + lam) / (1 - lam))) := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · constructor
    · intro y hy
      rcases mem_hilbertBall_iff.1 hy with ⟨hy_int, hdist⟩
      simp only [add_zero, Real.log_one, mul_zero] at hdist
      have hyx : x = y :=
        (hilbertDist_eq_zero_iff hx hy_int).1 (le_antisymm hdist (hilbertDist_nonneg hx hy_int))
      subst hyx
      exact center_mem_macbeathRegion (interior_subset hx) 0
    · intro y hy
      rw [macbeathRegion_zero (interior_subset hx), mem_singleton_iff] at hy
      subst hy
      simpa using center_mem_hilbertBall hx le_rfl
  · constructor
    · intro y hy
      rcases mem_hilbertBall_iff.1 hy with ⟨hy_int, hdist⟩
      by_cases hxy : x = y
      · subst hxy; exact center_mem_macbeathRegion (interior_subset hx) lam
      have hv : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
      have hv' : x - y ≠ 0 := sub_ne_zero.2 hxy
      set tp := rayExit K x (y - x)
      set tm := rayExit K x (x - y)
      have htp : 1 < tp := one_lt_rayExit_sub hx hy_int hxy
      have htm : 0 < tm := rayExit_pos hx hv'
      have hdist_eq : hilbertDist K x y =
          (1 / 2) * Real.log (((tm + 1) / tm) * (tp / (tp - 1))) :=
        hilbertDist_eq_half_log_funk hx hy_int hxy
      rw [hdist_eq] at hdist
      have hlog : Real.log (((tm + 1) / tm) * (tp / (tp - 1))) ≤ Real.log (1 + lam) := by linarith
      have hprod : ((tm + 1) / tm) * (tp / (tp - 1)) ≤ 1 + lam :=
        (Real.log_le_log_iff (by positivity) (by linarith)).1 hlog
      have hr1_gt1 : 1 < (tm + 1) / tm := by rw [one_lt_div htm]; linarith
      have hr2_gt1 : 1 < tp / (tp - 1) := by rw [one_lt_div (sub_pos.2 htp)]; linarith
      have htm_le : (tm + 1) / tm ≤ 1 + lam := by
        nlinarith [div_pos (by linarith : 0 < tm + 1) htm]
      have htp_le : tp / (tp - 1) ≤ 1 + lam := by
        nlinarith [div_pos (by linarith : 0 < tp) (sub_pos.2 htp)]
      have hinv_le : lam⁻¹ ≤ tm := by
        have h1 : tm + 1 ≤ (1 + lam) * tm := (div_le_iff₀ htm).1 htm_le
        have h2 : 1 ≤ lam * tm := by linarith
        exact (inv_le_iff_one_le_mul₀' hlam_pos).2 h2
      have hinv_le' : lam⁻¹ ≤ tp := by
        have h1 : tp / (tp - 1) ≤ 1 / (1 - lam) := by
          refine htp_le.trans ?_
          rw [le_div_iff₀ (sub_pos.2 hlam1)]
          nlinarith
        have h2 : tp * (1 - lam) ≤ tp - 1 := by
          have := (div_le_div_iff₀ (sub_pos.2 htp) (sub_pos.2 hlam1)).1 h1
          linarith
        have h3 : 1 ≤ lam * tp := by linarith
        exact (inv_le_iff_one_le_mul₀' hlam_pos).2 h3
      rw [mem_macbeathRegion_of_pos hlam_pos]
      refine ⟨(add_smul_mem_iff_le_rayExit (interior_subset hx) hv (inv_nonneg.2 hlam0)).2 hinv_le',
        ?_⟩
      have hsub_eq : x - lam⁻¹ • (y - x) = x + lam⁻¹ • (x - y) := by module
      rw [hsub_eq]
      exact (add_smul_mem_iff_le_rayExit (interior_subset hx) hv' (inv_nonneg.2 hlam0)).2 hinv_le
    · intro y hy
      by_cases hxy : x = y
      · subst hxy
        refine mem_hilbertBall_iff.2 ⟨hx, ?_⟩
        simp only [hilbertDist_self]
        refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
        rw [one_le_div (sub_pos.2 hlam1)]
        linarith
      rw [mem_macbeathRegion_of_pos hlam_pos] at hy
      have hv : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
      have hv' : x - y ≠ 0 := sub_ne_zero.2 hxy
      have htp_ge : lam⁻¹ ≤ rayExit K x (y - x) :=
        (add_smul_mem_iff_le_rayExit (interior_subset hx) hv (inv_nonneg.2 hlam0)).1 hy.1
      have htm_ge : lam⁻¹ ≤ rayExit K x (x - y) := by
        have hsub_eq : x + lam⁻¹ • (x - y) = x - lam⁻¹ • (y - x) := by module
        exact (add_smul_mem_iff_le_rayExit (interior_subset hx) hv' (inv_nonneg.2 hlam0)).1
          (by rw [hsub_eq]; exact hy.2)
      have h1lt_inv : 1 < lam⁻¹ := one_lt_inv₀ hlam_pos |>.2 hlam1
      have htp_gt1 : 1 < rayExit K x (y - x) := h1lt_inv.trans_le htp_ge
      have hy_int : y ∈ interior (K : Set _) := by
        have hmem := (add_smul_mem_interior_iff_lt_rayExit hx hv zero_le_one).2 htp_gt1
        simpa using hmem
      refine mem_hilbertBall_iff.2 ⟨hy_int, ?_⟩
      set tp := rayExit K x (y - x)
      set tm := rayExit K x (x - y)
      have htm_pos : 0 < tm := (inv_pos.2 hlam_pos).trans_le htm_ge
      have hdist_eq : hilbertDist K x y =
          (1 / 2) * Real.log (((tm + 1) / tm) * (tp / (tp - 1))) :=
        hilbertDist_eq_half_log_funk hx hy_int hxy
      rw [hdist_eq]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
      have hr1 : (tm + 1) / tm ≤ 1 + lam := by
        rw [div_le_iff₀ htm_pos]
        have : 1 ≤ lam * tm := (inv_le_iff_one_le_mul₀' hlam_pos).1 htm_ge
        linarith
      have hr2 : tp / (tp - 1) ≤ 1 / (1 - lam) := by
        rw [div_le_div_iff₀ (sub_pos.2 htp_gt1) (sub_pos.2 hlam1), one_mul]
        have : 1 ≤ lam * tp := (inv_le_iff_one_le_mul₀' hlam_pos).1 htp_ge
        linarith
      calc ((tm + 1) / tm) * (tp / (tp - 1))
          ≤ (1 + lam) * (1 / (1 - lam)) :=
            mul_le_mul hr1 hr2 (by positivity) (by linarith)
        _ = (1 + lam) / (1 - lam) := by ring

/-- Any Hilbert ball `B_K(x, r)` is contained in the expanded Macbeath region
`M^{exp(2r) - 1}_K(x)`. -/
theorem hilbertBall_subset_macbeathRegion {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (K : Set _)) (r : ℝ) :
    hilbertBall K x r ⊆ macbeathRegion K (Real.exp (2 * r) - 1) x := by
  intro y hy
  rcases mem_hilbertBall_iff.1 hy with ⟨hy_int, hdist⟩
  by_cases hxy : x = y
  · subst hxy; exact center_mem_macbeathRegion (interior_subset hx) _
  have hdist_pos : 0 < hilbertDist K x y := by
    refine lt_of_le_of_ne (hilbertDist_nonneg hx hy_int) ?_
    intro h0
    exact hxy ((hilbertDist_eq_zero_iff hx hy_int).1 h0.symm)
  have hr_pos : 0 < r := hdist_pos.trans_le hdist
  set L : ℝ := Real.exp (2 * r) - 1
  have hL_pos : 0 < L := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  have hv : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have hv' : x - y ≠ 0 := sub_ne_zero.2 hxy
  set tp := rayExit K x (y - x)
  set tm := rayExit K x (x - y)
  have htp : 1 < tp := one_lt_rayExit_sub hx hy_int hxy
  have htm : 0 < tm := rayExit_pos hx hv'
  have hdist_eq : hilbertDist K x y =
      (1 / 2) * Real.log (((tm + 1) / tm) * (tp / (tp - 1))) :=
    hilbertDist_eq_half_log_funk hx hy_int hxy
  rw [hdist_eq] at hdist
  have hlog : Real.log (((tm + 1) / tm) * (tp / (tp - 1))) ≤ 2 * r := by linarith
  have hprod : ((tm + 1) / tm) * (tp / (tp - 1)) ≤ Real.exp (2 * r) :=
    (Real.log_le_iff_le_exp (by positivity)).1 hlog
  have hr1_gt1 : 1 < (tm + 1) / tm := by rw [one_lt_div htm]; linarith
  have hr2_gt1 : 1 < tp / (tp - 1) := by rw [one_lt_div (sub_pos.2 htp)]; linarith
  have htm_le : (tm + 1) / tm ≤ Real.exp (2 * r) := by
    nlinarith [div_pos (by linarith : 0 < tm + 1) htm]
  have htp_le : tp / (tp - 1) ≤ Real.exp (2 * r) := by
    nlinarith [div_pos (by linarith : 0 < tp) (sub_pos.2 htp)]
  have hinv_tm : L⁻¹ ≤ tm := by
    have h1 : tm + 1 ≤ (L + 1) * tm := by
      have := (div_le_iff₀ htm).1 htm_le
      dsimp [L]; linarith
    exact (inv_le_iff_one_le_mul₀' hL_pos).2 (by linarith)
  have hinv_tp : L⁻¹ ≤ tp := by
    have h1 : tp ≤ (L + 1) * (tp - 1) := by
      have := (div_le_iff₀ (sub_pos.2 htp)).1 htp_le
      dsimp [L]; linarith
    have h2 : 1 ≤ L * tp := by nlinarith
    exact (inv_le_iff_one_le_mul₀' hL_pos).2 h2
  rw [mem_macbeathRegion_of_pos hL_pos]
  refine ⟨(add_smul_mem_iff_le_rayExit (interior_subset hx) hv (inv_nonneg.2 hL_pos.le)).2 hinv_tp,
    ?_⟩
  have hsub_eq : x - L⁻¹ • (y - x) = x + L⁻¹ • (x - y) := by module
  rw [hsub_eq]
  exact (add_smul_mem_iff_le_rayExit (interior_subset hx) hv' (inv_nonneg.2 hL_pos.le)).2 hinv_tm

/-- Every Hilbert ball `B_K(O, r)` centered at the origin `0 ∈ int(K)` lies inside the scaled
copy `(1 - exp(-2r)) K`. -/
theorem hilbertBall_origin_subset_smul {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K : Set _)) (r : ℝ) :
    hilbertBall K 0 r ⊆ (1 - Real.exp (-(2 * r))) • (K : Set _) := by
  intro x hx
  rcases mem_hilbertBall_iff.1 hx with ⟨hx_int, hdist⟩
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, interior_subset h0, smul_zero _⟩
  have htp : 1 < rayExit K 0 x := by
    simpa using one_lt_rayExit_sub h0 hx_int (Ne.symm hx0)
  have hfunk_le : funkDist K 0 x ≤ 2 * r := by
    have hfn : 0 ≤ funkDist K x 0 := funkDist_nonneg hx_int h0
    rw [hilbertDist_eq_avg_funk] at hdist
    linarith
  rw [funkDist_eq_log_rayExit (Ne.symm hx0), sub_zero] at hfunk_le
  set tp := rayExit K 0 x
  have hratio : tp / (tp - 1) ≤ Real.exp (2 * r) :=
    (Real.log_le_iff_le_exp (div_pos (by linarith) (sub_pos.2 htp))).1 hfunk_le
  have htp_ge : 1 / (1 - Real.exp (-(2 * r))) ≤ tp := by
    have hexp_pos : 0 < Real.exp (2 * r) := Real.exp_pos _
    have hexp_gt1 : 1 < Real.exp (2 * r) := by
      have hpos : 0 < funkDist K 0 x := funkDist_pos h0 hx_int (Ne.symm hx0)
      have hfn : 0 ≤ funkDist K x 0 := funkDist_nonneg hx_int h0
      have hrp : 0 < r := by rw [hilbertDist_eq_avg_funk] at hdist; linarith
      exact Real.one_lt_exp_iff.2 (by linarith)
    have h1sub : 0 < 1 - Real.exp (-(2 * r)) := by
      rw [Real.exp_neg, sub_pos, inv_lt_one₀ hexp_pos]
      exact hexp_gt1
    rw [div_le_iff₀ h1sub]
    have h2 : tp ≤ Real.exp (2 * r) * (tp - 1) := (div_le_iff₀ (sub_pos.2 htp)).1 hratio
    have h3 : Real.exp (-(2 * r)) * tp ≤ tp - 1 := by
      rw [Real.exp_neg]
      have := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hexp_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul] at this
    linarith
  have h1sub_pos : 0 < 1 - Real.exp (-(2 * r)) := by
    have hpos : 0 < funkDist K 0 x := funkDist_pos h0 hx_int (Ne.symm hx0)
    have hfn : 0 ≤ funkDist K x 0 := funkDist_nonneg hx_int h0
    have hrp : 0 < r := by rw [hilbertDist_eq_avg_funk] at hdist; linarith
    rw [Real.exp_neg, sub_pos, inv_lt_one₀ (Real.exp_pos _)]
    exact Real.one_lt_exp_iff.2 (by linarith)
  refine ⟨(1 - Real.exp (-(2 * r)))⁻¹ • x, ?_,
    by dsimp; rw [smul_smul, mul_inv_cancel₀ h1sub_pos.ne', one_smul]⟩
  have hmem := (add_smul_mem_iff_le_rayExit (interior_subset h0) hx0 (inv_nonneg.2 h1sub_pos.le)).2
    (by simpa [one_div] using htp_ge)
  simpa using hmem

end Papers.arxiv_2607_28885
