/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.WitnessesAndErrata

import Mathlib.Tactic.FinCases

/-!
# Additional Connected-Graph Source Discrepancy Counterexamples

Compiling simple-graph (`cycle4Graph` and `(⊤ : SimpleGraph (Fin 4))`) counterexamples witnessing
the remaining discrepancies in `arXiv:2605.26180v1`: Definition 1 (`< |F|` vs `≤ |F|`), Section
3.3 Eq. (16) column-vs-row prose and Appendix C line 1392, Section 4.1 (`MaxCut` `S = ∅ / V`),
Section 4.2 (`MaxSigMin` ambient `σ_min(B_F^α D_S) = 0`), Section 4.3 (`MaxVol` oversampled
`det(T^α_S) = 0`), and Section 5.1 (`MaxCov` dynamic `ε(S)` non-submodularity and positive-part
marginal gap).

## Main declarations

* `errata_def1_strict_lt_counterexample`
* `errata_eq_talpha_column_vs_row_and_appC_counterexample`
* `errata_maxcut_boundary_and_greedy_counterexample`
* `errata_maxsigmin_ambient_minSingularValue_zero`
* `errata_maxvol_oversampled_det_zero`
* `errata_maxcov_dynamic_param_counterexample`

## Source correspondence & errata

* `elsarticle-template.tex`: Definition 1 (lines 309–315), Section 3.3 Eq. `\eqref{Talpha}` (lines
  376–380), Appendix C (line 1392), Section 4.1 (lines 615–624), Section 4.2 (line 689), Section
  4.3 (lines 922–954, 976), Section 5.1 (lines 991–1012, 1039). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix SimpleGraph
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_26180

/-- Definition 1 (`elsarticle-template.tex:309-315`) counterexample on connected `cycle4Graph`:
`x = ![1, 1, 0, 0]` belongs to `IsFracBandlimited cycle4Gft {0, 1}` with spectral support size
`2 = F.card < 4`, so `IsBandwidthLimited cycle4Gft F.card x` fails while
`IsBandwidthLimited cycle4Gft (F.card + 1) x` holds. -/
theorem errata_def1_strict_lt_counterexample :
    let F : Finset (Fin 4) := {0, 1}
    let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]
    cycle4Graph.Connected ∧ F.card < Fintype.card (Fin 4) ∧
      IsFracBandlimited cycle4Gft F x ∧
      Nat.card {i : Fin 4 // ((cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ x.ofLp) i ≠ 0} =
        F.card ∧
      ¬ IsBandwidthLimited cycle4Gft F.card x ∧
      IsBandwidthLimited cycle4Gft (F.card + 1) x := by
  dsimp only
  let F : Finset (Fin 4) := {0, 1}
  let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0]
  have hx_spec : (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ x.ofLp = ![(1 : ℂ), 1, 0, 0] := by
    rw [cycle4Gft_eq_of]
    ext k; fin_cases k <;> simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hx_bl : IsFracBandlimited cycle4Gft F x := by
    rw [isFracBandlimited_iff_spectrum_support, hx_spec]
    intro k hk; fin_cases k <;> simp [F] at hk ⊢
  have hcard :
      Nat.card {i : Fin 4 // ((cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ x.ofLp) i ≠ 0} =
        F.card := by
    have hiff : ∀ i : Fin 4, (![(1 : ℂ), 1, 0, 0] : Fin 4 → ℂ) i ≠ 0 ↔ i ∈ F := fun i ↦ by
      fin_cases i <;> simp [F]
    rw [hx_spec, Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  exact ⟨cycle4Graph_connected, by decide, hx_bl, hcard,
    by rw [isBandwidthLimited_iff, hcard]; exact fun h ↦ lt_irrefl _ h.2,
    isBandwidthLimited_succ_of_isFracBandlimited (by decide) hx_bl⟩

/-- Connected-graph counterexamples for Section 3.3 Eq. (16) column-vs-row prose
(`elsarticle-template.tex:376-380`) on `(K₄, k4GftB)` and Appendix C line 1392 on
`(cycle4Graph, cycle4Gft)`. -/
theorem errata_eq_talpha_column_vs_row_and_appC_counterexample :
    let w : Fin 4 → ℝ := ![4, 3, 2, 1]
    let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    (⊤ : SimpleGraph (Fin 4)).Connected ∧ cycle4Graph.Connected ∧
      fracLocalizationMatrix k4GftB w 0 1 ≠
        ((k4GftB : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (w i : ℂ)) *
          (k4GftB : Matrix (Fin 4) (Fin 4) ℂ)ᴴ) 0 1 ∧
      ((mpReconMatrix cycle4Gft {0, 2} {0}).toEuclideanLin
          ((vertexLimiting {0, 2}).toEuclideanLin x)).ofLp 1 = 1 ∧
      ((vertexLimiting {0, 2} * spectralLimiting cycle4Gft {0}).toEuclideanLin
          ((vertexLimiting {0, 2}).toEuclideanLin x)).ofLp 1 = 0 := by
  dsimp only
  let w : Fin 4 → ℝ := ![4, 3, 2, 1]
  let x : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  have h1 : fracLocalizationMatrix k4GftB w 0 1 = (12 / 49 : ℂ) := by
    rw [fracLocalizationMatrix_apply, k4GftB_eq_of, Fin.sum_univ_four]
    simp [w]; norm_num
  have h2 : ((k4GftB : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (w i : ℂ)) *
      (k4GftB : Matrix (Fin 4) (Fin 4) ℂ)ᴴ) 0 1 = (-2 / 7 : ℂ) := by
    rw [k4GftB_eq_of]
    simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, Fin.sum_univ_four, w]
    simp; norm_num
  have hrec : PermitsPerfectRecovery cycle4Gft {0, 2} {0} :=
    errata_thm3_out_of_band_counterexample.2.2.2.1
  have hx_bl : IsFracBandlimited cycle4Gft {0} x :=
    errata_thm3_out_of_band_counterexample.2.2.2.2.2.2.2.2.1
  have hmp : ((mpReconMatrix cycle4Gft {0, 2} {0}).toEuclideanLin
      ((vertexLimiting {0, 2}).toEuclideanLin x)).ofLp 1 = 1 := by
    rw [reconstruct_sampled_eq, mpReconMatrix_reconstruct_eq hrec hx_bl]
    simp [x]
  have hds : ((vertexLimiting {0, 2} * spectralLimiting cycle4Gft {0}).toEuclideanLin
      ((vertexLimiting {0, 2}).toEuclideanLin x)).ofLp 1 = 0 := by
    change ((vertexLimiting {0, 2} * spectralLimiting cycle4Gft {0}) *ᵥ
      ((vertexLimiting {0, 2}).toEuclideanLin x).ofLp) 1 = 0
    rw [← Matrix.mulVec_mulVec, vertexLimiting_def, mulVec_diagonal]; simp
  exact ⟨k4Graph_connected, cycle4Graph_connected, by rw [h1, h2]; norm_num, hmp, hds⟩

/-- Section 4.1 (`MaxCut`, `elsarticle-template.tex:615-624`, Table 1 Row 1) boundary
counterexample on connected `cycle4Graph`: at `S = ∅` the unshifted Laplacian `cutoffSubmatrix` is
singular (`cutoffFreq = 0`), at `S = univ` the complement is empty (`cutoffMinEig = 0`), while on
`S = {0, 2}` `cutoffSubmatrix` is `PosDef` with `0 < cutoffFreq`. -/
theorem errata_maxcut_boundary_and_greedy_counterexample :
    let δ : Fin 4 → ℝ := ![0, 2, 2, 4]
    cycle4Graph.Connected ∧
      ¬ IsUnit (cutoffSubmatrix cycle4Gft δ 1 1 ∅) ∧
      cutoffMinEig cycle4Gft δ 1 1 ∅ = 0 ∧
      cutoffFreq cycle4Gft δ 1 1 ∅ = 0 ∧
      ¬ (Finset.univ \ (Finset.univ : Finset (Fin 4))).Nonempty ∧
      cutoffMinEig cycle4Gft δ 1 1 Finset.univ = 0 ∧
      (cutoffSubmatrix cycle4Gft δ 1 1 {0, 2}).PosDef ∧
      0 < cutoffFreq cycle4Gft δ 1 1 {0, 2} := by
  dsimp only
  let δ : Fin 4 → ℝ := ![0, 2, 2, 4]
  let φ₀ : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  have hφ₀_ne : φ₀ ≠ 0 := fun h ↦ by simpa [φ₀] using congrFun (congrArg WithLp.ofLp h) 0
  have hφ₀_vl : IsVertexLimited (Finset.univ \ (∅ : Finset (Fin 4))) φ₀ := by
    rw [isVertexLimited_iff_support]; intro v hv; simp at hv
  have hLφ₀ : (fracShiftMatrix cycle4Gft δ 1 ^ 1).toEuclideanLin φ₀ = 0 := by
    apply PiLp.ext; intro v
    rw [pow_one]
    change (fracShiftMatrix cycle4Gft δ 1 *ᵥ φ₀.ofLp) v = 0
    have hFφ : (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ φ₀.ofLp = ![(2 : ℂ), 0, 0, 0] := by
      rw [cycle4Gft_eq_of]
      ext k; fin_cases k <;> simp [φ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
    rw [fracShiftMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hFφ]
    have hd : diagonal (fun i : Fin 4 ↦ ((δ i ^ (1 : ℝ) : ℝ) : ℂ)) *ᵥ ![(2 : ℂ), 0, 0, 0] = 0 :=
      by ext i; rw [mulVec_diagonal]; fin_cases i <;> simp [δ]
    rw [hd, Matrix.mulVec_zero, Pi.zero_apply]
  have hker : ¬ IsUnit (cutoffSubmatrix cycle4Gft δ 1 1 ∅) := by
    intro hunit
    let ψ₀ : (Finset.univ \ (∅ : Finset (Fin 4)) : Finset (Fin 4)) → ℂ := fun _ ↦ 1
    have hmul : cutoffSubmatrix cycle4Gft δ 1 1 ∅ *ᵥ ψ₀ = 0 := by
      ext ⟨u, hu⟩
      have h1 : fracShiftMatrix cycle4Gft δ 1 *ᵥ φ₀.ofLp = 0 := by
        ext i
        have hi : ((fracShiftMatrix cycle4Gft δ 1 ^ 1).toEuclideanLin φ₀).ofLp i = 0 := by
          rw [hLφ₀]; rfl
        rw [pow_one] at hi
        exact hi
      have hsq : ((fracShiftMatrix cycle4Gft δ 1 ^ 2) *ᵥ φ₀.ofLp) u = 0 := by
        rw [pow_two, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]; simp
      rw [cutoffSubmatrix_def, mul_one, Matrix.mulVec, dotProduct]
      calc ∑ x : (Finset.univ \ (∅ : Finset (Fin 4)) : Finset (Fin 4)),
            submatrixSlice (fracShiftMatrix cycle4Gft δ 1 ^ 2) _ _ ⟨u, hu⟩ x * ψ₀ x
          = ∑ x : Fin 4, (fracShiftMatrix cycle4Gft δ 1 ^ 2) u x * φ₀.ofLp x := by
            let e : (Finset.univ \ (∅ : Finset (Fin 4)) : Finset (Fin 4)) ≃ Fin 4 :=
              { toFun := Subtype.val
                invFun := fun i ↦ ⟨i, by simp⟩
                left_inv := fun _ ↦ Subtype.ext rfl
                right_inv := fun _ ↦ rfl }
            have hφ₀_one : ∀ j : Fin 4, φ₀.ofLp j = 1 := fun j ↦ by fin_cases j <;> simp [φ₀]
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp [e, ψ₀, hφ₀_one]
        _ = 0 := hsq
    have hψ0_ne : ψ₀ ≠ 0 := fun h ↦ by simpa [ψ₀] using congrFun h ⟨0, by decide⟩
    exact hψ0_ne ((Matrix.mulVec_injective_iff_isUnit.mpr hunit) (by rw [hmul, Matrix.mulVec_zero]))
  have hcut_empty : cutoffFreq cycle4Gft δ 1 1 ∅ = 0 := by
    have hle := cutoffFreq_le_rayleigh cycle4Gft δ 1 one_ne_zero (by decide) hφ₀_vl hφ₀_ne
    rw [hLφ₀, norm_zero, zero_div, Real.zero_rpow (by positivity)] at hle
    exact le_antisymm hle (cutoffFreq_nonneg _ _ _ _ _)
  have hmin_empty : cutoffMinEig cycle4Gft δ 1 1 ∅ = 0 := by
    have h := hcut_empty
    rw [cutoffFreq_of_ne_zero _ _ _ one_ne_zero] at h
    exact (Real.rpow_eq_zero (cutoffMinEig_nonneg _ _ _ _ _) (by positivity)).mp h
  have hwit := cycle4_joint_sampling_framework_witness
  exact ⟨cycle4Graph_connected, hker, hmin_empty, hcut_empty, by decide,
    cutoffMinEig_of_not_nonempty _ _ _ _ (by decide), hwit.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hwit.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Section 4.2 (`MaxSigMin`, `elsarticle-template.tex:689-693`) counterexample on connected
`cycle4Graph`: `S = {0, 2}` permits perfect recovery on `F = {0, 1}` with strictly positive
`(F^{-α}_{S F}).minSingularValue = (B_F^α * D_S).minPosSingularValue`, yet the ambient
`N × N` matrix `B_F^α * D_S` satisfies `minSingularValue = 0`. -/
theorem errata_maxsigmin_ambient_minSingularValue_zero :
    let F : Finset (Fin 4) := {0, 1}; let S : Finset (Fin 4) := {0, 2}
    cycle4Graph.Connected ∧ F.card < Fintype.card (Fin 4) ∧
      PermitsPerfectRecovery cycle4Gft S F ∧
      0 < (submatrixSlice (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ S F).minSingularValue ∧
      (spectralLimiting cycle4Gft F * vertexLimiting S).minPosSingularValue =
        (submatrixSlice (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ S F).minSingularValue ∧
      (spectralLimiting cycle4Gft F * vertexLimiting S).minSingularValue = 0 := by
  dsimp only
  let F : Finset (Fin 4) := {0, 1}; let S : Finset (Fin 4) := {0, 2}
  have hrec : PermitsPerfectRecovery cycle4Gft S F :=
    cycle4_joint_sampling_framework_witness.2.2.2.2.2.1
  exact ⟨cycle4Graph_connected, by decide, hrec,
    minSingularValue_submatrixSlice_pos (by decide) hrec,
    minPosSingularValue_spectralLimiting_mul_vertexLimiting_eq hrec,
    minSingularValue_spectralLimiting_mul_vertexLimiting_eq_zero_of_card_lt cycle4Gft S (by decide)⟩

/-- Section 4.3 (`MaxVol`, `elsarticle-template.tex:952-954, 976`) counterexample on connected
`cycle4Graph`: oversampled `S_over = {0, 1, 2}` permits perfect recovery on `F = {0, 1}`, yet
`((B_F^α)_{S_over}).det = 0`. -/
theorem errata_maxvol_oversampled_det_zero :
    let F : Finset (Fin 4) := {0, 1}; let S_over : Finset (Fin 4) := {0, 1, 2}
    cycle4Graph.Connected ∧ F.card < S_over.card ∧
      PermitsPerfectRecovery cycle4Gft S_over F ∧
      (submatrixSlice (spectralLimiting cycle4Gft F) S_over S_over).det = 0 :=
  ⟨cycle4Graph_connected, by decide,
    cycle4_joint_sampling_framework_witness.2.2.2.2.2.2.1,
    det_submatrixSlice_spectralLimiting_eq_zero_of_card_lt (by decide)⟩

/-- Section 5.1 (`MaxCov`, `elsarticle-template.tex:991-1012, 1039`) counterexamples on connected
`cycle4Graph`: (a) for `T = fracLocalizationMatrix cycle4Gft 1 = 1`, set-dependent
`ε(S) = maxCovParam T S` vanishes at `∅`, violates `TauCeti.IsSubmodular`, and violates diminishing
marginal gains; (b) for `T₁ = spectralLimiting cycle4Gft {0, 1}`, Eq. (37) unclipped marginal
strictly falls below Eq. (38) clipped `maxCovGain`. -/
theorem errata_maxcov_dynamic_param_counterexample :
    let T : Matrix (Fin 4) (Fin 4) ℂ := fracLocalizationMatrix cycle4Gft (fun _ ↦ 1)
    let T₁ : Matrix (Fin 4) (Fin 4) ℂ := spectralLimiting cycle4Gft {0, 1}
    cycle4Graph.Connected ∧
      (∀ y : Fin 4, maxCovGain T (maxCovParam T ∅) ∅ y = 0) ∧
      maxCovDynamicObjective T {0, 1} + maxCovDynamicObjective T {1, 2} <
        maxCovDynamicObjective T ({0, 1} ∪ {1, 2}) +
          maxCovDynamicObjective T ({0, 1} ∩ {1, 2}) ∧
      ¬ TauCeti.IsSubmodular (maxCovDynamicObjective T) ∧
      maxCovDynamicObjective T {0} - maxCovDynamicObjective T ∅ <
        maxCovDynamicObjective T (insert 1 {0}) - maxCovDynamicObjective T {0} ∧
      maxCovObjective T₁ (1 / 4) (insert 1 {0}) - maxCovObjective T₁ (1 / 4) {0} <
        maxCovGain T₁ (1 / 4) {0} 1 := by
  dsimp only
  let T : Matrix (Fin 4) (Fin 4) ℂ := fracLocalizationMatrix cycle4Gft (fun _ ↦ 1)
  have hT_one : T = 1 := by
    have hFhF : (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * (cycle4Gft : Matrix (Fin 4) (Fin 4) ℂ) =
        1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp cycle4Gft.2
    rw [show T = fracLocalizationMatrix cycle4Gft (fun _ ↦ 1) from rfl, fracLocalizationMatrix_def]
    simp [hFhF]
  have hval : ∀ S : Finset (Fin 4),
      maxCovDynamicObjective T S = (S.card : ℝ) ^ 2 / 4 := fun S ↦ by
    rw [maxCovDynamicObjective_def, maxCovObjective_eq_sum, maxCovParam_def, hT_one]
    have hnorm : ∀ i j : Fin 4, ‖(1 : Matrix (Fin 4) (Fin 4) ℂ) i j‖ = if i = j then 1 else 0 :=
      fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hsum1 : ∑ i : Fin 4, ∑ j ∈ S, ‖(1 : Matrix (Fin 4) (Fin 4) ℂ) i j‖ = S.card := by
      calc ∑ i : Fin 4, ∑ j ∈ S, ‖(1 : Matrix (Fin 4) (Fin 4) ℂ) i j‖
          = ∑ i : Fin 4, (if i ∈ S then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [hnorm]
        _ = S.card := by simp
    have hparam : ((Fintype.card (Fin 4) : ℝ)⁻¹ *
        ∑ i : Fin 4, ∑ j ∈ S, ‖(1 : Matrix (Fin 4) (Fin 4) ℂ) i j‖) = (S.card : ℝ) / 4 := by
      rw [hsum1]; norm_num; ring
    rw [hparam]
    have hrow : ∀ v : Fin 4,
        ((S.card : ℝ) / 4 * (∑ i ∈ S, ‖(1 : Matrix (Fin 4) (Fin 4) ℂ) v i‖) +
          (∑ i ∈ S, ‖(1 : Matrix (Fin 4) (Fin 4) ℂ) v i‖ ^ 2) -
          (∑ i ∈ S, ‖(1 : Matrix (Fin 4) (Fin 4) ℂ) v i‖) ^ 2) =
          if v ∈ S then (S.card : ℝ) / 4 else 0 := fun v ↦ by
      by_cases hv : v ∈ S
      · simp [hnorm, hv]
      · simp [hnorm, hv]
    rw [Finset.sum_congr rfl fun v _ ↦ hrow v]
    simp; ring
  have hlt_sub : maxCovDynamicObjective T {0, 1} + maxCovDynamicObjective T {1, 2} <
      maxCovDynamicObjective T ({0, 1} ∪ {1, 2}) +
        maxCovDynamicObjective T ({0, 1} ∩ {1, 2}) := by
    rw [hval, hval, hval, hval,
      show ({0, 1} ∪ {1, 2} : Finset (Fin 4)) = {0, 1, 2} by decide,
      show ({0, 1} ∩ {1, 2} : Finset (Fin 4)) = {1} by decide]
    norm_num
  have hnot_sub : ¬ TauCeti.IsSubmodular (maxCovDynamicObjective T) := by
    intro hsub
    rw [TauCeti.isSubmodular_def] at hsub
    exact not_lt_of_ge (hsub {0, 1} {1, 2}) hlt_sub
  let T₁ : Matrix (Fin 4) (Fin 4) ℂ := spectralLimiting cycle4Gft {0, 1}
  have hT₁_col0 : ∀ v : Fin 4,
      ‖T₁ v 0‖ = if v = 0 ∨ v = 1 then (1 / 2 : ℝ) else 0 := by
    intro v
    have heq : T₁ v 0 = if v = 0 ∨ v = 1 then (1 / 2 : ℂ) else 0 := by
      rw [show T₁ = spectralLimiting cycle4Gft {0, 1} from rfl,
        ← fracLocalizationMatrix_indicator, fracLocalizationMatrix_apply, cycle4Gft_eq_of,
        Fin.sum_univ_four]
      fin_cases v <;> simp <;> norm_num
    rw [heq]; split_ifs <;> norm_num
  have hT₁_col1 : ∀ v : Fin 4,
      ‖T₁ v 1‖ = if v = 0 ∨ v = 1 then (1 / 2 : ℝ) else 0 := by
    intro v
    have heq : T₁ v 1 = if v = 0 ∨ v = 1 then (1 / 2 : ℂ) else 0 := by
      rw [show T₁ = spectralLimiting cycle4Gft {0, 1} from rfl,
        ← fracLocalizationMatrix_indicator, fracLocalizationMatrix_apply, cycle4Gft_eq_of,
        Fin.sum_univ_four]
      fin_cases v <;> simp <;> norm_num
    rw [heq]; split_ifs <;> norm_num
  have hgap : maxCovObjective T₁ (1 / 4) (insert 1 {0}) - maxCovObjective T₁ (1 / 4) {0} <
      maxCovGain T₁ (1 / 4) {0} 1 := by
    rw [maxCovObjective_eq_sum, maxCovObjective_eq_sum, maxCovGain_def]
    simp [Fin.sum_univ_four, hT₁_col0, hT₁_col1]; norm_num
  exact ⟨cycle4Graph_connected, fun y ↦ maxCovGain_maxCovParam_empty T y, hlt_sub, hnot_sub,
    by rw [hval, hval, hval, show insert (1 : Fin 4) {0} = ({0, 1} : Finset (Fin 4)) by decide];
       norm_num,
    hgap⟩

end Papers.arxiv_2605_26180
