module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.MomentConcentration

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Finite-Sample Spectral Concentration and Consistency (Theorem 6.6)

Formalizes Steps 3–4 of Appendix B and Theorem 6.6 (`arXiv:2609.16497v1`, `main.tex:435-448`,
`724-760`): ratio-and-rank-one covariance perturbation (`step3_cov_perturbation`), Weyl stability
and concentration for `correctedNormalizedSpectrumInc` (`step3_spectrum_concentration`),
finite-sample classification bound (`thm_6_6_finite_sample_bound`), asymptotic contrast margin and
tail summability (`contamination_margin_eventually_pos`, `thm_6_6_tail_summable`), end-to-end
Borel–Cantelli consistency (`thm_6_6_almost_sure_consistency`), and an unconditional non-vacuity
witness (`thm_6_6_nonvacuity_witness`).

## Formalization Notes

- Appendix B, Step 3 (`main.tex:724-752`) takes `α ∈ (0, 1 / 2]` (giving `W ≥ WBar / 2`, where
  the algebra yields `(8 + 12 * τ + 12 * τ ^ 2) * α * σ ^ 2` rather than
  `2 * (1 + τ) * (1 + 3 * τ) * α * σ ^ 2`) and omits `max 1 (τ ^ 4)` in `c_r` for `τ > 1`.
  Restricting `α ∈ (0, 1 / 4]` yields `W ≥ (3 / 4) * WBar` and `C_1 = 2 * (1 + τ) * (1 + 3 * τ)`,
  while `thm66RateConst d τ` includes `max 1 (τ ^ 4)` in the denominator.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16497

/-! ### 1. Ratio Perturbation and Weyl Spectral Concentration (Appendix B, Step 3) -/

section SpectrumConcentration

private lemma opNorm_smul_one_le_self {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ‖c • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_of_le_one_right hc Matrix.l2_opNorm_one_le

/-- **Appendix B, Step 3 (deterministic perturbation)**: on the event where `Q`, `W`, and `b`
deviate from `QBar`, `WBar`, and `bBar` by strictly less than `α * σ^2 * WBar`, `α * WBar`, and
`α * σ * WBar` (`α ∈ (0, 1/4]`), the empirical covariance `Σ̂ = Q / W - (b b^T) / W^2` deviates
from `Σ̄` in operator norm by strictly less than `2 * (1 + τ) * (1 + 3 * τ) * α * σ^2`. -/
theorem step3_cov_perturbation {d : ℕ} {σ τ α W WBar : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hα : α ∈ Set.Ioc 0 (1 / 4)) (hWBar : 0 < WBar)
    {Q QBar : Matrix (Fin d) (Fin d) ℝ} {b bBar : EuclideanSpace ℝ (Fin d)}
    (hQ : ‖Q - QBar‖ < α * σ ^ 2 * WBar) (hW : |W - WBar| < α * WBar)
    (hb : ‖b - bBar‖ < α * σ * WBar) (hbBar : ‖bBar‖ ≤ τ * σ * WBar)
    (hQBar : ‖QBar‖ ≤ τ ^ 2 * σ ^ 2 * WBar) :
    ‖(W⁻¹ • Q - (W ^ 2)⁻¹ • Matrix.of fun a c ↦ b a * b c) -
      (WBar⁻¹ • QBar - (WBar ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar a * bBar c)‖ <
      2 * (1 + τ) * (1 + 3 * τ) * α * σ ^ 2 := by
  have hα_pos : 0 < α := hα.1; have hα_le : α ≤ 1 / 4 := hα.2
  have hW_gt : (3 / 4) * WBar < W := by have h1 := (abs_lt.mp hW).1; nlinarith
  have hW_pos : 0 < W := by linarith
  have hW_ge : (3 / 4) * WBar ≤ W := hW_gt.le
  let Mb : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a c ↦ b a * b c
  let MbBar : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a c ↦ bBar a * bBar c
  have hb_norm : ‖b‖ ≤ (τ + α) * σ * WBar :=
    (norm_add_le bBar (b - bBar)).trans_eq' (by rw [add_sub_cancel]) |>.trans
      ((add_le_add hbBar hb.le).trans_eq (by ring))
  have hMb_diff_norm : ‖Mb - MbBar‖ ≤ α * (2 * τ + α) * σ ^ 2 * WBar ^ 2 := by
    have hMb_eq : Mb - MbBar = (Matrix.of fun a c ↦ (b - bBar) a * b c) +
        (Matrix.of fun a c ↦ bBar a * (b - bBar) c) := by
      ext a c; simp only [Mb, MbBar, PiLp.sub_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.of_apply]; ring
    rw [hMb_eq]
    have h1 := (norm_add_le _ _).trans (add_le_add (outerProd_norm_le (b - bBar) b)
      (outerProd_norm_le bBar (b - bBar)))
    have h2 := add_le_add (mul_le_mul hb.le hb_norm (norm_nonneg _) (by positivity))
      (mul_le_mul hbBar hb.le (norm_nonneg _) (by positivity))
    exact (h1.trans h2).trans_eq (by ring)
  have hMbBar_norm : ‖MbBar‖ ≤ τ ^ 2 * σ ^ 2 * WBar ^ 2 :=
    (outerProd_norm_le bBar bBar).trans
      ((mul_le_mul hbBar hbBar (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hdecomp : (W⁻¹ • Q - (W ^ 2)⁻¹ • Mb) - (WBar⁻¹ • QBar - (WBar ^ 2)⁻¹ • MbBar) =
      (W⁻¹ • (Q - QBar) + (W⁻¹ - WBar⁻¹) • QBar) -
        ((W ^ 2)⁻¹ • (Mb - MbBar) + ((W ^ 2)⁻¹ - (WBar ^ 2)⁻¹) • MbBar) := by
    rw [smul_sub, sub_smul, smul_sub, sub_smul]; abel
  have hterm1 : ‖W⁻¹ • (Q - QBar)‖ ≤ (4 / 3) * α * σ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le)]
    exact (mul_le_mul (inv_anti₀ (by positivity) hW_ge) hQ.le (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hWBar.ne'])
  have hterm2 : ‖(W⁻¹ - WBar⁻¹) • QBar‖ ≤ (4 / 3) * τ ^ 2 * α * σ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv_diff : |W⁻¹ - WBar⁻¹| ≤ (4 * α) / (3 * WBar) := by
      rw [show W⁻¹ - WBar⁻¹ = (WBar - W) / (W * WBar) by field_simp [hW_pos.ne', hWBar.ne'],
        abs_div, abs_sub_comm, abs_of_pos (mul_pos hW_pos hWBar)]
      exact (div_le_div₀ (by positivity) hW.le (by positivity)
        (mul_le_mul_of_nonneg_right hW_ge hWBar.le)).trans_eq (by field_simp [hWBar.ne'])
    exact (mul_le_mul hinv_diff hQBar (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hWBar.ne'])
  have hterm3 : ‖(W ^ 2)⁻¹ • (Mb - MbBar)‖ ≤ (16 / 9) * (1 / 4 + 2 * τ) * α * σ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg W))]
    have h1 : (W ^ 2)⁻¹ * ‖Mb - MbBar‖ ≤ (16 / 9) * (α + 2 * τ) * α * σ ^ 2 :=
      (mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hW_ge 2))
        hMb_diff_norm (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hWBar.ne']; ring)
    have : (0 : ℝ) ≤ α * σ ^ 2 := by positivity
    exact h1.trans (by nlinarith)
  have hterm4 : ‖((W ^ 2)⁻¹ - (WBar ^ 2)⁻¹) • MbBar‖ ≤ (28 / 9) * τ ^ 2 * α * σ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv2_diff : |(W ^ 2)⁻¹ - (WBar ^ 2)⁻¹| ≤ (28 * α) / (9 * WBar ^ 2) := by
      have hsum_pos := add_pos hWBar hW_pos
      have hden_pos : 0 < W ^ 2 * WBar ^ 2 := mul_pos (sq_pos_of_pos hW_pos) (sq_pos_of_pos hWBar)
      rw [show (W ^ 2)⁻¹ - (WBar ^ 2)⁻¹ = (WBar - W) * (WBar + W) / (W ^ 2 * WBar ^ 2) by
          field_simp [hW_pos.ne', hWBar.ne']; ring,
        abs_div, abs_mul, abs_sub_comm, abs_of_pos hsum_pos, abs_of_pos hden_pos]
      have h1 : |W - WBar| * (WBar + W) / (W ^ 2 * WBar ^ 2) ≤ (7 * α) / (3 * W * WBar) :=
        (div_le_div_of_nonneg_right (mul_le_mul hW.le (show WBar + W ≤ (7 / 3) * W by linarith)
          hsum_pos.le (by positivity)) hden_pos.le).trans_eq (by field_simp [hW_pos.ne', hWBar.ne'])
      have h2 : (7 * α) / (3 * W * WBar) ≤ (7 * α) / (3 * ((3 / 4) * WBar) * WBar) :=
        div_le_div₀ (by positivity) le_rfl (by positivity) (by nlinarith)
      exact h1.trans (h2.trans_eq (by field_simp [hWBar.ne']; ring))
    exact (mul_le_mul hinv2_diff hMbBar_norm (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hWBar.ne'])
  have htri : ‖(W⁻¹ • Q - (W ^ 2)⁻¹ • Mb) - (WBar⁻¹ • QBar - (WBar ^ 2)⁻¹ • MbBar)‖ ≤
      (‖W⁻¹ • (Q - QBar)‖ + ‖(W⁻¹ - WBar⁻¹) • QBar‖) +
        (‖(W ^ 2)⁻¹ • (Mb - MbBar)‖ + ‖((W ^ 2)⁻¹ - (WBar ^ 2)⁻¹) • MbBar‖) := by
    rw [hdecomp]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  have hnorm_le : ‖(W⁻¹ • Q - (W ^ 2)⁻¹ • Mb) - (WBar⁻¹ • QBar - (WBar ^ 2)⁻¹ • MbBar)‖ ≤
      ((16 / 9) + (32 / 9) * τ + (40 / 9) * τ ^ 2) * α * σ ^ 2 := by
    linarith [htri, hterm1, hterm2, hterm3, hterm4]
  have hcoeff_lt : (16 / 9 : ℝ) + (32 / 9) * τ + (40 / 9) * τ ^ 2 < 2 * (1 + τ) * (1 + 3 * τ) := by
    nlinarith [sq_nonneg τ]
  have has2 : 0 < α * σ ^ 2 := by positivity
  exact hnorm_le.trans_lt (by nlinarith)

private lemma weyl_correctedNormalizedSpectrumInc_diff_lt {d : ℕ} (hd : 1 ≤ d)
    {σ τ γ : ℝ} (hσ : 0 < σ) (hC : 0 < truncFactor d τ)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdiff : ‖A - B‖ < γ * truncFactor d τ * σ ^ 2) (k : Fin (Fintype.card (Fin d))) :
    |correctedNormalizedSpectrumInc hA σ τ k - correctedNormalizedSpectrumInc hB σ τ k| < γ := by
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hden_pos : 0 < truncFactor d τ * σ ^ 2 := mul_pos hC (sq_pos_of_pos hσ)
  have hsub_eq : correctedNormalizedSpectrumInc hA σ τ k - correctedNormalizedSpectrumInc hB σ τ k =
      (hA.eigenvaluesInc k - hB.eigenvaluesInc k) / (truncFactor d τ * σ ^ 2) := by
    rw [correctedNormalizedSpectrumInc_def, correctedNormalizedSpectrumInc_def,
      normalizedSpectrumInc_def, normalizedSpectrumInc_def]
    field_simp [hσ.ne', hC.ne']
  rw [hsub_eq, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos,
    show γ * (truncFactor d τ * σ ^ 2) = γ * truncFactor d τ * σ ^ 2 by ring, abs_lt]
  have heig_le (X Y : Matrix (Fin d) (Fin d) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
      hX.eigenvaluesInc k ≤ hY.eigenvaluesInc k + ‖X - Y‖ := by
    have hXY := hY.add (hX.sub hY)
    have h1 := hY.eigenvaluesInc_add_le (hX.sub hY) hXY k (j := 0)
      (by have hk := k.2; simp only [Nat.add_zero, Fintype.card_fin] at hk ⊢; exact hk)
    rw [Matrix.IsHermitian.eigenvaluesInc_congr (add_sub_cancel Y X) hXY hX] at h1
    simp only [Nat.add_zero, Nat.sub_zero, Fin.eta] at h1
    have hlast_lt : Fintype.card (Fin d) - 1 < Fintype.card (Fin d) :=
      Nat.sub_lt Fintype.card_pos zero_lt_one
    have hrev_eq : (⟨Fintype.card (Fin d) - 1, hlast_lt⟩ :
        Fin (Fintype.card (Fin d))).rev = ⟨0, Fintype.card_pos⟩ := by
      ext; simp only [Fin.val_rev, Fintype.card_fin]; omega
    have hlast : (hX.sub hY).eigenvaluesInc ⟨Fintype.card (Fin d) - 1, hlast_lt⟩ ≤ ‖X - Y‖ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, hrev_eq, ← (hX.sub hY).lambdaMax_eq_eigenvalues₀]
      exact (hX.sub hY).isSymm.lambdaMax_le_norm
    exact h1.trans (add_le_add le_rfl hlast)
  have h1 := heig_le A B hA hB; have h2 := heig_le B A hB hA; rw [norm_sub_rev] at h2
  exact ⟨by linarith, by linarith⟩

private lemma empCov_sub_eq {d n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (σ τ WBar : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (bBar : EuclideanSpace ℝ (Fin d)) (QBar SigmaBar : Matrix (Fin d) (Fin d) ℝ)
    (hSigmaBar : SigmaBar = WBar⁻¹ • QBar - (WBar ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar a * bBar c) :
    empCov Finset.univ y σ τ x - SigmaBar =
      ((empKernelMass Finset.univ y σ τ x)⁻¹ • empSecondMoment Finset.univ y σ τ x -
        ((empKernelMass Finset.univ y σ τ x) ^ 2)⁻¹ • Matrix.of fun a c ↦
          empMeanShift Finset.univ y σ τ x a * empMeanShift Finset.univ y σ τ x c) -
      (WBar⁻¹ • QBar - (WBar ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar a * bBar c) := by
  rw [empCov_def, hSigmaBar]

/-- **Appendix B, Step 3 (single-scale spectral failure bound)**: for `γ ∈ (0, 1/2]`, the
probability that any truncation-corrected normalized covariance eigenvalue at scale `σ` deviates
from its population value by at least `γ` is at most
`(4 * d + 6) * exp(-c_r(d, τ) * WBar * γ^2)`. -/
theorem step3_spectrum_concentration {d n : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ j, AEMeasurable (X j) μ)
    {σ τ γ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hγ : γ ∈ Set.Ioc 0 (1 / 2))
    (x : EuclideanSpace ℝ (Fin d))
    {WBar : ℝ} (hWBar_eq : WBar = ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) ∂μ)
    (hWBar_pos : 0 < WBar)
    {SigmaBar : Matrix (Fin d) (Fin d) ℝ}
    (hSigmaBar_eq :
      let bBar := ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) • (X j ω - x) ∂μ
      let QBar := ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ
      SigmaBar = WBar⁻¹ • QBar - (WBar ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar a * bBar c)
    (hSigmaBar : SigmaBar.IsHermitian)
    (hSigmaHat : ∀ ω, (empCov Finset.univ (fun j ↦ X j ω) σ τ x).IsHermitian) :
    μ.real {ω | ∃ k : Fin (Fintype.card (Fin d)),
      γ ≤ |correctedNormalizedSpectrumInc (hSigmaHat ω) σ τ k -
        correctedNormalizedSpectrumInc hSigmaBar σ τ k|} ≤
      (4 * (d : ℝ) + 6) * Real.exp (-thm66RateConst d τ * WBar * γ ^ 2) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hγ_pos : 0 < γ := hγ.1
  have hC_pos := truncFactor_pos_of_pos hd hτ; have hC_le1 := truncFactor_le_one hd hτ
  set C1 : ℝ := 2 * (1 + τ) * (1 + 3 * τ)
  have hC1_gt2 : 2 < C1 := by dsimp [C1]; nlinarith
  set α : ℝ := γ * truncFactor d τ / C1
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le_quarter_C : α ≤ (1 / 4) * truncFactor d τ := by
    dsimp [α]; rw [div_le_iff₀ (by linarith)]; nlinarith [hγ.2]
  have hα_le_quarter : α ≤ 1 / 4 := hα_le_quarter_C.trans (by linarith)
  have hα_le_sq : α ≤ τ ^ 2 :=
    hα_le_quarter_C.trans (by nlinarith [truncFactor_le_sq hd hτ])
  have hα_le_half_tau : α ≤ (1 / 2) * τ :=
    hα_le_quarter_C.trans (by nlinarith [truncFactor_le_self hd hτ])
  have hexp_le : Real.exp (-(3 * α ^ 2) / (8 * max 1 (τ ^ 4)) * WBar) =
      Real.exp (-thm66RateConst d τ * WBar * γ ^ 2) := by
    congr 1; rw [thm66RateConst_def]; dsimp [α, C1]
    field_simp [(lt_max_of_lt_left zero_lt_one).ne', (by positivity : 2 * (1 + τ) * (1 + 3 * τ) ≠
      0)]
  have hC1_α : C1 * α * σ ^ 2 = γ * truncFactor d τ * σ ^ 2 := by
    dsimp [α]; field_simp [hC1_gt2.ne']
  have hbBar_norm :
      ‖∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) • (X j ω - x) ∂μ‖ ≤ τ * σ * WBar := by
    calc ‖∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) • (X j ω - x) ∂μ‖
      _ ≤ ∑ j : Fin n, ∫ ω, ‖empWeight σ τ x (X j ω) • (X j ω - x)‖ ∂μ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_integral_le_integral_norm _)
      _ ≤ ∑ j : Fin n, ∫ ω, τ * σ * empWeight σ τ x (X j ω) ∂μ := Finset.sum_le_sum fun j _ ↦ by
          have hmg : AEMeasurable (fun ω ↦ empWeight σ τ x (X j ω) • (X j ω - x)) μ :=
            ((measurable_empWeight σ τ x).smul
              (measurable_id.sub measurable_const)).comp_aemeasurable (hX_meas j)
          refine integral_mono (Integrable.of_bound hmg.norm.aestronglyMeasurable (τ * σ)
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact norm_empWeight_smul_sub_le hσ hτ x _))
            ((integrable_empWeight (hX_meas j) σ τ x).const_mul (τ * σ)) fun ω ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (empWeight_nonneg σ τ x (X j ω)), empWeight_def,
            truncatedGaussianKernel_def]
          split_ifs with hle
          · exact (mul_le_mul_of_nonneg_left hle
              (gaussianKernel_pos σ _).le).trans_eq (mul_comm _ _)
          · simp
      _ = τ * σ * WBar := by simp_rw [integral_const_mul]; rw [← Finset.mul_sum, ← hWBar_eq]
  have hQBar_norm :
      ‖∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ‖ ≤
        τ ^ 2 * σ ^ 2 * WBar := by
    have heq_u (j : Fin n) : ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ =
        ∫ ω, empSecondMoment ({()} : Finset Unit) (fun _ ↦ X j ω) σ τ x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        ext a c; simp [empSecondMoment_apply])
    have hpsd : (∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef]
      exact Finset.sum_nonneg fun j _ ↦ Matrix.nonneg_iff_posSemidef.mpr <| by
        rw [heq_u]; exact (expected_empSecondMoment_term_props hd (hX_meas j) hσ hτ x).2.1
    have hle : ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ ≤
        (τ ^ 2 * σ ^ 2 * WBar) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      calc ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ
        _ ≤ ∑ j : Fin n, (τ ^ 2 * σ ^ 2 * ∫ ω, empWeight σ τ x (X j ω) ∂μ) •
              (1 : Matrix (Fin d) (Fin d) ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [heq_u]; exact (expected_empSecondMoment_term_props hd (hX_meas j) hσ hτ x).2.2
        _ = (τ ^ 2 * σ ^ 2 * WBar) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
            rw [← Finset.sum_smul, ← Finset.mul_sum, ← hWBar_eq]
    exact (posSemidef_norm_le_of_le hpsd (Matrix.PosSemidef.one.smul (by positivity)) hle).trans
      (opNorm_smul_one_le_self (by positivity))
  have hE1 : μ.real {ω | α * σ ^ 2 * WBar ≤
      ‖empSecondMoment Finset.univ (fun j ↦ X j ω) σ τ x -
        ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ‖} ≤
      2 * (d : ℝ) * Real.exp (-thm66RateConst d τ * WBar * γ ^ 2) := by
    have h1 := step1_secondMoment_concentration hd hX_ind hX_meas hσ hτ x (t := α * σ ^ 2 * WBar)
      (by positivity) (by
        rw [← hWBar_eq, show α * σ ^ 2 * WBar = α * (σ ^ 2 * WBar) by ring,
          show τ ^ 2 * σ ^ 2 * WBar = τ ^ 2 * (σ ^ 2 * WBar) by ring]
        exact mul_le_mul_of_nonneg_right hα_le_sq (by positivity))
    dsimp only at h1; rw [← hWBar_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hexp_le]; apply Real.exp_le_exp.mpr
    rw [show -(3 * (α * σ ^ 2 * WBar) ^ 2) / (8 * (τ ^ 2 * σ ^ 2) ^ 2 * WBar) =
        -(3 * α ^ 2 / (8 * τ ^ 4)) * WBar by field_simp [hτ.ne', hσ.ne', hWBar_pos.ne'], neg_div]
    have hfrac : (3 * α ^ 2) / (8 * max 1 (τ ^ 4)) ≤ (3 * α ^ 2) / (8 * τ ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [le_max_right (1 : ℝ) (τ ^ 4)])
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hfrac hWBar_pos.le)
  have hE2 : μ.real {ω | α * WBar ≤ |empKernelMass Finset.univ (fun j ↦ X j ω) σ τ x - WBar|} ≤
      2 * Real.exp (-thm66RateConst d τ * WBar * γ ^ 2) := by
    have h2 := step2_mass_concentration hX_ind hX_meas σ τ x hα_pos
      (hα_le_quarter.trans (by norm_num))
    dsimp only at h2; rw [← hWBar_eq] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hexp_le]; apply Real.exp_le_exp.mpr
    have hfrac : (3 * α ^ 2) / (8 * max 1 (τ ^ 4)) ≤ (3 * α ^ 2) / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [le_max_left (1 : ℝ) (τ ^ 4)])
    rw [show -(3 * α ^ 2 * WBar) / 8 = -(3 * α ^ 2 / 8 * WBar) by ring,
      show -(3 * α ^ 2) / (8 * max 1 (τ ^ 4)) * WBar = -(3 * α ^ 2 / (8 * max 1 (τ ^ 4)) * WBar)
        by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hfrac hWBar_pos.le)
  have hE3 : μ.real {ω | α * σ * WBar ≤
      ‖empMeanShift Finset.univ (fun j ↦ X j ω) σ τ x -
        ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) • (X j ω - x) ∂μ‖} ≤
      2 * ((d : ℝ) + 1) * Real.exp (-thm66RateConst d τ * WBar * γ ^ 2) := by
    have h3 := step2_meanShift_concentration hX_ind hX_meas hσ hτ x (s := α * σ * WBar)
      (by positivity) (by
        rw [← hWBar_eq, show α * σ * WBar = α * (σ * WBar) by ring,
          show 1 / 2 * τ * σ * WBar = (1 / 2 * τ) * (σ * WBar) by ring]
        exact mul_le_mul_of_nonneg_right hα_le_half_tau (by positivity))
    dsimp only at h3; rw [← hWBar_eq] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hexp_le]; apply Real.exp_le_exp.mpr
    rw [show -(3 * (α * σ * WBar) ^ 2) / (8 * τ ^ 2 * σ ^ 2 * WBar) =
        -(3 * α ^ 2 / (8 * τ ^ 2)) * WBar by field_simp [hτ.ne', hσ.ne', hWBar_pos.ne'], neg_div]
    have hfrac : (3 * α ^ 2) / (8 * max 1 (τ ^ 4)) ≤ (3 * α ^ 2) / (8 * τ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        rcases le_or_gt τ 1 with h | h <;>
          nlinarith [le_max_left (1 : ℝ) (τ ^ 4), le_max_right (1 : ℝ) (τ ^ 4), sq_nonneg τ])
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hfrac hWBar_pos.le)
  have hsub : {ω | ∃ k : Fin (Fintype.card (Fin d)),
      γ ≤ |correctedNormalizedSpectrumInc (hSigmaHat ω) σ τ k -
        correctedNormalizedSpectrumInc hSigmaBar σ τ k|} ⊆
      {ω | α * σ ^ 2 * WBar ≤ ‖empSecondMoment Finset.univ (fun j ↦ X j ω) σ τ x -
        ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) σ τ x ∂μ‖} ∪
      {ω | α * WBar ≤ |empKernelMass Finset.univ (fun j ↦ X j ω) σ τ x - WBar|} ∪
      {ω | α * σ * WBar ≤ ‖empMeanShift Finset.univ (fun j ↦ X j ω) σ τ x -
        ∑ j : Fin n, ∫ ω, empWeight σ τ x (X j ω) • (X j ω - x) ∂μ‖} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
    obtain ⟨⟨hQ_lt, hW_lt⟩, hb_lt⟩ := hnot
    have hcov_lt := step3_cov_perturbation hσ hτ ⟨hα_pos, hα_le_quarter⟩ hWBar_pos
      hQ_lt hW_lt hb_lt hbBar_norm hQBar_norm
    have hnorm_lt : ‖empCov Finset.univ (fun j ↦ X j ω) σ τ x - SigmaBar‖ <
        γ * truncFactor d τ * σ ^ 2 := by
      rw [empCov_sub_eq (fun j ↦ X j ω) σ τ WBar x _ _ SigmaBar hSigmaBar_eq]
      exact hcov_lt.trans_eq hC1_α
    rcases hω with ⟨k, hk⟩
    exact not_lt_of_ge hk
      (weyl_correctedNormalizedSpectrumInc_diff_lt hd hσ hC_pos (hSigmaHat ω) hSigmaBar hnorm_lt k)
  have hunion := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _) le_rfl).trans (add_le_add (add_le_add hE1 hE2) hE3)))
  nlinarith [Real.exp_pos (-thm66RateConst d τ * WBar * γ ^ 2)]

end SpectrumConcentration

/-! ### 2. Finite-Sample Classification Bound and Almost-Sure Consistency (Theorem 6.6) -/

section Theorem66

private lemma dimCountAboveHalf_eq_of_diff_lt {d : ℕ} {sHat sBar : Fin d → ℝ} {γ : ℝ}
    (hdiff : ∀ k : Fin d, |sHat k - sBar k| < γ)
    (hmargin : ∀ k : Fin d, γ ≤ |sBar k - 1 / 2|) :
    dimCountAboveHalf sHat = dimCountAboveHalf sBar := by
  rw [dimCountAboveHalf_def, dimCountAboveHalf_def]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hd := abs_lt.mp (hdiff k); have hm := hmargin k
  rcases le_or_gt (sBar k) (1 / 2) with hle | hgt
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hm; constructor <;> intro h <;> linarith
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hm; constructor <;> intro h <;> linarith

private lemma stableLocalDim_eq_of_agree_on_valid {S : ℕ} (valid : Fin S → Prop)
    (mHat mPop : Fin S → ℕ)
    (hagree : ∀ s : Fin S, valid s → mHat s = mPop s) :
    stableLocalDim valid mHat = stableLocalDim valid mPop := by
  classical
  have hpair (s : ℕ) : IsStableScalePair valid mHat s ↔ IsStableScalePair valid mPop s := by
    rw [isStableScalePair_def, isStableScalePair_def]
    exact ⟨fun ⟨hs, h1, h2, heq⟩ ↦ ⟨hs, h1, h2, by rw [← hagree _ h1, ← hagree _ h2, heq]⟩,
      fun ⟨hs, h1, h2, heq⟩ ↦ ⟨hs, h1, h2, by rw [hagree _ h1, hagree _ h2, heq]⟩⟩
  have hex := exists_congr hpair; rw [stableLocalDim_def, stableLocalDim_def]
  by_cases h1 : ∃ s : ℕ, IsStableScalePair valid mHat s
  · have h2 := hex.mp h1; rw [dite_eq_left h1, dite_eq_left h2]
    have hfind : Nat.find h1 = Nat.find h2 := le_antisymm
      (Nat.find_min' h1 ((hpair _).mpr (Nat.find_spec h2)))
      (Nat.find_min' h2 ((hpair _).mp (Nat.find_spec h1)))
    have hspec1 := (isStableScalePair_def valid mHat (Nat.find h1)).mp (Nat.find_spec h1)
    have hlt1 : Nat.find h1 < S := Nat.lt_of_succ_lt hspec1.choose
    have hlt2 : Nat.find h2 < S := Nat.lt_of_succ_lt
      ((isStableScalePair_def valid mPop (Nat.find h2)).mp (Nat.find_spec h2)).choose
    dsimp only; rw [hagree ⟨Nat.find h1, hlt1⟩ hspec1.choose_spec.1,
      show (⟨Nat.find h1, hlt1⟩ : Fin S) = ⟨Nat.find h2, hlt2⟩ from Fin.ext hfind]
  · rw [dite_eq_right h1, dite_eq_right (fun hx ↦ h1 (hex.mpr hx))]

private lemma stableLocalDim_eq_of_first_plateau {S m : ℕ} (valid : Fin S → Prop)
    (mPop : Fin S → ℕ)
    (h_plateau : ∃ s₀ : ℕ, IsStableScalePair valid mPop s₀ ∧
      (∀ s' < s₀, ¬ IsStableScalePair valid mPop s') ∧ ∀ hs₀ : s₀ < S, mPop ⟨s₀, hs₀⟩ = m) :
    stableLocalDim valid mPop = m := by
  classical
  rcases h_plateau with ⟨s₀, hs₀_pair, hmin, hm_eq⟩
  rw [stableLocalDim_def]; split_ifs with hex
  · have hfind : Nat.find hex = s₀ := le_antisymm (Nat.find_min' hex hs₀_pair)
      (by by_contra hlt; exact hmin (Nat.find hex) (not_le.mp hlt) (Nat.find_spec hex))
    have hlt : Nat.find hex < S := Nat.lt_of_succ_lt
      ((isStableScalePair_def valid mPop (Nat.find hex)).mp (Nat.find_spec hex)).choose
    have hlt₀ : s₀ < S :=
      Nat.lt_of_succ_lt ((isStableScalePair_def valid mPop s₀).mp hs₀_pair).choose
    dsimp only; rw [show (⟨Nat.find hex, hlt⟩ : Fin S) = ⟨s₀, hlt₀⟩ from Fin.ext hfind]
    exact hm_eq hlt₀
  · exact False.elim (hex ⟨s₀, hs₀_pair⟩)

/-- **Theorem 6.6 (Equation (14))**: across a candidate scale grid of `S` scales, if the
truncation-corrected population dimension count equals `m` on at least two consecutive valid
scales before any other stable pair and the population spectral margin over valid scales is at
least `γ ∈ (0, 1/2]` with minimum valid population kernel mass `WBar_min > 0`, then
`μ.real {ω | stableLocalDim valid (mHat ω) ≠ m} ≤ (4 * d + 6) * S * exp(-c_r * WBar_min * γ^2)`. -/
theorem thm_6_6_finite_sample_bound {d n S m : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ j, AEMeasurable (X j) μ)
    {σ : Fin S → ℝ} (hσ : ∀ s, 0 < σ s) {τ γ WBar_min : ℝ}
    (hτ : 0 < τ) (hγ : γ ∈ Set.Ioc 0 (1 / 2)) (hWBar_min_pos : 0 < WBar_min)
    (x : EuclideanSpace ℝ (Fin d))
    (valid : Fin S → Prop)
    (hWBar_ge : ∀ s : Fin S, valid s →
      WBar_min ≤ ∑ j : Fin n, ∫ ω, empWeight (σ s) τ x (X j ω) ∂μ)
    (SigmaBar : Fin S → Matrix (Fin d) (Fin d) ℝ)
    (hSigmaBar_eq : ∀ s : Fin S,
      let WBar_s := ∑ j : Fin n, ∫ ω, empWeight (σ s) τ x (X j ω) ∂μ
      let bBar_s := ∑ j : Fin n, ∫ ω, empWeight (σ s) τ x (X j ω) • (X j ω - x) ∂μ
      let QBar_s := ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) (σ s) τ x ∂μ
      SigmaBar s = WBar_s⁻¹ • QBar_s - (WBar_s ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar_s a * bBar_s c)
    (hSigmaBar : ∀ s : Fin S, (SigmaBar s).IsHermitian)
    (hSigmaHat : ∀ (ω : Ω) (s : Fin S),
      (empCov Finset.univ (fun j ↦ X j ω) (σ s) τ x).IsHermitian)
    (hmargin : ∀ s : Fin S, valid s → ∀ k : Fin (Fintype.card (Fin d)),
      γ ≤ |correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ k - 1 / 2|)
    (h_plateau :
      let mPop : Fin S → ℕ := fun s ↦
        dimCountAboveHalf (correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ)
      ∃ s₀ : ℕ, IsStableScalePair valid mPop s₀ ∧
        (∀ s' < s₀, ¬ IsStableScalePair valid mPop s') ∧
        ∀ hs₀ : s₀ < S, mPop ⟨s₀, hs₀⟩ = m) :
    let mHat : Ω → Fin S → ℕ := fun ω s ↦
      dimCountAboveHalf (correctedNormalizedSpectrumInc (hSigmaHat ω s) (σ s) τ)
    μ.real {ω | stableLocalDim valid (mHat ω) ≠ m} ≤
      (4 * (d : ℝ) + 6) * (S : ℝ) * Real.exp (-thm66RateConst d τ * WBar_min * γ ^ 2) := by
  classical
  intro mHat
  let mPop : Fin S → ℕ := fun s ↦
    dimCountAboveHalf (correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ)
  let Bad : Fin S → Set Ω := fun s ↦ if valid s then {ω | ∃ k : Fin (Fintype.card (Fin d)),
    γ ≤ |correctedNormalizedSpectrumInc (hSigmaHat ω s) (σ s) τ k -
      correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ k|} else ∅
  have hsub : {ω | stableLocalDim valid (mHat ω) ≠ m} ⊆ ⋃ s : Fin S, Bad s := by
    intro ω hω; by_contra hnot; rw [Set.mem_iUnion, not_exists] at hnot
    have hagree : ∀ s : Fin S, valid s → mHat ω s = mPop s := fun s hs ↦ by
      have hnot_s := hnot s; dsimp [Bad] at hnot_s
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), Set.mem_ofPred_eq, not_exists] at hnot_s
      exact dimCountAboveHalf_eq_of_diff_lt (fun k ↦ not_le.mp (hnot_s k)) (hmargin s hs)
    exact hω ((stableLocalDim_eq_of_agree_on_valid valid (mHat ω) mPop hagree).trans
      (stableLocalDim_eq_of_first_plateau valid mPop h_plateau))
  have hterm (s : Fin S) :
      μ.real (Bad s) ≤ (4 * (d : ℝ) + 6) * Real.exp (-thm66RateConst d τ * WBar_min * γ ^ 2) := by
    dsimp [Bad]; split_ifs with hs
    · have hstep3 := step3_spectrum_concentration hd hX_ind hX_meas (hσ s) hτ hγ x rfl
        (hWBar_min_pos.trans_le (hWBar_ge s hs)) (hSigmaBar_eq s) (hSigmaBar s)
          (fun ω ↦ hSigmaHat ω s)
      refine hstep3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hWBar_ge s hs) (thm66RateConst_pos hd hτ).le) (sq_nonneg γ)]
    · simp only [measureReal_empty]; positivity
  calc μ.real {ω | stableLocalDim valid (mHat ω) ≠ m}
    _ ≤ ∑ s : Fin S, μ.real (Bad s) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le Bad)
    _ ≤ ∑ _ : Fin S, (4 * (d : ℝ) + 6) * Real.exp (-thm66RateConst d τ * WBar_min * γ ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (4 * (d : ℝ) + 6) * (S : ℝ) * Real.exp (-thm66RateConst d τ * WBar_min * γ ^ 2) := by
        simp [mul_assoc, mul_left_comm, mul_comm]

/-- **Appendix B, Step 4 (asymptotic contrast and normal eigenvalue limit)**: in the
contamination model, when `σ_n / w_n → ∞` and `ρ_b * σ_n^q / η_n → 0`, the normal normalized
eigenvalue `s_N(σ_n)` converges to `0`, so `|s_N(σ_n) - 1/2| ≥ 1/4` eventually. -/
theorem contamination_margin_eventually_pos {q : ℕ} {ρ_b : ℝ} (hρ : 0 < ρ_b)
    {η w σ : ℕ → ℝ} (hη : ∀ n, 0 < η n) (hσ : ∀ n, 0 < σ n)
    (h_scale_sep : Tendsto (fun n ↦ σ n / w n) atTop atTop)
    (h_contrast_sep : Tendsto (fun n ↦ ρ_b * (σ n) ^ q / η n) atTop (nhds 0)) :
    Tendsto (fun n ↦ normalNormSpectrum q (η n) ρ_b (w n) (σ n)) atTop (nhds 0) ∧
      ∀ᶠ n in atTop, (1 / 4 : ℝ) ≤ |normalNormSpectrum q (η n) ρ_b (w n) (σ n) - 1 / 2| := by
  have hu_tendsto : Tendsto (fun n ↦ (w n / σ n) ^ 2) atTop (nhds 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp h_scale_sep).congr fun n ↦ by simp [inv_div]).pow 2
  have hc_tendsto :
      Tendsto (fun n ↦ contaminationContrast q (η n) ρ_b (w n) (σ n)) atTop atTop := by
    have hinv_c :
        Tendsto (fun n ↦ (contaminationContrast q (η n) ρ_b (w n) (σ n))⁻¹) atTop (nhds 0) := by
      have heq : (fun n ↦ (contaminationContrast q (η n) ρ_b (w n) (σ n))⁻¹) =
          fun n ↦ (ρ_b * (σ n) ^ q / η n) *
            (2 * Real.pi * ((w n / σ n) ^ 2 + 1)) ^ ((q : ℝ) / 2) := by
        ext n; rw [contaminationContrast_def, inv_div]; have hσn := hσ n
        rw [show 2 * Real.pi * (w n ^ 2 + σ n ^ 2) =
            (σ n ^ 2) * (2 * Real.pi * ((w n / σ n) ^ 2 + 1)) by field_simp [hσn.ne'],
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (σ n) 2,
          ← Real.rpow_mul hσn.le, show ((2 : ℕ) : ℝ) * ((q : ℝ) / 2) = (q : ℝ) by norm_num; ring,
          Real.rpow_natCast]; ring
      rw [heq]
      simpa using h_contrast_sep.mul (((tendsto_const_nhds.mul
        (hu_tendsto.add tendsto_const_nhds))).rpow_const
          (Or.inl (by positivity : (2 * Real.pi * (0 + 1)) ≠ 0)))
    refine (tendsto_inv_nhdsGT_zero.comp ?_).congr fun n ↦ inv_inv _
    rw [tendsto_nhdsWithin_iff]; refine ⟨hinv_c, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [contaminationContrast_def]
    exact inv_pos.mpr (div_pos (hη n) (mul_pos hρ (Real.rpow_pos_of_pos (by positivity [hσ n]) _)))
  have hsN_tendsto :
      Tendsto (fun n ↦ normalNormSpectrum q (η n) ρ_b (w n) (σ n)) atTop (nhds 0) := by
    have heq : (fun n ↦ normalNormSpectrum q (η n) ρ_b (w n) (σ n)) =
        fun n ↦ ((w n / σ n) ^ 2 + (1 + contaminationContrast q (η n) ρ_b (w n) (σ n))⁻¹) /
          ((w n / σ n) ^ 2 + 1) := by
      ext n; rw [normalNormSpectrum_def]
      field_simp [(hσ n).ne', (by positivity [hσ n] : w n ^ 2 + σ n ^ 2 ≠ 0),
        (by positivity : (w n / σ n) ^ 2 + 1 ≠ 0)]
    rw [heq]
    have h1c : Tendsto (fun n ↦ (1 + contaminationContrast q (η n) ρ_b (w n) (σ n))⁻¹)
        atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 hc_tendsto)
    have hdiv : Tendsto (fun n ↦ ((w n / σ n) ^ 2 +
        (1 + contaminationContrast q (η n) ρ_b (w n) (σ n))⁻¹) / ((w n / σ n) ^ 2 + 1))
        atTop (nhds ((0 + 0) / (0 + 1))) :=
      (hu_tendsto.add h1c).div (hu_tendsto.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    simpa only [zero_add, zero_div] using hdiv
  refine ⟨hsN_tendsto, ?_⟩
  filter_upwards [hsN_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
  rw [abs_of_neg (by linarith)]; linarith

/-- **Appendix B, Step 4 (summability of Theorem 6.6 tail)**: when `WBar_min n / log n → ∞` and
the spectral margin `γ n` is eventually bounded below by `γ₀ > 0`, the finite-sample error bound
`(4 * d + 6) * S * exp(-c_r * WBar_min n * (γ n)^2)` is summable over `n : ℕ`. -/
theorem thm_6_6_tail_summable {d S : ℕ} {c_r γ₀ : ℝ} (hc_r : 0 < c_r) (hγ₀ : 0 < γ₀)
    {WBar_min γ : ℕ → ℝ}
    (hW_log : Tendsto (fun n : ℕ ↦ WBar_min n / Real.log (n : ℝ)) atTop atTop)
    (hγ_ev : ∀ᶠ n in atTop, γ₀ ≤ γ n) :
    Summable (fun n : ℕ ↦
      (4 * (d : ℝ) + 6) * (S : ℝ) * Real.exp (-c_r * WBar_min n * (γ n) ^ 2)) := by
  let B : ℝ := 2 / (c_r * γ₀ ^ 2)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hdom_ev : ∀ᶠ n : ℕ in atTop,
      (4 * (d : ℝ) + 6) * (S : ℝ) * Real.exp (-c_r * WBar_min n * (γ n) ^ 2) ≤
        ((4 * (d : ℝ) + 6) * (S : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hW_log.eventually_ge_atTop B, hγ_ev, eventually_ge_atTop 2] with n hWn hγn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hW_ge : B * Real.log (n : ℝ) ≤ WBar_min n := (le_div_iff₀ hlog_pos).mp hWn
    have hW_nn : 0 ≤ WBar_min n := (mul_pos hB_pos hlog_pos).le.trans hW_ge
    have hexp_ge : 2 * Real.log (n : ℝ) ≤ c_r * WBar_min n * (γ n) ^ 2 := by
      have h1 : c_r * (B * Real.log (n : ℝ)) * γ₀ ^ 2 = 2 * Real.log (n : ℝ) := by
        dsimp [B]; field_simp [hc_r.ne', hγ₀.ne']
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hW_ge hc_r.le)
        (by nlinarith : γ₀ ^ 2 ≤ (γ n) ^ 2) (sq_nonneg _) (mul_nonneg hc_r.le hW_nn)]
    have hlog_sq : Real.log ((n : ℝ) ^ 2) = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have hexp_le : Real.exp (-c_r * WBar_min n * (γ n) ^ 2) ≤ ((n : ℝ) ^ 2)⁻¹ :=
      (Real.exp_le_exp.mpr (by linarith :
        -c_r * WBar_min n * (γ n) ^ 2 ≤ -Real.log ((n : ℝ) ^ 2))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (sq_pos_of_pos hn_pos)])
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  rw [Filter.eventually_atTop] at hdom_ev; rcases hdom_ev with ⟨N, hN⟩
  have hsum_p : Summable (fun n : ℕ ↦ ((4 * (d : ℝ) + 6) * (S : ℝ)) * ((n : ℝ) ^ 2)⁻¹) := by
    simpa [Real.rpow_natCast] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left
        ((4 * (d : ℝ) + 6) * (S : ℝ))
  exact (summable_nat_add_iff N).mp <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hsum_p)

private lemma ae_eventually_of_eventually_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω} {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hbound_ev : ∀ᶠ n in atTop, μ.real (E n) ≤ a n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E n := by
  rw [Filter.eventually_atTop] at hbound_ev; rcases hbound_ev with ⟨N₀, hN₀⟩
  let b : ℕ → ℝ := fun n ↦ if n < N₀ then 1 else a n
  have hb_nn (n : ℕ) : 0 ≤ b n := by dsimp [b]; split_ifs; exacts [zero_le_one, ha_nn n]
  have hb_sum : Summable b := (summable_nat_add_iff N₀).mp <| by
    have heq : (fun k : ℕ ↦ b (k + N₀)) = fun k : ℕ ↦ a (k + N₀) := by
      ext k; dsimp [b]; simp [show ¬ k + N₀ < N₀ by omega]
    rw [heq]; exact (summable_nat_add_iff N₀).mpr ha_sum
  have hb_ge (n : ℕ) : μ.real (E n) ≤ b n := by
    dsimp [b]; split_ifs with hlt
    · exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
    · exact hN₀ n (not_lt.mp hlt)
  have hE_sum : ∑' n : ℕ, μ (E n) ≠ ∞ := by
    have hle : ∑' n : ℕ, μ (E n) ≤ ∑' n : ℕ, ENNReal.ofReal (b n) :=
      Summable.tsum_le_tsum (fun n ↦ by
        rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hb_ge n))
        CompleteLattice.summable CompleteLattice.summable
    rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (MeasureTheory.measure_limsup_atTop_eq_zero hE_sum)
  change ¬ ∀ᶠ n in atTop, ω ∉ E n at hω; rw [Filter.not_eventually] at hω
  exact Filter.mem_limsup_iff_frequently_mem.mpr (hω.mono fun _ h ↦ not_not.mp h)

/-- **Theorem 6.6 (End-to-end almost-sure consistency via Borel-Cantelli)**: when
`WBar_min n / log n → ∞` and the population spectral margin `γ n` is eventually in `[γ₀, 1/2]`
(`γ₀ > 0`), the truncation-corrected scale-resolved local dimension estimator converges almost
surely to `m`. -/
theorem thm_6_6_almost_sure_consistency {d S m : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ → ℕ} {X : ∀ n : ℕ, Fin (N n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ∀ n, ProbabilityTheory.iIndepFun (X n) μ)
    (hX_meas : ∀ n j, AEMeasurable (X n j) μ)
    {σ : ℕ → Fin S → ℝ} (hσ : ∀ n s, 0 < σ n s)
    {τ γ₀ : ℝ} (hτ : 0 < τ) (hγ₀ : 0 < γ₀) (x : EuclideanSpace ℝ (Fin d))
    {WBar_min γ : ℕ → ℝ}
    (hW_log : Tendsto (fun n : ℕ ↦ WBar_min n / Real.log (n : ℝ)) atTop atTop)
    (hγ_ev : ∀ᶠ n in atTop, γ₀ ≤ γ n) (hγ_le : ∀ᶠ n in atTop, γ n ≤ 1 / 2)
    (valid : ℕ → Fin S → Prop)
    (hWBar_ge : ∀ n : ℕ, ∀ s : Fin S, valid n s →
      WBar_min n ≤ ∑ j : Fin (N n), ∫ ω, empWeight (σ n s) τ x (X n j ω) ∂μ)
    (SigmaBar : ℕ → Fin S → Matrix (Fin d) (Fin d) ℝ)
    (hSigmaBar_eq : ∀ (n : ℕ) (s : Fin S),
      let WBar_s := ∑ j : Fin (N n), ∫ ω, empWeight (σ n s) τ x (X n j ω) ∂μ
      let bBar_s := ∑ j : Fin (N n), ∫ ω, empWeight (σ n s) τ x (X n j ω) • (X n j ω - x) ∂μ
      let QBar_s := ∑ j : Fin (N n), ∫ ω, empSecondMoment {j} (fun k ↦ X n k ω) (σ n s) τ x ∂μ
      SigmaBar n s = WBar_s⁻¹ • QBar_s - (WBar_s ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar_s a * bBar_s c)
    (hSigmaBar : ∀ n s, (SigmaBar n s).IsHermitian)
    (hSigmaHat : ∀ (n : ℕ) (ω : Ω) (s : Fin S),
      (empCov Finset.univ (fun j ↦ X n j ω) (σ n s) τ x).IsHermitian)
    (hmargin : ∀ᶠ n in atTop, ∀ s : Fin S, valid n s → ∀ k : Fin (Fintype.card (Fin d)),
      γ n ≤ |correctedNormalizedSpectrumInc (hSigmaBar n s) (σ n s) τ k - 1 / 2|)
    (h_plateau : ∀ᶠ n in atTop,
      let mPop : Fin S → ℕ := fun s ↦
        dimCountAboveHalf (correctedNormalizedSpectrumInc (hSigmaBar n s) (σ n s) τ)
      ∃ s₀ : ℕ, IsStableScalePair (valid n) mPop s₀ ∧
        (∀ s' < s₀, ¬ IsStableScalePair (valid n) mPop s') ∧
        ∀ hs₀ : s₀ < S, mPop ⟨s₀, hs₀⟩ = m) :
    let mHat : ℕ → Ω → Fin S → ℕ := fun n ω s ↦
      dimCountAboveHalf (correctedNormalizedSpectrumInc (hSigmaHat n ω s) (σ n s) τ)
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, stableLocalDim (valid n) (mHat n ω) = m := by
  intro mHat
  let E : ℕ → Set Ω := fun n ↦ {ω | stableLocalDim (valid n) (mHat n ω) ≠ m}
  let a : ℕ → ℝ := fun n ↦
    (4 * (d : ℝ) + 6) * (S : ℝ) * Real.exp (-thm66RateConst d τ * WBar_min n * (γ n) ^ 2)
  have hbound_ev : ∀ᶠ n in atTop, μ.real (E n) ≤ a n := by
    filter_upwards [hW_log.eventually_ge_atTop 1, eventually_ge_atTop 2,
      hγ_ev, hγ_le, hmargin, h_plateau] with n hWn hn2 hγ_low hγ_up hmgn hplat
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hW_pos : 0 < WBar_min n := by
      have : 1 * Real.log (n : ℝ) ≤ WBar_min n := (le_div_iff₀ hlog_pos).mp hWn; linarith
    exact thm_6_6_finite_sample_bound hd (hX_ind n) (hX_meas n) (hσ n) hτ
      ⟨hγ₀.trans_le hγ_low, hγ_up⟩ hW_pos x (valid n) (hWBar_ge n)
      (SigmaBar n) (hSigmaBar_eq n) (hSigmaBar n) (hSigmaHat n) hmgn hplat
  have hae := ae_eventually_of_eventually_measureReal_le (E := E) (a := a)
    (fun _ ↦ by dsimp [a]; positivity)
    (thm_6_6_tail_summable (thm66RateConst_pos hd hτ) hγ₀ hW_log hγ_ev) hbound_ev
  filter_upwards [hae] with ω hω; exact hω.mono fun n hn ↦ not_ne_iff.mp hn

end Theorem66

/-! ### 3. Unconditional Non-Vacuity Witness for Theorem 6.6 -/

section NonVacuity

private lemma boolProd_uniform_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) :
    let μ₁ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    ∫ p : Bool × Bool, f p ∂(μ₁.prod μ₁) =
      (1 / 4 : ℝ) • (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  intro μ₁
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have h1 : ∀ g : Bool → E, ∫ b : Bool, g b ∂μ₁ = (1 / 2 : ℝ) • (g true + g false) := fun g ↦ by
    dsimp [μ₁]
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, one_div]
  have hf_int : Integrable f (μ₁.prod μ₁) := Integrable.of_finite
  rw [MeasureTheory.integral_prod f hf_int]
  simp_rw [h1]
  simp only [smul_add, smul_smul]
  norm_num
  abel

private lemma iIndepFun_prod_fin_two {α : Type*} [MeasurableSpace α]
    (μ₁ : Measure Bool) [IsProbabilityMeasure μ₁] (g : Bool → α) :
    ProbabilityTheory.iIndepFun
      (fun (j : Fin 2) (p : Bool × Bool) ↦ if j.val = 0 then g p.1 else g p.2)
      (μ₁.prod μ₁) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S f _
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS
    rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hset : (⋂ i ∈ ({0, 1} : Finset (Fin 2)),
        (fun p : Bool × Bool ↦ if i.val = 0 then g p.1 else g p.2) ⁻¹' f i) =
        (g ⁻¹' f 0) ×ˢ (g ⁻¹' f 1) := by
      ext ⟨a, b⟩; simp [Set.mem_prod]
    have h0set : (fun p : Bool × Bool ↦ if (0 : Fin 2).val = 0 then g p.1 else g p.2) ⁻¹' f 0 =
        (g ⁻¹' f 0) ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp
    have h1set : (fun p : Bool × Bool ↦ if (1 : Fin 2).val = 0 then g p.1 else g p.2) ⁻¹' f 1 =
        Set.univ ×ˢ (g ⁻¹' f 1) := by
      ext ⟨a, b⟩; simp
    rw [hset, h0set, h1set, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp
  · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp
  · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hS; simp

/-- Unconditional non-degenerate witness showing that all hypotheses of
`thm_6_6_finite_sample_bound` are simultaneously satisfied by `n = 2` genuinely i.i.d. symmetric
two-point random vectors on `ℝ^2` (`d = 2`, `n = 2`, `m = 1`, `S = 2`, `τ = 3`, strictly increasing
scales `σ = ![1, 11 / 10]`, `WBar_min = 2 * exp(-1 / 2)`, `γ = 1 / 4`). -/
theorem thm_6_6_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (d n S m : ℕ) (_ : 1 ≤ d) (_ : 1 < n) (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ProbabilityTheory.iIndepFun X μ) (_ : ∀ j, AEMeasurable (X j) μ)
      (σ : Fin S → ℝ) (_ : ∀ s, 0 < σ s) (_ : StrictMono σ) (τ γ WBar_min : ℝ)
      (_ : 0 < τ) (_ : γ ∈ Set.Ioc 0 (1 / 2)) (_ : 0 < WBar_min)
      (x : EuclideanSpace ℝ (Fin d)) (valid : Fin S → Prop)
      (_ : ∀ s : Fin S, valid s →
        WBar_min ≤ ∑ j : Fin n, ∫ ω, empWeight (σ s) τ x (X j ω) ∂μ)
      (SigmaBar : Fin S → Matrix (Fin d) (Fin d) ℝ)
      (_ : ∀ s : Fin S,
        let WBar_s := ∑ j : Fin n, ∫ ω, empWeight (σ s) τ x (X j ω) ∂μ
        let bBar_s := ∑ j : Fin n, ∫ ω, empWeight (σ s) τ x (X j ω) • (X j ω - x) ∂μ
        let QBar_s := ∑ j : Fin n, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) (σ s) τ x ∂μ
        SigmaBar s =
          WBar_s⁻¹ • QBar_s - (WBar_s ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar_s a * bBar_s c)
      (hSigmaBar : ∀ s : Fin S, (SigmaBar s).IsHermitian)
      (_ : ∀ (ω : Ω) (s : Fin S),
        (empCov Finset.univ (fun j ↦ X j ω) (σ s) τ x).IsHermitian)
      (_ : ∀ s : Fin S, valid s → ∀ k : Fin (Fintype.card (Fin d)),
        γ ≤ |correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ k - 1 / 2|),
      let mPop : Fin S → ℕ := fun s ↦
        dimCountAboveHalf (correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ)
      ∃ s₀ : ℕ, IsStableScalePair valid mPop s₀ ∧
        (∀ s' < s₀, ¬ IsStableScalePair valid mPop s') ∧
        ∀ hs₀ : s₀ < S, mPop ⟨s₀, hs₀⟩ = m := by
  let μ₁ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let μ : Measure (Bool × Bool) := μ₁.prod μ₁
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
  let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then e₀ else -e₀
  let X : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
    fun j p ↦ if j.val = 0 then g p.1 else g p.2
  let σ : Fin 2 → ℝ := ![1, 11 / 10]
  let τ : ℝ := 3; let γ : ℝ := 1 / 4
  let WBar_min : ℝ := 2 * Real.exp (-1 / 2); let x : EuclideanSpace ℝ (Fin 2) := 0
  let valid : Fin 2 → Prop := fun _ ↦ True
  have hσ_pos : ∀ s : Fin 2, 0 < σ s := fun s ↦ by fin_cases s <;> norm_num [σ]
  have hσ_mono : StrictMono σ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [σ]; norm_num
  have hτ : 0 < τ := by norm_num
  have hWBar_min_pos : 0 < WBar_min := by dsimp [WBar_min]; positivity
  have hw_val (s : Fin 2) (j : Fin 2) (p : Bool × Bool) :
      empWeight (σ s) τ x (X j p) = Real.exp (-1 / (2 * (σ s) ^ 2)) := by
    rw [empWeight_def, truncatedGaussianKernel_def, sub_zero, gaussianKernel_def]
    have hnorm : ‖X j p‖ = 1 := by
      rcases p with ⟨b₁, b₂⟩
      fin_cases j
      · cases b₁ <;> simp [X, g, he₀_norm]
      · cases b₂ <;> simp [X, g, he₀_norm]
    have hle : 1 ≤ τ * σ s := by fin_cases s <;> norm_num [τ, σ]
    rw [hnorm, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]; congr 1; ring
  have hW_eq (s : Fin 2) : (∑ j : Fin 2, ∫ ω, empWeight (σ s) τ x (X j ω) ∂μ) =
      2 * Real.exp (-1 / (2 * (σ s) ^ 2)) := by
    simp_rw [hw_val s]
    rw [Fin.sum_univ_two, integral_const, probReal_univ, one_smul]; ring
  have hW_ge (s : Fin 2) (_ : valid s) :
      WBar_min ≤ ∑ j : Fin 2, ∫ ω, empWeight (σ s) τ x (X j ω) ∂μ := by
    rw [hW_eq s]; dsimp [WBar_min]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    fin_cases s <;> norm_num [σ]
  have hb_eq (s : Fin 2) :
      (∑ j : Fin 2, ∫ ω, empWeight (σ s) τ x (X j ω) • (X j ω - x) ∂μ) = 0 := by
    rw [Fin.sum_univ_two]
    have h0 : (∫ ω, empWeight (σ s) τ x (X 0 ω) • (X 0 ω - x) ∂μ) = 0 := by
      simp_rw [hw_val s 0]
      rw [boolProd_uniform_integral]
      dsimp only [X, g, x]
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Bool.false_eq_true, sub_zero, smul_neg]
      have hzero : Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀ +
          Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀ +
          -(Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀) +
          -(Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀) = 0 := by abel
      rw [hzero, smul_zero]
    have h1 : (∫ ω, empWeight (σ s) τ x (X 1 ω) • (X 1 ω - x) ∂μ) = 0 := by
      simp_rw [hw_val s 1]
      rw [boolProd_uniform_integral]
      dsimp only [X, g, x]
      simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, Bool.false_eq_true, sub_zero,
        smul_neg]
      have hzero : Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀ +
          -(Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀) +
          Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀ +
          -(Real.exp (-1 / (2 * (σ s) ^ 2)) • e₀) = 0 := by abel
      rw [hzero, smul_zero]
    rw [h0, h1, add_zero]
  let diag : Fin 2 → ℝ := fun i ↦ if i.val < 1 then 1 else 0
  let SigmaBar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal diag
  have hQ_eq (s : Fin 2) :
      (∑ j : Fin 2, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) (σ s) τ x ∂μ) =
        (2 * Real.exp (-1 / (2 * (σ s) ^ 2))) • Matrix.diagonal diag := by
    rw [Fin.sum_univ_two]
    have hj : ∀ j : Fin 2, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) (σ s) τ x ∂μ =
        Real.exp (-1 / (2 * (σ s) ^ 2)) • Matrix.diagonal diag := fun j ↦ by
      rw [boolProd_uniform_integral]
      ext a c; simp only [Matrix.smul_apply, smul_eq_mul, empSecondMoment_apply,
        Finset.sum_singleton, hw_val s j, Matrix.add_apply, Matrix.diagonal_apply, diag]
      fin_cases j <;> fin_cases a <;> fin_cases c <;> simp [X, g, e₀, x] <;> ring
    rw [hj 0, hj 1, ← add_smul]; congr 1; ring
  have hSigmaBar_eq : ∀ s : Fin 2,
      let WBar_s := ∑ j : Fin 2, ∫ ω, empWeight (σ s) τ x (X j ω) ∂μ
      let bBar_s := ∑ j : Fin 2, ∫ ω, empWeight (σ s) τ x (X j ω) • (X j ω - x) ∂μ
      let QBar_s := ∑ j : Fin 2, ∫ ω, empSecondMoment {j} (fun k ↦ X k ω) (σ s) τ x ∂μ
      SigmaBar s = WBar_s⁻¹ • QBar_s -
        (WBar_s ^ 2)⁻¹ • Matrix.of fun a c ↦ bBar_s a * bBar_s c := fun s ↦ by
    dsimp only; rw [hW_eq s, hb_eq s, hQ_eq s]
    have hWs_pos : 0 < 2 * Real.exp (-1 / (2 * (σ s) ^ 2)) := by positivity
    rw [show (Matrix.of fun a c : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2)) a *
        (0 : EuclideanSpace ℝ (Fin 2)) c) = 0 by ext a c; simp,
      smul_zero, sub_zero, smul_smul, inv_mul_cancel₀ hWs_pos.ne', one_smul]
  have hSigmaBar : ∀ s : Fin 2, (SigmaBar s).IsHermitian := fun _ ↦ isHermitian_diagonal_real diag
  have hSigmaHat : ∀ (ω : Bool × Bool) (s : Fin 2),
      (empCov Finset.univ (fun j ↦ X j ω) (σ s) τ x).IsHermitian := fun ω s ↦ by
    ext a c; simp only [Matrix.conjTranspose_apply, empCov_def, Matrix.sub_apply, Matrix.smul_apply,
      empSecondMoment_apply, Matrix.of_apply, star_trivial, Fin.sum_univ_two, smul_eq_mul]; ring
  have hinv_ge1 : (1 : ℝ) ≤ (truncFactor 2 τ)⁻¹ :=
    (one_le_inv₀ (truncFactor_pos_of_pos (by omega : 1 ≤ 2) hτ)).mpr
      (truncFactor_le_one (by omega : 1 ≤ 2) hτ)
  have heig_val (s : Fin 2) (k : Fin (Fintype.card (Fin 2))) :
      correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ k =
        if k.val < 1 then 0 else ((σ s) ^ 2)⁻¹ * (truncFactor 2 τ)⁻¹ := by
    rw [correctedNormalizedSpectrumInc_def, normalizedSpectrumInc_def]
    have heig := eigenvaluesInc_diagonal_two_block (d := 2) (m := 1) (by omega)
      (a := (1 : ℝ)) (b := (0 : ℝ)) zero_le_one (hSigmaBar s) k
    simp only [show (2 : ℕ) - 1 = 1 by rfl] at heig
    rw [heig]; split_ifs <;> simp [div_eq_mul_inv]
  have htop_ge (s : Fin 2) : (3 / 4 : ℝ) < ((σ s) ^ 2)⁻¹ * (truncFactor 2 τ)⁻¹ := by
    have hσ_le : (σ s) ^ 2 ≤ 121 / 100 := by fin_cases s <;> norm_num [σ]
    have hinv_σ : (100 / 121 : ℝ) ≤ ((σ s) ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (sq_pos_of_pos (hσ_pos s))]
      linarith
    have hprod : (100 / 121 : ℝ) ≤ ((σ s) ^ 2)⁻¹ * (truncFactor 2 τ)⁻¹ := by
      nlinarith [hinv_ge1, hinv_σ]
    linarith
  have hmargin : ∀ s : Fin 2, valid s → ∀ k : Fin (Fintype.card (Fin 2)),
      γ ≤ |correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ k - 1 / 2| := fun s _ k ↦ by
    rw [heig_val s k]; split_ifs
    · rw [abs_of_neg (by norm_num)]; norm_num [γ]
    · have ht := htop_ge s
      rw [abs_of_pos (by linarith)]; dsimp [γ]; linarith
  have hmPop_eq (s : Fin 2) :
      dimCountAboveHalf (correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ) = 1 := by
    rw [dimCountAboveHalf_def]
    have hflt : (Finset.univ.filter fun k : Fin (Fintype.card (Fin 2)) ↦
        (1 / 2 : ℝ) < correctedNormalizedSpectrumInc (hSigmaBar s) (σ s) τ k) =
        {⟨1, by simp⟩} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        heig_val s k]
      fin_cases k
      · simp [Fin.ext_iff]
      · simp only [Nat.not_lt_of_ge le_rfl, ↓reduceIte, iff_true]; linarith [htop_ge s]
    rw [hflt, Finset.card_singleton]
  refine ⟨Bool × Bool, inferInstance, μ, hμ_prob, 2, 2, 2, 1, by omega, by omega, X,
    iIndepFun_prod_fin_two μ₁ g, fun _ ↦ (measurable_of_countable _).aemeasurable,
    σ, hσ_pos, hσ_mono, τ, γ, WBar_min, hτ, ⟨by norm_num, by norm_num⟩, hWBar_min_pos, x, valid,
    hW_ge, SigmaBar, hSigmaBar_eq, hSigmaBar, hSigmaHat, hmargin, ?_⟩
  dsimp only; refine ⟨0, ?_, fun s' hs' ↦ absurd hs' (Nat.not_lt_zero s'), fun _ ↦ hmPop_eq 0⟩
  rw [isStableScalePair_def]; exact ⟨by omega, trivial, trivial,
    (hmPop_eq 0).trans (hmPop_eq 1).symm⟩

end NonVacuity

end Papers.arxiv_2609_16497
