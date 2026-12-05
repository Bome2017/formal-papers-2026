module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, "A Parallel and Adaptive Mesh-Free Method for
Discontinuous Coefficient Fields in Heterogeneous Porous Media", arXiv:2605.16564 (v1),
https://arxiv.org/abs/2605.16564v1. Original paper copyright (c) 2026 Kapil Chawla, Sanghyun Lee,
and Yeonjong Shin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_16564.ElasticNet
public import Papers.arxiv_2605_16564.ShepardRBF

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coordinate Descent Stationarity and Logarithmic Positivity Recovery

This module formalizes single-coordinate soft-thresholding updates, proximal decrease, global
optimality equivalence for coordinate descent, and the positivity-enforcing logarithmic data
transformation from Section 3.3 of Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, *A Parallel and
Adaptive Mesh-Free Method for Discontinuous Coefficient Fields in Heterogeneous Porous Media*
(`arXiv:2605.16564v1`).

## Main declarations

* **Coordinate descent and soft-thresholding fixed-point optimality**:
  `elasticNetPartialCorr`, `elasticNetCoordUpdate`, `elasticNetCoordUpdate_eq_zero_iff`,
  `elasticNetObj_coordUpdate_gap_le`, `elasticNetObj_coordUpdate_gap_le_of_pos`,
  `elasticNetObj_coordUpdate_le`, `elasticNetObj_coordUpdate_lt_of_ne`,
  `elasticNetObj_coordUpdate_lt_of_ne_of_pos`,
  `isElasticNetMinimizer_iff_forall_coordUpdate_eq`,
  `eq_elasticNetMinimizer_iff_forall_coordUpdate_eq`.
* **Logarithmic data transform and positive permeability recovery**:
  `logDataVec`, `inf'_log_le_logDataVec`, `logDataVec_le_sup'_log`, `exp_logDataVec_apply`,
  `expSurrogate`, `expSurrogate_pos`, `continuous_expSurrogate`, `contDiff_expSurrogate`,
  `exp_inf'_le_expSurrogate_gaussianShepardWeight`,
  `expSurrogate_gaussianShepardWeight_le_exp_sup'`,
  `expSurrogate_log_const`, `expSurrogate_logDataVec`.
* **Coupled `Fin 2` benchmarks**:
  `elasticNetMinimizer_fin2_sparse_witness`,
  `elasticNetMinimizer_fin2_negative_vs_expSurrogate_pos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16564v1`):

* Section 3.3, lines 781–782:
  single-coordinate descent soft-thresholding updates and global minimizer fixed-point equivalence
  formalized in `elasticNetCoordUpdate`, `elasticNetObj_coordUpdate_gap_le`,
  `elasticNetObj_coordUpdate_le`, `elasticNetObj_coordUpdate_lt_of_ne`, and
  `isElasticNetMinimizer_iff_forall_coordUpdate_eq`.
* Section 3.3, Remark 2, lines 784–790:
  logarithmic data transform $\widetilde{K}_T = \log(K_T)$ for $K_T > 0$ and strictly positive
  exponential recovery $K^*(\mathbf{x}) = \exp(\widetilde{K}^*(\mathbf{x})) > 0$ formalized in
  `logDataVec`, `expSurrogate`, `expSurrogate_pos`, `continuous_expSurrogate`,
  `contDiff_expSurrogate`, `exp_inf'_le_expSurrogate_gaussianShepardWeight`,
  `expSurrogate_gaussianShepardWeight_le_exp_sup'`, `expSurrogate_log_const`, and
  `elasticNetMinimizer_fin2_negative_vs_expSurrogate_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16564

open PaperLib Matrix

/-! ### Private soft-thresholding scaling helpers -/

section PrivateHelpers

private lemma max_div_zero_of_pos {u a : ℝ} (ha : 0 < a) :
    max (u / a) 0 = max u 0 / a := by
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_left (div_nonneg hu ha.le), max_eq_left hu]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hu.le ha.le), max_eq_right hu.le, zero_div]

private lemma softThreshold_div_eq_div_of_pos {lam ρ a : ℝ} (ha : 0 < a) :
    Real.softThreshold (lam / a) (ρ / a) = Real.softThreshold lam ρ / a := by
  rw [Real.softThreshold_def, Real.softThreshold_def,
    show ρ / a - lam / a = (ρ - lam) / a by ring,
    show -(ρ / a) - lam / a = (-ρ - lam) / a by ring,
    max_div_zero_of_pos ha, max_div_zero_of_pos ha, sub_div]

end PrivateHelpers

/-! ### 1. Coordinate descent and soft-thresholding fixed-point optimality -/

section CoordinateDescent

variable {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]

/-- Partial residual correlation
$\rho_m(\beta) = \sum_{j \in N} \Phi_{j,m} \bigl(y_j - \sum_{k \ne m} \Phi_{j,k} \beta_k\bigr)$
along coordinate $m \in M$ holding all other coordinates fixed. -/
def elasticNetPartialCorr (Φ : Matrix N M ℝ) (y : N → ℝ) (β : M → ℝ) (m : M) : ℝ :=
  ∑ j : N, Φ j m * (y j - ∑ k ∈ Finset.univ.erase m, Φ j k * β k)

theorem elasticNetPartialCorr_def (Φ : Matrix N M ℝ) (y : N → ℝ) (β : M → ℝ) (m : M) :
    elasticNetPartialCorr Φ y β m =
      ∑ j : N, Φ j m * (y j - ∑ k ∈ Finset.univ.erase m, Φ j k * β k) := by rfl

/-- Relation between the partial residual correlation and the full residual correlation:
$\rho_m(\beta) = (\Phi^\top (y - \Phi \beta))_m +
\bigl(\sum_{j \in N} \Phi_{j,m}^2\bigr) \beta_m$. -/
theorem elasticNetPartialCorr_eq_sub (Φ : Matrix N M ℝ) (y : N → ℝ) (β : M → ℝ) (m : M) :
    elasticNetPartialCorr Φ y β m =
      (Φᵀ *ᵥ (y - Φ *ᵥ β)) m + (∑ j : N, (Φ j m) ^ 2) * β m := by
  rw [elasticNetPartialCorr_def, Finset.sum_mul, Matrix.mulVec, dotProduct,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : (Φ *ᵥ β) j = Φ j m * β m + ∑ k ∈ Finset.univ.erase m, Φ j k * β k := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [Matrix.transpose_apply, Pi.sub_apply, hsplit]
  ring

@[simp, grind =]
theorem elasticNetPartialCorr_update_self (Φ : Matrix N M ℝ) (y : N → ℝ) (β : M → ℝ)
    (m : M) (θ : ℝ) :
    elasticNetPartialCorr Φ y (Function.update β m θ) m = elasticNetPartialCorr Φ y β m := by
  rw [elasticNetPartialCorr_def, elasticNetPartialCorr_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Φ j m * ·) (congrArg (y j - ·) ?_)
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Single-coordinate descent update for the Elastic Net objective along coordinate $m \in M$:
$U_m(\beta) = \frac{S_{\lambda_1}(\rho_m(\beta))}{\sum_{j \in N} \Phi_{j,m}^2 + \lambda_2}$. -/
noncomputable def elasticNetCoordUpdate (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ)
    (β : M → ℝ) (m : M) : ℝ :=
  Real.softThreshold lam1 (∑ j : N, Φ j m * (y j - ∑ k ∈ Finset.univ.erase m, Φ j k * β k)) /
    ((∑ j : N, (Φ j m) ^ 2) + lam2)

theorem elasticNetCoordUpdate_def (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ)
    (β : M → ℝ) (m : M) :
    elasticNetCoordUpdate Φ y lam1 lam2 β m =
      Real.softThreshold lam1
          (∑ j : N, Φ j m * (y j - ∑ k ∈ Finset.univ.erase m, Φ j k * β k)) /
        ((∑ j : N, (Φ j m) ^ 2) + lam2) := by rfl

/-- Expression of `elasticNetCoordUpdate` in terms of `elasticNetPartialCorr`. -/
theorem elasticNetCoordUpdate_eq_div (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ)
    (β : M → ℝ) (m : M) :
    elasticNetCoordUpdate Φ y lam1 lam2 β m =
      Real.softThreshold lam1 (elasticNetPartialCorr Φ y β m) /
        ((∑ j : N, (Φ j m) ^ 2) + lam2) := by rfl

@[simp, grind =]
theorem elasticNetCoordUpdate_update_self (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ)
    (β : M → ℝ) (m : M) (θ : ℝ) :
    elasticNetCoordUpdate Φ y lam1 lam2 (Function.update β m θ) m =
      elasticNetCoordUpdate Φ y lam1 lam2 β m := by
  rw [elasticNetCoordUpdate_eq_div, elasticNetCoordUpdate_eq_div,
    elasticNetPartialCorr_update_self]

/-- Coordinatewise deadzone characterization: when $0 \le \lambda_1$ and
$0 < \sum_{j \in N} \Phi_{j,m}^2 + \lambda_2$, `elasticNetCoordUpdate Φ y lam1 lam2 β m = 0` iff
$|\rho_m(\beta)| \le \lambda_1$. -/
theorem elasticNetCoordUpdate_eq_zero_iff {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (β : M → ℝ) {m : M} (ha : 0 < (∑ j : N, (Φ j m) ^ 2) + lam2) :
    elasticNetCoordUpdate Φ y lam1 lam2 β m = 0 ↔
      |elasticNetPartialCorr Φ y β m| ≤ lam1 := by
  rw [elasticNetCoordUpdate_eq_div, div_eq_zero_iff, or_iff_left ha.ne',
    Real.softThreshold_eq_zero_iff hlam1]

private lemma elasticNetObj_update_sub_eq (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ)
    (β : M → ℝ) (m : M) (θ₁ θ₂ : ℝ) :
    elasticNetObj Φ y lam1 lam2 (Function.update β m θ₂) -
        elasticNetObj Φ y lam1 lam2 (Function.update β m θ₁) =
      ((1 / 2 : ℝ) * ((∑ j : N, (Φ j m) ^ 2) + lam2) * θ₂ ^ 2 -
          elasticNetPartialCorr Φ y β m * θ₂ + lam1 * |θ₂|) -
        ((1 / 2 : ℝ) * ((∑ j : N, (Φ j m) ^ 2) + lam2) * θ₁ ^ 2 -
          elasticNetPartialCorr Φ y β m * θ₁ + lam1 * |θ₁|) := by
  let r : N → ℝ := fun j ↦ y j - ∑ k ∈ Finset.univ.erase m, Φ j k * β k
  have hres : ∀ θ : ℝ, ∀ j : N,
      y j - (Φ *ᵥ Function.update β m θ) j = r j - Φ j m * θ := fun θ j ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase m, Φ j k * Function.update β m θ k =
        ∑ k ∈ Finset.univ.erase m, Φ j k * β k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]; dsimp only [r]; ring
  have hdata : ∀ θ : ℝ, Matrix.vecL2NormSq (y - Φ *ᵥ Function.update β m θ) =
      (∑ j : N, (r j) ^ 2) - 2 * elasticNetPartialCorr Φ y β m * θ +
        (∑ j : N, (Φ j m) ^ 2) * θ ^ 2 := fun θ ↦ by
    rw [Matrix.vecL2NormSq_def, elasticNetPartialCorr_def]
    simp only [Pi.sub_apply, hres θ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [r]; ring
  have hl1 : ∀ θ : ℝ, Matrix.vecL1Norm (Function.update β m θ) =
      |θ| + ∑ k ∈ Finset.univ.erase m, |β k| := fun θ ↦ by
    rw [Matrix.vecL1Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    refine congrArg (|θ| + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hl2 : ∀ θ : ℝ, Matrix.vecL2NormSq (Function.update β m θ) =
      θ ^ 2 + ∑ k ∈ Finset.univ.erase m, (β k) ^ 2 := fun θ ↦ by
    rw [Matrix.vecL2NormSq_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    refine congrArg (θ ^ 2 + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [elasticNetObj_def, elasticNetObj_def, hdata θ₂, hdata θ₁, hl1 θ₂, hl1 θ₁, hl2 θ₂, hl2 θ₁]
  ring

/-- 1D coordinate-slice proximal strong-convexity gap: whenever $0 \le \lambda_1$ and
$0 < \sum_{j \in N} \Phi_{j,m}^2 + \lambda_2$, updating coordinate $m$ via `elasticNetCoordUpdate`
uniquely minimizes the 1D slice `θ ↦ elasticNetObj Φ y lam1 lam2 (Function.update β m θ)` with
exact quadratic curvature gap $\frac{1}{2}\bigl(\sum_{j \in N} \Phi_{j,m}^2 + \lambda_2\bigr)
(\theta - U_m(\beta))^2$. -/
theorem elasticNetObj_coordUpdate_gap_le {Φ : Matrix N M ℝ} (y : N → ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (β : M → ℝ) {m : M} (ha : 0 < (∑ j : N, (Φ j m) ^ 2) + lam2) (θ : ℝ) :
    elasticNetObj Φ y lam1 lam2
        (Function.update β m (elasticNetCoordUpdate Φ y lam1 lam2 β m)) +
      (1 / 2 : ℝ) * ((∑ j : N, (Φ j m) ^ 2) + lam2) *
        (θ - elasticNetCoordUpdate Φ y lam1 lam2 β m) ^ 2 ≤
    elasticNetObj Φ y lam1 lam2 (Function.update β m θ) := by
  set a : ℝ := (∑ j : N, (Φ j m) ^ 2) + lam2
  set ρ : ℝ := elasticNetPartialCorr Φ y β m
  set s : ℝ := elasticNetCoordUpdate Φ y lam1 lam2 β m
  have hs_eq : Real.softThreshold (lam1 / a) (ρ / a) = s := softThreshold_div_eq_div_of_pos ha
  have hprox := Real.proximal_gap_softThreshold (div_nonneg hlam1 ha.le) (ρ / a) θ
  rw [hs_eq] at hprox
  have hscaled := mul_le_mul_of_nonneg_left hprox ha.le
  have hdiff := elasticNetObj_update_sub_eq Φ y lam1 lam2 β m s θ
  have halg : a * ((1 / 2 : ℝ) * (ρ / a - θ) ^ 2 + lam1 / a * |θ|) -
      a * ((1 / 2 : ℝ) * (ρ / a - s) ^ 2 + lam1 / a * |s|) =
      ((1 / 2 : ℝ) * a * θ ^ 2 - ρ * θ + lam1 * |θ|) -
        ((1 / 2 : ℝ) * a * s ^ 2 - ρ * s + lam1 * |s|) := by
    field_simp [ha.ne']; ring
  have hgap_expand : a * ((1 / 2 : ℝ) * (ρ / a - s) ^ 2 + lam1 / a * |s| +
      (1 / 2 : ℝ) * (θ - s) ^ 2) =
      a * ((1 / 2 : ℝ) * (ρ / a - s) ^ 2 + lam1 / a * |s|) +
        (1 / 2 : ℝ) * a * (θ - s) ^ 2 := by ring
  linarith

/-- Coordinate-slice proximal gap specialized to strictly positive $\ell_2$ penalty
$0 < \lambda_2$. -/
theorem elasticNetObj_coordUpdate_gap_le_of_pos (Φ : Matrix N M ℝ) (y : N → ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (β : M → ℝ) (m : M) (θ : ℝ) :
    elasticNetObj Φ y lam1 lam2
        (Function.update β m (elasticNetCoordUpdate Φ y lam1 lam2 β m)) +
      (1 / 2 : ℝ) * ((∑ j : N, (Φ j m) ^ 2) + lam2) *
        (θ - elasticNetCoordUpdate Φ y lam1 lam2 β m) ^ 2 ≤
    elasticNetObj Φ y lam1 lam2 (Function.update β m θ) :=
  elasticNetObj_coordUpdate_gap_le y hlam1 β
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlam2) θ

/-- Monotone coordinate-descent objective decrease: for $0 \le \lambda_1$ and $0 \le \lambda_2$,
updating any single coordinate $m \in M$ via `elasticNetCoordUpdate` never increases
`elasticNetObj`. -/
theorem elasticNetObj_coordUpdate_le {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (β : M → ℝ) (m : M) :
    elasticNetObj Φ y lam1 lam2
        (Function.update β m (elasticNetCoordUpdate Φ y lam1 lam2 β m)) ≤
      elasticNetObj Φ y lam1 lam2 β := by
  have ha_nn : 0 ≤ (∑ j : N, (Φ j m) ^ 2) + lam2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlam2
  rcases eq_or_lt_of_le ha_nn with ha_zero | ha_pos
  · have hsum_zero : ∑ j : N, (Φ j m) ^ 2 = 0 :=
      le_antisymm
        (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (Φ j m)])
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcol_zero : ∀ j : N, Φ j m = 0 := fun j ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (Φ k m)).mp hsum_zero j
        (Finset.mem_univ j)
    have hs_zero : elasticNetCoordUpdate Φ y lam1 lam2 β m = 0 := by
      rw [elasticNetCoordUpdate_def, ← ha_zero, div_zero]
    have hcorr_zero : elasticNetPartialCorr Φ y β m = 0 := by
      simp [elasticNetPartialCorr_def, hcol_zero]
    have hdiff := elasticNetObj_update_sub_eq Φ y lam1 lam2 β m (β m) 0
    rw [Function.update_eq_self, ← ha_zero, hcorr_zero] at hdiff
    simp only [abs_zero, mul_zero, sub_zero] at hdiff
    have hpen : 0 ≤ lam1 * |β m| := mul_nonneg hlam1 (abs_nonneg _)
    rw [hs_zero]; linarith
  · have hgap := elasticNetObj_coordUpdate_gap_le y hlam1 β ha_pos (β m)
    rw [Function.update_eq_self] at hgap
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((∑ j : N, (Φ j m) ^ 2) + lam2) *
        (β m - elasticNetCoordUpdate Φ y lam1 lam2 β m) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) ha_pos.le) (sq_nonneg _)
    linarith

/-- Strict coordinate-descent objective decrease whenever $0 \le \lambda_1$,
$0 < \sum_{j \in N} \Phi_{j,m}^2 + \lambda_2$, and
`elasticNetCoordUpdate Φ y lam1 lam2 β m ≠ β m`. -/
theorem elasticNetObj_coordUpdate_lt_of_ne {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) {β : M → ℝ} {m : M} (ha : 0 < (∑ j : N, (Φ j m) ^ 2) + lam2)
    (hne : elasticNetCoordUpdate Φ y lam1 lam2 β m ≠ β m) :
    elasticNetObj Φ y lam1 lam2
        (Function.update β m (elasticNetCoordUpdate Φ y lam1 lam2 β m)) <
      elasticNetObj Φ y lam1 lam2 β := by
  have hgap := elasticNetObj_coordUpdate_gap_le y hlam1 β ha (β m)
  rw [Function.update_eq_self] at hgap
  have hpos : 0 < (1 / 2 : ℝ) * ((∑ j : N, (Φ j m) ^ 2) + lam2) *
      (β m - elasticNetCoordUpdate Φ y lam1 lam2 β m) ^ 2 :=
    mul_pos (mul_pos (by positivity) ha) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  linarith

/-- Strict coordinate-descent decrease under $0 \le \lambda_1$ and $0 < \lambda_2$ whenever the
updated coordinate differs from $\beta_m$. -/
theorem elasticNetObj_coordUpdate_lt_of_ne_of_pos {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) {β : M → ℝ} {m : M}
    (hne : elasticNetCoordUpdate Φ y lam1 lam2 β m ≠ β m) :
    elasticNetObj Φ y lam1 lam2
        (Function.update β m (elasticNetCoordUpdate Φ y lam1 lam2 β m)) <
      elasticNetObj Φ y lam1 lam2 β :=
  elasticNetObj_coordUpdate_lt_of_ne hlam1
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlam2) hne

/-- Global optimality iff coordinatewise fixed point: for $0 \le \lambda_1$ and $0 < \lambda_2$,
$\hat{\beta}$ globally minimizes `elasticNetObj Φ y lam1 lam2` iff every coordinate $m \in M$ is a
fixed point of `elasticNetCoordUpdate Φ y lam1 lam2`. -/
theorem isElasticNetMinimizer_iff_forall_coordUpdate_eq {Φ : Matrix N M ℝ} {y : N → ℝ}
    {lam1 lam2 : ℝ} {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    IsElasticNetMinimizer Φ y lam1 lam2 βHat ↔
      ∀ m : M, elasticNetCoordUpdate Φ y lam1 lam2 βHat m = βHat m := by
  constructor
  · intro hmin m
    by_contra hne
    exact not_lt_of_ge (isElasticNetMinimizer_iff.mp hmin _)
      (elasticNetObj_coordUpdate_lt_of_ne_of_pos hlam1 hlam2 hne)
  · intro hfix
    rw [isElasticNetMinimizer_iff_variational hlam1 hlam2.le]
    intro β
    let g : M → ℝ := Φᵀ *ᵥ (Φ *ᵥ βHat - y) + lam2 • βHat
    have hcoord : ∀ m : M, 0 ≤ g m * (β m - βHat m) + lam1 * (|β m| - |βHat m|) := fun m ↦ by
      set a : ℝ := (∑ j : N, (Φ j m) ^ 2) + lam2
      have hgap := elasticNetObj_coordUpdate_gap_le_of_pos Φ y hlam1 hlam2 βHat m (β m)
      rw [hfix m, Function.update_eq_self] at hgap
      have hslice := elasticNetObj_update_sub_eq Φ y lam1 lam2 βHat m (βHat m) (β m)
      rw [Function.update_eq_self] at hslice
      have hg_app : g m = (∑ j : N, Φ j m * ((Φ *ᵥ βHat) j - y j)) + lam2 * βHat m := rfl
      have hg_eq : a * βHat m - elasticNetPartialCorr Φ y βHat m = g m := by
        rw [elasticNetPartialCorr_eq_sub, hg_app, Matrix.mulVec, dotProduct]
        have hneg : ∑ j : N, Φ j m * (y j - (Φ *ᵥ βHat) j) =
            -(∑ j : N, Φ j m * ((Φ *ᵥ βHat) j - y j)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [a, Matrix.transpose_apply, Pi.sub_apply]
        linarith
      have hpoly : ((1 / 2 : ℝ) * a * (β m) ^ 2 - elasticNetPartialCorr Φ y βHat m * β m +
            lam1 * |β m|) -
          ((1 / 2 : ℝ) * a * (βHat m) ^ 2 - elasticNetPartialCorr Φ y βHat m * βHat m +
            lam1 * |βHat m|) =
          (a * βHat m - elasticNetPartialCorr Φ y βHat m) * (β m - βHat m) +
            (1 / 2 : ℝ) * a * (β m - βHat m) ^ 2 + lam1 * (|β m| - |βHat m|) := by ring
      rw [hpoly, hg_eq] at hslice
      linarith
    have hsum_split :
        dotProduct g (β - βHat) + lam1 * (Matrix.vecL1Norm β - Matrix.vecL1Norm βHat) =
          ∑ m : M, (g m * (β m - βHat m) + lam1 * (|β m| - |βHat m|)) := by
      simp only [dotProduct, Pi.sub_apply, Matrix.vecL1Norm_def, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsum_split]
    exact Finset.sum_nonneg fun m _ ↦ hcoord m

/-- Coordinatewise fixed-point characterization of `elasticNetMinimizer` for $0 \le \lambda_1$ and
$0 < \lambda_2$. -/
theorem eq_elasticNetMinimizer_iff_forall_coordUpdate_eq {Φ : Matrix N M ℝ} {y : N → ℝ}
    {lam1 lam2 : ℝ} {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    βHat = elasticNetMinimizer Φ y lam1 lam2 ↔
      ∀ m : M, elasticNetCoordUpdate Φ y lam1 lam2 βHat m = βHat m := by
  rw [← isElasticNetMinimizer_iff_eq_elasticNetMinimizer hlam1 hlam2,
    isElasticNetMinimizer_iff_forall_coordUpdate_eq hlam1 hlam2]

end CoordinateDescent

/-! ### 2. Logarithmic data transform and positive permeability recovery -/

section LogTransformAndPositiveRecovery

/-- Elementwise logarithmic data transform $\widetilde{K}_j = \log(K_j)$ mapping positive
elementwise permeability values $K : N \to \mathbb{R}$ to log-permeability regression targets. -/
noncomputable def logDataVec {N : Type*} (K : N → ℝ) : N → ℝ :=
  fun j ↦ Real.log (K j)

theorem logDataVec_def {N : Type*} (K : N → ℝ) :
    logDataVec K = fun j ↦ Real.log (K j) := by rfl

@[simp, grind =]
theorem logDataVec_apply {N : Type*} (K : N → ℝ) (j : N) :
    logDataVec K j = Real.log (K j) := by rfl

/-- Lower extreme bound $\log(\min_k K_k) \le (\mathrm{logDataVec}\,K)_j$ for strictly positive
elementwise permeability data on a finite index set. -/
theorem inf'_log_le_logDataVec {N : Type*} [Fintype N] [Nonempty N] {K : N → ℝ}
    (hK : ∀ k : N, 0 < K k) (j : N) :
    Real.log (Finset.univ.inf' Finset.univ_nonempty K) ≤ logDataVec K j := by
  have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty K :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hK k
  exact Real.log_le_log hpos (Finset.inf'_le K (Finset.mem_univ j))

/-- Upper extreme bound $(\mathrm{logDataVec}\,K)_j \le \log(\max_k K_k)$ for strictly positive
elementwise permeability data on a finite index set. -/
theorem logDataVec_le_sup'_log {N : Type*} [Fintype N] [Nonempty N] {K : N → ℝ}
    (hK : ∀ k : N, 0 < K k) (j : N) :
    logDataVec K j ≤ Real.log (Finset.univ.sup' Finset.univ_nonempty K) :=
  Real.log_le_log (hK j) (Finset.le_sup' K (Finset.mem_univ j))

/-- Exponentiating `logDataVec K j` recovers $K_j$ whenever $0 < K_j$. -/
theorem exp_logDataVec_apply {N : Type*} {K : N → ℝ} {j : N} (hK : 0 < K j) :
    Real.exp (logDataVec K j) = K j :=
  Real.exp_log hK

/-- Exponential permeability surrogate recovery $K^*(x) = \exp(\widetilde{K}^*(x))$ mapping a
real-valued log-permeability surrogate `logKStar : α → ℝ` to a strictly positive field. -/
noncomputable def expSurrogate {α : Type*} (logKStar : α → ℝ) (x : α) : ℝ :=
  Real.exp (logKStar x)

theorem expSurrogate_def {α : Type*} (logKStar : α → ℝ) (x : α) :
    expSurrogate logKStar x = Real.exp (logKStar x) := by rfl

@[simp, grind =]
theorem expSurrogate_apply {α : Type*} (logKStar : α → ℝ) (x : α) :
    expSurrogate logKStar x = Real.exp (logKStar x) := by rfl

/-- Strict pointwise positivity $0 < \exp(\widetilde{K}^*(x))$ of the recovered permeability
surrogate for every log-space approximation `logKStar` and every point $x$. -/
theorem expSurrogate_pos {α : Type*} (logKStar : α → ℝ) (x : α) :
    0 < expSurrogate logKStar x :=
  Real.exp_pos (logKStar x)

/-- Continuity of `expSurrogate logKStar` whenever `logKStar` is continuous. -/
@[continuity, fun_prop]
theorem continuous_expSurrogate {α : Type*} [TopologicalSpace α] {logKStar : α → ℝ}
    (hcont : Continuous logKStar) : Continuous (expSurrogate logKStar) :=
  Real.continuous_exp.comp hcont

/-- $C^n$ smoothness preservation: if `logKStar : E → ℝ` is $C^n$ on a real normed space $E$, then
`expSurrogate logKStar` is $C^n$. -/
@[fun_prop]
theorem contDiff_expSurrogate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {logKStar : E → ℝ} (hcd : ContDiff ℝ n logKStar) :
    ContDiff ℝ n (expSurrogate logKStar) :=
  Real.contDiff_exp.comp hcd

/-- Lower geometric-convex-hull bound $\exp(\min_m \beta_m) \le \exp(\widetilde{K}^*(\mathbf{x}))$
for any nonempty Shepard-normalized Gaussian log-permeability surrogate. -/
theorem exp_inf'_le_expSurrogate_gaussianShepardWeight {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (β : M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (Finset.univ.inf' Finset.univ_nonempty β) ≤
      expSurrogate (rbfSurrogate (gaussianShepardWeight c σ) β) x :=
  Real.exp_le_exp.mpr (inf'_le_rbfSurrogate_gaussianShepardWeight c σ β x)

/-- Upper geometric-convex-hull bound $\exp(\widetilde{K}^*(\mathbf{x})) \le \exp(\max_m \beta_m)$
for any nonempty Shepard-normalized Gaussian log-permeability surrogate. -/
theorem expSurrogate_gaussianShepardWeight_le_exp_sup' {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ) (β : M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    expSurrogate (rbfSurrogate (gaussianShepardWeight c σ) β) x ≤
      Real.exp (Finset.univ.sup' Finset.univ_nonempty β) :=
  Real.exp_le_exp.mpr (rbfSurrogate_gaussianShepardWeight_le_sup' c σ β x)

/-- Exact constant preservation: for any constant permeability $K_0 > 0$, recovering from the
constant log-surrogate $\widetilde{K}^*(x) = \log(K_0)$ yields $K^*(x) = K_0$ everywhere. -/
theorem expSurrogate_log_const {α : Type*} {K₀ : ℝ} (hK₀ : 0 < K₀) (x : α) :
    expSurrogate (fun _ : α ↦ Real.log K₀) x = K₀ :=
  Real.exp_log hK₀

/-- Exact pointwise inversion of `logDataVec` by `expSurrogate` on positive data $K_j > 0$. -/
theorem expSurrogate_logDataVec {N : Type*} {K : N → ℝ} {j : N} (hK : 0 < K j) :
    expSurrogate (logDataVec K) j = K j :=
  Real.exp_log hK

end LogTransformAndPositiveRecovery

/-! ### 3. Concrete `Fin 2` non-vacuity witnesses -/

section ConcreteFin2Witnesses

private lemma fin2_erase_zero : Finset.univ.erase (0 : Fin 2) = {1} := by decide

private lemma fin2_erase_one : Finset.univ.erase (1 : Fin 2) = {0} := by decide

/-- Concrete coupled $2 \times 2$ RBF-like Elastic Net benchmark with positive overlapping feature
matrix $\Phi = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}$, positive target vector
$y = (11/4, 1/2)^\top$, $\lambda_1 = 1$, and $\lambda_2 = 3/4$, whose unique global minimizer
`elasticNetMinimizer Φ y 1 (3 / 4) = ![1, 0]` has one active nonzero coordinate and one sparse
zero coordinate. -/
theorem elasticNetMinimizer_fin2_sparse_witness :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j m ↦ if j = m then 1 else 1 / 2
    let y : Fin 2 → ℝ := ![11 / 4, 1 / 2]
    (∀ j m : Fin 2, 0 < Φ j m) ∧
      (∀ j : Fin 2, 0 < y j) ∧
      elasticNetMinimizer Φ y 1 (3 / 4) = ![1, 0] ∧
      elasticNetMinimizer Φ y 1 (3 / 4) 0 ≠ 0 ∧
      elasticNetMinimizer Φ y 1 (3 / 4) 1 = 0 := by
  intro Φ y
  have hΦ_pos : ∀ j m : Fin 2, 0 < Φ j m := fun j m ↦ by
    fin_cases j <;> fin_cases m <;> norm_num [Φ]
  have hy_pos : ∀ j : Fin 2, 0 < y j := fun j ↦ by
    fin_cases j <;> norm_num [y]
  have hmin : ![1, 0] = elasticNetMinimizer Φ y 1 (3 / 4) := by
    rw [eq_elasticNetMinimizer_iff_forall_coordUpdate_eq (by norm_num) (by norm_num)]
    intro m
    obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    · rw [elasticNetCoordUpdate_def, fin2_erase_zero]
      have hρ : (∑ j : Fin 2, Φ j 0 * (y j - ∑ k ∈ ({1} : Finset (Fin 2)), Φ j k * ![1, 0] k)) =
          3 := by
        simp only [Φ, y, Fin.sum_univ_two, Finset.sum_singleton, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        norm_num
      have ha : (∑ j : Fin 2, (Φ j 0) ^ 2) + 3 / 4 = 2 := by
        simp only [Φ, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        norm_num
      rw [hρ, ha, Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · rw [elasticNetCoordUpdate_def, fin2_erase_one]
      have hρ : (∑ j : Fin 2, Φ j 1 * (y j - ∑ k ∈ ({0} : Finset (Fin 2)), Φ j k * ![1, 0] k)) =
          7 / 8 := by
        simp only [Φ, y, Fin.sum_univ_two, Finset.sum_singleton, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one, ↓reduceIte]
        norm_num
      rw [hρ, Real.softThreshold_of_abs_le (by norm_num)]
      norm_num
  refine ⟨hΦ_pos, hy_pos, hmin.symm, ?_, ?_⟩
  · rw [← hmin]; norm_num
  · rw [← hmin]; norm_num

/-- Positivity necessity and logarithmic recovery benchmark on `Fin 2`: for strictly positive
high-contrast permeability data $K = (99/28, 1/28)^\top > 0$, strictly positive overlapping feature
matrix $\Phi = \begin{pmatrix} 1 & 3/4 \\ 3/4 & 1 \end{pmatrix} > 0$, and regularization parameters
$\lambda_1 = \lambda_2 = 1/16 > 0$, direct untransformed Elastic Net regression yields
`elasticNetMinimizer Φ K (1 / 16) (1 / 16) = ![4, -2]`, whose surrogate evaluation at the strictly
positive RBF vector $\varphi_* = (1/4, 1)^\top > 0$ is strictly negative ($-1 < 0$), whereas
regressing on `logDataVec K` and recovering via `expSurrogate` produces a strictly positive
permeability field everywhere. -/
theorem elasticNetMinimizer_fin2_negative_vs_expSurrogate_pos :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j m ↦ if j = m then 1 else 3 / 4
    let K : Fin 2 → ℝ := ![99 / 28, 1 / 28]
    let φStar : Fin 2 → ℝ := ![1 / 4, 1]
    (∀ j : Fin 2, 0 < K j) ∧
      (∀ j m : Fin 2, 0 < Φ j m) ∧
      (∀ m : Fin 2, 0 < φStar m) ∧
      elasticNetMinimizer Φ K (1 / 16) (1 / 16) = ![4, -2] ∧
      (∑ m : Fin 2, elasticNetMinimizer Φ K (1 / 16) (1 / 16) m * φStar m) < 0 ∧
      ∀ {α : Type*} (φEval : α → Fin 2 → ℝ) (x : α),
        0 < expSurrogate
          (fun z ↦ ∑ m : Fin 2,
            elasticNetMinimizer Φ (logDataVec K) (1 / 16) (1 / 16) m * φEval z m) x := by
  intro Φ K φStar
  have hK_pos : ∀ j : Fin 2, 0 < K j := fun j ↦ by
    fin_cases j <;> norm_num [K]
  have hΦ_pos : ∀ j m : Fin 2, 0 < Φ j m := fun j m ↦ by
    fin_cases j <;> fin_cases m <;> norm_num [Φ]
  have hφ_pos : ∀ m : Fin 2, 0 < φStar m := fun m ↦ by
    fin_cases m <;> norm_num [φStar]
  have hmin : ![4, -2] = elasticNetMinimizer Φ K (1 / 16) (1 / 16) := by
    rw [eq_elasticNetMinimizer_iff_forall_coordUpdate_eq (by norm_num) (by norm_num)]
    intro m
    obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    · rw [elasticNetCoordUpdate_def, fin2_erase_zero]
      have hρ : (∑ j : Fin 2, Φ j 0 * (K j - ∑ k ∈ ({1} : Finset (Fin 2)), Φ j k * ![4, -2] k)) =
          105 / 16 := by
        simp only [Φ, K, Fin.sum_univ_two, Finset.sum_singleton, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        norm_num
      have ha : (∑ j : Fin 2, (Φ j 0) ^ 2) + 1 / 16 = 13 / 8 := by
        simp only [Φ, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        norm_num
      rw [hρ, ha, Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · rw [elasticNetCoordUpdate_def, fin2_erase_one]
      have hρ : (∑ j : Fin 2, Φ j 1 * (K j - ∑ k ∈ ({0} : Finset (Fin 2)), Φ j k * ![4, -2] k)) =
          -(53 / 16) := by
        simp only [Φ, K, Fin.sum_univ_two, Finset.sum_singleton, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one, ↓reduceIte]
        norm_num
      have ha : (∑ j : Fin 2, (Φ j 1) ^ 2) + 1 / 16 = 13 / 8 := by
        simp only [Φ, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, zero_ne_one, ↓reduceIte]
        norm_num
      rw [hρ, ha, Real.softThreshold_of_le_neg (by norm_num) (by norm_num)]
      norm_num
  refine ⟨hK_pos, hΦ_pos, hφ_pos, hmin.symm, ?_, fun φEval x ↦ expSurrogate_pos _ x⟩
  rw [← hmin, Fin.sum_univ_two]; norm_num [φStar]

end ConcreteFin2Witnesses

end Papers.arxiv_2605_16564
