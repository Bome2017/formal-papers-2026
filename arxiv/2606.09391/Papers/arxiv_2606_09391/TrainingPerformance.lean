module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristos Tyralis, Georgia Papacharalampous,
   "Kling-Gupta linear regression", arXiv:2606.09391, https://arxiv.org/abs/2606.09391. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09391.KlingGuptaRegression

/-!
# Comparative Training-Set Performance of OLS and Kling--Gupta Linear Regression

Exact finite-sample training-set evaluations of mean squared error ($\mathrm{MSE}$),
Nash--Sutcliffe efficiency ($\mathrm{NSE}$), Kling--Gupta loss ($L_{\mathrm{KG}}$), and
Kling--Gupta efficiency ($\mathrm{KGE}$) for ordinary least squares (OLS) and Kling--Gupta (KG)
linear regression in both multiple-predictor and single-predictor settings, together with the
resulting structural performance trade-offs, impossibility of simultaneous $\mathrm{NSE}$ and
$\mathrm{KGE}$ maximization, exact $\mathrm{NSE}$--$\mathrm{KGE}$ relations, and concrete
non-vacuity witnesses, formalized under standard Lean axioms.

## Main declarations

- `sampleMSEVec_olsTrainPred`, `nashSutcliffeEfficiency_olsTrainPred`,
  `klingGuptaLoss_olsTrainPred`, `klingGuptaEfficiency_olsTrainPred`: multiple-predictor OLS
  training-set performance identities.
- `sampleMSEVec_of_isKgMinimizer`, `sampleMSEVec_kgTrainPred`,
  `nashSutcliffeEfficiency_of_isKgMinimizer`, `nashSutcliffeEfficiency_kgTrainPred`,
  `klingGuptaLoss_of_isKgMinimizer`, `klingGuptaLoss_kgTrainPred_eq_olsCorrZero`,
  `klingGuptaEfficiency_of_isKgMinimizer`, `klingGuptaEfficiency_kgTrainPred`: multiple-predictor
  Kling--Gupta training-set performance identities for every minimizer (covering both $s \neq 0$
  and $s = 0$ ellipsoid minimizers) and for `kgTrainPred`.
- `sampleMSEVec_olsFitted`, `nashSutcliffeEfficiency_olsFitted`, `klingGuptaLoss_olsFitted`,
  `klingGuptaEfficiency_olsFitted`, `sampleMSEVec_of_isMinOn_kg_affine`, `sampleMSEVec_kgFitted`,
  `nashSutcliffeEfficiency_of_isMinOn_kg_affine`, `nashSutcliffeEfficiency_kgFitted`,
  `klingGuptaLoss_of_isMinOn_kg_affine`, `klingGuptaLoss_kgFitted`,
  `klingGuptaEfficiency_of_isMinOn_kg_affine`, `klingGuptaEfficiency_kgFitted`: single-predictor
  training-set performance identities bridged via `Fin 1` design matrices.
- `nashSutcliffeEfficiency_ols_sub_kg`, `nashSutcliffeEfficiency_kg_le_ols`,
  `nashSutcliffeEfficiency_kg_lt_ols_iff`, `nashSutcliffeEfficiency_kg_lt_zero_iff`,
  `klingGuptaLoss_ols_eq_two_mul_kg`, `klingGuptaEfficiency_ols_le_kg`,
  `klingGuptaEfficiency_ols_lt_kg_iff`, `klingGuptaEfficiency_ols_lt_zero_iff`: structural
  $\mathrm{NSE}$ and $\mathrm{KGE}$/$L_{\mathrm{KG}}$ trade-offs and negative-efficiency
  thresholds ($\rho_{\mathrm{OLS}_{(0)}} < 1/2$ and $\rho_{\mathrm{OLS}_{(0)}} < 1 - 1/\sqrt{2}$).
- `isMaxOn_nashSutcliffeEfficiency_linearPred_iff_eq_ols`, `not_exists_simultaneous_max_nse_kge`,
  `ols_eq_kg_of_olsCorrZero_eq_one`, `ols_eq_kg_and_simultaneous_max_of_olsCorrZero_eq_one`,
  `exists_simultaneous_max_nse_kge_iff`: impossibility of simultaneously maximizing $\mathrm{NSE}$
  and $\mathrm{KGE}$ whenever $\rho_{\mathrm{OLS}_{(0)}} < 1$, and exact coincidence with
  $\mathrm{NSE} = \mathrm{KGE} = 1$ at $\rho_{\mathrm{OLS}_{(0)}} = 1$.
- `nashSutcliffeEfficiency_eq_two_mul_klingGuptaEfficiency_sub_one_of_isKgMinimizer`,
  `nashSutcliffeEfficiency_eq_two_mul_klingGuptaEfficiency_sub_one_kgTrainPred`,
  `nashSutcliffeEfficiency_olsTrainPred_eq_klingGuptaEfficiency`: finite-sample linear
  $\mathrm{NSE}$--$\mathrm{KGE}$ identity under Kling--Gupta training and quadratic analogue under
  OLS training.
- `trainingPerformance_fin_four_two_witness`,
  `trainingPerformance_fin_four_two_zero_crossCov_witness`: concrete `Fin 4 × Fin 2` witnesses
  demonstrating strict metric separation, absence of a simultaneous maximizer, and the negative
  $\mathrm{NSE}$ zero-cross-covariance ellipsoid regime.

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- Abstract: impossibility of simultaneously maximizing $\mathrm{NSE}$ and $\mathrm{KGE}$
  (`not_exists_simultaneous_max_nse_kge`, `exists_simultaneous_max_nse_kge_iff`).
- Section 3.3, Table 2, and Proof B.3:
  - Proof B.3 (i) & upper-panel OLS column: `eq:OSL_training_MSE` (`sampleMSEVec_olsTrainPred`),
    `nashSutcliffeEfficiency_olsTrainPred`, `eq:OSL_training_LKG` (`klingGuptaLoss_olsTrainPred`),
    `klingGuptaEfficiency_olsTrainPred`.
  - Proof B.3 (ii) & upper-panel KG column: `eq:KG_training_MSE`
    (`sampleMSEVec_of_isKgMinimizer`, `sampleMSEVec_kgTrainPred`),
    `nashSutcliffeEfficiency_of_isKgMinimizer`, `nashSutcliffeEfficiency_kgTrainPred`,
    `eq:KG_training_LKG` (`klingGuptaLoss_of_isKgMinimizer`,
    `klingGuptaLoss_kgTrainPred_eq_olsCorrZero`), `klingGuptaEfficiency_of_isKgMinimizer`,
    `klingGuptaEfficiency_kgTrainPred`.
  - Proof B.3 (iii) & lower-panel single-predictor entries: `sampleMSEVec_olsFitted`,
    `nashSutcliffeEfficiency_olsFitted`, `klingGuptaLoss_olsFitted`,
    `klingGuptaEfficiency_olsFitted`, `sampleMSEVec_of_isMinOn_kg_affine`,
    `sampleMSEVec_kgFitted`, `nashSutcliffeEfficiency_of_isMinOn_kg_affine`,
    `nashSutcliffeEfficiency_kgFitted`, `klingGuptaLoss_of_isMinOn_kg_affine`,
    `klingGuptaLoss_kgFitted`, `klingGuptaEfficiency_of_isMinOn_kg_affine`,
    `klingGuptaEfficiency_kgFitted`.
  - Structural trade-offs (Section 3.3 & Section 3.5.1): `nashSutcliffeEfficiency_ols_sub_kg`,
    `nashSutcliffeEfficiency_kg_le_ols`, `nashSutcliffeEfficiency_kg_lt_ols_iff`,
    `nashSutcliffeEfficiency_kg_lt_zero_iff`, `klingGuptaLoss_ols_eq_two_mul_kg`,
    `klingGuptaEfficiency_ols_le_kg`, `klingGuptaEfficiency_ols_lt_kg_iff`,
    `klingGuptaEfficiency_ols_lt_zero_iff`.
- Section 5.1(v), Gupta et al. (2009) identity:
  `nashSutcliffeEfficiency_eq_two_mul_klingGuptaEfficiency_sub_one_of_isKgMinimizer`,
  `nashSutcliffeEfficiency_eq_two_mul_klingGuptaEfficiency_sub_one_kgTrainPred`,
  `nashSutcliffeEfficiency_olsTrainPred_eq_klingGuptaEfficiency`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open ProbabilityTheory
open scoped Matrix

/-! ### Multiple-Predictor OLS Training-Set Performance -/

section MultipleOLSPerformance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Training-set MSE of multiple-predictor OLS predictions:
$\mathrm{MSE}(z_{\mathrm{OLS}}, y) = \sigma^2(y)(1 - \rho_{\mathrm{OLS}_{(0)}}^2)$, holding
uniformly across both non-zero and zero sample cross-covariance vectors. -/
theorem sampleMSEVec_olsTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    sampleMSEVec (olsTrainPred X y) y = sampleVariance y * (1 - olsCorrZero X y ^ 2) := by
  by_cases hs : sampleCrossCovVec X y ≠ 0
  · have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs
    have hσ_ols : 0 < olsStdDev X y := (olsStdDev_pos_iff hX h1 y).mpr hs
    have hz_var : 0 < sampleVariance (olsTrainPred X y) :=
      (sampleStdDev_pos_iff_sampleVariance_pos _).mp (by rwa [← olsStdDev_def])
    have hcorr : olsCorr X y = olsCorrZero X y := by
      rw [olsCorrZero_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    rw [sampleMSEVec_eq_bias_sq_add_var_sub_corr hz_var hy_var, sampleMean_olsTrainPred,
      ← sampleStdDev_sq (olsTrainPred X y), ← olsStdDev_def, ← olsCorr_def, hcorr,
      olsStdDev_eq_olsCorrZero_mul_sampleStdDev hX h1]
    have hsq : sampleStdDev y ^ 2 = sampleVariance y := sampleStdDev_sq y
    calc
      (sampleMean y - sampleMean y) ^ 2 + (olsCorrZero X y * sampleStdDev y) ^ 2 +
          sampleVariance y -
          2 * olsCorrZero X y * (olsCorrZero X y * sampleStdDev y) * sampleStdDev y
        = sampleVariance y - olsCorrZero X y ^ 2 * sampleStdDev y ^ 2 := by ring
      _ = sampleVariance y * (1 - olsCorrZero X y ^ 2) := by rw [hsq]; ring
  · push Not at hs
    have hcorr0 : olsCorrZero X y = 0 := by
      rw [olsCorrZero_def, ite_eq_right_iff.mpr (fun h ↦ absurd hs h)]
    rw [olsTrainPred_of_sampleCrossCovVec_eq_zero hs, sampleMSEVec_const_sampleMean, hcorr0]
    ring

/-- Training-set Nash--Sutcliffe efficiency of multiple-predictor OLS predictions:
$\mathrm{NSE}(z_{\mathrm{OLS}}, y) = \rho_{\mathrm{OLS}_{(0)}}^2$ whenever
`0 < sampleVariance y`. -/
theorem nashSutcliffeEfficiency_olsTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_var : 0 < sampleVariance y) :
    nashSutcliffeEfficiency (olsTrainPred X y) y = olsCorrZero X y ^ 2 := by
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance, sampleMSEVec_olsTrainPred hX h1,
    mul_div_cancel_left₀ _ hy_var.ne']
  ring

/-- Training-set Kling--Gupta loss of multiple-predictor OLS predictions:
$L_{\mathrm{KG}}(z_{\mathrm{OLS}}, y) = 2(1 - \rho_{\mathrm{OLS}_{(0)}})^2$ whenever
`sampleMean y ≠ 0` and `sampleCrossCovVec X y ≠ 0`. -/
theorem klingGuptaLoss_olsTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaLoss (olsTrainPred X y) y = 2 * (1 - olsCorrZero X y) ^ 2 := by
  have hcorr : olsCorr X y = olsCorrZero X y := by
    rw [olsCorrZero_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
  rw [klingGuptaLoss_eq_sum_sq, sampleMean_olsTrainPred, div_self hy_mean, ← olsStdDev_def,
    ← olsCorr_def, ← olsCorrZero_eq_div hX h1, hcorr]
  ring

/-- Training-set Kling--Gupta efficiency of multiple-predictor OLS predictions:
$\mathrm{KGE}(z_{\mathrm{OLS}}, y) = \sqrt{2}\,\rho_{\mathrm{OLS}_{(0)}} + 1 - \sqrt{2}$
whenever `sampleMean y ≠ 0` and `sampleCrossCovVec X y ≠ 0`. -/
theorem klingGuptaEfficiency_olsTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaEfficiency (olsTrainPred X y) y = √2 * olsCorrZero X y + 1 - √2 := by
  rw [klingGuptaEfficiency_def, klingGuptaLoss_olsTrainPred hX h1 hy_mean hs,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (sub_nonneg.mpr (olsCorrZero_le_one X y))]
  ring

end MultipleOLSPerformance

/-! ### Multiple-Predictor Kling--Gupta Training-Set Performance -/

section MultipleKGPerformance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Training-set MSE for every multiple-predictor Kling--Gupta minimizer (covering both non-zero
and zero cross-covariance regimes):
$\mathrm{MSE}(z_{\mathrm{KG}}, y) = 2\sigma^2(y)(1 - \rho_{\mathrm{OLS}_{(0)}})$. -/
theorem sampleMSEVec_of_isKgMinimizer {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    sampleMSEVec (linearPred X θ.1 θ.2) y = 2 * sampleVariance y * (1 - olsCorrZero X y) := by
  have hmean := sampleMean_of_isKgMinimizer hX h1 hy_mean hy_var hθ
  have hvar := sampleVariance_of_isKgMinimizer hX h1 hy_mean hy_var hθ
  have hstd := sampleStdDev_of_isKgMinimizer hX h1 hy_mean hy_var hθ
  have hcorr := empiricalCorrelation_of_isKgMinimizer hX h1 hy_mean hθ
  have hz_var : 0 < sampleVariance (linearPred X θ.1 θ.2) := by rwa [hvar]
  rw [sampleMSEVec_eq_bias_sq_add_var_sub_corr hz_var hy_var, hmean, hvar, hstd, hcorr]
  have hsq : sampleStdDev y * sampleStdDev y = sampleVariance y := by
    rw [← sq, sampleStdDev_sq]
  calc
    (sampleMean y - sampleMean y) ^ 2 + sampleVariance y + sampleVariance y -
        2 * olsCorrZero X y * sampleStdDev y * sampleStdDev y
      = 2 * sampleVariance y - 2 * olsCorrZero X y * (sampleStdDev y * sampleStdDev y) := by ring
    _ = 2 * sampleVariance y * (1 - olsCorrZero X y) := by rw [hsq]; ring

/-- Training-set MSE of `kgTrainPred X y` whenever `sampleCrossCovVec X y ≠ 0`:
$\mathrm{MSE}(z_{\mathrm{KG}}, y) = 2\sigma^2(y)(1 - \rho_{\mathrm{OLS}_{(0)}})$. -/
theorem sampleMSEVec_kgTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) :
    sampleMSEVec (kgTrainPred X y) y = 2 * sampleVariance y * (1 - olsCorrZero X y) := by
  have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs
  have hstd : sampleStdDev (kgTrainPred X y) = sampleStdDev y :=
    sampleStdDev_kgTrainPred hX h1 hs
  have hvar : sampleVariance (kgTrainPred X y) = sampleVariance y := by
    rw [← sampleStdDev_sq, hstd, sampleStdDev_sq]
  have hz_var : 0 < sampleVariance (kgTrainPred X y) := by rwa [hvar]
  have hcorr : empiricalCorrelation (kgTrainPred X y) y = olsCorrZero X y := by
    rw [empiricalCorrelation_kgTrainPred hX h1 hs, olsCorrZero_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
  rw [sampleMSEVec_eq_bias_sq_add_var_sub_corr hz_var hy_var, sampleMean_kgTrainPred, hvar, hstd,
    hcorr]
  have hsq : sampleStdDev y * sampleStdDev y = sampleVariance y := by
    rw [← sq, sampleStdDev_sq]
  calc
    (sampleMean y - sampleMean y) ^ 2 + sampleVariance y + sampleVariance y -
        2 * olsCorrZero X y * sampleStdDev y * sampleStdDev y
      = 2 * sampleVariance y - 2 * olsCorrZero X y * (sampleStdDev y * sampleStdDev y) := by ring
    _ = 2 * sampleVariance y * (1 - olsCorrZero X y) := by rw [hsq]; ring

/-- Training-set Nash--Sutcliffe efficiency for every multiple-predictor Kling--Gupta minimizer:
$\mathrm{NSE}(z_{\mathrm{KG}}, y) = 2\rho_{\mathrm{OLS}_{(0)}} - 1$. -/
theorem nashSutcliffeEfficiency_of_isKgMinimizer {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y = 2 * olsCorrZero X y - 1 := by
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance,
    sampleMSEVec_of_isKgMinimizer hX h1 hy_mean hy_var hθ]
  field_simp [hy_var.ne']
  ring

/-- Training-set Nash--Sutcliffe efficiency of `kgTrainPred X y` whenever
`sampleCrossCovVec X y ≠ 0`:
$\mathrm{NSE}(z_{\mathrm{KG}}, y) = 2\rho_{\mathrm{OLS}_{(0)}} - 1$. -/
theorem nashSutcliffeEfficiency_kgTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) :
    nashSutcliffeEfficiency (kgTrainPred X y) y = 2 * olsCorrZero X y - 1 := by
  have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance, sampleMSEVec_kgTrainPred hX h1 hs]
  field_simp [hy_var.ne']
  ring

/-- Training-set Kling--Gupta loss for every multiple-predictor Kling--Gupta minimizer:
$L_{\mathrm{KG}}(z_{\mathrm{KG}}, y) = (1 - \rho_{\mathrm{OLS}_{(0)}})^2$. -/
theorem klingGuptaLoss_of_isKgMinimizer {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    klingGuptaLoss (linearPred X θ.1 θ.2) y = (1 - olsCorrZero X y) ^ 2 := by
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  rw [klingGuptaLoss_eq_sum_sq, sampleMean_of_isKgMinimizer hX h1 hy_mean hy_var hθ,
    div_self hy_mean, sampleStdDev_of_isKgMinimizer hX h1 hy_mean hy_var hθ, div_self hσy.ne',
    empiricalCorrelation_of_isKgMinimizer hX h1 hy_mean hθ]
  ring

/-- Training-set Kling--Gupta loss of `kgTrainPred X y` expressed via `olsCorrZero`:
$L_{\mathrm{KG}}(z_{\mathrm{KG}}, y) = (1 - \rho_{\mathrm{OLS}_{(0)}})^2$. -/
theorem klingGuptaLoss_kgTrainPred_eq_olsCorrZero {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaLoss (kgTrainPred X y) y = (1 - olsCorrZero X y) ^ 2 := by
  rw [klingGuptaLoss_kgTrainPred hX h1 hy_mean hs, olsCorrZero_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

/-- Training-set Kling--Gupta efficiency for every multiple-predictor Kling--Gupta minimizer:
$\mathrm{KGE}(z_{\mathrm{KG}}, y) = \rho_{\mathrm{OLS}_{(0)}}$. -/
theorem klingGuptaEfficiency_of_isKgMinimizer {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    klingGuptaEfficiency (linearPred X θ.1 θ.2) y = olsCorrZero X y := by
  rw [klingGuptaEfficiency_def, klingGuptaLoss_of_isKgMinimizer hX h1 hy_mean hy_var hθ,
    Real.sqrt_sq (sub_nonneg.mpr (olsCorrZero_le_one X y))]
  ring

/-- Training-set Kling--Gupta efficiency of `kgTrainPred X y`:
$\mathrm{KGE}(z_{\mathrm{KG}}, y) = \rho_{\mathrm{OLS}_{(0)}}$. -/
theorem klingGuptaEfficiency_kgTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaEfficiency (kgTrainPred X y) y = olsCorrZero X y := by
  rw [klingGuptaEfficiency_def, klingGuptaLoss_kgTrainPred_eq_olsCorrZero hX h1 hy_mean hs,
    Real.sqrt_sq (sub_nonneg.mpr (olsCorrZero_le_one X y))]
  ring

end MultipleKGPerformance

/-! ### Single-Predictor Training-Set Performance -/

section SinglePredictorPerformance

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma linearPred_fin_one_eq_affine (x : ι → ℝ) (a : Fin 1 → ℝ) (b : ℝ) :
    linearPred (Matrix.of fun i (_ : Fin 1) ↦ x i) a b = fun i ↦ a 0 * x i + b := by
  ext i
  rw [linearPred_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, mul_comm]

private lemma sampleCrossCovVec_fin_one_ne_zero_of_corr_ne_zero {x y : ι → ℝ}
    (hρ : empiricalCorrelation x y ≠ 0) :
    sampleCrossCovVec (Matrix.of fun i (_ : Fin 1) ↦ x i) y ≠ 0 := by
  intro hs0
  have hcov : sampleCovariance x y = 0 := by
    have h0 := congrFun hs0 0
    rwa [sampleCrossCovVec_apply_eq_sampleCovariance] at h0
  apply hρ
  rw [empiricalCorrelation_def, hcov, zero_div]

private lemma isKgMinimizer_fin_one_of_affine {x y : ι → ℝ} {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    IsKgMinimizer (Matrix.of fun i (_ : Fin 1) ↦ x i) y (fun _ ↦ θ.1, θ.2) := by
  rw [isKgMinimizer_iff]
  refine ⟨fun h0 ↦ hθ (congrFun h0 0), fun θ' hθ' ↦ ?_⟩
  change klingGuptaLoss (linearPred (Matrix.of fun i (_ : Fin 1) ↦ x i) (fun _ ↦ θ.1) θ.2) y ≤
    klingGuptaLoss (linearPred (Matrix.of fun i (_ : Fin 1) ↦ x i) θ'.1 θ'.2) y
  rw [linearPred_fin_one_eq_affine, linearPred_fin_one_eq_affine]
  exact hmin (a := (θ'.1 0, θ'.2)) fun h0 ↦ hθ' (by ext j; fin_cases j; exact h0)

/-- Single-predictor OLS training-set MSE:
$\mathrm{MSE}(z_{\mathrm{OLS}}, y) = \sigma^2(y)(1 - \rho(x, y)^2)$ whenever
`0 < sampleVariance x`. -/
theorem sampleMSEVec_olsFitted {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    sampleMSEVec (olsFitted x y) y = sampleVariance y * (1 - empiricalCorrelation x y ^ 2) := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have h := sampleMSEVec_olsTrainPred hX h1 (y := y)
  rwa [olsTrainPred_fin_one, olsCorrZero_fin_one hx, sq_abs] at h

/-- Single-predictor OLS training-set Nash--Sutcliffe efficiency:
$\mathrm{NSE}(z_{\mathrm{OLS}}, y) = \rho(x, y)^2$ whenever `0 < sampleVariance x` and
`0 < sampleVariance y`. -/
theorem nashSutcliffeEfficiency_olsFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_var : 0 < sampleVariance y) :
    nashSutcliffeEfficiency (olsFitted x y) y = empiricalCorrelation x y ^ 2 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have h := nashSutcliffeEfficiency_olsTrainPred hX h1 hy_var
  rwa [olsTrainPred_fin_one, olsCorrZero_fin_one hx, sq_abs] at h

/-- Single-predictor OLS training-set Kling--Gupta loss:
$L_{\mathrm{KG}}(z_{\mathrm{OLS}}, y) = 2(1 - |\rho(x, y)|)^2$ whenever `0 < sampleVariance x`,
`sampleMean y ≠ 0`, and `empiricalCorrelation x y ≠ 0`. -/
theorem klingGuptaLoss_olsFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hρ : empiricalCorrelation x y ≠ 0) :
    klingGuptaLoss (olsFitted x y) y = 2 * (1 - |empiricalCorrelation x y|) ^ 2 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs := sampleCrossCovVec_fin_one_ne_zero_of_corr_ne_zero hρ
  have h := klingGuptaLoss_olsTrainPred hX h1 hy_mean hs
  rwa [olsTrainPred_fin_one, olsCorrZero_fin_one hx] at h

/-- Single-predictor OLS training-set Kling--Gupta efficiency:
$\mathrm{KGE}(z_{\mathrm{OLS}}, y) = \sqrt{2}\,|\rho(x, y)| + 1 - \sqrt{2}$ whenever
`0 < sampleVariance x`, `sampleMean y ≠ 0`, and `empiricalCorrelation x y ≠ 0`. -/
theorem klingGuptaEfficiency_olsFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hρ : empiricalCorrelation x y ≠ 0) :
    klingGuptaEfficiency (olsFitted x y) y = √2 * |empiricalCorrelation x y| + 1 - √2 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs := sampleCrossCovVec_fin_one_ne_zero_of_corr_ne_zero hρ
  have h := klingGuptaEfficiency_olsTrainPred hX h1 hy_mean hs
  rwa [olsTrainPred_fin_one, olsCorrZero_fin_one hx] at h

/-- Training-set MSE for any single-predictor Kling--Gupta minimizer (covering both
`empiricalCorrelation x y ≠ 0` and `empiricalCorrelation x y = 0`):
$\mathrm{MSE}(a x + b \mathbf{1}, y) = 2\sigma^2(y)(1 - |\rho(x, y)|)$. -/
theorem sampleMSEVec_of_isMinOn_kg_affine {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    sampleMSEVec (fun i ↦ θ.1 * x i + θ.2) y =
      2 * sampleVariance y * (1 - |empiricalCorrelation x y|) := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have h := sampleMSEVec_of_isKgMinimizer hX h1 hy_mean hy_var
    (isKgMinimizer_fin_one_of_affine hθ hmin)
  rwa [linearPred_fin_one_eq_affine, olsCorrZero_fin_one hx] at h

/-- Training-set MSE of `kgFitted x y` whenever `0 < sampleVariance x` and
`empiricalCorrelation x y ≠ 0`:
$\mathrm{MSE}(z_{\mathrm{KG}}, y) = 2\sigma^2(y)(1 - |\rho(x, y)|)$. -/
theorem sampleMSEVec_kgFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    sampleMSEVec (kgFitted x y) y = 2 * sampleVariance y * (1 - |empiricalCorrelation x y|) := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs := sampleCrossCovVec_fin_one_ne_zero_of_corr_ne_zero hρ
  have h := sampleMSEVec_kgTrainPred hX h1 hs
  rwa [kgTrainPred_fin_one hx hρ, olsCorrZero_fin_one hx] at h

/-- Training-set Nash--Sutcliffe efficiency for any single-predictor Kling--Gupta minimizer:
$\mathrm{NSE}(a x + b \mathbf{1}, y) = 2|\rho(x, y)| - 1$. -/
theorem nashSutcliffeEfficiency_of_isMinOn_kg_affine {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    nashSutcliffeEfficiency (fun i ↦ θ.1 * x i + θ.2) y = 2 * |empiricalCorrelation x y| - 1 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have h := nashSutcliffeEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var
    (isKgMinimizer_fin_one_of_affine hθ hmin)
  rwa [linearPred_fin_one_eq_affine, olsCorrZero_fin_one hx] at h

/-- Training-set Nash--Sutcliffe efficiency of `kgFitted x y` whenever `0 < sampleVariance x` and
`empiricalCorrelation x y ≠ 0`:
$\mathrm{NSE}(z_{\mathrm{KG}}, y) = 2|\rho(x, y)| - 1$. -/
theorem nashSutcliffeEfficiency_kgFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    nashSutcliffeEfficiency (kgFitted x y) y = 2 * |empiricalCorrelation x y| - 1 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs := sampleCrossCovVec_fin_one_ne_zero_of_corr_ne_zero hρ
  have h := nashSutcliffeEfficiency_kgTrainPred hX h1 hs
  rwa [kgTrainPred_fin_one hx hρ, olsCorrZero_fin_one hx] at h

/-- Training-set Kling--Gupta loss for any single-predictor Kling--Gupta minimizer:
$L_{\mathrm{KG}}(a x + b \mathbf{1}, y) = (1 - |\rho(x, y)|)^2$. -/
theorem klingGuptaLoss_of_isMinOn_kg_affine {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    klingGuptaLoss (fun i ↦ θ.1 * x i + θ.2) y = (1 - |empiricalCorrelation x y|) ^ 2 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have h := klingGuptaLoss_of_isKgMinimizer hX h1 hy_mean hy_var
    (isKgMinimizer_fin_one_of_affine hθ hmin)
  rwa [linearPred_fin_one_eq_affine, olsCorrZero_fin_one hx] at h

/-- Training-set Kling--Gupta loss of `kgFitted x y` whenever `0 < sampleVariance x`,
`sampleMean y ≠ 0`, and `empiricalCorrelation x y ≠ 0`:
$L_{\mathrm{KG}}(z_{\mathrm{KG}}, y) = (1 - |\rho(x, y)|)^2$. -/
theorem klingGuptaLoss_kgFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hρ : empiricalCorrelation x y ≠ 0) :
    klingGuptaLoss (kgFitted x y) y = (1 - |empiricalCorrelation x y|) ^ 2 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs := sampleCrossCovVec_fin_one_ne_zero_of_corr_ne_zero hρ
  have h := klingGuptaLoss_kgTrainPred_eq_olsCorrZero hX h1 hy_mean hs
  rwa [kgTrainPred_fin_one hx hρ, olsCorrZero_fin_one hx] at h

/-- Training-set Kling--Gupta efficiency for any single-predictor Kling--Gupta minimizer:
$\mathrm{KGE}(a x + b \mathbf{1}, y) = |\rho(x, y)|$. -/
theorem klingGuptaEfficiency_of_isMinOn_kg_affine {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    klingGuptaEfficiency (fun i ↦ θ.1 * x i + θ.2) y = |empiricalCorrelation x y| := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have h := klingGuptaEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var
    (isKgMinimizer_fin_one_of_affine hθ hmin)
  rwa [linearPred_fin_one_eq_affine, olsCorrZero_fin_one hx] at h

/-- Training-set Kling--Gupta efficiency of `kgFitted x y` whenever `0 < sampleVariance x`,
`sampleMean y ≠ 0`, and `empiricalCorrelation x y ≠ 0`:
$\mathrm{KGE}(z_{\mathrm{KG}}, y) = |\rho(x, y)|$. -/
theorem klingGuptaEfficiency_kgFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hρ : empiricalCorrelation x y ≠ 0) :
    klingGuptaEfficiency (kgFitted x y) y = |empiricalCorrelation x y| := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs := sampleCrossCovVec_fin_one_ne_zero_of_corr_ne_zero hρ
  have h := klingGuptaEfficiency_kgTrainPred hX h1 hy_mean hs
  rwa [kgTrainPred_fin_one hx hρ, olsCorrZero_fin_one hx] at h

end SinglePredictorPerformance

/-! ### Structural Trade-offs, Simultaneous Maximization Impossibility, and Metric Relations -/

section TradeoffsAndImpossibility

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Nonnegativity of training-set OLS Nash--Sutcliffe efficiency for every nonconstant
response. -/
theorem nashSutcliffeEfficiency_olsTrainPred_nonneg [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_var : 0 < sampleVariance y) :
    0 ≤ nashSutcliffeEfficiency (olsTrainPred X y) y := by
  rw [nashSutcliffeEfficiency_olsTrainPred hX h1 hy_var]
  exact sq_nonneg _

/-- Exact Nash--Sutcliffe efficiency gap between OLS and any Kling--Gupta minimizer:
$\mathrm{NSE}(z_{\mathrm{OLS}}, y) - \mathrm{NSE}(z_{\mathrm{KG}}, y) =
(1 - \rho_{\mathrm{OLS}_{(0)}})^2$. -/
theorem nashSutcliffeEfficiency_ols_sub_kg [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    nashSutcliffeEfficiency (olsTrainPred X y) y -
        nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y =
      (1 - olsCorrZero X y) ^ 2 := by
  rw [nashSutcliffeEfficiency_olsTrainPred hX h1 hy_var,
    nashSutcliffeEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var hθ]
  ring

/-- Every Kling--Gupta minimizer has training-set Nash--Sutcliffe efficiency no greater than
OLS. -/
theorem nashSutcliffeEfficiency_kg_le_ols [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y ≤
      nashSutcliffeEfficiency (olsTrainPred X y) y := by
  have hdiff := nashSutcliffeEfficiency_ols_sub_kg hX h1 hy_mean hy_var hθ
  linarith [sq_nonneg (1 - olsCorrZero X y)]

/-- Strict Nash--Sutcliffe efficiency dominance of OLS over any Kling--Gupta minimizer holds if
and only if `olsCorrZero X y < 1`. -/
theorem nashSutcliffeEfficiency_kg_lt_ols_iff [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y <
        nashSutcliffeEfficiency (olsTrainPred X y) y ↔
      olsCorrZero X y < 1 := by
  have hdiff := nashSutcliffeEfficiency_ols_sub_kg hX h1 hy_mean hy_var hθ
  have hle := olsCorrZero_le_one X y
  constructor <;> intro h <;> nlinarith

/-- Threshold for negative training-set Nash--Sutcliffe efficiency of any Kling--Gupta minimizer
(performing strictly worse than the constant sample-mean climatology benchmark):
$\mathrm{NSE}(z_{\mathrm{KG}}, y) < 0 \iff \rho_{\mathrm{OLS}_{(0)}} < 1/2$. -/
theorem nashSutcliffeEfficiency_kg_lt_zero_iff [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y < 0 ↔ olsCorrZero X y < 1 / 2 := by
  rw [nashSutcliffeEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var hθ]
  constructor <;> intro h <;> linarith

/-- Nonnegativity of training-set Kling--Gupta efficiency for every Kling--Gupta minimizer. -/
theorem klingGuptaEfficiency_of_isKgMinimizer_nonneg {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    0 ≤ klingGuptaEfficiency (linearPred X θ.1 θ.2) y := by
  classical
  rw [klingGuptaEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var hθ]
  exact olsCorrZero_nonneg hX h1 y

/-- Exact factor-of-two Kling--Gupta loss reduction from OLS to Kling--Gupta regression:
$L_{\mathrm{KG}}(z_{\mathrm{OLS}}, y) = 2 L_{\mathrm{KG}}(z_{\mathrm{KG}}, y)$ whenever
`sampleMean y ≠ 0` and `sampleCrossCovVec X y ≠ 0`. -/
theorem klingGuptaLoss_ols_eq_two_mul_kg [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaLoss (olsTrainPred X y) y = 2 * klingGuptaLoss (kgTrainPred X y) y := by
  rw [klingGuptaLoss_olsTrainPred hX h1 hy_mean hs,
    klingGuptaLoss_kgTrainPred_eq_olsCorrZero hX h1 hy_mean hs]

/-- Training-set Kling--Gupta efficiency of OLS is bounded above by that of Kling--Gupta
regression whenever `sampleMean y ≠ 0` and `sampleCrossCovVec X y ≠ 0`. -/
theorem klingGuptaEfficiency_ols_le_kg [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaEfficiency (olsTrainPred X y) y ≤ klingGuptaEfficiency (kgTrainPred X y) y := by
  rw [klingGuptaEfficiency_olsTrainPred hX h1 hy_mean hs,
    klingGuptaEfficiency_kgTrainPred hX h1 hy_mean hs]
  have h1lt : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hle := olsCorrZero_le_one X y
  nlinarith

/-- Strict Kling--Gupta efficiency dominance of Kling--Gupta regression over OLS holds if and only
if `olsCorrZero X y < 1`. -/
theorem klingGuptaEfficiency_ols_lt_kg_iff [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaEfficiency (olsTrainPred X y) y < klingGuptaEfficiency (kgTrainPred X y) y ↔
      olsCorrZero X y < 1 := by
  rw [klingGuptaEfficiency_olsTrainPred hX h1 hy_mean hs,
    klingGuptaEfficiency_kgTrainPred hX h1 hy_mean hs]
  have h1lt : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor <;> intro h <;> nlinarith

/-- Threshold for negative training-set Kling--Gupta efficiency of OLS:
$\mathrm{KGE}(z_{\mathrm{OLS}}, y) < 0 \iff \rho_{\mathrm{OLS}_{(0)}} < 1 - 1 / \sqrt{2}$. -/
theorem klingGuptaEfficiency_ols_lt_zero_iff [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaEfficiency (olsTrainPred X y) y < 0 ↔ olsCorrZero X y < 1 - 1 / √2 := by
  rw [klingGuptaEfficiency_olsTrainPred hX h1 hy_mean hs]
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : √2 * (1 - 1 / √2) = √2 - 1 := by
    rw [mul_sub, mul_one, mul_one_div_cancel hsqrt2.ne']
  rw [show √2 * olsCorrZero X y + 1 - √2 < 0 ↔ √2 * olsCorrZero X y < √2 * (1 - 1 / √2) by
    constructor <;> intro h <;> linarith, mul_lt_mul_iff_right₀ hsqrt2]

/-- Global optimality and uniqueness of OLS for training-set Nash--Sutcliffe efficiency: under
full column rank of `X`, `(fun _ ↦ 1) ∉ Set.range X.mulVec`, and `0 < sampleVariance y`, a
parameter pair `θ` maximizes `nashSutcliffeEfficiency (linearPred X θ'.1 θ'.2) y` over `Set.univ`
if and only if `θ = (olsSlopeVec X y, olsInterceptVal X y)`. -/
theorem isMaxOn_nashSutcliffeEfficiency_linearPred_iff_eq_ols [DecidableEq κ] {X : Matrix ι κ ℝ}
    {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hy_var : 0 < sampleVariance y)
    (θ : (κ → ℝ) × ℝ) :
    IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ nashSutcliffeEfficiency (linearPred X θ'.1 θ'.2) y)
      Set.univ θ ↔
      θ = (olsSlopeVec X y, olsInterceptVal X y) := by
  rw [isMaxOn_nashSutcliffeEfficiency_iff_isMinOn_sampleMSEVec
    (M := fun θ' : (κ → ℝ) × ℝ ↦ linearPred X θ'.1 θ'.2) hy_var]
  have hfun : (fun θ' : (κ → ℝ) × ℝ ↦ sampleMSEVec (linearPred X θ'.1 θ'.2) y) =
      fun θ' : (κ → ℝ) × ℝ ↦
        (∑ i : ι, (linearPred X θ'.1 θ'.2 i - y i) ^ 2) / (Fintype.card ι : ℝ) := by
    ext θ'
    exact sampleMSEVec_apply (linearPred X θ'.1 θ'.2) y
  rw [hfun]
  exact isMinOn_sum_sq_linearPred_iff_eq_ols hX h1 y θ

/-- Impossibility of simultaneously maximizing Nash--Sutcliffe efficiency and Kling--Gupta
efficiency in a multiple-predictor linear model whenever the training fit is imperfect
(`olsCorrZero X y < 1`). -/
theorem not_exists_simultaneous_max_nse_kge [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    (hlt : olsCorrZero X y < 1) :
    ¬ ∃ θ : (κ → ℝ) × ℝ,
      IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ nashSutcliffeEfficiency (linearPred X θ'.1 θ'.2) y)
        Set.univ θ ∧
      θ.1 ≠ 0 ∧
      IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaEfficiency (linearPred X θ'.1 θ'.2) y)
        {θ' | θ'.1 ≠ 0} θ := by
  rintro ⟨θ, hnse_max, hθ_ne, hkge_max⟩
  have hθ_ols : θ = (olsSlopeVec X y, olsInterceptVal X y) :=
    (isMaxOn_nashSutcliffeEfficiency_linearPred_iff_eq_ols hX h1 hy_var θ).mp hnse_max
  have hkg : IsKgMinimizer X y θ :=
    (isKgMinimizer_iff_isMaxOn_klingGuptaEfficiency X y θ).mpr ⟨hθ_ne, hkge_max⟩
  have hlt_nse := (nashSutcliffeEfficiency_kg_lt_ols_iff hX h1 hy_mean hy_var hkg).mpr hlt
  rw [hθ_ols, ← olsTrainPred_def] at hlt_nse
  exact lt_irrefl _ hlt_nse

/-- Parameter coincidence of OLS and Kling--Gupta regression at unit correlation
`olsCorrZero X y = 1`. -/
theorem ols_eq_kg_of_olsCorrZero_eq_one [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (heq1 : olsCorrZero X y = 1) :
    (olsSlopeVec X y, olsInterceptVal X y) = (kgSlopeVec X y, kgInterceptVal X y) := by
  have hs : sampleCrossCovVec X y ≠ 0 := by
    intro hs0
    rw [olsCorrZero_def, ite_eq_right_iff.mpr (fun h ↦ absurd hs0 h)] at heq1
    exact zero_ne_one heq1
  have hσ_ols : 0 < olsStdDev X y := (olsStdDev_pos_iff hX h1 y).mpr hs
  have hsd_eq : olsStdDev X y = sampleStdDev y := by
    rw [olsStdDev_eq_olsCorrZero_mul_sampleStdDev hX h1, heq1, one_mul]
  have hslope : olsSlopeVec X y = kgSlopeVec X y := by
    rw [kgSlopeVec_def, ← hsd_eq, div_self hσ_ols.ne', one_smul]
  have hint : olsInterceptVal X y = kgInterceptVal X y := by
    rw [olsInterceptVal_def, kgInterceptVal_def, kgInterceptFor_def, hslope]
  exact Prod.ext hslope hint

/-- Perfect-fit converse to simultaneous-maximization impossibility: when `olsCorrZero X y = 1`
and `sampleMean y ≠ 0`, OLS and Kling--Gupta regression coincide and simultaneously maximize both
`nashSutcliffeEfficiency` and `klingGuptaEfficiency` with value `1`. -/
theorem ols_eq_kg_and_simultaneous_max_of_olsCorrZero_eq_one [DecidableEq κ] {X : Matrix ι κ ℝ}
    {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hy_mean : sampleMean y ≠ 0)
    (heq1 : olsCorrZero X y = 1) :
    (olsSlopeVec X y, olsInterceptVal X y) = (kgSlopeVec X y, kgInterceptVal X y) ∧
      IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ nashSutcliffeEfficiency (linearPred X θ'.1 θ'.2) y)
        Set.univ (olsSlopeVec X y, olsInterceptVal X y) ∧
      olsSlopeVec X y ≠ 0 ∧
      IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaEfficiency (linearPred X θ'.1 θ'.2) y)
        {θ' | θ'.1 ≠ 0} (olsSlopeVec X y, olsInterceptVal X y) ∧
      nashSutcliffeEfficiency (olsTrainPred X y) y = 1 ∧
      klingGuptaEfficiency (olsTrainPred X y) y = 1 := by
  have hs : sampleCrossCovVec X y ≠ 0 := by
    intro hs0
    rw [olsCorrZero_def, ite_eq_right_iff.mpr (fun h ↦ absurd hs0 h)] at heq1
    exact zero_ne_one heq1
  have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs
  have hpair := ols_eq_kg_of_olsCorrZero_eq_one hX h1 heq1
  have hnse_max := (isMaxOn_nashSutcliffeEfficiency_linearPred_iff_eq_ols hX h1 hy_var _).mpr rfl
  have hkg : IsKgMinimizer X y (olsSlopeVec X y, olsInterceptVal X y) :=
    (isKgMinimizer_iff_eq_kg hX h1 hy_mean hs _).mpr hpair
  obtain ⟨hne, hkge_max⟩ := (isKgMinimizer_iff_isMaxOn_klingGuptaEfficiency X y _).mp hkg
  have hnse1 : nashSutcliffeEfficiency (olsTrainPred X y) y = 1 := by
    rw [nashSutcliffeEfficiency_olsTrainPred hX h1 hy_var, heq1, one_pow]
  have hkge1 : klingGuptaEfficiency (olsTrainPred X y) y = 1 := by
    rw [klingGuptaEfficiency_olsTrainPred hX h1 hy_mean hs, heq1]
    ring
  exact ⟨hpair, hnse_max, hne, hkge_max, hnse1, hkge1⟩

/-- Exact characterization of simultaneous Nash--Sutcliffe and Kling--Gupta maximization: a common
maximizer exists if and only if `olsCorrZero X y = 1`. -/
theorem exists_simultaneous_max_nse_kge_iff [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y) :
    (∃ θ : (κ → ℝ) × ℝ,
      IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ nashSutcliffeEfficiency (linearPred X θ'.1 θ'.2) y)
        Set.univ θ ∧
      θ.1 ≠ 0 ∧
      IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaEfficiency (linearPred X θ'.1 θ'.2) y)
        {θ' | θ'.1 ≠ 0} θ) ↔
      olsCorrZero X y = 1 := by
  constructor
  · intro hex
    by_contra hne1
    have hlt : olsCorrZero X y < 1 := lt_of_le_of_ne (olsCorrZero_le_one X y) hne1
    exact not_exists_simultaneous_max_nse_kge hX h1 hy_mean hy_var hlt hex
  · intro heq1
    obtain ⟨_, hnse_max, hne, hkge_max, _, _⟩ :=
      ols_eq_kg_and_simultaneous_max_of_olsCorrZero_eq_one hX h1 hy_mean heq1
    exact ⟨(olsSlopeVec X y, olsInterceptVal X y), hnse_max, hne, hkge_max⟩

/-- Exact linear training-set relation between Nash--Sutcliffe efficiency and Kling--Gupta
efficiency for every Kling--Gupta minimizer:
$\mathrm{NSE}(z_{\mathrm{KG}}, y) = 2\mathrm{KGE}(z_{\mathrm{KG}}, y) - 1$. -/
theorem nashSutcliffeEfficiency_eq_two_mul_klingGuptaEfficiency_sub_one_of_isKgMinimizer
    {X : Matrix ι κ ℝ} {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y =
      2 * klingGuptaEfficiency (linearPred X θ.1 θ.2) y - 1 := by
  classical
  rw [nashSutcliffeEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var hθ,
    klingGuptaEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var hθ]

/-- Specialization of the linear Nash--Sutcliffe--Kling--Gupta relation to `kgTrainPred X y`
whenever `sampleMean y ≠ 0` and `sampleCrossCovVec X y ≠ 0`. -/
theorem nashSutcliffeEfficiency_eq_two_mul_klingGuptaEfficiency_sub_one_kgTrainPred
    [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hy_mean : sampleMean y ≠ 0)
    (hs : sampleCrossCovVec X y ≠ 0) :
    nashSutcliffeEfficiency (kgTrainPred X y) y =
      2 * klingGuptaEfficiency (kgTrainPred X y) y - 1 := by
  rw [nashSutcliffeEfficiency_kgTrainPred hX h1 hs,
    klingGuptaEfficiency_kgTrainPred hX h1 hy_mean hs]

/-- Exact quadratic training-set relation between Nash--Sutcliffe efficiency and Kling--Gupta
efficiency for OLS predictions whenever `sampleMean y ≠ 0` and `sampleCrossCovVec X y ≠ 0`:
$\mathrm{NSE}(z_{\mathrm{OLS}}, y) = (\mathrm{KGE}(z_{\mathrm{OLS}}, y) - 1 + \sqrt{2})^2 / 2$. -/
theorem nashSutcliffeEfficiency_olsTrainPred_eq_klingGuptaEfficiency [DecidableEq κ]
    {X : Matrix ι κ ℝ} {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hy_mean : sampleMean y ≠ 0)
    (hs : sampleCrossCovVec X y ≠ 0) :
    nashSutcliffeEfficiency (olsTrainPred X y) y =
      (klingGuptaEfficiency (olsTrainPred X y) y - 1 + √2) ^ 2 / 2 := by
  have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs
  rw [nashSutcliffeEfficiency_olsTrainPred hX h1 hy_var,
    klingGuptaEfficiency_olsTrainPred hX h1 hy_mean hs]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    olsCorrZero X y ^ 2 = (√2) ^ 2 * olsCorrZero X y ^ 2 / 2 := by rw [hsq2]; ring
    _ = (√2 * olsCorrZero X y + 1 - √2 - 1 + √2) ^ 2 / 2 := by ring

end TradeoffsAndImpossibility

/-! ### Concrete `Fin 4 × Fin 2` Training-Performance Witnesses -/

section ConcreteWitnesses

/-- Concrete `Fin 4 × Fin 2` non-vacuity witness showing strict training-set separation between
OLS and Kling--Gupta regression (`NSE(z_KG) < NSE(z_OLS)`, `KGE(z_OLS) < KGE(z_KG)`), exact
factor-of-two loss reduction `L_KG(z_OLS) = 2 * L_KG(z_KG)`, and absence of any simultaneous
Nash--Sutcliffe and Kling--Gupta maximizer. -/
theorem trainingPerformance_fin_four_two_witness :
    let x₁ : Fin 4 → ℝ := ![0, 1, 0, 1]
    let x₂ : Fin 4 → ℝ := ![0, 0, 1, 1]
    let X : Matrix (Fin 4) (Fin 2) ℝ := designMatrixTwo x₁ x₂
    let y₁ : Fin 4 → ℝ := ![0, 1, 1, 4]
    sampleMean y₁ ≠ 0 ∧
      0 < sampleVariance y₁ ∧
      sampleCrossCovVec X y₁ ≠ 0 ∧
      0 < olsCorrZero X y₁ ∧
      olsCorrZero X y₁ < 1 ∧
      nashSutcliffeEfficiency (kgTrainPred X y₁) y₁ <
        nashSutcliffeEfficiency (olsTrainPred X y₁) y₁ ∧
      klingGuptaEfficiency (olsTrainPred X y₁) y₁ <
        klingGuptaEfficiency (kgTrainPred X y₁) y₁ ∧
      klingGuptaLoss (olsTrainPred X y₁) y₁ = 2 * klingGuptaLoss (kgTrainPred X y₁) y₁ ∧
      ¬ ∃ θ : (Fin 2 → ℝ) × ℝ,
        IsMaxOn (fun θ' : (Fin 2 → ℝ) × ℝ ↦ nashSutcliffeEfficiency (linearPred X θ'.1 θ'.2) y₁)
          Set.univ θ ∧
        θ.1 ≠ 0 ∧
        IsMaxOn (fun θ' : (Fin 2 → ℝ) × ℝ ↦ klingGuptaEfficiency (linearPred X θ'.1 θ'.2) y₁)
          {θ' | θ'.1 ≠ 0} θ := by
  intro x₁ x₂ X y₁
  obtain ⟨hX, h1, _, _, _, hs1, hcorr_pos, hstd_lt⟩ := ols_fin_four_two_witness
  have hy₁_mean_val : sampleMean y₁ = 3 / 2 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [y₁]
  have hy₁_mean : sampleMean y₁ ≠ 0 := by
    rw [hy₁_mean_val]
    norm_num
  have hy₁_var : 0 < sampleVariance y₁ := sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs1
  have hσy : 0 < sampleStdDev y₁ := (sampleStdDev_pos_iff_sampleVariance_pos y₁).mpr hy₁_var
  have hcorr_lt : olsCorrZero X y₁ < 1 := by
    rw [olsCorrZero_eq_div hX h1, div_lt_one hσy]
    exact hstd_lt
  have hkg_min : IsKgMinimizer X y₁ (kgSlopeVec X y₁, kgInterceptVal X y₁) :=
    (isKgMinimizer_iff_eq_kg hX h1 hy₁_mean hs1 _).mpr rfl
  have hnse_lt : nashSutcliffeEfficiency (kgTrainPred X y₁) y₁ <
      nashSutcliffeEfficiency (olsTrainPred X y₁) y₁ := by
    rw [kgTrainPred_def]
    exact (nashSutcliffeEfficiency_kg_lt_ols_iff hX h1 hy₁_mean hy₁_var hkg_min).mpr hcorr_lt
  have hkge_lt : klingGuptaEfficiency (olsTrainPred X y₁) y₁ <
      klingGuptaEfficiency (kgTrainPred X y₁) y₁ :=
    (klingGuptaEfficiency_ols_lt_kg_iff hX h1 hy₁_mean hs1).mpr hcorr_lt
  exact ⟨hy₁_mean, hy₁_var, hs1, hcorr_pos, hcorr_lt, hnse_lt, hkge_lt,
    klingGuptaLoss_ols_eq_two_mul_kg hX h1 hy₁_mean hs1,
    not_exists_simultaneous_max_nse_kge hX h1 hy₁_mean hy₁_var hcorr_lt⟩

/-- Concrete `Fin 4 × Fin 2` witness in the zero-cross-covariance regime (`s = 0`), where an
ellipsoid Kling--Gupta minimizer exists and attains `L_KG = 1`, `KGE = 0`, and strictly negative
`NSE = -1 < 0 = NSE(z_OLS)`. -/
theorem trainingPerformance_fin_four_two_zero_crossCov_witness :
    let x₁ : Fin 4 → ℝ := ![0, 1, 0, 1]
    let x₂ : Fin 4 → ℝ := ![0, 0, 1, 1]
    let X : Matrix (Fin 4) (Fin 2) ℝ := designMatrixTwo x₁ x₂
    let y : Fin 4 → ℝ := ![0, 2, 2, 0]
    ∃ θ : (Fin 2 → ℝ) × ℝ,
      IsKgMinimizer X y θ ∧
      nashSutcliffeEfficiency (olsTrainPred X y) y = 0 ∧
      nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y = -1 ∧
      nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y < 0 ∧
      klingGuptaLoss (linearPred X θ.1 θ.2) y = 1 ∧
      klingGuptaEfficiency (linearPred X θ.1 θ.2) y = 0 := by
  intro x₁ x₂ X y
  obtain ⟨hX, h1, hs0, hcorr0, _, _, _, _⟩ := ols_fin_four_two_witness
  have hy_mean_val : sampleMean y = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [y]
  have hy_mean : sampleMean y ≠ 0 := by
    rw [hy_mean_val]
    norm_num
  have hy_var : 0 < sampleVariance y :=
    (sampleVariance_pos_iff y).mpr ⟨0, 1, by norm_num [y]⟩
  obtain ⟨a, _, hell⟩ := exists_kg_ellipsoid_minimizer hX h1 hy_var
  let θ : (Fin 2 → ℝ) × ℝ := (a, kgInterceptFor X y a)
  have hθ : IsKgMinimizer X y θ :=
    (isKgMinimizer_iff_ellipsoid hX h1 hy_mean hy_var hs0 θ).mpr ⟨hell, rfl⟩
  have hnse_ols : nashSutcliffeEfficiency (olsTrainPred X y) y = 0 := by
    rw [nashSutcliffeEfficiency_olsTrainPred hX h1 hy_var, hcorr0]
    norm_num
  have hnse_kg : nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y = -1 := by
    rw [nashSutcliffeEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var hθ, hcorr0]
    norm_num
  have hnse_neg : nashSutcliffeEfficiency (linearPred X θ.1 θ.2) y < 0 := by
    rw [hnse_kg]
    norm_num
  have hlkg_kg : klingGuptaLoss (linearPred X θ.1 θ.2) y = 1 := by
    rw [klingGuptaLoss_of_isKgMinimizer hX h1 hy_mean hy_var hθ, hcorr0]
    norm_num
  have hkge_kg : klingGuptaEfficiency (linearPred X θ.1 θ.2) y = 0 := by
    rw [klingGuptaEfficiency_of_isKgMinimizer hX h1 hy_mean hy_var hθ, hcorr0]
  exact ⟨θ, hθ, hnse_ols, hnse_kg, hnse_neg, hlkg_kg, hkge_kg⟩

end ConcreteWitnesses

end Papers.arxiv_2606_09391
