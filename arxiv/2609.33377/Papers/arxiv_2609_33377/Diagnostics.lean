module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Lorenzon, Francesco Regazzoni,
   "Optimal Transport Dropout for Structured Predictive Uncertainty", arXiv:2609.33377 (v1),
   https://arxiv.org/abs/2609.33377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EnergyDistance.Basic
public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import PaperLib.Statistics.GoodnessOfFit.EnergyScore
public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Algebra.Order.Chebyshev

/-!
# Diagnostic Metrics and Monte Carlo Energy Score

Formalization of the diagnostic evaluation metrics in Appendix A (`\label{sec:appendix_metrics}`),
the Monte Carlo Energy Score estimator in Appendix C (`\label{sec:appendix_implementation}`),
and the limiting single-sample baseline $K_{\mathrm{ES}} = 1$ in Appendix F
(`\label{sec:appendix_timing}`) of Lorenzon and Regazzoni, *Optimal Transport Dropout for
Structured Predictive Uncertainty* (`arXiv:2609.33377v1`). All results are proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.33377».predictiveMean`, `predictiveMean_def`, `predictiveMean_const`:
  sample predictive mean $\bar{y}_i = \frac{1}{K}\sum_{k=1}^K \hat{y}_i^{(k)}$.
- `Papers.«arxiv-2609.33377».rmse`, `rmse_nonneg`, `rmse_eq_zero_iff`, `mae`, `mae_nonneg`,
  `mae_eq_zero_iff`, `mae_le_rmse`: Root Mean Squared Error, Mean Absolute Error, and the
  Cauchy–Schwarz inequality $\mathrm{MAE} \le \mathrm{RMSE}$.
- `Papers.«arxiv-2609.33377».mcEnergyScore`, `mcEnergyScore_of_two_le`, `mcEnergyScore_one`,
  `mcEnergyScore_nonneg`, `mcEnergyScore_le_ensembleEnergyScore`, `mcEnergyScore_unbiased`,
  `meanMcEnergyScore`, `meanMcEnergyScore_nonneg`, `meanMcEnergyScore_unbiased`: the U-statistic
  Monte Carlo Energy Score $\hat{S}_{\mathrm{ES}}^K$, its $K = 1$ reduction, nonnegativity,
  comparison against the V-statistic `Statistics.ensembleEnergyScore`, and unbiasedness for
  `ProbabilityTheory.energyScore`.
- `Papers.«arxiv-2609.33377».cdf_empiricalMeasure_fin`, `empiricalQuantile`,
  `empiricalQuantile_eq_sInf`, `empiricalQuantile_mono`: empirical CDF and quantile bridge via
  `Statistics.empiricalMeasure` and `MeasureTheory.Measure.quantile`.
- `Papers.«arxiv-2609.33377».predictiveInterval`, `predictiveInterval_fst_le_snd`,
  `predictiveInterval_mono`, `picp`, `picp_nonneg`, `picp_le_one`, `picp_mono`, `sharpness`,
  `sharpness_nonneg`, `sharpness_mono`, `mace`, `mace_nonneg`, `mace_eq_zero_iff`,
  `mace_sq_le_coverageCalibrationMse`: central empirical predictive intervals, PICP, Sharpness,
  and MACE calibration diagnostics.

## Source correspondence

* `main.tex` (`arXiv:2609.33377v1`):
  - Appendix A (`\label{sec:appendix_metrics}`, `lines 376–478`): `predictiveMean`, `rmse`,
    `mae`, `mae_le_rmse`, `meanMcEnergyScore`, `cdf_empiricalMeasure_fin`, `empiricalQuantile`,
    `predictiveInterval`, `picp`, `sharpness`, `mace`.
  - Appendix C (`\label{sec:appendix_implementation}`, `lines 897–924`): `mcEnergyScore`,
    `mcEnergyScore_of_two_le`, `mcEnergyScore_unbiased`, `mcEnergyScore_le_ensembleEnergyScore`.
  - Appendix F (`\label{sec:appendix_timing}`, `line 1677`): `mcEnergyScore_one`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_33377

/-! ### Predictive Mean, RMSE, and MAE -/

section PointMetrics

/-- The empirical predictive mean $\bar{y} = \frac{1}{K} \sum_{k=1}^K \hat{y}^{(k)}$ of `K`
predictive samples in a real vector space `E`. -/
noncomputable def predictiveMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℕ) (yhat : Fin K → E) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, yhat k

/-- Definitional expansion of `predictiveMean`. -/
theorem predictiveMean_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℕ) (yhat : Fin K → E) :
    predictiveMean K yhat = (K : ℝ)⁻¹ • ∑ k : Fin K, yhat k := by
  unfold predictiveMean
  rfl

/-- The predictive mean of a constant ensemble with `0 < K` samples equals that constant. -/
theorem predictiveMean_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : ℕ} (hK : 0 < K) (c : E) :
    predictiveMean K (fun _ ↦ c) = c := by
  rw [predictiveMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'),
    one_smul]

/-- Root Mean Squared Error
$\mathrm{RMSE} = \sqrt{\frac{1}{n} \sum_{i=1}^n \|y_i - \bar{y}_i\|^2}$
between observed targets `y` and predictive means `ybar`. -/
noncomputable def rmse {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (y ybar : Fin n → E) : ℝ :=
  √((∑ i : Fin n, ‖y i - ybar i‖ ^ 2) / (n : ℝ))

/-- Definitional expansion of `rmse`. -/
theorem rmse_def {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (y ybar : Fin n → E) :
    rmse n y ybar = √((∑ i : Fin n, ‖y i - ybar i‖ ^ 2) / (n : ℝ)) := by
  unfold rmse
  rfl

/-- Nonnegativity of `rmse`. -/
theorem rmse_nonneg {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (y ybar : Fin n → E) :
    0 ≤ rmse n y ybar := by
  rw [rmse_def]
  exact Real.sqrt_nonneg _

/-- On a nonempty test set (`0 < n`), `rmse` vanishes if and only if every predictive mean agrees
with its observed target. -/
theorem rmse_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (hn : 0 < n) (y ybar : Fin n → E) :
    rmse n y ybar = 0 ↔ ∀ i : Fin n, y i = ybar i := by
  have hnonneg : 0 ≤ (∑ i : Fin n, ‖y i - ybar i‖ ^ 2) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rmse_def, Real.sqrt_eq_zero hnonneg, div_eq_zero_iff, or_iff_left hn_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Mean Absolute Error $\mathrm{MAE} = \frac{1}{n} \sum_{i=1}^n \|y_i - \bar{y}_i\|$ between
observed targets `y` and predictive means `ybar`. -/
noncomputable def mae {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (y ybar : Fin n → E) : ℝ :=
  (∑ i : Fin n, ‖y i - ybar i‖) / (n : ℝ)

/-- Definitional expansion of `mae`. -/
theorem mae_def {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (y ybar : Fin n → E) :
    mae n y ybar = (∑ i : Fin n, ‖y i - ybar i‖) / (n : ℝ) := by
  unfold mae
  rfl

/-- Nonnegativity of `mae`. -/
theorem mae_nonneg {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (y ybar : Fin n → E) :
    0 ≤ mae n y ybar := by
  rw [mae_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty test set (`0 < n`), `mae` vanishes if and only if every predictive mean agrees
with its observed target. -/
theorem mae_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (hn : 0 < n) (y ybar : Fin n → E) :
    mae n y ybar = 0 ↔ ∀ i : Fin n, y i = ybar i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mae_def, div_eq_zero_iff, or_iff_left hn_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg _)]
  simp [sub_eq_zero]

/-- Cauchy–Schwarz inequality relating MAE and RMSE: `mae n y ybar ≤ rmse n y ybar`. -/
theorem mae_le_rmse {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (y ybar : Fin n → E) :
    mae n y ybar ≤ rmse n y ybar := by
  rw [mae_def, rmse_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine Real.le_sqrt_of_sq_le ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcs :
        (∑ i : Fin n, ‖y i - ybar i‖) ^ 2 ≤
          ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i : Fin n, ‖y i - ybar i‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    rw [div_pow]
    calc
      (∑ i : Fin n, ‖y i - ybar i‖) ^ 2 / (n : ℝ) ^ 2
          ≤ ((n : ℝ) * ∑ i : Fin n, ‖y i - ybar i‖ ^ 2) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (∑ i : Fin n, ‖y i - ybar i‖ ^ 2) / (n : ℝ) := by
        field_simp [hn_pos.ne']

end PointMetrics

/-! ### Monte Carlo Energy Score -/

section MonteCarloEnergyScore

/-- The empirical U-statistic Monte Carlo Energy Score for `K` predictive samples `yhat` and an
observation `y`, given by $\frac{1}{K}\sum_{k=1}^K \|\hat{y}^{(k)} - y\|
- \frac{1}{2K(K-1)} \sum_{k \neq j} \|\hat{y}^{(k)} - \hat{y}^{(j)}\|$ for $K \ge 2$ and reducing
to $\sum_{k=1}^K \|\hat{y}^{(k)} - y\|$ for $K \le 1$ (no pairwise dispersion term). -/
noncomputable def mcEnergyScore {E : Type*} [NormedAddCommGroup E]
    (K : ℕ) (yhat : Fin K → E) (y : E) : ℝ :=
  if K ≤ 1 then ∑ k : Fin K, ‖yhat k - y‖
  else
    (∑ k : Fin K, ‖yhat k - y‖) / (K : ℝ) -
      (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖) /
        (2 * (K : ℝ) * ((K : ℝ) - 1))

/-- Definitional expansion of `mcEnergyScore`. -/
theorem mcEnergyScore_def {E : Type*} [NormedAddCommGroup E]
    (K : ℕ) (yhat : Fin K → E) (y : E) :
    mcEnergyScore K yhat y =
      if K ≤ 1 then ∑ k : Fin K, ‖yhat k - y‖
      else
        (∑ k : Fin K, ‖yhat k - y‖) / (K : ℝ) -
          (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖) /
            (2 * (K : ℝ) * ((K : ℝ) - 1)) := by
  unfold mcEnergyScore
  rfl

/-- Explicit U-statistic formula for `mcEnergyScore` whenever `2 ≤ K`. -/
theorem mcEnergyScore_of_two_le {E : Type*} [NormedAddCommGroup E]
    {K : ℕ} (hK : 2 ≤ K) (yhat : Fin K → E) (y : E) :
    mcEnergyScore K yhat y =
      (∑ k : Fin K, ‖yhat k - y‖) / (K : ℝ) -
        (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖) /
          (2 * (K : ℝ) * ((K : ℝ) - 1)) := by
  rw [mcEnergyScore_def]
  split_ifs with h
  · omega
  · rfl

/-- Limiting single-sample baseline ($K = 1$): the pairwise dispersion term vanishes and the Monte
Carlo Energy Score reduces to the sample-to-observation norm discrepancy `‖yhat 0 - y‖`. -/
theorem mcEnergyScore_one {E : Type*} [NormedAddCommGroup E]
    (yhat : Fin 1 → E) (y : E) :
    mcEnergyScore 1 yhat y = ‖yhat 0 - y‖ := by
  rw [mcEnergyScore_def]
  split_ifs with h
  · simp
  · omega

private theorem sum_erase_norm_sub_eq_sum_univ {E : Type*} [NormedAddCommGroup E]
    (K : ℕ) (yhat : Fin K → E) :
    (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖) =
      ∑ k : Fin K, ∑ j : Fin K, ‖yhat k - yhat j‖ := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (Fin K)))
    (f := fun j ↦ ‖yhat k - yhat j‖) (Finset.mem_univ k), sub_self, norm_zero, zero_add]

/-- Nonnegativity of the Monte Carlo Energy Score for `2 ≤ K` samples, proved via the triangle
inequality. -/
theorem mcEnergyScore_nonneg {E : Type*} [NormedAddCommGroup E]
    {K : ℕ} (hK : 2 ≤ K) (yhat : Fin K → E) (y : E) :
    0 ≤ mcEnergyScore K yhat y := by
  rw [mcEnergyScore_of_two_le hK, sub_nonneg]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 0 < K by omega)
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hden_pos : (0 : ℝ) < 2 * (K : ℝ) * ((K : ℝ) - 1) := by positivity
  have htri :
      (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖) ≤
        ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, (‖yhat k - y‖ + ‖yhat j - y‖) := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsub : yhat k - yhat j = (yhat k - y) - (yhat j - y) := by abel
    rw [hsub]
    exact norm_sub_le (yhat k - y) (yhat j - y)
  have hsum1 :
      (∑ k : Fin K, ∑ _j ∈ Finset.univ.erase k, ‖yhat k - y‖) =
        ((K : ℝ) - 1) * ∑ k : Fin K, ‖yhat k - y‖ := by
    have hcard : ∀ k : Fin K, ((Finset.univ.erase k).card : ℝ) = (K : ℝ) - 1 := fun k ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    calc
      (∑ k : Fin K, ∑ _j ∈ Finset.univ.erase k, ‖yhat k - y‖)
          = ∑ k : Fin K, ((K : ℝ) - 1) * ‖yhat k - y‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcard k]
      _ = ((K : ℝ) - 1) * ∑ k : Fin K, ‖yhat k - y‖ := (Finset.mul_sum _ _ _).symm
  have hsum2 :
      (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat j - y‖) =
        ((K : ℝ) - 1) * ∑ k : Fin K, ‖yhat k - y‖ := by
    calc
      (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat j - y‖)
          = ∑ k : Fin K, ((∑ j : Fin K, ‖yhat j - y‖) - ‖yhat k - y‖) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_erase_eq_sub (Finset.mem_univ k)
      _ = (K : ℝ) * (∑ j : Fin K, ‖yhat j - y‖) - ∑ k : Fin K, ‖yhat k - y‖ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ = ((K : ℝ) - 1) * ∑ k : Fin K, ‖yhat k - y‖ := by ring
  have hbound :
      (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖) ≤
        2 * ((K : ℝ) - 1) * ∑ k : Fin K, ‖yhat k - y‖ := by
    calc
      (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖)
          ≤ ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, (‖yhat k - y‖ + ‖yhat j - y‖) := htri
      _ = (∑ k : Fin K, ∑ _j ∈ Finset.univ.erase k, ‖yhat k - y‖) +
            (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat j - y‖) := by
        simp_rw [Finset.sum_add_distrib]
      _ = 2 * ((K : ℝ) - 1) * ∑ k : Fin K, ‖yhat k - y‖ := by
        rw [hsum1, hsum2]; ring
  calc
    (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖yhat k - yhat j‖) /
        (2 * (K : ℝ) * ((K : ℝ) - 1))
        ≤ (2 * ((K : ℝ) - 1) * ∑ k : Fin K, ‖yhat k - y‖) /
            (2 * (K : ℝ) * ((K : ℝ) - 1)) :=
      div_le_div_of_nonneg_right hbound hden_pos.le
    _ = (∑ k : Fin K, ‖yhat k - y‖) / (K : ℝ) := by
      field_simp [hK_pos.ne', hK1_pos.ne']

/-- The U-statistic Monte Carlo Energy Score is bounded above by the V-statistic ensemble Energy
Score `Statistics.ensembleEnergyScore` for `2 ≤ K` samples. -/
theorem mcEnergyScore_le_ensembleEnergyScore {E : Type*} [NormedAddCommGroup E]
    {K : ℕ} (hK : 2 ≤ K) (yhat : Fin K → E) (y : E) :
    mcEnergyScore K yhat y ≤ Statistics.ensembleEnergyScore Finset.univ yhat y := by
  rw [mcEnergyScore_of_two_le hK, Statistics.ensembleEnergyScore_def, Finset.card_univ,
    Fintype.card_fin, sum_erase_norm_sub_eq_sum_univ]
  have hfirst : (∑ k : Fin K, ‖yhat k - y‖) = ∑ k : Fin K, ‖y - yhat k‖ :=
    Finset.sum_congr rfl fun k _ ↦ norm_sub_rev (yhat k) y
  rw [hfirst]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 0 < K by omega)
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hden_pos : (0 : ℝ) < 2 * (K : ℝ) * ((K : ℝ) - 1) := by positivity
  have hden_le : 2 * (K : ℝ) * ((K : ℝ) - 1) ≤ 2 * (K : ℝ) ^ 2 := by nlinarith
  have hsum_nonneg : 0 ≤ ∑ k : Fin K, ∑ j : Fin K, ‖yhat k - yhat j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact sub_le_sub_left (div_le_div_of_nonneg_left hsum_nonneg hden_pos hden_le) _

private theorem integrable_norm_sub_comp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E}
    {X : Ω → E} (hX : AEMeasurable X P) (hDist : P.map X = μ) (hInt : Integrable id μ) (y : E) :
    Integrable (fun ω ↦ ‖X ω - y‖) P := by
  have : IsProbabilityMeasure μ := hDist ▸ (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hint_map : Integrable (fun x : E ↦ ‖x - y‖) (P.map X) := by
    rw [hDist]
    exact ProbabilityTheory.integrable_norm_sub_left hInt y
  have hmeas_g : AEStronglyMeasurable (fun x : E ↦ ‖x - y‖) (P.map X) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  exact (integrable_map_measure hmeas_g hX).mp hint_map

private theorem integrable_norm_sub_pair_comp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E}
    {X₁ X₂ : Ω → E} (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hInd : IndepFun X₁ X₂ P) (hDist₁ : P.map X₁ = μ) (hDist₂ : P.map X₂ = μ)
    (hInt : Integrable id μ) :
    Integrable (fun ω ↦ ‖X₁ ω - X₂ ω‖) P := by
  have : IsProbabilityMeasure μ := hDist₁ ▸ (Measure.isProbabilityMeasure_map_iff hX₁).mpr ‹_›
  have hprod_map : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX₁ hX₂).mp hInd, hDist₁, hDist₂]
  have hint_map : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) (P.map (fun ω ↦ (X₁ ω, X₂ ω))) := by
    rw [hprod_map]
    exact ProbabilityTheory.integrable_norm_sub_prod hInt hInt
  have hmeas_g : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖)
      (P.map (fun ω ↦ (X₁ ω, X₂ ω))) :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  exact (integrable_map_measure hmeas_g (hX₁.prodMk hX₂)).mp hint_map

private theorem integrable_mcEnergyScore {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E}
    {K : ℕ} (Y : Fin K → Ω → E) (hInd : iIndepFun Y P)
    (hMeas : ∀ k, AEMeasurable (Y k) P) (hDist : ∀ k, P.map (Y k) = μ)
    (hInt : Integrable id μ) (y : E) :
    Integrable (fun ω ↦ mcEnergyScore K (fun k ↦ Y k ω) y) P := by
  by_cases hK : K ≤ 1
  · simp_rw [mcEnergyScore_def]
    have heq : (fun ω ↦ if K ≤ 1 then ∑ k : Fin K, ‖Y k ω - y‖ else
        (∑ k : Fin K, ‖Y k ω - y‖) / (K : ℝ) -
          (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖Y k ω - Y j ω‖) /
            (2 * (K : ℝ) * ((K : ℝ) - 1))) =
        fun ω ↦ ∑ k : Fin K, ‖Y k ω - y‖ := by
      ext ω
      split_ifs
      rfl
    rw [heq]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      integrable_norm_sub_comp (hMeas k) (hDist k) hInt y
  · have hK2 : 2 ≤ K := by omega
    simp_rw [mcEnergyScore_of_two_le hK2]
    have h1 : Integrable (fun ω ↦ (∑ k : Fin K, ‖Y k ω - y‖) / (K : ℝ)) P := by
      refine Integrable.div_const ?_ _
      exact integrable_finsetSum Finset.univ fun k _ ↦
        integrable_norm_sub_comp (hMeas k) (hDist k) hInt y
    have h2 : Integrable (fun ω ↦
        (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖Y k ω - Y j ω‖) /
          (2 * (K : ℝ) * ((K : ℝ) - 1))) P := by
      refine Integrable.div_const ?_ _
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      refine integrable_finsetSum (Finset.univ.erase k) fun j hj ↦ ?_
      have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact integrable_norm_sub_pair_comp (hMeas k) (hMeas j) (hInd.indepFun hne)
        (hDist k) (hDist j) hInt
    exact h1.sub h2

/-- Unbiasedness of the Monte Carlo Energy Score: for `2 ≤ K` i.i.d. predictive samples drawn from
a finite-first-moment law `μ`, the expectation of `mcEnergyScore` equals the population Energy
Score `ProbabilityTheory.energyScore μ y`. -/
theorem mcEnergyScore_unbiased {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E}
    {K : ℕ} (hK : 2 ≤ K) (Y : Fin K → Ω → E) (hInd : iIndepFun Y P)
    (hMeas : ∀ k, AEMeasurable (Y k) P) (hDist : ∀ k, P.map (Y k) = μ)
    (hInt : Integrable id μ) (y : E) :
    (∫ ω, mcEnergyScore K (fun k ↦ Y k ω) y ∂P) = ProbabilityTheory.energyScore μ y := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 0 < K by omega)
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have h1_int : ∀ k : Fin K, Integrable (fun ω ↦ ‖Y k ω - y‖) P := fun k ↦
    integrable_norm_sub_comp (hMeas k) (hDist k) hInt y
  have h2_int : ∀ k : Fin K, ∀ j ∈ Finset.univ.erase k,
      Integrable (fun ω ↦ ‖Y k ω - Y j ω‖) P := fun k j hj ↦
    integrable_norm_sub_pair_comp (hMeas k) (hMeas j)
      (hInd.indepFun (Finset.ne_of_mem_erase hj).symm) (hDist k) (hDist j) hInt
  have hterm1_int : Integrable (fun ω ↦ (∑ k : Fin K, ‖Y k ω - y‖) / (K : ℝ)) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ h1_int k).div_const _
  have hterm2_int : Integrable (fun ω ↦
      (∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, ‖Y k ω - Y j ω‖) /
        (2 * (K : ℝ) * ((K : ℝ) - 1))) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum (Finset.univ.erase k) fun j hj ↦ h2_int k j hj).div_const _
  have hE1 : ∀ k : Fin K, (∫ ω, ‖Y k ω - y‖ ∂P) = ∫ x, ‖x - y‖ ∂μ := fun k ↦ by
    have hmeas_g : AEStronglyMeasurable (fun x : E ↦ ‖x - y‖) (P.map (Y k)) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    rw [← hDist k, integral_map (hMeas k) hmeas_g]
  have hE2 : ∀ k : Fin K, ∀ j ∈ Finset.univ.erase k,
      (∫ ω, ‖Y k ω - Y j ω‖ ∂P) = ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) := fun k j hj ↦ by
    have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hprod_map : P.map (fun ω ↦ (Y k ω, Y j ω)) = μ.prod μ := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hMeas k) (hMeas j)).mp (hInd.indepFun hne),
        hDist k, hDist j]
    have hmeas_g : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖)
        (P.map (fun ω ↦ (Y k ω, Y j ω))) :=
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    rw [← hprod_map, integral_map ((hMeas k).prodMk (hMeas j)) hmeas_g]
  simp_rw [mcEnergyScore_of_two_le hK]
  rw [integral_sub hterm1_int hterm2_int, integral_div, integral_div,
    integral_finsetSum Finset.univ (fun k _ ↦ h1_int k),
    integral_finsetSum Finset.univ (fun k _ ↦
      integrable_finsetSum (Finset.univ.erase k) fun j hj ↦ h2_int k j hj)]
  have hsum1 : (∑ k : Fin K, ∫ ω, ‖Y k ω - y‖ ∂P) = (K : ℝ) * ∫ x, ‖x - y‖ ∂μ := by
    calc
      (∑ k : Fin K, ∫ ω, ‖Y k ω - y‖ ∂P) = ∑ _k : Fin K, ∫ x, ‖x - y‖ ∂μ :=
        Finset.sum_congr rfl fun k _ ↦ hE1 k
      _ = (K : ℝ) * ∫ x, ‖x - y‖ ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 :
      (∑ k : Fin K, ∫ ω, ∑ j ∈ Finset.univ.erase k, ‖Y k ω - Y j ω‖ ∂P) =
        (K : ℝ) * ((K : ℝ) - 1) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) := by
    have hinner : ∀ k : Fin K,
        (∫ ω, ∑ j ∈ Finset.univ.erase k, ‖Y k ω - Y j ω‖ ∂P) =
          ((K : ℝ) - 1) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) := fun k ↦ by
      rw [integral_finsetSum (Finset.univ.erase k) (fun j hj ↦ h2_int k j hj)]
      calc
        (∑ j ∈ Finset.univ.erase k, ∫ ω, ‖Y k ω - Y j ω‖ ∂P)
            = ∑ _j ∈ Finset.univ.erase k, ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) :=
          Finset.sum_congr rfl fun j hj ↦ hE2 k j hj
        _ = ((Finset.univ.erase k).card : ℝ) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K : ℝ) - 1) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    calc
      (∑ k : Fin K, ∫ ω, ∑ j ∈ Finset.univ.erase k, ‖Y k ω - Y j ω‖ ∂P)
          = ∑ _k : Fin K, ((K : ℝ) - 1) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) :=
        Finset.sum_congr rfl fun k _ ↦ hinner k
      _ = (K : ℝ) * ((K : ℝ) - 1) * ∫ p : E × E, ‖p.1 - p.2‖ ∂(μ.prod μ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [hsum1, hsum2, ProbabilityTheory.energyScore_def]
  field_simp [hK_pos.ne', hK1_pos.ne']

/-- Aggregated empirical Energy Score
$S_{\mathrm{ES}} = \frac{1}{n} \sum_{i=1}^n S_{\mathrm{ES}_i}$ averaged across `n` test points. -/
noncomputable def meanMcEnergyScore {E : Type*} [NormedAddCommGroup E]
    (n K : ℕ) (yhat : Fin n → Fin K → E) (y : Fin n → E) : ℝ :=
  (∑ i : Fin n, mcEnergyScore K (yhat i) (y i)) / (n : ℝ)

/-- Definitional expansion of `meanMcEnergyScore`. -/
theorem meanMcEnergyScore_def {E : Type*} [NormedAddCommGroup E]
    (n K : ℕ) (yhat : Fin n → Fin K → E) (y : Fin n → E) :
    meanMcEnergyScore n K yhat y =
      (∑ i : Fin n, mcEnergyScore K (yhat i) (y i)) / (n : ℝ) := by
  unfold meanMcEnergyScore
  rfl

/-- Nonnegativity of `meanMcEnergyScore` for `2 ≤ K` samples per test point. -/
theorem meanMcEnergyScore_nonneg {E : Type*} [NormedAddCommGroup E]
    {n K : ℕ} (hK : 2 ≤ K) (yhat : Fin n → Fin K → E) (y : Fin n → E) :
    0 ≤ meanMcEnergyScore n K yhat y := by
  rw [meanMcEnergyScore_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mcEnergyScore_nonneg hK (yhat i) (y i))
    (Nat.cast_nonneg _)

/-- Unbiasedness of the test-set aggregated Monte Carlo Energy Score: if at each test point `i`
the `K ≥ 2` samples are i.i.d. with finite-first-moment law `μ i`, then the expectation of
`meanMcEnergyScore` equals the test-set average of the population Energy Scores. -/
theorem meanMcEnergyScore_unbiased {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {n K : ℕ} (hK : 2 ≤ K)
    (μ : Fin n → Measure E) (Y : Fin n → Fin K → Ω → E)
    (hInd : ∀ i, iIndepFun (Y i) P)
    (hMeas : ∀ i k, AEMeasurable (Y i k) P)
    (hDist : ∀ i k, P.map (Y i k) = μ i)
    (hInt : ∀ i, Integrable id (μ i)) (y : Fin n → E) :
    (∫ ω, meanMcEnergyScore n K (fun i k ↦ Y i k ω) y ∂P) =
      (∑ i : Fin n, ProbabilityTheory.energyScore (μ i) (y i)) / (n : ℝ) := by
  simp_rw [meanMcEnergyScore_def]
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦
    integrable_mcEnergyScore (Y i) (hInd i) (hMeas i) (hDist i) (hInt i) (y i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    mcEnergyScore_unbiased hK (Y i) (hInd i) (hMeas i) (hDist i) (hInt i) (y i)

end MonteCarloEnergyScore

/-! ### Empirical Quantiles, Predictive Intervals, PICP, Sharpness, and MACE -/

section CalibrationMetrics

/-- Bridge identifying the CDF of the empirical measure on `Fin K` with `Statistics.empiricalCdf`
for any `0 < K`. -/
theorem cdf_empiricalMeasure_fin {K : ℕ} (hK : 0 < K) (yhat : Fin K → ℝ) (z : ℝ) :
    ProbabilityTheory.cdf (Statistics.empiricalMeasure Finset.univ yhat) z =
      Statistics.empiricalCdf Finset.univ yhat z := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
  exact Statistics.cdf_empiricalMeasure hne yhat z

/-- The empirical `τ`-quantile $q(\tau) = \inf \{z \in \mathbb{R} : \hat{F}(z) \ge \tau\}$ of `K`
real-valued predictive samples `yhat`, expressed via `MeasureTheory.Measure.quantile` of the
canonical empirical measure `Statistics.empiricalMeasure Finset.univ yhat`. -/
noncomputable def empiricalQuantile (K : ℕ) (yhat : Fin K → ℝ) (τ : ℝ) : ℝ :=
  (Statistics.empiricalMeasure Finset.univ yhat).quantile τ

/-- Definitional expansion of `empiricalQuantile`. -/
theorem empiricalQuantile_def (K : ℕ) (yhat : Fin K → ℝ) (τ : ℝ) :
    empiricalQuantile K yhat τ = (Statistics.empiricalMeasure Finset.univ yhat).quantile τ := by
  unfold empiricalQuantile
  rfl

/-- Explicit `sInf` characterization of `empiricalQuantile` matching
$q_i(\tau) = \inf \{z \in \mathbb{R} : \hat{F}_i(z) \ge \tau\}$ for `0 < K`. -/
theorem empiricalQuantile_eq_sInf {K : ℕ} (hK : 0 < K) (yhat : Fin K → ℝ) (τ : ℝ) :
    empiricalQuantile K yhat τ =
      sInf {z : ℝ | τ ≤ Statistics.empiricalCdf Finset.univ yhat z} := by
  rw [empiricalQuantile_def, Measure.quantile_def]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, cdf_empiricalMeasure_fin hK]

/-- Monotonicity of `empiricalQuantile` on the open unit interval `(0, 1)`. -/
theorem empiricalQuantile_mono (K : ℕ) (yhat : Fin K → ℝ) :
    MonotoneOn (empiricalQuantile K yhat) (Set.Ioo (0 : ℝ) 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  rw [empiricalQuantile_def, empiricalQuantile_def]
  exact Measure.monotoneOn_quantile (Statistics.empiricalMeasure Finset.univ yhat) hτ₁ hτ₂ hle

/-- The central empirical predictive interval
$I^{(\alpha)} = [q((1-\alpha)/2), q((1+\alpha)/2)]$ at nominal coverage level `α`. -/
noncomputable def predictiveInterval (K : ℕ) (yhat : Fin K → ℝ) (α : ℝ) : ℝ × ℝ :=
  (empiricalQuantile K yhat ((1 - α) / 2), empiricalQuantile K yhat ((1 + α) / 2))

/-- Definitional expansion of `predictiveInterval`. -/
theorem predictiveInterval_def (K : ℕ) (yhat : Fin K → ℝ) (α : ℝ) :
    predictiveInterval K yhat α =
      (empiricalQuantile K yhat ((1 - α) / 2), empiricalQuantile K yhat ((1 + α) / 2)) := by
  unfold predictiveInterval
  rfl

/-- For any nominal coverage level `α ∈ (0, 1)`, the lower endpoint of `predictiveInterval` is at
most the upper endpoint. -/
theorem predictiveInterval_fst_le_snd (K : ℕ) (yhat : Fin K → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (predictiveInterval K yhat α).1 ≤ (predictiveInterval K yhat α).2 := by
  rw [predictiveInterval_def]
  have hlo : (1 - α) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hhi : (1 + α) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  exact empiricalQuantile_mono K yhat hlo hhi (by linarith [hα.1])

/-- Monotonicity (nesting) of central empirical predictive intervals with respect to nominal
coverage level `α ∈ (0, 1)`: increasing `α` lowers the left endpoint and raises the right
endpoint. -/
theorem predictiveInterval_mono (K : ℕ) (yhat : Fin K → ℝ)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) :
    (predictiveInterval K yhat α₂).1 ≤ (predictiveInterval K yhat α₁).1 ∧
      (predictiveInterval K yhat α₁).2 ≤ (predictiveInterval K yhat α₂).2 := by
  rw [predictiveInterval_def, predictiveInterval_def]
  have hlo₁ : (1 - α₁) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα₁.2], by linarith [hα₁.1]⟩
  have hlo₂ : (1 - α₂) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα₂.2], by linarith [hα₂.1]⟩
  have hhi₁ : (1 + α₁) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩
  have hhi₂ : (1 + α₂) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα₂.1], by linarith [hα₂.2]⟩
  exact ⟨empiricalQuantile_mono K yhat hlo₂ hlo₁ (by linarith),
    empiricalQuantile_mono K yhat hhi₁ hhi₂ (by linarith)⟩

/-- Predictive Interval Coverage Probability
$\mathrm{PICP}(\alpha) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}\{y_i \in I_i^{(\alpha)}\}$,
expressed via `Statistics.intervalCoverage`. -/
noncomputable def picp (n K : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ) (α : ℝ) : ℝ :=
  Statistics.intervalCoverage Finset.univ
    (fun i ↦ (predictiveInterval K (yhat i) α).1)
    (fun i ↦ (predictiveInterval K (yhat i) α).2) y

/-- Definitional expansion of `picp`. -/
theorem picp_def (n K : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ) (α : ℝ) :
    picp n K yhat y α =
      Statistics.intervalCoverage Finset.univ
        (fun i ↦ (predictiveInterval K (yhat i) α).1)
        (fun i ↦ (predictiveInterval K (yhat i) α).2) y := by
  unfold picp
  rfl

/-- Nonnegativity of `picp`. -/
theorem picp_nonneg (n K : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ) (α : ℝ) :
    0 ≤ picp n K yhat y α := by
  rw [picp_def]
  exact Statistics.intervalCoverage_nonneg _ _ _ _

/-- Unit upper bound `picp n K yhat y α ≤ 1`. -/
theorem picp_le_one (n K : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ) (α : ℝ) :
    picp n K yhat y α ≤ 1 := by
  rw [picp_def]
  exact Statistics.intervalCoverage_le_one _ _ _ _

/-- Monotonicity of `picp` in the nominal coverage level `α ∈ (0, 1)`. -/
theorem picp_mono (n K : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) :
    picp n K yhat y α₁ ≤ picp n K yhat y α₂ := by
  rw [picp_def, picp_def]
  exact Statistics.intervalCoverage_mono
    (fun i _ ↦ (predictiveInterval_mono K (yhat i) hα₁ hα₂ hle).1)
    (fun i _ ↦ (predictiveInterval_mono K (yhat i) hα₁ hα₂ hle).2) y

/-- Predictive interval sharpness
$\mathrm{Sharpness}(\alpha) = \frac{1}{n} \sum_{i=1}^n (q_i((1+\alpha)/2) - q_i((1-\alpha)/2))$,
measuring the mean width of the central predictive intervals. -/
noncomputable def sharpness (n K : ℕ) (yhat : Fin n → Fin K → ℝ) (α : ℝ) : ℝ :=
  (∑ i : Fin n,
    ((predictiveInterval K (yhat i) α).2 - (predictiveInterval K (yhat i) α).1)) / (n : ℝ)

/-- Definitional expansion of `sharpness`. -/
theorem sharpness_def (n K : ℕ) (yhat : Fin n → Fin K → ℝ) (α : ℝ) :
    sharpness n K yhat α =
      (∑ i : Fin n,
        ((predictiveInterval K (yhat i) α).2 -
          (predictiveInterval K (yhat i) α).1)) / (n : ℝ) := by
  unfold sharpness
  rfl

/-- Nonnegativity of `sharpness` for any nominal coverage level `α ∈ (0, 1)`. -/
theorem sharpness_nonneg (n K : ℕ) (yhat : Fin n → Fin K → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ sharpness n K yhat α := by
  rw [sharpness_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (predictiveInterval_fst_le_snd K (yhat i) hα))
    (Nat.cast_nonneg _)

/-- Monotonicity of `sharpness` in the nominal coverage level `α ∈ (0, 1)`. -/
theorem sharpness_mono (n K : ℕ) (yhat : Fin n → Fin K → ℝ)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) :
    sharpness n K yhat α₁ ≤ sharpness n K yhat α₂ := by
  rw [sharpness_def, sharpness_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  have hm := predictiveInterval_mono K (yhat i) hα₁ hα₂ hle
  linarith

/-- Mean Absolute Coverage Error
$\mathrm{MACE} = \frac{1}{L} \sum_{\ell=1}^L |\mathrm{PICP}(\alpha_\ell) - \alpha_\ell|$
across a finite grid of nominal coverage levels `alphas`. -/
noncomputable def mace (n K L : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ)
    (alphas : Fin L → ℝ) : ℝ :=
  (∑ l : Fin L, |picp n K yhat y (alphas l) - alphas l|) / (L : ℝ)

/-- Definitional expansion of `mace`. -/
theorem mace_def (n K L : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ)
    (alphas : Fin L → ℝ) :
    mace n K L yhat y alphas =
      (∑ l : Fin L, |picp n K yhat y (alphas l) - alphas l|) / (L : ℝ) := by
  unfold mace
  rfl

/-- Nonnegativity of `mace`. -/
theorem mace_nonneg (n K L : ℕ) (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ)
    (alphas : Fin L → ℝ) :
    0 ≤ mace n K L yhat y alphas := by
  rw [mace_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- For a nonempty set of nominal coverage levels (`0 < L`), `mace` vanishes if and only if
empirical coverage equals nominal coverage at every level. -/
theorem mace_eq_zero_iff (n K : ℕ) {L : ℕ} (hL : 0 < L)
    (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ) (alphas : Fin L → ℝ) :
    mace n K L yhat y alphas = 0 ↔ ∀ l : Fin L, picp n K yhat y (alphas l) = alphas l := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [mace_def, div_eq_zero_iff, or_iff_left hL_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- Cauchy–Schwarz bound relating squared MACE to `Statistics.coverageCalibrationMse`:
`mace ^ 2 ≤ coverageCalibrationMse`. -/
theorem mace_sq_le_coverageCalibrationMse (n K L : ℕ)
    (yhat : Fin n → Fin K → ℝ) (y : Fin n → ℝ) (alphas : Fin L → ℝ) :
    (mace n K L yhat y alphas) ^ 2 ≤
      Statistics.coverageCalibrationMse Finset.univ
        (fun l ↦ picp n K yhat y (alphas l)) alphas := by
  rw [mace_def, Statistics.coverageCalibrationMse_def, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hcs :
        (∑ l : Fin L, |picp n K yhat y (alphas l) - alphas l|) ^ 2 ≤
          ((Finset.univ : Finset (Fin L)).card : ℝ) *
            ∑ l : Fin L, |picp n K yhat y (alphas l) - alphas l| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    simp_rw [sq_abs] at hcs
    rw [div_pow]
    calc
      (∑ l : Fin L, |picp n K yhat y (alphas l) - alphas l|) ^ 2 / (L : ℝ) ^ 2
          ≤ ((L : ℝ) * ∑ l : Fin L, (picp n K yhat y (alphas l) - alphas l) ^ 2) /
              (L : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (∑ l : Fin L, (picp n K yhat y (alphas l) - alphas l) ^ 2) / (L : ℝ) := by
        field_simp [hL_pos.ne']

end CalibrationMetrics

end Papers.arxiv_2609_33377
