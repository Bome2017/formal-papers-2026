module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Razafindralambo, Rémy Sun, Frédéric
   Precioso, Damien Garreau, Pierre-Alexandre Mattei, "Beyond Mixtures and Products for Ensemble
   Aggregation: A Likelihood Perspective on Generalized Means", arXiv:2603.04204 (v1),
   https://arxiv.org/abs/2603.04204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04204.LikelihoodGuarantees
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexamples Outside the Reliability Interval `[0, 1]`

This module formalizes Section 3.3 and Appendix C of `arXiv:2603.04204v1`, proving that the
"Wisdom of Crowds" log-likelihood inequality (`wisdomOfCrowds_logLikelihood`) fails whenever the
aggregation order `r : EReal` lies outside `[0, 1]`, and exhibiting explicit finite-alphabet
counterexamples in the extreme regimes `r = -∞` (`⊥`) and `r = +∞` (`⊤`).

## Main declarations

- `densityPowerMeanNorm_count_eq_sum`, `log_densityPowerMeanNorm_count_eq_logsumexp`: on a finite
  discrete space with `Measure.count`, the normalizing constant `Z_{k,r}` equals the finite sum
  `∑ y, M_{k,r}(y)` and its logarithm equals `log ∑ y, exp (log M_{k,r}(y))`
  (Appendix A.3, eq. (31)).
- `isPosProbDensity_gaussianPDFReal`: every nondegenerate real Gaussian PDF
  `ProbabilityTheory.gaussianPDFReal μ v` (`v ≠ 0`) is a positive probability density with respect
  to Lebesgue measure `volume`.
- `gaussian_pair_ne`, `gaussian_disagreement_ratio`, `log_densityPowerMean_gaussian_disagreement`,
  `tendsto_log_densityPowerMean_gaussian_disagreement`, `exists_gaussian_counterexample_of_neg`:
  for `r < 0` in `EReal`, symmetric unit-variance Gaussians `𝓝(-m, 1)` and `𝓝(m, 1)` have excess
  log-likelihood diverging to `-∞` at `x = m` as `m → +∞`, violating the log-likelihood inequality
  for sufficiently large `m > 0`.
- `gaussian_consensus_counterexample_of_one_lt`, `exists_gaussian_counterexample_of_one_lt`: for
  `1 < r` in `EReal` and any `m > 0`, symmetric unit-variance Gaussians `𝓝(-m, 1)` and `𝓝(m, 1)`
  satisfy `Z_{2,r} > 1` and violate the log-likelihood inequality at the consensus point `x = 0`.
- `failureOfWisdomOfCrowds`: Theorem 3.2, combining the negative-order and super-linear regimes
  for all `r ∉ [0, 1]`.
- `discrete_counterexample_bot`, `discrete_counterexample_top`: explicit discrete counterexamples
  on `Fin 2` at `r = -∞` (`⊥`) and on `Fin 3` at `r = +∞` (`⊤`).

## Source correspondence

From `uai2026-template.tex` (`arXiv:2603.04204v1`):

- Appendix A.3 (eq. (31)): `log_densityPowerMeanNorm_count_eq_logsumexp`.
- Section 3.3 (`\label{section: failure cases cex}`, Theorem 3.2
  `\label{theorem: counterexamples}`, eqs. (20)–(24)): `failureOfWisdomOfCrowds`,
  `gaussian_disagreement_ratio`.
- Appendix C.1 (`\label{app: symmetric gaussians counterexample}`, eqs. (32)–(44)):
  `gaussian_pair_ne`, `log_densityPowerMean_gaussian_disagreement`,
  `tendsto_log_densityPowerMean_gaussian_disagreement`, `exists_gaussian_counterexample_of_neg`,
  `gaussian_consensus_counterexample_of_one_lt`, `exists_gaussian_counterexample_of_one_lt`.
- Appendix C.2 (`\label{appendix:extreme_counterexamples}`, eqs. (45)–(56)):
  `densityPowerMeanNorm_count_eq_sum`, `discrete_counterexample_bot`,
  `discrete_counterexample_top`.
-/

public section

open Filter Finset MeasureTheory PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_04204

section DiscreteNormalization

/-- On a finite measurable space equipped with counting measure `Measure.count`, the normalizing
constant `Z_{k,r}` equals the finite sum of the unnormalized power mean values. -/
theorem densityPowerMeanNorm_count_eq_sum {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (r : EReal) {k : ℕ} (hk : 0 < k) (p : Fin k → Y → ℝ) :
    densityPowerMeanNorm Measure.count r hk p = ∑ y : Y, densityPowerMean r hk p y := by
  rw [densityPowerMeanNorm_def, integral_count]

/-- On a finite measurable space equipped with counting measure `Measure.count` and strictly
positive component densities, `log Z_{k,r}` admits the log-sum-exp representation
`log ∑ y, exp (log M_{k,r}(y))` (Appendix A.3, eq. (31)). -/
theorem log_densityPowerMeanNorm_count_eq_logsumexp {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (r : EReal) {k : ℕ} (hk : 0 < k) {p : Fin k → Y → ℝ}
    (hp : ∀ i y, 0 < p i y) :
    Real.log (densityPowerMeanNorm Measure.count r hk p) =
      Real.log (∑ y : Y, Real.exp (Real.log (densityPowerMean r hk p y))) := by
  rw [densityPowerMeanNorm_count_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.exp_log (densityPowerMean_pos r hk hp y)]

end DiscreteNormalization

section GaussianCounterexamples

/-- Every real Gaussian density `ProbabilityTheory.gaussianPDFReal μ v` with nonzero variance
`v ≠ 0` is a positive probability density with respect to Lebesgue measure `volume`. -/
theorem isPosProbDensity_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    IsPosProbDensity volume (ProbabilityTheory.gaussianPDFReal μ v) :=
  ⟨⟨ProbabilityTheory.measurable_gaussianPDFReal μ v,
    fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg μ v x,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv⟩,
   fun x ↦ ProbabilityTheory.gaussianPDFReal_pos μ v x hv⟩

private lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) :=
  Real.sqrt_pos.mpr (by positivity [Real.pi_pos])

private lemma gaussianPDFReal_unit_apply (μ x : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ 1 x =
      (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  push_cast
  ring_nf

/-- Distinct means `±m` (`m > 0`) produce distinct unit-variance Gaussian densities. -/
theorem gaussian_pair_ne {m : ℝ} (hm : 0 < m) :
    ProbabilityTheory.gaussianPDFReal (-m) 1 ≠ ProbabilityTheory.gaussianPDFReal m 1 := by
  intro heq
  have hval := congrFun heq m
  rw [gaussianPDFReal_unit_apply (-m) m, gaussianPDFReal_unit_apply m m] at hval
  have hsqrt_ne : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero sqrt_two_pi_pos.ne'
  have hexp := Real.exp_injective (mul_left_cancel₀ hsqrt_ne hval)
  nlinarith

/-- At the mode `x = m` of `𝓝(m, 1)`, the density ratio against `𝓝(-m, 1)` grows exponentially as
`exp(2 m²)` (Section 3.3, eq. (23); Appendix C.1, eq. (34)). -/
theorem gaussian_disagreement_ratio (m : ℝ) :
    ProbabilityTheory.gaussianPDFReal m 1 m / ProbabilityTheory.gaussianPDFReal (-m) 1 m =
      Real.exp (2 * m ^ 2) := by
  rw [gaussianPDFReal_unit_apply m m, gaussianPDFReal_unit_apply (-m) m]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero sqrt_two_pi_pos.ne'
  rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub]
  congr 1
  ring

private lemma log_gaussianPDFReal_neg_at_mode (m : ℝ) :
    Real.log (ProbabilityTheory.gaussianPDFReal (-m) 1 m) =
      Real.log (ProbabilityTheory.gaussianPDFReal m 1 m) - 2 * m ^ 2 := by
  have hp1_pos : 0 < ProbabilityTheory.gaussianPDFReal (-m) 1 m :=
    ProbabilityTheory.gaussianPDFReal_pos (-m) 1 m one_ne_zero
  have hp2_pos : 0 < ProbabilityTheory.gaussianPDFReal m 1 m :=
    ProbabilityTheory.gaussianPDFReal_pos m 1 m one_ne_zero
  have hratio := gaussian_disagreement_ratio m
  have hp2_eq : ProbabilityTheory.gaussianPDFReal m 1 m =
      ProbabilityTheory.gaussianPDFReal (-m) 1 m * Real.exp (2 * m ^ 2) := by
    rw [← hratio, mul_div_cancel₀ _ hp1_pos.ne']
  have hlog2 : Real.log (ProbabilityTheory.gaussianPDFReal m 1 m) =
      Real.log (ProbabilityTheory.gaussianPDFReal (-m) 1 m) + 2 * m ^ 2 := by
    rw [hp2_eq, Real.log_mul hp1_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- Exact excess log-likelihood identity at the disagreement point `x = m` for two symmetric
unit-variance Gaussians `𝓝(-m, 1)` and `𝓝(m, 1)` at negative order `r < 0`
(Appendix C.1, eq. (37)). -/
theorem log_densityPowerMean_gaussian_disagreement {r : ℝ} (hr : r < 0) (m : ℝ) :
    Real.log (densityPowerMean (r : EReal) (by decide)
        ![ProbabilityTheory.gaussianPDFReal (-m) 1, ProbabilityTheory.gaussianPDFReal m 1] m) -
      (1 / 2 : ℝ) * (Real.log (ProbabilityTheory.gaussianPDFReal (-m) 1 m) +
        Real.log (ProbabilityTheory.gaussianPDFReal m 1 m)) =
      (1 / r) * Real.log ((1 / 2 : ℝ) * (1 + Real.exp (-2 * r * m ^ 2))) + m ^ 2 := by
  set p₁ := ProbabilityTheory.gaussianPDFReal (-m) 1
  set p₂ := ProbabilityTheory.gaussianPDFReal m 1
  have hpos : ∀ (i : Fin 2) (x : ℝ), 0 < ![p₁, p₂] i x := by
    intro i x
    fin_cases i <;> exact ProbabilityTheory.gaussianPDFReal_pos _ 1 x one_ne_zero
  have hlog_p1 : Real.log (p₁ m) = Real.log (p₂ m) - 2 * m ^ 2 :=
    log_gaussianPDFReal_neg_at_mode m
  rw [log_densityPowerMean_coe_eq_logsumexp hr.ne (by decide) hpos m]
  have hsum_eq : ∑ i : Fin 2, Real.exp (r * Real.log (![p₁, p₂] i m)) =
      Real.exp (r * Real.log (p₂ m)) * (1 + Real.exp (-2 * r * m ^ 2)) := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hlog_p1]
    have hexp_split : Real.exp (r * (Real.log (p₂ m) - 2 * m ^ 2)) =
        Real.exp (r * Real.log (p₂ m)) * Real.exp (-2 * r * m ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    ring
  have hlog_sub : Real.log (Real.exp (r * Real.log (p₂ m)) * (1 + Real.exp (-2 * r * m ^ 2))) -
      Real.log 2 =
      r * Real.log (p₂ m) + Real.log ((1 / 2 : ℝ) * (1 + Real.exp (-2 * r * m ^ 2))) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, add_sub_assoc,
      ← Real.log_div (by positivity) (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    ring
  simp only [Nat.cast_ofNat]
  rw [hsum_eq, hlog_sub, hlog_p1]
  have hr_ne : r ≠ 0 := hr.ne
  field_simp
  ring

private lemma log_densityPowerMean_gaussian_disagreement_lt {r : ℝ} (hr : r < 0) (m : ℝ) :
    (1 / r) * Real.log ((1 / 2 : ℝ) * (1 + Real.exp (-2 * r * m ^ 2))) + m ^ 2 <
      (1 / r) * Real.log (1 / 2) - m ^ 2 := by
  have hlog_lt : Real.log ((1 / 2 : ℝ) * Real.exp (-2 * r * m ^ 2)) <
      Real.log ((1 / 2 : ℝ) * (1 + Real.exp (-2 * r * m ^ 2))) :=
    Real.log_lt_log (by positivity) (by linarith [Real.exp_pos (-2 * r * m ^ 2)])
  have hlog_lhs : Real.log ((1 / 2 : ℝ) * Real.exp (-2 * r * m ^ 2)) =
      Real.log (1 / 2) - 2 * r * m ^ 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog_lhs] at hlog_lt
  have hmul_lt : (1 / r) * Real.log ((1 / 2 : ℝ) * (1 + Real.exp (-2 * r * m ^ 2))) <
      (1 / r) * (Real.log (1 / 2) - 2 * r * m ^ 2) :=
    mul_lt_mul_of_neg_left hlog_lt (one_div_neg.mpr hr)
  have hr_ne : r ≠ 0 := hr.ne
  have hcancel : (1 / r) * (Real.log (1 / 2) - 2 * r * m ^ 2) =
      (1 / r) * Real.log (1 / 2) - 2 * m ^ 2 := by
    field_simp
  linarith

/-- For any negative real order `r < 0`, the excess log-likelihood at the disagreement point
`x = m` of symmetric unit-variance Gaussians `𝓝(-m, 1)` and `𝓝(m, 1)` diverges to `-∞` as
`m → +∞` (Appendix C.1, eq. (37)). -/
theorem tendsto_log_densityPowerMean_gaussian_disagreement {r : ℝ} (hr : r < 0) :
    Tendsto (fun m : ℝ ↦
      Real.log (densityPowerMean (r : EReal) (by decide)
        ![ProbabilityTheory.gaussianPDFReal (-m) 1,
          ProbabilityTheory.gaussianPDFReal m 1] m) -
        (1 / 2 : ℝ) * (Real.log (ProbabilityTheory.gaussianPDFReal (-m) 1 m) +
          Real.log (ProbabilityTheory.gaussianPDFReal m 1 m)))
      atTop atBot := by
  simp_rw [log_densityPowerMean_gaussian_disagreement hr]
  refine Filter.tendsto_atBot_mono
    (fun m ↦ (log_densityPowerMean_gaussian_disagreement_lt hr m).le) ?_
  simpa [sub_eq_add_neg] using
    Filter.tendsto_atBot_add_const_left atTop ((1 / r) * Real.log (1 / 2))
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))

private lemma gaussianPDFReal_unit_le_on_Icc {m x : ℝ} (hm : 0 ≤ m)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.gaussianPDFReal 0 1 (1 + m) ≤
      ProbabilityTheory.gaussianPDFReal (-m) 1 x ∧
    ProbabilityTheory.gaussianPDFReal 0 1 (1 + m) ≤
      ProbabilityTheory.gaussianPDFReal m 1 x := by
  rcases hx with ⟨hx0, hx1⟩
  have hsqrt_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ :=
    inv_nonneg.mpr sqrt_two_pi_pos.le
  have hsq1 : (x - -m) ^ 2 ≤ (1 + m - 0) ^ 2 := by nlinarith
  have hsq2 : (x - m) ^ 2 ≤ (1 + m - 0) ^ 2 := by nlinarith
  rw [gaussianPDFReal_unit_apply 0 (1 + m), gaussianPDFReal_unit_apply (-m) x,
    gaussianPDFReal_unit_apply m x]
  refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hsqrt_nonneg,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hsqrt_nonneg⟩

private lemma neg_log_densityPowerMeanNorm_gaussian_le (r : EReal) {m : ℝ} (hm : 0 ≤ m) :
    -Real.log (densityPowerMeanNorm volume r (by decide)
      ![ProbabilityTheory.gaussianPDFReal (-m) 1, ProbabilityTheory.gaussianPDFReal m 1]) ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) + (1 + m) ^ 2 / 2 := by
  set p₁ := ProbabilityTheory.gaussianPDFReal (-m) 1
  set p₂ := ProbabilityTheory.gaussianPDFReal m 1
  set c := ProbabilityTheory.gaussianPDFReal 0 1 (1 + m)
  have hp : ∀ i : Fin 2, IsPosProbDensity volume (![p₁, p₂] i) := by
    intro i
    fin_cases i <;> exact isPosProbDensity_gaussianPDFReal _ 1 one_ne_zero
  have hc_pos : 0 < c := ProbabilityTheory.gaussianPDFReal_pos 0 1 (1 + m) one_ne_zero
  have hZ_pos : 0 < densityPowerMeanNorm volume r (by decide) ![p₁, p₂] :=
    densityPowerMeanNorm_pos r (by decide) hp
  have h_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c ≤ densityPowerMean r (by decide) ![p₁, p₂] x := by
    intro x hx
    obtain ⟨hc1, hc2⟩ := gaussianPDFReal_unit_le_on_Icc hm hx
    have hbot : c ≤ densityPowerMean ⊥ (by decide) ![p₁, p₂] x := by
      rw [densityPowerMean_apply, Real.powerMean_bot]
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i
      · exact hc1
      · exact hc2
    have hle_r : densityPowerMean ⊥ (by decide) ![p₁, p₂] x ≤
        densityPowerMean r (by decide) ![p₁, p₂] x := by
      simp only [densityPowerMean_apply]
      exact Real.powerMean_le_powerMean bot_le (by decide) fun i ↦ (hp i).pos x
    exact hbot.trans hle_r
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hint_mean : Integrable (densityPowerMean r (by decide) ![p₁, p₂]) volume :=
    integrable_densityPowerMean r (by decide) fun i ↦ (hp i).isProbDensity
  have hset_mono : ∫ _ in Set.Icc (0 : ℝ) 1, c ≤
      ∫ x in Set.Icc (0 : ℝ) 1, densityPowerMean r (by decide) ![p₁, p₂] x :=
    setIntegral_mono_on hint_const hint_mean.integrableOn measurableSet_Icc h_on_Icc
  have hset_le : ∫ x in Set.Icc (0 : ℝ) 1, densityPowerMean r (by decide) ![p₁, p₂] x ≤
      densityPowerMeanNorm volume r (by decide) ![p₁, p₂] := by
    rw [densityPowerMeanNorm_def]
    exact setIntegral_le_integral hint_mean
      (Eventually.of_forall fun x ↦ densityPowerMean_nonneg r (by decide)
        (fun i y ↦ (hp i).isProbDensity.nonneg y) x)
  have hvol_Icc : ∫ _ in Set.Icc (0 : ℝ) 1, c = c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hc_le_Z : c ≤ densityPowerMeanNorm volume r (by decide) ![p₁, p₂] := by
    linarith [hvol_Icc, hset_mono, hset_le]
  have hlog_le : Real.log c ≤ Real.log (densityPowerMeanNorm volume r (by decide) ![p₁, p₂]) :=
    (Real.log_le_log_iff hc_pos hZ_pos).mpr hc_le_Z
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hlog_c : Real.log c = -((1 / 2 : ℝ) * Real.log (2 * Real.pi) + (1 + m) ^ 2 / 2) := by
    change Real.log (ProbabilityTheory.gaussianPDFReal 0 1 (1 + m)) = _
    rw [gaussianPDFReal_unit_apply 0 (1 + m)]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
    have h1 : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) = Real.sqrt (2 * Real.pi) := by
      congr 1; push_cast; ring
    rw [h1, Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt h2pi_pos.le, Real.log_exp]
    ring
  linarith

private lemma log_densityPowerMean_bot_gaussian_disagreement (m : ℝ) :
    Real.log (densityPowerMean ⊥ (by decide)
        ![ProbabilityTheory.gaussianPDFReal (-m) 1, ProbabilityTheory.gaussianPDFReal m 1] m) -
      (1 / 2 : ℝ) * (Real.log (ProbabilityTheory.gaussianPDFReal (-m) 1 m) +
        Real.log (ProbabilityTheory.gaussianPDFReal m 1 m)) =
      -m ^ 2 := by
  set p₁ := ProbabilityTheory.gaussianPDFReal (-m) 1
  set p₂ := ProbabilityTheory.gaussianPDFReal m 1
  have hp1_le_p2 : p₁ m ≤ p₂ m := by
    dsimp [p₁, p₂]
    rw [gaussianPDFReal_unit_apply (-m) m, gaussianPDFReal_unit_apply m m]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (inv_nonneg.mpr sqrt_two_pi_pos.le)
  have hmin : densityPowerMean ⊥ (by decide) ![p₁, p₂] m = p₁ m := by
    rw [densityPowerMean_apply, Real.powerMean_bot]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_rfl
    · exact hp1_le_p2
  rw [hmin, log_gaussianPDFReal_neg_at_mode m]
  ring

/-- For every negative extended real order `r < 0` (both `r = -∞` and finite `r < 0`), there exist
distinct symmetric unit-variance Gaussian densities `𝓝(-m, 1)` and `𝓝(m, 1)` that violate the
Wisdom of Crowds log-likelihood inequality at the disagreement point `x = m`
(Appendix C.1, eqs. (34)–(38)). -/
theorem exists_gaussian_counterexample_of_neg {r : EReal} (hr : r < 0) :
    ∃ (p₁ p₂ : ℝ → ℝ), IsPosProbDensity volume p₁ ∧ IsPosProbDensity volume p₂ ∧ p₁ ≠ p₂ ∧
      ∃ x : ℝ, Real.log (normDensityPowerMean volume r (by decide) ![p₁, p₂] x) <
        (1 / 2 : ℝ) * (Real.log (p₁ x) + Real.log (p₂ x)) := by
  cases r with
  | top => exact absurd hr not_top_lt
  | bot =>
    refine ⟨ProbabilityTheory.gaussianPDFReal (-5) 1, ProbabilityTheory.gaussianPDFReal 5 1,
      isPosProbDensity_gaussianPDFReal (-5) 1 one_ne_zero,
      isPosProbDensity_gaussianPDFReal 5 1 one_ne_zero,
      gaussian_pair_ne (by norm_num), 5, ?_⟩
    have hp : ∀ i : Fin 2, IsPosProbDensity volume
        (![ProbabilityTheory.gaussianPDFReal (-5) 1, ProbabilityTheory.gaussianPDFReal 5 1] i) := by
      intro i
      fin_cases i <;> exact isPosProbDensity_gaussianPDFReal _ 1 one_ne_zero
    have hZ_pos := densityPowerMeanNorm_pos ⊥ (by decide) hp
    rw [log_normDensityPowerMean_eq_sub_log (by decide) (fun i x ↦ (hp i).pos x) hZ_pos 5]
    have hmean := log_densityPowerMean_bot_gaussian_disagreement 5
    have hnorm := neg_log_densityPowerMeanNorm_gaussian_le ⊥ (by norm_num : (0 : ℝ) ≤ 5)
    have hpi_log : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 :=
      Real.log_le_sub_one_of_pos (by positivity [Real.pi_pos])
    have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
    linarith
  | coe q =>
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr
    set C : ℝ := (1 / q) * Real.log (1 / 2) + (1 / 2 : ℝ) * Real.log (2 * Real.pi)
    set m : ℝ := max 5 (1 + C)
    have hm5 : 5 ≤ m := le_max_left _ _
    have hmC : 1 + C ≤ m := le_max_right _ _
    have hm_pos : 0 < m := by linarith
    refine ⟨ProbabilityTheory.gaussianPDFReal (-m) 1, ProbabilityTheory.gaussianPDFReal m 1,
      isPosProbDensity_gaussianPDFReal (-m) 1 one_ne_zero,
      isPosProbDensity_gaussianPDFReal m 1 one_ne_zero,
      gaussian_pair_ne hm_pos, m, ?_⟩
    have hp : ∀ i : Fin 2, IsPosProbDensity volume
        (![ProbabilityTheory.gaussianPDFReal (-m) 1, ProbabilityTheory.gaussianPDFReal m 1] i) := by
      intro i
      fin_cases i <;> exact isPosProbDensity_gaussianPDFReal _ 1 one_ne_zero
    have hZ_pos := densityPowerMeanNorm_pos (q : EReal) (by decide) hp
    rw [log_normDensityPowerMean_eq_sub_log (by decide) (fun i x ↦ (hp i).pos x) hZ_pos m]
    have hmean := log_densityPowerMean_gaussian_disagreement hr m
    have hnorm := neg_log_densityPowerMeanNorm_gaussian_le (q : EReal) hm_pos.le
    have hlt := log_densityPowerMean_gaussian_disagreement_lt hr m
    have hquad : 2 * C < m ^ 2 - 2 * m - 1 := by nlinarith
    dsimp [C] at hquad
    linarith

private lemma gaussianPDFReal_unit_symm_zero (m : ℝ) :
    ProbabilityTheory.gaussianPDFReal (-m) 1 0 = ProbabilityTheory.gaussianPDFReal m 1 0 := by
  rw [gaussianPDFReal_unit_apply (-m) 0, gaussianPDFReal_unit_apply m 0]
  congr 2
  ring

private lemma gaussianPDFReal_unit_lt_at_mode {m : ℝ} (hm : 0 < m) :
    ProbabilityTheory.gaussianPDFReal (-m) 1 m < ProbabilityTheory.gaussianPDFReal m 1 m := by
  rw [gaussianPDFReal_unit_apply (-m) m, gaussianPDFReal_unit_apply m m]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith))
    (inv_pos.mpr sqrt_two_pi_pos)

private lemma continuous_gaussianPDFReal_unit (μ : ℝ) :
    Continuous (ProbabilityTheory.gaussianPDFReal μ 1) := by
  have heq : ProbabilityTheory.gaussianPDFReal μ 1 =
      fun x ↦ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2) :=
    funext (gaussianPDFReal_unit_apply μ)
  rw [heq]
  fun_prop

/-- For every order `r > 1` in `EReal` (both finite `r > 1` and `r = +∞`) and every `m > 0`,
the symmetric unit-variance Gaussians `𝓝(-m, 1)` and `𝓝(m, 1)` satisfy `Z_{2,r} > 1` and
violate the Wisdom of Crowds log-likelihood inequality at the consensus point `x = 0`
(Appendix C.1, eqs. (39)–(44)). -/
theorem gaussian_consensus_counterexample_of_one_lt {r : EReal} (hr : 1 < r) {m : ℝ} (hm : 0 < m) :
    1 < densityPowerMeanNorm volume r (by decide)
      ![ProbabilityTheory.gaussianPDFReal (-m) 1, ProbabilityTheory.gaussianPDFReal m 1] ∧
    Real.log (normDensityPowerMean volume r (by decide)
        ![ProbabilityTheory.gaussianPDFReal (-m) 1, ProbabilityTheory.gaussianPDFReal m 1] 0) <
      (1 / 2 : ℝ) * (Real.log (ProbabilityTheory.gaussianPDFReal (-m) 1 0) +
        Real.log (ProbabilityTheory.gaussianPDFReal m 1 0)) := by
  set p₁ := ProbabilityTheory.gaussianPDFReal (-m) 1
  set p₂ := ProbabilityTheory.gaussianPDFReal m 1
  have hp1 : IsPosProbDensity volume p₁ := isPosProbDensity_gaussianPDFReal (-m) 1 one_ne_zero
  have hp2 : IsPosProbDensity volume p₂ := isPosProbDensity_gaussianPDFReal m 1 one_ne_zero
  have hp : ∀ i : Fin 2, IsPosProbDensity volume (![p₁, p₂] i) := by
    intro i
    fin_cases i
    · exact hp1
    · exact hp2
  have hZ_pos : 0 < densityPowerMeanNorm volume r (by decide) ![p₁, p₂] :=
    densityPowerMeanNorm_pos r (by decide) hp
  set f := densityPowerMean 1 (by decide) ![p₁, p₂]
  set g := densityPowerMean r (by decide) ![p₁, p₂]
  have hf_int : Integrable f volume :=
    integrable_densityPowerMean 1 (by decide) fun i ↦ (hp i).isProbDensity
  have hg_int : Integrable g volume :=
    integrable_densityPowerMean r (by decide) fun i ↦ (hp i).isProbDensity
  have hf_integral : ∫ x, f x = 1 := by
    have heq : f = linearPool p₁ p₂ := funext fun x ↦ densityPowerMean_two_one p₁ p₂ x
    rw [heq]
    exact (isProbDensity_linearPool hp1.isProbDensity hp2.isProbDensity).integral_eq_one
  have hle : ∀ x, f x ≤ g x := by
    intro x
    simp only [f, g, densityPowerMean_apply]
    exact Real.powerMean_le_powerMean hr.le (by decide) (fun i ↦ (hp i).pos x)
  have hdiff_nonneg : 0 ≤ᶠ[ae volume] fun x ↦ g x - f x :=
    Eventually.of_forall fun x ↦ sub_nonneg.mpr (hle x)
  have hopen : IsOpen {x : ℝ | p₁ x < p₂ x} :=
    isOpen_lt (continuous_gaussianPDFReal_unit (-m)) (continuous_gaussianPDFReal_unit m)
  have hsub : {x : ℝ | p₁ x < p₂ x} ⊆ Function.support (fun x ↦ g x - f x) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Function.mem_support, ne_eq, sub_eq_zero, g, f, densityPowerMean_apply]
    exact (Real.powerMean_lt_of_ne hr (by decide) (fun i ↦ (hp i).pos x)
      ⟨0, 1, hx.ne⟩).ne'
  have hsupp_ne : volume (Function.support (fun x ↦ g x - f x)) ≠ 0 :=
    mt (measure_mono_null hsub)
      (hopen.measure_ne_zero volume ⟨m, gaussianPDFReal_unit_lt_at_mode hm⟩)
  have hdiff_pos : 0 < ∫ x, (g x - f x) :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nonneg (hg_int.sub hf_int)).mpr
      (pos_iff_ne_zero.mpr hsupp_ne)
  rw [integral_sub hg_int hf_int, hf_integral] at hdiff_pos
  have hZ_gt_one : 1 < densityPowerMeanNorm volume r (by decide) ![p₁, p₂] := by
    rw [densityPowerMeanNorm_def]
    linarith
  refine ⟨hZ_gt_one, ?_⟩
  have hlogZ_pos : 0 < Real.log (densityPowerMeanNorm volume r (by decide) ![p₁, p₂]) :=
    Real.log_pos hZ_gt_one
  have hmean_zero : densityPowerMean r (by decide) ![p₁, p₂] 0 = p₁ 0 := by
    have hconst : (fun i : Fin 2 ↦ ![p₁, p₂] i 0) = fun _ ↦ p₁ 0 := by
      ext i
      fin_cases i
      · rfl
      · exact (gaussianPDFReal_unit_symm_zero m).symm
    rw [densityPowerMean_apply, hconst, Real.powerMean_const r (by decide) (hp1.pos 0).le]
  rw [log_normDensityPowerMean_eq_sub_log (by decide) (fun i x ↦ (hp i).pos x) hZ_pos 0,
    hmean_zero]
  have hp2_0 : p₂ 0 = p₁ 0 := (gaussianPDFReal_unit_symm_zero m).symm
  rw [hp2_0]
  linarith

/-- For every order `r > 1` in `EReal` (both finite `r > 1` and `r = +∞`), the symmetric
unit-variance Gaussians `𝓝(-1, 1)` and `𝓝(1, 1)` violate the Wisdom of Crowds log-likelihood
inequality at the consensus point `x = 0`, because `Z_{2,r} > Z_{2,1} = 1`
(Appendix C.1, eqs. (39)–(44)). -/
theorem exists_gaussian_counterexample_of_one_lt {r : EReal} (hr : 1 < r) :
    ∃ (p₁ p₂ : ℝ → ℝ), IsPosProbDensity volume p₁ ∧ IsPosProbDensity volume p₂ ∧ p₁ ≠ p₂ ∧
      ∃ x : ℝ, Real.log (normDensityPowerMean volume r (by decide) ![p₁, p₂] x) <
        (1 / 2 : ℝ) * (Real.log (p₁ x) + Real.log (p₂ x)) :=
  ⟨ProbabilityTheory.gaussianPDFReal (-1) 1, ProbabilityTheory.gaussianPDFReal 1 1,
    isPosProbDensity_gaussianPDFReal (-1) 1 one_ne_zero,
    isPosProbDensity_gaussianPDFReal 1 1 one_ne_zero,
    gaussian_pair_ne zero_lt_one, 0,
    (gaussian_consensus_counterexample_of_one_lt hr zero_lt_one).2⟩

end GaussianCounterexamples

section MainCounterexampleTheorem

/-- **Failure of the Wisdom of Crowds outside `[0, 1]`** (Theorem 3.2, eq. (20)): for every
extended real order `r ∉ [0, 1]`, there
exist distinct positive probability densities `p₁, p₂` and a point `x` at which the normalized
generalized power mean achieves strictly lower log-likelihood than the average of the individual
log-likelihoods. -/
theorem failureOfWisdomOfCrowds {r : EReal} (hr : ¬ (0 ≤ r ∧ r ≤ 1)) :
    ∃ (p₁ p₂ : ℝ → ℝ), IsPosProbDensity volume p₁ ∧ IsPosProbDensity volume p₂ ∧ p₁ ≠ p₂ ∧
      ∃ x : ℝ, Real.log (normDensityPowerMean volume r (by decide) ![p₁, p₂] x) <
        (1 / 2 : ℝ) * (Real.log (p₁ x) + Real.log (p₂ x)) := by
  by_cases hr0 : r < 0
  · exact exists_gaussian_counterexample_of_neg hr0
  · rw [not_lt] at hr0
    have hr1 : 1 < r := lt_of_not_ge fun hle ↦ hr ⟨hr0, hle⟩
    exact exists_gaussian_counterexample_of_one_lt hr1

end MainCounterexampleTheorem

section DiscreteExtremeCounterexamples

/-- Discrete counterexample in the minimum regime `r = -∞` (`⊥`) at a disagreement point
(Section 3.3 & Appendix C.2, eqs. (45)–(50)): on `Fin 2` with `p₁ = (0.9, 0.1)` and
`p₂ = (0.01, 0.99)`, at `y = 0` we have `p̊_{2,-∞}(0) = 1/11` and
`log(1/11) < (log 0.9 + log 0.01)/2`. -/
theorem discrete_counterexample_bot :
    let p₁ : Fin 2 → ℝ := ![(9 / 10 : ℝ), 1 / 10]
    let p₂ : Fin 2 → ℝ := ![(1 / 100 : ℝ), 99 / 100]
    IsPosProbDensity Measure.count p₁ ∧ IsPosProbDensity Measure.count p₂ ∧ p₁ ≠ p₂ ∧
      Real.log (normDensityPowerMean Measure.count ⊥ (by decide) ![p₁, p₂] 0) <
        (1 / 2 : ℝ) * (Real.log (p₁ 0) + Real.log (p₂ 0)) := by
  intro p₁ p₂
  have hp1 : IsPosProbDensity Measure.count p₁ := by
    refine ⟨⟨Measurable.of_discrete, fun y ↦ ?_, ?_⟩, fun y ↦ ?_⟩
    · fin_cases y <;> norm_num [p₁]
    · rw [integral_count, Fin.sum_univ_two]
      norm_num [p₁]
    · fin_cases y <;> norm_num [p₁]
  have hp2 : IsPosProbDensity Measure.count p₂ := by
    refine ⟨⟨Measurable.of_discrete, fun y ↦ ?_, ?_⟩, fun y ↦ ?_⟩
    · fin_cases y <;> norm_num [p₂]
    · rw [integral_count, Fin.sum_univ_two]
      norm_num [p₂]
    · fin_cases y <;> norm_num [p₂]
  have hne : p₁ ≠ p₂ := by
    intro h
    have h0 := congrFun h 0
    norm_num [p₁, p₂] at h0
  have hm0 : densityPowerMean ⊥ (by decide) ![p₁, p₂] 0 = 1 / 100 := by
    rw [densityPowerMean_apply, Real.powerMean_bot]
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (fun i : Fin 2 ↦ ![p₁, p₂] i 0) (Finset.mem_univ 1)
      norm_num [p₂] at hle
      exact hle
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [p₁, p₂]
  have hm1 : densityPowerMean ⊥ (by decide) ![p₁, p₂] 1 = 1 / 10 := by
    rw [densityPowerMean_apply, Real.powerMean_bot]
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (fun i : Fin 2 ↦ ![p₁, p₂] i 1) (Finset.mem_univ 0)
      norm_num [p₁] at hle
      exact hle
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [p₁, p₂]
  have hZ : densityPowerMeanNorm Measure.count ⊥ (by decide) ![p₁, p₂] = 11 / 100 := by
    rw [densityPowerMeanNorm_count_eq_sum, Fin.sum_univ_two, hm0, hm1]
    norm_num
  have hnorm0 : normDensityPowerMean Measure.count ⊥ (by decide) ![p₁, p₂] 0 = 1 / 11 := by
    rw [normDensityPowerMean_apply, hm0, hZ]
    norm_num
  refine ⟨hp1, hp2, hne, ?_⟩
  rw [hnorm0]
  have hp1_0 : p₁ 0 = 9 / 10 := rfl
  have hp2_0 : p₂ 0 = 1 / 100 := rfl
  rw [hp1_0, hp2_0]
  have hsq : Real.log ((1 / 11 : ℝ) ^ 2) = 2 * Real.log (1 / 11) := by
    rw [Real.log_pow]
    norm_num
  have hprod : Real.log ((9 / 10 : ℝ) * (1 / 100)) = Real.log (9 / 10) + Real.log (1 / 100) :=
    Real.log_mul (by norm_num) (by norm_num)
  have hlt : Real.log ((1 / 11 : ℝ) ^ 2) < Real.log ((9 / 10 : ℝ) * (1 / 100)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Discrete counterexample in the maximum regime `r = +∞` (`⊤`) at an agreement point
(Section 3.3 & Appendix C.2, eqs. (51)–(56)): on `Fin 3` with `p₁ = (0.9, 0.03, 0.07)` and
`p₂ = (0.9, 0.07, 0.03)`, at `y = 0` we have `p̊_{2,+∞}(0) = 45/52` and `log(45/52) < log 0.9`. -/
theorem discrete_counterexample_top :
    let p₁ : Fin 3 → ℝ := ![(9 / 10 : ℝ), 3 / 100, 7 / 100]
    let p₂ : Fin 3 → ℝ := ![(9 / 10 : ℝ), 7 / 100, 3 / 100]
    IsPosProbDensity Measure.count p₁ ∧ IsPosProbDensity Measure.count p₂ ∧ p₁ ≠ p₂ ∧
      Real.log (normDensityPowerMean Measure.count ⊤ (by decide) ![p₁, p₂] 0) <
        (1 / 2 : ℝ) * (Real.log (p₁ 0) + Real.log (p₂ 0)) := by
  intro p₁ p₂
  have hp1 : IsPosProbDensity Measure.count p₁ := by
    refine ⟨⟨Measurable.of_discrete, fun y ↦ ?_, ?_⟩, fun y ↦ ?_⟩
    · fin_cases y <;> norm_num [p₁]
    · rw [integral_count, Fin.sum_univ_three]
      norm_num [p₁]
    · fin_cases y <;> norm_num [p₁]
  have hp2 : IsPosProbDensity Measure.count p₂ := by
    refine ⟨⟨Measurable.of_discrete, fun y ↦ ?_, ?_⟩, fun y ↦ ?_⟩
    · fin_cases y <;> norm_num [p₂]
    · rw [integral_count, Fin.sum_univ_three]
      norm_num [p₂]
    · fin_cases y <;> norm_num [p₂]
  have hne : p₁ ≠ p₂ := by
    intro h
    have h1 := congrFun h 1
    norm_num [p₁, p₂] at h1
  have hm0 : densityPowerMean ⊤ (by decide) ![p₁, p₂] 0 = 9 / 10 := by
    rw [densityPowerMean_apply, Real.powerMean_top]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [p₁, p₂]
    · have hle := Finset.le_sup' (fun i : Fin 2 ↦ ![p₁, p₂] i 0) (Finset.mem_univ 0)
      norm_num [p₁] at hle
      exact hle
  have hm1 : densityPowerMean ⊤ (by decide) ![p₁, p₂] 1 = 7 / 100 := by
    rw [densityPowerMean_apply, Real.powerMean_top]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [p₁, p₂]
    · have hle := Finset.le_sup' (fun i : Fin 2 ↦ ![p₁, p₂] i 1) (Finset.mem_univ 1)
      norm_num [p₂] at hle
      exact hle
  have hm2 : densityPowerMean ⊤ (by decide) ![p₁, p₂] 2 = 7 / 100 := by
    rw [densityPowerMean_apply, Real.powerMean_top]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [p₁, p₂]
    · have hle := Finset.le_sup' (fun i : Fin 2 ↦ ![p₁, p₂] i 2) (Finset.mem_univ 0)
      norm_num [p₁] at hle
      exact hle
  have hZ : densityPowerMeanNorm Measure.count ⊤ (by decide) ![p₁, p₂] = 26 / 25 := by
    rw [densityPowerMeanNorm_count_eq_sum, Fin.sum_univ_three, hm0, hm1, hm2]
    norm_num
  have hnorm0 : normDensityPowerMean Measure.count ⊤ (by decide) ![p₁, p₂] 0 = 45 / 52 := by
    rw [normDensityPowerMean_apply, hm0, hZ]
    norm_num
  refine ⟨hp1, hp2, hne, ?_⟩
  rw [hnorm0]
  have hp1_0 : p₁ 0 = 9 / 10 := rfl
  have hp2_0 : p₂ 0 = 9 / 10 := rfl
  rw [hp1_0, hp2_0]
  have hlt : Real.log (45 / 52) < Real.log (9 / 10) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end DiscreteExtremeCounterexamples

end Papers.arxiv_2603_04204
