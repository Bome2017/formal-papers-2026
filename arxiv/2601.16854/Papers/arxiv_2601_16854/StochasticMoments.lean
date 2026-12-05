module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Mahmood, Adeena Iqbal, Sohail Mumtaz,
   "Stochastic Analysis of Fifth-Order KdV Soliton in Damping Regime and Reduction to Painlevé
   Second Equation", arXiv:2601.16854 (v1), https://arxiv.org/abs/2601.16854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16854.Defs
public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import PaperLib.Probability.FunctionalLimit.Donsker

/-!
# Stochastic Second-Moment Analysis for `arXiv:2601.16854v1`

Formalizes Section 3 (`main.tex:194-242`) on canonical `IsPreBrownianReal` / `IsBrownianReal`
processes using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Driver & Riccati**: `stochNoiseDriver`, `hasLaw_stochNoiseDriver`,
  `integral_stochNoiseDriver`, `variance_stochNoiseDriver`, `stochRiccatiExact`,
  `stochRiccatiApprox`.
- **Moments**: `integral_exp_mul_brownian`, `integral_sq_stochRiccati_zero_damping`,
  `integral_sq_stochRiccati_zero_damping_sqrt_two`, `integral_exp_add_brownian`,
  `integral_int_exp_cross_brownian`, `integral_int_exp_cross_brownian_eq`,
  `integral_sq_stochRiccatiApprox_eq`.
- **Tangent & counterexamples**: `integral_exp_two_sigma_sq`, `repairedPaperMomentIntegral_eq`,
  `hasDerivAt_paperMomentApprox_zero`, `hasDerivAt_trueLinearMoment_zero`,
  `stochMoments_nonvacuous_witness`, `not_integral_exp_two_sigma_sq_eq_paper`,
  `expectation_stochRiccatiApprox_lt_paper`, `not_expectation_stochRiccatiApprox_eq_paper`,
  `not_expectation_sqrt_two_zero_damping_eq_paper`, `not_paperMomentLinear_eq_paperMomentApprox`.

## Source correspondence

- White-noise covariance (`main.tex:195-203`): `stochNoiseDriver`, `hasLaw_stochNoiseDriver`,
  `variance_stochNoiseDriver`.
- Eq. (13) (`main.tex:206`): `repairedPaperMomentIntegral_eq`,
  `not_integral_exp_two_sigma_sq_eq_paper`.
- Eq. (14) (`main.tex:210`): `paperMomentApprox`, `integral_sq_stochRiccatiApprox_eq`,
  `expectation_stochRiccatiApprox_lt_paper`, `not_expectation_stochRiccatiApprox_eq_paper`.
- Eq. (15) (`main.tex:223`): `integral_sq_stochRiccati_zero_damping`,
  `integral_sq_stochRiccati_zero_damping_sqrt_two`,
  `not_expectation_sqrt_two_zero_damping_eq_paper`.
- Eq. (16) (`main.tex:235`): `paperMomentLinear`, `hasDerivAt_paperMomentApprox_zero`,
  `hasDerivAt_trueLinearMoment_zero`, `not_paperMomentLinear_eq_paperMomentApprox`.

## Formalization Notes

See `README.md#formalization-notes` §4 for the Section 3 covariance factor, integration
factor, and coupled Brownian Fubini discrepancy.
-/

public section

namespace Papers.arxiv_2601_16854

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology

/-! ### 1. Stochastic White-Noise Driver and Riccati Expressions -/

/-- Integrated white-noise driver $I(t, \omega) = c \, B(t, \omega)$ (`c = σ` gives variance
`σ^2 * t`; `c = √2 * σ` gives variance `2 * σ^2 * t`). -/
noncomputable def stochNoiseDriver {Ω : Type*} (c : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := c * B t ω

lemma stochNoiseDriver_def {Ω : Type*} (c : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    stochNoiseDriver c B = fun t ω ↦ c * B t ω := by rfl

@[simp]
lemma stochNoiseDriver_apply {Ω : Type*} (c : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stochNoiseDriver c B t ω = c * B t ω := by rfl

/-- `stochNoiseDriver c B t` is centered Gaussian with variance `c ^ 2 * t`. -/
theorem hasLaw_stochNoiseDriver {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    HasLaw (stochNoiseDriver c B t) (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * t)) P := by
  have h0 := gaussianReal_const_mul (hB.hasLaw_eval t) c
  rw [stochNoiseDriver_def]; simpa [mul_zero] using h0

/-- The integrated noise driver has mean zero. -/
theorem integral_stochNoiseDriver {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    ∫ ω, stochNoiseDriver c B t ω ∂P = 0 := by
  rw [(hasLaw_stochNoiseDriver hB c t).integral_eq, integral_id_gaussianReal]

/-- The integrated noise driver has variance `c ^ 2 * t`. -/
theorem variance_stochNoiseDriver {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    Var[stochNoiseDriver c B t; P] = c ^ 2 * (t : ℝ) := by
  rw [(hasLaw_stochNoiseDriver hB c t).variance_eq, variance_id_gaussianReal]
  simp only [NNReal.coe_mul, NNReal.coe_mk]

/-- Exact stochastic momentum solution driven by integrated noise `c * B t ω`. -/
noncomputable def stochRiccatiExact {Ω : Type*} (k₀ c β : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  k₀ * Real.exp (c * B t ω) *
    (1 + (4 / 5 : ℝ) * β * k₀ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω))⁻¹

lemma stochRiccatiExact_def {Ω : Type*} (k₀ c β : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    stochRiccatiExact k₀ c β B = fun t ω ↦ k₀ * Real.exp (c * B t ω) * (1 + (4 / 5 : ℝ) * β *
      k₀ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω))⁻¹ := by rfl

@[simp]
lemma stochRiccatiExact_apply {Ω : Type*} (k₀ c β : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stochRiccatiExact k₀ c β B t ω = k₀ * Real.exp (c * B t ω) * (1 + (4 / 5 : ℝ) * β *
      k₀ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω))⁻¹ := by rfl

/-- At zero damping (`β = 0`), `stochRiccatiExact` reduces to geometric Brownian motion. -/
theorem stochRiccatiExact_zero_damping {Ω : Type*} (k₀ c : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : stochRiccatiExact k₀ c 0 B t ω = k₀ * Real.exp (c * B t ω) := by
  simp [stochRiccatiExact_apply]

/-- First-order small-damping binomial approximation driven by integrated noise `c * B t ω`. -/
noncomputable def stochRiccatiApprox {Ω : Type*} (k₀ c β : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  k₀ * Real.exp (c * B t ω) *
    (1 - (4 / 5 : ℝ) * β * k₀ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω))

lemma stochRiccatiApprox_def {Ω : Type*} (k₀ c β : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    stochRiccatiApprox k₀ c β B = fun t ω ↦ k₀ * Real.exp (c * B t ω) * (1 - (4 / 5 : ℝ) * β *
      k₀ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)) := by rfl

@[simp]
lemma stochRiccatiApprox_apply {Ω : Type*} (k₀ c β : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stochRiccatiApprox k₀ c β B t ω = k₀ * Real.exp (c * B t ω) * (1 - (4 / 5 : ℝ) * β *
      k₀ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)) := by rfl

/-- At zero damping (`β = 0`), `stochRiccatiApprox` also equals `k₀ * exp (c * B t ω)`. -/
theorem stochRiccatiApprox_zero_damping {Ω : Type*} (k₀ c : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : stochRiccatiApprox k₀ c 0 B t ω = k₀ * Real.exp (c * B t ω) := by
  simp [stochRiccatiApprox_apply]

/-! ### 2. Exact Gaussian and Brownian Exponential Moments -/

/-- Exact exponential moment $\mathbb{E}[e^{a B_t}] = e^{a^2 t / 2}$ for pre-Brownian `B`. -/
theorem integral_exp_mul_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (a : ℝ) (t : ℝ≥0) :
    ∫ ω, Real.exp (a * B t ω) ∂P = Real.exp (a ^ 2 * (t : ℝ) / 2) := by
  have hmgf := mgf_gaussianReal (hB.hasLaw_eval t) a
  simp only [mgf, zero_mul, zero_add] at hmgf; rw [hmgf]; ring_nf

/-- Exact second moment of the zero-damping solution `stochRiccatiExact k₀ c 0 B t`. -/
theorem integral_sq_stochRiccati_zero_damping {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (k₀ c : ℝ) (t : ℝ≥0) :
    ∫ ω, (stochRiccatiExact k₀ c 0 B t ω) ^ 2 ∂P = k₀ ^ 2 * Real.exp (2 * c ^ 2 * (t : ℝ)) := by
  rw [show (fun ω ↦ (stochRiccatiExact k₀ c 0 B t ω) ^ 2) = fun ω ↦
      k₀ ^ 2 * Real.exp ((2 * c) * B t ω) from by
    ext ω; rw [stochRiccatiExact_zero_damping, mul_pow, ← Real.exp_nat_mul]; ring_nf,
    integral_const_mul, integral_exp_mul_brownian hB]; ring_nf

/-- Under `c = √2 * σ`, the zero-damping second moment is `k₀ ^ 2 * exp (4 * σ ^ 2 * t)`. -/
theorem integral_sq_stochRiccati_zero_damping_sqrt_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (k₀ σ : ℝ) (t : ℝ≥0) :
    ∫ ω, (stochRiccatiExact k₀ (Real.sqrt 2 * σ) 0 B t ω) ^ 2 ∂P =
      k₀ ^ 2 * Real.exp (4 * σ ^ 2 * (t : ℝ)) := by
  rw [integral_sq_stochRiccati_zero_damping hB, show (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 from by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]]; ring_nf

/-- Joint two-time exponential moment $\mathbb{E}[e^{a B_t + b B_s}]$ for `s ≤ t`. -/
theorem integral_exp_add_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (a b : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, Real.exp (a * B t ω + b * B s ω) ∂P =
      Real.exp (a ^ 2 * ((t : ℝ) - s) / 2 + (a + b) ^ 2 * (s : ℝ) / 2) := by
  have hind : IndepFun (fun ω ↦ Real.exp (a * (B (s + (t - s)) ω - B s ω)))
      (fun ω ↦ Real.exp ((a + b) * B s ω)) P :=
    (hB.indepFun_shift s).comp
      (measurable_exp.comp (measurable_const.mul (measurable_pi_apply (t - s))))
      (measurable_exp.comp
        (measurable_const.mul (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s))))
  have hsplit : (fun ω ↦ Real.exp (a * B t ω + b * B s ω)) =
      fun ω ↦ Real.exp (a * (B (s + (t - s)) ω - B s ω)) * Real.exp ((a + b) * B s ω) := by
    ext ω; rw [add_tsub_cancel_of_le hst, ← Real.exp_add]; ring_nf
  rw [hsplit, hind.integral_fun_mul_eq_mul_integral
      (measurable_exp.comp_aemeasurable
        (((hB.shift s).aemeasurable (t - s)).const_mul a)).aestronglyMeasurable
      (measurable_exp.comp_aemeasurable
        ((hB.aemeasurable s).const_mul (a + b))).aestronglyMeasurable,
    integral_exp_mul_brownian (hB.shift s) a (t - s), integral_exp_mul_brownian hB (a + b) s,
    ← Real.exp_add, NNReal.coe_sub hst]

private theorem aestronglyMeasurable_uncurry_of_continuous_of_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {u : ℝ → Ω → ℝ}
    (hu_cont : ∀ ω, Continuous (fun s ↦ u s ω)) (hu_meas : ∀ s, AEStronglyMeasurable (u s) P) :
    AEStronglyMeasurable (Function.uncurry u) (μ.prod P) := by
  let t_sf : ℕ → SimpleFunc ℝ ℝ :=
    (stronglyMeasurable_id : StronglyMeasurable (id : ℝ → ℝ)).approx
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n (p : ℝ × Ω) ↦ u (t_sf n p.1) p.2) (fun n ↦ ?_)
    (Filter.Eventually.of_forall fun ⟨s, ω⟩ ↦ ((hu_cont ω).tendsto s).comp
      ((stronglyMeasurable_id : StronglyMeasurable (id : ℝ → ℝ)).tendsto_approx s))
  have hsum : (fun p : ℝ × Ω ↦ u (t_sf n p.1) p.2) = ∑ r ∈ (t_sf n).range,
      fun p : ℝ × Ω ↦ (if t_sf n p.1 = r then (1 : ℝ) else 0) * u r p.2 := by
    ext ⟨s, ω⟩; have hs : t_sf n s ∈ (t_sf n).range := SimpleFunc.mem_range_self (t_sf n) s
    simp only [Finset.sum_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
  rw [hsum]; refine Finset.aestronglyMeasurable_sum _ fun r _ ↦ ?_
  exact (Measurable.ite (((t_sf n).measurable.comp measurable_fst) (measurableSet_singleton r))
    measurable_const measurable_const).aestronglyMeasurable.mul (hu_meas r).comp_snd

private theorem integrable_prod_exp_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) (a b : ℝ) (t : ℝ≥0) :
    Integrable (Function.uncurry fun s ω ↦ Real.exp (a * B t ω + b * B s.toNNReal ω))
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  let f : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (a * B t ω + b * B s.toNNReal ω)
  have hf_cont : ∀ ω, Continuous (fun s ↦ f s ω) := fun ω ↦ Real.continuous_exp.comp
    (continuous_const.add (continuous_const.mul ((hcont ω).comp continuous_real_toNNReal)))
  have hf_meas : ∀ s, AEStronglyMeasurable (f s) P := fun s ↦
    (measurable_exp.comp_aemeasurable (((hB.aemeasurable t).const_mul a).add
      ((hB.aemeasurable s.toNNReal).const_mul b))).aestronglyMeasurable
  rw [integrable_prod_iff
    (aestronglyMeasurable_uncurry_of_continuous_of_aestronglyMeasurable hf_cont hf_meas)]
  refine ⟨Filter.Eventually.of_forall fun s ↦ ?_, ?_⟩
  · refine ((hB.integrable_exp_mul_eval (2 * a) t).add
      (hB.integrable_exp_mul_eval (2 * b) s.toNNReal)).mono' (hf_meas s)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [Function.uncurry, f]; rw [abs_of_pos (Real.exp_pos _), Real.exp_add]
    have hpow (x y : ℝ) : Real.exp (x * y) ^ 2 = Real.exp (2 * x * y) := by
      rw [← Real.exp_nat_mul]; ring_nf
    nlinarith [sq_nonneg (Real.exp (a * B t ω) - Real.exp (b * B s.toNNReal ω)),
      hpow a (B t ω), hpow b (B s.toNNReal ω)]
  · refine ((by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (a ^ 2 * ((t : ℝ) - s) / 2 + (a + b) ^ 2 * s / 2)).continuousOn.integrableOn_Icc
      (μ := volume) |>.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioc
    dsimp [Function.uncurry, f]; simp_rw [abs_of_pos (Real.exp_pos _)]
    rw [integral_exp_add_brownian hB a b (Real.toNNReal_le_iff_le_coe.mpr hs.2),
      Real.coe_toNNReal s hs.1.le]

private theorem intervalIntegral_sq_le {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hg : Continuous g) :
    (∫ s in (0 : ℝ)..t, g s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, (g s) ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let lam : ℝ := (∫ s in (0 : ℝ)..t, g s) / t
  have hquad : 0 ≤ ∫ s in (0 : ℝ)..t, (g s - lam) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
  have hg2 : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 t :=
    (hg.pow 2).intervalIntegrable 0 t
  have hgl : IntervalIntegrable (fun s ↦ 2 * lam * g s) volume 0 t :=
    (hg.intervalIntegrable 0 t).const_mul (2 * lam)
  rw [show (fun s ↦ (g s - lam) ^ 2) = fun s ↦ (g s) ^ 2 - 2 * lam * g s + lam ^ 2 from by
        ext s; ring,
    intervalIntegral.integral_add (hg2.sub hgl) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2 hgl, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hquad
  have hdiv : lam * t = ∫ s in (0 : ℝ)..t, g s := div_mul_cancel₀ _ ht_pos.ne'
  nlinarith [sq_nonneg lam, hdiv]

private theorem intervalIntegral_exp_affine (c₀ : ℝ) {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (c₀ + c₁ * s) = (Real.exp (c₀ + c₁ * t) - Real.exp c₀) / c₁ := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ Real.exp (c₀ + c₁ * x) / c₁) (Real.exp (c₀ + c₁ * s)) s := fun s _ ↦ by
    convert (((hasDerivAt_id' s).const_mul c₁).const_add c₀).exp.div_const c₁ using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (c₀ + c₁ * s)).intervalIntegrable 0 t)]
  simp only [mul_zero, add_zero]; ring

private theorem integral_int_exp_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) (a b : ℝ) (t : ℝ≥0) :
    ∫ ω, Real.exp (a * B t ω) *
        (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (b * B s.toNNReal ω)) ∂P =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (a ^ 2 * ((t : ℝ) - s) / 2 + (a + b) ^ 2 * s / 2) := by
  have hint_prod : Integrable
      (Function.uncurry fun s ω ↦ Real.exp (a * B t ω + b * B s.toNNReal ω))
      ((volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))).prod P) := by
    rw [Set.uIoc_of_le t.coe_nonneg]; exact integrable_prod_exp_brownian hB hcont a b t
  have hmul : (fun ω ↦ Real.exp (a * B t ω) *
        (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (b * B s.toNNReal ω))) =
      fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (a * B t ω + b * B s.toNNReal ω) := by
    ext ω; rw [← intervalIntegral.integral_const_mul]; congr 1 with s; rw [← Real.exp_add]
  rw [hmul, ← intervalIntegral_integral_swap hint_prod,
    intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [integral_exp_add_brownian hB a b (Real.toNNReal_le_iff_le_coe.mpr hs.2),
    Real.coe_toNNReal s hs.1.le]

/-- Exact Fubini evaluation of $\mathbb{E}[e^{2c B_t} \int_0^t e^{c B_s}\,ds]$. -/
theorem integral_int_exp_cross_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) (c : ℝ) (t : ℝ≥0) :
    ∫ ω, Real.exp (2 * c * B t ω) *
        (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)) ∂P =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * c ^ 2 * (t : ℝ) + (5 / 2 : ℝ) * c ^ 2 * s) := by
  rw [integral_int_exp_brownian hB hcont (2 * c) c t]
  congr 1 with s; congr 1; ring

/-- Closed-form evaluation of `integral_int_exp_cross_brownian` when `c ≠ 0`. -/
theorem integral_int_exp_cross_brownian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) {c : ℝ} (hc : c ≠ 0) (t : ℝ≥0) :
    ∫ ω, Real.exp (2 * c * B t ω) *
        (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)) ∂P =
      Real.exp (2 * c ^ 2 * (t : ℝ)) * (2 / (5 * c ^ 2)) *
        (Real.exp ((5 / 2 : ℝ) * c ^ 2 * (t : ℝ)) - 1) := by
  rw [integral_int_exp_cross_brownian hB hcont c t,
    intervalIntegral_exp_affine (2 * c ^ 2 * (t : ℝ))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)), Real.exp_add]
  field_simp

private theorem integrable_exp_mul_int_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) (a b : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (a * B t ω) *
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (b * B s.toNNReal ω)) P := by
  rw [show (fun ω ↦ Real.exp (a * B t ω) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (b * B s.toNNReal ω)) =
        fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (a * B t ω + b * B s.toNNReal ω) from by
      ext ω; rw [← intervalIntegral.integral_of_le t.coe_nonneg,
        ← intervalIntegral.integral_const_mul]
      congr 1 with s; rw [← Real.exp_add]]
  exact (integrable_prod_exp_brownian hB hcont a b t).integral_prod_right

private theorem integrable_exp_mul_sq_int_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) (c : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (2 * c * B t ω) *
        (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)) ^ 2) P := by
  let J : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)
  have hJ_meas : AEStronglyMeasurable J P := by
    rw [show J = fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (c * B s.toNNReal ω) from
      funext fun ω ↦ intervalIntegral.integral_of_le t.coe_nonneg]
    exact (aestronglyMeasurable_uncurry_of_continuous_of_aestronglyMeasurable
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
      (fun ω ↦ Real.continuous_exp.comp
        (continuous_const.mul ((hcont ω).comp continuous_real_toNNReal)))
      (fun s ↦ (measurable_exp.comp_aemeasurable
        ((hB.aemeasurable s.toNNReal).const_mul c)).aestronglyMeasurable)).prod_swap
      |>.integral_prod_right'
  refine ((integrable_exp_mul_int_exp hB hcont (2 * c) (2 * c) t).const_mul (t : ℝ)).mono'
    (((measurable_exp.comp_aemeasurable
      ((hB.aemeasurable t).const_mul (2 * c))).aestronglyMeasurable).mul (hJ_meas.pow 2))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hcs := intervalIntegral_sq_le (g := fun s : ℝ ↦ Real.exp (c * B s.toNNReal ω))
    t.coe_nonneg (Real.continuous_exp.comp (continuous_const.mul ((hcont ω).comp
      continuous_real_toNNReal)))
  rw [show (fun s : ℝ ↦ Real.exp (c * B s.toNNReal ω) ^ 2) =
      fun s : ℝ ↦ Real.exp ((2 * c) * B s.toNNReal ω) from by
    ext s; rw [← Real.exp_nat_mul]; ring_nf] at hcs
  nlinarith [Real.exp_pos (2 * c * B t ω)]

/-- Exact second moment of `stochRiccatiApprox`: linear-in-`β` coefficient
`-(16 / 25) * (β * k₀ / c ^ 2) * (exp ((5 / 2) * c ^ 2 * t) - 1)` plus `O(β ^ 2)` remainder. -/
theorem integral_sq_stochRiccatiApprox_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) (k₀ : ℝ) {c : ℝ} (hc : c ≠ 0)
    (β : ℝ) (t : ℝ≥0) :
    ∫ ω, (stochRiccatiApprox k₀ c β B t ω) ^ 2 ∂P =
      k₀ ^ 2 * Real.exp (2 * c ^ 2 * (t : ℝ)) *
        (1 - (16 / 25 : ℝ) * (β * k₀ / c ^ 2) *
          (Real.exp ((5 / 2 : ℝ) * c ^ 2 * (t : ℝ)) - 1)) +
      (16 / 25 : ℝ) * β ^ 2 * k₀ ^ 4 *
        ∫ ω, Real.exp (2 * c * B t ω) *
          (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)) ^ 2 ∂P := by
  let J : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * B s.toNNReal ω)
  let T₀ : Ω → ℝ := fun ω ↦ k₀ ^ 2 * Real.exp ((2 * c) * B t ω)
  let T₁ : Ω → ℝ := fun ω ↦ (8 / 5 : ℝ) * β * k₀ ^ 3 * (Real.exp (2 * c * B t ω) * J ω)
  let T₂ : Ω → ℝ := fun ω ↦ (16 / 25 : ℝ) * β ^ 2 * k₀ ^ 4 * (Real.exp (2 * c * B t ω) * J ω ^ 2)
  have hT₀ : Integrable T₀ P := (hB.integrable_exp_mul_eval (2 * c) t).const_mul _
  have hT₁ : Integrable T₁ P := (integrable_exp_mul_int_exp hB hcont (2 * c) c t).const_mul _
  have hT₂ : Integrable T₂ P := (integrable_exp_mul_sq_int_exp hB hcont c t).const_mul _
  have hexpand :
      (fun ω ↦ (stochRiccatiApprox k₀ c β B t ω) ^ 2) = fun ω ↦ (T₀ ω - T₁ ω) + T₂ ω := by
    ext ω; simp only [stochRiccatiApprox_apply, T₀, T₁, T₂, J]
    have hexp : Real.exp (c * B t ω) ^ 2 = Real.exp (2 * c * B t ω) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linear_combination k₀ ^ 2 * (1 - 4 / 5 * β * k₀ * J ω) ^ 2 * hexp
  rw [hexpand, integral_add (f := fun ω ↦ T₀ ω - T₁ ω) (g := T₂) (hT₀.sub hT₁) hT₂,
    integral_sub (f := T₀) (g := T₁) hT₀ hT₁]
  dsimp only [T₀, T₁, T₂, J]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_brownian hB (2 * c) t, integral_int_exp_cross_brownian_eq hB hcont hc t,
    show (2 * c) ^ 2 * (t : ℝ) / 2 = 2 * c ^ 2 * (t : ℝ) from by ring]
  field_simp; ring

/-! ### 3. Small-Time Tangent and Repaired Moment Integral -/

/-- Exact evaluation of $\int_0^t e^{2\sigma^2 s}\,ds$ for $\sigma \ne 0$. -/
theorem integral_exp_two_sigma_sq {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * σ ^ 2 * s) =
      (Real.exp (2 * σ ^ 2 * t) - 1) / (2 * σ ^ 2) := by
  simpa only [zero_add, Real.exp_zero] using
    intervalIntegral_exp_affine 0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hσ)) t

/-- Repaired evaluation of the exponential integral $k_0^2 e^{2\sigma^2 t} (1 - \frac{4}{5}\beta
k_0 \int_0^t e^{2\sigma^2 s}\,ds)$, giving coefficient `2 / 5` rather than `4 / 5`. -/
theorem repairedPaperMomentIntegral_eq (k₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (β t : ℝ) :
    k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
        (1 - (4 / 5 : ℝ) * β * k₀ * ∫ s in (0 : ℝ)..t, Real.exp (2 * σ ^ 2 * s)) =
      k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
        (1 - (2 / 5 : ℝ) * (β * k₀ / σ ^ 2) * (Real.exp (2 * σ ^ 2 * t) - 1)) := by
  rw [integral_exp_two_sigma_sq hσ t]; field_simp; ring

private theorem hasDerivAt_moment_template (k₀ α₀ α₁ β₀ : ℝ) :
    HasDerivAt (fun t ↦ k₀ ^ 2 * Real.exp (α₀ * t) * (1 - β₀ * (Real.exp (α₁ * t) - 1)))
      (k₀ ^ 2 * (α₀ - α₁ * β₀)) 0 := by
  have h1 := ((hasDerivAt_id' 0).const_mul α₀).exp.const_mul (k₀ ^ 2)
  have h2 := (hasDerivAt_const 0 1).fun_sub
    ((((hasDerivAt_id' 0).const_mul α₁).exp.sub_const 1).const_mul β₀)
  convert h1.fun_mul h2 using 1
  simp only [mul_zero, Real.exp_zero, sub_self, mul_one]; ring

/-- `paperMomentLinear k₀ σ β` is the Maclaurin tangent line to `paperMomentApprox k₀ σ β`
at `t = 0`. -/
theorem hasDerivAt_paperMomentApprox_zero (k₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (β : ℝ) :
    HasDerivAt (paperMomentApprox k₀ σ β) (2 * k₀ ^ 2 * (σ ^ 2 - (4 / 5 : ℝ) * β * k₀)) 0 := by
  rw [paperMomentApprox_def]
  convert hasDerivAt_moment_template k₀ (2 * σ ^ 2) (2 * σ ^ 2) ((4 / 5 : ℝ) * (β * k₀ / σ ^ 2))
    using 1
  field_simp

/-- The exact first-order Gaussian expectation has the same derivative at `t = 0` as
`paperMomentApprox`. -/
theorem hasDerivAt_trueLinearMoment_zero (k₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (β : ℝ) :
    HasDerivAt
      (fun t ↦ k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
        (1 - (16 / 25 : ℝ) * (β * k₀ / σ ^ 2) * (Real.exp ((5 / 2 : ℝ) * σ ^ 2 * t) - 1)))
      (2 * k₀ ^ 2 * (σ ^ 2 - (4 / 5 : ℝ) * β * k₀)) 0 := by
  convert hasDerivAt_moment_template k₀ (2 * σ ^ 2) ((5 / 2 : ℝ) * σ ^ 2)
    ((16 / 25 : ℝ) * (β * k₀ / σ ^ 2)) using 1
  field_simp; ring

/-! ### 4. Non-Vacuity Witness and Formal Counterexamples -/

private theorem nontrivial_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) : Nontrivial Ω := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    have huniv : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ h ⟨ω⟩
    have h1 : P Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1; exact zero_ne_one h1
  have hmeas : Measurable (B 1) := fun s _ ↦ by
    rcases Set.eq_empty_or_nonempty ((B 1) ⁻¹' s) with h | ⟨ω, hω⟩
    · rw [h]; exact MeasurableSet.empty
    · have hu : (B 1) ⁻¹' s = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun ω' ↦ by rwa [Subsingleton.elim ω' ω]
      rw [hu]; exact MeasurableSet.univ
  have hpre : (B 1) ⁻¹' {B 1 ω₀} = Set.univ := by ext ω; simp [Subsingleton.elim ω ω₀]
  have hmap : P.map (B 1) {B 1 ω₀} = 1 := by
    rw [Measure.map_apply hmeas (measurableSet_singleton _), hpre, measure_univ]
  rw [(hB.hasLaw_eval 1).map_eq,
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)] at hmap
  exact zero_ne_one hmap

/-- Non-vacuity witness instantiating `exists_standard_brownian_motion`. -/
theorem stochMoments_nonvacuous_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (B : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsBrownianReal Ω mΩ B P ∧
      (∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω)) := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hcont, _⟩ := ProbabilityTheory.exists_standard_brownian_motion
  exact ⟨Ω, mΩ, P, hP, B, nontrivial_of_isPreBrownianReal hB.toIsPreBrownianReal, hB, hcont⟩

/-- Disproof of equating the literal factorized exponential integral directly to
`paperMomentApprox k₀ σ β t` when `k₀ ≠ 0`, `σ ≠ 0`, `β ≠ 0`, and `0 < t`. -/
theorem not_integral_exp_two_sigma_sq_eq_paper {k₀ σ β t : ℝ}
    (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) (hβ : β ≠ 0) (ht : 0 < t) :
    k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
        (1 - (4 / 5 : ℝ) * β * k₀ * ∫ s in (0 : ℝ)..t, Real.exp (2 * σ ^ 2 * s)) ≠
      paperMomentApprox k₀ σ β t := by
  rw [repairedPaperMomentIntegral_eq k₀ hσ β t, paperMomentApprox_apply]; intro heq
  have hexp_gt : 1 < Real.exp (2 * σ ^ 2 * t) :=
    Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hσ)) ht)
  have hdiff : k₀ ^ 2 * Real.exp (2 * σ ^ 2 * t) *
      ((2 / 5 : ℝ) * (β * k₀ / σ ^ 2) * (Real.exp (2 * σ ^ 2 * t) - 1)) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hk₀) (Real.exp_pos _).ne')
    (mul_ne_zero (mul_ne_zero (by norm_num)
      (div_ne_zero (mul_ne_zero hβ hk₀) (pow_ne_zero 2 hσ)))
      (sub_ne_zero.mpr hexp_gt.ne')) hdiff

/-- Strict inequality: the true second moment of `stochRiccatiApprox` is strictly smaller than
`paperMomentApprox` at `k₀ = 1, σ = 1, t = 1, β = 1 / 1000`. -/
theorem expectation_stochRiccatiApprox_lt_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) :
    ∫ ω, (stochRiccatiApprox 1 1 (1 / 1000 : ℝ) B 1 ω) ^ 2 ∂P <
      paperMomentApprox 1 1 (1 / 1000 : ℝ) 1 := by
  rw [integral_sq_stochRiccatiApprox_eq hB hcont 1 one_ne_zero (1 / 1000 : ℝ) 1,
    paperMomentApprox_apply]
  have hI2_le :
      ∫ ω, Real.exp (2 * 1 * B 1 ω) *
          (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ), Real.exp (1 * B s.toNNReal ω)) ^ 2 ∂P ≤
        Real.exp 2 * Real.exp 6 := by
    refine (integral_mono (integrable_exp_mul_sq_int_exp hB hcont 1 1)
      (integrable_exp_mul_int_exp hB hcont (2 * 1) 2 1) fun ω ↦ ?_).trans ?_
    · have hcs := intervalIntegral_sq_le (g := fun s : ℝ ↦ Real.exp (1 * B s.toNNReal ω))
        zero_le_one (Real.continuous_exp.comp
          (continuous_const.mul ((hcont ω).comp continuous_real_toNNReal)))
      rw [show (fun s : ℝ ↦ Real.exp (1 * B s.toNNReal ω) ^ 2) =
          fun s : ℝ ↦ Real.exp (2 * B s.toNNReal ω) from by
        ext s; rw [← Real.exp_nat_mul]; ring_nf] at hcs
      simpa only [NNReal.coe_one] using mul_le_mul_of_nonneg_left
        (hcs.trans_eq (one_mul _)) (Real.exp_pos (2 * 1 * B 1 ω)).le
    · rw [integral_int_exp_brownian hB hcont (2 * 1) 2 1, NNReal.coe_one,
        show Real.exp 2 * Real.exp 6 = Real.exp 8 from by rw [← Real.exp_add]; norm_num]
      have hle := intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp
          ((2 * 1) ^ 2 * (1 - s) / 2 + (2 * 1 + 2) ^ 2 * s / 2)).intervalIntegrable 0 1)
        (intervalIntegrable_const (c := Real.exp 8) (μ := volume))
        fun s hs ↦ Real.exp_le_exp.mpr (by linarith [hs.1, hs.2])
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hle
  have he_lt : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_lt : Real.exp 2 < (2.72 : ℝ) ^ 2 := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 from by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by norm_num)
  have he6_lt : Real.exp 6 < (2.72 : ℝ) ^ 6 := by
    rw [show Real.exp 6 = Real.exp 1 ^ 6 from by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by norm_num)
  have he_half_gt : (1.64 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have he52_gt : (1.64 : ℝ) ^ 5 < Real.exp (5 / 2 : ℝ) := by
    rw [show Real.exp (5 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 5 from by
      rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ he_half_gt (by norm_num) (by norm_num)
  norm_num [NNReal.coe_one] at hI2_le ⊢; nlinarith [Real.exp_pos 2]

/-- Formal refutation of equating the true damped second moment of `stochRiccatiApprox` to
`paperMomentApprox` at `k₀ = 1, σ = 1, t = 1, β = 1 / 1000`. -/
theorem not_expectation_stochRiccatiApprox_eq_paper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (fun u ↦ B u ω)) :
    ∫ ω, (stochRiccatiApprox 1 1 (1 / 1000 : ℝ) B 1 ω) ^ 2 ∂P ≠
      paperMomentApprox 1 1 (1 / 1000 : ℝ) 1 :=
  (expectation_stochRiccatiApprox_lt_paper hB hcont).ne

/-- Under `c = √2 * σ`, even at `β = 0` the exact second moment differs from
`paperMomentApprox k₀ σ 0 t` whenever `k₀ ≠ 0`, `σ ≠ 0`, and `t > 0`. -/
theorem not_expectation_sqrt_two_zero_damping_eq_paper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {k₀ σ : ℝ} (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (stochRiccatiExact k₀ (Real.sqrt 2 * σ) 0 B t ω) ^ 2 ∂P ≠
      paperMomentApprox k₀ σ 0 (t : ℝ) := by
  rw [integral_sq_stochRiccati_zero_damping_sqrt_two hB k₀ σ t, paperMomentApprox_apply]
  simp only [zero_mul, mul_zero, zero_div, sub_zero, mul_one]; intro heq
  have harg := Real.exp_injective (mul_left_cancel₀ (pow_ne_zero 2 hk₀) heq)
  nlinarith [sq_pos_of_ne_zero hσ, (show (0 : ℝ) < (t : ℝ) from ht)]

/-- Strict inequality between `paperMomentLinear k₀ σ 0 t` and `paperMomentApprox k₀ σ 0 t` for
`k₀ ≠ 0`, `σ ≠ 0`, and `0 < t`. -/
theorem not_paperMomentLinear_eq_paperMomentApprox {k₀ σ t : ℝ}
    (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) (ht : 0 < t) :
    paperMomentLinear k₀ σ 0 t < paperMomentApprox k₀ σ 0 t := by
  rw [paperMomentLinear_apply, paperMomentApprox_apply]
  simp only [zero_mul, mul_zero, sub_zero, zero_div, mul_one]
  have h : 2 * σ ^ 2 * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)) ht.ne'
  exact mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp h]) (sq_pos_of_ne_zero hk₀)

end Papers.arxiv_2601_16854
