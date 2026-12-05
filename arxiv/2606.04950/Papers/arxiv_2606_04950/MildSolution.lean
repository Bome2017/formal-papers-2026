module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "The
   Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise
   perturbation", arXiv:2606.04950, https://arxiv.org/abs/2606.04950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04950.GaussianSeries
public import Papers.arxiv_2606_04950.HermitePropagator

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Mild Random-Field Solution and Main Existence-Uniqueness Theorem

This module formalizes under standard Lean axioms the mild random-field theory for the
stochastic Tricomi Cauchy problem on the hyperbolic half-plane `[0, ∞) × ℝ` driven by additive
space-time Gaussian white noise:

1. **Propagator variance integrability and strict positivity**: integrability of
   `ρ ↦ ∫ s in 0..t, (C(t, s, ρ)) ^ 2` on `(0, ∞)` (and its even extension in `|ξ|` on `ℝ`) via
   the `O(ρ ^ (-4 / 3))` high-frequency decay bound, together with strict positivity for `t > 0`
   via continuity at `ρ = 0` where `∫ s in 0..t, (t - s) ^ 2 = t ^ 3 / 3`.
2. **Spatial and double Parseval identities**: spatial Hermite Parseval formulas over `L²(ℝ; ℂ)`
   and combined space-time Parseval formulas over `ℕ × ℕ` for the mode coefficients
   `tricomiModeCoeff (ψ m) n t x`, polarized spatial covariances, and temporal increments.
3. **Finite-rank approximations and mild random-field existence, uniqueness, and moments**:
   the finite-rank noise `tricomiApproxNoise`, classical approximation `tricomiApproxSolution`,
   mild solution predicate `IsTricomiMildSolution`, and canonical series `tricomiMildSolution`,
   proving existence, `P`-a.e. uniqueness, joint Gaussianity, `L²(P)` and `P`-almost sure
   convergence, zero mean, exact second moment/variance (with corrected `1 / π` prefactor),
   spatial covariance, and temporal-increment second-moment decomposition.
4. **Prefactor variance disproof**: proof that the literal `(2π) ^ (-1)` mode prefactor has
   variance `(1 / (2 * π ^ 2)) * ∫_0^∞ ∫_0^t |C(t, s, ρ)| ^ 2 ds dρ`, solves the rescaled noise
   equation driven by `(2π) ^ (-1 / 2) W`, and fails `IsTricomiMildSolution` for unit white noise.

## Main declarations

- `Papers.arxiv_2606_04950.integrableOn_integral_sq_tricomiPropagator`,
  `Papers.arxiv_2606_04950.integrable_integral_sq_tricomiPropagator_abs`,
  `Papers.arxiv_2606_04950.integral_integral_sq_tricomiPropagator_abs`, and
  `Papers.arxiv_2606_04950.integral_integral_sq_tricomiPropagator_pos`.
- `Papers.arxiv_2606_04950.summable_sq_tricomiModeCoeff`,
  `Papers.arxiv_2606_04950.tsum_sq_tricomiModeCoeff`,
  `Papers.arxiv_2606_04950.tsum_mul_tricomiModeCoeff`, and
  `Papers.arxiv_2606_04950.tsum_sq_sub_tricomiModeCoeff_time`.
- `Papers.arxiv_2606_04950.tricomiApproxNoise`,
  `Papers.arxiv_2606_04950.tricomiApproxSolution`,
  `Papers.arxiv_2606_04950.IsTricomiMildSolution`, and
  `Papers.arxiv_2606_04950.tricomiMildSolution`.
- `Papers.arxiv_2606_04950.isTricomiMildSolution_tricomiMildSolution`,
  `Papers.arxiv_2606_04950.eq_ae_tricomiMildSolution_of_isTricomiMildSolution`,
  `Papers.arxiv_2606_04950.isGaussianProcess_tricomiMildSolution`,
  `Papers.arxiv_2606_04950.tendsto_eLpNorm_tricomiApproxSolution`,
  `Papers.arxiv_2606_04950.ae_tendsto_tricomiApproxSolution`,
  `Papers.arxiv_2606_04950.variance_tricomiMildSolution`,
  `Papers.arxiv_2606_04950.covariance_tricomiMildSolution_space`, and
  `Papers.arxiv_2606_04950.integral_sq_sub_tricomiMildSolution_time`.
- `Papers.arxiv_2606_04950.tricomiMildSolutionLiteral`,
  `Papers.arxiv_2606_04950.variance_tricomiMildSolutionLiteral`, and
  `Papers.arxiv_2606_04950.not_isTricomiMildSolution_tricomiMildSolutionLiteral`.

## Source correspondence

- `arXiv:2606.04950v1`, Section 1 (`\eqref{serie}`, `\eqref{1bis_N}`, `Theorem \ref{main theorem}`,
  `\eqref{solution series}`, `\eqref{norma}`, `\eqref{cov}`, lines 246–306).
- `arXiv:2606.04950v1`, Section 2 (`\eqref{data}`, `\eqref{U_N}`, `\eqref{z}`, lines 339–421).
- `arXiv:2606.04950v1`, Section 3 (covariance derivation, lines 435–451).
- `arXiv:2606.04950v1`, Section 4 (`\eqref{eq:variance-split}`, lines 949–961).

## Formalization Notes

- Under the paper's unnormalized spatial Fourier transform
  `f̂(ξ) = ∫_ℝ e^{-i ξ x} f(x) dx` (line 194), the unit-`L²(ℝ)` Hermite eigenfunction relation
  carries a `√(2π)` factor (`spatialFourier_hermiteFunction`), so the true mode coefficients of the
  mild solution carry `(2π) ^ (-1 / 2)` rather than `(2π) ^ (-1)`. Squaring `(2π) ^ (-1 / 2)`
  multiplies the Parseval integral by `1 / (2π)` (hence `1 / π` on `(0, ∞)` after folding evenness)
  rather than `1 / (4π ^ 2)` (`1 / (2π ^ 2)` on `(0, ∞)` in `\eqref{norma}`, `\eqref{cov}`, and
  `\eqref{eq:variance-split}`). Using the literal `(2π) ^ (-1)` prefactor produces the mild
  solution for rescaled noise `(2π) ^ (-1 / 2) W` and fails `IsTricomiMildSolution` for unit white
  noise (`not_isTricomiMildSolution_tricomiMildSolutionLiteral`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology Interval

namespace Papers.arxiv_2606_04950

/-! ### 1. Integrability and strict positivity of the propagator variance integral -/

private lemma integrable_comp_abs_of_integrableOn_Ioi {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Integrable (fun ξ : ℝ ↦ f |ξ|) volume := by
  have hf_pos : IntegrableOn (fun ξ : ℝ ↦ f |ξ|) (Ioi (0 : ℝ)) :=
    hf.congr_fun (fun ξ hξ ↦ by rw [abs_of_pos hξ]) measurableSet_Ioi
  have hf_neg : IntegrableOn (fun ξ : ℝ ↦ f |ξ|) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hm : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [hm.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf_pos
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hf_neg.union hf_pos

private lemma continuous_tricomiPropagator_swap_abs (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ tricomiPropagator t p.2 |p.1|) :=
  continuous_tricomiPropagator_uncurry.comp
    ((continuous_const (y := t)).prodMk (continuous_snd.prodMk continuous_fst))

private lemma continuous_integral_sq_tricomiPropagator_abs (t : ℝ) :
    Continuous (fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ|) ^ 2) := by
  have hcont : Continuous (Function.uncurry fun ξ s : ℝ ↦ (tricomiPropagator t s |ξ|) ^ 2) :=
    (continuous_pow 2).comp (continuous_tricomiPropagator_swap_abs t)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
    (f := fun ξ s ↦ (tricomiPropagator t s |ξ|) ^ 2) hcont continuous_const

/-- Continuous dependence on `ρ ∈ [0, ∞)` of the time-integrated squared propagator
`∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem continuousOn_integral_sq_tricomiPropagator (t : ℝ) :
    ContinuousOn (fun ρ : ℝ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2) (Ici (0 : ℝ)) := by
  refine (continuous_integral_sq_tricomiPropagator_abs t).continuousOn.congr fun ρ hρ ↦ ?_
  dsimp only
  rw [abs_of_nonneg hρ]

/-- At zero frequency `ρ = 0`, `∫ s in 0..t, (tricomiPropagator t s 0) ^ 2 = t ^ 3 / 3`. -/
theorem integral_sq_tricomiPropagator_zero (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (tricomiPropagator t s 0) ^ 2 = t ^ 3 / 3 := by
  simp_rw [tricomiPropagator_zero_right]
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ -(t - r) ^ 3 / 3) ((t - s) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    exact (((h1.pow 3).neg).div_const 3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 t)]
  ring

private lemma sq_tricomiPropagator_le_rpow {t s ρ M : ℝ}
    (hAiry : ∀ y : ℝ, 0 ≤ y → |Real.airyAi (-y)| ≤ M ∧ |Real.airyBi (-y)| ≤ M)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hs : 0 ≤ s) (hρ : 0 < ρ) :
    (tricomiPropagator t s ρ) ^ 2 ≤ (2 * Real.pi * M ^ 2) ^ 2 * ρ ^ (-4 / 3 : ℝ) := by
  set a : ℝ := ρ ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ _
  have hcross : |Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
      Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))| ≤ 2 * M ^ 2 := by
    have htri := abs_sub (Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)))
      (Real.airyAi (-(a * t)) * Real.airyBi (-(a * s)))
    rw [abs_mul, abs_mul] at htri
    have h1 := mul_le_mul (hAiry (a * t) (mul_nonneg ha_pos.le ht)).2
      (hAiry (a * s) (mul_nonneg ha_pos.le hs)).1 (abs_nonneg _) hM
    have h2 := mul_le_mul (hAiry (a * t) (mul_nonneg ha_pos.le ht)).1
      (hAiry (a * s) (mul_nonneg ha_pos.le hs)).2 (abs_nonneg _) hM
    linarith [show M * M + M * M = 2 * M ^ 2 by ring]
  have habs : |tricomiPropagator t s ρ| ≤ (2 * Real.pi * M ^ 2) * a⁻¹ := by
    rw [tricomiPropagator_of_pos hρ, abs_mul, abs_neg,
      abs_of_pos (div_pos Real.pi_pos ha_pos), div_eq_mul_inv]
    calc Real.pi * a⁻¹ * |Real.airyBi (-(a * t)) * Real.airyAi (-(a * s)) -
            Real.airyAi (-(a * t)) * Real.airyBi (-(a * s))|
      _ ≤ Real.pi * a⁻¹ * (2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (2 * Real.pi * M ^ 2) * a⁻¹ := by ring
  have hsq : (tricomiPropagator t s ρ) ^ 2 ≤ ((2 * Real.pi * M ^ 2) * a⁻¹) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have ha_inv_sq : (a⁻¹) ^ 2 = ρ ^ (-4 / 3 : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_neg hρ.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ.le]
    congr 1; norm_num
  calc (tricomiPropagator t s ρ) ^ 2
    _ ≤ (2 * Real.pi * M ^ 2) ^ 2 * (a⁻¹) ^ 2 := by linarith [mul_pow (2 * Real.pi * M ^ 2) a⁻¹ 2]
    _ = (2 * Real.pi * M ^ 2) ^ 2 * ρ ^ (-4 / 3 : ℝ) := by rw [ha_inv_sq]

/-- **Integrability on `(0, ∞)` of the time-integrated squared Tricomi propagator**: for every
`t ≥ 0`, `ρ ↦ ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2` is integrable on `(0, ∞)`. -/
theorem integrableOn_integral_sq_tricomiPropagator {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun ρ : ℝ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2) (Ioi (0 : ℝ)) := by
  let K : ℝ → ℝ := fun ρ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2
  have h_low : IntegrableOn K (Ioc (0 : ℝ) 1) := by
    refine ((continuous_integral_sq_tricomiPropagator_abs t).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioc
    dsimp only [K]
    rw [abs_of_pos hρ.1]
  obtain ⟨M, hM, hAiry⟩ := exists_abs_airyAi_airyBi_neg_le
  have h_high : IntegrableOn K (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn
        (fun ρ : ℝ ↦ (t * (2 * Real.pi * M ^ 2) ^ 2) * ρ ^ (-4 / 3 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 / 3 : ℝ) < -1) zero_lt_one).const_mul _
    have hmeas : AEStronglyMeasurable K (volume.restrict (Ioi (1 : ℝ))) :=
      ((continuousOn_integral_sq_tricomiPropagator t).mono
        (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
    have hK_nn : 0 ≤ K ρ := intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hK_nn]
    have hpt : ∀ s ∈ Ι (0 : ℝ) t,
        ‖(tricomiPropagator t s ρ) ^ 2‖ ≤ (2 * Real.pi * M ^ 2) ^ 2 * ρ ^ (-4 / 3 : ℝ) := by
      intro s hs
      rw [uIoc_of_le ht] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_tricomiPropagator_le_rpow hAiry hM.le ht hs.1.le hρ_pos
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg hK_nn, sub_zero, abs_of_nonneg ht] at hnorm
    linarith
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h_low.union h_high

/-- **Integrability on `ℝ` of the even frequency kernel**
`ξ ↦ ∫ s in 0..t, (tricomiPropagator t s |ξ|) ^ 2` for `t ≥ 0`. -/
theorem integrable_integral_sq_tricomiPropagator_abs {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ|) ^ 2) volume :=
  integrable_comp_abs_of_integrableOn_Ioi (integrableOn_integral_sq_tricomiPropagator ht)

/-- Evenness folding identity relating the full-line frequency integral of
`∫ s in 0..t, (tricomiPropagator t s |ξ|) ^ 2` to twice the half-line integral over `(0, ∞)`. -/
theorem integral_integral_sq_tricomiPropagator_abs (t : ℝ) :
    (∫ ξ : ℝ, ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ|) ^ 2) =
      2 * ∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 :=
  integral_comp_abs (f := fun ρ : ℝ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2)

/-- **Strict positivity of the Tricomi variance integral**: for every `t > 0`,
`0 < ∫ ρ in Ioi 0, ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem integral_integral_sq_tricomiPropagator_pos {t : ℝ} (ht : 0 < t) :
    0 < ∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  let K : ℝ → ℝ := fun ρ ↦ ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2
  have hK0 : K 0 = t ^ 3 / 3 := integral_sq_tricomiPropagator_zero t
  have hpos0 : 0 < t ^ 3 / 6 := by positivity
  have hcont0 : ContinuousAt (fun ξ : ℝ ↦ K |ξ|) 0 :=
    (continuous_integral_sq_tricomiPropagator_abs t).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont0 (t ^ 3 / 6) hpos0
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  have hsub_bd : ∀ ρ ∈ Ioc (0 : ℝ) η, t ^ 3 / 6 ≤ K ρ := by
    intro ρ hρ
    have hdist : dist ρ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρ.1]
      exact hρ.2.trans_lt (half_lt_self hδ)
    have hnear := hball hdist
    rw [abs_zero, hK0, abs_of_pos hρ.1, Real.dist_eq, abs_lt] at hnear
    linarith [hnear.1]
  have hK_int : IntegrableOn K (Ioi (0 : ℝ)) := integrableOn_integral_sq_tricomiPropagator ht.le
  have hmono1 : ∫ ρ in Ioc (0 : ℝ) η, K ρ ≤ ∫ ρ in Ioi (0 : ℝ), K ρ :=
    setIntegral_mono_set hK_int
      (.of_forall fun ρ ↦ intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _)
      (.of_forall fun _ hρ ↦ hρ.1)
  have hmono2 : ∫ _ in Ioc (0 : ℝ) η, (t ^ 3 / 6 : ℝ) ≤ ∫ ρ in Ioc (0 : ℝ) η, K ρ :=
    setIntegral_mono_on (integrableOn_const (hs := by simp))
      (hK_int.mono_set fun _ hρ ↦ hρ.1) measurableSet_Ioc hsub_bd
  have hconst_int : ∫ _ in Ioc (0 : ℝ) η, (t ^ 3 / 6 : ℝ) = η * (t ^ 3 / 6) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hη.le, smul_eq_mul, sub_zero]
  linarith [mul_pos hη hpos0]

/-- Integrability on `(0, ∞)` of the first temporal-increment propagator kernel
`ρ ↦ ∫ r in 0..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2` for `0 ≤ s ≤ t`. -/
theorem integrableOn_integral_sq_sub_tricomiPropagator {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn
      (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2)
      (Ioi (0 : ℝ)) := by
  have ht : 0 ≤ t := hs.trans hst
  have hcont_prod : Continuous (Function.uncurry fun ξ r : ℝ ↦
      (tricomiPropagator t r |ξ| - tricomiPropagator s r |ξ|) ^ 2) :=
    (continuous_pow 2).comp
      ((continuous_tricomiPropagator_swap_abs t).sub (continuous_tricomiPropagator_swap_abs s))
  have hcont_abs : Continuous
      (fun ξ : ℝ ↦
        ∫ r in (0 : ℝ)..s, (tricomiPropagator t r |ξ| - tricomiPropagator s r |ξ|) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
      (f := fun ξ r ↦ (tricomiPropagator t r |ξ| - tricomiPropagator s r |ξ|) ^ 2)
      hcont_prod continuous_const
  have hcont_on : ContinuousOn
      (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2)
      (Ioi (0 : ℝ)) :=
    (hcont_abs.continuousOn (s := Ioi (0 : ℝ))).congr fun ρ hρ ↦ by
      dsimp only; simp_rw [abs_of_pos hρ]
  have hmeas : AEStronglyMeasurable
      (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hcont_on.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn
      (fun ρ : ℝ ↦ 2 * ((∫ r in (0 : ℝ)..t, (tricomiPropagator t r ρ) ^ 2) +
        (∫ r in (0 : ℝ)..s, (tricomiPropagator s r ρ) ^ 2))) (Ioi (0 : ℝ)) :=
    ((integrableOn_integral_sq_tricomiPropagator ht).add
      (integrableOn_integral_sq_tricomiPropagator hs)).const_mul 2
  refine hdom.mono' hmeas (.of_forall fun ρ ↦ ?_)
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 :=
    intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hcont_t : Continuous (fun r ↦ (tricomiPropagator t r ρ) ^ 2) :=
    (continuous_pow 2).comp ((contDiff_tricomiPropagator ρ).continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id))
  have hcont_s : Continuous (fun r ↦ (tricomiPropagator s r ρ) ^ 2) :=
    (continuous_pow 2).comp ((contDiff_tricomiPropagator ρ).continuous.comp
      ((continuous_const (y := s)).prodMk continuous_id))
  have hcont_sub : Continuous (fun r ↦ (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) :=
    (continuous_pow 2).comp
      (((contDiff_tricomiPropagator ρ).continuous.comp
          ((continuous_const (y := t)).prodMk continuous_id)).sub
        ((contDiff_tricomiPropagator ρ).continuous.comp
          ((continuous_const (y := s)).prodMk continuous_id)))
  have hcont_sum : Continuous
      (fun r ↦ 2 * ((tricomiPropagator t r ρ) ^ 2 + (tricomiPropagator s r ρ) ^ 2)) :=
    continuous_const.mul (hcont_t.add hcont_s)
  have hle1 : ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤
      ∫ r in (0 : ℝ)..s, (2 * ((tricomiPropagator t r ρ) ^ 2 + (tricomiPropagator s r ρ) ^ 2)) :=
    intervalIntegral.integral_mono_on hs (hcont_sub.intervalIntegrable 0 s)
      (hcont_sum.intervalIntegrable 0 s)
      fun r _ ↦ by nlinarith [sq_nonneg (tricomiPropagator t r ρ + tricomiPropagator s r ρ)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont_t.intervalIntegrable 0 s)
      (hcont_s.intervalIntegrable 0 s)] at hle1
  have hle2 : ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ) ^ 2 ≤
      ∫ r in (0 : ℝ)..t, (tricomiPropagator t r ρ) ^ 2 := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_t.intervalIntegrable 0 s) (hcont_t.intervalIntegrable s t)
    have hnn_st : 0 ≤ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2 :=
      intervalIntegral.integral_nonneg hst fun r _ ↦ sq_nonneg (tricomiPropagator t r ρ)
    linarith
  linarith

/-- Integrability on `(0, ∞)` of the second temporal-increment propagator kernel
`ρ ↦ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2` for `0 ≤ s ≤ t`. -/
theorem integrableOn_intervalIntegral_sq_tricomiPropagator {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun ρ : ℝ ↦ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2) (Ioi (0 : ℝ)) := by
  have ht : 0 ≤ t := hs.trans hst
  have hcont_prod : Continuous (Function.uncurry fun ξ r : ℝ ↦ (tricomiPropagator t r |ξ|) ^ 2) :=
    (continuous_pow 2).comp (continuous_tricomiPropagator_swap_abs t)
  have hcont_abs : Continuous
      (fun ξ : ℝ ↦ ∫ r in s..t, (tricomiPropagator t r |ξ|) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := s)
      (f := fun ξ r ↦ (tricomiPropagator t r |ξ|) ^ 2) hcont_prod continuous_const
  have hcont_on : ContinuousOn
      (fun ρ : ℝ ↦ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2) (Ioi (0 : ℝ)) :=
    (hcont_abs.continuousOn (s := Ioi (0 : ℝ))).congr fun ρ hρ ↦ by
      dsimp only; simp_rw [abs_of_pos hρ]
  refine (integrableOn_integral_sq_tricomiPropagator ht).mono'
    (hcont_on.aestronglyMeasurable measurableSet_Ioi) (.of_forall fun ρ ↦ ?_)
  have hcont_t : Continuous (fun r ↦ (tricomiPropagator t r ρ) ^ 2) :=
    (continuous_pow 2).comp ((contDiff_tricomiPropagator ρ).continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id))
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_t.intervalIntegrable 0 s) (hcont_t.intervalIntegrable s t)
  have hnn_st : 0 ≤ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2 :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _
  have hnn_0s : 0 ≤ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ) ^ 2 :=
    intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn_st]
  linarith

/-! ### 2. Spatial and double Parseval identities for `tricomiModeCoeff` -/

private lemma memLp_two_restrict_Icc_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Icc a b)) :=
  (memLp_two_iff_integrable_sq (hf.continuousOn.aestronglyMeasurable measurableSet_Icc)).mpr
    ((continuous_pow 2).comp hf).continuousOn.integrableOn_Icc

private lemma sq_intervalIntegral_mul_le {f h : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : Continuous f) (hh : Continuous h) :
    (∫ s in (0 : ℝ)..t, f s * h s) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, (f s) ^ 2) * (∫ s in (0 : ℝ)..t, (h s) ^ 2) := by
  set A : ℝ := ∫ s in (0 : ℝ)..t, (f s) ^ 2
  set B : ℝ := ∫ s in (0 : ℝ)..t, f s * h s
  set D : ℝ := ∫ s in (0 : ℝ)..t, (h s) ^ 2
  have hD_nn : 0 ≤ D := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ A - 2 * r * B + r ^ 2 * D := fun r ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s - r * h s) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    have hf2 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 t :=
      ((continuous_pow 2).comp hf).intervalIntegrable 0 t
    have hfh : IntervalIntegrable (fun s ↦ f s * h s) volume 0 t :=
      (hf.mul hh).intervalIntegrable 0 t
    have hh2 : IntervalIntegrable (fun s ↦ (h s) ^ 2) volume 0 t :=
      ((continuous_pow 2).comp hh).intervalIntegrable 0 t
    have heval : ∫ s in (0 : ℝ)..t, (f s - r * h s) ^ 2 = A - 2 * r * B + r ^ 2 * D := by
      have hexp : (fun s ↦ (f s - r * h s) ^ 2) =
          fun s ↦ ((f s) ^ 2 - (2 * r) * (f s * h s)) + r ^ 2 * (h s) ^ 2 :=
        funext fun s ↦ by ring
      rw [hexp,
        intervalIntegral.integral_add (f := fun s ↦ (f s) ^ 2 - (2 * r) * (f s * h s))
          (g := fun s ↦ r ^ 2 * (h s) ^ 2) (hf2.sub (hfh.const_mul (2 * r)))
          (hh2.const_mul (r ^ 2)),
        intervalIntegral.integral_sub (f := fun s ↦ (f s) ^ 2)
          (g := fun s ↦ (2 * r) * (f s * h s)) hf2 (hfh.const_mul (2 * r)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · rw [← hD0, mul_zero]
    have hB0 : B = 0 := by
      by_contra hB_ne
      have hq := hquad ((A + 1) / (2 * B))
      rw [← hD0, mul_zero, add_zero] at hq
      have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hB_ne]
      linarith
    simp [hB0]
  · have hq := hquad (B / D)
    have hmul := mul_nonneg hq hD_pos.le
    have hsimp : (A - 2 * (B / D) * B + (B / D) ^ 2 * D) * D = A * D - B ^ 2 := by
      field_simp [hD_pos.ne']; ring
    linarith

private lemma continuous_duhamel_profile {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    Continuous (fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ s) := by
  have hcont : Continuous (Function.uncurry fun ξ s : ℝ ↦ tricomiPropagator t s |ξ| * ψ s) :=
    (continuous_tricomiPropagator_swap_abs t).mul (hψ.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
    (f := fun ξ s ↦ tricomiPropagator t s |ξ| * ψ s) hcont continuous_const

private lemma memLp_two_duhamel_profile {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ s) 2
      (volume : Measure ℝ) := by
  let g : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ s
  have hg_cont : Continuous g := continuous_duhamel_profile hψ t
  rw [memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable]
  refine ((integrable_integral_sq_tricomiPropagator_abs ht).mul_const
    (∫ s in (0 : ℝ)..t, (ψ s) ^ 2)).mono'
    (((continuous_pow 2).comp hg_cont).aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
  dsimp only [g]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_intervalIntegral_mul_le ht
    ((contDiff_tricomiPropagator |ξ|).continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)) hψ

private def modeTransformComplex (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
    ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (g ξ : ℂ) *
      (TauCeti.hermiteFunction n ξ : ℂ)

private lemma ofReal_tricomiModeCoeff_eq_modeTransformComplex (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    (tricomiModeCoeff ψ n t x : ℂ) =
      modeTransformComplex
        (fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ s) n x :=
  (ofReal_tricomiModeCoeff ψ n t x).trans (tricomiModeCoeffComplex_def ψ n t x)

private lemma hasSum_mul_of_ofReal_eq_modeTransformComplex {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume : Measure ℝ)) {u₁ u₂ : ℕ → ℝ} {x y : ℝ}
    (hu₁ : ∀ n : ℕ, (u₁ n : ℂ) = modeTransformComplex g n x)
    (hu₂ : ∀ n : ℕ, (u₂ n : ℂ) = modeTransformComplex g n y) :
    HasSum (fun n : ℕ ↦ u₁ n * u₂ n)
      ((1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.cos (ξ * (x - y)) * (g ξ) ^ 2) := by
  let F : ℝ → ℝ → ℂ := fun z ξ ↦ Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) * (g ξ : ℂ)
  have hnorm_exp (z ξ : ℝ) : ‖Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ))‖ = 1 := by
    rw [show Complex.I * (z : ℂ) * (ξ : ℂ) = ((z * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_lp (z : ℝ) : MemLp (F z) 2 (volume : Measure ℝ) := by
    have hmeas : AEStronglyMeasurable (F z) volume :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).mul
        hg.ofReal.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg).congr
      (.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let vx : Lp ℂ 2 (volume : Measure ℝ) := (hF_lp x).toLp (F x)
  let vy : Lp ℂ 2 (volume : Measure ℝ) := (hF_lp y).toLp (F y)
  have hinner_mode (z : ℝ) (hz_lp : MemLp (F z) 2 volume) (n : ℕ) :
      inner ℂ (TauCeti.hermiteFunctionLp ℂ n) (hz_lp.toLp (F z)) =
        ∫ ξ : ℝ, Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) * (g ξ : ℂ) *
          (TauCeti.hermiteFunction n ξ : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n, hz_lp.coeFn_toLp] with ξ hφ hFz
    have hconj_φ :
        starRingEnd ℂ ((algebraMap ℝ ℂ) (TauCeti.hermiteFunction n ξ)) =
          (TauCeti.hermiteFunction n ξ : ℂ) := by simp
    rw [hφ, hFz, RCLike.inner_apply, hconj_φ]
  have hterm (n : ℕ) :
      u₁ n * u₂ n =
        Complex.reCLM (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (inner ℂ vy (TauCeti.hermiteFunctionLp ℂ n) *
            inner ℂ (TauCeti.hermiteFunctionLp ℂ n) vx)) := by
    rw [Complex.reCLM_apply]
    have hconj_y : starRingEnd ℂ (modeTransformComplex g n y) = (u₂ n : ℂ) := by
      rw [← hu₂ n, Complex.conj_ofReal]
    have hc_prod :
        starRingEnd ℂ ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
          ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      rw [map_div₀, map_pow, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      have hi : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
        rw [← mul_pow, show Complex.I * -Complex.I = 1 by simp, one_pow]
      set s : ℝ := Real.sqrt (2 * Real.pi)
      have hs_sq : (s : ℂ) * (s : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      calc (Complex.I ^ n / (s : ℂ)) * ((-Complex.I) ^ n / (s : ℂ))
        _ = (Complex.I ^ n * (-Complex.I) ^ n) / ((s : ℂ) * (s : ℂ)) := div_mul_div_comm _ _ _ _
        _ = 1 / ((2 * Real.pi : ℝ) : ℂ) := by rw [hi, hs_sq]
        _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    have heq_c : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (inner ℂ vy (TauCeti.hermiteFunctionLp ℂ n) *
          inner ℂ (TauCeti.hermiteFunctionLp ℂ n) vx) =
        ((u₁ n * u₂ n : ℝ) : ℂ) := by
      calc ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (inner ℂ vy (TauCeti.hermiteFunctionLp ℂ n) *
              inner ℂ (TauCeti.hermiteFunctionLp ℂ n) vx)
        _ = (starRingEnd ℂ ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ)) *
              ((-Complex.I) ^ n / (Real.sqrt (2 * Real.pi) : ℂ))) *
            (starRingEnd ℂ (inner ℂ (TauCeti.hermiteFunctionLp ℂ n) vy) *
              inner ℂ (TauCeti.hermiteFunctionLp ℂ n) vx) := by
            rw [hc_prod, inner_conj_symm]
        _ = starRingEnd ℂ (modeTransformComplex g n y) * modeTransformComplex g n x := by
            rw [modeTransformComplex, modeTransformComplex, ← hinner_mode y (hF_lp y) n,
              ← hinner_mode x (hF_lp x) n, map_mul]
            dsimp only [vx, vy]; ring
        _ = (u₂ n : ℂ) * (u₁ n : ℂ) := by rw [hconj_y, ← hu₁ n]
        _ = ((u₁ n * u₂ n : ℝ) : ℂ) := by push_cast; ring
    rw [heq_c, Complex.ofReal_re]
  have hsum_c : HasSum
      (fun n : ℕ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (inner ℂ vy (TauCeti.hermiteFunctionLp ℂ n) *
          inner ℂ (TauCeti.hermiteFunctionLp ℂ n) vx))
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * inner ℂ vy vx) := by
    have hb := (TauCeti.hermiteHilbertBasis ℂ).hasSum_inner_mul_inner vy vx
    rw [TauCeti.coe_hermiteHilbertBasis] at hb
    exact hb.mul_left _
  have hsum_re : HasSum (fun n : ℕ ↦ u₁ n * u₂ n)
      (Complex.reCLM (((1 / (2 * Real.pi) : ℝ) : ℂ) * inner ℂ vy vx)) :=
    (Complex.reCLM.hasSum hsum_c).congr_fun hterm
  have hval : Complex.reCLM (((1 / (2 * Real.pi) : ℝ) : ℂ) * inner ℂ vy vx) =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.cos (ξ * (x - y)) * (g ξ) ^ 2 := by
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul]; congr 1
    rw [MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner vy vx)]
    refine integral_congr_ae ?_
    filter_upwards [(hF_lp y).coeFn_toLp, (hF_lp x).coeFn_toLp] with ξ hFy hFx
    dsimp only [Function.comp_apply, Complex.reCLM_apply, vx, vy]
    rw [hFy, hFx, RCLike.inner_apply]
    dsimp only [F]
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    have hexp_prod : Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (g ξ : ℂ) *
        (Complex.exp (starRingEnd ℂ (Complex.I * (y : ℂ) * (ξ : ℂ))) * (g ξ : ℂ)) =
        Complex.exp (((ξ * (x - y) : ℝ) : ℂ) * Complex.I) * (((g ξ) ^ 2 : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ (Complex.I * (y : ℂ) * (ξ : ℂ)) =
          -Complex.I * (y : ℂ) * (ξ : ℂ) := by simp [Complex.conj_I]
      rw [hconj]
      calc Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (g ξ : ℂ) *
            (Complex.exp (-Complex.I * (y : ℂ) * (ξ : ℂ)) * (g ξ : ℂ))
        _ = (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
              Complex.exp (-Complex.I * (y : ℂ) * (ξ : ℂ))) * ((g ξ : ℂ) * (g ξ : ℂ)) := by ring
        _ = Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) + (-Complex.I * (y : ℂ) * (ξ : ℂ))) *
              (((g ξ) ^ 2 : ℝ) : ℂ) := by rw [← Complex.exp_add]; push_cast; ring
        _ = Complex.exp (((ξ * (x - y) : ℝ) : ℂ) * Complex.I) * (((g ξ) ^ 2 : ℝ) : ℂ) := by
            congr 1; congr 1; push_cast; ring
    rw [hexp_prod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_mul,
      Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have him0 : ((Real.sin (ξ * (x - y)) : ℂ) * Complex.I * (((g ξ) ^ 2 : ℝ) : ℂ)).re = 0 := by
      rw [show (Real.sin (ξ * (x - y)) : ℂ) * Complex.I * (((g ξ) ^ 2 : ℝ) : ℂ) =
        ((Real.sin (ξ * (x - y)) * (g ξ) ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, zero_mul, sub_self]
    rw [him0, add_zero]
  rwa [hval] at hsum_re

/-- **Spatial Hermite Parseval summability** for a single temporal mode `ψ m` (`0 ≤ t`). -/
theorem summable_sq_tricomiModeCoeff_nat {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Summable (fun n : ℕ ↦ (tricomiModeCoeff (ψ m) n t x) ^ 2) := by
  have hs := hasSum_mul_of_ofReal_eq_modeTransformComplex
    (memLp_two_duhamel_profile (hψ.continuous m) ht)
    (fun n ↦ ofReal_tricomiModeCoeff_eq_modeTransformComplex (ψ m) n t x)
    (fun n ↦ ofReal_tricomiModeCoeff_eq_modeTransformComplex (ψ m) n t x)
  simpa only [sq] using hs.summable

/-- **Spatial Hermite Parseval identity** for `∑' n : ℕ, (tricomiModeCoeff (ψ m) n t x) ^ 2`. -/
theorem tsum_sq_tricomiModeCoeff_nat {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∑' n : ℕ, (tricomiModeCoeff (ψ m) n t x) ^ 2 =
      (1 / (2 * Real.pi)) *
        ∫ ξ : ℝ, (∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ m s) ^ 2 := by
  have hs := hasSum_mul_of_ofReal_eq_modeTransformComplex
    (memLp_two_duhamel_profile (hψ.continuous m) ht)
    (fun n ↦ ofReal_tricomiModeCoeff_eq_modeTransformComplex (ψ m) n t x)
    (fun n ↦ ofReal_tricomiModeCoeff_eq_modeTransformComplex (ψ m) n t x)
  simpa only [sq, sub_self, mul_zero, Real.cos_zero, one_mul] using hs.tsum_eq

/-- **Polarized spatial Hermite Parseval identity** for a single temporal mode `ψ m` (`0 ≤ t`). -/
theorem tsum_mul_tricomiModeCoeff_nat {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    ∑' n : ℕ, tricomiModeCoeff (ψ m) n t x * tricomiModeCoeff (ψ m) n t y =
      (1 / (2 * Real.pi)) *
        ∫ ξ : ℝ, Real.cos (ξ * (x - y)) *
          (∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ m s) ^ 2 :=
  (hasSum_mul_of_ofReal_eq_modeTransformComplex
    (memLp_two_duhamel_profile (hψ.continuous m) ht)
    (fun n ↦ ofReal_tricomiModeCoeff_eq_modeTransformComplex (ψ m) n t x)
    (fun n ↦ ofReal_tricomiModeCoeff_eq_modeTransformComplex (ψ m) n t y)).tsum_eq

private lemma hasSum_weighted_duhamel_sq {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_bd : ∀ ξ : ℝ, |w ξ| ≤ 1) :
    HasSum
      (fun m : ℕ ↦
        ∫ ξ : ℝ, w ξ * (∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ m s) ^ 2)
      (∫ ξ : ℝ, w ξ * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ|) ^ 2) := by
  let g : ℕ → ℝ → ℝ := fun m ξ ↦ ∫ s in (0 : ℝ)..t, tricomiPropagator t s |ξ| * ψ m s
  have hg_cont (m : ℕ) : Continuous (g m) := continuous_duhamel_profile (hψ.continuous m) t
  have hf_lp (ξ : ℝ) : MemLp (fun s ↦ tricomiPropagator t s |ξ|) 2
      (volume.restrict (Icc (0 : ℝ) t)) :=
    memLp_two_restrict_Icc_of_continuous
      ((contDiff_tricomiPropagator |ξ|).continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id)) 0 t
  have hsum_pt (ξ : ℝ) : Summable (fun m : ℕ ↦ (g m ξ) ^ 2) :=
    hψ.summable_sq_intervalIntegral ht (hf_lp ξ)
  have htsum_pt (ξ : ℝ) : ∑' m : ℕ, (g m ξ) ^ 2 =
      ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ|) ^ 2 :=
    hψ.tsum_sq_intervalIntegral ht (hf_lp ξ)
  refine hasSum_integral_of_dominated_convergence (bound := fun m ξ ↦ (g m ξ) ^ 2)
    (fun m ↦ (hw_cont.mul ((continuous_pow 2).comp (hg_cont m))).aestronglyMeasurable)
    (fun m ↦ .of_forall fun ξ ↦ ?_)
    (.of_forall hsum_pt)
    ((integrable_integral_sq_tricomiPropagator_abs ht).congr (.of_forall fun ξ ↦ (htsum_pt ξ).symm))
    (.of_forall fun ξ ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (g m ξ))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hw_bd ξ)
  · simpa [htsum_pt ξ] using (hsum_pt ξ).hasSum.mul_left (w ξ)

/-- **Double Parseval square-summability of `tricomiModeCoeff`** over `ℕ × ℕ` (`0 ≤ t`). -/
theorem summable_sq_tricomiModeCoeff {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Summable (fun p : ℕ × ℕ ↦ (tricomiModeCoeff (ψ p.1) p.2 t x) ^ 2) := by
  refine (summable_sq_uncurry_iff (fun m n ↦ tricomiModeCoeff (ψ m) n t x)).mpr
    ⟨fun m ↦ summable_sq_tricomiModeCoeff_nat hψ m ht x, ?_⟩
  simp_rw [tsum_sq_tricomiModeCoeff_nat hψ _ ht x]
  have hs := (hasSum_weighted_duhamel_sq hψ ht (w := fun _ ↦ 1) continuous_const
    (fun _ ↦ by simp)).mul_left (1 / (2 * Real.pi))
  simpa only [one_mul] using hs.summable

/-- **Double Parseval identity for `∑' p : ℕ × ℕ, (tricomiModeCoeff (ψ p.1) p.2 t x) ^ 2`**:
for `t ≥ 0` and `x ∈ ℝ`, the squared mode coefficients sum to
`(1 / π) * ∫ ρ in Ioi 0, ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem tsum_sq_tricomiModeCoeff {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∑' p : ℕ × ℕ, (tricomiModeCoeff (ψ p.1) p.2 t x) ^ 2 =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  rw [tsum_sq_uncurry_eq (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (summable_sq_tricomiModeCoeff hψ ht x)]
  simp_rw [tsum_sq_tricomiModeCoeff_nat hψ _ ht x]
  have hs := (hasSum_weighted_duhamel_sq hψ ht (w := fun _ ↦ 1) continuous_const
    (fun _ ↦ by simp)).mul_left (1 / (2 * Real.pi))
  simp only [one_mul] at hs
  rw [hs.tsum_eq, integral_integral_sq_tricomiPropagator_abs]
  ring

/-- **Polarized double Parseval identity for spatial covariance**: for `t ≥ 0` and `x, y ∈ ℝ`,
`∑' p : ℕ × ℕ, u_p(t, x) * u_p(t, y) = (1 / π) * ∫_0^∞ cos(ρ * |x - y|) * ∫_0^t C(t, s, ρ)^2`. -/
theorem tsum_mul_tricomiModeCoeff {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    ∑' p : ℕ × ℕ, tricomiModeCoeff (ψ p.1) p.2 t x * tricomiModeCoeff (ψ p.1) p.2 t y =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ),
        Real.cos (ρ * |x - y|) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  rw [tsum_mul_uncurry_eq (c₁ := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (c₂ := fun m n ↦ tricomiModeCoeff (ψ m) n t y)
    (summable_sq_tricomiModeCoeff hψ ht x) (summable_sq_tricomiModeCoeff hψ ht y)]
  simp_rw [tsum_mul_tricomiModeCoeff_nat hψ _ ht x y]
  have hw_cont : Continuous (fun ξ : ℝ ↦ Real.cos (ξ * (x - y))) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hs := (hasSum_weighted_duhamel_sq hψ ht hw_cont
    (fun ξ ↦ Real.abs_cos_le_one _)).mul_left (1 / (2 * Real.pi))
  rw [hs.tsum_eq]
  have heven : (∫ ξ : ℝ, Real.cos (ξ * (x - y)) *
        ∫ s in (0 : ℝ)..t, (tricomiPropagator t s |ξ|) ^ 2) =
      2 * ∫ ρ in Ioi (0 : ℝ),
        Real.cos (ρ * |x - y|) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
    rw [← integral_comp_abs
      (f := fun ρ : ℝ ↦ Real.cos (ρ * |x - y|) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← abs_mul, Real.cos_abs]
  rw [heven]
  ring

/-- **Temporal-increment double Parseval square-summability** for `0 ≤ s ≤ t`. -/
theorem summable_sq_sub_tricomiModeCoeff_time {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      (tricomiModeCoeff (ψ p.1) p.2 t x - tricomiModeCoeff (ψ p.1) p.2 s x) ^ 2) := by
  have ht : 0 ≤ t := hs.trans hst
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_)
    (((summable_sq_tricomiModeCoeff hψ ht x).add
      (summable_sq_tricomiModeCoeff hψ hs x)).mul_left 2)
  nlinarith [sq_nonneg (tricomiModeCoeff (ψ p.1) p.2 t x + tricomiModeCoeff (ψ p.1) p.2 s x)]

/-- **Temporal-increment double Parseval identity**: for `0 ≤ s ≤ t` and `x ∈ ℝ`,
`∑' p : ℕ × ℕ, (u_p(t, x) - u_p(s, x)) ^ 2` equals `(1 / π)` times the integral over `(0, ∞)` of
`(∫ r in 0..s, (C(t, r, ρ) - C(s, r, ρ)) ^ 2) + (∫ r in s..t, C(t, r, ρ) ^ 2)`. -/
theorem tsum_sq_sub_tricomiModeCoeff_time {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    ∑' p : ℕ × ℕ, (tricomiModeCoeff (ψ p.1) p.2 t x - tricomiModeCoeff (ψ p.1) p.2 s x) ^ 2 =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ),
        ((∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) +
          (∫ r in s..t, (tricomiPropagator t r ρ) ^ 2)) := by
  have ht : 0 ≤ t := hs.trans hst
  let g_t : ℕ → ℝ → ℝ := fun m ξ ↦ ∫ r in (0 : ℝ)..t, tricomiPropagator t r |ξ| * ψ m r
  let g_s : ℕ → ℝ → ℝ := fun m ξ ↦ ∫ r in (0 : ℝ)..s, tricomiPropagator s r |ξ| * ψ m r
  let g_diff : ℕ → ℝ → ℝ := fun m ξ ↦ g_t m ξ - g_s m ξ
  have hsub_mode (m n : ℕ) :
      ((tricomiModeCoeff (ψ m) n t x - tricomiModeCoeff (ψ m) n s x : ℝ) : ℂ) =
        modeTransformComplex (g_diff m) n x := by
    rw [Complex.ofReal_sub, ofReal_tricomiModeCoeff, ofReal_tricomiModeCoeff,
      tricomiModeCoeffComplex_def, tricomiModeCoeffComplex_def, modeTransformComplex, ← mul_sub]
    congr 1
    have hint_u {u : ℝ} (hu : 0 ≤ u) : Integrable
        (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (((∫ r in (0 : ℝ)..u, tricomiPropagator u r |ξ| * ψ m r) : ℝ) : ℂ) *
          (TauCeti.hermiteFunction n ξ : ℂ)) volume := by
      have hlp := (memLp_two_duhamel_profile (hψ.continuous m) hu).integrable_mul
        (TauCeti.memLp_two_hermiteFunction n)
      refine hlp.norm.mono'
        ((((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp (continuous_duhamel_profile (hψ.continuous m) u))).mul
          (Complex.continuous_ofReal.comp
            (TauCeti.continuous_hermiteFunction n))).aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      have hexp : ‖Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      dsimp only [Pi.mul_apply]
      rw [norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Complex.norm_real, ← norm_mul]
    rw [← integral_sub (hint_u ht) (hint_u hs)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [g_diff, g_t, g_s]; push_cast; ring
  have hrow_eq (m : ℕ) :
      ∑' n : ℕ, (tricomiModeCoeff (ψ m) n t x - tricomiModeCoeff (ψ m) n s x) ^ 2 =
        (1 / (2 * Real.pi)) * ∫ ξ : ℝ, (g_diff m ξ) ^ 2 := by
    have hlp_diff : MemLp (g_diff m) 2 (volume : Measure ℝ) :=
      (memLp_two_duhamel_profile (hψ.continuous m) ht).sub
        (memLp_two_duhamel_profile (hψ.continuous m) hs)
    have hsum := hasSum_mul_of_ofReal_eq_modeTransformComplex hlp_diff
      (hsub_mode m) (hsub_mode m)
    simpa only [sq, sub_self, mul_zero, Real.cos_zero, one_mul] using hsum.tsum_eq
  have hsub_Ici {u : ℝ} : Ioc (0 : ℝ) u ⊆ Ici (0 : ℝ) := fun _ hr ↦ hr.1.le
  let h_ind : ℝ → ℝ → ℝ := fun ξ r ↦
    (Ioc (0 : ℝ) t).indicator (fun r ↦ tricomiPropagator t r |ξ|) r -
      (Ioc (0 : ℝ) s).indicator (fun r ↦ tricomiPropagator s r |ξ|) r
  have hlp_ind_u (u ξ : ℝ) :
      MemLp ((Ioc (0 : ℝ) u).indicator fun r ↦ tricomiPropagator u r |ξ|) 2
        (volume.restrict (Ici (0 : ℝ))) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hsub_Ici]
    exact (memLp_two_restrict_Icc_of_continuous
      ((contDiff_tricomiPropagator |ξ|).continuous.comp
        ((continuous_const (y := u)).prodMk continuous_id)) 0 u).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hind_lp (ξ : ℝ) : MemLp (h_ind ξ) 2 (volume.restrict (Ici (0 : ℝ))) :=
    (hlp_ind_u t ξ).sub (hlp_ind_u s ξ)
  have hg_diff_eq (m : ℕ) (ξ : ℝ) :
      g_diff m ξ = ∫ r in Ici (0 : ℝ), h_ind ξ r * ψ m r := by
    have hint_u {u : ℝ} (hu : 0 ≤ u) :
        ∫ r in Ici (0 : ℝ),
          (Ioc (0 : ℝ) u).indicator (fun r ↦ tricomiPropagator u r |ξ|) r * ψ m r =
          ∫ r in (0 : ℝ)..u, tricomiPropagator u r |ξ| * ψ m r := by
      have hpt :
          (fun r ↦ (Ioc (0 : ℝ) u).indicator (fun r ↦ tricomiPropagator u r |ξ|) r * ψ m r) =
            (Ioc (0 : ℝ) u).indicator (fun r ↦ tricomiPropagator u r |ξ| * ψ m r) := by
        ext r; by_cases hr : r ∈ Ioc (0 : ℝ) u <;> simp [hr]
      rw [hpt, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub_Ici,
        intervalIntegral.integral_of_le hu]
    dsimp only [g_diff, g_t, g_s, h_ind]
    simp_rw [sub_mul]
    rw [integral_sub (hψ.integrableOn_mul (hlp_ind_u t ξ) m)
        (hψ.integrableOn_mul (hlp_ind_u s ξ) m),
      hint_u ht, hint_u hs]
  have htsum_m (ξ : ℝ) :
      ∑' m : ℕ, (g_diff m ξ) ^ 2 =
        (∫ r in (0 : ℝ)..s, (tricomiPropagator t r |ξ| - tricomiPropagator s r |ξ|) ^ 2) +
          (∫ r in s..t, (tricomiPropagator t r |ξ|) ^ 2) := by
    simp_rw [hg_diff_eq _ ξ]
    rw [hψ.tsum_sq_integral_Ici (hind_lp ξ)]
    have hsq_ind : (fun r ↦ (h_ind ξ r) ^ 2) =
        (Ioc (0 : ℝ) t).indicator (fun r ↦ (h_ind ξ r) ^ 2) := by
      ext r
      by_cases hrt : r ∈ Ioc (0 : ℝ) t
      · simp [hrt]
      · have hrs : r ∉ Ioc (0 : ℝ) s := fun h ↦ hrt ⟨h.1, h.2.trans hst⟩
        simp [h_ind, hrt, hrs]
    have hcont_sub_ξ : Continuous
        (fun r ↦ (tricomiPropagator t r |ξ| - tricomiPropagator s r |ξ|) ^ 2) :=
      (continuous_pow 2).comp
        (((contDiff_tricomiPropagator |ξ|).continuous.comp
            ((continuous_const (y := t)).prodMk continuous_id)).sub
          ((contDiff_tricomiPropagator |ξ|).continuous.comp
            ((continuous_const (y := s)).prodMk continuous_id)))
    have hcont_t_ξ : Continuous (fun r ↦ (tricomiPropagator t r |ξ|) ^ 2) :=
      (continuous_pow 2).comp ((contDiff_tricomiPropagator |ξ|).continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id))
    have hcont_ind1 : IntegrableOn (fun r ↦ (h_ind ξ r) ^ 2) (Ioc (0 : ℝ) s) := by
      refine (hcont_sub_ξ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioc
      have hrt : r ∈ Ioc (0 : ℝ) t := ⟨hr.1, hr.2.trans hst⟩
      dsimp only
      simp [h_ind, hr, hrt]
    have hcont_ind2 : IntegrableOn (fun r ↦ (h_ind ξ r) ^ 2) (Ioc s t) := by
      refine (hcont_t_ξ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioc
      have hrt : r ∈ Ioc (0 : ℝ) t := ⟨hs.trans_lt hr.1, hr.2⟩
      have hrs : r ∉ Ioc (0 : ℝ) s := fun h ↦ hr.1.not_ge h.2
      dsimp only
      simp [h_ind, hrt, hrs]
    rw [hsq_ind, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub_Ici,
      ← Ioc_union_Ioc_eq_Ioc hs hst,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hcont_ind1 hcont_ind2]
    congr 1
    · rw [intervalIntegral.integral_of_le hs]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hrt : r ∈ Ioc (0 : ℝ) t := ⟨hr.1, hr.2.trans hst⟩
      simp [h_ind, hr, hrt]
    · rw [intervalIntegral.integral_of_le hst]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hrt : r ∈ Ioc (0 : ℝ) t := ⟨hs.trans_lt hr.1, hr.2⟩
      have hrs : r ∉ Ioc (0 : ℝ) s := fun h ↦ hr.1.not_ge h.2
      simp [h_ind, hrt, hrs]
  have hsum_m (ξ : ℝ) : Summable (fun m : ℕ ↦ (g_diff m ξ) ^ 2) := by
    simp_rw [hg_diff_eq _ ξ]
    exact hψ.summable_sq_integral_Ici (hind_lp ξ)
  have hg_diff_meas (m : ℕ) : AEStronglyMeasurable (fun ξ ↦ (g_diff m ξ) ^ 2) volume :=
    (((continuous_pow 2).comp
      ((continuous_duhamel_profile (hψ.continuous m) t).sub
        (continuous_duhamel_profile (hψ.continuous m) s)))).aestronglyMeasurable
  have hdom_int : Integrable (fun ξ : ℝ ↦ ∑' m : ℕ, (g_diff m ξ) ^ 2) volume := by
    simp_rw [htsum_m]
    exact (integrable_comp_abs_of_integrableOn_Ioi
      (integrableOn_integral_sq_sub_tricomiPropagator hs hst)).add
      (integrable_comp_abs_of_integrableOn_Ioi
        (integrableOn_intervalIntegral_sq_tricomiPropagator hs hst))
  have hhasSum_int := (hasSum_integral_of_dominated_convergence
    (bound := fun m ξ ↦ (g_diff m ξ) ^ 2) hg_diff_meas
    (fun m ↦ .of_forall fun ξ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    (.of_forall hsum_m) hdom_int (.of_forall fun ξ ↦ (hsum_m ξ).hasSum)).mul_left
    (1 / (2 * Real.pi))
  rw [tsum_sq_uncurry_eq
    (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x - tricomiModeCoeff (ψ m) n s x)
    (summable_sq_sub_tricomiModeCoeff_time hψ hs hst x)]
  simp_rw [hrow_eq, hhasSum_int.tsum_eq, htsum_m]
  have heven := integral_comp_abs (f := fun ρ : ℝ ↦
    (∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) +
      (∫ r in s..t, (tricomiPropagator t r ρ) ^ 2))
  rw [heven]
  ring

/-! ### 3. Finite-rank approximations, mild random-field solution, and existence/uniqueness -/

/-- Finite-rank smooth white-noise approximation
`W_N(t, x, ω) = ∑_{m < N} ∑_{n < N} ψ_m(t) φ_n(x) z_{m, n}(ω)`. -/
def tricomiApproxNoise {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (N : ℕ) (t x : ℝ) (ω : Ω) : ℝ :=
  doubleGaussianPartialSum z (fun m n ↦ ψ m t * TauCeti.hermiteFunction n x) N ω
/-- Definitional unfolding of `tricomiApproxNoise`. -/
theorem tricomiApproxNoise_def {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (N : ℕ) (t x : ℝ) (ω : Ω) :
    tricomiApproxNoise ψ z N t x ω =
      doubleGaussianPartialSum z (fun m n ↦ ψ m t * TauCeti.hermiteFunction n x) N ω :=
  (rfl)

/-- At `N = 0`, `tricomiApproxNoise` vanishes identically. -/
@[simp, grind =]
theorem tricomiApproxNoise_zero {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (t x : ℝ) (ω : Ω) :
    tricomiApproxNoise ψ z 0 t x ω = 0 := by
  simp [tricomiApproxNoise_def]

/-- Finite-rank classical Tricomi solution approximation
`U_N(t, x, ω) = ∑_{m < N} ∑_{n < N} tricomiModeCoeff (ψ m) n t x * z_{m, n}(ω)`. -/
def tricomiApproxSolution {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (N : ℕ) (t x : ℝ) (ω : Ω) : ℝ :=
  doubleGaussianPartialSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) N ω
/-- Definitional unfolding of `tricomiApproxSolution`. -/
theorem tricomiApproxSolution_def {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (N : ℕ) (t x : ℝ) (ω : Ω) :
    tricomiApproxSolution ψ z N t x ω =
      doubleGaussianPartialSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) N ω :=
  (rfl)

/-- At `N = 0`, `tricomiApproxSolution` vanishes identically. -/
@[simp, grind =]
theorem tricomiApproxSolution_zero {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (t x : ℝ) (ω : Ω) :
    tricomiApproxSolution ψ z 0 t x ω = 0 := by
  simp [tricomiApproxSolution_def]

/-- At initial time `t = 0`, `tricomiApproxSolution` vanishes identically. -/
@[simp, grind =]
theorem tricomiApproxSolution_zero_time {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (N : ℕ) (x : ℝ) (ω : Ω) :
    tricomiApproxSolution ψ z N 0 x ω = 0 := by
  simp [tricomiApproxSolution_def, doubleGaussianPartialSum_def]

/-- **Sample-by-sample classical PDE satisfaction for `tricomiApproxSolution`**: for every `N : ℕ`
and `ω : Ω`, `(t, x) ↦ tricomiApproxSolution ψ z N t x ω` is a classical `C^2` solution on
`[0, ∞) × ℝ` of the deterministic Tricomi Cauchy problem driven by `tricomiApproxNoise`. -/
theorem isClassicalTricomiSolution_tricomiApproxSolution {Ω : Type*} {ψ : ℕ → ℝ → ℝ}
    (hψ : IsSmoothHalfLineONB ψ) (z : ℕ → ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    IsClassicalTricomiSolution
      (fun t x ↦ tricomiApproxNoise ψ z N t x ω)
      (fun t x ↦ tricomiApproxSolution ψ z N t x ω) := by
  have hsol := isClassicalTricomiSolution_sum_tricomiModeCoeff
    (Finset.range N ×ˢ Finset.range N) hψ.continuous (fun p : ℕ × ℕ ↦ z p.1 p.2 ω)
  have hnoise : (fun t x ↦ tricomiApproxNoise ψ z N t x ω) =
      fun t x ↦ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        z p.1 p.2 ω * (ψ p.1 t * TauCeti.hermiteFunction p.2 x) := by
    ext t x
    rw [tricomiApproxNoise_def, doubleGaussianPartialSum_def, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsol_eq : (fun t x ↦ tricomiApproxSolution ψ z N t x ω) =
      fun t x ↦ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        z p.1 p.2 ω * tricomiModeCoeff (ψ p.1) p.2 t x := by
    ext t x
    rw [tricomiApproxSolution_def, doubleGaussianPartialSum_def, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rwa [hnoise, hsol_eq]

/-- **Sample-by-sample classical uniqueness for `tricomiApproxSolution`**: any classical `C^2`
solution `u` on `[0, ∞) × ℝ` with forcing `tricomiApproxNoise ψ z N · · ω` coincides with
`tricomiApproxSolution ψ z N · · ω` for all `t ≥ 0` and `x ∈ ℝ`. -/
theorem eq_tricomiApproxSolution_of_isClassicalTricomiSolution {Ω : Type*} {ψ : ℕ → ℝ → ℝ}
    (hψ : IsSmoothHalfLineONB ψ) (z : ℕ → ℕ → Ω → ℝ) {N : ℕ} {ω : Ω} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalTricomiSolution (fun t x ↦ tricomiApproxNoise ψ z N t x ω) u)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    u t x = tricomiApproxSolution ψ z N t x ω :=
  eq_of_isClassicalTricomiSolution hu (isClassicalTricomiSolution_tricomiApproxSolution hψ z N ω)
    ht x

/-- **Mild random-field solution predicate** for the stochastic Tricomi Cauchy problem driven by
the space-time white-noise representation `(P, ψ, z)`: a random field `U : ℝ → ℝ → Ω → ℝ` is a mild
solution if there exists a sequence `U_approx : ℕ → ℝ → ℝ → Ω → ℝ` of classical solutions to the
finite-rank problems driven by `tricomiApproxNoise ψ z N` (`P`-almost surely for each `N`) that
converges to `U(t, x)` in `L²(P)` for every `t ≥ 0` and `x ∈ ℝ`. -/
def IsTricomiMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) : Prop :=
  ∃ U_approx : ℕ → ℝ → ℝ → Ω → ℝ,
    (∀ N : ℕ, ∀ᵐ ω ∂P, IsClassicalTricomiSolution
      (fun t x ↦ tricomiApproxNoise ψ z N t x ω)
      (fun t x ↦ U_approx N t x ω)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
      MemLp (U t x) 2 P ∧
        Tendsto (fun N : ℕ ↦ eLpNorm (U_approx N t x - U t x) 2 P) atTop (𝓝 0)
/-- Definitional unfolding of `IsTricomiMildSolution`. -/
theorem isTricomiMildSolution_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) :
    IsTricomiMildSolution P ψ z U =
      (∃ U_approx : ℕ → ℝ → ℝ → Ω → ℝ,
        (∀ N : ℕ, ∀ᵐ ω ∂P, IsClassicalTricomiSolution
          (fun t x ↦ tricomiApproxNoise ψ z N t x ω)
          (fun t x ↦ U_approx N t x ω)) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
          MemLp (U t x) 2 P ∧
            Tendsto (fun N : ℕ ↦ eLpNorm (U_approx N t x - U t x) 2 P) atTop (𝓝 0)) :=
  (rfl)

/-- Equivalence characterization `isTricomiMildSolution_iff`. -/
theorem isTricomiMildSolution_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} :
    IsTricomiMildSolution P ψ z U ↔
      ∃ U_approx : ℕ → ℝ → ℝ → Ω → ℝ,
        (∀ N : ℕ, ∀ᵐ ω ∂P, IsClassicalTricomiSolution
          (fun t x ↦ tricomiApproxNoise ψ z N t x ω)
          (fun t x ↦ U_approx N t x ω)) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
          MemLp (U t x) 2 P ∧
            Tendsto (fun N : ℕ ↦ eLpNorm (U_approx N t x - U t x) 2 P) atTop (𝓝 0) :=
  Iff.rfl

/-- Under `IsSmoothHalfLineONB ψ`, `IsTricomiMildSolution` is equivalent to the deterministic
every-`ω` classical approximation condition. -/
theorem isTricomiMildSolution_iff_forall_omega {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {z : ℕ → ℕ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} :
    IsTricomiMildSolution P ψ z U ↔
      ∃ U_approx : ℕ → ℝ → ℝ → Ω → ℝ,
        (∀ N : ℕ, ∀ ω : Ω, IsClassicalTricomiSolution
          (fun t x ↦ tricomiApproxNoise ψ z N t x ω)
          (fun t x ↦ U_approx N t x ω)) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
          MemLp (U t x) 2 P ∧
            Tendsto (fun N : ℕ ↦ eLpNorm (U_approx N t x - U t x) 2 P) atTop (𝓝 0) := by
  refine ⟨fun ⟨U_approx, hclass, hlim⟩ ↦ ⟨tricomiApproxSolution ψ z,
      isClassicalTricomiSolution_tricomiApproxSolution hψ z, fun t ht x ↦ ?_⟩,
    fun ⟨U_approx, hclass, hlim⟩ ↦ ⟨U_approx, fun N ↦ .of_forall (hclass N), hlim⟩⟩
  refine ⟨(hlim t ht x).1, ((hlim t ht x).2).congr fun N ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [hclass N] with ω hω
  simp only [Pi.sub_apply]
  rw [eq_tricomiApproxSolution_of_isClassicalTricomiSolution hψ z hω ht x]

/-- Canonical series mild solution `U(t, x, ω) = ∑_{m, n} tricomiModeCoeff (ψ m) n t x * z_{m, n}`
for `t ≥ 0` (extended by `0` for `t < 0`). -/
def tricomiMildSolution {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (t x : ℝ) (ω : Ω) : ℝ :=
  if 0 ≤ t then doubleGaussianSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) ω else 0
/-- Definitional unfolding of `tricomiMildSolution`. -/
theorem tricomiMildSolution_def {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (t x : ℝ) (ω : Ω) :
    tricomiMildSolution ψ z t x ω =
      if 0 ≤ t then doubleGaussianSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) ω else 0 :=
  (rfl)

/-- For `t ≥ 0`, `tricomiMildSolution ψ z t x ω` unfolds to `doubleGaussianSum`. -/
theorem tricomiMildSolution_of_nonneg {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (ω : Ω) :
    tricomiMildSolution ψ z t x ω =
      doubleGaussianSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) ω := by
  rw [tricomiMildSolution_def, ite_eq_left ht]

/-- Function-level unfolding of `tricomiMildSolution ψ z t x` for `t ≥ 0`. -/
theorem tricomiMildSolution_eq_doubleGaussianSum {Ω : Type*} (ψ : ℕ → ℝ → ℝ)
    (z : ℕ → ℕ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    tricomiMildSolution ψ z t x =
      doubleGaussianSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) :=
  funext (tricomiMildSolution_of_nonneg ψ z ht x)

/-- For `t < 0`, `tricomiMildSolution ψ z t x ω = 0`. -/
theorem tricomiMildSolution_of_neg {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    {t : ℝ} (ht : t < 0) (x : ℝ) (ω : Ω) :
    tricomiMildSolution ψ z t x ω = 0 := by
  rw [tricomiMildSolution_def, ite_eq_right (not_le.mpr ht)]

/-- At `t = 0`, `tricomiMildSolution` vanishes identically. -/
@[simp, grind =]
theorem tricomiMildSolution_zero_left {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (x : ℝ) (ω : Ω) :
    tricomiMildSolution ψ z 0 x ω = 0 := by
  rw [tricomiMildSolution_of_nonneg ψ z le_rfl, doubleGaussianSum_def]
  have hzero : (fun N : ℕ ↦ doubleGaussianPartialSum z
      (fun m n ↦ tricomiModeCoeff (ψ m) n 0 x) N ω) = fun _ ↦ 0 := by
    ext N; simp [doubleGaussianPartialSum_def]
  rw [hzero]
  exact tendsto_const_nhds.limUnder_eq

section MainTheorem
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ}

/-- Square-integrability `MemLp (tricomiMildSolution ψ z t x) 2 P` for `t ≥ 0` and `x ∈ ℝ`. -/
theorem memLp_two_tricomiMildSolution (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    MemLp (tricomiMildSolution ψ z t x) 2 P := by
  rw [tricomiMildSolution_eq_doubleGaussianSum ψ z ht x]
  exact hz.memLp_two_doubleGaussianSum (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (summable_sq_tricomiModeCoeff hψ ht x)

/-- **`L²(P)` `eLpNorm` convergence** of `tricomiApproxSolution ψ z N t x` to
`tricomiMildSolution ψ z t x` as `N → ∞` (`t ≥ 0`). -/
theorem tendsto_eLpNorm_tricomiApproxSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (tricomiApproxSolution ψ z N t x - tricomiMildSolution ψ z t x)
      2 P) atTop (𝓝 0) := by
  rw [tricomiMildSolution_eq_doubleGaussianSum ψ z ht x]
  have hpart (N : ℕ) : tricomiApproxSolution ψ z N t x =
      doubleGaussianPartialSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) N :=
    funext (tricomiApproxSolution_def ψ z N t x)
  simp_rw [hpart]
  exact hz.tendsto_eLpNorm_doubleGaussianPartialSum (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (summable_sq_tricomiModeCoeff hψ ht x)

/-- **Mean-square (`L²(P)` integral) convergence** of `tricomiApproxSolution ψ z N t x` to
`tricomiMildSolution ψ z t x` as `N → ∞` (`t ≥ 0`). -/
theorem tendsto_integral_sq_sub_tricomiApproxSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, (tricomiApproxSolution ψ z N t x ω - tricomiMildSolution ψ z t x ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  simp_rw [tricomiMildSolution_of_nonneg ψ z ht x, tricomiApproxSolution_def]
  exact hz.tendsto_integral_sq_sub_doubleGaussianSum (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (summable_sq_tricomiModeCoeff hψ ht x)

/-- **`P`-almost sure series convergence** of `tricomiApproxSolution ψ z N t x` to
`tricomiMildSolution ψ z t x` as `N → ∞` (`t ≥ 0`). -/
theorem ae_tendsto_tricomiApproxSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ tricomiApproxSolution ψ z N t x ω)
      atTop (𝓝 (tricomiMildSolution ψ z t x ω)) := by
  simp_rw [tricomiMildSolution_of_nonneg ψ z ht x, tricomiApproxSolution_def]
  exact hz.ae_tendsto_doubleGaussianPartialSum (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (summable_sq_tricomiModeCoeff hψ ht x)

/-- **Existence of Mild Random-Field Solution**: `tricomiMildSolution ψ z` satisfies
`IsTricomiMildSolution P ψ z`. -/
theorem isTricomiMildSolution_tricomiMildSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) :
    IsTricomiMildSolution P ψ z (tricomiMildSolution ψ z) :=
  ⟨tricomiApproxSolution ψ z,
    fun N ↦ .of_forall (isClassicalTricomiSolution_tricomiApproxSolution hψ z N),
    fun _ ht x ↦ ⟨memLp_two_tricomiMildSolution hz hψ ht x,
      tendsto_eLpNorm_tricomiApproxSolution hz hψ ht x⟩⟩

/-- **Uniqueness of Mild Random-Field Solution**: any `U` satisfying `IsTricomiMildSolution P ψ z U`
coincides `P`-almost everywhere with `tricomiMildSolution ψ z` at every `t ≥ 0` and `x ∈ ℝ`. -/
theorem eq_ae_tricomiMildSolution_of_isTricomiMildSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {U : ℝ → ℝ → Ω → ℝ}
    (hU : IsTricomiMildSolution P ψ z U) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    U t x =ᵐ[P] tricomiMildSolution ψ z t x := by
  obtain ⟨U_approx, hclass, hlim⟩ := hU
  have hlim_canon : Tendsto
      (fun N : ℕ ↦ eLpNorm (tricomiApproxSolution ψ z N t x - U t x) 2 P) atTop (𝓝 0) := by
    refine ((hlim t ht x).2).congr fun N ↦ eLpNorm_congr_ae ?_
    filter_upwards [hclass N] with ω hω
    simp only [Pi.sub_apply]
    rw [eq_tricomiApproxSolution_of_isClassicalTricomiSolution hψ z hω ht x]
  have hbound : ∀ N : ℕ, eLpNorm (U t x - tricomiMildSolution ψ z t x) 2 P ≤
      eLpNorm (tricomiApproxSolution ψ z N t x - tricomiMildSolution ψ z t x) 2 P +
        eLpNorm (tricomiApproxSolution ψ z N t x - U t x) 2 P := fun N ↦ by
    have hpt : U t x - tricomiMildSolution ψ z t x =
        (tricomiApproxSolution ψ z N t x - tricomiMildSolution ψ z t x) -
          (tricomiApproxSolution ψ z N t x - U t x) := by
      ext ω; simp only [Pi.sub_apply]; ring
    rw [hpt]
    exact eLpNorm_sub_le one_le_two
  have hsum_lim : Tendsto
      (fun N : ℕ ↦ eLpNorm (tricomiApproxSolution ψ z N t x - tricomiMildSolution ψ z t x) 2 P +
        eLpNorm (tricomiApproxSolution ψ z N t x - U t x) 2 P)
      atTop (𝓝 (0 + 0)) :=
    (tendsto_eLpNorm_tricomiApproxSolution hz hψ ht x).add hlim_canon
  rw [add_zero] at hsum_lim
  have heq0 : eLpNorm (U t x - tricomiMildSolution ψ z t x) 2 P = 0 :=
    le_antisymm (ge_of_tendsto' hsum_lim hbound) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff (p := 2) two_ne_zero).mp heq0] with ω hω
  exact sub_eq_zero.mp hω

/-- **Joint Gaussianity of `tricomiMildSolution`** on `[0, ∞) × ℝ`. -/
theorem isGaussianProcess_tricomiMildSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) :
    IsGaussianProcess (fun p : {t : ℝ // 0 ≤ t} × ℝ ↦ tricomiMildSolution ψ z p.1.1 p.2) P := by
  have heq : (fun p : {t : ℝ // 0 ≤ t} × ℝ ↦ tricomiMildSolution ψ z p.1.1 p.2) =
      fun p : {t : ℝ // 0 ≤ t} × ℝ ↦
        doubleGaussianSum z (fun m n ↦ tricomiModeCoeff (ψ m) n p.1.1 p.2) := by
    ext p ω; exact tricomiMildSolution_of_nonneg ψ z p.1.2 p.2 ω
  rw [heq]
  exact hz.isGaussianProcess_doubleGaussianSum
    (c := fun (p : {t : ℝ // 0 ≤ t} × ℝ) m n ↦ tricomiModeCoeff (ψ m) n p.1.1 p.2)
    fun p ↦ summable_sq_tricomiModeCoeff hψ p.1.2 p.2

/-- **Spatial Gaussian Process Slice**: for every fixed `t ≥ 0`, `x ↦ tricomiMildSolution ψ z t x`
is a Gaussian process under `P`. -/
theorem isGaussianProcess_tricomiMildSolution_space (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) :
    IsGaussianProcess (fun x : ℝ ↦ tricomiMildSolution ψ z t x) P := by
  have heq : (fun x : ℝ ↦ tricomiMildSolution ψ z t x) =
      fun x : ℝ ↦ doubleGaussianSum z (fun m n ↦ tricomiModeCoeff (ψ m) n t x) := by
    ext x ω; exact tricomiMildSolution_of_nonneg ψ z ht x ω
  rw [heq]
  exact hz.isGaussianProcess_doubleGaussianSum
    (c := fun (x : ℝ) m n ↦ tricomiModeCoeff (ψ m) n t x)
    fun x ↦ summable_sq_tricomiModeCoeff hψ ht x

/-- **Temporal Gaussian Process Slice**: for every fixed `x ∈ ℝ`,
`(t : ℝ≥0) ↦ tricomiMildSolution ψ z (t : ℝ) x` is a Gaussian process under `P`. -/
theorem isGaussianProcess_tricomiMildSolution_time (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) (x : ℝ) :
    IsGaussianProcess (fun t : ℝ≥0 ↦ tricomiMildSolution ψ z (t : ℝ) x) P := by
  have heq : (fun t : ℝ≥0 ↦ tricomiMildSolution ψ z (t : ℝ) x) =
      fun t : ℝ≥0 ↦ doubleGaussianSum z (fun m n ↦ tricomiModeCoeff (ψ m) n (t : ℝ) x) := by
    ext t ω; exact tricomiMildSolution_of_nonneg ψ z t.2 x ω
  rw [heq]
  exact hz.isGaussianProcess_doubleGaussianSum
    (c := fun (t : ℝ≥0) m n ↦ tricomiModeCoeff (ψ m) n (t : ℝ) x)
    fun t ↦ summable_sq_tricomiModeCoeff hψ t.2 x

/-- **Marginal Gaussian Law**: for every `t ≥ 0` and `x ∈ ℝ`, `tricomiMildSolution ψ z t x` has a
Gaussian law under `P`. -/
theorem hasGaussianLaw_tricomiMildSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasGaussianLaw (tricomiMildSolution ψ z t x) P :=
  (isGaussianProcess_tricomiMildSolution_space hz hψ ht).hasGaussianLaw_eval x

/-- **Zero Mean**: for every `t ≥ 0` and `x ∈ ℝ`, `∫ ω, tricomiMildSolution ψ z t x ω ∂P = 0`. -/
theorem integral_tricomiMildSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫ ω, tricomiMildSolution ψ z t x ω ∂P = 0 := by
  simp_rw [tricomiMildSolution_of_nonneg ψ z ht x]
  exact hz.integral_doubleGaussianSum (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (summable_sq_tricomiModeCoeff hψ ht x)

/-- **Exact Second Moment**: for every `t ≥ 0` and `x ∈ ℝ`,
`∫ ω, (tricomiMildSolution ψ z t x ω) ^ 2 ∂P =
(1 / π) * ∫ ρ in Ioi 0, ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem integral_sq_tricomiMildSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫ ω, (tricomiMildSolution ψ z t x ω) ^ 2 ∂P =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  simp_rw [tricomiMildSolution_of_nonneg ψ z ht x]
  rw [hz.integral_sq_doubleGaussianSum (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
      (summable_sq_tricomiModeCoeff hψ ht x),
    tsum_sq_tricomiModeCoeff hψ ht x]

/-- **Exact Variance**: for every `t ≥ 0` and `x ∈ ℝ`,
`variance (tricomiMildSolution ψ z t x) P =
(1 / π) * ∫ ρ in Ioi 0, ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem variance_tricomiMildSolution (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    variance (tricomiMildSolution ψ z t x) P =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  rw [tricomiMildSolution_eq_doubleGaussianSum ψ z ht x,
    hz.variance_doubleGaussianSum (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
      (summable_sq_tricomiModeCoeff hψ ht x),
    tsum_sq_tricomiModeCoeff hψ ht x]

/-- **Strict Positivity of Variance**: for every `t > 0` and `x ∈ ℝ`,
`0 < variance (tricomiMildSolution ψ z t x) P`. -/
theorem variance_tricomiMildSolution_pos (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < variance (tricomiMildSolution ψ z t x) P := by
  rw [variance_tricomiMildSolution hz hψ ht.le x]
  exact mul_pos (div_pos zero_lt_one Real.pi_pos) (integral_integral_sq_tricomiPropagator_pos ht)

/-- **Spatial Product Expectation**: for every `t ≥ 0` and `x, y ∈ ℝ`,
`∫ ω, U(t, x, ω) * U(t, y, ω) ∂P =
(1 / π) * ∫ ρ in Ioi 0, cos(ρ * |x - y|) * ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem integral_tricomiMildSolution_mul_space (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    ∫ ω, tricomiMildSolution ψ z t x ω * tricomiMildSolution ψ z t y ω ∂P =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ),
        Real.cos (ρ * |x - y|) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  simp_rw [tricomiMildSolution_of_nonneg ψ z ht]
  rw [hz.integral_doubleGaussianSum_mul
      (c₁ := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
      (c₂ := fun m n ↦ tricomiModeCoeff (ψ m) n t y)
      (summable_sq_tricomiModeCoeff hψ ht x) (summable_sq_tricomiModeCoeff hψ ht y),
    tsum_mul_tricomiModeCoeff hψ ht x y]

/-- **Spatial Covariance Formula**: for every `t ≥ 0` and `x, y ∈ ℝ`,
`covariance (U(t, x)) (U(t, y)) P =
(1 / π) * ∫ ρ in Ioi 0, cos(ρ * |x - y|) * ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem covariance_tricomiMildSolution_space (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    covariance (tricomiMildSolution ψ z t x) (tricomiMildSolution ψ z t y) P =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ),
        Real.cos (ρ * |x - y|) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  rw [tricomiMildSolution_eq_doubleGaussianSum ψ z ht x,
    tricomiMildSolution_eq_doubleGaussianSum ψ z ht y,
    hz.covariance_doubleGaussianSum
      (c₁ := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
      (c₂ := fun m n ↦ tricomiModeCoeff (ψ m) n t y)
      (summable_sq_tricomiModeCoeff hψ ht x) (summable_sq_tricomiModeCoeff hψ ht y),
    tsum_mul_tricomiModeCoeff hψ ht x y]

/-- **Spatial Increment Second-Moment Formula**: for every `t ≥ 0` and `x, y ∈ ℝ`,
`∫ ω, (U(t, x, ω) - U(t, y, ω)) ^ 2 ∂P =
(2 / π) * ∫ ρ in Ioi 0, (1 - cos(ρ * |x - y|)) * ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem integral_sq_sub_tricomiMildSolution_space (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    ∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z t y ω) ^ 2 ∂P =
      (2 / Real.pi) * ∫ ρ in Ioi (0 : ℝ),
        (1 - Real.cos (ρ * |x - y|)) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  have hUx := memLp_two_tricomiMildSolution hz hψ ht x
  have hUy := memLp_two_tricomiMildSolution hz hψ ht y
  have hint_x : Integrable (fun ω ↦ (tricomiMildSolution ψ z t x ω) ^ 2) P := hUx.integrable_sq
  have hint_y : Integrable (fun ω ↦ (tricomiMildSolution ψ z t y ω) ^ 2) P := hUy.integrable_sq
  have hint_xy : Integrable
      (fun ω ↦ tricomiMildSolution ψ z t x ω * tricomiMildSolution ψ z t y ω) P :=
    hUx.integrable_mul hUy
  have hexp : (fun ω ↦ (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z t y ω) ^ 2) =
      fun ω ↦ ((tricomiMildSolution ψ z t x ω) ^ 2 + (tricomiMildSolution ψ z t y ω) ^ 2) -
        2 * (tricomiMildSolution ψ z t x ω * tricomiMildSolution ψ z t y ω) :=
    funext fun _ ↦ by ring
  rw [hexp,
    integral_sub (f := fun ω ↦ (tricomiMildSolution ψ z t x ω) ^ 2 +
        (tricomiMildSolution ψ z t y ω) ^ 2)
      (g := fun ω ↦ 2 * (tricomiMildSolution ψ z t x ω * tricomiMildSolution ψ z t y ω))
      (hint_x.add hint_y) (hint_xy.const_mul 2),
    integral_add (f := fun ω ↦ (tricomiMildSolution ψ z t x ω) ^ 2)
      (g := fun ω ↦ (tricomiMildSolution ψ z t y ω) ^ 2) hint_x hint_y,
    integral_const_mul,
    integral_sq_tricomiMildSolution hz hψ ht x, integral_sq_tricomiMildSolution hz hψ ht y,
    integral_tricomiMildSolution_mul_space hz hψ ht x y]
  have hK_int := integrableOn_integral_sq_tricomiPropagator ht
  have hcos_int : IntegrableOn
      (fun ρ : ℝ ↦ Real.cos (ρ * |x - y|) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2)
      (Ioi (0 : ℝ)) := by
    have hcont : ContinuousOn (fun ρ : ℝ ↦ Real.cos (ρ * |x - y|) *
        ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2) (Ioi (0 : ℝ)) :=
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn).mul
        ((continuousOn_integral_sq_tricomiPropagator t).mono Ioi_subset_Ici_self)
    refine hK_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) (.of_forall fun ρ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)]
    exact mul_le_of_le_one_left
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _) (Real.abs_cos_le_one _)
  have hsub_int : ∫ ρ in Ioi (0 : ℝ),
      (1 - Real.cos (ρ * |x - y|)) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 =
      (∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2) -
        ∫ ρ in Ioi (0 : ℝ),
          Real.cos (ρ * |x - y|) * ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
    rw [← integral_sub hK_int hcos_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by ring
  rw [hsub_int]
  ring

/-- **Temporal Increment Second-Moment Formula**: for `0 ≤ s ≤ t` and `x ∈ ℝ`,
`∫ ω, (U(t, x, ω) - U(s, x, ω)) ^ 2 ∂P = (1 / π) * ∫ ρ in Ioi 0,
((∫ r in 0..s, (C(t, r, ρ) - C(s, r, ρ)) ^ 2) + (∫ r in s..t, C(t, r, ρ) ^ 2))`. -/
theorem integral_sq_sub_tricomiMildSolution_time (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    ∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2 ∂P =
      (1 / Real.pi) * ∫ ρ in Ioi (0 : ℝ),
        ((∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) +
          (∫ r in s..t, (tricomiPropagator t r ρ) ^ 2)) := by
  have ht : 0 ≤ t := hs.trans hst
  have hae := hz.doubleGaussianSum_sub_ae_eq
    (c₁ := fun m n ↦ tricomiModeCoeff (ψ m) n t x)
    (c₂ := fun m n ↦ tricomiModeCoeff (ψ m) n s x)
    (summable_sq_tricomiModeCoeff hψ ht x) (summable_sq_tricomiModeCoeff hψ hs x)
  have hae_sq : (fun ω ↦ (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2) =ᵐ[P]
      fun ω ↦ (doubleGaussianSum z
        (fun m n ↦ tricomiModeCoeff (ψ m) n t x - tricomiModeCoeff (ψ m) n s x) ω) ^ 2 := by
    filter_upwards [hae] with ω hω
    rw [tricomiMildSolution_of_nonneg ψ z ht x, tricomiMildSolution_of_nonneg ψ z hs x, ← hω]
  rw [integral_congr_ae hae_sq,
    hz.integral_sq_doubleGaussianSum
      (c := fun m n ↦ tricomiModeCoeff (ψ m) n t x - tricomiModeCoeff (ψ m) n s x)
      (summable_sq_sub_tricomiModeCoeff_time hψ hs hst x),
    tsum_sq_sub_tricomiModeCoeff_time hψ hs hst x]

/-- Split form `I_1 + I_2` of the temporal increment second moment for `0 ≤ s ≤ t`. -/
theorem integral_sq_sub_tricomiMildSolution_time_split (hz : IsStdGaussianArray P z)
    (hψ : IsSmoothHalfLineONB ψ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    ∫ ω, (tricomiMildSolution ψ z t x ω - tricomiMildSolution ψ z s x ω) ^ 2 ∂P =
      (1 / Real.pi) *
        ((∫ ρ in Ioi (0 : ℝ),
            ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) +
          (∫ ρ in Ioi (0 : ℝ), ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2)) := by
  rw [integral_sq_sub_tricomiMildSolution_time hz hψ hs hst x,
    integral_add (integrableOn_integral_sq_sub_tricomiPropagator hs hst)
      (integrableOn_intervalIntegral_sq_tricomiPropagator hs hst)]

end MainTheorem

/-! ### 4. Variance disproof for the literal `(2π) ^ (-1)` mode prefactor and concrete witness -/

/-- Exact scaling relation `tricomiModeCoeffLiteral ψ n t x = (√(2π))⁻¹ * tricomiModeCoeff`. -/
theorem tricomiModeCoeffLiteral_eq_inv_sqrt_mul (ψ : ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    tricomiModeCoeffLiteral ψ n t x =
      (Real.sqrt (2 * Real.pi))⁻¹ * tricomiModeCoeff ψ n t x := by
  rw [tricomiModeCoeffLiteral_eq_re, tricomiModeCoeff_def, tricomiModeCoeffComplex_def,
    ← Complex.re_ofReal_mul]; congr 1
  set c : ℝ := Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h2pi : (2 * Real.pi : ℝ) = c * c := by rw [← sq, hc_sq]
  rw [h2pi]
  push_cast
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  field_simp [hc_ne]

/-- Random series built from the literal `(2π) ^ (-1)` mode prefactor `tricomiModeCoeffLiteral`. -/
def tricomiMildSolutionLiteral {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (t x : ℝ) (ω : Ω) : ℝ :=
  if 0 ≤ t then doubleGaussianSum z (fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x) ω else 0
/-- Definitional unfolding of `tricomiMildSolutionLiteral`. -/
theorem tricomiMildSolutionLiteral_def {Ω : Type*} (ψ : ℕ → ℝ → ℝ) (z : ℕ → ℕ → Ω → ℝ)
    (t x : ℝ) (ω : Ω) :
    tricomiMildSolutionLiteral ψ z t x ω =
      if 0 ≤ t then doubleGaussianSum z (fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x) ω else 0 :=
  (rfl)

/-- Square-summability of `tricomiModeCoeffLiteral` over `ℕ × ℕ` (`0 ≤ t`). -/
theorem summable_sq_tricomiModeCoeffLiteral {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Summable (fun p : ℕ × ℕ ↦ (tricomiModeCoeffLiteral (ψ p.1) p.2 t x) ^ 2) := by
  simp_rw [tricomiModeCoeffLiteral_eq_inv_sqrt_mul, mul_pow]
  exact (summable_sq_tricomiModeCoeff hψ ht x).mul_left _

/-- Sum of squares of `tricomiModeCoeffLiteral`: the literal `(2π) ^ (-1)` prefactor produces
`(1 / (2 * π ^ 2)) * ∫ ρ in Ioi 0, ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem tsum_sq_tricomiModeCoeffLiteral {ψ : ℕ → ℝ → ℝ} (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∑' p : ℕ × ℕ, (tricomiModeCoeffLiteral (ψ p.1) p.2 t x) ^ 2 =
      (1 / (2 * Real.pi ^ 2)) *
        ∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  simp_rw [tricomiModeCoeffLiteral_eq_inv_sqrt_mul, mul_pow]
  rw [tsum_mul_left, tsum_sq_tricomiModeCoeff hψ ht x, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp [Real.pi_ne_zero]

/-- **Variance of `tricomiMildSolutionLiteral`**: for `t ≥ 0` and `x ∈ ℝ`,
`variance (tricomiMildSolutionLiteral ψ z t x) P =
(1 / (2 * π ^ 2)) * ∫ ρ in Ioi 0, ∫ s in 0..t, (tricomiPropagator t s ρ) ^ 2`. -/
theorem variance_tricomiMildSolutionLiteral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ}
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    variance (tricomiMildSolutionLiteral ψ z t x) P =
      (1 / (2 * Real.pi ^ 2)) *
        ∫ ρ in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t, (tricomiPropagator t s ρ) ^ 2 := by
  have heq : tricomiMildSolutionLiteral ψ z t x =
      doubleGaussianSum z (fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x) :=
    funext fun ω ↦ by rw [tricomiMildSolutionLiteral_def, ite_eq_left ht]
  rw [heq, hz.variance_doubleGaussianSum
      (c := fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x)
      (summable_sq_tricomiModeCoeffLiteral hψ ht x),
    tsum_sq_tricomiModeCoeffLiteral hψ ht x]

/-- **`tricomiMildSolutionLiteral` solves the `(2π) ^ (-1 / 2)`-rescaled white-noise problem**:
it is a mild solution with respect to `(m, n, ω) ↦ (√(2π))⁻¹ * z m n ω`. -/
theorem isTricomiMildSolution_rescaled_tricomiMildSolutionLiteral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ}
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ) :
    IsTricomiMildSolution P ψ (fun m n ω ↦ (Real.sqrt (2 * Real.pi))⁻¹ * z m n ω)
      (tricomiMildSolutionLiteral ψ z) := by
  let z' : ℕ → ℕ → Ω → ℝ := fun m n ω ↦ (Real.sqrt (2 * Real.pi))⁻¹ * z m n ω
  refine ⟨tricomiApproxSolution ψ z',
    fun N ↦ .of_forall (isClassicalTricomiSolution_tricomiApproxSolution hψ z' N),
    fun t ht x ↦ ?_⟩
  have hpart (N : ℕ) : tricomiApproxSolution ψ z' N t x =
      doubleGaussianPartialSum z (fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x) N := by
    ext ω
    simp only [tricomiApproxSolution_def, doubleGaussianPartialSum_def, z',
      tricomiModeCoeffLiteral_eq_inv_sqrt_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : tricomiMildSolutionLiteral ψ z t x =
      doubleGaussianSum z (fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x) :=
    funext fun ω ↦ by rw [tricomiMildSolutionLiteral_def, ite_eq_left ht]
  rw [hsum]
  simp_rw [hpart]
  exact ⟨hz.memLp_two_doubleGaussianSum
      (c := fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x)
      (summable_sq_tricomiModeCoeffLiteral hψ ht x),
    hz.tendsto_eLpNorm_doubleGaussianPartialSum
      (c := fun m n ↦ tricomiModeCoeffLiteral (ψ m) n t x)
      (summable_sq_tricomiModeCoeffLiteral hψ ht x)⟩

/-- **Variance Discrepancy for `t > 0`**: at every positive time `t > 0`, the variance of
`tricomiMildSolutionLiteral` (`1 / (2 * π ^ 2)` prefactor) is strictly smaller than, and hence not
equal to, the variance of the mild solution `tricomiMildSolution` (`1 / π` prefactor). -/
theorem variance_tricomiMildSolutionLiteral_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ}
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    variance (tricomiMildSolutionLiteral ψ z t x) P ≠
      variance (tricomiMildSolution ψ z t x) P := by
  rw [variance_tricomiMildSolutionLiteral hz hψ ht.le x,
    variance_tricomiMildSolution hz hψ ht.le x]
  have hI_pos := integral_integral_sq_tricomiPropagator_pos ht
  intro heq
  have hc_eq : 1 / (2 * Real.pi ^ 2) = 1 / Real.pi := mul_right_cancel₀ hI_pos.ne' heq
  have hpi : 2 * Real.pi = 1 := by
    have h1 := Real.pi_ne_zero
    field_simp [h1] at hc_eq
    linarith
  linarith [Real.two_le_pi]

/-- **Disproof of `IsTricomiMildSolution` for the Literal `(2π) ^ (-1)` Prefactor**: for every
standard Gaussian array `(P, z)` and smooth half-line orthonormal basis `ψ`,
`tricomiMildSolutionLiteral ψ z` is not a mild solution of the unit white-noise Tricomi problem. -/
theorem not_isTricomiMildSolution_tricomiMildSolutionLiteral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ : ℕ → ℝ → ℝ} {z : ℕ → ℕ → Ω → ℝ}
    (hz : IsStdGaussianArray P z) (hψ : IsSmoothHalfLineONB ψ) :
    ¬ IsTricomiMildSolution P ψ z (tricomiMildSolutionLiteral ψ z) := by
  intro hsol
  have hae := eq_ae_tricomiMildSolution_of_isTricomiMildSolution hz hψ hsol zero_le_one 0
  have hvar_eq : variance (tricomiMildSolutionLiteral ψ z 1 0) P =
      variance (tricomiMildSolution ψ z 1 0) P :=
    variance_congr hae
  exact variance_tricomiMildSolutionLiteral_ne hz hψ zero_lt_one 0 hvar_eq

/-- **Joint Intended-Domain Non-Vacuity Witness and Concrete Prefactor Counterexample**:
on the canonical infinite Gaussian product space `(stdGaussianArraySpace, stdGaussianArrayMeasure)`
with smooth Laguerre temporal basis `laguerreHalfLineBasis`, `tricomiMildSolution` is a genuine
Gaussian mild solution with strictly positive variance at `t = 1`, whereas
`tricomiMildSolutionLiteral` fails `IsTricomiMildSolution`. -/
theorem canon_mildSolution_and_not_literal :
    IsTricomiMildSolution stdGaussianArrayMeasure laguerreHalfLineBasis stdGaussianArrayCoord
      (tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord) ∧
    0 < variance
      (tricomiMildSolution laguerreHalfLineBasis stdGaussianArrayCoord 1 0)
      stdGaussianArrayMeasure ∧
    ¬ IsTricomiMildSolution stdGaussianArrayMeasure laguerreHalfLineBasis stdGaussianArrayCoord
      (tricomiMildSolutionLiteral laguerreHalfLineBasis stdGaussianArrayCoord) :=
  ⟨isTricomiMildSolution_tricomiMildSolution isStdGaussianArray_stdGaussianArrayCoord
      isSmoothHalfLineONB_laguerreHalfLineBasis,
    variance_tricomiMildSolution_pos isStdGaussianArray_stdGaussianArrayCoord
      isSmoothHalfLineONB_laguerreHalfLineBasis zero_lt_one 0,
    not_isTricomiMildSolution_tricomiMildSolutionLiteral isStdGaussianArray_stdGaussianArrayCoord
      isSmoothHalfLineONB_laguerreHalfLineBasis⟩

end Papers.arxiv_2606_04950
