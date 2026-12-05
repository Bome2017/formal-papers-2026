/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Susceptibility Laplace Transform and Exponential Tilting

This module develops the analytic and measure-theoretic foundation for heterogeneous SIR models
with persistent individual susceptibility marks distributed according to a probability measure `μ`
supported on `[0, ∞)`.

## Main declarations

- `Papers.«arxiv-2608.22122».susceptibilityLaplace`: the Laplace transform
  `G(a) = ∫ x, exp (-a * x) ∂μ`.
- `Papers.«arxiv-2608.22122».susceptibilityLaplaceDeriv`: the derivative
  `G'(a) = -∫ x, x * exp (-a * x) ∂μ`.
- `Papers.«arxiv-2608.22122».lipschitzOnWith_susceptibilityLaplace`: global Lipschitz continuity
  of `G` on `[0, ∞)` with constant `∫ x, x ∂μ`.
- `Papers.«arxiv-2608.22122».tiltedSusceptibilityMeasure` and
  `Papers.«arxiv-2608.22122».tiltedSusceptibilityMean`: the exponentially tilted measure
  `μ_a(dλ) = exp(-a λ) μ(dλ) / G(a)` and mean susceptibility `λ̄(a) = -G'(a)/G(a)`.
- `Papers.«arxiv-2608.22122».hasDerivAt_tiltedSusceptibilityMean`: the selection identity
  `λ̄'(a) = -Var_a(Λ) ≤ 0`.
- `Papers.«arxiv-2608.22122».susceptibilityLaplaceInv` and
  `Papers.«arxiv-2608.22122».compartmentIncidenceCoeff`: the inverse transform `G⁻¹` on `(p₀, 1]`
  and the compartment-variable incidence coefficient `ψ(x) = λ̄(G⁻¹(x))`.

## Source correspondence

- Section 2.1 (`eq:Ga`): `susceptibilityLaplace`, `hasDerivAt_susceptibilityLaplace`, and
  `lipschitzOnWith_susceptibilityLaplace`.
- Section 3.1 (`eq:mu_a`, `eq:la_a`): `tiltedSusceptibilityMeasure`,
  `tiltedSusceptibilityMean`, and `tiltedSusceptibilityMean_eq_neg_deriv_div`.
- Section 3.2 (`prop:selection`): `hasDerivAt_tiltedSusceptibilityMean`,
  `tiltedSusceptibilityMean_antitoneOn`, and `tiltedSusceptibilityMean_strictAntiOn`.
- Section 3.3: `susceptibilityLaplaceInv` and `compartmentIncidenceCoeff`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

/-- Almost-everywhere nonnegativity of the identity on `[0, ∞)`-supported measures. -/
theorem ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  convert hμ using 2
  ext x
  simp [not_le]

/-- A real random variable with law `μ` supported on `[0, ∞)` has nonnegative expectation. -/
theorem integral_id_nonneg {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    0 ≤ ∫ x, x ∂μ :=
  integral_nonneg_of_ae (ae_nonneg_of_Iio_zero hμ)

/-- Laplace transform `G(a) = ∫ exp(-a * x) ∂μ` of a susceptibility distribution `μ` on `[0, ∞)`. -/
@[expose] noncomputable def susceptibilityLaplace (μ : Measure ℝ) (a : ℝ) : ℝ :=
  ∫ x, Real.exp (-a * x) ∂μ

/-- Definitional unfolding of `susceptibilityLaplace`. -/
theorem susceptibilityLaplace_def (μ : Measure ℝ) (a : ℝ) :
    susceptibilityLaplace μ a = ∫ x, Real.exp (-a * x) ∂μ :=
  rfl

/-- Connection between `susceptibilityLaplace` and Mathlib's moment generating function `mgf`. -/
theorem susceptibilityLaplace_eq_mgf_neg (μ : Measure ℝ) (a : ℝ) :
    susceptibilityLaplace μ a = mgf id μ (-a) := by
  simp [susceptibilityLaplace, mgf]

/-- At `a = 0`, the Laplace transform of a probability measure equals `1`. -/
@[simp]
theorem susceptibilityLaplace_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    susceptibilityLaplace μ 0 = 1 := by
  simp [susceptibilityLaplace]

/-- The susceptibility Laplace transform is always nonnegative. -/
theorem susceptibilityLaplace_nonneg (μ : Measure ℝ) (a : ℝ) :
    0 ≤ susceptibilityLaplace μ a :=
  integral_nonneg fun _ ↦ Real.exp_nonneg _

/-- For `a ≥ 0` and finite `μ` supported on `[0, ∞)`, `x ↦ exp(-a * x)` is `μ`-integrable. -/
theorem integrable_exp_neg_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x ↦ Real.exp (-a * x)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- For `a ≥ 0` and a probability measure `μ` on `[0, ∞)`, `0 < G(a)`. -/
theorem susceptibilityLaplace_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    0 < susceptibilityLaplace μ a := by
  rw [susceptibilityLaplace_eq_mgf_neg]
  exact mgf_pos (integrable_exp_neg_mul hμ ha)

/-- For `a ≥ 0` and a probability measure `μ` on `[0, ∞)`, `G(a) ≤ 1`. -/
theorem susceptibilityLaplace_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplace μ a ≤ 1 := by
  calc
    susceptibilityLaplace μ a ≤ ∫ _, (1 : ℝ) ∂μ := by
      refine integral_mono_ae (integrable_exp_neg_mul hμ ha) (integrable_const 1) ?_
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = 1 := by simp

/-- `susceptibilityLaplace μ` is antitone on `[0, ∞)`. -/
theorem susceptibilityLaplace_antitoneOn {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) :
    AntitoneOn (susceptibilityLaplace μ) (Ici 0) := by
  intro a ha b hb hab
  refine integral_mono_ae (integrable_exp_neg_mul hμ hb) (integrable_exp_neg_mul hμ ha) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- If `μ.real {0} < 1`, then `susceptibilityLaplace μ` is strictly decreasing on `[0, ∞)`. -/
theorem susceptibilityLaplace_strictAntiOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hp0 : μ.real {0} < 1) :
    StrictAntiOn (susceptibilityLaplace μ) (Ici 0) := by
  intro a ha b hb hab
  have hle := susceptibilityLaplace_antitoneOn hμ ha hb hab.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hae : (fun x ↦ Real.exp (-b * x)) =ᵐ[μ] (fun x ↦ Real.exp (-a * x)) := by
    refine (integral_eq_iff_of_ae_le (integrable_exp_neg_mul hμ hb)
      (integrable_exp_neg_mul hμ ha) ?_).mp heq
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsub : {x : ℝ | 0 < x} ⊆ {x : ℝ | Real.exp (-b * x) ≠ Real.exp (-a * x)} := by
    intro x hx hxeq
    have h1 : -b * x = -a * x := Real.exp_injective hxeq
    have h2 : (a - b) * x = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith [show (0 : ℝ) < x from hx]
  have hzero : μ (Ioi 0) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  have huniv : μ univ = μ (Iio 0) + μ {0} + μ (Ioi 0) := by
    have h1 : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
    have h2 : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [h1, measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, h2,
      measure_union (by simp) (measurableSet_singleton 0)]
  rw [measure_univ, hμ, hzero, zero_add, add_zero] at huniv
  have hreal : μ.real {0} = 1 := by
    simp [Measure.real, ← huniv]
  linarith

/-- As `a → ∞`, `G(a) → μ.real {0}` (the completely resistant atom). -/
theorem tendsto_susceptibilityLaplace_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) :
    Tendsto (susceptibilityLaplace μ) atTop (𝓝 (μ.real {0})) := by
  have hlim : Tendsto (fun n : ℕ ↦ susceptibilityLaplace μ n) atTop (𝓝 (μ.real {0})) := by
    have hpt : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * x)) atTop
        (𝓝 (({0} : Set ℝ).indicator 1 x)) := by
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      rcases eq_or_lt_of_le hx with rfl | hpos
      · simp
      · simp only [mem_singleton_iff, ne_of_gt hpos, not_false_eq_true, indicator_of_notMem]
        have hrew : (fun n : ℕ ↦ Real.exp (-(n : ℝ) * x)) =
            fun n : ℕ ↦ Real.exp ((-x) * (n : ℝ)) := by
          ext n
          ring_nf
        rw [hrew]
        exact Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
    have hdom : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖Real.exp (-(n : ℝ) * x)‖ ≤ (1 : ℝ) := by
      intro n
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hconv := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ by fun_prop) (integrable_const 1) hdom hpt
    have hind : ∫ x, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) x ∂μ = μ.real {0} := by
      rw [integral_indicator (measurableSet_singleton 0)]
      simp [Measure.real]
    rwa [hind] at hconv
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs ↦ ?_
  obtain ⟨U, hUsub, hUopen, hU0⟩ := mem_nhds_iff.mp hs
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen _ hU0
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ hδpos))
  refine eventually_atTop.mpr ⟨(M : ℝ), fun a ha ↦ ?_⟩
  have hlower : μ.real {0} ≤ susceptibilityLaplace μ a := by
    have h1 : ∫ x, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) x ∂μ = μ.real {0} := by
      rw [integral_indicator (measurableSet_singleton 0)]
      simp [Measure.real]
    rw [← h1]
    refine integral_mono_ae
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0))
      (integrable_exp_neg_mul hμ (le_trans (Nat.cast_nonneg M) ha)) ?_
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · simp [ne_of_gt hpos, Real.exp_nonneg]
  have hupper : susceptibilityLaplace μ a ≤ susceptibilityLaplace μ M :=
    susceptibilityLaplace_antitoneOn hμ (Nat.cast_nonneg M)
      (le_trans (Nat.cast_nonneg M) ha) ha
  have hM_ball := hM M le_rfl
  rw [Real.dist_eq, abs_lt] at hM_ball
  refine hUsub (hball ?_)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Derivative `G'(a) = -∫ x * exp(-a * x) ∂μ` of the susceptibility Laplace transform. -/
@[expose] noncomputable def susceptibilityLaplaceDeriv (μ : Measure ℝ) (a : ℝ) : ℝ :=
  -∫ x, x * Real.exp (-a * x) ∂μ

/-- Definitional unfolding of `susceptibilityLaplaceDeriv`. -/
theorem susceptibilityLaplaceDeriv_def (μ : Measure ℝ) (a : ℝ) :
    susceptibilityLaplaceDeriv μ a = -∫ x, x * Real.exp (-a * x) ∂μ :=
  rfl

/-- At `a = 0`, `G'(0) = -∫ x ∂μ`. -/
@[simp]
theorem susceptibilityLaplaceDeriv_zero (μ : Measure ℝ) :
    susceptibilityLaplaceDeriv μ 0 = -∫ x, x ∂μ := by
  simp [susceptibilityLaplaceDeriv]

/-- Integrability of `x ↦ x * exp(-a * x)` for `a ≥ 0` when `μ` has finite first moment. -/
theorem integrable_mul_exp_neg_mul {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x ↦ x * Real.exp (-a * x)) μ := by
  refine Integrable.mono' hm1 (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (Real.exp_nonneg _)), id_eq]
  exact mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (by nlinarith))

/-- For `a > 0`, `G` is differentiable at `a` with derivative `G'(a) = -∫ x * exp(-a * x) ∂μ`. -/
theorem hasDerivAt_susceptibilityLaplace {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (susceptibilityLaplace μ) (susceptibilityLaplaceDeriv μ a) a := by
  have h1 : HasDerivAt (fun b ↦ ∫ x, Real.exp (-b * x) ∂μ)
      (∫ x, (-x) * Real.exp (-a * x) ∂μ) a := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun b x ↦ Real.exp (-b * x))
      (F' := fun b x ↦ (-x) * Real.exp (-b * x))
      (Ioi_mem_nhds ha)
      (Eventually.of_forall fun b ↦ by fun_prop)
      (integrable_exp_neg_mul hμ ha.le) (by fun_prop) ?_ hm1 ?_).2
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx b hb
      have hb0 : 0 ≤ b := le_of_lt hb
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx,
        abs_of_nonneg (Real.exp_nonneg _), id_eq]
      exact mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards with x b _
      simpa [mul_comm] using ((hasDerivAt_id b).neg.mul_const x).exp
  have h2 : ∫ x, (-x) * Real.exp (-a * x) ∂μ = susceptibilityLaplaceDeriv μ a := by
    have : (fun x : ℝ ↦ (-x) * Real.exp (-a * x)) = fun x : ℝ ↦ -(x * Real.exp (-a * x)) := by
      ext x
      ring
    rw [this, integral_neg, susceptibilityLaplaceDeriv_def]
  rwa [h2] at h1

/-- Right-differentiability of `G` on `[0, ∞)` (including at `a = 0`) under finite first moment. -/
theorem hasDerivWithinAt_susceptibilityLaplace_Ici {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (susceptibilityLaplace μ) (susceptibilityLaplaceDeriv μ a) (Ici 0) a := by
  by_cases hpos : 0 < a
  · exact (hasDerivAt_susceptibilityLaplace hμ hm1 hpos).hasDerivWithinAt
  · obtain rfl : a = 0 := le_antisymm (not_lt.mp hpos) ha
    refine hasDerivWithinAt_iff_tendsto_slope.mpr ?_
    have hpt : ∀ᶠ b in 𝓝[>] (0 : ℝ),
        ∀ᵐ x ∂μ, ‖(b - 0)⁻¹ • (Real.exp (-b * x) - Real.exp (-0 * x))‖ ≤ x := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hbpos : 0 < b := hb
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      rw [sub_zero, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hbpos)]
      have hle1 : Real.exp (-b * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hge1 : 1 - b * x ≤ Real.exp (-b * x) := by
        have := Real.add_one_le_exp (-b * x)
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle1), inv_mul_le_iff₀ hbpos]
      linarith
    have hlim : ∀ᵐ x ∂μ, Tendsto
        (fun b : ℝ ↦ (b - 0)⁻¹ • (Real.exp (-b * x) - Real.exp (-0 * x)))
        (𝓝[>] 0) (𝓝 (-x)) := by
      filter_upwards with x
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * x)) (-x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const x).exp
      have h0 := hd.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun b (hb : b ∈ Ioi 0) ↦ ne_of_gt hb)
      simpa [sub_zero, zero_add] using h0
    have hdom := tendsto_integral_filter_of_dominated_convergence (fun x ↦ x)
      (Eventually.of_forall fun b ↦ by fun_prop) hpt hm1 hlim
    have hrew : (fun b : ℝ ↦ (b - 0)⁻¹ •
        (susceptibilityLaplace μ b - susceptibilityLaplace μ 0)) =ᶠ[𝓝[>] 0]
        (fun b : ℝ ↦ ∫ x, (b - 0)⁻¹ • (Real.exp (-b * x) - Real.exp (-0 * x)) ∂μ) := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb0 : 0 ≤ b := le_of_lt hb
      rw [susceptibilityLaplace_def, susceptibilityLaplace_def,
        ← integral_sub (integrable_exp_neg_mul hμ hb0) (integrable_exp_neg_mul hμ le_rfl),
        ← integral_smul]
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext x
      simp [lt_iff_le_and_ne, eq_comm]
    have hslope : slope (susceptibilityLaplace μ) 0 =
        fun b ↦ (b - 0)⁻¹ • (susceptibilityLaplace μ b - susceptibilityLaplace μ 0) := rfl
    rw [hset, hslope]
    have hlim0 : ∫ x, (-x) ∂μ = susceptibilityLaplaceDeriv μ 0 := by
      simp only [susceptibilityLaplaceDeriv_def, neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact integral_neg _
    rw [← hlim0]
    exact hdom.congr' hrew.symm

/-- Uniform derivative bound `|G'(a)| ≤ ∫ x ∂μ` on `[0, ∞)`. -/
theorem abs_susceptibilityLaplaceDeriv_le {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) {a : ℝ} (ha : 0 ≤ a) :
    |susceptibilityLaplaceDeriv μ a| ≤ ∫ x, x ∂μ := by
  rw [susceptibilityLaplaceDeriv_def, abs_neg,
    abs_of_nonneg (integral_nonneg_of_ae ?_)]
  · refine integral_mono_ae (integrable_mul_exp_neg_mul hμ hm1 ha) hm1 ?_
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
    exact mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (by nlinarith))
  · filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
    exact mul_nonneg hx (Real.exp_nonneg _)

/-- `susceptibilityLaplace μ` is globally Lipschitz on `[0, ∞)` with constant `m₁ = ∫ x ∂μ`. -/
theorem lipschitzOnWith_susceptibilityLaplace {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) :
    LipschitzOnWith (Real.toNNReal (∫ x, x ∂μ))
      (susceptibilityLaplace μ) (Ici 0) := by
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun a ha ↦ hasDerivWithinAt_susceptibilityLaplace_Ici hμ hm1 ha) ?_
  intro a ha
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (integral_id_nonneg hμ),
    Real.norm_eq_abs]
  exact abs_susceptibilityLaplaceDeriv_le hμ hm1 ha

/-- Explicit Lipschitz inequality `|G(a) - G(b)| ≤ (∫ x ∂μ) * |a - b|` for `a, b ≥ 0`. -/
theorem abs_susceptibilityLaplace_sub_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |susceptibilityLaplace μ a - susceptibilityLaplace μ b| ≤ (∫ x, x ∂μ) * |a - b| := by
  have hlip := (lipschitzOnWith_susceptibilityLaplace hμ hm1).dist_le_mul a ha b hb
  rw [Real.coe_toNNReal _ (integral_id_nonneg hμ)] at hlip
  simpa [Real.dist_eq] using hlip

/-- Continuity of `susceptibilityLaplace μ` on `[0, ∞)` when `μ` has finite first moment. -/
theorem continuousOn_susceptibilityLaplace {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) :
    ContinuousOn (susceptibilityLaplace μ) (Ici 0) :=
  (lipschitzOnWith_susceptibilityLaplace hμ hm1).continuousOn

/-- Exponentially tilted susceptibility distribution `μ_a(dλ) = exp(-a λ) μ(dλ) / G(a)`. -/
@[expose] noncomputable def tiltedSusceptibilityMeasure (μ : Measure ℝ) (a : ℝ) : Measure ℝ :=
  μ.tilted (fun x ↦ -a * x)

/-- Definitional unfolding of `tiltedSusceptibilityMeasure`. -/
theorem tiltedSusceptibilityMeasure_def (μ : Measure ℝ) (a : ℝ) :
    tiltedSusceptibilityMeasure μ a = μ.tilted (fun x ↦ -a * x) :=
  rfl

/-- Mean susceptibility `λ̄(a) = ∫ x ∂μ_a` among individuals remaining susceptible at pressure `a`.
-/
@[expose] noncomputable def tiltedSusceptibilityMean (μ : Measure ℝ) (a : ℝ) : ℝ :=
  ∫ x, x ∂(tiltedSusceptibilityMeasure μ a)

/-- Definitional unfolding of `tiltedSusceptibilityMean`. -/
theorem tiltedSusceptibilityMean_def (μ : Measure ℝ) (a : ℝ) :
    tiltedSusceptibilityMean μ a = ∫ x, x ∂(tiltedSusceptibilityMeasure μ a) :=
  rfl

/-- `tiltedSusceptibilityMeasure μ a` is a probability measure for `a ≥ 0`. -/
theorem isProbabilityMeasure_tiltedSusceptibilityMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    IsProbabilityMeasure (tiltedSusceptibilityMeasure μ a) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_mul hμ ha)

/-- Tilted measure remains supported on `[0, ∞)`. -/
theorem tiltedSusceptibilityMeasure_Iio_zero (μ : Measure ℝ) (hμ : μ (Iio 0) = 0) (a : ℝ) :
    tiltedSusceptibilityMeasure μ a (Iio 0) = 0 :=
  tilted_absolutelyContinuous μ _ hμ

/-- Identity `λ̄(a) = -G'(a) / G(a)` (Equation `eq:la_a`). -/
theorem tiltedSusceptibilityMean_eq_neg_deriv_div (μ : Measure ℝ) (a : ℝ) :
    tiltedSusceptibilityMean μ a = -susceptibilityLaplaceDeriv μ a / susceptibilityLaplace μ a := by
  rw [tiltedSusceptibilityMean, tiltedSusceptibilityMeasure, integral_tilted,
    susceptibilityLaplaceDeriv_def, neg_neg, ← susceptibilityLaplace_def]
  have h1 : (fun x : ℝ ↦ (Real.exp (-a * x) / susceptibilityLaplace μ a) • x) =
      fun x : ℝ ↦ (susceptibilityLaplace μ a)⁻¹ * (x * Real.exp (-a * x)) := by
    ext x
    simp [smul_eq_mul]
    ring
  rw [h1, integral_const_mul, div_eq_inv_mul]

/-- At `a = 0`, `λ̄(0) = ∫ x ∂μ`. -/
@[simp]
theorem tiltedSusceptibilityMean_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    tiltedSusceptibilityMean μ 0 = ∫ x, x ∂μ := by
  simp [tiltedSusceptibilityMean, tiltedSusceptibilityMeasure]

/-- For `a ≥ 0`, `λ̄(a) ≥ 0`. -/
theorem tiltedSusceptibilityMean_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ tiltedSusceptibilityMean μ a := by
  have _ := isProbabilityMeasure_tiltedSusceptibilityMeasure hμ ha
  exact integral_id_nonneg (tiltedSusceptibilityMeasure_Iio_zero μ hμ a)

/-- Integrability of `x ↦ x^2 * exp(-a * x)` for `a ≥ 0` under finite second moment. -/
theorem integrable_sq_mul_exp_neg_mul {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x)) μ := by
  refine Integrable.mono' hm2 (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right (sq_nonneg x) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Under finite second moment, `id` belongs to `L²(μ_a)` for all `a ≥ 0`. -/
theorem memLp_two_id_tiltedSusceptibilityMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {a : ℝ} (ha : 0 ≤ a) :
    MemLp id 2 (tiltedSusceptibilityMeasure μ a) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  rw [tiltedSusceptibilityMeasure, integrable_tilted_iff (integrable_exp_neg_mul hμ ha)]
  have hrew : (fun x : ℝ ↦ Real.exp (-a * x) • (id x ^ 2)) =
      fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x) := by
    ext x
    simp [smul_eq_mul, mul_comm]
  rw [hrew]
  exact integrable_sq_mul_exp_neg_mul hμ hm2 ha

/-- Second derivative of `G` at `a > 0` under finite second moment. -/
theorem hasDerivAt_susceptibilityLaplaceDeriv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (susceptibilityLaplaceDeriv μ) (∫ x : ℝ, x ^ 2 * Real.exp (-a * x) ∂μ) a := by
  have hm1 : Integrable id μ := by
    have hmem : MemLp id 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).mpr hm2
    exact (hmem.mono_exponent one_le_two).integrable le_rfl
  have h1 : HasDerivAt (fun b ↦ ∫ x, x * Real.exp (-b * x) ∂μ)
      (∫ x, -(x ^ 2 * Real.exp (-a * x)) ∂μ) a := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun b x ↦ x * Real.exp (-b * x))
      (F' := fun b x ↦ -(x ^ 2 * Real.exp (-b * x)))
      (Ioi_mem_nhds ha)
      (Eventually.of_forall fun b ↦ by fun_prop)
      (integrable_mul_exp_neg_mul hμ hm1 ha.le) (by fun_prop) ?_ hm2 ?_).2
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx b hb
      have hb0 : 0 ≤ b := le_of_lt hb
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (sq_nonneg x) (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards with x b _
      simpa [mul_comm, mul_left_comm, mul_assoc, sq] using
        (((hasDerivAt_id b).neg.mul_const x).exp).const_mul x
  have h2 : ∫ x : ℝ, -(x ^ 2 * Real.exp (-a * x)) ∂μ =
      -∫ x : ℝ, x ^ 2 * Real.exp (-a * x) ∂μ :=
    integral_neg _
  rw [h2] at h1
  have h1n := h1.neg
  have h3 : (-fun b ↦ ∫ x, x * Real.exp (-b * x) ∂μ) = susceptibilityLaplaceDeriv μ := rfl
  rwa [h3, neg_neg] at h1n

/-- Selection identity (Proposition `prop:selection`): for `a > 0` and `𝔼[Λ²] < ∞`,
`λ̄'(a) = -Var_a(Λ)`. -/
theorem hasDerivAt_tiltedSusceptibilityMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (tiltedSusceptibilityMean μ) (-variance id (tiltedSusceptibilityMeasure μ a)) a := by
  have hm1 : Integrable id μ :=
    (((memLp_two_iff_integrable_sq (by fun_prop)).mpr hm2).mono_exponent one_le_two).integrable
      le_rfl
  have hG_pos : 0 < susceptibilityLaplace μ a := susceptibilityLaplace_pos hμ ha.le
  have hG_ne : susceptibilityLaplace μ a ≠ 0 := hG_pos.ne'
  have hquot := (hasDerivAt_susceptibilityLaplaceDeriv hμ hm2 ha).neg.div
    (hasDerivAt_susceptibilityLaplace hμ hm1 ha) hG_ne
  have hcongr : (fun b ↦ -susceptibilityLaplaceDeriv μ b / susceptibilityLaplace μ b) =ᶠ[𝓝 a]
      tiltedSusceptibilityMean μ := by
    filter_upwards with b
    exact (tiltedSusceptibilityMean_eq_neg_deriv_div μ b).symm
  refine (hquot.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  have hvar : variance id (tiltedSusceptibilityMeasure μ a) =
      (∫ x : ℝ, x ^ 2 ∂(tiltedSusceptibilityMeasure μ a)) - (tiltedSusceptibilityMean μ a) ^ 2 := by
    have _ := isProbabilityMeasure_tiltedSusceptibilityMeasure hμ ha.le
    rw [variance_eq_sub (memLp_two_id_tiltedSusceptibilityMeasure hμ hm2 ha.le)]
    simp [tiltedSusceptibilityMean]
  rw [hvar, tiltedSusceptibilityMean_eq_neg_deriv_div μ a]
  have h2nd : ∫ x : ℝ, x ^ 2 ∂(tiltedSusceptibilityMeasure μ a) =
      (∫ x : ℝ, x ^ 2 * Real.exp (-a * x) ∂μ) / susceptibilityLaplace μ a := by
    rw [tiltedSusceptibilityMeasure, integral_tilted, ← susceptibilityLaplace_def]
    have hrew : (fun x : ℝ ↦ (Real.exp (-a * x) / susceptibilityLaplace μ a) • (x ^ 2)) =
        fun x : ℝ ↦ (susceptibilityLaplace μ a)⁻¹ * (x ^ 2 * Real.exp (-a * x)) := by
      ext x
      simp [smul_eq_mul]
      ring
    rw [hrew, integral_const_mul, div_eq_inv_mul]
  rw [h2nd]
  simp only [Pi.neg_apply]
  field_simp [hG_ne]
  have hcomm : (∫ x : ℝ, x ^ 2 * Real.exp (-(x * a)) ∂μ) =
      ∫ x : ℝ, x ^ 2 * Real.exp (-(a * x)) ∂μ := by
    simp_rw [mul_comm _ a]
  rw [hcomm]
  ring

/-- Right-differentiability of `λ̄` at `a = 0` under finite second moment. -/
theorem hasDerivWithinAt_tiltedSusceptibilityMean_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (tiltedSusceptibilityMean μ)
      (-variance id (tiltedSusceptibilityMeasure μ a)) (Ici 0) a := by
  by_cases hpos : 0 < a
  · exact (hasDerivAt_tiltedSusceptibilityMean hμ hm2 hpos).hasDerivWithinAt
  · obtain rfl : a = 0 := le_antisymm (not_lt.mp hpos) ha
    have hm1 : Integrable id μ :=
      (((memLp_two_iff_integrable_sq (by fun_prop)).mpr hm2).mono_exponent one_le_two).integrable
        le_rfl
    have hG_deriv : HasDerivWithinAt (susceptibilityLaplace μ)
        (susceptibilityLaplaceDeriv μ 0) (Ici 0) 0 :=
      hasDerivWithinAt_susceptibilityLaplace_Ici hμ hm1 le_rfl
    have hGp_deriv : HasDerivWithinAt (susceptibilityLaplaceDeriv μ)
        (∫ x : ℝ, x ^ 2 * Real.exp (-0 * x) ∂μ) (Ici 0) 0 := by
      refine hasDerivWithinAt_iff_tendsto_slope.mpr ?_
      have hpt : ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∀ᵐ x ∂μ, ‖(b - 0)⁻¹ • (x * Real.exp (-b * x) - x * Real.exp (-0 * x))‖ ≤ x ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with b hb
        have hbpos : 0 < b := hb
        filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
        rw [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hbpos)]
        have hle1 : Real.exp (-b * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hge1 : 1 - b * x ≤ Real.exp (-b * x) := by
          have := Real.add_one_le_exp (-b * x)
          linarith
        have hnonpos : x * Real.exp (-b * x) - x ≤ 0 := by nlinarith
        rw [abs_of_nonpos hnonpos, inv_mul_le_iff₀ hbpos]
        nlinarith
      have hlim : ∀ᵐ x ∂μ, Tendsto
          (fun b : ℝ ↦ (b - 0)⁻¹ • (x * Real.exp (-b * x) - x * Real.exp (-0 * x)))
          (𝓝[>] 0) (𝓝 (-(x ^ 2))) := by
        filter_upwards with x
        have hd : HasDerivAt (fun t : ℝ ↦ x * Real.exp (-t * x)) (-(x ^ 2)) 0 := by
          simpa [mul_comm, mul_left_comm, mul_assoc, sq] using
            (((hasDerivAt_id (0 : ℝ)).neg.mul_const x).exp).const_mul x
        have h0 := hd.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun b (hb : b ∈ Ioi 0) ↦ ne_of_gt hb)
        simpa [sub_zero, zero_add] using h0
      have hdom := tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ x ^ 2)
        (Eventually.of_forall fun b ↦ by fun_prop) hpt hm2 hlim
      have hrew : (fun b : ℝ ↦ (b - 0)⁻¹ •
          (susceptibilityLaplaceDeriv μ b - susceptibilityLaplaceDeriv μ 0)) =ᶠ[𝓝[>] 0]
          (fun b : ℝ ↦ -∫ x, (b - 0)⁻¹ •
            (x * Real.exp (-b * x) - x * Real.exp (-0 * x)) ∂μ) := by
        filter_upwards [self_mem_nhdsWithin] with b hb
        have hb0 : 0 ≤ b := le_of_lt hb
        simp only [susceptibilityLaplaceDeriv_def, sub_neg_eq_add]
        rw [add_comm, ← sub_eq_add_neg,
          ← neg_sub (∫ x, x * Real.exp (-b * x) ∂μ) (∫ x, x * Real.exp (-0 * x) ∂μ),
          smul_neg, neg_inj,
          ← integral_sub (integrable_mul_exp_neg_mul hμ hm1 hb0)
            (integrable_mul_exp_neg_mul hμ hm1 le_rfl),
          ← integral_smul]
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
        ext x
        simp [lt_iff_le_and_ne, eq_comm]
      have hslope : slope (susceptibilityLaplaceDeriv μ) 0 =
          fun b ↦ (b - 0)⁻¹ •
            (susceptibilityLaplaceDeriv μ b -
              susceptibilityLaplaceDeriv μ 0) := rfl
      rw [hset, hslope]
      have hlim0 : -∫ x, -x ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 * Real.exp (-0 * x) ∂μ := by
        simp [integral_neg]
      rw [← hlim0]
      exact hdom.neg.congr' hrew.symm
    have hquot := hGp_deriv.neg.div hG_deriv (by simp)
    have hcongr :
        (fun b ↦ -susceptibilityLaplaceDeriv μ b / susceptibilityLaplace μ b) =ᶠ[𝓝[Ici 0] 0]
          tiltedSusceptibilityMean μ := by
      filter_upwards with b
      exact (tiltedSusceptibilityMean_eq_neg_deriv_div μ b).symm
    refine (hquot.congr_of_eventuallyEq hcongr.symm
      (tiltedSusceptibilityMean_eq_neg_deriv_div μ 0)).congr_deriv ?_
    have hvar : variance id (tiltedSusceptibilityMeasure μ 0) =
        (∫ x : ℝ, x ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 := by
      have h0 : (fun x : ℝ ↦ -0 * x) = (0 : ℝ → ℝ) := by
        ext x
        simp
      rw [tiltedSusceptibilityMeasure, h0, tilted_zero]
      change variance (fun x : ℝ ↦ x) μ = _
      rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hm2)]
      simp
    rw [hvar]
    simp only [Pi.neg_apply, susceptibilityLaplace_zero, susceptibilityLaplaceDeriv_zero, neg_zero,
      zero_mul, Real.exp_zero, mul_one, neg_neg]
    ring

/-- The effective susceptibility `λ̄(a)` is nonincreasing on `[0, ∞)`
(Proposition `prop:selection`). -/
theorem tiltedSusceptibilityMean_antitoneOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    AntitoneOn (tiltedSusceptibilityMean μ) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun a ↦ -variance id (tiltedSusceptibilityMeasure μ a)) (convex_Ici 0) ?_ ?_ ?_
  · exact fun a ha ↦ (hasDerivWithinAt_tiltedSusceptibilityMean_Ici hμ hm2 ha).continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    exact (hasDerivAt_tiltedSusceptibilityMean hμ hm2 ha).hasDerivWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    exact neg_nonpos.mpr (variance_nonneg id _)

/-- Strict decrease of `λ̄` on `[0, ∞)` when every tilted law `μ_a` is nondegenerate
(Proposition `prop:selection`). -/
theorem tiltedSusceptibilityMean_strictAntiOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hnondeg : ∀ a > 0, ∀ c : ℝ, tiltedSusceptibilityMeasure μ a ≠ Measure.dirac c) :
    StrictAntiOn (tiltedSusceptibilityMean μ) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun a ↦ -variance id (tiltedSusceptibilityMeasure μ a)) (convex_Ici 0) ?_ ?_ ?_
  · exact fun a ha ↦ (hasDerivWithinAt_tiltedSusceptibilityMean_Ici hμ hm2 ha).continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    exact (hasDerivAt_tiltedSusceptibilityMean hμ hm2 ha).hasDerivWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    have _ := isProbabilityMeasure_tiltedSusceptibilityMeasure hμ ha.le
    have hmem := memLp_two_id_tiltedSusceptibilityMeasure hμ hm2 ha.le
    have hpos : 0 < variance id (tiltedSusceptibilityMeasure μ a) := by
      refine lt_of_le_of_ne (variance_nonneg id _) fun h0 ↦ ?_
      have hae : ∀ᵐ x ∂(tiltedSusceptibilityMeasure μ a), x = tiltedSusceptibilityMean μ a :=
        ae_eq_integral_of_variance_eq_zero hmem h0.symm
      refine hnondeg a ha (tiltedSusceptibilityMean μ a) ?_
      let c := tiltedSusceptibilityMean μ a
      have hnull : (tiltedSusceptibilityMeasure μ a) ({c}ᶜ) = 0 := ae_iff.mp hae
      ext s hs
      by_cases hc : c ∈ s
      · have hcompl : (tiltedSusceptibilityMeasure μ a) (sᶜ) = 0 :=
          measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr hc)) hnull
        have hsum := measure_add_measure_compl (μ := tiltedSusceptibilityMeasure μ a) hs
        rw [measure_univ, hcompl, add_zero] at hsum
        simp [c, Measure.dirac_apply_of_mem hc, hsum]
      · have hsub : (tiltedSusceptibilityMeasure μ a) s = 0 :=
          measure_mono_null (subset_compl_singleton_iff.mpr hc) hnull
        simp [c, Measure.dirac_apply, hc, hsub]
    exact neg_lt_zero.mpr hpos

/-- Inverse `G⁻¹(x)` of `susceptibilityLaplace μ` on `(μ.real {0}, 1]`. -/
@[expose] noncomputable def susceptibilityLaplaceInv (μ : Measure ℝ) (x : ℝ) : ℝ :=
  Function.invFunOn (susceptibilityLaplace μ) (Ici 0) x

/-- Definitional unfolding of `susceptibilityLaplaceInv`. -/
theorem susceptibilityLaplaceInv_def (μ : Measure ℝ) (x : ℝ) :
    susceptibilityLaplaceInv μ x = Function.invFunOn (susceptibilityLaplace μ) (Ici 0) x :=
  rfl

/-- Surjectivity of `susceptibilityLaplace μ` from `[0, ∞)` onto `(μ.real {0}, 1]`. -/
theorem mapsTo_and_surjOn_susceptibilityLaplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) :
    SurjOn (susceptibilityLaplace μ) (Ici 0) (Ioc (μ.real {0}) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · exact ⟨0, mem_Ici.mpr le_rfl, susceptibilityLaplace_zero μ⟩
  · have hlim := tendsto_susceptibilityLaplace_atTop hμ
    have hev : ∀ᶠ a in atTop, susceptibilityLaplace μ a < x :=
      hlim.eventually (Iio_mem_nhds hx.1)
    obtain ⟨B, hB⟩ := eventually_atTop.mp hev
    let b := max B 1
    have hb0 : 0 ≤ b := le_trans zero_le_one (le_max_right B 1)
    have hGb : susceptibilityLaplace μ b < x := hB b (le_max_left B 1)
    have hcont : ContinuousOn (susceptibilityLaplace μ) (Icc 0 b) :=
      (continuousOn_susceptibilityLaplace hμ hm1).mono Icc_subset_Ici_self
    have hivt := intermediate_value_Icc' hb0 hcont
    have hxmem : x ∈ Icc (susceptibilityLaplace μ b) (susceptibilityLaplace μ 0) := by
      rw [susceptibilityLaplace_zero]
      exact ⟨hGb.le, hx.2⟩
    obtain ⟨a, ha, rfl⟩ := hivt hxmem
    exact ⟨a, ha.1, rfl⟩

/-- `G(G⁻¹(x)) = x` for all `x ∈ (μ.real {0}, 1]` when `𝔼[Λ] < ∞`. -/
theorem susceptibilityLaplace_susceptibilityLaplaceInv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {x : ℝ} (hx : x ∈ Ioc (μ.real {0}) 1) :
    susceptibilityLaplace μ (susceptibilityLaplaceInv μ x) = x :=
  Function.invFunOn_eq (mapsTo_and_surjOn_susceptibilityLaplace hμ hm1 hx)

/-- `G⁻¹(x) ≥ 0` for all `x ∈ (μ.real {0}, 1]` when `𝔼[Λ] < ∞`. -/
theorem susceptibilityLaplaceInv_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {x : ℝ} (hx : x ∈ Ioc (μ.real {0}) 1) :
    0 ≤ susceptibilityLaplaceInv μ x :=
  Function.invFunOn_mem (mapsTo_and_surjOn_susceptibilityLaplace hμ hm1 hx)

/-- `G⁻¹(G(a)) = a` for all `a ≥ 0` when `μ.real {0} < 1`. -/
theorem susceptibilityLaplaceInv_susceptibilityLaplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hp0 : μ.real {0} < 1) {a : ℝ} (ha : 0 ≤ a) :
    susceptibilityLaplaceInv μ (susceptibilityLaplace μ a) = a :=
  (susceptibilityLaplace_strictAntiOn hμ hp0).injOn.leftInvOn_invFunOn ha

/-- Compartment-variable incidence coefficient `ψ(x) = λ̄(G⁻¹(x))` on `(p₀, 1]`. -/
@[expose] noncomputable def compartmentIncidenceCoeff (μ : Measure ℝ) (x : ℝ) : ℝ :=
  tiltedSusceptibilityMean μ (susceptibilityLaplaceInv μ x)

/-- Definitional unfolding of `compartmentIncidenceCoeff`. -/
theorem compartmentIncidenceCoeff_def (μ : Measure ℝ) (x : ℝ) :
    compartmentIncidenceCoeff μ x = tiltedSusceptibilityMean μ (susceptibilityLaplaceInv μ x) :=
  rfl

/-- Formula `ψ(x) = -G'(G⁻¹(x)) / x` on `(p₀, 1]`. -/
theorem compartmentIncidenceCoeff_eq_neg_deriv_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {x : ℝ} (hx : x ∈ Ioc (μ.real {0}) 1) :
    compartmentIncidenceCoeff μ x =
      -susceptibilityLaplaceDeriv μ (susceptibilityLaplaceInv μ x) / x := by
  rw [compartmentIncidenceCoeff,
    tiltedSusceptibilityMean_eq_neg_deriv_div,
    susceptibilityLaplace_susceptibilityLaplaceInv hμ hm1 hx]

/-- Identity `ψ(G(a)) = λ̄(a)` for `a ≥ 0` when `p₀ < 1`. -/
theorem compartmentIncidenceCoeff_comp_susceptibilityLaplace {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hp0 : μ.real {0} < 1)
    {a : ℝ} (ha : 0 ≤ a) :
    compartmentIncidenceCoeff μ (susceptibilityLaplace μ a) = tiltedSusceptibilityMean μ a := by
  rw [compartmentIncidenceCoeff, susceptibilityLaplaceInv_susceptibilityLaplace hμ hp0 ha]

end Papers.arxiv_2608_22122
