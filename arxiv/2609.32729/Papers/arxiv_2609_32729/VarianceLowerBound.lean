/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiming Ou, Xiao Wang, "Revisiting AdaGrad
   in Stochastic Convex Optimization: Last Iterates, High Probability, and Lower Bounds",
   arXiv:2609.32729, https://arxiv.org/abs/2609.32729. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_32729.Setup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Constant Worst-Case Average-Error Lower Bound Under Bounded Variance

Formalization of Section 2.3 (`thm:no-bounded`, `eq:variance-worstcase`, `rem:variance-scope`)
and Appendix `app:no-bounded` (`eq:variance-parameters`, `eq:variance-objective`,
`eq:variance-noise`, `eq:variance-trajectory`, `eq:variance-event-gap`) of arXiv:2609.32729.

For fixed algorithm and noise parameters `σ, b₀, η > 0` and every sufficiently large horizon
`T` (`T ≥ 2` and `σ ^ 2 / 16 ≤ T`), we construct a horizon-dependent convex `1`-smooth scalar
objective `f_T` (realized both on `ℝ` and on `EuclideanSpace ℝ (Fin 1)`) with `f_T 0 = 0`,
global minimizer `x⋆ = 0`, and initialization `x₁ = 1` (unit initial distance), together with an
infinite-horizon oracle having independent identically distributed additive noise `ξ` satisfying
conditional unbiasedness (`IsUnbiasedOracle`) and bounded variance (`HasBoundedVarianceNoise`).
On the event `ℰ_T` that no rare positive pulse occurs before step `T` (which has probability
`(1 - 1 / T) ^ T ≥ 1 / 4`), both AdaGrad-Norm and coordinate-wise AdaGrad stay in the linear
region of `f_T` with bounded accumulator `b_t ≤ √(b₀ ^ 2 + σ ^ 2 / 16)`, yielding the constant
lower bound `𝔼[f_T(x̄_T) - f_T⋆] ≥ η * σ ^ 2 / (256 * √(b₀ ^ 2 + σ ^ 2 / 16))`.

## Main declarations

* `Papers.arxiv_2609_32729.varianceParamQ`, `Papers.arxiv_2609_32729.varianceSlope`,
  `Papers.arxiv_2609_32729.varianceAccumBound`: horizon parameters `q = 1 / T`,
  `a = σ √q / 4`, and `B₀ = √(b₀² + σ² / 16)`.
* `Papers.arxiv_2609_32729.varianceObj`, `Papers.arxiv_2609_32729.varianceObjDeriv`,
  `Papers.arxiv_2609_32729.varianceObjFinOne`,
  `Papers.arxiv_2609_32729.varianceObjGradFinOne`: smooth hinge objective and its derivative/
  gradient on `ℝ` and `EuclideanSpace ℝ (Fin 1)`, with convexity, `1`-smoothness, and minimality.
* `Papers.arxiv_2609_32729.varianceStepMeasure`, `Papers.arxiv_2609_32729.varianceProb`,
  `Papers.arxiv_2609_32729.varianceNoise`, `Papers.arxiv_2609_32729.varianceNoiseFinOne`:
  two-point i.i.d. noise law on `ℕ → Bool`.
* `Papers.arxiv_2609_32729.additiveAdaGradNormOracle`: recursive additive stochastic gradient
  oracle `g_t = gradF(x_t) + ξ_t` adapted to the noise process.
* `Papers.arxiv_2609_32729.varianceGoodEvent`,
  `Papers.arxiv_2609_32729.probReal_varianceGoodEvent_ge`:
  good event `ℰ_T` and `(1 - 1 / T) ^ T ≥ 1 / 4`.
* `Papers.arxiv_2609_32729.varianceLowerBound_real`,
  `Papers.arxiv_2609_32729.varianceLowerBound_finOne`,
  `Papers.arxiv_2609_32729.thm_no_bounded`: explicit and existential worst-case lower bounds for
  both AdaGrad-Norm and coordinate-wise AdaGrad.

## Source correspondence

* `reults.tex` Section 2.3:
  - Theorem: `thm_no_bounded`,
    `varianceLowerBound_finOne`, `varianceLowerBound_real`.
  - Scope: i.i.d. additive noise (`iIndepFun`, `IdentDistrib`,
    `g_t = ∇f_T(x_t) + ξ_t`) and unit initial distance `‖x₁ - 0‖ = 1` across `T`.
* `appendix-new.tex` Appendix:
  - Parameters: `varianceParamQ`, `varianceSlope`,
    `varianceAccumBound`.
  - Objective: `varianceObj`, `varianceObjDeriv`,
    `convexOn_varianceObj`, `hasLipschitzGrad_varianceObj`, `isMinOn_varianceObj_zero`.
  - Noise: `varianceStepMeasure`, `varianceProb`, `varianceNoise`,
    `integral_varianceNoiseVal_eq_zero`, `integral_varianceNoiseVal_sq_le`,
    `isUnbiasedOracle_additive`, `hasBoundedVarianceNoise_additive`.
  - Trajectory & event gap:
    `varianceGoodEvent`, `probReal_varianceGoodEvent_ge`, `trajectory_on_varianceGoodEvent`,
    `avgIter_ge_on_varianceGoodEvent`, `varianceObj_avgIter_ge_on_varianceGoodEvent`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_32729

/-! ### Horizon parameters and smooth hinge objective -/

section ParametersAndObjective

/-- Rare positive-pulse probability `q = 1 / T`. -/
def varianceParamQ (T : ℕ) : ℝ := (T : ℝ)⁻¹

/-- Definitional expansion of `varianceParamQ`. -/
@[simp, grind =]
theorem varianceParamQ_def (T : ℕ) : varianceParamQ T = (T : ℝ)⁻¹ := rfl

/-- `varianceParamQ T = 1 / (T : ℝ)`. -/
theorem varianceParamQ_eq_one_div (T : ℕ) : varianceParamQ T = 1 / (T : ℝ) := by
  rw [varianceParamQ_def, one_div]

/-- Positivity of `varianceParamQ T` for `0 < T`. -/
theorem varianceParamQ_pos {T : ℕ} (hT : 0 < T) : 0 < varianceParamQ T :=
  inv_pos.mpr (Nat.cast_pos.mpr hT)

/-- Upper bound `varianceParamQ T ≤ 1` for all `T : ℕ`. -/
theorem varianceParamQ_le_one (T : ℕ) : varianceParamQ T ≤ 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [varianceParamQ]
  · have h1 : (1 : ℝ) ≤ T := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hT)
    exact inv_le_one_of_one_le₀ h1

/-- Linear-region slope `a = σ * √q / 4` for `q = 1 / T`. -/
def varianceSlope (σ : ℝ) (T : ℕ) : ℝ := σ * Real.sqrt (varianceParamQ T) / 4

/-- Definitional expansion of `varianceSlope`. -/
theorem varianceSlope_def (σ : ℝ) (T : ℕ) :
    varianceSlope σ T = σ * Real.sqrt (varianceParamQ T) / 4 := rfl

/-- Simplified formula `varianceSlope σ T = σ / (4 * √T)`. -/
theorem varianceSlope_eq (σ : ℝ) (T : ℕ) :
    varianceSlope σ T = σ / (4 * Real.sqrt T) := by
  rw [varianceSlope_def, varianceParamQ_def, Real.sqrt_inv]
  ring

/-- Squared slope `varianceSlope σ T ^ 2 = σ ^ 2 / (16 * T)` for `0 < T`. -/
theorem varianceSlope_sq (σ : ℝ) {T : ℕ} (hT : 0 < T) :
    varianceSlope σ T ^ 2 = σ ^ 2 / (16 * (T : ℝ)) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [varianceSlope_eq, div_pow, mul_pow, Real.sq_sqrt hTpos.le]
  ring

/-- Nonnegativity of `varianceSlope σ T` for `0 ≤ σ`. -/
theorem varianceSlope_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (T : ℕ) : 0 ≤ varianceSlope σ T := by
  rw [varianceSlope_def]
  positivity

/-- Positivity of `varianceSlope σ T` for `0 < σ` and `0 < T`. -/
theorem varianceSlope_pos {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 0 < T) :
    0 < varianceSlope σ T := by
  have hq : 0 < varianceParamQ T := varianceParamQ_pos hT
  rw [varianceSlope_def]
  positivity

/-- Slope threshold `varianceSlope σ T ≤ 1` whenever `0 < T` and `σ ^ 2 / 16 ≤ T`. -/
theorem varianceSlope_le_one {σ : ℝ} {T : ℕ} (hT : 0 < T) (hThresh : σ ^ 2 / 16 ≤ T) :
    varianceSlope σ T ≤ 1 := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsq_pos : 0 < 4 * Real.sqrt T := by positivity
  rw [varianceSlope_eq, div_le_one hsq_pos]
  have hsq : σ ^ 2 ≤ (4 * Real.sqrt T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hTpos.le]
    linarith
  nlinarith [sq_nonneg (4 * Real.sqrt T - σ), sq_nonneg (4 * Real.sqrt T + σ)]

/-- Uniform accumulator upper bound `B₀ = √(b₀ ^ 2 + σ ^ 2 / 16)`. -/
def varianceAccumBound (b₀ σ : ℝ) : ℝ := Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16)

/-- Definitional expansion of `varianceAccumBound`. -/
theorem varianceAccumBound_def (b₀ σ : ℝ) :
    varianceAccumBound b₀ σ = Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16) := rfl

/-- Positivity of `varianceAccumBound b₀ σ` when `0 < b₀`. -/
theorem varianceAccumBound_pos {b₀ : ℝ} (hb₀ : 0 < b₀) (σ : ℝ) :
    0 < varianceAccumBound b₀ σ := by
  rw [varianceAccumBound_def]
  exact Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hb₀, sq_nonneg σ])

/-- Square of `varianceAccumBound b₀ σ`. -/
@[simp]
theorem varianceAccumBound_sq (b₀ σ : ℝ) :
    varianceAccumBound b₀ σ ^ 2 = b₀ ^ 2 + σ ^ 2 / 16 :=
  Real.sq_sqrt (by positivity)

/-- Horizon-dependent smooth hinge objective `f_T`: `0` on `(-∞, 0]`, `x ^ 2 / 2` on `(0, a)`,
and `a * x - a ^ 2 / 2` on `[a, ∞)`. -/
def varianceObj (a x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < a then x ^ 2 / 2 else a * x - a ^ 2 / 2

/-- Derivative of `varianceObj a`: `0` on `(-∞, 0]`, `x` on `(0, a)`, and `a` on `[a, ∞)`. -/
def varianceObjDeriv (a x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < a then x else a

/-- Definitional expansion of `varianceObj`. -/
theorem varianceObj_def (a x : ℝ) :
    varianceObj a x =
      if x ≤ 0 then 0 else if x < a then x ^ 2 / 2 else a * x - a ^ 2 / 2 := rfl

/-- Definitional expansion of `varianceObjDeriv`. -/
theorem varianceObjDeriv_def (a x : ℝ) :
    varianceObjDeriv a x = if x ≤ 0 then 0 else if x < a then x else a := rfl

@[simp, grind =]
theorem varianceObj_zero (a : ℝ) : varianceObj a 0 = 0 := by
  simp [varianceObj_def]

theorem varianceObj_of_nonpos {a x : ℝ} (hx : x ≤ 0) : varianceObj a x = 0 := by
  simp [varianceObj_def, hx]

theorem varianceObj_of_lt {a x : ℝ} (hx0 : 0 < x) (hxa : x < a) :
    varianceObj a x = x ^ 2 / 2 := by
  simp only [varianceObj_def]
  split_ifs <;> first | rfl | linarith

theorem varianceObj_of_le {a x : ℝ} (hx0 : 0 < x) (hax : a ≤ x) :
    varianceObj a x = a * x - a ^ 2 / 2 := by
  simp only [varianceObj_def]
  split_ifs <;> first | rfl | linarith

@[simp, grind =]
theorem varianceObjDeriv_zero (a : ℝ) : varianceObjDeriv a 0 = 0 := by
  simp [varianceObjDeriv_def]

theorem varianceObjDeriv_of_nonpos {a x : ℝ} (hx : x ≤ 0) : varianceObjDeriv a x = 0 := by
  simp [varianceObjDeriv_def, hx]

theorem varianceObjDeriv_of_lt {a x : ℝ} (hx0 : 0 < x) (hxa : x < a) :
    varianceObjDeriv a x = x := by
  simp only [varianceObjDeriv_def]
  split_ifs <;> first | rfl | linarith

theorem varianceObjDeriv_of_le {a x : ℝ} (hx0 : 0 < x) (hax : a ≤ x) :
    varianceObjDeriv a x = a := by
  simp only [varianceObjDeriv_def]
  split_ifs <;> first | rfl | linarith

/-- For `0 ≤ a`, `varianceObjDeriv a x = min a (max 0 x)`. -/
theorem varianceObjDeriv_eq_min_max {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    varianceObjDeriv a x = min a (max 0 x) := by
  rw [varianceObjDeriv_def]
  split_ifs with hx0 hxa
  · rw [max_eq_left hx0, min_eq_right ha]
  · rw [max_eq_right (le_of_not_ge hx0), min_eq_right hxa.le]
  · rw [max_eq_right (le_of_not_ge hx0), min_eq_left (le_of_not_gt hxa)]

/-- Nonnegativity of `varianceObj a` whenever `0 ≤ a`. -/
theorem varianceObj_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ varianceObj a x := by
  rw [varianceObj_def]
  split_ifs with hx0 hxa
  · exact le_rfl
  · positivity
  · have hax : a ≤ x := le_of_not_gt hxa
    have hmul : a * a ≤ a * x := mul_le_mul_of_nonneg_left hax ha
    nlinarith [sq_nonneg a]

/-- `0` is a global minimizer of `varianceObj a` whenever `0 ≤ a`. -/
theorem isMinOn_varianceObj_zero {a : ℝ} (ha : 0 ≤ a) :
    IsMinOn (varianceObj a) Set.univ 0 := fun x _ ↦ by
  rw [varianceObj_zero]
  exact varianceObj_nonneg ha x

/-- Growth bound `varianceObj a x ≤ a * |x| + a ^ 2 / 2` for `0 ≤ a`. -/
theorem varianceObj_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    varianceObj a x ≤ a * |x| + a ^ 2 / 2 := by
  rw [varianceObj_def]
  split_ifs with hx0 hxa
  · positivity
  · have hpos : 0 < x := lt_of_not_ge hx0
    have hxsq : x ^ 2 ≤ a ^ 2 := by nlinarith
    have habs : 0 ≤ a * |x| := mul_nonneg ha (abs_nonneg x)
    linarith
  · have hax : a * x ≤ a * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) ha
    nlinarith [sq_nonneg a]

/-- Monotonicity of `varianceObjDeriv a` for `0 ≤ a`. -/
theorem monotone_varianceObjDeriv {a : ℝ} (ha : 0 ≤ a) : Monotone (varianceObjDeriv a) := by
  intro x y hxy
  rw [varianceObjDeriv_eq_min_max ha, varianceObjDeriv_eq_min_max ha]
  exact min_le_min_left a (max_le_max_left 0 hxy)

/-- Global `1`-Lipschitzness of `varianceObjDeriv a` for `0 ≤ a`. -/
theorem abs_varianceObjDeriv_sub_le {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    |varianceObjDeriv a x - varianceObjDeriv a y| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (varianceObjDeriv a x), abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  have hmono : varianceObjDeriv a x ≤ varianceObjDeriv a y := monotone_varianceObjDeriv ha hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
  simp only [varianceObjDeriv_def]
  split_ifs <;> linarith

/-- Continuity of `varianceObjDeriv a` for `0 ≤ a`. -/
theorem continuous_varianceObjDeriv {a : ℝ} (ha : 0 ≤ a) : Continuous (varianceObjDeriv a) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
      abs_varianceObjDeriv_sub_le ha x y).continuous

/-- Differentiability of `varianceObj a` with derivative `varianceObjDeriv a x` everywhere on `ℝ`
whenever `0 ≤ a`. -/
theorem hasDerivAt_varianceObj {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    HasDerivAt (varianceObj a) (varianceObjDeriv a x) x := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hfun : varianceObj 0 = fun _ ↦ (0 : ℝ) := by
      ext y; rw [varianceObj_def]; split_ifs <;> simp_all; linarith
    have hderiv : varianceObjDeriv 0 x = 0 := by
      rw [varianceObjDeriv_eq_min_max le_rfl]; simp
    rw [hfun, hderiv]; exact hasDerivAt_const x 0
  rcases lt_trichotomy x 0 with hx_lt0 | rfl | hx_gt0
  · rw [varianceObjDeriv_of_nonpos hx_lt0.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx_lt0] with y hy
    exact varianceObj_of_nonpos (le_of_lt hy)
  · rw [varianceObjDeriv_zero, hasDerivAt_iff_tendsto]
    have hbound : ∀ᶠ y in 𝓝 (0 : ℝ),
        ‖y - 0‖⁻¹ * ‖varianceObj a y - varianceObj a 0 - (y - 0) • (0 : ℝ)‖ ≤ ‖y - 0‖ := by
      filter_upwards [isOpen_Iio.mem_nhds ha_pos] with y hy
      rw [varianceObj_zero, sub_zero, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs]
      by_cases hy0 : y ≤ 0
      · rw [varianceObj_of_nonpos hy0, abs_zero, mul_zero]; exact abs_nonneg y
      · have hy_pos : 0 < y := lt_of_not_ge hy0
        rw [varianceObj_of_lt hy_pos hy, abs_of_pos hy_pos, abs_of_nonneg (by positivity)]
        field_simp [hy_pos.ne']; linarith
    have hlim : Tendsto (fun y : ℝ ↦ ‖y - 0‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      hbound
  · rcases lt_trichotomy x a with hx_lta | hx_eqa | hx_gta
    · rw [varianceObjDeriv_of_lt hx_gt0 hx_lta]
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa [two_mul] using (hasDerivAt_pow 2 x).div_const 2
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := a)).mem_nhds ⟨hx_gt0, hx_lta⟩] with y hy
      exact varianceObj_of_lt hy.1 hy.2
    · rw [hx_eqa, varianceObjDeriv_of_le ha_pos le_rfl, hasDerivAt_iff_tendsto]
      have hbound : ∀ᶠ y in 𝓝 a,
          ‖y - a‖⁻¹ * ‖varianceObj a y - varianceObj a a - (y - a) • a‖ ≤ ‖y - a‖ := by
        filter_upwards [isOpen_Ioi.mem_nhds ha_pos] with y hy
        rw [varianceObj_of_le ha_pos le_rfl, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hya : y < a
        · rw [varianceObj_of_lt hy hya]
          have hrem : y ^ 2 / 2 - (a * a - a ^ 2 / 2) - (y - a) * a = (y - a) ^ 2 / 2 := by ring
          have hrem_abs : |(y - a) ^ 2 / 2| = (y - a) ^ 2 / 2 := abs_of_nonneg (by positivity)
          rw [hrem, hrem_abs]
          rcases eq_or_ne |y - a| 0 with h0 | hne
          · simp [h0]
          · have hpos : 0 < |y - a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
            rw [← sq_abs (y - a), sq]
            field_simp [hpos.ne']; linarith
        · rw [varianceObj_of_le hy (le_of_not_gt hya)]
          have hrem : a * y - a ^ 2 / 2 - (a * a - a ^ 2 / 2) - (y - a) * a = 0 := by ring
          rw [hrem, abs_zero, mul_zero]; exact abs_nonneg _
      have hlim : Tendsto (fun y : ℝ ↦ ‖y - a‖) (𝓝 a) (𝓝 0) := by
        simpa using ((continuous_id.sub
          (continuous_const : Continuous fun _ : ℝ ↦ a)).norm).tendsto a
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
        hbound
    · rw [varianceObjDeriv_of_le hx_gt0 hx_gta.le]
      have hd : HasDerivAt (fun y : ℝ ↦ a * y - a ^ 2 / 2) a x := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul a).sub_const (a ^ 2 / 2)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx_gta] with y hy
      exact varianceObj_of_le (ha_pos.trans hy) hy.le

/-- Continuity of `varianceObj a` whenever `0 ≤ a`. -/
theorem continuous_varianceObj {a : ℝ} (ha : 0 ≤ a) : Continuous (varianceObj a) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_varianceObj ha x).continuousAt

/-- Convexity of `varianceObj a` on `ℝ` whenever `0 ≤ a`. -/
theorem convexOn_varianceObj {a : ℝ} (ha : 0 ≤ a) : ConvexOn ℝ Set.univ (varianceObj a) := by
  have hdiff : Differentiable ℝ (varianceObj a) := fun x ↦
    (hasDerivAt_varianceObj ha x).differentiableAt
  have hderiv : deriv (varianceObj a) = varianceObjDeriv a :=
    funext fun x ↦ (hasDerivAt_varianceObj ha x).deriv
  refine Monotone.convexOn_univ_of_deriv hdiff ?_
  rw [hderiv]
  exact monotone_varianceObjDeriv ha

/-- `varianceObj a` is `1`-smooth (`TauCeti.HasLipschitzGrad 1`) whenever `0 ≤ a`. -/
theorem hasLipschitzGrad_varianceObj {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad 1 (varianceObj a) (varianceObjDeriv a) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (hasDerivAt_varianceObj ha x).hasFDerivAt.congr_fderiv (by ext; simp)
  · simpa [Real.norm_eq_abs, one_mul] using abs_varianceObjDeriv_sub_le ha x y

/-- Lift of `varianceObj a` to `EuclideanSpace ℝ (Fin 1)` via coordinate `0`. -/
def varianceObjFinOne (a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  varianceObj a (v 0)

/-- Gradient field of `varianceObjFinOne a` on `EuclideanSpace ℝ (Fin 1)`. -/
def varianceObjGradFinOne (a : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ varianceObjDeriv a (v 0)

@[simp, grind =]
theorem varianceObjFinOne_zero (a : ℝ) : varianceObjFinOne a 0 = 0 := by
  simp [varianceObjFinOne]

/-- `0` is a global minimizer of `varianceObjFinOne a` whenever `0 ≤ a`. -/
theorem isMinOn_varianceObjFinOne_zero {a : ℝ} (ha : 0 ≤ a) :
    IsMinOn (varianceObjFinOne a) Set.univ 0 := fun v _ ↦ by
  rw [varianceObjFinOne_zero]
  exact varianceObj_nonneg ha (v 0)

/-- Continuity of `varianceObjFinOne a` whenever `0 ≤ a`. -/
theorem continuous_varianceObjFinOne {a : ℝ} (ha : 0 ≤ a) :
    Continuous (varianceObjFinOne a) :=
  (continuous_varianceObj ha).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

/-- Continuity of `varianceObjGradFinOne a` whenever `0 ≤ a`. -/
theorem continuous_varianceObjGradFinOne {a : ℝ} (ha : 0 ≤ a) :
    Continuous (varianceObjGradFinOne a) := by
  have hcomp : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦
      varianceObjDeriv a (v 0)) :=
    continuous_pi fun _ ↦
      (continuous_varianceObjDeriv ha).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp hcomp

/-- Convexity of `varianceObjFinOne a` on `EuclideanSpace ℝ (Fin 1)` whenever `0 ≤ a`. -/
theorem convexOn_varianceObjFinOne {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (varianceObjFinOne a) := by
  have hconv := convexOn_varianceObj ha
  refine ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simpa [varianceObjFinOne, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hconv.2 (Set.mem_univ (u 0)) (Set.mem_univ (v 0)) hc₁ hc₂ hsum

/-- `varianceObjFinOne a` is `1`-smooth (`TauCeti.HasLipschitzGrad 1`) whenever `0 ≤ a`. -/
theorem hasLipschitzGrad_varianceObjFinOne {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.HasLipschitzGrad 1 (varianceObjFinOne a) (varianceObjGradFinOne a) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  refine ⟨zero_le_one, fun v ↦ ?_, fun u v ↦ ?_⟩
  · have hfd := ((hasDerivAt_varianceObj ha (v 0)).hasFDerivAt).comp v proj0.hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext w
    have h1 : (ContinuousLinearMap.toSpanSingleton ℝ (varianceObjDeriv a (v 0)) ∘SL proj0) w =
        w 0 * varianceObjDeriv a (v 0) := rfl
    have h2 : innerSL ℝ (varianceObjGradFinOne a v) w = w 0 * varianceObjDeriv a (v 0) := by
      simp [varianceObjGradFinOne, PiLp.inner_apply]
    exact h1.trans h2.symm
  · have hnorm : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
      rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm (varianceObjGradFinOne a u - varianceObjGradFinOne a v), hnorm (u - v), one_mul]
    simpa [varianceObjGradFinOne] using abs_varianceObjDeriv_sub_le ha (u 0) (v 0)

end ParametersAndObjective

/-! ### Independent identically distributed additive noise and conditional oracle laws -/

section NoiseAndOracle

/-- Single-step Bernoulli measure on `Bool` assigning probability `q = 1 / T` to `true` and
`1 - q` to `false`. -/
def varianceStepMeasure (T : ℕ) : Measure Bool :=
  ENNReal.ofReal (1 - (T : ℝ)⁻¹) • Measure.dirac false +
    ENNReal.ofReal (T : ℝ)⁻¹ • Measure.dirac true

/-- For every `T : ℕ`, `varianceStepMeasure T` is a probability measure. -/
instance isProbabilityMeasure_varianceStepMeasure (T : ℕ) :
    IsProbabilityMeasure (varianceStepMeasure T) where
  measure_univ := by
    have hq0 : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
    have hq1 : (T : ℝ)⁻¹ ≤ 1 := varianceParamQ_le_one T
    simp only [varianceStepMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0]
    norm_num

/-- Measure of `{false}` under `varianceStepMeasure T`. -/
theorem varianceStepMeasure_singleton_false (T : ℕ) :
    varianceStepMeasure T {false} = ENNReal.ofReal (1 - (T : ℝ)⁻¹) := by
  simp [varianceStepMeasure]

/-- Measure of `{true}` under `varianceStepMeasure T`. -/
theorem varianceStepMeasure_singleton_true (T : ℕ) :
    varianceStepMeasure T {true} = ENNReal.ofReal (T : ℝ)⁻¹ := by
  simp [varianceStepMeasure]

/-- Expectation of any real function on `Bool` under `varianceStepMeasure T`. -/
theorem integral_varianceStepMeasure (T : ℕ) (φ : Bool → ℝ) :
    ∫ b, φ b ∂(varianceStepMeasure T) = (1 - (T : ℝ)⁻¹) * φ false + (T : ℝ)⁻¹ * φ true := by
  have hq0 : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  have hq1 : (T : ℝ)⁻¹ ≤ 1 := varianceParamQ_le_one T
  rw [varianceStepMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1),
    ENNReal.toReal_ofReal hq0]

/-- Canonical infinite product probability space `(ℕ → Bool, varianceProb T)` supporting an i.i.d.
sequence of Bernoulli(`1 / T`) draws. -/
def varianceProb (T : ℕ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ varianceStepMeasure T)

/-- `varianceProb T` is a probability measure for every `T : ℕ`. -/
instance isProbabilityMeasure_varianceProb (T : ℕ) :
    IsProbabilityMeasure (varianceProb T) := by
  rw [varianceProb]
  infer_instance

/-- Noise value associated to a single `Bool` draw: `-2a` on `false` and `2a(1 - q)/q` on `true`. -/
def varianceNoiseVal (σ : ℝ) (T : ℕ) (b : Bool) : ℝ :=
  let q := varianceParamQ T
  let a := varianceSlope σ T
  if b then 2 * a * (1 - q) / q else -(2 * a)

/-- Real-valued i.i.d. additive noise sequence `ξ t ω = varianceNoiseVal σ T (ω t)`. -/
def varianceNoise (σ : ℝ) (T : ℕ) (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  varianceNoiseVal σ T (ω t)

/-- `EuclideanSpace ℝ (Fin 1)` lift of `varianceNoise`. -/
def varianceNoiseFinOne (σ : ℝ) (T : ℕ) (t : ℕ) (ω : ℕ → Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ varianceNoise σ T t ω

@[simp]
theorem varianceNoise_false (σ : ℝ) (T : ℕ) (t : ℕ) {ω : ℕ → Bool} (hω : ω t = false) :
    varianceNoise σ T t ω = -(2 * varianceSlope σ T) := by
  simp [varianceNoise, varianceNoiseVal, hω]

@[simp]
theorem varianceNoise_true (σ : ℝ) (T : ℕ) (t : ℕ) {ω : ℕ → Bool} (hω : ω t = true) :
    varianceNoise σ T t ω =
      2 * varianceSlope σ T * (1 - varianceParamQ T) / varianceParamQ T := by
  simp [varianceNoise, varianceNoiseVal, hω]

theorem measurable_varianceNoise (σ : ℝ) (T t : ℕ) :
    Measurable (varianceNoise σ T t) :=
  Measurable.of_discrete.comp (measurable_pi_apply t)

theorem measurable_varianceNoiseFinOne (σ : ℝ) (T t : ℕ) :
    Measurable (varianceNoiseFinOne σ T t) :=
  (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_varianceNoise σ T t)

/-- Mutual independence of `(varianceNoise σ T t)_{t ≥ 0}` under `varianceProb T`. -/
theorem iIndepFun_varianceNoise (σ : ℝ) (T : ℕ) :
    iIndepFun (varianceNoise σ T) (varianceProb T) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ varianceStepMeasure T)
    (X := fun _ ↦ varianceNoiseVal σ T) fun _ ↦ Measurable.of_discrete

/-- Mutual independence of `(varianceNoiseFinOne σ T t)_{t ≥ 0}` under `varianceProb T`. -/
theorem iIndepFun_varianceNoiseFinOne (σ : ℝ) (T : ℕ) :
    iIndepFun (varianceNoiseFinOne σ T) (varianceProb T) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ varianceStepMeasure T)
    (X := fun _ b ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ varianceNoiseVal σ T b)
    fun _ ↦ Measurable.of_discrete

/-- Common distribution across time for `varianceNoise σ T`. -/
theorem identDistrib_varianceNoise (σ : ℝ) (T t : ℕ) :
    IdentDistrib (varianceNoise σ T t) (varianceNoise σ T 0) (varianceProb T) (varianceProb T) := by
  have hlaw : ∀ s, HasLaw (fun ω : ℕ → Bool ↦ ω s) (varianceStepMeasure T) (varianceProb T) :=
    fun s ↦
      ⟨(measurable_pi_apply s).aemeasurable,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ varianceStepMeasure T) s).map_eq⟩
  exact ((hlaw t).identDistrib (hlaw 0)).comp Measurable.of_discrete

/-- Common distribution across time for `varianceNoiseFinOne σ T`. -/
theorem identDistrib_varianceNoiseFinOne (σ : ℝ) (T t : ℕ) :
    IdentDistrib (varianceNoiseFinOne σ T t) (varianceNoiseFinOne σ T 0)
      (varianceProb T) (varianceProb T) := by
  have hmap : Measurable (fun r : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r) :=
    (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  exact (identDistrib_varianceNoise σ T t).comp hmap

/-- Single-step expectation of `varianceNoiseVal σ T` is `0` for `0 < T`. -/
theorem integral_varianceNoiseVal_eq_zero (σ : ℝ) {T : ℕ} (hT : 0 < T) :
    ∫ b, varianceNoiseVal σ T b ∂(varianceStepMeasure T) = 0 := by
  have hq : varianceParamQ T ≠ 0 := (varianceParamQ_pos hT).ne'
  rw [integral_varianceStepMeasure]
  simp only [varianceNoiseVal, Bool.false_eq_true, ↓reduceIte]
  change (1 - varianceParamQ T) * -(2 * varianceSlope σ T) +
      varianceParamQ T * (2 * varianceSlope σ T * (1 - varianceParamQ T) / varianceParamQ T) = 0
  field_simp [hq]; ring

/-- Single-step second moment of `varianceNoiseVal σ T` equals `4a²(1 - q)/q` for `0 < T`. -/
theorem integral_varianceNoiseVal_sq_eq (σ : ℝ) {T : ℕ} (hT : 0 < T) :
    ∫ b, varianceNoiseVal σ T b ^ 2 ∂(varianceStepMeasure T) =
      4 * varianceSlope σ T ^ 2 * (1 - varianceParamQ T) / varianceParamQ T := by
  have hq : varianceParamQ T ≠ 0 := (varianceParamQ_pos hT).ne'
  rw [integral_varianceStepMeasure]
  simp only [varianceNoiseVal, Bool.false_eq_true, ↓reduceIte]
  change (1 - varianceParamQ T) * (-(2 * varianceSlope σ T)) ^ 2 +
      varianceParamQ T *
        (2 * varianceSlope σ T * (1 - varianceParamQ T) / varianceParamQ T) ^ 2 =
      4 * varianceSlope σ T ^ 2 * (1 - varianceParamQ T) / varianceParamQ T
  field_simp [hq]; ring

/-- Uniform variance upper bound `E[ξ_t²] ≤ σ² / 4 ≤ σ²` for `0 < T`. -/
theorem integral_varianceNoiseVal_sq_le (σ : ℝ) {T : ℕ} (hT : 0 < T) :
    ∫ b, varianceNoiseVal σ T b ^ 2 ∂(varianceStepMeasure T) ≤ σ ^ 2 / 4 := by
  rw [integral_varianceNoiseVal_sq_eq σ hT, varianceSlope_sq σ hT, varianceParamQ_def]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hq1 : 1 - (T : ℝ)⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr hTpos.le]
  have hcalc :
      4 * (σ ^ 2 / (16 * (T : ℝ))) * (1 - (T : ℝ)⁻¹) / (T : ℝ)⁻¹ =
        (1 - (T : ℝ)⁻¹) * (σ ^ 2 / 4) := by
    field_simp [hTpos.ne']; ring
  rw [hcalc]
  exact mul_le_of_le_one_left (by positivity) hq1

/-- Recursive state `(x_t, b_t²)` for AdaGrad-Norm driven by an additive oracle
`g_t = gradF(x_t) + ξ_t`. -/
def additiveAdaGradNormState {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η b₀ : ℝ) (x₁ : E) (gradF : E → E) (ξ : ℕ → Ω → E) : ℕ → Ω → E × ℝ
  | 0, _ => (x₁, b₀ ^ 2)
  | t + 1, ω =>
    let st := additiveAdaGradNormState η b₀ x₁ gradF ξ t ω
    let gt := gradF st.1 + ξ t ω
    let bsq := st.2 + ‖gt‖ ^ 2
    (st.1 - (η / Real.sqrt bsq) • gt, bsq)

/-- Recursive additive stochastic gradient oracle `g_t = gradF(x_t) + ξ_t` paired with
AdaGrad-Norm updates. -/
def additiveAdaGradNormOracle {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η b₀ : ℝ) (x₁ : E) (gradF : E → E) (ξ : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  gradF (additiveAdaGradNormState η b₀ x₁ gradF ξ t ω).1 + ξ t ω

/-- The squared AdaGrad-Norm accumulator of `additiveAdaGradNormOracle` matches
`additiveAdaGradNormState.2`. -/
theorem adaGradNormAccumSq_additive {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η b₀ : ℝ) (x₁ : E) (gradF : E → E) (ξ : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    adaGradNormAccumSq b₀ (additiveAdaGradNormOracle η b₀ x₁ gradF ξ) t ω =
      (additiveAdaGradNormState η b₀ x₁ gradF ξ t ω).2 := by
  induction t with
  | zero => simp [adaGradNormAccumSq_zero, additiveAdaGradNormState]
  | succ k ih => rw [adaGradNormAccumSq_succ, ih]; rfl

/-- The AdaGrad-Norm iterate of `additiveAdaGradNormOracle` matches
`additiveAdaGradNormState.1`. -/
theorem adaGradNormIter_additive {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η b₀ : ℝ) (x₁ : E) (gradF : E → E) (ξ : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    adaGradNormIter η b₀ x₁ (additiveAdaGradNormOracle η b₀ x₁ gradF ξ) t ω =
      (additiveAdaGradNormState η b₀ x₁ gradF ξ t ω).1 := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [adaGradNormIter_succ, ih, adaGradNormAccum_def, adaGradNormAccumSq_additive]; rfl

/-- Additive oracle decomposition `g_t = gradF(x_t) + ξ_t` holds pointwise for all `t, ω`. -/
theorem additiveAdaGradNormOracle_eq {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η b₀ : ℝ) (x₁ : E) (gradF : E → E) (ξ : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    additiveAdaGradNormOracle η b₀ x₁ gradF ξ t ω =
      gradF (adaGradNormIter η b₀ x₁ (additiveAdaGradNormOracle η b₀ x₁ gradF ξ) t ω) +
        ξ t ω := by
  rw [adaGradNormIter_additive]; rfl

private abbrev coordPastSigma (t : ℕ) : MeasurableSpace (ℕ → Bool) :=
  ⨆ s ∈ Finset.range t, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω s) inferInstance

private lemma coordPastSigma_mono {s t : ℕ} (hst : s ≤ t) :
    coordPastSigma s ≤ coordPastSigma t := by
  refine iSup₂_mono' fun k hk ↦ ⟨k, ?_, le_rfl⟩
  rw [Finset.mem_range] at hk ⊢; omega

private lemma measurable_coordEval {t k : ℕ} (hk : k < t) :
    Measurable[coordPastSigma t] (fun ω : ℕ → Bool ↦ ω k) :=
  measurable_iff_comap_le.mpr
    (le_iSup₂ (f := fun s _ ↦
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω s) inferInstance)
      k (Finset.mem_range.mpr hk))

private lemma measurable_additiveState_coordPastSigma {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (η b₀ : ℝ) (x₁ : E) {gradF : E → E} (hgradF : Continuous gradF)
    (φ : Bool → E) (t : ℕ) :
    Measurable[coordPastSigma t]
      (additiveAdaGradNormState η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) t) := by
  have hφ : Measurable φ := Measurable.of_discrete
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hst : Measurable[coordPastSigma (k + 1)]
        (additiveAdaGradNormState η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) k) :=
      ih.mono (coordPastSigma_mono (Nat.le_succ k)) le_rfl
    have hξk : Measurable[coordPastSigma (k + 1)] (fun ω : ℕ → Bool ↦ φ (ω k)) :=
      hφ.comp (measurable_coordEval (Nat.lt_succ_self k))
    have hg : Measurable[coordPastSigma (k + 1)]
        (fun ω ↦ gradF (additiveAdaGradNormState η b₀ x₁ gradF
          (fun s (ω : ℕ → Bool) ↦ φ (ω s)) k ω).1 + φ (ω k)) :=
      (hgradF.measurable.comp (measurable_fst.comp hst)).add hξk
    have hbsq : Measurable[coordPastSigma (k + 1)]
        (fun ω ↦ (additiveAdaGradNormState η b₀ x₁ gradF
          (fun s (ω : ℕ → Bool) ↦ φ (ω s)) k ω).2 +
            ‖gradF (additiveAdaGradNormState η b₀ x₁ gradF
              (fun s (ω : ℕ → Bool) ↦ φ (ω s)) k ω).1 + φ (ω k)‖ ^ 2) :=
      (measurable_snd.comp hst).add ((continuous_norm.measurable.comp hg).pow_const 2)
    have hstep : Measurable[coordPastSigma (k + 1)]
        (fun ω ↦ η / Real.sqrt
          ((additiveAdaGradNormState η b₀ x₁ gradF
            (fun s (ω : ℕ → Bool) ↦ φ (ω s)) k ω).2 +
              ‖gradF (additiveAdaGradNormState η b₀ x₁ gradF
                (fun s (ω : ℕ → Bool) ↦ φ (ω s)) k ω).1 + φ (ω k)‖ ^ 2)) :=
      measurable_const.div (Real.continuous_sqrt.measurable.comp hbsq)
    exact ((measurable_fst.comp hst).sub (hstep.smul hg)).prodMk hbsq

/-- Measurability of `additiveAdaGradNormOracle` driven by `ω ↦ φ (ω t)`. -/
theorem measurable_additiveAdaGradNormOracle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (η b₀ : ℝ) (x₁ : E) {gradF : E → E} (hgradF : Continuous gradF)
    (φ : Bool → E) (t : ℕ) :
    Measurable (additiveAdaGradNormOracle η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) t) := by
  have hst : Measurable
      (additiveAdaGradNormState η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) t) :=
    (measurable_additiveState_coordPastSigma η b₀ x₁ hgradF φ t).mono
      (iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le) le_rfl
  have hφ : Measurable φ := Measurable.of_discrete
  exact (hgradF.measurable.comp (measurable_fst.comp hst)).add (hφ.comp (measurable_pi_apply t))

private lemma oracleFiltration_additive_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (η b₀ : ℝ) (x₁ : E) {gradF : E → E} (hgradF : Continuous gradF) (φ : Bool → E)
    (hg : ∀ t, Measurable
      (additiveAdaGradNormOracle η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) t))
    (t : ℕ) :
    oracleFiltration (additiveAdaGradNormOracle η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)))
      hg t ≤ coordPastSigma t := by
  have hφ : Measurable φ := Measurable.of_discrete
  cases t with
  | zero => exact bot_le
  | succ k =>
    rw [oracleFiltration_succ]
    refine iSup₂_le fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hst : Measurable[coordPastSigma (k + 1)]
        (additiveAdaGradNormState η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) s) :=
      (measurable_additiveState_coordPastSigma η b₀ x₁ hgradF φ s).mono
        (coordPastSigma_mono (Nat.le_of_lt hs)) le_rfl
    have hξ : Measurable[coordPastSigma (k + 1)] (fun ω : ℕ → Bool ↦ φ (ω s)) :=
      hφ.comp (measurable_coordEval hs)
    exact measurable_iff_comap_le.mp ((hgradF.measurable.comp (measurable_fst.comp hst)).add hξ)

private lemma indep_eval_oracleFiltration {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (T : ℕ) (η b₀ : ℝ) (x₁ : E) {gradF : E → E} (hgradF : Continuous gradF) (φ : Bool → E)
    (hg : ∀ t, Measurable
      (additiveAdaGradNormOracle η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) t))
    (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance)
      (oracleFiltration
        (additiveAdaGradNormOracle η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s))) hg t)
      (varianceProb T) := by
  let m : ℕ → MeasurableSpace (ℕ → Bool) :=
    fun s ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω s) inferInstance
  have hm_le : ∀ s, m s ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
    fun s ↦ (measurable_pi_apply s).comap_le
  have h_indepFun :
      iIndepFun (β := fun _ : ℕ ↦ Bool) (fun s (ω : ℕ → Bool) ↦ ω s) (varianceProb T) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ varianceStepMeasure T)
      (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have h_indep : iIndep m (varianceProb T) := h_indepFun.iIndep
  have hdisj : Disjoint ({t} : Set ℕ) (Finset.range t : Set ℕ) :=
    Set.disjoint_singleton_left.mpr (by simp)
  have h_iSup := indep_iSup_of_disjoint hm_le h_indep hdisj
  have hleft : (⨆ s ∈ ({t} : Set ℕ), m s) = m t := by
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_)
      (le_iSup₂ (f := fun s _ ↦ m s) t (Set.mem_singleton t))
    rw [Set.mem_singleton_iff.mp hs]
  have hright : (⨆ s ∈ (Finset.range t : Set ℕ), m s) = coordPastSigma t := rfl
  rw [hleft, hright] at h_iSup
  exact indep_of_indep_of_le_right h_iSup
    (oracleFiltration_additive_le η b₀ x₁ hgradF φ hg t)

/-- Conditional unbiasedness for `additiveAdaGradNormOracle` driven by any zero-mean i.i.d.
coordinate-wise noise `φ : Bool → E` against a bounded continuous gradient field `gradF`. -/
theorem isUnbiasedOracle_additive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {T : ℕ} (η b₀ : ℝ) (x₁ : E) {gradF : E → E} (hgradF : Continuous gradF)
    {C : ℝ} (hgrad_bdd : ∀ y, ‖gradF y‖ ≤ C) {φ : Bool → E}
    (hφ_mean : ∫ b, φ b ∂(varianceStepMeasure T) = 0) :
    let g := additiveAdaGradNormOracle η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s))
    let hg := measurable_additiveAdaGradNormOracle η b₀ x₁ hgradF φ
    IsUnbiasedOracle (varianceProb T) (oracleFiltration g hg) gradF
      (adaGradNormIter η b₀ x₁ g) g := by
  intro g hg
  set P := varianceProb T
  set ℱ := oracleFiltration g hg
  have hφ : Measurable φ := Measurable.of_discrete
  have hξ_meas : ∀ t, Measurable (fun ω : ℕ → Bool ↦ φ (ω t)) :=
    fun t ↦ hφ.comp (measurable_pi_apply t)
  have hξ_int : ∀ t, Integrable (fun ω : ℕ → Bool ↦ φ (ω t)) P := fun t ↦
    Integrable.of_bound (hξ_meas t).aestronglyMeasurable (max ‖φ true‖ ‖φ false‖)
      (Eventually.of_forall fun ω ↦ by cases ω t <;> simp)
  have hx_sm : ∀ t, StronglyMeasurable[ℱ t] (adaGradNormIter η b₀ x₁ g t) := fun t ↦
    stronglyMeasurable_adaGradNormIter (stronglyMeasurable_oracleFiltration g hg) t
  have hgrad_sm : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ gradF (adaGradNormIter η b₀ x₁ g t ω)) :=
    fun t ↦ hgradF.comp_stronglyMeasurable (hx_sm t)
  have hgrad_int : ∀ t, Integrable (fun ω ↦ gradF (adaGradNormIter η b₀ x₁ g t ω)) P :=
    fun t ↦ Integrable.of_bound ((hgrad_sm t).mono (ℱ.le t)).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ hgrad_bdd _)
  have hg_int : ∀ t, Integrable (g t) P := fun t ↦ by
    have heq : g t = fun ω ↦ gradF (adaGradNormIter η b₀ x₁ g t ω) + φ (ω t) :=
      funext (additiveAdaGradNormOracle_eq η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) t)
    rw [heq]
    exact (hgrad_int t).add (hξ_int t)
  refine ⟨hg_int, hgrad_int, fun t ↦ ?_⟩
  have heq : g t = (fun ω ↦ gradF (adaGradNormIter η b₀ x₁ g t ω)) + fun ω ↦ φ (ω t) :=
    funext (additiveAdaGradNormOracle_eq η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s)) t)
  rw [heq]
  have hgrad_ce : P[fun ω ↦ gradF (adaGradNormIter η b₀ x₁ g t ω) | ℱ t] =
      fun ω ↦ gradF (adaGradNormIter η b₀ x₁ g t ω) :=
    condExp_of_stronglyMeasurable (ℱ.le t) (hgrad_sm t) (hgrad_int t)
  have hξ_sm_comap : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t)
      inferInstance] (fun ω ↦ φ (ω t)) :=
    (hφ.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hξ_ce : P[fun ω ↦ φ (ω t) | ℱ t] =ᵐ[P] fun _ ↦ (0 : E) := by
    have hce := condExp_indep_eq ((measurable_pi_apply t).comap_le) (ℱ.le t) hξ_sm_comap
      (indep_eval_oracleFiltration T η b₀ x₁ hgradF φ hg t)
    change P[fun ω ↦ φ (ω t) | ℱ t] =ᵐ[P] fun _ ↦ ∫ ω, φ (ω t) ∂P at hce
    have hint_eq : ∫ ω, φ (ω t) ∂P = 0 := by
      have hmap : Measure.map (fun ω : ℕ → Bool ↦ ω t) P = varianceStepMeasure T :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ varianceStepMeasure T) t).map_eq
      have him := integral_map (μ := P)
        (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) t).aemeasurable hφ.aestronglyMeasurable
      rw [hmap] at him
      exact him.symm.trans hφ_mean
    filter_upwards [hce] with ω hω
    rw [hω, hint_eq]
  filter_upwards [condExp_add (hgrad_int t) (hξ_int t) (ℱ t), hξ_ce] with ω ha hz
  simp only [Pi.add_apply] at ha
  rw [ha, hgrad_ce, hz, add_zero]

/-- Conditional bounded-variance noise verification for `additiveAdaGradNormOracle` driven by any
i.i.d. coordinate-wise noise `φ : Bool → E` with `∫ ‖φ‖² ≤ σ²`. -/
theorem hasBoundedVarianceNoise_additive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {T : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (η b₀ : ℝ) (x₁ : E) {gradF : E → E}
    (hgradF : Continuous gradF) {φ : Bool → E}
    (hφ_var : ∫ b, ‖φ b‖ ^ 2 ∂(varianceStepMeasure T) ≤ σ ^ 2) :
    let g := additiveAdaGradNormOracle η b₀ x₁ gradF (fun s (ω : ℕ → Bool) ↦ φ (ω s))
    let hg := measurable_additiveAdaGradNormOracle η b₀ x₁ hgradF φ
    HasBoundedVarianceNoise (varianceProb T) (oracleFiltration g hg) σ gradF
      (adaGradNormIter η b₀ x₁ g) g := by
  intro g hg
  set P := varianceProb T
  set ℱ := oracleFiltration g hg
  have hφ2 : Measurable (fun b : Bool ↦ ‖φ b‖ ^ 2) := Measurable.of_discrete
  have hsq_eq : ∀ t ω, ‖g t ω - gradF (adaGradNormIter η b₀ x₁ g t ω)‖ ^ 2 = ‖φ (ω t)‖ ^ 2 := by
    intro t ω
    dsimp only [g]
    rw [additiveAdaGradNormOracle_eq, add_sub_cancel_left]
  have hξ_sq_int : ∀ t, Integrable (fun ω : ℕ → Bool ↦ ‖φ (ω t)‖ ^ 2) P := fun t ↦ by
    refine Integrable.of_bound (hφ2.comp (measurable_pi_apply t)).aestronglyMeasurable
      (max (‖φ true‖ ^ 2) (‖φ false‖ ^ 2)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    cases ω t <;> simp
  refine ⟨hσ, fun t ↦ by simpa only [hsq_eq] using hξ_sq_int t, fun t ↦ ?_⟩
  simp_rw [hsq_eq]
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance]
      (fun ω : ℕ → Bool ↦ ‖φ (ω t)‖ ^ 2) :=
    (hφ2.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hce := condExp_indep_eq ((measurable_pi_apply t).comap_le) (ℱ.le t) hsm
    (indep_eval_oracleFiltration T η b₀ x₁ hgradF φ hg t)
  have hint_eq : ∫ ω, ‖φ (ω t)‖ ^ 2 ∂P = ∫ b, ‖φ b‖ ^ 2 ∂(varianceStepMeasure T) := by
    have hmap : Measure.map (fun ω : ℕ → Bool ↦ ω t) P = varianceStepMeasure T :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ varianceStepMeasure T) t).map_eq
    have him := integral_map (μ := P)
      (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) t).aemeasurable hφ2.aestronglyMeasurable
    rw [hmap] at him
    exact him.symm
  filter_upwards [hce] with ω hω
  rw [hω, hint_eq]
  exact hφ_var

end NoiseAndOracle

/-! ### Good event, trajectory growth, and constant worst-case lower bound -/

section TrajectoryAndLowerBound

/-- Good event `ℰ_T` on which the first `T` draws return `-2a` (i.e., `ω t = false` for all
`t < T`). -/
def varianceGoodEvent (T : ℕ) : Set (ℕ → Bool) :=
  {ω | ∀ t < T, ω t = false}

theorem mem_varianceGoodEvent_iff {T : ℕ} {ω : ℕ → Bool} :
    ω ∈ varianceGoodEvent T ↔ ∀ t < T, ω t = false := Iff.rfl

/-- `varianceGoodEvent T` is a finite cylinder set `(Finset.range T).pi (fun _ ↦ {false})`. -/
theorem varianceGoodEvent_eq_pi (T : ℕ) :
    varianceGoodEvent T = (Finset.range T : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
  ext ω
  simp [varianceGoodEvent]

/-- Measurability of `varianceGoodEvent T`. -/
theorem measurableSet_varianceGoodEvent (T : ℕ) :
    MeasurableSet (varianceGoodEvent T) := by
  rw [varianceGoodEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton false

/-- Exact probability of `varianceGoodEvent T`: `P.real ℰ_T = (1 - 1 / T) ^ T`. -/
theorem probReal_varianceGoodEvent_eq (T : ℕ) :
    (varianceProb T).real (varianceGoodEvent T) = (1 - (T : ℝ)⁻¹) ^ T := by
  have hq1 : 0 ≤ 1 - (T : ℝ)⁻¹ := sub_nonneg.mpr (varianceParamQ_le_one T)
  rw [measureReal_def, varianceGoodEvent_eq_pi, varianceProb,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton false]
  simp only [varianceStepMeasure_singleton_false, Finset.prod_const, Finset.card_range]
  rw [← ENNReal.ofReal_pow hq1, ENNReal.toReal_ofReal (pow_nonneg hq1 T)]

/-- Elementary monotonicity `(1 - 1 / T) ^ T ≥ 1 / 4` for all integers `T ≥ 2`. -/
theorem one_sub_inv_pow_ge_quarter {T : ℕ} (hT : 2 ≤ T) :
    (1 / 4 : ℝ) ≤ (1 - (T : ℝ)⁻¹) ^ T := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    refine ih.trans ?_
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
    have hksub_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
    have h1 : 1 - (k : ℝ)⁻¹ = ((k : ℝ) - 1) / k := by field_simp [hk_ne]
    have h2 : 1 - ((k + 1 : ℕ) : ℝ)⁻¹ = (k : ℝ) / ((k : ℝ) + 1) := by
      push_cast; field_simp [hk1_ne]; ring
    have hk_sub_pos : 0 < 1 - (k : ℝ)⁻¹ := by rw [h1]; exact div_pos (by linarith) (by linarith)
    have hk1_sub_pos : 0 < 1 - ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [h2]; exact div_pos (by linarith) (by linarith)
    have hratio : (1 - ((k + 1 : ℕ) : ℝ)⁻¹) / (1 - (k : ℝ)⁻¹) = 1 + 1 / ((k : ℝ) ^ 2 - 1) := by
      rw [h1, h2]
      field_simp [hk_ne, hk1_ne, hksub_ne, hden_pos.ne']
      ring
    have hbern := one_add_mul_le_pow (a := 1 / ((k : ℝ) ^ 2 - 1))
      (by linarith [div_nonneg zero_le_one hden_pos.le]) k
    rw [← hratio, div_pow] at hbern
    have hstep1 :
        (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) * (1 - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
          (1 - ((k + 1 : ℕ) : ℝ)⁻¹) ^ (k + 1) / (1 - (k : ℝ)⁻¹) ^ k := by
      have hmul := mul_le_mul_of_nonneg_right hbern hk1_sub_pos.le
      rw [div_mul_eq_mul_div, ← pow_succ] at hmul
      exact hmul
    have hstep2 :
        (1 : ℝ) ≤ (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) * (1 - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      rw [h2]
      have hid :
          (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) * ((k : ℝ) / ((k : ℝ) + 1)) =
            ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - k) / ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 - k - 1) := by
        have hden3 : (k : ℝ) ^ 3 + (k : ℝ) ^ 2 - k - 1 ≠ 0 := by nlinarith
        have hcomb : 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) =
            ((k : ℝ) ^ 2 + k - 1) / ((k : ℝ) ^ 2 - 1) := by
          field_simp [hden_pos.ne']; ring
        rw [hcomb, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden_pos.ne' hk1_ne) hden3]
        ring
      rw [hid, one_le_div (by nlinarith)]
      linarith
    have hpow_pos : 0 < (1 - (k : ℝ)⁻¹) ^ k := pow_pos hk_sub_pos k
    simpa using (le_div_iff₀ hpow_pos).mp (hstep2.trans hstep1)

/-- Probability lower bound `P.real ℰ_T ≥ 1 / 4` for `T ≥ 2`. -/
theorem probReal_varianceGoodEvent_ge {T : ℕ} (hT : 2 ≤ T) :
    (1 / 4 : ℝ) ≤ (varianceProb T).real (varianceGoodEvent T) := by
  rw [probReal_varianceGoodEvent_eq]
  exact one_sub_inv_pow_ge_quarter hT

/-- On `ℰ_T`, the iterates `x_t`, oracle gradients `g_t`, and accumulators `b_t` satisfy
`x_t ≥ 1 ≥ a`, `g_t = -a`, and `b_t² = b₀² + t a² ≤ B₀²` for `t ≤ T`. -/
theorem trajectory_on_varianceGoodEvent {σ b₀ η : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    {T : ℕ} (hT : 2 ≤ T) (hThresh : σ ^ 2 / 16 ≤ T) :
    let a := varianceSlope σ T
    let B₀ := varianceAccumBound b₀ σ
    let g := additiveAdaGradNormOracle η b₀ (1 : ℝ) (varianceObjDeriv a) (varianceNoise σ T)
    let x := adaGradNormIter η b₀ (1 : ℝ) g
    ∀ ω ∈ varianceGoodEvent T, ∀ t ≤ T,
      1 + (η * a / B₀) * (t : ℝ) ≤ x t ω ∧
        adaGradNormAccumSq b₀ g t ω = b₀ ^ 2 + (t : ℝ) * a ^ 2 ∧
        adaGradNormAccum b₀ g t ω ≤ B₀ ∧
        (t < T → g t ω = -a) := by
  intro a B₀ g x ω hω t htT
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have ha_pos : 0 < a := varianceSlope_pos hσ hTpos
  have ha_le1 : a ≤ 1 := varianceSlope_le_one hTpos hThresh
  have hB₀_pos : 0 < B₀ := varianceAccumBound_pos hb₀ σ
  have haccum_step : ∀ s ≤ T, (∀ u < s, g u ω = -a) →
      adaGradNormAccumSq b₀ g s ω = b₀ ^ 2 + (s : ℝ) * a ^ 2 ∧ adaGradNormAccum b₀ g s ω ≤ B₀ := by
    intro s hsT hgu
    have hsq : adaGradNormAccumSq b₀ g s ω = b₀ ^ 2 + (s : ℝ) * a ^ 2 := by
      rw [adaGradNormAccumSq_def]
      have hsum : ∑ u ∈ Finset.range s, ‖g u ω‖ ^ 2 = (s : ℝ) * a ^ 2 := by
        calc ∑ u ∈ Finset.range s, ‖g u ω‖ ^ 2
            = ∑ _u ∈ Finset.range s, a ^ 2 := by
                refine Finset.sum_congr rfl fun u hu ↦ ?_
                rw [hgu u (Finset.mem_range.mp hu), norm_neg, Real.norm_of_nonneg ha_pos.le]
          _ = (s : ℝ) * a ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
    have hle : adaGradNormAccum b₀ g s ω ≤ B₀ := by
      dsimp only [B₀]
      rw [adaGradNormAccum_def, hsq, varianceAccumBound_def]
      refine Real.sqrt_le_sqrt ?_
      have hs_le : (s : ℝ) ≤ T := by exact_mod_cast hsT
      have ha_sq : a ^ 2 = σ ^ 2 / (16 * (T : ℝ)) := varianceSlope_sq σ hTpos
      have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
      have hmul : (s : ℝ) * a ^ 2 ≤ (T : ℝ) * a ^ 2 :=
        mul_le_mul_of_nonneg_right hs_le (sq_nonneg a)
      have hTmul : (T : ℝ) * a ^ 2 = σ ^ 2 / 16 := by rw [ha_sq]; field_simp [hTreal.ne']
      linarith
    exact ⟨hsq, hle⟩
  have hmain : ∀ s ≤ T, 1 + (η * a / B₀) * (s : ℝ) ≤ x s ω ∧ ∀ u ≤ s, u < T → g u ω = -a := by
    intro s hsT
    induction s with
    | zero =>
      refine ⟨by simp [x], fun u hu huT ↦ ?_⟩
      have hu0 : u = 0 := Nat.le_zero.mp hu
      subst hu0
      dsimp only [g]
      rw [additiveAdaGradNormOracle_eq, adaGradNormIter_zero,
        varianceObjDeriv_of_le (by norm_num) ha_le1, varianceNoise_false σ T 0 (hω 0 huT)]
      ring
    | succ k ih =>
      obtain ⟨hxk, hgk⟩ := ih (Nat.le_of_succ_le hsT)
      have hkT : k < T := hsT
      have hgu : ∀ u < k + 1, g u ω = -a := fun u hu ↦
        hgk u (Nat.lt_succ_iff.mp hu) (lt_of_le_of_lt (Nat.lt_succ_iff.mp hu) hkT)
      obtain ⟨_, hbk_le⟩ := haccum_step (k + 1) hsT hgu
      have hbk_pos : 0 < adaGradNormAccum b₀ g (k + 1) ω := adaGradNormAccum_pos hb₀ g (k + 1) ω
      have hgk_eq : g k ω = -a := hgk k le_rfl hkT
      have hstep : η * a / B₀ ≤ η * a / adaGradNormAccum b₀ g (k + 1) ω :=
        div_le_div_of_nonneg_left (mul_nonneg hη.le ha_pos.le) hbk_pos hbk_le
      have hxk1 : 1 + (η * a / B₀) * ((k + 1 : ℕ) : ℝ) ≤ x (k + 1) ω := by
        change 1 + (η * a / B₀) * ((k + 1 : ℕ) : ℝ) ≤
          x k ω - (η / adaGradNormAccum b₀ g (k + 1) ω) • g k ω
        rw [hgk_eq, smul_eq_mul]
        have hcalc : -(η / adaGradNormAccum b₀ g (k + 1) ω * -a) =
            η * a / adaGradNormAccum b₀ g (k + 1) ω := by ring
        push_cast; linarith
      refine ⟨hxk1, fun u hu huT ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hu with hlt | rfl
      · exact hgk u (Nat.lt_succ_iff.mp hlt) huT
      · dsimp only [g, x]; rw [additiveAdaGradNormOracle_eq]
        have hx_ge1 : 1 ≤ x (k + 1) ω := by
          have : 0 ≤ (η * a / B₀) * ((k + 1 : ℕ) : ℝ) := by positivity
          linarith
        have hx_pos : 0 < x (k + 1) ω := lt_of_lt_of_le zero_lt_one hx_ge1
        change varianceObjDeriv a (x (k + 1) ω) + varianceNoise σ T (k + 1) ω = -a
        rw [varianceObjDeriv_of_le hx_pos (ha_le1.trans hx_ge1),
          varianceNoise_false σ T (k + 1) (hω (k + 1) huT)]
        ring
  obtain ⟨hxt, hgt⟩ := hmain t htT
  obtain ⟨hsq, hle⟩ := haccum_step t htT fun u hu ↦ hgt u hu.le (lt_of_lt_of_le hu htT)
  exact ⟨hxt, hsq, hle, fun ht ↦ hgt t le_rfl ht⟩

/-- On `ℰ_T`, the uniform average iterate satisfies `x̄_T ≥ 1 + η a (T - 1) / (2 B₀)`. -/
theorem avgIter_ge_on_varianceGoodEvent {σ b₀ η : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    {T : ℕ} (hT : 2 ≤ T) (hThresh : σ ^ 2 / 16 ≤ T) :
    let a := varianceSlope σ T
    let B₀ := varianceAccumBound b₀ σ
    let g := additiveAdaGradNormOracle η b₀ (1 : ℝ) (varianceObjDeriv a) (varianceNoise σ T)
    let x := adaGradNormIter η b₀ (1 : ℝ) g
    ∀ ω ∈ varianceGoodEvent T,
      1 + η * a * ((T : ℝ) - 1) / (2 * B₀) ≤ avgIter x T ω := by
  intro a B₀ g x ω hω
  have htraj := trajectory_on_varianceGoodEvent hσ hb₀ hη hT hThresh ω hω
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hT)
  have hsum : ∑ t ∈ Finset.range T, (1 + (η * a / B₀) * (t : ℝ)) ≤
      ∑ t ∈ Finset.range T, x t ω :=
    Finset.sum_le_sum fun t ht ↦ (htraj t (Nat.le_of_lt (Finset.mem_range.mp ht))).1
  have hnat_sum : (2 : ℝ) * ∑ t ∈ Finset.range T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
    have h2 : 2 * ∑ t ∈ Finset.range T, t = T * (T - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two T
    have h1T : 1 ≤ T := by omega
    have hr := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [h1T] at hr; exact hr
  have hid : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 + (η * a / B₀) * (t : ℝ)) =
      1 + η * a * ((T : ℝ) - 1) / (2 * B₀) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    have hsum_real : ∑ t ∈ Finset.range T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by linarith
    rw [hsum_real]; field_simp [hTpos.ne']
  rw [← hid, avgIter_def, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)

/-- On `ℰ_T`, `f_T(x̄_T) ≥ η a² (T - 1) / (2 B₀) = η σ² (T - 1) / (32 B₀ T) ≥ η σ² / (64 B₀)`. -/
theorem varianceObj_avgIter_ge_on_varianceGoodEvent {σ b₀ η : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀)
    (hη : 0 < η) {T : ℕ} (hT : 2 ≤ T) (hThresh : σ ^ 2 / 16 ≤ T) :
    let a := varianceSlope σ T
    let B₀ := varianceAccumBound b₀ σ
    let g := additiveAdaGradNormOracle η b₀ (1 : ℝ) (varianceObjDeriv a) (varianceNoise σ T)
    let x := adaGradNormIter η b₀ (1 : ℝ) g
    ∀ ω ∈ varianceGoodEvent T,
      η * σ ^ 2 / (64 * B₀) ≤ varianceObj a (avgIter x T ω) := by
  intro a B₀ g x ω hω
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have ha_pos : 0 < a := varianceSlope_pos hσ hTpos
  have ha_le1 : a ≤ 1 := varianceSlope_le_one hTpos hThresh
  have hB₀_pos : 0 < B₀ := varianceAccumBound_pos hb₀ σ
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have havg := avgIter_ge_on_varianceGoodEvent hσ hb₀ hη hT hThresh ω hω
  have havg_ge1 : 1 ≤ avgIter x T ω := by
    have hnonneg : 0 ≤ η * a * ((T : ℝ) - 1) / (2 * B₀) :=
      div_nonneg (mul_nonneg (mul_nonneg hη.le ha_pos.le) (by linarith)) (by positivity)
    linarith
  rw [varianceObj_of_le (lt_of_lt_of_le zero_lt_one havg_ge1) (ha_le1.trans havg_ge1)]
  have h1 : a * (1 + η * a * ((T : ℝ) - 1) / (2 * B₀)) - a ^ 2 / 2 ≤
      a * avgIter x T ω - a ^ 2 / 2 := by
    linarith [mul_le_mul_of_nonneg_left havg ha_pos.le]
  have h2 : η * a ^ 2 * ((T : ℝ) - 1) / (2 * B₀) ≤
      a * (1 + η * a * ((T : ℝ) - 1) / (2 * B₀)) - a ^ 2 / 2 := by
    have hlin : a * (1 + η * a * ((T : ℝ) - 1) / (2 * B₀)) - a ^ 2 / 2 =
        (a - a ^ 2 / 2) + η * a ^ 2 * ((T : ℝ) - 1) / (2 * B₀) := by ring
    have ha_sq_le : a ^ 2 ≤ a := by nlinarith
    linarith
  have h3 : η * σ ^ 2 / (64 * B₀) ≤ η * a ^ 2 * ((T : ℝ) - 1) / (2 * B₀) := by
    have ha_sq : a ^ 2 = σ ^ 2 / (16 * (T : ℝ)) := varianceSlope_sq σ hTpos
    have hstep : η * a ^ 2 * ((T : ℝ) - 1) / (2 * B₀) =
        (η * σ ^ 2 / (32 * B₀)) * (((T : ℝ) - 1) / T) := by
      rw [ha_sq]; field_simp [hB₀_pos.ne', hTreal.ne']; ring
    have hfrac : (1 / 2 : ℝ) ≤ ((T : ℝ) - 1) / T := by rw [le_div_iff₀ hTreal]; linarith
    rw [hstep]
    have hcoeff : 0 ≤ η * σ ^ 2 / (32 * B₀) := by positivity
    calc η * σ ^ 2 / (64 * B₀)
        = (η * σ ^ 2 / (32 * B₀)) * (1 / 2) := by ring
      _ ≤ (η * σ ^ 2 / (32 * B₀)) * (((T : ℝ) - 1) / T) :=
          mul_le_mul_of_nonneg_left hfrac hcoeff
  exact h3.trans (h2.trans h1)

private lemma norm_adaGradNormIter_succ_sub_le {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η b₀ : ℝ} (hη : 0 ≤ η) (hb₀ : 0 < b₀) (x₁ : E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    ‖adaGradNormIter η b₀ x₁ g (t + 1) ω - adaGradNormIter η b₀ x₁ g t ω‖ ≤ η := by
  rw [adaGradNormIter_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
    (div_nonneg hη (adaGradNormAccum_pos hb₀ g (t + 1) ω).le)]
  have hb_pos : 0 < adaGradNormAccum b₀ g (t + 1) ω := adaGradNormAccum_pos hb₀ g (t + 1) ω
  have hgn_le : ‖g t ω‖ ≤ adaGradNormAccum b₀ g (t + 1) ω := by
    rw [← Real.sqrt_sq (norm_nonneg _), adaGradNormAccum_def, adaGradNormAccumSq_succ,
      adaGradNormAccumSq_def]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 0 ≤ b₀ ^ 2 := sq_nonneg b₀
    have h2 : 0 ≤ ∑ s ∈ Finset.range t, ‖g s ω‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  calc (η / adaGradNormAccum b₀ g (t + 1) ω) * ‖g t ω‖
      ≤ (η / adaGradNormAccum b₀ g (t + 1) ω) * adaGradNormAccum b₀ g (t + 1) ω :=
        mul_le_mul_of_nonneg_left hgn_le (div_nonneg hη hb_pos.le)
    _ = η := div_mul_cancel₀ η hb_pos.ne'

private lemma norm_adaGradNormIter_le {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η b₀ : ℝ} (hη : 0 ≤ η) (hb₀ : 0 < b₀) (x₁ : E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ‖adaGradNormIter η b₀ x₁ g t ω‖ ≤ ‖x₁‖ + (t : ℝ) * η := by
  induction t with
  | zero => simp
  | succ k ih =>
    have htri := norm_add_le (adaGradNormIter η b₀ x₁ g k ω)
      (adaGradNormIter η b₀ x₁ g (k + 1) ω - adaGradNormIter η b₀ x₁ g k ω)
    rw [add_sub_cancel] at htri
    push_cast
    linarith [htri, norm_adaGradNormIter_succ_sub_le hη hb₀ x₁ g k ω]

private lemma integrable_varianceObj_avgIter {σ b₀ η : ℝ} (hσ : 0 ≤ σ) (hb₀ : 0 < b₀)
    (hη : 0 ≤ η) (T : ℕ) :
    let a := varianceSlope σ T
    let g := additiveAdaGradNormOracle η b₀ (1 : ℝ) (varianceObjDeriv a) (varianceNoise σ T)
    let x := adaGradNormIter η b₀ (1 : ℝ) g
    Integrable (fun ω ↦ varianceObj a (avgIter x T ω)) (varianceProb T) := by
  intro a g x
  have ha : 0 ≤ a := varianceSlope_nonneg hσ T
  have hg : ∀ t, Measurable (g t) :=
    measurable_additiveAdaGradNormOracle η b₀ 1 (continuous_varianceObjDeriv ha)
      (varianceNoiseVal σ T)
  have havg_sm : StronglyMeasurable (avgIter x T) :=
    (stronglyMeasurable_avgIter
      (fun t ↦ stronglyMeasurable_adaGradNormIter (stronglyMeasurable_oracleFiltration g hg) t)
      T).mono ((oracleFiltration g hg).le T)
  have hf_sm : AEStronglyMeasurable (fun ω ↦ varianceObj a (avgIter x T ω)) (varianceProb T) :=
    ((continuous_varianceObj ha).comp_stronglyMeasurable havg_sm).aestronglyMeasurable
  have hbound : ∀ ω, ‖varianceObj a (avgIter x T ω)‖ ≤
      a * (1 + (T : ℝ) * η) + a ^ 2 / 2 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (varianceObj_nonneg ha _)]
    have havg_norm : |avgIter x T ω| ≤ 1 + (T : ℝ) * η := by
      rcases eq_or_ne T 0 with rfl | hT0
      · simp [avgIter_def]
      · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
        have hsum_norm : ‖∑ t ∈ Finset.range T, x t ω‖ ≤
            ∑ _t ∈ Finset.range T, (1 + (T : ℝ) * η) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
          have ht_le : (t : ℝ) ≤ T := by exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp ht)
          have hiter := norm_adaGradNormIter_le hη hb₀ (1 : ℝ) g t ω
          simp only [Real.norm_eq_abs, abs_one] at hiter
          exact hiter.trans (by nlinarith [mul_le_mul_of_nonneg_right ht_le hη])
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_norm
        rw [← Real.norm_eq_abs, avgIter_def, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
        calc (T : ℝ)⁻¹ * ‖∑ t ∈ Finset.range T, x t ω‖
            ≤ (T : ℝ)⁻¹ * ((T : ℝ) * (1 + (T : ℝ) * η)) :=
              mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hTpos.le)
          _ = 1 + (T : ℝ) * η := by field_simp [hTpos.ne']
    calc varianceObj a (avgIter x T ω)
        ≤ a * |avgIter x T ω| + a ^ 2 / 2 := varianceObj_le ha _
      _ ≤ a * (1 + (T : ℝ) * η) + a ^ 2 / 2 := by gcongr
  exact Integrable.of_bound hf_sm (a * (1 + (T : ℝ) * η) + a ^ 2 / 2) (Eventually.of_forall hbound)

/-- Explicit `ℝ`-valued instance proving the constant worst-case average-error lower bound
for AdaGrad-Norm with i.i.d. additive bounded-variance noise. -/
theorem varianceLowerBound_real {σ b₀ η : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    {T : ℕ} (hT : 2 ≤ T) (hThresh : σ ^ 2 / 16 ≤ T) :
    let a := varianceSlope σ T
    let f := varianceObj a
    let gradF := varianceObjDeriv a
    let P := varianceProb T
    let ξ := varianceNoise σ T
    let g := additiveAdaGradNormOracle η b₀ (1 : ℝ) gradF ξ
    let hg : ∀ t, Measurable (g t) :=
      measurable_additiveAdaGradNormOracle η b₀ 1 (continuous_varianceObjDeriv
        (varianceSlope_nonneg hσ.le T)) (varianceNoiseVal σ T)
    let x := adaGradNormIter η b₀ (1 : ℝ) g
    ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f gradF ∧
      IsMinOn f Set.univ 0 ∧
      f 0 = 0 ∧
      iIndepFun ξ P ∧
      (∀ t, IdentDistrib (ξ t) (ξ 0) P P) ∧
      (∀ t ω, g t ω = gradF (x t ω) + ξ t ω) ∧
      IsUnbiasedOracle P (oracleFiltration g hg) gradF x g ∧
      HasBoundedVarianceNoise P (oracleFiltration g hg) σ gradF x g ∧
      Integrable (fun ω ↦ f (avgIter x T ω) - f 0) P ∧
      η * σ ^ 2 / (256 * Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16)) ≤
        ∫ ω, (f (avgIter x T ω) - f 0) ∂P := by
  intro a f gradF P ξ g hg x
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have ha_nonneg : 0 ≤ a := varianceSlope_nonneg hσ.le T
  have hgrad_bdd : ∀ y : ℝ, ‖gradF y‖ ≤ a := fun y ↦ by
    dsimp only [gradF]
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      rw [varianceObjDeriv_eq_min_max ha_nonneg]
      exact le_min ha_nonneg (le_max_left _ _)), varianceObjDeriv_eq_min_max ha_nonneg]
    exact min_le_left _ _
  have hunb := isUnbiasedOracle_additive (T := T) η b₀ (1 : ℝ)
    (continuous_varianceObjDeriv ha_nonneg) hgrad_bdd (integral_varianceNoiseVal_eq_zero σ hTpos)
  have hbv := hasBoundedVarianceNoise_additive (T := T) hσ.le η b₀ (1 : ℝ)
    (continuous_varianceObjDeriv ha_nonneg) (by
      have hle := integral_varianceNoiseVal_sq_le σ hTpos
      simpa only [Real.norm_eq_abs, sq_abs] using hle.trans (by linarith [sq_nonneg σ]))
  have hint_sub : Integrable (fun ω ↦ f (avgIter x T ω) - f 0) P := by
    simpa [f, varianceObj_zero] using integrable_varianceObj_avgIter hσ.le hb₀ hη.le T
  refine ⟨convexOn_varianceObj ha_nonneg, hasLipschitzGrad_varianceObj ha_nonneg,
    isMinOn_varianceObj_zero ha_nonneg, varianceObj_zero a, iIndepFun_varianceNoise σ T,
    identDistrib_varianceNoise σ T, additiveAdaGradNormOracle_eq η b₀ 1 gradF ξ, hunb, hbv,
    hint_sub, ?_⟩
  set B₀ := varianceAccumBound b₀ σ
  set c := η * σ ^ 2 / (64 * B₀)
  have hc_nonneg : 0 ≤ c := by have : 0 < B₀ := varianceAccumBound_pos hb₀ σ; positivity
  let ind : (ℕ → Bool) → ℝ := (varianceGoodEvent T).indicator (fun _ ↦ c)
  have hind_int : Integrable ind P :=
    (integrable_const c).indicator (measurableSet_varianceGoodEvent T)
  have hle_pt : ∀ ω, ind ω ≤ f (avgIter x T ω) - f 0 := fun ω ↦ by
    dsimp only [f, ind]
    rw [varianceObj_zero, sub_zero]
    by_cases hω : ω ∈ varianceGoodEvent T
    · rw [Set.indicator_of_mem hω]
      exact varianceObj_avgIter_ge_on_varianceGoodEvent hσ hb₀ hη hT hThresh ω hω
    · rw [Set.indicator_of_notMem hω]
      exact varianceObj_nonneg ha_nonneg _
  have hmono := integral_mono hind_int hint_sub hle_pt
  have hind_eq : ∫ ω, ind ω ∂P = P.real (varianceGoodEvent T) * c := by
    simp [ind, integral_indicator (measurableSet_varianceGoodEvent T)]
  have hcomb : η * σ ^ 2 / (256 * B₀) ≤ P.real (varianceGoodEvent T) * c := by
    calc η * σ ^ 2 / (256 * B₀) = (1 / 4 : ℝ) * c := by simp only [c]; ring
      _ ≤ P.real (varianceGoodEvent T) * c :=
          mul_le_mul_of_nonneg_right (probReal_varianceGoodEvent_ge hT) hc_nonneg
  exact hcomb.trans (hind_eq ▸ hmono)

private lemma additiveState_finOne_eq {Ω : Type*} (η b₀ : ℝ) (x₁ : EuclideanSpace ℝ (Fin 1))
    (grad₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (grad₀ : ℝ → ℝ)
    (hgrad : ∀ v, grad₁ v = WithLp.toLp 2 fun _ ↦ grad₀ (v 0))
    (ξ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (ξ₀ : ℕ → Ω → ℝ)
    (hξ : ∀ t ω, ξ₁ t ω = WithLp.toLp 2 fun _ ↦ ξ₀ t ω) (t : ℕ) (ω : Ω) :
    (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ t ω).1 =
      WithLp.toLp 2 (fun _ ↦ (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ t ω).1) ∧
    (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ t ω).2 =
      (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ t ω).2 := by
  induction t with
  | zero => refine ⟨?_, rfl⟩; ext i; fin_cases i; rfl
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hx0 : (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ k ω).1 0 =
        (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ k ω).1 := by rw [ih1]
    have hg : grad₁ (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ k ω).1 + ξ₁ k ω =
        WithLp.toLp 2 fun _ : Fin 1 ↦
          grad₀ (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ k ω).1 + ξ₀ k ω := by
      rw [hgrad, hx0, hξ]; ext i; fin_cases i; rfl
    have hnorm : ‖grad₁ (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ k ω).1 + ξ₁ k ω‖ ^ 2 =
        ‖grad₀ (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ k ω).1 + ξ₀ k ω‖ ^ 2 := by
      rw [hg, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    have hbsq : (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ (k + 1) ω).2 =
        (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ (k + 1) ω).2 := by
      change (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ k ω).2 +
          ‖grad₁ (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ k ω).1 + ξ₁ k ω‖ ^ 2 =
        (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ k ω).2 +
          ‖grad₀ (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ k ω).1 + ξ₀ k ω‖ ^ 2
      rw [ih2, hnorm]
    refine ⟨?_, hbsq⟩
    ext i; fin_cases i
    change (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ k ω).1 0 -
        (η / Real.sqrt ((additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ (k + 1) ω).2)) *
          (grad₁ (additiveAdaGradNormState η b₀ x₁ grad₁ ξ₁ k ω).1 + ξ₁ k ω) 0 =
      (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ k ω).1 -
        (η / Real.sqrt ((additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ (k + 1) ω).2)) *
          (grad₀ (additiveAdaGradNormState η b₀ (x₁ 0) grad₀ ξ₀ k ω).1 + ξ₀ k ω)
    rw [hx0, hbsq, hg]

/-- Explicit `EuclideanSpace ℝ (Fin 1)` instance proving the constant worst-case average-error
lower bound simultaneously for AdaGrad-Norm (`adaGradNormIter`) and coordinate-wise AdaGrad
(`adaGradCoordIter`), with unit initial distance `‖x₁ - 0‖ = 1` and i.i.d. additive noise. -/
theorem varianceLowerBound_finOne {σ b₀ η : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η)
    {T : ℕ} (hT : 2 ≤ T) (hThresh : σ ^ 2 / 16 ≤ T) :
    let a := varianceSlope σ T
    let f := varianceObjFinOne a
    let gradF := varianceObjGradFinOne a
    let P := varianceProb T
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let ξ := varianceNoiseFinOne σ T
    let g := additiveAdaGradNormOracle η b₀ x₁ gradF ξ
    let hg : ∀ t, Measurable (g t) :=
      measurable_additiveAdaGradNormOracle η b₀ x₁
        (continuous_varianceObjGradFinOne (varianceSlope_nonneg hσ.le T))
        (fun b ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ varianceNoiseVal σ T b)
    let xNorm := adaGradNormIter η b₀ x₁ g
    let xCoord := adaGradCoordIter η (fun _ ↦ b₀) x₁ g
    ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f gradF ∧
      IsMinOn f Set.univ 0 ∧
      f 0 = 0 ∧
      ‖x₁ - 0‖ = 1 ∧
      iIndepFun ξ P ∧
      (∀ t, IdentDistrib (ξ t) (ξ 0) P P) ∧
      (∀ t ω, g t ω = gradF (xNorm t ω) + ξ t ω) ∧
      (∀ t ω, g t ω = gradF (xCoord t ω) + ξ t ω) ∧
      IsUnbiasedOracle P (oracleFiltration g hg) gradF xNorm g ∧
      HasBoundedVarianceNoise P (oracleFiltration g hg) σ gradF xNorm g ∧
      IsUnbiasedOracle P (oracleFiltration g hg) gradF xCoord g ∧
      HasBoundedVarianceNoise P (oracleFiltration g hg) σ gradF xCoord g ∧
      Integrable (fun ω ↦ f (avgIter xNorm T ω) - f 0) P ∧
      Integrable (fun ω ↦ f (avgIter xCoord T ω) - f 0) P ∧
      η * σ ^ 2 / (256 * Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16)) ≤
        ∫ ω, (f (avgIter xNorm T ω) - f 0) ∂P ∧
      η * σ ^ 2 / (256 * Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16)) ≤
        ∫ ω, (f (avgIter xCoord T ω) - f 0) ∂P := by
  intro a f gradF P x₁ ξ g hg xNorm xCoord
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have ha_nonneg : 0 ≤ a := varianceSlope_nonneg hσ.le T
  let φ : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ varianceNoiseVal σ T b
  have hgrad_bdd : ∀ v : EuclideanSpace ℝ (Fin 1), ‖gradF v‖ ≤ a := fun v ↦ by
    dsimp only [gradF, varianceObjGradFinOne]
    rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [abs_of_nonneg (by
      rw [varianceObjDeriv_eq_min_max ha_nonneg]
      exact le_min ha_nonneg (le_max_left _ _)), varianceObjDeriv_eq_min_max ha_nonneg]
    exact min_le_left _ _
  let toFinOne : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ WithLp.toLp 2 fun _ ↦ r
      map_add' := fun _ _ ↦ by ext i; fin_cases i; rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; rfl
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id) }
  have hφ_mean : ∫ b, φ b ∂(varianceStepMeasure T) = 0 := by
    change ∫ b, toFinOne (varianceNoiseVal σ T b) ∂(varianceStepMeasure T) = 0
    rw [toFinOne.integral_comp_comm Integrable.of_finite,
      integral_varianceNoiseVal_eq_zero σ hTpos, map_zero]
  have hφ_var : ∫ b, ‖φ b‖ ^ 2 ∂(varianceStepMeasure T) ≤ σ ^ 2 := by
    have hnorm_sq : ∀ b, ‖φ b‖ ^ 2 = varianceNoiseVal σ T b ^ 2 := fun b ↦ by
      rw [PiLp.norm_sq_eq_of_L2]; simp [φ]
    simp_rw [hnorm_sq]
    exact (integral_varianceNoiseVal_sq_le σ hTpos).trans (by linarith [sq_nonneg σ])
  have hunb_norm := isUnbiasedOracle_additive (T := T) η b₀ x₁
    (continuous_varianceObjGradFinOne ha_nonneg) hgrad_bdd hφ_mean
  have hbv_norm := hasBoundedVarianceNoise_additive (T := T) hσ.le η b₀ x₁
    (continuous_varianceObjGradFinOne ha_nonneg) hφ_var
  have hcoord_eq : xCoord = xNorm := by
    ext t ω i; dsimp only [xCoord, xNorm]; rw [adaGradCoordIter_finOne_eq_adaGradNormIter]
  have hx1_norm : ‖x₁ - 0‖ = 1 := by
    rw [sub_zero, PiLp.norm_eq_of_L2]; simp [x₁]
  rcases varianceLowerBound_real hσ hb₀ hη hT hThresh with
    ⟨_, _, _, _, _, _, _, _, _, hint_real, hbound_real⟩
  let gReal := additiveAdaGradNormOracle η b₀ (1 : ℝ) (varianceObjDeriv a) (varianceNoise σ T)
  let xReal := adaGradNormIter η b₀ (1 : ℝ) gReal
  have hx_eq : ∀ t ω, xNorm t ω 0 = xReal t ω := fun t ω ↦ by
    have hx1_0 : x₁ 0 = 1 := by simp [x₁]
    have hst := additiveState_finOne_eq (Ω := ℕ → Bool) η b₀ x₁ gradF (varianceObjDeriv a)
      (fun _ ↦ rfl) ξ (varianceNoise σ T) (fun _ _ ↦ rfl) t ω
    dsimp only [xNorm, xReal]
    rw [adaGradNormIter_additive, adaGradNormIter_additive, hst.1, hx1_0]
  have hgap_eq : (fun ω ↦ f (avgIter xNorm T ω) - f 0) =
      fun ω ↦ varianceObj a (avgIter xReal T ω) - varianceObj a 0 := by
    ext ω
    have hsum0 : (∑ t ∈ Finset.range T, xNorm t ω) 0 = ∑ t ∈ Finset.range T, xNorm t ω 0 := by
      induction Finset.range T using Finset.induction_on with
      | empty => simp
      | insert s S hs ih => simp [Finset.sum_insert hs, ih]
    have havg0 : avgIter xNorm T ω 0 = avgIter xReal T ω := by
      simp only [avgIter_def, PiLp.smul_apply, smul_eq_mul, hsum0]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ hx_eq t ω
    simp only [f, varianceObjFinOne, varianceObjFinOne_zero, varianceObj_zero, havg0]
  have hint_norm : Integrable (fun ω ↦ f (avgIter xNorm T ω) - f 0) P := by
    rw [hgap_eq]; exact hint_real
  have hbound_norm : η * σ ^ 2 / (256 * Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16)) ≤
      ∫ ω, (f (avgIter xNorm T ω) - f 0) ∂P := by
    rw [hgap_eq]; exact hbound_real
  refine ⟨convexOn_varianceObjFinOne ha_nonneg, hasLipschitzGrad_varianceObjFinOne ha_nonneg,
    isMinOn_varianceObjFinOne_zero ha_nonneg, varianceObjFinOne_zero a, hx1_norm,
    iIndepFun_varianceNoiseFinOne σ T, identDistrib_varianceNoiseFinOne σ T,
    additiveAdaGradNormOracle_eq η b₀ x₁ gradF ξ, ?_, hunb_norm, hbv_norm, ?_, ?_,
    hint_norm, ?_, hbound_norm, ?_⟩
  · intro t ω; rw [hcoord_eq]; exact additiveAdaGradNormOracle_eq η b₀ x₁ gradF ξ t ω
  · rw [hcoord_eq]; exact hunb_norm
  · rw [hcoord_eq]; exact hbv_norm
  · rw [hcoord_eq]; exact hint_norm
  · rw [hcoord_eq]; exact hbound_norm

/-- Constant worst-case average-error lower bound under bounded variance: for fixed
`σ, b₀, η > 0` and every sufficiently large integer `T`, there exist a convex `1`-smooth scalar
objective `f_T` on `EuclideanSpace ℝ (Fin 1)` with `f_T 0 = 0` and global minimizer `x⋆ = 0`,
and an infinite-horizon oracle with independent identically distributed additive noise satisfying
conditional unbiasedness and bounded variance `σ²`, such that both AdaGrad-Norm and
coordinate-wise AdaGrad initialized at `x₁ = EuclideanSpace.single 0 1` (`‖x₁ - 0‖ = 1`) satisfy
`𝔼[f_T(x̄_T) - f_T 0] ≥ η * σ ^ 2 / (256 * √(b₀ ^ 2 + σ ^ 2 / 16))`. -/
theorem thm_no_bounded {σ b₀ η : ℝ} (hσ : 0 < σ) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (f : EuclideanSpace ℝ (Fin 1) → ℝ)
        (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (ξ g : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (hg : ∀ t, Measurable (g t)),
        IsProbabilityMeasure P ∧
          ConvexOn ℝ Set.univ f ∧
          TauCeti.HasLipschitzGrad 1 f gradF ∧
          IsMinOn f Set.univ 0 ∧
          f 0 = 0 ∧
          ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) - 0‖ = 1 ∧
          iIndepFun ξ P ∧
          (∀ t, IdentDistrib (ξ t) (ξ 0) P P) ∧
          (∀ t ω, g t ω =
            gradF (adaGradNormIter η b₀ (EuclideanSpace.single 0 1) g t ω) + ξ t ω) ∧
          (∀ t ω, g t ω =
            gradF (adaGradCoordIter η (fun _ ↦ b₀) (EuclideanSpace.single 0 1) g t ω) +
              ξ t ω) ∧
          IsUnbiasedOracle P (oracleFiltration g hg) gradF
            (adaGradNormIter η b₀ (EuclideanSpace.single 0 1) g) g ∧
          HasBoundedVarianceNoise P (oracleFiltration g hg) σ gradF
            (adaGradNormIter η b₀ (EuclideanSpace.single 0 1) g) g ∧
          IsUnbiasedOracle P (oracleFiltration g hg) gradF
            (adaGradCoordIter η (fun _ ↦ b₀) (EuclideanSpace.single 0 1) g) g ∧
          HasBoundedVarianceNoise P (oracleFiltration g hg) σ gradF
            (adaGradCoordIter η (fun _ ↦ b₀) (EuclideanSpace.single 0 1) g) g ∧
          Integrable (fun ω ↦
            f (avgIter (adaGradNormIter η b₀ (EuclideanSpace.single 0 1) g) T ω) - f 0) P ∧
          Integrable (fun ω ↦
            f (avgIter (adaGradCoordIter η (fun _ ↦ b₀)
              (EuclideanSpace.single 0 1) g) T ω) - f 0) P ∧
          η * σ ^ 2 / (256 * Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16)) ≤
            ∫ ω, (f (avgIter (adaGradNormIter η b₀ (EuclideanSpace.single 0 1) g) T ω) -
              f 0) ∂P ∧
          η * σ ^ 2 / (256 * Real.sqrt (b₀ ^ 2 + σ ^ 2 / 16)) ≤
            ∫ ω, (f (avgIter (adaGradCoordIter η (fun _ ↦ b₀)
              (EuclideanSpace.single 0 1) g) T ω) - f 0) ∂P := by
  refine ⟨max 2 (Nat.ceil (σ ^ 2 / 16)), fun T hT ↦ ?_⟩
  have hT2 : 2 ≤ T := (le_max_left 2 _).trans hT
  have hceil : Nat.ceil (σ ^ 2 / 16) ≤ T := (le_max_right 2 _).trans hT
  have hThresh : σ ^ 2 / 16 ≤ T := (Nat.le_ceil (σ ^ 2 / 16)).trans (by exact_mod_cast hceil)
  have hfin := varianceLowerBound_finOne hσ hb₀ hη hT2 hThresh
  let a := varianceSlope σ T
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let g := additiveAdaGradNormOracle η b₀ x₁ (varianceObjGradFinOne a) (varianceNoiseFinOne σ T)
  let hg : ∀ t, Measurable (g t) :=
    measurable_additiveAdaGradNormOracle η b₀ x₁
      (continuous_varianceObjGradFinOne (varianceSlope_nonneg hσ.le T))
      (fun b ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ varianceNoiseVal σ T b)
  exact ⟨ℕ → Bool, inferInstance, varianceProb T, varianceObjFinOne a, varianceObjGradFinOne a,
    varianceNoiseFinOne σ T, g, hg, isProbabilityMeasure_varianceProb T, hfin⟩

end TrajectoryAndLowerBound

end Papers.arxiv_2609_32729

end
