module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2610_26132.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 7 Numerical Benchmark: Cubic Polynomial System

This module formalizes the analytical benchmark from Section 7 of `arXiv:2610.26132` for the
autonomous cubic polynomial differential equation `x'(t) = x(t)^3 - x(t)` (`d = 3`, `q = 2`,
`T = 1`):

- `cubicExamplePoly`, `cubicExamplePoly_natDegree`: the cubic vector field `f(X) = X^3 - X` of
  degree `3`.
- `cubicExample_isPolynomialGrowthBound`, `cubicExample_weightedMassBound`: verification of the
  tail growth bound `(R, c) = (√2, 1/2)` and the explicit weighted mass bound `C = 2 + √3`.
- `cubicExampleExactSol`, `cubicExampleBlowupTime`, `cubicExample_isMaximalScalarSolution`: the
  closed-form maximal forward solution `x(t; x₀) = x₀ / √(x₀² - (x₀² - 1) e^{2t})` for `x₀ > 1`
  and its exact finite blow-up time `t_max(x₀) = log(x₀² / (x₀² - 1)) / 2`.
- `cubicExample_one_lt_blowupTime`, `cubicExample_boundedPeakValue_finite`,
  `cubicExample_boundedPeakValue_finite_lt_one`: the finite-peak regime `x₀ ∈ [1.01, 1.02]` over
  `[0, 1]`, where every trajectory remains bounded and `p* = h(x(1; 1.02)) < 1`.
- `cubicExample_blowupTime_lt_one`, `cubicExample_boundedPeakValue_blowup`,
  `cubicExample_rawPeakValue_blowup`: the finite-time blow-up regime `x₀ ∈ [0.9, 1.2]` over
  `[0, 1]`, where `t_max(1.2) < 1`, yielding `p* = 1` and `p̄* = ⊤`.

## Main declarations

- `Papers.«arxiv-2610.26132».cubicExamplePoly`
- `Papers.«arxiv-2610.26132».cubicExamplePoly_natDegree`
- `Papers.«arxiv-2610.26132».cubicExample_isPolynomialGrowthBound`
- `Papers.«arxiv-2610.26132».cubicExample_weightedMassBound`
- `Papers.«arxiv-2610.26132».cubicExampleExactSol`
- `Papers.«arxiv-2610.26132».cubicExampleBlowupTime`
- `Papers.«arxiv-2610.26132».cubicExample_isMaximalScalarSolution`
- `Papers.«arxiv-2610.26132».cubicExample_one_lt_blowupTime`
- `Papers.«arxiv-2610.26132».cubicExample_boundedPeakValue_finite`
- `Papers.«arxiv-2610.26132».cubicExample_boundedPeakValue_finite_lt_one`
- `Papers.«arxiv-2610.26132».cubicExample_blowupTime_lt_one`
- `Papers.«arxiv-2610.26132».cubicExample_boundedPeakValue_blowup`
- `Papers.«arxiv-2610.26132».cubicExample_rawPeakValue_blowup`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 7,
`\label{eq:scalar_ex}`).
-/

@[expose] public section

open Filter Polynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Cubic Polynomial Vector Field and Growth Bound -/

/-- The cubic polynomial vector field `f(X) = X ^ 3 - X` from Section 7 (`eq:scalar_ex`). -/
noncomputable def cubicExamplePoly : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.X

/-- Definitional formula for `cubicExamplePoly`. -/
theorem cubicExamplePoly_def :
    cubicExamplePoly = Polynomial.X ^ 3 - Polynomial.X := rfl

/-- Evaluation formula for `cubicExamplePoly`. -/
@[simp] theorem eval_cubicExamplePoly (x : ℝ) :
    cubicExamplePoly.eval x = x ^ 3 - x := by
  simp [cubicExamplePoly_def]

/-- The cubic benchmark polynomial `X ^ 3 - X` has exact degree `3`. -/
theorem cubicExamplePoly_natDegree :
    cubicExamplePoly.natDegree = 3 := by
  rw [cubicExamplePoly_def, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simp

/-- On any initial interval `[xMin, xMax] ⊆ [-√2, √2]`, `f(X) = X ^ 3 - X` satisfies the polynomial
tail growth bound with `R = √2` and `c = 1 / 2`. -/
theorem cubicExample_isPolynomialGrowthBound {xMin xMax : ℝ}
    (hsub : Set.Icc xMin xMax ⊆ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) :
    IsPolynomialGrowthBound cubicExamplePoly xMin xMax (Real.sqrt 2) (1 / 2) := by
  rw [isPolynomialGrowthBound_def]
  refine ⟨Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num)), by norm_num, hsub,
    fun x hx ↦ ?_⟩
  rw [cubicExamplePoly_natDegree, eval_cubicExamplePoly]
  have hsq : 2 ≤ x ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg 2) hx
    rwa [Real.mul_self_sqrt (by norm_num), ← sq, sq_abs] at h
  rw [show x ^ 3 - x = x * (x ^ 2 - 1) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ x ^ 2 - 1 by linarith)]
  calc (1 / 2 : ℝ) * |x| ^ 3
      = |x| * ((1 / 2 : ℝ) * x ^ 2) := by rw [← sq_abs]; ring
    _ ≤ |x| * (x ^ 2 - 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)

/-- For `q = 2`, `d = 3`, `T = 1`, `R = √2`, and `c = 1 / 2`, the explicit weighted mass bound
evaluates to `2 + √3`. -/
theorem cubicExample_weightedMassBound :
    weightedMassBound 2 3 1 (Real.sqrt 2) (1 / 2) = 2 + Real.sqrt 3 := by
  rw [weightedMassBound_def]
  simp only [show ¬ (3 ≤ 2) by decide, ↓reduceIte]
  have hpow : (((3 - 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (1 : ℝ) / 2 := by norm_num
  have hsq : (1 : ℝ) + (Real.sqrt 2) ^ 2 = 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hpow, hsq, one_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  field_simp [hsqrt2_ne]; ring

/-! ### Closed-Form Maximal Solution and Blow-Up Time for `x₀ > 1` -/

/-- Closed-form forward solution `x(t; x₀) = x₀ / √(x₀² - (x₀² - 1) e^{2t})` of `x' = x³ - x` for
`x₀ > 1`. -/
noncomputable def cubicExampleExactSol (x₀ t : ℝ) : ℝ :=
  x₀ / Real.sqrt (x₀ ^ 2 - (x₀ ^ 2 - 1) * Real.exp (2 * t))

/-- Definitional formula for `cubicExampleExactSol`. -/
theorem cubicExampleExactSol_def (x₀ t : ℝ) :
    cubicExampleExactSol x₀ t =
      x₀ / Real.sqrt (x₀ ^ 2 - (x₀ ^ 2 - 1) * Real.exp (2 * t)) := rfl

/-- Exact finite blow-up time `t_max(x₀) = log(x₀² / (x₀² - 1)) / 2` for `x₀ > 1`. -/
noncomputable def cubicExampleBlowupTime (x₀ : ℝ) : ℝ :=
  Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1)) / 2

/-- Definitional formula for `cubicExampleBlowupTime`. -/
theorem cubicExampleBlowupTime_def (x₀ : ℝ) :
    cubicExampleBlowupTime x₀ = Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1)) / 2 := rfl

/-- Helper denominator `x₀² - (x₀² - 1) e^{2t}` appearing under the radical. -/
private noncomputable def cubicDenom (x₀ t : ℝ) : ℝ :=
  x₀ ^ 2 - (x₀ ^ 2 - 1) * Real.exp (2 * t)

private lemma one_lt_ratio_of_one_lt {x₀ : ℝ} (hx₀ : 1 < x₀) :
    1 < x₀ ^ 2 / (x₀ ^ 2 - 1) := by
  have hsq : 1 < x₀ ^ 2 := by nlinarith
  rw [one_lt_div (by linarith)]
  linarith

/-- For every `x₀ > 1`, the blow-up time `cubicExampleBlowupTime x₀` is strictly positive. -/
theorem cubicExampleBlowupTime_pos {x₀ : ℝ} (hx₀ : 1 < x₀) :
    0 < cubicExampleBlowupTime x₀ := by
  rw [cubicExampleBlowupTime_def]
  exact div_pos (Real.log_pos (one_lt_ratio_of_one_lt hx₀)) (by norm_num)

private lemma cubicDenom_pos_of_lt {x₀ t : ℝ} (hx₀ : 1 < x₀)
    (ht : t < cubicExampleBlowupTime x₀) : 0 < cubicDenom x₀ t := by
  have hsq : 1 < x₀ ^ 2 := by nlinarith
  have hrat : 0 < x₀ ^ 2 / (x₀ ^ 2 - 1) := lt_trans zero_lt_one (one_lt_ratio_of_one_lt hx₀)
  have h2t : 2 * t < Real.log (x₀ ^ 2 / (x₀ ^ 2 - 1)) := by
    rw [cubicExampleBlowupTime_def] at ht; linarith
  have hmul : (x₀ ^ 2 - 1) * Real.exp (2 * t) < x₀ ^ 2 :=
    (lt_div_iff₀' (by linarith)).mp ((Real.lt_log_iff_exp_lt hrat).mp h2t)
  dsimp [cubicDenom]
  linarith

private lemma cubicDenom_at_blowup {x₀ : ℝ} (hx₀ : 1 < x₀) :
    cubicDenom x₀ (cubicExampleBlowupTime x₀) = 0 := by
  have hsq : 1 < x₀ ^ 2 := by nlinarith
  have hrat : 0 < x₀ ^ 2 / (x₀ ^ 2 - 1) := lt_trans zero_lt_one (one_lt_ratio_of_one_lt hx₀)
  dsimp [cubicDenom]
  rw [cubicExampleBlowupTime_def, mul_div_cancel₀ _ (by norm_num), Real.exp_log hrat]
  field_simp [show x₀ ^ 2 - 1 ≠ 0 by linarith]
  ring

private lemma cubicExampleExactSol_pos {x₀ t : ℝ} (hx₀ : 1 < x₀)
    (ht : t < cubicExampleBlowupTime x₀) : 0 < cubicExampleExactSol x₀ t := by
  rw [cubicExampleExactSol_def]
  exact div_pos (lt_trans zero_lt_one hx₀) (Real.sqrt_pos.mpr (cubicDenom_pos_of_lt hx₀ ht))

/-- For every initial condition `x₀ > 1`, `cubicExampleExactSol x₀` is the maximal forward
solution of `x'(t) = x(t)^3 - x(t)` on `[0, cubicExampleBlowupTime x₀)`. -/
theorem cubicExample_isMaximalScalarSolution {x₀ : ℝ} (hx₀ : 1 < x₀) :
    IsMaximalScalarSolution cubicExamplePoly x₀
      (ENNReal.ofReal (cubicExampleBlowupTime x₀)) (cubicExampleExactSol x₀) := by
  have htb_pos : 0 < cubicExampleBlowupTime x₀ := cubicExampleBlowupTime_pos hx₀
  rw [isMaximalScalarSolution_def]
  refine ⟨ENNReal.ofReal_pos.mpr htb_pos, by rw [cubicExampleExactSol_def]; simp, ?_, ?_⟩
  · intro t ht0 htb
    have htb_real : t < cubicExampleBlowupTime x₀ :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mp htb
    have hD_pos : 0 < cubicDenom x₀ t := cubicDenom_pos_of_lt hx₀ htb_real
    have hsqrt_ne : Real.sqrt (cubicDenom x₀ t) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t h2t
    have hD : HasDerivAt (fun s : ℝ ↦ cubicDenom x₀ s)
        (-(x₀ ^ 2 - 1) * (Real.exp (2 * t) * 2)) t := by
      convert (hasDerivAt_const t (x₀ ^ 2)).sub (hexp.const_mul (x₀ ^ 2 - 1)) using 1
      · rfl
      · ring
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (cubicDenom x₀ s))
        ((1 / (2 * Real.sqrt (cubicDenom x₀ t))) * (-(x₀ ^ 2 - 1) * (Real.exp (2 * t) * 2))) t :=
      (Real.hasDerivAt_sqrt hD_pos.ne').comp t hD
    have hsol : HasDerivAt (fun s : ℝ ↦ x₀ / Real.sqrt (cubicDenom x₀ s))
        (x₀ * (-((1 / (2 * Real.sqrt (cubicDenom x₀ t))) *
          (-(x₀ ^ 2 - 1) * (Real.exp (2 * t) * 2))) / (Real.sqrt (cubicDenom x₀ t)) ^ 2)) t := by
      simpa [div_eq_mul_inv] using (hsqrt.inv hsqrt_ne).const_mul x₀
    change HasDerivAt (fun s : ℝ ↦ x₀ / Real.sqrt (cubicDenom x₀ s)) _ t
    convert hsol using 1
    rw [eval_cubicExamplePoly, cubicExampleExactSol_def]
    change (x₀ / Real.sqrt (cubicDenom x₀ t)) ^ 3 - x₀ / Real.sqrt (cubicDenom x₀ t) = _
    have hsub : (x₀ ^ 2 - 1) * Real.exp (2 * t) = x₀ ^ 2 - cubicDenom x₀ t := by
      dsimp [cubicDenom]; ring
    field_simp [hsqrt_ne]
    rw [hsub]
    nlinarith [Real.sq_sqrt hD_pos.le]
  · intro _
    set tb := cubicExampleBlowupTime x₀
    rw [ENNReal.toReal_ofReal htb_pos.le]
    have hD_cont : Continuous (cubicDenom x₀) := by
      change Continuous (fun t ↦ x₀ ^ 2 - (x₀ ^ 2 - 1) * Real.exp (2 * t)); fun_prop
    have hD_0 : cubicDenom x₀ tb = 0 := cubicDenom_at_blowup hx₀
    have hsqrt_tendsto : Tendsto (fun t ↦ Real.sqrt (cubicDenom x₀ t)) (𝓝[<] tb) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
          (hD_cont.continuousWithinAt (s := Iio tb) (x := tb))
        rwa [Function.comp_def, hD_0, Real.sqrt_zero] at hs
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.mpr (cubicDenom_pos_of_lt hx₀ ht)
    refine (Filter.Tendsto.const_mul_atTop (lt_trans zero_lt_one hx₀)
      (tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [abs_of_pos (cubicExampleExactSol_pos hx₀ ht), cubicExampleExactSol_def, div_eq_mul_inv]
    rfl

private lemma cubicExampleExactSol_tendsto_atTop {x₀ : ℝ} (hx₀ : 1 < x₀) :
    Tendsto (fun t ↦ |cubicExampleExactSol x₀ t|) (𝓝[<] cubicExampleBlowupTime x₀) atTop := by
  have hspec := (cubicExample_isMaximalScalarSolution hx₀).2.2.2 ENNReal.ofReal_lt_top
  rwa [ENNReal.toReal_ofReal (cubicExampleBlowupTime_pos hx₀).le] at hspec

/-- For `x₀ > 1`, the canonical maximal horizon `(maximalScalarSolution cubicExamplePoly x₀).1`
equals `ENNReal.ofReal (cubicExampleBlowupTime x₀)`. -/
theorem cubicExample_maximalScalarSolution_fst {x₀ : ℝ} (hx₀ : 1 < x₀) :
    (maximalScalarSolution cubicExamplePoly x₀).1 =
      ENNReal.ofReal (cubicExampleBlowupTime x₀) :=
  ((maximalScalarSolution_spec cubicExamplePoly x₀).eqOn
    (cubicExample_isMaximalScalarSolution hx₀)).1

/-- For `x₀ > 1` and `0 ≤ t < cubicExampleBlowupTime x₀`, the canonical maximal trajectory
`(maximalScalarSolution cubicExamplePoly x₀).2 t` equals `cubicExampleExactSol x₀ t`. -/
theorem cubicExample_maximalScalarSolution_snd {x₀ t : ℝ} (hx₀ : 1 < x₀)
    (ht0 : 0 ≤ t) (htb : t < cubicExampleBlowupTime x₀) :
    (maximalScalarSolution cubicExamplePoly x₀).2 t = cubicExampleExactSol x₀ t :=
  ((maximalScalarSolution_spec cubicExamplePoly x₀).eqOn
    (cubicExample_isMaximalScalarSolution hx₀)).2 t ht0
      (by rw [cubicExample_maximalScalarSolution_fst hx₀]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mpr htb)

/-! ### Finite-Peak Regime (`[1.01, 1.02]`, `T = 1`) -/

/-- Every trajectory starting in `[1.01, 1.02]` blows up strictly after `T = 1`. -/
theorem cubicExample_one_lt_blowupTime {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (101 / 100 : ℝ) (102 / 100)) :
    1 < cubicExampleBlowupTime x₀ := by
  have hx1 : 1 < x₀ := lt_of_lt_of_le (by norm_num) hx₀.1
  have hden_pos : 0 < x₀ ^ 2 - 1 := by nlinarith
  have hrat_pos : 0 < x₀ ^ 2 / (x₀ ^ 2 - 1) := div_pos (by positivity) hden_pos
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < x₀ ^ 2 / (x₀ ^ 2 - 1) := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    have h9 : (9 : ℝ) ≤ x₀ ^ 2 / (x₀ ^ 2 - 1) := by
      rw [le_div_iff₀ hden_pos]; nlinarith [hx₀.1, hx₀.2]
    nlinarith [Real.exp_pos 1]
  rw [cubicExampleBlowupTime_def]
  linarith [(Real.lt_log_iff_exp_lt hrat_pos).mpr hexp2]

/-- For fixed `x₀ > 1`, `cubicExampleExactSol x₀ t` is monotone increasing in `t` prior to
blow-up. -/
theorem cubicExampleExactSol_mono_time {x₀ t₁ t₂ : ℝ} (hx₀ : 1 < x₀)
    (ht : t₁ ≤ t₂) (ht₂ : t₂ < cubicExampleBlowupTime x₀) :
    cubicExampleExactSol x₀ t₁ ≤ cubicExampleExactSol x₀ t₂ := by
  have hD₂ : 0 < cubicDenom x₀ t₂ := cubicDenom_pos_of_lt hx₀ ht₂
  have hD_le : cubicDenom x₀ t₂ ≤ cubicDenom x₀ t₁ := by
    dsimp [cubicDenom]
    have hsq : 1 < x₀ ^ 2 := by nlinarith
    have hexp : Real.exp (2 * t₁) ≤ Real.exp (2 * t₂) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  rw [cubicExampleExactSol_def, cubicExampleExactSol_def]
  exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hD₂) (Real.sqrt_le_sqrt hD_le)

/-- For fixed `t < cubicExampleBlowupTime x₂`, `cubicExampleExactSol x₀ t` is monotone increasing
in `x₀ > 1`. -/
theorem cubicExampleExactSol_mono_init {x₁ x₂ t : ℝ} (hx₁ : 1 < x₁) (hx : x₁ ≤ x₂)
    (ht : t < cubicExampleBlowupTime x₂) :
    cubicExampleExactSol x₁ t ≤ cubicExampleExactSol x₂ t := by
  have hx₂ : 1 < x₂ := lt_of_lt_of_le hx₁ hx
  have hD₂ : 0 < cubicDenom x₂ t := cubicDenom_pos_of_lt hx₂ ht
  have hcross : cubicDenom x₂ t * x₁ ^ 2 ≤ cubicDenom x₁ t * x₂ ^ 2 := by
    dsimp [cubicDenom]
    have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
    have hsq_le : x₁ ^ 2 ≤ x₂ ^ 2 := by nlinarith
    nlinarith
  have hD₁ : 0 < cubicDenom x₁ t :=
    (div_pos_iff_of_pos_right (by positivity)).mp
      (lt_of_lt_of_le (div_pos hD₂ (by positivity))
        ((div_le_div_iff₀ (by positivity) (by positivity)).mpr hcross))
  have hs₁ : 0 < cubicExampleExactSol x₁ t := by
    rw [cubicExampleExactSol_def]; exact div_pos (by linarith) (Real.sqrt_pos.mpr hD₁)
  have hs₂ : 0 < cubicExampleExactSol x₂ t := cubicExampleExactSol_pos hx₂ ht
  have hsq_le : (cubicExampleExactSol x₁ t) ^ 2 ≤ (cubicExampleExactSol x₂ t) ^ 2 := by
    rw [cubicExampleExactSol_def, cubicExampleExactSol_def, div_pow, div_pow]
    change x₁ ^ 2 / (Real.sqrt (cubicDenom x₁ t)) ^ 2 ≤
      x₂ ^ 2 / (Real.sqrt (cubicDenom x₂ t)) ^ 2
    rw [Real.sq_sqrt hD₁.le, Real.sq_sqrt hD₂.le, div_le_div_iff₀ hD₁ hD₂]
    linarith
  nlinarith

private def cubicPeakSet (T xMin xMax : ℝ) : Set ℝ :=
  { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ),
    x₀ ∈ Set.Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
      ENNReal.ofReal τ < (maximalScalarSolution cubicExamplePoly x₀).1 ∧
      v = boundedCost 2 ((maximalScalarSolution cubicExamplePoly x₀).2 τ) }

private lemma cubicPeakSet_bddAbove (T xMin xMax : ℝ) :
    BddAbove (cubicPeakSet T xMin xMax) :=
  ⟨1, by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact (boundedCost_lt_one even_two _).le⟩

/-- On `[1.01, 1.02]` over `[0, 1]`, the bounded peak value is attained at `x₀ = 1.02` and
`t = 1`. -/
theorem cubicExample_boundedPeakValue_finite :
    boundedPeakValue cubicExamplePoly 2 1 (101 / 100) (102 / 100) =
      boundedCost 2 (cubicExampleExactSol (102 / 100) 1) := by
  rw [boundedPeakValue_def]
  have hxMax_mem : (102 / 100 : ℝ) ∈ Set.Icc (101 / 100) (102 / 100) := by norm_num
  have htb_max : 1 < cubicExampleBlowupTime (102 / 100) := cubicExample_one_lt_blowupTime hxMax_mem
  have hmem_top : boundedCost 2 (cubicExampleExactSol (102 / 100) 1) ∈
      cubicPeakSet 1 (101 / 100) (102 / 100) := by
    refine ⟨102 / 100, 1, hxMax_mem, zero_le_one, le_rfl, ?_, ?_⟩
    · rw [cubicExample_maximalScalarSolution_fst (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr htb_max
    · rw [cubicExample_maximalScalarSolution_snd (by norm_num) zero_le_one htb_max]
  refine le_antisymm (csSup_le ⟨_, hmem_top⟩ ?_)
    (le_csSup (cubicPeakSet_bddAbove 1 (101 / 100) (102 / 100)) hmem_top)
  rintro _ ⟨x₀, τ, hx₀, hτ0, hτ1, _, rfl⟩
  have hx1 : 1 < x₀ := lt_of_lt_of_le (by norm_num) hx₀.1
  have htb : 1 < cubicExampleBlowupTime x₀ := cubicExample_one_lt_blowupTime hx₀
  rw [cubicExample_maximalScalarSolution_snd hx1 hτ0 (lt_of_le_of_lt hτ1 htb),
    boundedCost_le_boundedCost_iff even_two (by norm_num),
    abs_of_pos (cubicExampleExactSol_pos hx1 (lt_of_le_of_lt hτ1 htb)),
    abs_of_pos (cubicExampleExactSol_pos (by norm_num) htb_max)]
  exact (cubicExampleExactSol_mono_time hx1 hτ1 htb).trans
    (cubicExampleExactSol_mono_init hx1 hx₀.2 htb_max)

/-- On `[1.01, 1.02]` over `[0, 1]`, the bounded peak value is strictly less than `1`. -/
theorem cubicExample_boundedPeakValue_finite_lt_one :
    boundedPeakValue cubicExamplePoly 2 1 (101 / 100) (102 / 100) < 1 := by
  rw [cubicExample_boundedPeakValue_finite]
  exact boundedCost_lt_one even_two _

/-! ### Finite-Time Blow-Up Regime (`[0.9, 1.2]`, `T = 1`) -/

/-- Starting from `x₀ = 1.2`, the blow-up time is strictly less than `T = 1` (since
`1.2² / (1.2² - 1) = 36 / 11 < e²`). -/
theorem cubicExample_blowupTime_lt_one :
    cubicExampleBlowupTime (12 / 10 : ℝ) < 1 := by
  rw [cubicExampleBlowupTime_def]
  have hrat : (12 / 10 : ℝ) ^ 2 / ((12 / 10 : ℝ) ^ 2 - 1) = 36 / 11 := by norm_num
  have hexp2 : (36 / 11 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    linarith
  rw [hrat]
  linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2]

/-- On `[0.9, 1.2]` over `[0, 1]`, the trajectory from `x₀ = 1.2` blows up before `T = 1`,
forcing the bounded peak value to equal `1`. -/
theorem cubicExample_boundedPeakValue_blowup :
    boundedPeakValue cubicExamplePoly 2 1 (9 / 10) (12 / 10) = 1 := by
  refine le_antisymm (boundedPeakValue_mem_Icc even_two zero_lt_one (by norm_num)).2 ?_
  set tb := cubicExampleBlowupTime (12 / 10 : ℝ)
  have htb_pos : 0 < tb := cubicExampleBlowupTime_pos (by norm_num)
  have htb_lt : tb < 1 := cubicExample_blowupTime_lt_one
  have hsq_top : Tendsto (fun t ↦ (cubicExampleExactSol (12 / 10) t) ^ 2) (𝓝[<] tb) atTop := by
    simpa only [Function.comp_def, sq_abs] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (cubicExampleExactSol_tendsto_atTop (by norm_num : (1 : ℝ) < 12 / 10))
  have hcost_one :
      Tendsto (fun t ↦ boundedCost 2 (cubicExampleExactSol (12 / 10) t)) (𝓝[<] tb) (𝓝 1) := by
    have hlim : Tendsto (fun u : ℝ ↦ 1 - (1 + u)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
    refine (hlim.comp hsq_top).congr' ?_
    filter_upwards [hsq_top.eventually (eventually_gt_atTop (0 : ℝ))] with t ht
    rw [Function.comp_def, boundedCost_def]
    have hpos : 0 < 1 + (cubicExampleExactSol (12 / 10) t) ^ 2 := by linarith
    field_simp [hpos.ne']; ring
  refine le_of_tendsto hcost_one ?_
  filter_upwards [Ioo_mem_nhdsLT htb_pos] with t ht
  rw [boundedPeakValue_def]
  refine le_csSup (cubicPeakSet_bddAbove 1 (9 / 10) (12 / 10))
    ⟨12 / 10, t, by norm_num, ht.1.le, (ht.2.trans htb_lt).le, ?_, ?_⟩
  · rw [cubicExample_maximalScalarSolution_fst (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr ht.2
  · rw [cubicExample_maximalScalarSolution_snd (by norm_num) ht.1.le ht.2]

/-- On `[0.9, 1.2]` over `[0, 1]`, the finite-time blow-up from `x₀ = 1.2` forces the raw peak
value `p̄*` to equal `⊤`. -/
theorem cubicExample_rawPeakValue_blowup :
    rawPeakValue cubicExamplePoly 1 (9 / 10) (12 / 10) = ⊤ := by
  refine eq_top_iff.mpr ?_
  set tb := cubicExampleBlowupTime (12 / 10 : ℝ)
  have htb_pos : 0 < tb := cubicExampleBlowupTime_pos (by norm_num)
  have htb_lt : tb < 1 := cubicExample_blowupTime_lt_one
  refine le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp
    (cubicExampleExactSol_tendsto_atTop (by norm_num : (1 : ℝ) < 12 / 10))) ?_
  filter_upwards [Ioo_mem_nhdsLT htb_pos] with t ht
  let x₀' : Set.Icc (9 / 10 : ℝ) (12 / 10) := ⟨12 / 10, by norm_num⟩
  have hlt_max : ENNReal.ofReal t < (maximalScalarSolution cubicExamplePoly x₀'.1).1 := by
    change ENNReal.ofReal t < (maximalScalarSolution cubicExamplePoly (12 / 10)).1
    rw [cubicExample_maximalScalarSolution_fst (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr ht.2
  let τ' : {τ : ℝ // 0 ≤ τ ∧ τ ≤ 1 ∧
      ENNReal.ofReal τ < (maximalScalarSolution cubicExamplePoly x₀'.1).1} :=
    ⟨t, ht.1.le, (ht.2.trans htb_lt).le, hlt_max⟩
  have hval : (ENNReal.ofReal ∘ fun s ↦ |cubicExampleExactSol (12 / 10) s|) t =
      ENNReal.ofReal |(maximalScalarSolution cubicExamplePoly x₀'.1).2 τ'.1| := by
    change ENNReal.ofReal |cubicExampleExactSol (12 / 10) t| =
      ENNReal.ofReal |(maximalScalarSolution cubicExamplePoly (12 / 10)).2 t|
    rw [cubicExample_maximalScalarSolution_snd (by norm_num) ht.1.le ht.2]
  rw [hval]
  exact le_iSup_of_le x₀' (le_iSup (fun s : {τ : ℝ // 0 ≤ τ ∧ τ ≤ 1 ∧
    ENNReal.ofReal τ < (maximalScalarSolution cubicExamplePoly x₀'.1).1} ↦
      ENNReal.ofReal |(maximalScalarSolution cubicExamplePoly x₀'.1).2 s.1|) τ')

end Papers.arxiv_2610_26132
