module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Vershynin, "Two friendly proofs of
   the Berry-Esseen theorem", arXiv:2602.06234 (v2), https://arxiv.org/abs/2602.06234. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_06234.Smoothing
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Density

/-!
# Characteristic Function Approximations for Independent Zero-Mean Sums

This module formalizes Part I, Section 4 ("Characteristic functions") and the Section 1.4
Rademacher oscillation remark of Roman Vershynin's preprint `arXiv:2602.06234v2` (*Two Friendly
Proofs of the Berry--Esseen Theorem*).

## Main declarations

* `Papers.«arxiv-2602.06234».chfLocalErrorConst`,
  `Papers.«arxiv-2602.06234».chfSumRadiusConst`, and
  `Papers.«arxiv-2602.06234».chfSumErrorConst` (with `_def` and `_pos` lemmas): explicit
  positive absolute constants `23 / 6`, `c = 3 / 46`, and `C = 23 / 6 * exp (23 / 6)`.
* `Papers.«arxiv-2602.06234».chf_eq_exp_sub_add_error` and
  `Papers.«arxiv-2602.06234».norm_chf_le_exp_sub_add_cubic`: explicit-constant forms of the two
  claims in `fourier: lem: chf rv`, plus `Papers.«arxiv-2602.06234».exists_chf_approx_bounds`
  matching the existential `O(ρ^3 t^3)` formulation.
* `Papers.«arxiv-2602.06234».charFun_rademacher_not_tendsto_zero`: Section 1.4 example showing
  that the Rademacher characteristic function equals `cos t` and does not tend to `0` at `∞`.
* `Papers.«arxiv-2602.06234».exists_compact_charFun_not_uniform_approx`: counterexample proving the
  remark *No approximation everywhere* via `smoothingKernel` (supported in `[-1, 1]`).
* `Papers.«arxiv-2602.06234».chf_sum_sub_gaussian_le`,
  `Papers.«arxiv-2602.06234».exists_chf_sum_sub_gaussian_le`, and
  `Papers.«arxiv-2602.06234».exists_chf_sum_sub_gaussian_le_of_sum_sq`: explicit-constant and
  existential forms of `fourier: lem: chf sum`.

## Source correspondence

Corresponds to Part I, Sections 1.4 and 4 of
`berry-esseen.tex`:
* Section 1.4 Rademacher example: `charFun_rademacher_not_tendsto_zero`.
* `\label{fourier: lem: chf rv}` (`\eqref{fourier: eq: chf approximation}`,
  `\eqref{fourier: eq: chf bound}`): `chf_eq_exp_sub_add_error`,
  `norm_chf_le_exp_sub_add_cubic`, `exists_chf_approx_bounds`.
* Remark *No approximation everywhere*: `exists_compact_charFun_not_uniform_approx`.
* `\label{fourier: lem: chf sum}`: `chf_sum_sub_gaussian_le`, `exists_chf_sum_sub_gaussian_le`,
  `exists_chf_sum_sub_gaussian_le_of_sum_sq`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal FourierTransform

namespace Papers.arxiv_2602_06234

/-! ### 1. Elementary Constants, Taylor Remainders, and Moment Comparison -/

/-- Explicit absolute constant `23 / 6` controlling the local log-characteristic error
in `fourier: lem: chf rv`. -/
def chfLocalErrorConst : ℝ :=
  23 / 6

lemma chfLocalErrorConst_def : chfLocalErrorConst = 23 / 6 := by
  unfold chfLocalErrorConst; rfl

lemma chfLocalErrorConst_pos : 0 < chfLocalErrorConst := by
  rw [chfLocalErrorConst_def]; norm_num

/-- Explicit absolute radius constant `c = 3 / 46 = (4 * chfLocalErrorConst)⁻¹` in
`fourier: lem: chf sum`. -/
def chfSumRadiusConst : ℝ :=
  (4 * chfLocalErrorConst)⁻¹

lemma chfSumRadiusConst_def : chfSumRadiusConst = (4 * chfLocalErrorConst)⁻¹ := by
  unfold chfSumRadiusConst; rfl

lemma chfSumRadiusConst_pos : 0 < chfSumRadiusConst := by
  rw [chfSumRadiusConst_def, chfLocalErrorConst_def]; norm_num

/-- Explicit absolute error constant `C = chfLocalErrorConst * exp chfLocalErrorConst`
in `fourier: lem: chf sum`. -/
def chfSumErrorConst : ℝ :=
  chfLocalErrorConst * Real.exp chfLocalErrorConst

lemma chfSumErrorConst_def :
    chfSumErrorConst = chfLocalErrorConst * Real.exp chfLocalErrorConst := by
  unfold chfSumErrorConst; rfl

lemma chfSumErrorConst_pos : 0 < chfSumErrorConst :=
  mul_pos chfLocalErrorConst_pos (Real.exp_pos _)

/-- Cubic remainder bound `‖exp (I * x) - (1 + I * x - x^2 / 2)‖ ≤ |x|^3 / 6` for `x : ℝ`. -/
private lemma norm_exp_I_mul_sub_quadratic_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)‖ ≤
      |x| ^ 3 / 6 := by
  let f₂ : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ))
  let f₃ : ℝ → ℂ := fun u ↦ f₂ u + (u : ℂ) ^ 2 / 2
  have hd2 : ∀ s : ℝ, HasDerivAt f₂ (Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
          (Complex.exp (Complex.I * (s : ℂ)) * Complex.I) s := by
        simpa only [Function.comp_def, id_eq, Complex.ofReal_one, mul_one] using
          (Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).comp s
            (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I)
      have h2 : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) + Complex.I * (u : ℂ)) Complex.I s := by
        simpa only [id_eq, Complex.ofReal_one, mul_one] using
          ((hasDerivAt_id s).ofReal_comp.const_mul Complex.I).const_add (1 : ℂ)
      convert h1.sub h2 using 1; ring
  have hd3 : ∀ s : ℝ, HasDerivAt f₃ (Complex.I * f₂ s) s := fun s ↦ by
    have hsq := ((hasDerivAt_id s).ofReal_comp.pow 2).div_const (2 : ℂ)
    convert (hd2 s).add hsq using 1
    · ext u; simp [f₃, f₂]
    · dsimp only [f₂]
      rw [mul_sub, mul_add, mul_one, ← mul_assoc, Complex.I_mul_I]
      simp [id_eq]
      ring
  have hb2 : ∀ s : ℝ, ‖f₂ s‖ ≤ s ^ 2 / 2 := by
    intro s
    wlog hs : 0 ≤ s generalizing s
    · have hconj : f₂ s = starRingEnd ℂ (f₂ (-s)) := by
        simp only [f₂, map_sub, map_add, map_one, map_mul, Complex.conj_I,
          Complex.ofReal_neg, map_neg, Complex.conj_ofReal, ← Complex.exp_conj]
        ring_nf
      rw [hconj, Complex.norm_conj]
      exact (this (-s) (neg_nonneg.mpr (le_of_not_ge hs))).trans_eq (by ring)
    have hftc : f₂ s = ∫ u in (0 : ℝ)..s, Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd2 u)
        (Continuous.intervalIntegrable (by fun_prop) 0 s)
      simpa [f₂] using h.symm
    rw [hftc]
    calc ‖∫ u in (0 : ℝ)..s, Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)‖
        ≤ ∫ u in (0 : ℝ)..s, u := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs ?_
            (continuous_id.intervalIntegrable 0 s)
          refine ae_of_all _ fun u hu ↦ ?_
          rw [norm_mul, Complex.norm_I, one_mul]
          exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)).trans
            (by rw [Real.norm_eq_abs, abs_of_nonneg hu.1.le])
      _ = s ^ 2 / 2 := by rw [integral_id]; ring
  have hftc3 : f₃ x = ∫ s in (0 : ℝ)..x, Complex.I * f₂ s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd3 s)
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
    simpa [f₃, f₂] using h.symm
  have htarget : Complex.exp (Complex.I * (x : ℂ)) -
      (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2) = f₃ x := by
    dsimp only [f₃, f₂]; ring
  rw [htarget, hftc3]
  calc ‖∫ s in (0 : ℝ)..x, Complex.I * f₂ s‖
      ≤ |∫ s in (0 : ℝ)..x, s ^ 2 / 2| := by
        refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
          (Continuous.intervalIntegrable (by fun_prop) 0 x)
        refine ae_of_all _ fun s ↦ ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hb2 s
    _ = |x ^ 3 / 6| := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_mul_const, integral_pow]
        ring_nf
    _ = |x| ^ 3 / 6 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]

/-- From `Integrable (|X|^3)`, deduce `MemLp X 3 P`, `Integrable (X^2)`, and `Integrable X`. -/
private lemma memLp_three_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) :
    MemLp X 3 P := by
  have h3_ne : ((3 : ℝ≥0∞)) ≠ 0 := by norm_num
  have h3_top : ((3 : ℝ≥0∞)) ≠ ⊤ := by norm_num
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h3_ne h3_top hX.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hnorm3 : Integrable (fun ω ↦ ‖X ω‖ ^ (3 : ℕ)) P := by simpa [Real.norm_eq_abs] using hX3
  have h_eq : (fun ω ↦ ‖X ω‖ₑ ^ (3 : ℝ)) = fun ω ↦ ENNReal.ofReal (‖X ω‖ ^ (3 : ℕ)) := by
    ext ω
    rw [← ofReal_norm, ENNReal.rpow_ofNat, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h_eq]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mp
    hnorm3.hasFiniteIntegral

private lemma integrable_sq_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) :
    Integrable (fun ω ↦ X ω ^ 2) P :=
  (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp
    ((memLp_three_of_integrable_abs_cube hX hX3).mono_exponent (by norm_num))

private lemma integrable_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) :
    Integrable X P :=
  (memLp_three_of_integrable_abs_cube hX hX3).integrable (by norm_num)

/-- Moment inequality `σ^2 ≤ ρ^2` as `(∫ X^2)^3 ≤ (∫ |X|^3)^2` by Jensen (`x ↦ x^(3/2)`). -/
private lemma integral_sq_cube_le_integral_abs_cube_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) :
    (∫ ω, X ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |X ω| ^ (3 : ℕ) ∂P) ^ 2 := by
  have hX2_int := integrable_sq_of_integrable_abs_cube hX hX3
  have h_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ ((3 : ℝ) / 2)) :=
    convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have h_cont : ContinuousOn (fun u : ℝ ↦ u ^ ((3 : ℝ) / 2)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn
  have h_comp : (fun u : ℝ ↦ u ^ ((3 : ℝ) / 2)) ∘ (fun ω ↦ X ω ^ 2) = fun ω ↦ |X ω| ^ (3 : ℕ) := by
    ext ω
    simp only [Function.comp_apply, ← sq_abs (X ω)]
    rw [← Real.rpow_natCast (|X ω|) 2, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_natCast (|X ω|) 3]
    norm_num
  have h_jensen := ConvexOn.map_integral_le h_conv h_cont isClosed_Ici
    (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hX2_int (h_comp ▸ hX3)
  have h_eq_int : (∫ ω, (X ω ^ 2) ^ ((3 : ℝ) / 2) ∂P) = ∫ ω, |X ω| ^ (3 : ℕ) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ congrFun h_comp ω)
  rw [h_eq_int] at h_jensen
  have hnn2 : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  calc (∫ ω, X ω ^ 2 ∂P) ^ 3
      = ((∫ ω, X ω ^ 2 ∂P) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn2]
        norm_num
    _ ≤ (∫ ω, |X ω| ^ (3 : ℕ) ∂P) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hnn2 _) h_jensen 2

private lemma sq_le_rpow_of_cube_le_sq {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hle : s ^ 3 ≤ r ^ 2) :
    s ^ 2 ≤ r ^ ((4 : ℝ) / 3) := by
  calc s ^ 2
      = (s ^ 3) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs, ← Real.rpow_natCast s 2]
        norm_num
    _ ≤ (r ^ 2) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (pow_nonneg hs 3) hle (by positivity)
    _ = r ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
        norm_num

/-! ### 2. Characteristic Function of a Single Random Variable (`fourier: lem: chf rv`) -/

/-- Quadratic Taylor expansion of `charFun (P.map X) t`:
`𝔼[exp(i t X)] = 1 - σ^2 t^2 / 2 + r` with `‖r‖ ≤ (1/6) * ρ^3 |t|^3`. -/
private lemma charFun_sub_quadratic_norm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_mean : ∫ ω, X ω ∂P = 0) (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) (t : ℝ) :
    let σsq : ℝ := ∫ ω, X ω ^ 2 ∂P
    let ρcube : ℝ := ∫ ω, |X ω| ^ (3 : ℕ) ∂P
    ‖charFun (P.map X) t - (1 - (σsq * t ^ 2 / 2 : ℝ))‖ ≤ ρcube * |t| ^ 3 / 6 := by
  intro σsq ρcube
  have hX1 : Integrable X P := integrable_of_integrable_abs_cube hX hX3
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := integrable_sq_of_integrable_abs_cube hX hX3
  have hchf : charFun (P.map X) t = ∫ ω, Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) ∂P := by
    rw [charFun_apply_real, integral_map hX (by fun_prop)]
    congr 1 with ω
    congr 1
    push_cast
    ring
  have hexp_int : Integrable (fun ω ↦ Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ))) P := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    rw [show Complex.I * ((t * X ω : ℝ) : ℂ) = ((t * X ω : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℂ)) P := integrable_const 1
  have h2 : Integrable (fun ω : Ω ↦ Complex.I * (t : ℂ) * (X ω : ℂ)) P :=
    hX1.ofReal.const_mul (Complex.I * (t : ℂ))
  have h3 : Integrable (fun ω : Ω ↦ ((t : ℂ) ^ 2 / 2) * ((X ω ^ 2 : ℝ) : ℂ)) P :=
    hX2.ofReal.const_mul ((t : ℂ) ^ 2 / 2)
  have heq : (fun ω : Ω ↦ (1 : ℂ) + Complex.I * ((t * X ω : ℝ) : ℂ) -
      ((t * X ω : ℝ) : ℂ) ^ 2 / 2) =
      fun ω : Ω ↦ (1 : ℂ) + Complex.I * (t : ℂ) * (X ω : ℂ) -
        ((t : ℂ) ^ 2 / 2) * ((X ω ^ 2 : ℝ) : ℂ) := by
    ext ω; push_cast; ring
  have hpoly_int : Integrable
      (fun ω ↦ (1 : ℂ) + Complex.I * ((t * X ω : ℝ) : ℂ) - ((t * X ω : ℝ) : ℂ) ^ 2 / 2) P := by
    rw [heq]; exact (h1.add h2).sub h3
  have hpoly_eval : (∫ ω, ((1 : ℂ) + Complex.I * ((t * X ω : ℝ) : ℂ) -
      ((t * X ω : ℝ) : ℂ) ^ 2 / 2) ∂P) = 1 - ((σsq * t ^ 2 / 2 : ℝ) : ℂ) := by
    rw [heq]
    have hsplit : (∫ ω, ((1 : ℂ) + Complex.I * (t : ℂ) * (X ω : ℂ) -
        ((t : ℂ) ^ 2 / 2) * ((X ω ^ 2 : ℝ) : ℂ)) ∂P) =
        (∫ ω, ((1 : ℂ) + Complex.I * (t : ℂ) * (X ω : ℂ)) ∂P) -
          ∫ ω, ((t : ℂ) ^ 2 / 2) * ((X ω ^ 2 : ℝ) : ℂ) ∂P := integral_sub (h1.add h2) h3
    rw [hsplit, integral_add h1 h2, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hX_mean,
      Complex.ofReal_zero, mul_zero, add_zero]
    change (1 : ℂ) - ((t : ℂ) ^ 2 / 2) * (σsq : ℂ) = 1 - ((σsq * t ^ 2 / 2 : ℝ) : ℂ)
    push_cast; ring
  rw [hchf, ← hpoly_eval, ← integral_sub hexp_int hpoly_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ ω : Ω, ‖Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) -
      ((1 : ℂ) + Complex.I * ((t * X ω : ℝ) : ℂ) - ((t * X ω : ℝ) : ℂ) ^ 2 / 2)‖ ≤
      (|t| ^ 3 / 6) * |X ω| ^ (3 : ℕ) := fun ω ↦ by
    refine (norm_exp_I_mul_sub_quadratic_le (t * X ω)).trans_eq ?_
    rw [abs_mul, mul_pow]
    ring
  have hint_pt : Integrable (fun ω ↦ ‖Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) -
      ((1 : ℂ) + Complex.I * ((t * X ω : ℝ) : ℂ) - ((t * X ω : ℝ) : ℂ) ^ 2 / 2)‖) P :=
    (hexp_int.sub hpoly_int).norm
  have hmono := integral_mono hint_pt (hX3.const_mul (|t| ^ 3 / 6)) hpt
  rw [integral_const_mul] at hmono
  exact hmono.trans_eq (by dsimp only [ρcube]; ring)

/-- Helper: `(s * t^2)^2 ≤ (r * |t|^3)^(4/3)` when `s^2 ≤ r^(4/3)` and `0 ≤ s, r`. -/
private lemma mul_sq_sq_le_mul_abs_cube_rpow {s r t : ℝ} (hr : 0 ≤ r)
    (hsq_le : s ^ 2 ≤ r ^ ((4 : ℝ) / 3)) :
    (s * t ^ 2) ^ 2 ≤ (r * |t| ^ 3) ^ ((4 : ℝ) / 3) := by
  calc (s * t ^ 2) ^ 2
      = s ^ 2 * |t| ^ 4 := by rw [mul_pow, ← sq_abs t]; ring
    _ ≤ r ^ ((4 : ℝ) / 3) * |t| ^ 4 :=
        mul_le_mul_of_nonneg_right hsq_le (pow_nonneg (abs_nonneg t) 4)
    _ = r ^ ((4 : ℝ) / 3) * (|t| ^ (3 : ℝ)) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_mul (abs_nonneg t), ← Real.rpow_natCast |t| 4]
        norm_num
    _ = (r * |t| ^ 3) ^ ((4 : ℝ) / 3) := by
        rw [← Real.mul_rpow hr (by positivity)]
        norm_num

/-- **Characteristic function of a random variable (`fourier: lem: chf rv`, local approximation
`\eqref{fourier: eq: chf approximation}`)**:
if `𝔼[X] = 0`, `σ^2 = 𝔼[X^2]`, `ρ^3 = 𝔼[|X|^3] < ∞`, and `ρ^3 |t|^3 ≤ 1` (i.e. `|t| ≤ 1 / ρ`
with the `ρ = 0` case included cleanly), then there exists `θ : ℂ` with
`‖θ‖ ≤ chfLocalErrorConst` such that `charFun (P.map X) t = exp (-σ^2 t^2 / 2 + θ * ρ^3 * t^3)`. -/
theorem chf_eq_exp_sub_add_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_mean : ∫ ω, X ω ∂P = 0) (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P)
    {t : ℝ} (ht : (∫ ω, |X ω| ^ (3 : ℕ) ∂P) * |t| ^ 3 ≤ 1) :
    ∃ θ : ℂ, ‖θ‖ ≤ chfLocalErrorConst ∧
      charFun (P.map X) t =
        Complex.exp (-((∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2 : ℝ) +
          θ * ((∫ ω, |X ω| ^ (3 : ℕ) ∂P) * t ^ 3 : ℝ)) := by
  set σsq : ℝ := ∫ ω, X ω ^ 2 ∂P
  set ρcube : ℝ := ∫ ω, |X ω| ^ (3 : ℕ) ∂P
  have hσ_nn : 0 ≤ σsq := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have hρ_nn : 0 ≤ ρcube := integral_nonneg fun ω ↦ by positivity
  by_cases hρt0 : ρcube * t ^ 3 = 0
  · have hzero_abs : ρcube * |t| ^ 3 = 0 := by
      rcases mul_eq_zero.mp hρt0 with h1 | h2
      · rw [h1, zero_mul]
      · have ht0 : t = 0 := by
          by_contra hne
          exact pow_ne_zero 3 hne h2
        rw [ht0, abs_zero, zero_pow three_ne_zero, mul_zero]
    have hσt0 : σsq * t ^ 2 = 0 := by
      have hsq_le := sq_le_rpow_of_cube_le_sq hσ_nn hρ_nn
        (integral_sq_cube_le_integral_abs_cube_sq hX hX3)
      have ha2 : (σsq * t ^ 2) ^ 2 ≤ (ρcube * |t| ^ 3) ^ ((4 : ℝ) / 3) :=
        mul_sq_sq_le_mul_abs_cube_rpow hρ_nn hsq_le
      rw [hzero_abs, Real.zero_rpow (by norm_num)] at ha2
      exact sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg _))
    have hrem := charFun_sub_quadratic_norm_le hX hX_mean hX3 t
    change ‖charFun (P.map X) t - (1 - (σsq * t ^ 2 / 2 : ℝ))‖ ≤ ρcube * |t| ^ 3 / 6 at hrem
    rw [hzero_abs, zero_div, norm_le_zero_iff, sub_eq_zero] at hrem
    refine ⟨0, by simp [chfLocalErrorConst_pos.le], ?_⟩
    rw [hrem, hσt0, zero_div, Complex.ofReal_zero, sub_zero, neg_zero, zero_mul, add_zero,
      Complex.exp_zero]
  · set a : ℝ := σsq * t ^ 2
    set b : ℝ := ρcube * t ^ 3
    have hb_ne : b ≠ 0 := hρt0
    have ha_nn : 0 ≤ a := mul_nonneg hσ_nn (sq_nonneg t)
    have hsq_le := sq_le_rpow_of_cube_le_sq hσ_nn hρ_nn
      (integral_sq_cube_le_integral_abs_cube_sq hX hX3)
    have h_abs_b : |b| = ρcube * |t| ^ 3 := by
      dsimp only [b]; rw [abs_mul, abs_of_nonneg hρ_nn, abs_pow]
    have ha2_le_b : a ^ 2 ≤ |b| := by
      rw [h_abs_b]
      calc a ^ 2
          ≤ (ρcube * |t| ^ 3) ^ ((4 : ℝ) / 3) := mul_sq_sq_le_mul_abs_cube_rpow hρ_nn hsq_le
        _ ≤ (ρcube * |t| ^ 3) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge
              (by rw [← h_abs_b]; exact abs_pos.mpr hb_ne) ht (by norm_num)
        _ = ρcube * |t| ^ 3 := Real.rpow_one _
    have habs_b_le : |b| ≤ 1 := by rwa [h_abs_b]
    have ha_le_one : a ≤ 1 := by
      have : a ^ 2 ≤ 1 ^ 2 := ha2_le_b.trans (by linarith)
      nlinarith
    set z : ℂ := charFun (P.map X) t - (1 - ((a / 2 : ℝ) : ℂ))
    have hz_norm : ‖z‖ ≤ |b| / 6 := by
      have hrem := charFun_sub_quadratic_norm_le hX hX_mean hX3 t
      simpa [z, a, b, h_abs_b, mul_div_assoc] using hrem
    set x : ℂ := -((a / 2 : ℝ) : ℂ) + z
    have hx_norm : ‖x‖ ≤ 2 / 3 := by
      calc ‖x‖
          ≤ ‖-((a / 2 : ℝ) : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = a / 2 + ‖z‖ := by
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        _ ≤ 1 / 2 + 1 / 6 := add_le_add (by linarith) (hz_norm.trans (by linarith))
        _ = 2 / 3 := by norm_num
    have hx_lt_one : ‖x‖ < 1 := hx_norm.trans_lt (by norm_num)
    have h1x : 1 + x = charFun (P.map X) t := by
      dsimp only [x, z]; ring
    have h1x_ne : 1 + x ≠ 0 := by
      intro h0
      have : (1 : ℝ) ≤ ‖x‖ := by
        have hx1 : x = -1 := eq_neg_of_add_eq_zero_right h0
        rw [hx1, norm_neg, norm_one]
      linarith
    have hlog_err : ‖Complex.log (1 + x) - x‖ ≤ 3 / 2 * ‖x‖ ^ 2 := by
      have hbd := Complex.norm_log_one_add_sub_self_le hx_lt_one
      have hinv : (1 - ‖x‖)⁻¹ ≤ 3 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      calc ‖Complex.log (1 + x) - x‖
          ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 := hbd
        _ ≤ ‖x‖ ^ 2 * 3 / 2 := by gcongr
        _ = 3 / 2 * ‖x‖ ^ 2 := by ring
    set rem : ℂ := Complex.log (1 + x) - x + z
    have hrem_norm : ‖rem‖ ≤ chfLocalErrorConst * |b| := by
      calc ‖rem‖
          ≤ ‖Complex.log (1 + x) - x‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 3 / 2 * ‖x‖ ^ 2 + |b| / 6 := add_le_add hlog_err hz_norm
        _ ≤ 3 / 2 * ((4 / 9 : ℝ) * |b|) + |b| / 6 := by
            have hx_tight : ‖x‖ ^ 2 ≤ (4 / 9 : ℝ) * |b| := by
              have hx_le : ‖x‖ ≤ a / 2 + |b| / 6 := by
                calc ‖x‖
                    ≤ ‖-((a / 2 : ℝ) : ℂ)‖ + ‖z‖ := norm_add_le _ _
                  _ = a / 2 + ‖z‖ := by
                      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
                        abs_of_nonneg (by linarith)]
                  _ ≤ a / 2 + |b| / 6 := add_le_add le_rfl hz_norm
              have ha_abs_b : a * |b| ≤ |b| := by nlinarith [abs_nonneg b]
              have hb_sq : |b| ^ 2 ≤ |b| := by nlinarith [abs_nonneg b]
              calc ‖x‖ ^ 2
                  ≤ (a / 2 + |b| / 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
                _ = a ^ 2 / 4 + a * |b| / 6 + |b| ^ 2 / 36 := by ring
                _ ≤ |b| / 4 + |b| / 6 + |b| / 36 := by linarith
                _ = (4 / 9 : ℝ) * |b| := by ring
            nlinarith
        _ = (5 / 6 : ℝ) * |b| := by ring
        _ ≤ chfLocalErrorConst * |b| := by
            rw [chfLocalErrorConst_def]; gcongr; norm_num
    refine ⟨rem / (b : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr hb_ne)]
      exact hrem_norm
    · have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
      have hexp : -((a / 2 : ℝ) : ℂ) + (rem / (b : ℂ)) * (b : ℂ) = Complex.log (1 + x) := by
        rw [div_mul_cancel₀ _ hb_c]
        dsimp only [rem, x]
        ring
      rw [show -(((σsq * t ^ 2 / 2 : ℝ) : ℂ)) + (rem / (b : ℂ)) * ((ρcube * t ^ 3 : ℝ) : ℂ) =
          -((a / 2 : ℝ) : ℂ) + (rem / (b : ℂ)) * (b : ℂ) by
        dsimp only [a, b], hexp, Complex.exp_log h1x_ne, h1x]

/-- **Characteristic function of a random variable (`fourier: lem: chf rv`, global modulus bound
`\eqref{fourier: eq: chf bound}`)**:
for all `t : ℝ`, `‖charFun (P.map X) t‖ ≤ exp (-σ^2 t^2 / 2 + chfLocalErrorConst * ρ^3 |t|^3)`. -/
theorem norm_chf_le_exp_sub_add_cubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_mean : ∫ ω, X ω ∂P = 0) (hX3 : Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P) (t : ℝ) :
    ‖charFun (P.map X) t‖ ≤
      Real.exp (-((∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2) +
        chfLocalErrorConst * (∫ ω, |X ω| ^ (3 : ℕ) ∂P) * |t| ^ 3) := by
  set σsq : ℝ := ∫ ω, X ω ^ 2 ∂P
  set ρcube : ℝ := ∫ ω, |X ω| ^ (3 : ℕ) ∂P
  have hσ_nn : 0 ≤ σsq := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have hρ_nn : 0 ≤ ρcube := integral_nonneg fun ω ↦ by positivity
  by_cases ht : ρcube * |t| ^ 3 ≤ 1
  · obtain ⟨θ, hθ, hchf⟩ := chf_eq_exp_sub_add_error hX hX_mean hX3 ht
    rw [hchf, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hre_le : θ.re * (ρcube * t ^ 3) ≤ |θ.re| * |ρcube * t ^ 3| := by
      rw [← abs_mul]; exact le_abs_self _
    have hθ_re : |θ.re| ≤ chfLocalErrorConst := (Complex.abs_re_le_norm θ).trans hθ
    have h_abs_cube : |ρcube * t ^ 3| = ρcube * |t| ^ 3 := by
      rw [abs_mul, abs_of_nonneg hρ_nn, abs_pow]
    calc -(σsq * t ^ 2 / 2) + θ.re * (ρcube * t ^ 3)
        ≤ -(σsq * t ^ 2 / 2) + |θ.re| * |ρcube * t ^ 3| := add_le_add le_rfl hre_le
      _ ≤ -(σsq * t ^ 2 / 2) + chfLocalErrorConst * (ρcube * |t| ^ 3) := by
          rw [h_abs_cube]
          gcongr
      _ = -(σsq * t ^ 2 / 2) + chfLocalErrorConst * ρcube * |t| ^ 3 := by ring
  · push Not at ht
    have h1 : ‖charFun (P.map X) t‖ ≤ 1 := norm_charFun_le_one t
    have hsq_le := sq_le_rpow_of_cube_le_sq hσ_nn hρ_nn
      (integral_sq_cube_le_integral_abs_cube_sq hX hX3)
    have hgt : 1 < ρcube * |t| ^ 3 := ht
    have hρt_nn : 0 ≤ ρcube * |t| ^ 3 := mul_nonneg hρ_nn (pow_nonneg (abs_nonneg t) 3)
    have ha2 : (σsq * t ^ 2) ^ 2 ≤ (ρcube * |t| ^ 3) ^ 2 := by
      calc (σsq * t ^ 2) ^ 2
          ≤ (ρcube * |t| ^ 3) ^ ((4 : ℝ) / 3) := mul_sq_sq_le_mul_abs_cube_rpow hρ_nn hsq_le
        _ ≤ (ρcube * |t| ^ 3) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num)
        _ = (ρcube * |t| ^ 3) ^ 2 := Real.rpow_natCast _ 2
    have hσt_le : σsq * t ^ 2 ≤ ρcube * |t| ^ 3 := by
      have ha_nn : 0 ≤ σsq * t ^ 2 := mul_nonneg hσ_nn (sq_nonneg t)
      nlinarith
    have hnonneg : 0 ≤ -(σsq * t ^ 2 / 2) + chfLocalErrorConst * ρcube * |t| ^ 3 := by
      have hc1 : 1 ≤ chfLocalErrorConst := by rw [chfLocalErrorConst_def]; norm_num
      nlinarith
    exact h1.trans (Real.one_le_exp hnonneg)

/-- Existential formulation of `fourier: lem: chf rv` matching `berry-esseen.tex`. -/
theorem exists_chf_approx_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ},
        AEMeasurable X P → (∫ ω, X ω ∂P = 0) →
        Integrable (fun ω ↦ |X ω| ^ (3 : ℕ)) P →
        (∀ t : ℝ, (∫ ω, |X ω| ^ (3 : ℕ) ∂P) * |t| ^ 3 ≤ 1 →
          ∃ θ : ℂ, ‖θ‖ ≤ C ∧
            charFun (P.map X) t =
              Complex.exp (-((∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2 : ℝ) +
                θ * ((∫ ω, |X ω| ^ (3 : ℕ) ∂P) * t ^ 3 : ℝ))) ∧
        (∀ t : ℝ, ‖charFun (P.map X) t‖ ≤
          Real.exp (-((∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2) +
            C * (∫ ω, |X ω| ^ (3 : ℕ) ∂P) * |t| ^ 3)) :=
  ⟨chfLocalErrorConst, chfLocalErrorConst_pos,
    fun hX hmean hX3 ↦
      ⟨fun _ ht ↦ chf_eq_exp_sub_add_error hX hmean hX3 ht,
       fun t ↦ norm_chf_le_exp_sub_add_cubic hX hmean hX3 t⟩⟩

/-! ### 3. Rademacher Oscillation and Counterexample to Global Approximation -/

/-- **Section 1.4 Rademacher example**:
The characteristic function of the Rademacher distribution equals `cos t` for all `t : ℝ`,
and therefore does not converge to `0` as `t → ∞` (witnessed along `t_n = 2 * π * n`). -/
theorem charFun_rademacher_not_tendsto_zero :
    (∀ t : ℝ, charFun TauCeti.Probability.rademacherMeasure t = Real.cos t) ∧
      ¬ Filter.Tendsto (fun t : ℝ ↦ charFun TauCeti.Probability.rademacherMeasure t)
        Filter.atTop (nhds 0) := by
  refine ⟨TauCeti.Probability.charFun_rademacherMeasure, fun htend ↦ ?_⟩
  have hseq : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi)
  have hcomp := htend.comp hseq
  change Filter.Tendsto
    (fun n : ℕ ↦ charFun TauCeti.Probability.rademacherMeasure ((n : ℝ) * (2 * Real.pi)))
    Filter.atTop (nhds 0) at hcomp
  have hconst :
      (fun n : ℕ ↦ charFun TauCeti.Probability.rademacherMeasure ((n : ℝ) * (2 * Real.pi))) =
        fun _ : ℕ ↦ (1 : ℂ) := by
    ext n
    rw [TauCeti.Probability.charFun_rademacherMeasure, Real.cos_nat_mul_two_pi, Complex.ofReal_one]
  rw [hconst] at hcomp
  exact one_ne_zero (tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℂ)) tendsto_const_nhds hcomp)

/-- **Remark (*No approximation everywhere*)**:
There exists a centered probability law on `ℝ` with finite positive variance and finite third moment
whose characteristic function is supported in `[-1, 1]` (built from `smoothingKernel`), so the
approximation `charFun (P.map X) t = exp (-σ^2 t^2 / 2 + θ * ρ^3 t^3)` with uniformly bounded `θ`
cannot hold for all `t : ℝ`. -/
theorem exists_compact_charFun_not_uniform_approx :
    ∃ (P : Measure ℝ), IsProbabilityMeasure P ∧
      (∫ x, x ∂P = 0) ∧
      Integrable (fun x : ℝ ↦ |x| ^ (3 : ℕ)) P ∧
      (0 < ∫ x : ℝ, x ^ 2 ∂P) ∧
      Function.support (charFun (P.map id)) ⊆ Set.Icc (-1 : ℝ) 1 ∧
      HasCompactSupport (charFun (P.map id)) ∧
      ∀ C : ℝ, ∃ t : ℝ, ∀ θ : ℂ, ‖θ‖ ≤ C →
        charFun (P.map id) t ≠
          Complex.exp (-((∫ x, x ^ 2 ∂P) * t ^ 2 / 2 : ℝ) +
            θ * ((∫ x, |x| ^ (3 : ℕ) ∂P) * t ^ 3 : ℝ)) := by
  let P : Measure ℝ := volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (smoothingKernel x))
  have hmeas : AEMeasurable (fun x : ℝ ↦ (smoothingKernel x : ℝ)) volume :=
    smoothingKernel.continuous.measurable.aemeasurable
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume] smoothingKernel :=
    ae_of_all _ smoothingKernel_nonneg
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal smoothingKernel.integrable hnn,
      integral_smoothingKernel, ENNReal.ofReal_one]
  have hmean : ∫ x, x ∂P = 0 := by
    rw [TauCeti.Probability.integral_withDensity_ofReal hmeas hnn]
    have hneg : ∫ x : ℝ, smoothingKernel x • x ∂volume =
        ∫ x : ℝ, -(smoothingKernel x • x) ∂volume := by
      rw [← integral_neg_eq_self]
      congr 1 with x
      simp [smoothingKernel_even]
    rw [integral_neg] at hneg
    linarith
  have hX3 : Integrable (fun x : ℝ ↦ |x| ^ (3 : ℕ)) P := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn]
    refine (smoothingKernel.integrable_pow_mul volume 3).mono'
      ((smoothingKernel.continuous.smul (continuous_abs.pow 3)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    simp [smul_eq_mul, Real.norm_eq_abs, mul_comm]
  have hvar_pos : 0 < ∫ x : ℝ, x ^ 2 ∂P := by
    rw [TauCeti.Probability.integral_withDensity_ofReal hmeas hnn]
    have hcont : Continuous (fun x : ℝ ↦ smoothingKernel x • x ^ 2) :=
      smoothingKernel.continuous.smul (continuous_pow 2)
    have hint2 : Integrable (fun x : ℝ ↦ smoothingKernel x • x ^ 2) volume :=
      (smoothingKernel.integrable_pow_mul volume 2).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simp [smul_eq_mul, Real.norm_eq_abs, mul_comm])
    have hne : ∃ x : ℝ, smoothingKernel x • x ^ 2 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hae : (smoothingKernel : ℝ → ℝ) =ᵐ[volume] 0 := ae_iff.mpr <|
        measure_mono_null (fun x (hx : smoothingKernel x ≠ 0) ↦ by
          by_contra hx0
          exact hx (mul_eq_zero.mp (hzero x) |>.resolve_right (pow_ne_zero 2 hx0)))
          (measure_singleton (0 : ℝ))
      have h1 := integral_smoothingKernel
      rw [integral_congr_ae hae] at h1
      simp only [Pi.zero_apply, integral_zero] at h1
      exact one_ne_zero h1.symm
    obtain ⟨x, hx⟩ := hne
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint2
      (fun x ↦ mul_nonneg (smoothingKernel_nonneg x) (sq_nonneg x)) hx
  have hsupp : Function.support (charFun (P.map id)) ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have hchf_eq : charFun (P.map id) t =
        𝓕 (fun x : ℝ ↦ (smoothingKernel x : ℂ)) (-(t / (2 * Real.pi))) := by
      rw [Measure.map_id, charFun_apply_real,
        TauCeti.Probability.integral_withDensity_ofReal hmeas hnn,
        Real.fourier_real_eq_integral_exp_smul]
      congr 1 with x
      rw [Complex.real_smul, smul_eq_mul, mul_comm (smoothingKernel x : ℂ)]
      congr 2
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    rw [Function.mem_support, hchf_eq] at ht
    have hmem := fourier_smoothingKernel_support_subset (Function.mem_support.mpr ht)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [Set.mem_Icc] at hmem ⊢
    constructor
    · have hle : -(t / (2 * Real.pi)) * (2 * Real.pi) ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hmem.2 h2pi_pos.le
      rw [neg_mul, div_mul_cancel₀ _ h2pi_pos.ne', inv_mul_cancel₀ h2pi_pos.ne'] at hle
      linarith
    · have hle : -(2 * Real.pi)⁻¹ * (2 * Real.pi) ≤ -(t / (2 * Real.pi)) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hmem.1 h2pi_pos.le
      rw [neg_mul, neg_mul, inv_mul_cancel₀ h2pi_pos.ne', div_mul_cancel₀ _ h2pi_pos.ne'] at hle
      linarith
  have hcompact : HasCompactSupport (charFun (P.map id)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  refine ⟨P, hprob, hmean, hX3, hvar_pos, hsupp, hcompact, fun C ↦ ⟨2, fun θ _ heq ↦ ?_⟩⟩
  have hchf_zero : charFun (P.map id) 2 = 0 :=
    Function.notMem_support.mp fun h2 ↦ by linarith [(hsupp h2).2]
  rw [hchf_zero] at heq
  exact Complex.exp_ne_zero _ heq.symm

/-! ### 4. Characteristic Function of a Sum of Independent Variables (`fourier: lem: chf sum`) -/

/-- **Characteristic function of a sum (`fourier: lem: chf sum`, explicit constants)**:
for independent mean-zero random variables `X_0, …, X_{n-1}` with `∑_{k<n} 𝔼[X_k^2] = 1`
(equivalently `Var[∑_{k<n} X_k; P] = 1`) and `ρ^3 = ∑_{k<n} 𝔼[|X_k|^3] < ∞`,
whenever `ρ^3 * |t| ≤ chfSumRadiusConst`,
`‖charFun (P.map (∑ k ∈ Finset.range n, X k)) t - exp (-t^2 / 2)‖ ≤
  chfSumErrorConst * ρ^3 * |t|^3 * exp (-t^2 / 4)`. -/
theorem chf_sum_sub_gaussian_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P)
    (hX_indep : iIndepFun ((Finset.range n).restrict X) P)
    (hX_mean : ∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 1)
    {t : ℝ} (ht : (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ≤ chfSumRadiusConst) :
    ‖charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range n, X k ω)) t -
        Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      chfSumErrorConst * (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ^ 3 *
        Real.exp (-(t ^ 2 / 4)) := by
  set s := Finset.range n
  set ρcube : ℝ := ∑ k ∈ s, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P
  have hρ_nn : 0 ≤ ρcube :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by positivity
  have hprod_chf : charFun (P.map (fun ω ↦ ∑ k ∈ s, X k ω)) t =
      ∏ k ∈ s, charFun (P.map (X k)) t := by
    have h := hX_indep.charFun_map_fun_finsetSum_eq_prod hX_meas
    simpa only [Finset.prod_apply] using congrFun h t
  rw [hprod_chf]
  have hρ_term_le : ∀ k ∈ s, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P ≤ ρcube := fun k hk ↦
    Finset.single_le_sum (f := fun j ↦ ∫ ω, |X j ω| ^ (3 : ℕ) ∂P)
      (fun j _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3) hk
  by_cases ht_small : ρcube * |t| ^ 3 ≤ 1
  · have hk_bound : ∀ k ∈ s, (∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ^ 3 ≤ 1 := fun k hk ↦
      (mul_le_mul_of_nonneg_right (hρ_term_le k hk) (pow_nonneg (abs_nonneg t) 3)).trans ht_small
    choose θ hθ_norm hθ_eq using fun k : s ↦
      chf_eq_exp_sub_add_error (hX_meas k.1 k.2) (hX_mean k.1 k.2) (hX3 k.1 k.2) (hk_bound k.1 k.2)
    let θ_sum : ℂ := ∑ k : s, θ k * ((∫ ω, |X k.1 ω| ^ (3 : ℕ) ∂P : ℝ) : ℂ)
    have hprod_eq : (∏ k ∈ s, charFun (P.map (X k)) t) =
        Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) + θ_sum * (t : ℂ) ^ 3) := by
      rw [← Finset.prod_coe_sort s (fun k ↦ charFun (P.map (X k)) t),
        Finset.prod_congr rfl fun k _ ↦ hθ_eq k, ← Complex.exp_sum, Finset.sum_add_distrib]
      refine congrArg Complex.exp (congrArg₂ (· + ·) ?_ ?_)
      · simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_sum]
        rw [Finset.sum_coe_sort s (fun k ↦ -((∫ ω, X k ω ^ 2 ∂P) * t ^ 2 / 2)),
          Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, hvar, one_mul]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
    let w : ℂ := θ_sum * (t : ℂ) ^ 3
    have hw_norm : ‖w‖ ≤ chfLocalErrorConst * ρcube * |t| ^ 3 := by
      calc ‖w‖
          = ‖θ_sum‖ * |t| ^ 3 := by
            dsimp only [w]
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (∑ k : s, ‖θ k * ((∫ ω, |X k.1 ω| ^ (3 : ℕ) ∂P : ℝ) : ℂ)‖) * |t| ^ 3 :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (abs_nonneg t) 3)
        _ ≤ (∑ k : s, chfLocalErrorConst * ∫ ω, |X k.1 ω| ^ (3 : ℕ) ∂P) * |t| ^ 3 := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_)
              (pow_nonneg (abs_nonneg t) 3)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (integral_nonneg fun ω ↦ by positivity)]
            exact mul_le_mul_of_nonneg_right (hθ_norm k) (integral_nonneg fun ω ↦ by positivity)
        _ = chfLocalErrorConst * ρcube * |t| ^ 3 := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun k ↦ ∫ ω, |X k ω| ^ (3 : ℕ) ∂P),
              mul_assoc]
    have hw_le_const : ‖w‖ ≤ chfLocalErrorConst := by
      rw [mul_assoc] at hw_norm
      exact hw_norm.trans (mul_le_of_le_one_right chfLocalErrorConst_pos.le ht_small)
    have hexp_sub_one : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
      have hbd := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hbd
      have h_lin : (-‖w‖ + 1) * Real.exp ‖w‖ ≤ 1 := by
        calc (-‖w‖ + 1) * Real.exp ‖w‖
            ≤ Real.exp (-‖w‖) * Real.exp ‖w‖ :=
              mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-‖w‖)) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hexp_half : Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-(t ^ 2 / 4)) := by
      apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg t]
    rw [hprod_eq]
    calc ‖Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) + w) - Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖
        = ‖Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ * ‖Complex.exp w - 1‖ := by
          rw [Complex.exp_add, show Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp w -
              Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) =
              Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) * (Complex.exp w - 1) by ring, norm_mul]
      _ = Real.exp (-(t ^ 2 / 2)) * ‖Complex.exp w - 1‖ := by
          rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      _ ≤ Real.exp (-(t ^ 2 / 4)) * (‖w‖ * Real.exp chfLocalErrorConst) :=
          mul_le_mul hexp_half
            (hexp_sub_one.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr hw_le_const) (norm_nonneg w)))
            (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-(t ^ 2 / 4)) *
            (chfLocalErrorConst * ρcube * |t| ^ 3 * Real.exp chfLocalErrorConst) := by
          gcongr
      _ = chfSumErrorConst * ρcube * |t| ^ 3 * Real.exp (-(t ^ 2 / 4)) := by
          rw [chfSumErrorConst_def]; ring
  · push Not at ht_small
    have hprod_norm : ‖∏ k ∈ s, charFun (P.map (X k)) t‖ ≤
        Real.exp (-(t ^ 2 / 2) + chfLocalErrorConst * ρcube * |t| ^ 3) := by
      calc ‖∏ k ∈ s, charFun (P.map (X k)) t‖
          = ∏ k ∈ s, ‖charFun (P.map (X k)) t‖ := norm_prod _ _
        _ ≤ ∏ k ∈ s, Real.exp (-((∫ ω, X k ω ^ 2 ∂P) * t ^ 2 / 2) +
              chfLocalErrorConst * (∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ^ 3) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦
              norm_chf_le_exp_sub_add_cubic (hX_meas k hk) (hX_mean k hk) (hX3 k hk) t
        _ = Real.exp (∑ k ∈ s, (-((∫ ω, X k ω ^ 2 ∂P) * t ^ 2 / 2) +
              chfLocalErrorConst * (∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ^ 3)) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(t ^ 2 / 2) + chfLocalErrorConst * ρcube * |t| ^ 3) := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
              ← Finset.sum_mul, hvar, one_mul]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            rw [← mul_assoc]
    have h_abs_cube : chfLocalErrorConst * ρcube * |t| ^ 3 ≤ t ^ 2 / 4 := by
      have hc_eq : chfLocalErrorConst * chfSumRadiusConst = 1 / 4 := by
        rw [chfSumRadiusConst_def, chfLocalErrorConst_def]; norm_num
      calc chfLocalErrorConst * ρcube * |t| ^ 3
          = chfLocalErrorConst * (ρcube * |t|) * |t| ^ 2 := by ring
        _ ≤ chfLocalErrorConst * chfSumRadiusConst * |t| ^ 2 := by
            gcongr; exact chfLocalErrorConst_pos.le
        _ = t ^ 2 / 4 := by rw [sq_abs, hc_eq]; ring
    have hprod_le : ‖∏ k ∈ s, charFun (P.map (X k)) t‖ ≤ Real.exp (-(t ^ 2 / 4)) := by
      refine hprod_norm.trans (Real.exp_le_exp.mpr ?_)
      linarith
    have hgauss_le : ‖Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤ Real.exp (-(t ^ 2 / 4)) := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    have h2_le_C : (2 : ℝ) ≤ chfSumErrorConst := by
      rw [chfSumErrorConst_def, chfLocalErrorConst_def]
      have h1 : (1 : ℝ) ≤ Real.exp (23 / 6) := Real.one_le_exp (by norm_num)
      linarith
    calc ‖(∏ k ∈ s, charFun (P.map (X k)) t) - Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖
        ≤ ‖∏ k ∈ s, charFun (P.map (X k)) t‖ + ‖Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ Real.exp (-(t ^ 2 / 4)) + Real.exp (-(t ^ 2 / 4)) := add_le_add hprod_le hgauss_le
      _ = 2 * 1 * Real.exp (-(t ^ 2 / 4)) := by ring
      _ ≤ chfSumErrorConst * (ρcube * |t| ^ 3) * Real.exp (-(t ^ 2 / 4)) := by
          gcongr
      _ = chfSumErrorConst * ρcube * |t| ^ 3 * Real.exp (-(t ^ 2 / 4)) := by ring

/-- Existential formulation of `fourier: lem: chf sum` matching `berry-esseen.tex`, with hypothesis
`Var[∑ k ∈ Finset.range n, X k; P] = 1` equivalent to `∑_{k < n} 𝔼[X_k^2] = 1`. -/
theorem exists_chf_sum_sub_gaussian_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} {X : ℕ → Ω → ℝ},
        (∀ k ∈ Finset.range n, AEMeasurable (X k) P) →
        iIndepFun ((Finset.range n).restrict X) P →
        (∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0) →
        (∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
        Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1 →
        ∀ t : ℝ, (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ≤ c →
          ‖charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range n, X k ω)) t -
              Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
            C * (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ^ 3 *
              Real.exp (-(t ^ 2 / 4)) := by
  refine ⟨chfSumErrorConst, chfSumRadiusConst, chfSumErrorConst_pos, chfSumRadiusConst_pos, ?_⟩
  intro Ω _ P _ n X hX_meas hX_indep hX_mean hX3 hvar t ht
  have hmem2 : ∀ k ∈ Finset.range n, MemLp (X k) 2 P := fun k hk ↦
    (memLp_three_of_integrable_abs_cube (hX_meas k hk) (hX3 k hk)).mono_exponent (by norm_num)
  have hpair : Set.Pairwise ↑(Finset.range n) (fun i j ↦ X i ⟂ᵢ[P] X j) := by
    intro i hi j hj hij
    exact hX_indep.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h ↦ hij (congrArg Subtype.val h))
  have hvar_sum : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 1 := by
    have h1 := IndepFun.variance_sum hmem2 hpair
    have hfun : (∑ k ∈ Finset.range n, X k) = fun ω ↦ ∑ k ∈ Finset.range n, X k ω := by
      ext ω; simp
    rw [hfun, hvar] at h1
    calc ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P
        = ∑ k ∈ Finset.range n, Var[X k; P] :=
          Finset.sum_congr rfl fun k hk ↦
            (variance_of_integral_eq_zero (hX_meas k hk) (hX_mean k hk)).symm
      _ = 1 := h1.symm
  exact chf_sum_sub_gaussian_le hX_meas hX_indep hX_mean hX3 hvar_sum ht

/-- Literal existential formulation of `fourier: lem: chf sum` matching `berry-esseen.tex` with
`∑_{k < n} 𝔼[X_k^2] = 1` and `|t| ≤ c / ∑_{k < n} 𝔼[|X_k|^3]`. -/
theorem exists_chf_sum_sub_gaussian_le_of_sum_sq :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} {X : ℕ → Ω → ℝ},
        (∀ k ∈ Finset.range n, AEMeasurable (X k) P) →
        iIndepFun ((Finset.range n).restrict X) P →
        (∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0) →
        (∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
        (∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 1) →
        ∀ t : ℝ, |t| ≤ c / ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P →
          ‖charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range n, X k ω)) t -
              Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
            C * (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P) * |t| ^ 3 *
              Real.exp (-(t ^ 2 / 4)) := by
  refine ⟨chfSumErrorConst, chfSumRadiusConst, chfSumErrorConst_pos, chfSumRadiusConst_pos, ?_⟩
  intro Ω _ P _ n X hX_meas hX_indep hX_mean hX3 hvar_sum t ht
  set ρcube : ℝ := ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P
  have hρ_nn : 0 ≤ ρcube :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by positivity
  have hρ_pos : 0 < ρcube := by
    refine lt_of_le_of_ne hρ_nn ?_
    intro hzero
    have heach3 : ∀ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P = 0 := fun k hk ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun ω ↦ by positivity).mp
        hzero.symm k hk
    have heach2 : ∀ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 0 := fun k hk ↦ by
      have hcube := integral_sq_cube_le_integral_abs_cube_sq (hX_meas k hk) (hX3 k hk)
      rw [heach3 k hk, zero_pow two_ne_zero] at hcube
      have hsq_nn : 0 ≤ ∫ ω, X k ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have hpow0 : (∫ ω, X k ω ^ 2 ∂P) ^ 3 = 0 := le_antisymm hcube (pow_nonneg hsq_nn 3)
      exact ((pow_eq_zero_iff' (n := 3) (a := ∫ ω, X k ω ^ 2 ∂P)).mp hpow0).1
    have hsum0 : ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = 0 := Finset.sum_eq_zero heach2
    linarith [hvar_sum, hsum0]
  have hρt : ρcube * |t| ≤ chfSumRadiusConst := by
    calc ρcube * |t|
        ≤ ρcube * (chfSumRadiusConst / ρcube) := mul_le_mul_of_nonneg_left ht hρ_nn
      _ = chfSumRadiusConst := mul_div_cancel₀ _ hρ_pos.ne'
  exact chf_sum_sub_gaussian_le hX_meas hX_indep hX_mean hX3 hvar_sum hρt

end Papers.arxiv_2602_06234
