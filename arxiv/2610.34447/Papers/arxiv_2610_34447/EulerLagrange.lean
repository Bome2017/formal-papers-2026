module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_34447.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Fréchet Differentiability of the Elastic Bending Energy (`arXiv:2610.34447`, §3.1)

This module formalizes the curvature variable `v_u` and Lemma 3.1 of Marius Müller, *An
Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`):

* `Papers.arxiv_2610_34447.vuFun`: the graphical elastica curvature variable
  `v_u(x) = u''(x) / (1 + u'(x)^2)^(5/4)` (eq. (3.1)).
* `Papers.arxiv_2610_34447.bendingDeriv`, `Papers.arxiv_2610_34447.bendingDerivL`,
  `Papers.arxiv_2610_34447.hasFDerivAt_bendingEnergy`,
  `Papers.arxiv_2610_34447.hasDerivAt_bendingEnergy_add_smul`,
  `Papers.arxiv_2610_34447.bendingDeriv_eq_two_mul_integral_vuFun`, and
  `Papers.arxiv_2610_34447.hasWeakLineDerivOn_derivFun_div_weight`: Fréchet differentiability
  of the elastic bending energy `ℬ : W^{2,2}(0, 1) → ℝ` and its compact representation in terms
  of `v_u` (Lemma 3.1, ).

## Main declarations

* `Papers.arxiv_2610_34447.vuFun`, `Papers.arxiv_2610_34447.memLp_vuFun`,
  `Papers.arxiv_2610_34447.integrable_vuFun`,
  `Papers.arxiv_2610_34447.bendingEnergy_eq_integral_vuFun_sq`
* `Papers.arxiv_2610_34447.bendingDeriv`, `Papers.arxiv_2610_34447.bendingDerivL`,
  `Papers.arxiv_2610_34447.hasFDerivAt_bendingEnergy`,
  `Papers.arxiv_2610_34447.hasDerivAt_bendingEnergy_add_smul`
* `Papers.arxiv_2610_34447.bendingDeriv_eq_two_mul_integral_vuFun`,
  `Papers.arxiv_2610_34447.hasWeakLineDerivOn_derivFun_div_weight`

## Source correspondence

* `AltCaffarelliElastica.tex`, §3.1:
  * Eq. (3.1): `Papers.arxiv_2610_34447.vuFun`.
  * Lemma 3.1: `Papers.arxiv_2610_34447.hasFDerivAt_bendingEnergy`,
    `Papers.arxiv_2610_34447.bendingDeriv_eq_two_mul_integral_vuFun`,
    `Papers.arxiv_2610_34447.hasWeakLineDerivOn_derivFun_div_weight`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2610_34447

/-! ### Part 1: Curvature variable `v_u` and Fréchet derivative `Dℬ(u)` (Lemma 3.1) -/

/-- The curvature variable `v_u(x) = u''(x) / (1 + u'(x)^2)^(5/4)` (`AltCaffarelliElastica.tex`,
eq. (3.1)). -/
def vuFun (u : W22Unit) (x : ℝ) : ℝ :=
  deriv2Lp u x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)

/-- Definitional formula for `Papers.arxiv_2610_34447.vuFun`. -/
theorem vuFun_def (u : W22Unit) (x : ℝ) :
    vuFun u x = deriv2Lp u x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) := by rfl

private lemma one_add_sq_pos' (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma one_le_one_add_sq_rpow (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ (1 + t ^ 2) ^ r :=
  Real.one_le_rpow (by nlinarith [sq_nonneg t]) hr

/-- `v_u` belongs to `L²(0, 1)` for every `u ∈ W^{2,2}(0, 1)`. -/
theorem memLp_vuFun (u : W22Unit) :
    MemLp (vuFun u) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine (memLp_deriv2Lp u).mono ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hcont : Continuous (fun x ↦ ((1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))⁻¹) :=
      ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const
        fun _ ↦ Or.inr (by norm_num)).inv₀ fun x ↦
          (Real.rpow_pos_of_pos (one_add_sq_pos' _) _).ne'
    exact ((memLp_deriv2Lp u).aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  · rw [vuFun_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' _) _)]
    exact div_le_self (abs_nonneg _)
      (one_le_one_add_sq_rpow (derivFun u x) (by norm_num : (0 : ℝ) ≤ 5 / 4))

/-- `v_u` is integrable on `(0, 1)`. -/
theorem integrable_vuFun (u : W22Unit) :
    Integrable (vuFun u) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (memLp_vuFun u).integrable one_le_two

/-- `ℬ(u) = ∫_{(0,1)} v_u(x)^2 dx`. -/
theorem bendingEnergy_eq_integral_vuFun_sq (u : W22Unit) :
    bendingEnergy u = ∫ x in Ioo (0 : ℝ) 1, vuFun u x ^ 2 := by
  rw [bendingEnergy_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [vuFun_def, div_pow]
  congr 1
  rw [← Real.rpow_natCast ((1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) 2,
    ← Real.rpow_mul (one_add_sq_pos' _).le]
  norm_num

/-- Evenness `v_u(1 - x) = v_u(x)` a.e. on `(0, 1)` for symmetric `u ∈ W^{2,2}(0, 1)`. -/
theorem IsSymmetricGraph.vuFun_comp_one_sub_ae {u : W22Unit} (hsym : IsSymmetricGraph u) :
    (fun x ↦ vuFun u (1 - x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] vuFun u := by
  filter_upwards [hsym.deriv2Lp_comp_one_sub_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [vuFun_def, vuFun_def, hx, hsym.derivFun_one_sub (Ioo_subset_Icc_self hxI), neg_sq]

/-- First variation `Dℬ(u)(φ)` of the elastic bending energy (`AltCaffarelliElastica.tex`,
eq. (3.3)). -/
def bendingDeriv (u φ : W22Unit) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1,
    (2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) -
      5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
        (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ))

/-- Definitional formula for `Papers.arxiv_2610_34447.bendingDeriv`. -/
theorem bendingDeriv_def (u φ : W22Unit) :
    bendingDeriv u φ =
      ∫ x in Ioo (0 : ℝ) 1,
        (2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) -
          5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
            (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)) := by rfl

private lemma abs_mul_div_rpow_le_one (t : ℝ) :
    |t| / (1 + t ^ 2) ^ (7 / 2 : ℝ) ≤ 1 := by
  have h1 : |t| ≤ 1 + t ^ 2 := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht]; nlinarith [sq_nonneg (t + 1)]
    · rw [abs_of_nonneg ht]; nlinarith [sq_nonneg (t - 1)]
  have h2 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ (7 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (1 + t ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg t]) (by norm_num)
  exact (div_le_one (Real.rpow_pos_of_pos (one_add_sq_pos' t) _)).2 (h1.trans h2)

private lemma deriv2Lp_add_ae (u v : W22Unit) :
    (deriv2Lp (u + v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ deriv2Lp u x + deriv2Lp v x := by
  have h : deriv2Lp (u + v) = deriv2Lp u + deriv2Lp v := by
    change deriv2L (u + v) = deriv2L u + deriv2L v
    exact map_add deriv2L u v
  rw [h]
  exact Lp.coeFn_add (deriv2Lp u) (deriv2Lp v)

private lemma deriv2Lp_smul_ae (c : ℝ) (u : W22Unit) :
    (deriv2Lp (c • u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ c * deriv2Lp u x := by
  have h : deriv2Lp (c • u) = c • deriv2Lp u := by
    change deriv2L (c • u) = c • deriv2L u
    exact map_smul deriv2L c u
  rw [h]
  filter_upwards [Lp.coeFn_smul c (deriv2Lp u)] with x hx
  simpa [smul_eq_mul] using hx

private lemma abs_derivFun_le_norm (φ : W22Unit) (x : ℝ) :
    |derivFun φ x| ≤ ‖derivRepL‖ * ‖φ‖ := by
  rw [derivFun_def, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (derivRepL φ) _).trans (derivRepL.le_opNorm φ)

private lemma abs_valFun_le_norm (φ : W22Unit) (x : ℝ) :
    |valFun φ x| ≤ ‖valRepL‖ * ‖φ‖ := by
  rw [valFun_def, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (valRepL φ) _).trans (valRepL.le_opNorm φ)

private lemma integral_abs_deriv2Lp_mul_le (u φ : W22Unit) :
    ∫ x in Ioo (0 : ℝ) 1, |deriv2Lp u x| * |deriv2Lp φ x| ≤ ‖deriv2Lp u‖ * ‖deriv2Lp φ‖ := by
  let a := (memLp_deriv2Lp u).norm.toLp (fun x ↦ ‖deriv2Lp u x‖)
  let b := (memLp_deriv2Lp φ).norm.toLp (fun x ↦ ‖deriv2Lp φ x‖)
  have h1' : ∫ x in Ioo (0 : ℝ) 1, |deriv2Lp u x| * |deriv2Lp φ x| = ⟪a, b⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_deriv2Lp u).norm.coeFn_toLp,
      (memLp_deriv2Lp φ).norm.coeFn_toLp] with x hxu hxv
    change |deriv2Lp u x| * |deriv2Lp φ x| = ⟪a x, b x⟫_ℝ
    rw [hxu, hxv, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  have hn1 : ‖a‖ = ‖deriv2Lp u‖ := by
    dsimp only [a]
    rw [Lp.norm_toLp _ (memLp_deriv2Lp u).norm, Lp.norm_def, eLpNorm_norm]
    exact (memLp_deriv2Lp u).aestronglyMeasurable
  have hn2 : ‖b‖ = ‖deriv2Lp φ‖ := by
    dsimp only [b]
    rw [Lp.norm_toLp _ (memLp_deriv2Lp φ).norm, Lp.norm_def, eLpNorm_norm]
    exact (memLp_deriv2Lp φ).aestronglyMeasurable
  rw [h1', ← hn1, ← hn2]
  exact real_inner_le_norm a b

private lemma integral_deriv2Lp_sq_eq_norm_sq (φ : W22Unit) :
    ∫ x in Ioo (0 : ℝ) 1, deriv2Lp φ x ^ 2 = ‖deriv2Lp φ‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (deriv2Lp φ)
  rw [L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change deriv2Lp φ x ^ 2 = ⟪deriv2Lp φ x, deriv2Lp φ x⟫_ℝ
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]

private lemma integrable_bendingDeriv_term1 (u φ : W22Unit) :
    Integrable (fun x ↦ 2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hprod : Integrable (fun x ↦ deriv2Lp u x * deriv2Lp φ x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_deriv2Lp u).integrable_mul (memLp_deriv2Lp φ)
  refine (hprod.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hcont : Continuous (fun x ↦ ((1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ))⁻¹) :=
      ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const
        fun _ ↦ Or.inr (by norm_num)).inv₀ fun x ↦
          (Real.rpow_pos_of_pos (one_add_sq_pos' _) _).ne'
    have hm := (((memLp_deriv2Lp u).aestronglyMeasurable.const_mul 2).mul
      (memLp_deriv2Lp φ).aestronglyMeasurable).mul hcont.aestronglyMeasurable
    exact hm.congr (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' _) _),
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ 2 * |deriv2Lp u x| * |deriv2Lp φ x| := by positivity
    have hle := div_le_self hnn
      (one_le_one_add_sq_rpow (derivFun u x) (by norm_num : (0 : ℝ) ≤ 5 / 2))
    linarith

private lemma integrable_bendingDeriv_term2 (u φ : W22Unit) :
    Integrable (fun x ↦ 5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
      (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hM : ∀ x, |derivFun φ x| ≤ ‖derivRepL‖ * ‖φ‖ := abs_derivFun_le_norm φ
  refine ((integrable_deriv2Lp_sq u).const_mul (5 * (‖derivRepL‖ * ‖φ‖))).mono' ?_
    (Eventually.of_forall fun x ↦ ?_)
  · have hcont : Continuous (fun x ↦ derivFun u x * derivFun φ x *
        ((1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ))⁻¹) :=
      ((continuous_derivFun u).mul (continuous_derivFun φ)).mul
        (((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const
          fun _ ↦ Or.inr (by norm_num)).inv₀ fun x ↦
            (Real.rpow_pos_of_pos (one_add_sq_pos' _) _).ne')
    have hm := (((memLp_deriv2Lp u).aestronglyMeasurable.pow 2).const_mul 5).mul
      hcont.aestronglyMeasurable
    exact hm.congr (Eventually.of_forall fun x ↦ by
      change (5 * (deriv2Lp u x ^ 2)) * (derivFun u x * derivFun φ x *
        ((1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ))⁻¹) = _
      rw [div_eq_mul_inv]
      ring)
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' _) _),
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
      abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_mul_div_rpow_le_one (derivFun u x)
    have h2 : |derivFun φ x| ≤ ‖derivRepL‖ * ‖φ‖ := hM x
    calc
      5 * deriv2Lp u x ^ 2 * |derivFun u x| * |derivFun φ x| /
          (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)
        = 5 * deriv2Lp u x ^ 2 * |derivFun φ x| *
            (|derivFun u x| / (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)) := by ring
      _ ≤ 5 * deriv2Lp u x ^ 2 * |derivFun φ x| * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 5 * |derivFun φ x| * deriv2Lp u x ^ 2 := by ring
      _ ≤ 5 * (‖derivRepL‖ * ‖φ‖) * deriv2Lp u x ^ 2 := by
            gcongr

private lemma integrable_bendingDeriv_integrand (u φ : W22Unit) :
    Integrable (fun x ↦
      2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) -
      5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
        (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (integrable_bendingDeriv_term1 u φ).sub (integrable_bendingDeriv_term2 u φ)

private lemma norm_bendingDeriv_le (u φ : W22Unit) :
    ‖bendingDeriv u φ‖ ≤
      (2 * ‖deriv2Lp u‖ * ‖deriv2L‖ +
        5 * (∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2) * ‖derivRepL‖) * ‖φ‖ := by
  rw [bendingDeriv_def, integral_sub (integrable_bendingDeriv_term1 u φ)
    (integrable_bendingDeriv_term2 u φ)]
  have h1 : ‖∫ x in Ioo (0 : ℝ) 1,
      2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)‖ ≤
      2 * ‖deriv2Lp u‖ * ‖deriv2L‖ * ‖φ‖ := by
    have hcs := integral_abs_deriv2Lp_mul_le u φ
    have hle1 : ‖∫ x in Ioo (0 : ℝ) 1,
        2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)‖ ≤
        ∫ x in Ioo (0 : ℝ) 1, 2 * (|deriv2Lp u x| * |deriv2Lp φ x|) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (integrable_bendingDeriv_term1 u φ).norm
        (((memLp_deriv2Lp u).integrable_mul (memLp_deriv2Lp φ)).norm.const_mul 2 |>.congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs]))
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' _) _),
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hden := one_le_one_add_sq_rpow (derivFun u x) (by norm_num : (0 : ℝ) ≤ 5 / 2)
      calc
        2 * |deriv2Lp u x| * |deriv2Lp φ x| / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)
          ≤ 2 * |deriv2Lp u x| * |deriv2Lp φ x| := div_le_self (by positivity) hden
        _ = 2 * (|deriv2Lp u x| * |deriv2Lp φ x|) := by ring
    calc
      ‖∫ x in Ioo (0 : ℝ) 1,
          2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)‖
        ≤ 2 * ∫ x in Ioo (0 : ℝ) 1, |deriv2Lp u x| * |deriv2Lp φ x| := by
            rwa [MeasureTheory.integral_const_mul] at hle1
      _ ≤ 2 * (‖deriv2Lp u‖ * ‖deriv2Lp φ‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (‖deriv2Lp u‖ * (‖deriv2L‖ * ‖φ‖)) := by
            gcongr
            exact deriv2L.le_opNorm φ
      _ = 2 * ‖deriv2Lp u‖ * ‖deriv2L‖ * ‖φ‖ := by ring
  have h2 : ‖∫ x in Ioo (0 : ℝ) 1,
      5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
        (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)‖ ≤
      5 * (∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2) * ‖derivRepL‖ * ‖φ‖ := by
    have hle2 : ‖∫ x in Ioo (0 : ℝ) 1,
        5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
          (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)‖ ≤
        ∫ x in Ioo (0 : ℝ) 1, 5 * (‖derivRepL‖ * ‖φ‖) * deriv2Lp u x ^ 2 := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (integrable_bendingDeriv_term2 u φ).norm
        ((integrable_deriv2Lp_sq u).const_mul (5 * (‖derivRepL‖ * ‖φ‖)))
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' _) _),
        abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
        abs_of_nonneg (sq_nonneg _)]
      calc
        5 * deriv2Lp u x ^ 2 * |derivFun u x| * |derivFun φ x| /
            (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)
          = 5 * deriv2Lp u x ^ 2 * |derivFun φ x| *
              (|derivFun u x| / (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)) := by ring
        _ ≤ 5 * deriv2Lp u x ^ 2 * |derivFun φ x| * 1 :=
              mul_le_mul_of_nonneg_left (abs_mul_div_rpow_le_one _) (by positivity)
        _ = 5 * |derivFun φ x| * deriv2Lp u x ^ 2 := by ring
        _ ≤ 5 * (‖derivRepL‖ * ‖φ‖) * deriv2Lp u x ^ 2 := by
              gcongr
              exact abs_derivFun_le_norm φ x
    rw [MeasureTheory.integral_const_mul] at hle2
    linarith
  calc
    ‖(∫ x in Ioo (0 : ℝ) 1,
        2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)) -
      ∫ x in Ioo (0 : ℝ) 1,
        5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
          (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)‖
      ≤ ‖∫ x in Ioo (0 : ℝ) 1,
          2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)‖ +
        ‖∫ x in Ioo (0 : ℝ) 1,
          5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
            (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖deriv2Lp u‖ * ‖deriv2L‖ * ‖φ‖ +
          5 * (∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2) * ‖derivRepL‖ * ‖φ‖ := add_le_add h1 h2
    _ = (2 * ‖deriv2Lp u‖ * ‖deriv2L‖ +
          5 * (∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2) * ‖derivRepL‖) * ‖φ‖ := by ring

/-- The Fréchet derivative `Dℬ(u) : W^{2,2}(0, 1) →L[ℝ] ℝ` as a continuous linear functional. -/
def bendingDerivL (u : W22Unit) : W22Unit →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := bendingDeriv u
      map_add' := fun φ ψ ↦ by
        rw [bendingDeriv_def, bendingDeriv_def, bendingDeriv_def,
          ← integral_add (integrable_bendingDeriv_integrand u φ)
            (integrable_bendingDeriv_integrand u ψ)]
        refine integral_congr_ae ?_
        filter_upwards [deriv2Lp_add_ae φ ψ] with x hx
        rw [hx, derivFun_add]
        ring
      map_smul' := fun c φ ↦ by
        rw [bendingDeriv_def, bendingDeriv_def, RingHom.id_apply, smul_eq_mul,
          ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [deriv2Lp_smul_ae c φ] with x hx
        rw [hx, derivFun_smul]
        ring }
    (2 * ‖deriv2Lp u‖ * ‖deriv2L‖ +
      5 * (∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2) * ‖derivRepL‖)
    (norm_bendingDeriv_le u)

/-- Evaluation of `bendingDerivL` equals `bendingDeriv`. -/
theorem bendingDerivL_apply (u φ : W22Unit) : bendingDerivL u φ = bendingDeriv u φ := by rfl

private lemma rpow_neg_five_halves_taylor (p q : ℝ) :
    |(1 + (p + q) ^ 2) ^ (-(5 / 2 : ℝ)) - (1 + p ^ 2) ^ (-(5 / 2 : ℝ)) +
      5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ)| ≤ 15 * q ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(5 / 2 : ℝ))
  let g' : ℝ → ℝ := fun t ↦ -5 * t * (1 + t ^ 2) ^ (-(7 / 2 : ℝ))
  let g'' : ℝ → ℝ := fun t ↦ (35 * t ^ 2 - 5 * (1 + t ^ 2)) * (1 + t ^ 2) ^ (-(9 / 2 : ℝ))
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have h2 := h1.rpow_const (p := -(5 / 2 : ℝ)) (Or.inl (one_add_sq_pos' t).ne')
    refine h2.congr_deriv ?_
    have hexp : -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) := by norm_num
    rw [hexp]; dsimp only [g']; ring
  have hg'_deriv : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have h2 := h1.rpow_const (p := -(7 / 2 : ℝ)) (Or.inl (one_add_sq_pos' t).ne')
    have h3 := ((hasDerivAt_id t).const_mul (-5)).mul h2
    refine h3.congr_deriv ?_
    have hexp : -(7 / 2 : ℝ) - 1 = -(9 / 2 : ℝ) := by norm_num
    rw [hexp]
    have hsplit : (1 + t ^ 2) ^ (-(7 / 2 : ℝ)) = (1 + t ^ 2) * (1 + t ^ 2) ^ (-(9 / 2 : ℝ)) := by
      conv_lhs => rw [show -(7 / 2 : ℝ) = 1 + (-(9 / 2 : ℝ)) by norm_num]
      rw [Real.rpow_add (one_add_sq_pos' t), Real.rpow_one]
    dsimp only [id, g'']
    rw [hsplit]
    ring
  have hg''_bound : ∀ t, |g'' t| ≤ 30 := fun t ↦ by
    dsimp only [g'']
    have hpos : 0 < 1 + t ^ 2 := one_add_sq_pos' t
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have hnum : |35 * t ^ 2 - 5 * (1 + t ^ 2)| ≤ 30 * (1 + t ^ 2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg t]
    have hcombine : (1 + t ^ 2) * (1 + t ^ 2) ^ (-(9 / 2 : ℝ)) =
        (1 + t ^ 2) ^ (-(7 / 2 : ℝ)) := by
      conv_rhs => rw [show -(7 / 2 : ℝ) = 1 + (-(9 / 2 : ℝ)) by norm_num]
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hrpow : (1 + t ^ 2) * (1 + t ^ 2) ^ (-(9 / 2 : ℝ)) ≤ 1 := by
      rw [hcombine, Real.rpow_neg hpos.le]
      exact inv_le_one_of_one_le₀ (one_le_one_add_sq_rpow t (by norm_num))
    calc
      |35 * t ^ 2 - 5 * (1 + t ^ 2)| * (1 + t ^ 2) ^ (-(9 / 2 : ℝ))
        ≤ 30 * (1 + t ^ 2) * (1 + t ^ 2) ^ (-(9 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hpos.le _)
      _ = 30 * ((1 + t ^ 2) * (1 + t ^ 2) ^ (-(9 / 2 : ℝ))) := by ring
      _ ≤ 30 * 1 := mul_le_mul_of_nonneg_left hrpow (by norm_num)
      _ = 30 := mul_one 30
  have hlip : ∀ s, |g' (p + s) - g' p| ≤ 30 * |s| := fun s ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (f := g') (f' := g'') (C := 30)
      (fun t _ ↦ (hg'_deriv t).hasDerivWithinAt) (fun t _ ↦ hg''_bound t) convex_univ
      (mem_univ p) (mem_univ (p + s))
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have hcont_rem : Continuous (fun s : ℝ ↦ g' (p + s) - g' p) := by
    have hg'_cont : Continuous g' := (continuous_const.mul continuous_id).mul
      ((continuous_const.add (continuous_id.pow 2)).rpow_const fun _ ↦
        Or.inl (one_add_sq_pos' _).ne')
    exact (hg'_cont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hftc : g (p + q) - g p - g' p * q = ∫ s in (0 : ℝ)..q, (g' (p + s) - g' p) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ g (p + s) - g' p * s) (f' := fun s ↦ g' (p + s) - g' p) (a := 0) (b := q)
      (fun s _ ↦ ((hg_deriv (p + s)).comp s ((hasDerivAt_id s).const_add p) |>.congr_deriv
        (by ring)).sub (by simpa using (hasDerivAt_id s).const_mul (g' p)))
      (hcont_rem.intervalIntegrable 0 q)
    simp only [add_zero, mul_zero, sub_zero] at h1
    linarith
  have heq : (1 + (p + q) ^ 2) ^ (-(5 / 2 : ℝ)) - (1 + p ^ 2) ^ (-(5 / 2 : ℝ)) +
      5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ) = g (p + q) - g p - g' p * q := by
    dsimp only [g, g']
    have hr7 : (1 + p ^ 2) ^ (-(7 / 2 : ℝ)) = ((1 + p ^ 2) ^ (7 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (one_add_sq_pos' p).le (7 / 2 : ℝ)
    rw [hr7, div_eq_mul_inv]
    ring
  rw [heq, hftc]
  have hint_abs : |∫ s in (0 : ℝ)..q, (g' (p + s) - g' p)| ≤ ∫ s in (0 : ℝ)..|q|, 30 * s := by
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq]
      refine (intervalIntegral.abs_integral_le_integral_abs hq).trans ?_
      refine intervalIntegral.integral_mono_on hq (hcont_rem.abs.intervalIntegrable 0 q)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 q) fun s hs ↦ ?_
      simpa [abs_of_nonneg hs.1] using hlip s
    · rw [abs_of_nonpos hq, intervalIntegral.integral_symm, abs_neg]
      have hq' : 0 ≤ -q := neg_nonneg.2 hq
      have hneg_int : ∫ s in q..0, (g' (p + s) - g' p) =
          ∫ s in (0 : ℝ)..(-q), (g' (p + (-s)) - g' p) := by
        have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -q)
          (f := fun s ↦ g' (p + s) - g' p)
        simp only [neg_zero, neg_neg] at hc
        exact hc.symm
      rw [hneg_int]
      refine (intervalIntegral.abs_integral_le_integral_abs hq').trans ?_
      refine intervalIntegral.integral_mono_on hq'
        ((hcont_rem.comp continuous_neg).abs.intervalIntegrable 0 (-q))
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (-q)) fun s hs ↦ ?_
      simpa [abs_neg, abs_of_nonneg hs.1] using hlip (-s)
  have hval : ∫ s in (0 : ℝ)..|q|, (30 : ℝ) * s = 15 * q ^ 2 := by
    have hlin := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ 15 * s ^ 2) (f' := fun s : ℝ ↦ 30 * s) (a := 0) (b := |q|)
      (fun s _ ↦ by
        have hd := (hasDerivAt_pow 2 s).const_mul (15 : ℝ)
        refine hd.congr_deriv ?_; ring)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 |q|)
    simpa [sq_abs] using hlin
  linarith

private lemma rpow_neg_five_halves_lip (p q : ℝ) :
    |(1 + (p + q) ^ 2) ^ (-(5 / 2 : ℝ)) - (1 + p ^ 2) ^ (-(5 / 2 : ℝ))| ≤ 5 * |q| := by
  let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(5 / 2 : ℝ))
  let g' : ℝ → ℝ := fun t ↦ -5 * t * (1 + t ^ 2) ^ (-(7 / 2 : ℝ))
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have h2 := h1.rpow_const (p := -(5 / 2 : ℝ)) (Or.inl (one_add_sq_pos' t).ne')
    refine h2.congr_deriv ?_
    have hexp : -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) := by norm_num
    rw [hexp]; dsimp only [g']; ring
  have hg'_bound : ∀ t, |g' t| ≤ 5 := fun t ↦ by
    dsimp only [g']
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
      abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' t) _),
      Real.rpow_neg (one_add_sq_pos' t).le, mul_assoc, ← div_eq_mul_inv]
    linarith [abs_mul_div_rpow_le_one t]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := g) (f' := g') (C := 5)
    (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) (fun t _ ↦ hg'_bound t) convex_univ
    (mem_univ p) (mem_univ (p + q))
  simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt

/-- **Fréchet differentiability of `ℬ : W^{2,2}(0, 1) → ℝ`** (`AltCaffarelliElastica.tex`,
Lemma 3.1, ). -/
theorem hasFDerivAt_bendingEnergy (u : W22Unit) :
    HasFDerivAt bendingEnergy (bendingDerivL u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let A : ℝ := ∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2
  let C : ℝ := 15 * A * ‖derivRepL‖ ^ 2 +
    10 * ‖deriv2Lp u‖ * ‖deriv2L‖ * ‖derivRepL‖ + ‖deriv2L‖ ^ 2
  have hC_nn : 0 ≤ C := by
    have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  have hquad : ∀ φ : W22Unit,
      ‖bendingEnergy (u + φ) - bendingEnergy u - bendingDerivL u φ‖ ≤ C * ‖φ‖ ^ 2 := by
    intro φ
    have hsub1 : bendingEnergy (u + φ) - bendingEnergy u =
        ∫ x in Ioo (0 : ℝ) 1,
          (deriv2Lp (u + φ) x ^ 2 / (1 + derivFun (u + φ) x ^ 2) ^ (5 / 2 : ℝ) -
            deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)) := by
      rw [bendingEnergy_def, bendingEnergy_def,
        ← integral_sub (integrableOn_bendingEnergy_integrand (u + φ))
          (integrableOn_bendingEnergy_integrand u)]
    have hsub1_int : Integrable (fun x ↦
        deriv2Lp (u + φ) x ^ 2 / (1 + derivFun (u + φ) x ^ 2) ^ (5 / 2 : ℝ) -
          deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (integrableOn_bendingEnergy_integrand (u + φ)).sub (integrableOn_bendingEnergy_integrand u)
    rw [bendingDerivL_apply, hsub1, bendingDeriv_def,
      ← integral_sub hsub1_int (integrable_bendingDeriv_integrand u φ)]
    let R : ℝ → ℝ := fun x ↦
      deriv2Lp u x ^ 2 * (15 * (‖derivRepL‖ * ‖φ‖) ^ 2) +
      2 * |deriv2Lp u x| * |deriv2Lp φ x| * (5 * (‖derivRepL‖ * ‖φ‖)) +
      deriv2Lp φ x ^ 2
    have h2_int : Integrable (fun x ↦ 2 * |deriv2Lp u x| * |deriv2Lp φ x| *
        (5 * (‖derivRepL‖ * ‖φ‖))) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hprod : Integrable (fun x ↦ 2 * |deriv2Lp u x| * |deriv2Lp φ x|)
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (((memLp_deriv2Lp u).integrable_mul (memLp_deriv2Lp φ)).norm.const_mul 2).congr
          (Eventually.of_forall fun x ↦ by
            change 2 * ‖deriv2Lp u x * deriv2Lp φ x‖ = 2 * |deriv2Lp u x| * |deriv2Lp φ x|
            rw [Real.norm_eq_abs, abs_mul]
            ring)
      exact hprod.mul_const (5 * (‖derivRepL‖ * ‖φ‖))
    have hR_int : Integrable R (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (((integrable_deriv2Lp_sq u).mul_const (15 * (‖derivRepL‖ * ‖φ‖) ^ 2)).add h2_int).add
        (integrable_deriv2Lp_sq φ)
    have hpt : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖deriv2Lp (u + φ) x ^ 2 / (1 + derivFun (u + φ) x ^ 2) ^ (5 / 2 : ℝ) -
          deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) -
          (2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) -
            5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
              (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ))‖ ≤ R x := by
      filter_upwards [deriv2Lp_add_ae u φ] with x hx
      rw [hx, derivFun_add, Real.norm_eq_abs]
      set a := deriv2Lp u x
      set b := deriv2Lp φ x
      set p := derivFun u x
      set q := derivFun φ x
      set w₁ := (1 + (p + q) ^ 2) ^ (-(5 / 2 : ℝ))
      set w₀ := (1 + p ^ 2) ^ (-(5 / 2 : ℝ))
      have hdiv1 : (a + b) ^ 2 / (1 + (p + q) ^ 2) ^ (5 / 2 : ℝ) = (a + b) ^ 2 * w₁ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (one_add_sq_pos' _).le]
      have hdiv0 : a ^ 2 / (1 + p ^ 2) ^ (5 / 2 : ℝ) = a ^ 2 * w₀ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (one_add_sq_pos' _).le]
      have hdiv2 : 2 * a * b / (1 + p ^ 2) ^ (5 / 2 : ℝ) = 2 * a * b * w₀ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (one_add_sq_pos' _).le]
      rw [hdiv1, hdiv0, hdiv2]
      have hsplit : (a + b) ^ 2 * w₁ - a ^ 2 * w₀ -
          (2 * a * b * w₀ - 5 * a ^ 2 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ)) =
          a ^ 2 * (w₁ - w₀ + 5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ)) +
          2 * a * b * (w₁ - w₀) + b ^ 2 * w₁ := by ring
      rw [hsplit]
      have ht1 : |a ^ 2 * (w₁ - w₀ + 5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ))| ≤
          a ^ 2 * (15 * (‖derivRepL‖ * ‖φ‖) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
        refine mul_le_mul_of_nonneg_left ((rpow_neg_five_halves_taylor p q).trans ?_)
          (sq_nonneg a)
        have hq := abs_derivFun_le_norm φ x
        have hsq : q ^ 2 ≤ (‖derivRepL‖ * ‖φ‖) ^ 2 := by
          rw [← sq_abs q]
          exact pow_le_pow_left₀ (abs_nonneg q) hq 2
        linarith
      have ht2 : |2 * a * b * (w₁ - w₀)| ≤ 2 * |a| * |b| * (5 * (‖derivRepL‖ * ‖φ‖)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        refine mul_le_mul_of_nonneg_left ((rpow_neg_five_halves_lip p q).trans ?_) (by positivity)
        have hq := abs_derivFun_le_norm φ x
        linarith
      have ht3 : |b ^ 2 * w₁| ≤ b ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg b),
          abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' _) _)]
        have hw1 : w₁ ≤ 1 := by
          dsimp only [w₁]
          rw [Real.rpow_neg (one_add_sq_pos' _).le]
          exact inv_le_one_of_one_le₀ (one_le_one_add_sq_rpow _ (by norm_num))
        nlinarith [sq_nonneg b]
      have htri := abs_add_le
        (a ^ 2 * (w₁ - w₀ + 5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ)))
        (2 * a * b * (w₁ - w₀))
      calc
        |a ^ 2 * (w₁ - w₀ + 5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ)) +
            2 * a * b * (w₁ - w₀) + b ^ 2 * w₁|
          ≤ |a ^ 2 * (w₁ - w₀ + 5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ)) +
              2 * a * b * (w₁ - w₀)| + |b ^ 2 * w₁| := abs_add_le _ _
        _ ≤ |a ^ 2 * (w₁ - w₀ + 5 * p * q / (1 + p ^ 2) ^ (7 / 2 : ℝ))| +
              |2 * a * b * (w₁ - w₀)| + |b ^ 2 * w₁| := by linarith [htri]
        _ ≤ R x := by dsimp only [R]; linarith
    have hint_R : ∫ x in Ioo (0 : ℝ) 1, R x ≤ C * ‖φ‖ ^ 2 := by
      have h1 := (integrable_deriv2Lp_sq u).mul_const (15 * (‖derivRepL‖ * ‖φ‖) ^ 2)
      have h3 := integrable_deriv2Lp_sq φ
      have hsplitR : ∫ x in Ioo (0 : ℝ) 1, R x =
          (∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2) * (15 * (‖derivRepL‖ * ‖φ‖) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, 2 * |deriv2Lp u x| * |deriv2Lp φ x|) *
            (5 * (‖derivRepL‖ * ‖φ‖)) +
          ∫ x in Ioo (0 : ℝ) 1, deriv2Lp φ x ^ 2 := by
        have h12 : Integrable (fun x ↦ deriv2Lp u x ^ 2 * (15 * (‖derivRepL‖ * ‖φ‖) ^ 2) +
            2 * |deriv2Lp u x| * |deriv2Lp φ x| * (5 * (‖derivRepL‖ * ‖φ‖)))
            (volume.restrict (Ioo (0 : ℝ) 1)) := h1.add h2_int
        have hR1 : ∫ x in Ioo (0 : ℝ) 1, R x =
            (∫ x in Ioo (0 : ℝ) 1, (deriv2Lp u x ^ 2 * (15 * (‖derivRepL‖ * ‖φ‖) ^ 2) +
              2 * |deriv2Lp u x| * |deriv2Lp φ x| * (5 * (‖derivRepL‖ * ‖φ‖)))) +
            ∫ x in Ioo (0 : ℝ) 1, deriv2Lp φ x ^ 2 :=
          integral_add h12 h3
        rw [hR1, integral_add h1 h2_int, MeasureTheory.integral_mul_const,
          MeasureTheory.integral_mul_const]
      rw [hsplitR]
      have hcs : ∫ x in Ioo (0 : ℝ) 1, 2 * |deriv2Lp u x| * |deriv2Lp φ x| ≤
          2 * ‖deriv2Lp u‖ * ‖deriv2Lp φ‖ := by
        have hrew : (fun x ↦ 2 * |deriv2Lp u x| * |deriv2Lp φ x|) =
            fun x ↦ 2 * (|deriv2Lp u x| * |deriv2Lp φ x|) := funext fun _ ↦ by ring
        rw [hrew, MeasureTheory.integral_const_mul]
        linarith [integral_abs_deriv2Lp_mul_le u φ]
      have hnorm_d2 : ‖deriv2Lp φ‖ ≤ ‖deriv2L‖ * ‖φ‖ := deriv2L.le_opNorm φ
      have hsq_d2 : ∫ x in Ioo (0 : ℝ) 1, deriv2Lp φ x ^ 2 ≤ (‖deriv2L‖ * ‖φ‖) ^ 2 := by
        rw [integral_deriv2Lp_sq_eq_norm_sq φ]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_d2 2
      have hterm2 : (∫ x in Ioo (0 : ℝ) 1, 2 * |deriv2Lp u x| * |deriv2Lp φ x|) *
          (5 * (‖derivRepL‖ * ‖φ‖)) ≤
          10 * ‖deriv2Lp u‖ * ‖deriv2L‖ * ‖derivRepL‖ * ‖φ‖ ^ 2 := by
        calc
          (∫ x in Ioo (0 : ℝ) 1, 2 * |deriv2Lp u x| * |deriv2Lp φ x|) *
              (5 * (‖derivRepL‖ * ‖φ‖))
            ≤ (2 * ‖deriv2Lp u‖ * ‖deriv2Lp φ‖) * (5 * (‖derivRepL‖ * ‖φ‖)) :=
                mul_le_mul_of_nonneg_right hcs (by positivity)
          _ ≤ (2 * ‖deriv2Lp u‖ * (‖deriv2L‖ * ‖φ‖)) * (5 * (‖derivRepL‖ * ‖φ‖)) := by gcongr
          _ = 10 * ‖deriv2Lp u‖ * ‖deriv2L‖ * ‖derivRepL‖ * ‖φ‖ ^ 2 := by ring
      dsimp only [A, C] at *
      nlinarith
    exact ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hsub1_int.sub (integrable_bendingDeriv_integrand u φ)).norm
        hR_int hpt)).trans hint_R
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : W22Unit) (show 0 < ε / (C + 1) by positivity)]
    with φ hφ
  rw [Metric.mem_ball, dist_zero_right] at hφ
  calc
    ‖bendingEnergy (u + φ) - bendingEnergy u - bendingDerivL u φ‖
      ≤ C * ‖φ‖ ^ 2 := hquad φ
    _ = (C * ‖φ‖) * ‖φ‖ := by ring
    _ ≤ (C * (ε / (C + 1))) * ‖φ‖ := by
          gcongr
    _ ≤ ε * ‖φ‖ := by
          have h1 : C * (ε / (C + 1)) ≤ ε := by
            have h2 : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
            rw [h2]
            exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg φ)

/-- Directional derivative of `t ↦ ℬ(u + t • φ)` at `t = 0` equals `Dℬ(u)(φ)`. -/
theorem hasDerivAt_bendingEnergy_add_smul (u φ : W22Unit) :
    HasDerivAt (fun t : ℝ ↦ bendingEnergy (u + t • φ)) (bendingDeriv u φ) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ u + t • φ) φ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const φ).const_add u
  exact (hasFDerivAt_bendingEnergy u).comp_hasDerivAt_of_eq 0 h1 (by simp)

/-- Compact form of `Dℬ(u)(φ)` in terms of `v_u` (`AltCaffarelliElastica.tex`, Lemma 3.1,
). -/
theorem bendingDeriv_eq_two_mul_integral_vuFun (u φ : W22Unit) :
    bendingDeriv u φ = 2 * ∫ x in Ioo (0 : ℝ) 1,
      vuFun u x * (deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
        (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
          (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) := by
  rw [bendingDeriv_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  have hpos : 0 < 1 + derivFun u x ^ 2 := one_add_sq_pos' _
  have hr52 : (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) =
      (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  have hr72 : (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) * (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ) =
      (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  rw [vuFun_def, mul_sub, mul_sub]
  congr 1
  · rw [div_mul_div_comm, hr52]; ring
  · rw [div_mul_div_comm, hr72]; ring

/-- Weak derivative identity for `x ↦ φ'(x) / (1 + u'(x)^2)^(5/4)` (`AltCaffarelliElastica.tex`,
Lemma 3.1, ). -/
theorem hasWeakLineDerivOn_derivFun_div_weight (u φ : W22Unit) :
    TauCeti.HasWeakLineDerivOn volume omega01
      (fun x ↦ derivFun φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))
      (fun x ↦ deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
        (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
          (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) 1 := by
  have hF_diff : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(5 / 4 : ℝ)))
      (-(5 / 2 : ℝ) * s * (1 + s ^ 2) ^ (-(9 / 4 : ℝ))) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    have h2 := h1.rpow_const (p := -(5 / 4 : ℝ)) (Or.inl (one_add_sq_pos' s).ne')
    refine h2.congr_deriv ?_
    rw [show -(5 / 4 : ℝ) - 1 = -(9 / 4 : ℝ) by norm_num]
    ring
  have hF_contDiff : ContDiff ℝ 1 (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(5 / 4 : ℝ))) :=
    (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ (one_add_sq_pos' s).ne'
  have hF_deriv_bnd : ∀ s : ℝ, ‖deriv (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(5 / 4 : ℝ))) s‖₊ ≤ 3 := by
    intro s
    rw [(hF_diff s).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2),
      abs_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos' s) _),
      Real.rpow_neg (one_add_sq_pos' s).le]
    have h1 : |s| ≤ 1 + s ^ 2 := by
      rcases le_total s 0 with hs | hs
      · rw [abs_of_nonpos hs]; nlinarith [sq_nonneg (s + 1)]
      · rw [abs_of_nonneg hs]; nlinarith [sq_nonneg (s - 1)]
    have h2 : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ (9 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (1 + s ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg s]) (by norm_num)
    have h3 : |s| * ((1 + s ^ 2) ^ (9 / 4 : ℝ))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.rpow_pos_of_pos (one_add_sq_pos' s) _)).2 (h1.trans h2)
    have h4 : (5 / 2 : ℝ) * |s| * ((1 + s ^ 2) ^ (9 / 4 : ℝ))⁻¹ ≤ 5 / 2 := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by norm_num) h3
    norm_cast at *
    linarith
  have hw_comp := TauCeti.W1p.hasWeakFDerivOn_comp (p := 2) (by norm_num) hF_contDiff
    hF_deriv_bnd (TauCeti.Wkp.derivW1pL 0 1 2 u)
  have hw_line : TauCeti.HasWeakLineDerivOn volume omega01
      (fun x ↦ (1 + derivFun u x ^ 2) ^ (-(5 / 4 : ℝ)))
      (fun x ↦ -(5 / 2 : ℝ) * derivFun u x * deriv2Lp u x *
        (1 + derivFun u x ^ 2) ^ (-(9 / 4 : ℝ))) 1 := by
    have h1 := (TauCeti.hasWeakFDerivOn_iff.1 hw_comp) 1
    have hv_ae : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 1 2 u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] derivFun u := by
      rw [TauCeti.Wkp.value_derivW1pL]
      exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one u
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hv_ae] with x hx; rw [hx]
    · filter_upwards [hv_ae, gradient_derivW1pL_ae_eq_deriv2Lp u] with x hx hg
      rw [hx, hg, (hF_diff (derivFun u x)).deriv]
      simp [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
      ring
  have hφ_line : TauCeti.HasWeakLineDerivOn volume omega01 (derivFun φ) (deriv2Lp φ) 1 := by
    have h1 := TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder φ
    refine (h1.congr_ae ?_).congr_ae_deriv (deriv2Lp_ae_eq_iteratedGradient φ).symm
    exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one φ
  have hw_int : IntegrableOn (fun x ↦ -(5 / 2 : ℝ) * derivFun u x * deriv2Lp u x *
      (1 + derivFun u x ^ 2) ^ (-(9 / 4 : ℝ))) (Ioo (0 : ℝ) 1) volume := by
    refine ((integrable_deriv2Lp u).norm.const_mul 3).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hc : Continuous (fun x ↦ -(5 / 2 : ℝ) * derivFun u x *
          (1 + derivFun u x ^ 2) ^ (-(9 / 4 : ℝ))) :=
        (continuous_const.mul (continuous_derivFun u)).mul
          ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
            Or.inl (one_add_sq_pos' _).ne')
      exact (hc.aestronglyMeasurable.mul (memLp_deriv2Lp u).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    · have hb := hF_deriv_bnd (derivFun u x)
      rw [(hF_diff (derivFun u x)).deriv, ← NNReal.coe_le_coe, coe_nnNorm] at hb
      have heq : -(5 / 2 : ℝ) * derivFun u x * deriv2Lp u x *
          (1 + derivFun u x ^ 2) ^ (-(9 / 4 : ℝ)) =
          (-(5 / 2 : ℝ) * derivFun u x * (1 + derivFun u x ^ 2) ^ (-(9 / 4 : ℝ))) *
            deriv2Lp u x := by ring
      rw [heq, norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hb) (norm_nonneg _)
  let f₁ : ℝ → ℝ := derivFun φ
  let f₁' : ℝ → ℝ := deriv2Lp φ
  let f₂ : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (-(5 / 4 : ℝ))
  let f₂' : ℝ → ℝ := fun x ↦ -(5 / 2 : ℝ) * derivFun u x * deriv2Lp u x *
    (1 + derivFun u x ^ 2) ^ (-(9 / 4 : ℝ))
  have hf₂_cont : Continuous f₂ :=
    (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
      Or.inl (one_add_sq_pos' _).ne'
  have hf₁_ac : AbsolutelyContinuousOnInterval f₁ 0 1 :=
    hφ_line.absolutelyContinuousOnInterval (integrable_deriv2Lp φ)
      (continuous_derivFun φ).continuousOn EventuallyEq.rfl zero_le_one
  have hf₂_ac : AbsolutelyContinuousOnInterval f₂ 0 1 :=
    hw_line.absolutelyContinuousOnInterval hw_int hf₂_cont.continuousOn EventuallyEq.rfl zero_le_one
  have hf₁_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt f₁ (f₁' t) t :=
    hφ_line.ae_hasDerivAt (continuous_derivFun φ).continuousOn EventuallyEq.rfl zero_le_one
  have hf₂_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt f₂ (f₂' t) t :=
    hw_line.ae_hasDerivAt hf₂_cont.continuousOn EventuallyEq.rfl zero_le_one
  have hf₁f₂'_int : IntegrableOn (fun x ↦ f₁' x * f₂ x + f₁ x * f₂' x) (Ioo (0 : ℝ) 1) volume := by
    have hA : IntegrableOn (fun x ↦ f₁' x * f₂ x) (Ioo (0 : ℝ) 1) volume := by
      refine (integrable_deriv2Lp φ).norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (memLp_deriv2Lp φ).aestronglyMeasurable.mul hf₂_cont.aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hpos_f2 : 0 < f₂ x := Real.rpow_pos_of_pos (one_add_sq_pos' _) _
        rw [abs_of_pos hpos_f2]
        have hle : f₂ x ≤ 1 := by
          dsimp only [f₂]
          rw [Real.rpow_neg (one_add_sq_pos' _).le]
          exact inv_le_one_of_one_le₀ (one_le_one_add_sq_rpow _ (by norm_num))
        exact mul_le_of_le_one_right (abs_nonneg _) hle
    have hB : IntegrableOn (fun x ↦ f₁ x * f₂' x) (Ioo (0 : ℝ) 1) volume := by
      refine (hw_int.norm.const_mul (‖derivRepL‖ * ‖φ‖)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (continuous_derivFun φ).aestronglyMeasurable.mul hw_int.aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_derivFun_le_norm φ x) (norm_nonneg _)
    exact hA.add hB
  have hprod_ftc : ∀ x ∈ Icc (0 : ℝ) 1,
      f₁ x * f₂ x - f₁ 0 * f₂ 0 = ∫ t in (0 : ℝ)..x, (f₁' t * f₂ t + f₁ t * f₂' t) := by
    intro x hx
    have hsub : uIoc (0 : ℝ) x ⊆ uIoc (0 : ℝ) 1 := by
      rw [uIoc_of_le hx.1, uIoc_of_le zero_le_one]
      exact Ioc_subset_Ioc_right hx.2
    have hsub_cc : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx.2
    have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ f₁ t * f₂ t) 0 x :=
      (hf₁_ac.mul hf₂_ac).mono hsub_cc
    have hprod_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) x →
        HasDerivAt (fun s ↦ f₁ s * f₂ s) (f₁' t * f₂ t + f₁ t * f₂' t) t := by
      filter_upwards [hf₁_ae, hf₂_ae] with t ht1 ht2 htx
      exact (ht1 (hsub htx)).mul (ht2 (hsub htx))
    exact (hprod_ac.integral_eq_sub_of_ae_hasDerivAt hprod_ae).symm
  have hweak_prod := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := omega01) (v := (1 : ℝ))
    (f₁ 0 * f₂ 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf₁f₂'_int)
  refine (hweak_prod.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := hprod_ftc x (Ioo_subset_Icc_self hx)
    change f₁ 0 * f₂ 0 + ∫ t in (0 : ℝ)..x, (f₁' t * f₂ t + f₁ t * f₂' t) =
      derivFun φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
    rw [← h]
    dsimp only [f₁, f₂]
    have hr : (1 + derivFun u x ^ 2) ^ (-(5 / 4 : ℝ)) =
        ((1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))⁻¹ :=
      Real.rpow_neg (one_add_sq_pos' _).le (5 / 4 : ℝ)
    rw [hr, div_eq_mul_inv]
    ring
  · refine Eventually.of_forall fun x ↦ ?_
    change 0 + (f₁' x * f₂ x + f₁ x * f₂' x) =
      deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
        (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
          (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)
    dsimp only [f₁, f₁', f₂, f₂']
    have hr5 : (1 + derivFun u x ^ 2) ^ (-(5 / 4 : ℝ)) =
        ((1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))⁻¹ :=
      Real.rpow_neg (one_add_sq_pos' _).le (5 / 4 : ℝ)
    have hr9 : (1 + derivFun u x ^ 2) ^ (-(9 / 4 : ℝ)) =
        ((1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ))⁻¹ :=
      Real.rpow_neg (one_add_sq_pos' _).le (9 / 4 : ℝ)
    rw [zero_add, hr5, hr9, div_eq_mul_inv, div_eq_mul_inv]
    ring

end Papers.arxiv_2610_34447
