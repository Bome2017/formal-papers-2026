module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.KearnsSaul

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.NhdsWithin

/-!
# Elementary Series and Analytic Inequalities for Two-Point Spread Bounds

This module formalizes the elementary analytic, numerical, and power-series inequalities used
throughout `arXiv:2609.02398v1`:

1. **Sub-Gamma log-gamma strict gap (`intro.tex:81`)**:
   `-log (1 - u) - u < u ^ 2 / (2 * (1 - |u|))` for `0 < |u| < 1`.
2. **L'Hôpital limit of the Kearns–Saul ratio (`eqn:lhopital`)**:
   `bernoulliLogOdds p / (1 - 2 * p) → 2` and `√(2 * bernoulliLogOdds p / (1 - 2 * p)) → 2`
   as `p → 1 / 2` (`p ≠ 1 / 2`).
3. **Numerical exponential and logarithmic bounds (`lem:numeric`)**:
   `2 / exp 1 + log 2 / 4 < log (5 / 2)` and `exp (1 / 2) - exp 1 / 2 < 2 / 5`.
4. **Kearns–Saul spread factor and tangent/variance bounds (`lem:A`, `lem:B`, `lem:C`, `lem:D`)**:
   `ksSpreadFactor p`, identification with `√((2 * kearnsSaulConst p)⁻¹)`, the Cauchy-product
   series comparison `(1 - p) * ksSpreadFactor p ≤ 1 + log (1 / (2 * p))` (strict for
   `p < 1 / 2`), `(1 - p) * bernoulliLogOdds p ≤ 1 + log (1 / (2 * p))`,
   `p * (1 - p) * ksSpreadFactor p ≤ 1 / 2` (with equality iff `p = 1 / 2`), and
   `p * (1 - p) * |bernoulliLogOdds p| ≤ √2 / 6`.
5. **Endpoint weight power ratio (`lem:w`)**:
   `weightPowRatio p = (1 - p) ^ (1 - 2 * p) * p ^ (2 * p) > 2 / 5` for `p ∈ (0, 1 / 2]`.

## Main declarations

* `neg_log_one_sub_sub_lt`
* `tendsto_bernoulliLogOdds_div_one_sub_two_mul`,
  `tendsto_sqrt_two_mul_bernoulliLogOdds_div`
* `numeric_exp_log_two_lt`, `numeric_exp_half_sub_lt`
* `ksSpreadFactor`, `ksSpreadFactor_def`, `ksSpreadFactor_apply`, `ksSpreadFactor_half`,
  `ksSpreadFactor_of_ne`, `ksSpreadFactor_one_sub`, `ksSpreadFactor_pos`, `ksSpreadFactor_eq`,
  `tendsto_ksSpreadFactor_half`
* `ksSpreadFactor_mul_one_sub_le`, `ksSpreadFactor_mul_one_sub_eq_iff`,
  `sqrt_two_mul_logOdds_mul_one_sub_lt`
* `one_sub_mul_bernoulliLogOdds_le`
* `mul_one_sub_mul_ksSpreadFactor_le`, `mul_one_sub_mul_ksSpreadFactor_eq_iff`,
  `mul_one_sub_mul_ksSpreadFactor_lt`, `mul_one_sub_mul_sqrt_two_mul_logOdds_lt`
* `mul_one_sub_mul_abs_bernoulliLogOdds_le`
* `weightPowRatio`, `weightPowRatio_def`, `weightPowRatio_apply`, `weightPowRatio_pos`,
  `one_sub_mul_exp_neg_two_mul_logOdds_eq_weightPowRatio`, `two_fifths_lt_weightPowRatio`

## Source correspondence

Read against `sections/intro.tex` and
`sections/app_se.tex` (`arXiv:2609.02398v1`):

* `intro.tex:81`: `neg_log_one_sub_sub_lt`.
* `\label{eqn:lhopital}`: `tendsto_bernoulliLogOdds_div_one_sub_two_mul`,
  `tendsto_sqrt_two_mul_bernoulliLogOdds_div`, `tendsto_ksSpreadFactor_half`.
* `\label{lem:numeric}`: `numeric_exp_log_two_lt`, `numeric_exp_half_sub_lt`.
* `\label{lem:A}` (`app_se.tex:1216-1283`): `ksSpreadFactor`, `ksSpreadFactor_mul_one_sub_le`,
  `ksSpreadFactor_mul_one_sub_eq_iff`, `sqrt_two_mul_logOdds_mul_one_sub_lt`.
* `\label{lem:B}`: `one_sub_mul_bernoulliLogOdds_le`.
* `\label{lem:C}` (`app_se.tex:1285-1306`): `mul_one_sub_mul_ksSpreadFactor_le`,
  `mul_one_sub_mul_ksSpreadFactor_eq_iff`, `mul_one_sub_mul_ksSpreadFactor_lt`,
  `mul_one_sub_mul_sqrt_two_mul_logOdds_lt`.
* `\label{lem:D}` (`app_se.tex:1308-1330`): `mul_one_sub_mul_abs_bernoulliLogOdds_le`.
* `\label{lem:w}`: `weightPowRatio`, `two_fifths_lt_weightPowRatio`, `numeric_exp_half_sub_lt`.

## Formalization Notes

None.
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2609_02398

/-! ### 1. Strict log-gamma Taylor gap (`intro.tex:81`) -/

section LogGammaGap

/-- Strict series gap between the centered Gamma CGF term `-log (1 - u) - u` and the quadratic
majorant `u ^ 2 / (2 * (1 - |u|))` for `0 < |u| < 1`. -/
theorem neg_log_one_sub_sub_lt {u : ℝ} (hu0 : 0 < |u|) (hu1 : |u| < 1) :
    -Real.log (1 - u) - u < u ^ 2 / (2 * (1 - |u|)) := by
  have hlog : HasSum (fun n : ℕ ↦ u ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - u)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one hu1
  have htail : HasSum (fun n : ℕ ↦ u ^ (n + 2) / (n + 2 : ℝ)) (-Real.log (1 - u) - u) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ u ^ (n + 1) / (n + 1 : ℝ)) 1).mpr hlog
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h1
    refine h1.congr_fun fun n ↦ ?_; push_cast; ring_nf
  have hgeom : HasSum (fun n : ℕ ↦ |u| ^ n) (1 - |u|)⁻¹ :=
    hasSum_geometric_of_lt_one (abs_nonneg u) hu1
  have hmaj : HasSum (fun n : ℕ ↦ |u| ^ (n + 2) / 2) (u ^ 2 / (2 * (1 - |u|))) := by
    have hmul := hgeom.mul_left (u ^ 2 / 2)
    have hval : u ^ 2 / 2 * (1 - |u|)⁻¹ = u ^ 2 / (2 * (1 - |u|)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hval] at hmul
    refine hmul.congr_fun fun n ↦ ?_; rw [← sq_abs u]; ring
  have hle : ∀ n : ℕ, u ^ (n + 2) / (n + 2 : ℝ) ≤ |u| ^ (n + 2) / 2 := fun n ↦ by
    have hnum : u ^ (n + 2) ≤ |u| ^ (n + 2) := (le_abs_self _).trans_eq (abs_pow u (n + 2))
    have hden : (2 : ℝ) ≤ n + 2 := by linarith
    calc
      u ^ (n + 2) / (n + 2 : ℝ) ≤ |u| ^ (n + 2) / (n + 2 : ℝ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ |u| ^ (n + 2) / 2 :=
        div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg u) _) (by norm_num) hden
  have hstrict : u ^ (1 + 2) / ((1 : ℕ) + 2 : ℝ) < |u| ^ (1 + 2) / 2 := by
    have hnum : u ^ 3 ≤ |u| ^ 3 := (le_abs_self _).trans_eq (abs_pow u 3)
    have hpos : 0 < |u| ^ 3 := pow_pos hu0 3
    calc
      u ^ (1 + 2) / ((1 : ℕ) + 2 : ℝ) = u ^ 3 / 3 := by norm_num
      _ ≤ |u| ^ 3 / 3 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ < |u| ^ 3 / 2 := by linarith
      _ = |u| ^ (1 + 2) / 2 := by norm_num
  rw [← htail.tsum_eq, ← hmaj.tsum_eq]
  exact htail.summable.tsum_lt_tsum hle hstrict hmaj.summable

end LogGammaGap

/-! ### 2. L'Hôpital limit at `p = 1 / 2` (`eqn:lhopital`) -/

section LHopital

private lemma hasDerivAt_bernoulliLogOdds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt bernoulliLogOdds (-1 / (p * (1 - p))) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hev : bernoulliLogOdds =ᶠ[𝓝 p] fun x : ℝ ↦ Real.log (1 - x) - Real.log x := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    rw [bernoulliLogOdds_apply, Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne']
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - p)⁻¹ * (-1)) p := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    exact (Real.hasDerivAt_log h1p.ne').comp p hsub
  have hd2 : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp.1.ne'
  have hsub := hd1.sub hd2
  have hd_eq : (1 - p)⁻¹ * (-1) - p⁻¹ = -1 / (p * (1 - p)) := by
    field_simp [hp.1.ne', h1p.ne']
    ring
  exact (hsub.congr_of_eventuallyEq hev).congr_deriv hd_eq

/-- L'Hôpital limit of `bernoulliLogOdds p / (1 - 2 * p)` as `p → 1 / 2` (`eqn:lhopital`). -/
theorem tendsto_bernoulliLogOdds_div_one_sub_two_mul :
    Tendsto (fun p : ℝ ↦ bernoulliLogOdds p / (1 - 2 * p)) (𝓝[≠] (1 / 2)) (𝓝 2) := by
  have hmem : ∀ᶠ p : ℝ in 𝓝[≠] (1 / 2), p ∈ Set.Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hff' : ∀ᶠ p : ℝ in 𝓝[≠] (1 / 2),
      HasDerivAt bernoulliLogOdds (-1 / (p * (1 - p))) p :=
    hmem.mono fun _ hp ↦ hasDerivAt_bernoulliLogOdds hp
  have hgg' : ∀ᶠ p : ℝ in 𝓝[≠] (1 / 2), HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) p :=
    Eventually.of_forall fun p ↦ by
      simpa using ((hasDerivAt_id p).const_mul 2).const_sub 1
  have hg' : ∀ᶠ _ : ℝ in 𝓝[≠] (1 / 2), (-2 : ℝ) ≠ 0 :=
    Eventually.of_forall fun _ ↦ by norm_num
  have hfa : Tendsto bernoulliLogOdds (𝓝[≠] (1 / 2)) (𝓝 0) := by
    have hcont : ContinuousAt bernoulliLogOdds (1 / 2) :=
      (hasDerivAt_bernoulliLogOdds (by norm_num)).continuousAt
    rw [← bernoulliLogOdds_half]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ ↦ 1 - 2 * x) (𝓝[≠] (1 / 2)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 - 2 * x) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have h0 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
    rw [← h0]
    exact (hcont.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun p : ℝ ↦ (-1 / (p * (1 - p))) / (-2)) (𝓝[≠] (1 / 2)) (𝓝 2) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ (-1 / (p * (1 - p))) / (-2)) (1 / 2) := by
      refine ContinuousAt.div ?_ continuousAt_const (by norm_num)
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
      exact continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
    have h : Tendsto (fun p : ℝ ↦ (-1 / (p * (1 - p))) / (-2)) (𝓝[≠] (1 / 2))
        (𝓝 ((-1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) / (-2))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [show (-1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) / (-2) = 2 by norm_num] at h
  exact HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg' hfa hga hdiv

/-- Square-root L'Hôpital limit `√(2 * bernoulliLogOdds p / (1 - 2 * p)) → 2` as `p → 1 / 2`
(`eqn:lhopital`). -/
theorem tendsto_sqrt_two_mul_bernoulliLogOdds_div :
    Tendsto (fun p : ℝ ↦ √(2 * bernoulliLogOdds p / (1 - 2 * p))) (𝓝[≠] (1 / 2)) (𝓝 2) := by
  have h2 : Tendsto (fun p : ℝ ↦ 2 * bernoulliLogOdds p / (1 - 2 * p)) (𝓝[≠] (1 / 2)) (𝓝 4) := by
    have hmul := tendsto_bernoulliLogOdds_div_one_sub_two_mul.const_mul 2
    rw [show (2 : ℝ) * 2 = 4 by norm_num] at hmul
    exact hmul.congr fun p ↦ mul_div_assoc' 2 (bernoulliLogOdds p) (1 - 2 * p)
  have hsqrt := (Real.continuous_sqrt.tendsto 4).comp h2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
  exact hsqrt

end LHopital

/-! ### 3. Numerical exponential and logarithmic bounds (`lem:numeric`) -/

section Numeric

/-- Numerical bound `2 / exp 1 + log 2 / 4 < log (5 / 2)` (`lem:numeric`). -/
theorem numeric_exp_log_two_lt : 2 / Real.exp 1 + Real.log 2 / 4 < Real.log (5 / 2) := by
  have hexp_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h1 : 2 / Real.exp 1 < 0.7358 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith
  have h2 : Real.log 2 / 4 < 0.1733 := by linarith
  have h09 : (1.09 : ℝ) ≤ Real.exp 0.09 := by
    simpa only [show (0.09 : ℝ) + 1 = 1.09 by norm_num] using Real.add_one_le_exp (0.09 : ℝ)
  have hexp91 : Real.exp 0.91 < 5 / 2 := by
    have hsplit : Real.exp 0.91 = Real.exp 1 / Real.exp 0.09 := by
      rw [← Real.exp_sub]
      norm_num
    rw [hsplit, div_lt_iff₀ (Real.exp_pos 0.09)]
    nlinarith
  have hlog52 : (0.91 : ℝ) < Real.log (5 / 2) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp91
  linarith

/-- Numerical bound `exp (1 / 2) - exp 1 / 2 < 2 / 5` (`lem:numeric`, `lem:w`). -/
theorem numeric_exp_half_sub_lt : Real.exp (1 / 2) - Real.exp 1 / 2 < 2 / 5 := by
  have hexp_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hhalf_lt : Real.exp (1 / 2) < 1.6488 := by
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

end Numeric

/-! ### 4. Kearns–Saul spread factor and `artanh` series infrastructure -/

section SpreadFactor

/-- The Kearns–Saul spread factor `√(2 * β_p / (1 - 2 * p))`, extended continuously to `2` at
`p = 1 / 2` (`eqn:lhopital`, `lem:A`, `lem:C`). -/
noncomputable def ksSpreadFactor (p : ℝ) : ℝ :=
  if p = 1 / 2 then 2 else √(2 * bernoulliLogOdds p / (1 - 2 * p))

/-- Function-level definitional unfolding of `ksSpreadFactor`. -/
theorem ksSpreadFactor_def :
    ksSpreadFactor = fun p ↦ if p = 1 / 2 then 2 else √(2 * bernoulliLogOdds p / (1 - 2 * p)) := by
  rfl

/-- Pointwise evaluation formula for `ksSpreadFactor`. -/
theorem ksSpreadFactor_apply (p : ℝ) :
    ksSpreadFactor p = if p = 1 / 2 then 2 else √(2 * bernoulliLogOdds p / (1 - 2 * p)) := by
  rfl

/-- At `p = 1 / 2`, `ksSpreadFactor (1 / 2) = 2`. -/
@[grind =]
theorem ksSpreadFactor_half : ksSpreadFactor (1 / 2) = 2 := by
  simp [ksSpreadFactor_apply]

/-- Off-midpoint formula for `ksSpreadFactor`. -/
theorem ksSpreadFactor_of_ne {p : ℝ} (hp : p ≠ 1 / 2) :
    ksSpreadFactor p = √(2 * bernoulliLogOdds p / (1 - 2 * p)) := by
  rw [ksSpreadFactor_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hp

/-- Complement symmetry `ksSpreadFactor (1 - p) = ksSpreadFactor p`. -/
theorem ksSpreadFactor_one_sub (p : ℝ) : ksSpreadFactor (1 - p) = ksSpreadFactor p := by
  by_cases hp : p = 1 / 2
  · subst hp
    norm_num
  · have h1p : 1 - p ≠ 1 / 2 := fun h ↦ hp (by linarith)
    rw [ksSpreadFactor_of_ne h1p, ksSpreadFactor_of_ne hp, bernoulliLogOdds_one_sub]
    have hnum : 2 * (-bernoulliLogOdds p) = -(2 * bernoulliLogOdds p) := by ring
    have hden : 1 - 2 * (1 - p) = -(1 - 2 * p) := by ring
    rw [hnum, hden, neg_div_neg_eq]

/-- Strict positivity of `ksSpreadFactor p` for `p ∈ (0, 1)`. -/
theorem ksSpreadFactor_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < ksSpreadFactor p := by
  rcases lt_trichotomy p (1 / 2) with hlt | rfl | hgt
  · rw [ksSpreadFactor_of_ne hlt.ne]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (bernoulliLogOdds_pos ⟨hp.1, hlt⟩))
      (by linarith))
  · rw [ksSpreadFactor_half]
    norm_num
  · rw [← ksSpreadFactor_one_sub, ksSpreadFactor_of_ne (by linarith)]
    exact Real.sqrt_pos.mpr
      (div_pos (mul_pos two_pos (bernoulliLogOdds_pos ⟨sub_pos.mpr hp.2, by linarith⟩))
        (by linarith))

/-- Identification `ksSpreadFactor p = √((2 * kearnsSaulConst p)⁻¹)`. -/
theorem ksSpreadFactor_eq (p : ℝ) :
    ksSpreadFactor p = √((2 * kearnsSaulConst p)⁻¹) := by
  by_cases hp : p = 1 / 2
  · subst hp
    rw [ksSpreadFactor_half, kearnsSaulConst_half, show (2 * (1 / 8 : ℝ))⁻¹ = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [ksSpreadFactor_of_ne hp, kearnsSaulConst_of_ne hp]
    have h2 : 2 * ((1 - 2 * p) / (4 * bernoulliLogOdds p)) =
        (1 - 2 * p) / (2 * bernoulliLogOdds p) := by ring
    rw [h2, inv_div]

/-- Continuity of `ksSpreadFactor` at `p = 1 / 2` (`eqn:lhopital`). -/
theorem tendsto_ksSpreadFactor_half : Tendsto ksSpreadFactor (𝓝 (1 / 2)) (𝓝 2) := by
  rw [← nhdsNE_sup_pure (1 / 2 : ℝ)]
  refine Tendsto.sup ?_ ?_
  · refine tendsto_sqrt_two_mul_bernoulliLogOdds_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 1 / 2)
    exact (ksSpreadFactor_of_ne hp).symm
  · have hpure := tendsto_pure_nhds ksSpreadFactor (1 / 2)
    rwa [ksSpreadFactor_half] at hpure

end SpreadFactor

section SeriesHelpers

private noncomputable def artanhDivSeries (x : ℝ) : ℝ :=
  ∑' j : ℕ, x ^ (2 * j) / (2 * j + 1 : ℝ)

private lemma summable_artanhDivSeries {x : ℝ} (hx : |x| < 1) :
    Summable fun j : ℕ ↦ x ^ (2 * j) / (2 * j + 1 : ℝ) := by
  have hx2 : x ^ 2 < 1 := by
    nlinarith [abs_nonneg x, sq_abs x]
  refine (summable_geometric_of_lt_one (sq_nonneg x) hx2).of_norm_bounded fun j ↦ ?_
  have hden : 0 ≤ 2 * (j : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hden, pow_mul, sq_abs]
  exact div_le_self (pow_nonneg (sq_nonneg x) j) (by linarith)

private lemma hasSum_artanh {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (Real.artanh x) := by
  have hlog := (Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_left (1 / 2 : ℝ)
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [abs_lt] at hx
    exact ⟨hx.1.le, hx.2.le⟩
  have h1px : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have h1mx : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hval : (1 / 2 : ℝ) * (Real.log (1 + x) - Real.log (1 - x)) = Real.artanh x := by
    rw [Real.artanh_eq_half_log hxIcc, Real.log_div h1px.ne' h1mx.ne']
  rw [hval] at hlog
  refine hlog.congr_fun fun k ↦ ?_
  ring

private lemma mul_artanhDivSeries_eq {x : ℝ} (hx : |x| < 1) :
    x * artanhDivSeries x = Real.artanh x := by
  have hsum := (summable_artanhDivSeries hx).hasSum.mul_left x
  have hterm : (fun j : ℕ ↦ x * (x ^ (2 * j) / (2 * j + 1 : ℝ))) =
      fun j : ℕ ↦ x ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
    ext j
    ring
  rw [hterm] at hsum
  exact hsum.unique (hasSum_artanh hx)

private lemma abs_one_sub_two_mul_lt_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    |1 - 2 * p| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hp.1, hp.2]

private lemma bernoulliLogOdds_nonneg_of_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 ≤ bernoulliLogOdds p := by
  rcases hp1.eq_or_lt with rfl | hlt
  · rw [bernoulliLogOdds_half]
  · exact (bernoulliLogOdds_pos ⟨hp0, hlt⟩).le

private lemma bernoulliLogOdds_neg_of_gt {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) :
    bernoulliLogOdds p < 0 := by
  rw [← sub_sub_cancel 1 p, bernoulliLogOdds_one_sub]
  linarith [bernoulliLogOdds_pos ⟨sub_pos.mpr hp1, by linarith⟩]

private lemma abs_bernoulliLogOdds_eq_two_mul_artanh {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    |bernoulliLogOdds p| = 2 * Real.artanh |1 - 2 * p| := by
  set x : ℝ := |1 - 2 * p|
  have hx : x < 1 := abs_one_sub_two_mul_lt_one hp
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg (1 - 2 * p)], hx.le⟩
  rw [Real.artanh_eq_half_log hxIcc]
  rcases le_or_gt p (1 / 2) with hp_le | hp_gt
  · have hx_eq : x = 1 - 2 * p := abs_of_nonneg (by linarith)
    rw [abs_of_nonneg (bernoulliLogOdds_nonneg_of_le hp.1 hp_le), bernoulliLogOdds_apply, hx_eq]
    have harg : (1 + (1 - 2 * p)) / (1 - (1 - 2 * p)) = (1 - p) / p := by
      field_simp [hp.1.ne']; ring
    rw [harg]; ring
  · have hx_eq : x = 2 * p - 1 := by
      rw [show x = |1 - 2 * p| by rfl, abs_of_neg (by linarith)]; ring
    rw [abs_of_neg (bernoulliLogOdds_neg_of_gt hp_gt hp.2), ← bernoulliLogOdds_one_sub p,
      bernoulliLogOdds_apply, hx_eq]
    have harg : (1 + (2 * p - 1)) / (1 - (2 * p - 1)) = (1 - (1 - p)) / (1 - p) := by
      have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
      rw [show 1 - (2 * p - 1) = 2 * (1 - p) by ring]
      field_simp [h1p]; ring
    rw [harg]; ring

private lemma two_mul_bernoulliLogOdds_div_eq_four_mul_artanhDiv {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hne : p ≠ 1 / 2) :
    2 * bernoulliLogOdds p / (1 - 2 * p) = 4 * artanhDivSeries |1 - 2 * p| := by
  set x : ℝ := |1 - 2 * p|
  have hx0 : 0 < x := abs_pos.mpr (fun h ↦ hne (by linarith))
  have hx1 : x < 1 := abs_one_sub_two_mul_lt_one hp
  have hxabs : |x| < 1 := by rwa [abs_of_pos hx0]
  have hart : x * artanhDivSeries x = Real.artanh x := mul_artanhDivSeries_eq hxabs
  have habs := abs_bernoulliLogOdds_eq_two_mul_artanh hp
  rcases lt_or_gt_of_ne hne with hp_lt | hp_gt
  · have hpos : 0 ≤ bernoulliLogOdds p := bernoulliLogOdds_nonneg_of_le hp.1 hp_lt.le
    rw [abs_of_nonneg hpos] at habs
    have hden : 1 - 2 * p = x := (abs_of_pos (by linarith : 0 < 1 - 2 * p)).symm
    rw [habs, ← hart, hden]
    field_simp [hx0.ne']; ring
  · have hneg : bernoulliLogOdds p < 0 := bernoulliLogOdds_neg_of_gt hp_gt hp.2
    rw [abs_of_neg hneg] at habs
    have hden : 1 - 2 * p = -x := by
      rw [show x = |1 - 2 * p| by rfl, abs_of_neg (by linarith)]; ring
    rw [show bernoulliLogOdds p = -(2 * Real.artanh x) by linarith, hden, ← hart]
    field_simp [hx0.ne']; ring

end SeriesHelpers

/-! ### 5. Lemma A: Cauchy-product domination of `ksSpreadFactor` (`lem:A`) -/

section LemmaA

private noncomputable def lhsCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1
  else if n % 2 = 0 then (2 * n : ℝ) / ((n : ℝ) ^ 2 - 1)
  else 2 / (n : ℝ)

private noncomputable def logSeriesCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1 else 1 / (n : ℝ)

private noncomputable def rhsCoeff (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), logSeriesCoeff k * logSeriesCoeff (n - k)

private lemma lhsCoeff_nonneg (n : ℕ) : 0 ≤ lhsCoeff n := by
  rw [lhsCoeff]
  split_ifs with h0 hev
  · norm_num
  · have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    positivity
  · positivity

private lemma lhsCoeff_even_succ (m : ℕ) :
    lhsCoeff (2 * m + 2) = 1 / (2 * m + 3 : ℝ) + 1 / (2 * m + 1 : ℝ) := by
  have h0 : 2 * m + 2 ≠ 0 := by omega
  have hev : (2 * m + 2) % 2 = 0 := by omega
  simp only [lhsCoeff, h0, hev, ↓reduceIte]
  push_cast
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (2 * (m : ℝ) + 3) ≠ 0 := by linarith
  have h2 : (2 * (m : ℝ) + 1) ≠ 0 := by linarith
  rw [show ((2 * (m : ℝ) + 2) ^ 2 - 1) = (2 * m + 3) * (2 * m + 1) by ring]
  field_simp [h1, h2]; ring

private lemma lhsCoeff_odd (j : ℕ) : lhsCoeff (2 * j + 1) = 2 / (2 * j + 1 : ℝ) := by
  have h0 : 2 * j + 1 ≠ 0 := by omega
  have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
  simp only [lhsCoeff, h0, hodd, ↓reduceIte]; push_cast; rfl

private lemma hasSum_lhsCoeff {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ lhsCoeff n * x ^ n) ((1 + x) ^ 2 * artanhDivSeries x) := by
  have hbase : HasSum (fun j : ℕ ↦ x ^ (2 * j) / (2 * j + 1 : ℝ)) (artanhDivSeries x) :=
    (summable_artanhDivSeries hx).hasSum
  have htail : HasSum (fun m : ℕ ↦ x ^ (2 * m + 2) / (2 * m + 3 : ℝ))
      (artanhDivSeries x - 1) := by
    have h1 := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ x ^ (2 * j) / (2 * j + 1 : ℝ)) 1).mpr hbase
    simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.cast_zero, zero_add, div_one] at h1
    refine h1.congr_fun fun m ↦ ?_; push_cast; ring_nf
  have hx2 : HasSum (fun m : ℕ ↦ x ^ (2 * m + 2) / (2 * m + 1 : ℝ))
      (x ^ 2 * artanhDivSeries x) := (hbase.mul_left (x ^ 2)).congr_fun fun m ↦ by ring
  have heven_tail : HasSum (fun m : ℕ ↦ lhsCoeff (2 * (m + 1)) * x ^ (2 * (m + 1)))
      ((1 + x ^ 2) * artanhDivSeries x - 1) := by
    have hadd := htail.add hx2
    rw [show artanhDivSeries x - 1 + x ^ 2 * artanhDivSeries x =
        (1 + x ^ 2) * artanhDivSeries x - 1 by ring] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, lhsCoeff_even_succ]; ring
  have heven : HasSum (fun j : ℕ ↦ lhsCoeff (2 * j) * x ^ (2 * j))
      ((1 + x ^ 2) * artanhDivSeries x) := by
    have hz := HasSum.zero_add (f := fun j : ℕ ↦ lhsCoeff (2 * j) * x ^ (2 * j)) heven_tail
    have h0 : lhsCoeff (2 * 0) * x ^ (2 * 0) = 1 := by rw [lhsCoeff]; norm_num
    rwa [h0, show (1 : ℝ) + ((1 + x ^ 2) * artanhDivSeries x - 1) =
        (1 + x ^ 2) * artanhDivSeries x by ring] at hz
  have hodd : HasSum (fun j : ℕ ↦ lhsCoeff (2 * j + 1) * x ^ (2 * j + 1))
      (2 * x * artanhDivSeries x) :=
    (hbase.mul_left (2 * x)).congr_fun fun j ↦ by rw [lhsCoeff_odd]; ring
  have hfull := HasSum.even_add_odd (f := fun n : ℕ ↦ lhsCoeff n * x ^ n) heven hodd
  rwa [show (1 + x ^ 2) * artanhDivSeries x + 2 * x * artanhDivSeries x =
      (1 + x) ^ 2 * artanhDivSeries x by ring] at hfull

private lemma hasSum_logSeriesCoeff {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ logSeriesCoeff n * x ^ n) (1 - Real.log (1 - x)) := by
  have htail : HasSum (fun n : ℕ ↦ logSeriesCoeff (n + 1) * x ^ (n + 1))
      (-Real.log (1 - x)) := by
    refine (Real.hasSum_pow_div_log_of_abs_lt_one hx).congr_fun fun n ↦ ?_
    have h0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [logSeriesCoeff, h0, ↓reduceIte]; push_cast; ring
  have hz := HasSum.zero_add (f := fun n : ℕ ↦ logSeriesCoeff n * x ^ n) htail
  have h1 : logSeriesCoeff 0 * x ^ 0 = 1 := by simp [logSeriesCoeff]
  rwa [h1, show (1 : ℝ) + -Real.log (1 - x) = 1 - Real.log (1 - x) by ring] at hz

private lemma summable_norm_logSeriesCoeff {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ ‖logSeriesCoeff n * x ^ n‖ := by
  refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [logSeriesCoeff]
  · simp only [logSeriesCoeff, hn, ↓reduceIte]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hn1 (by positivity))
      (by positivity)).trans_eq (one_mul _)

private lemma hasSum_rhsCoeff {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ rhsCoeff n * x ^ n) ((1 - Real.log (1 - x)) ^ 2) := by
  have hlog := hasSum_logSeriesCoeff hx
  have hnorm := summable_norm_logSeriesCoeff hx
  have htsum := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm
  have hs := (summable_norm_sum_mul_range_of_summable_norm hnorm hnorm).of_norm
  have hprod : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      logSeriesCoeff k * x ^ k * (logSeriesCoeff (n - k) * x ^ (n - k)))
      ((1 - Real.log (1 - x)) ^ 2) := by
    rw [sq, ← hlog.tsum_eq, htsum]
    exact hs.hasSum
  refine hprod.congr_fun fun n ↦ ?_
  rw [rhsCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show x ^ n = x ^ k * x ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]; ring

private lemma rhsCoeff_two : rhsCoeff 2 = 2 := by
  simp [rhsCoeff, logSeriesCoeff, Finset.sum_range_succ]; norm_num

private lemma rhsCoeff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    rhsCoeff n = (2 / (n : ℝ)) * (1 + ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / k) := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hsplit : rhsCoeff n = logSeriesCoeff n * logSeriesCoeff 0 +
      logSeriesCoeff 0 * logSeriesCoeff n +
      ∑ k ∈ Finset.Ico 1 n, logSeriesCoeff k * logSeriesCoeff (n - k) := by
    rw [rhsCoeff, Finset.sum_range_succ]
    have hr : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.sub_zero]; ring
  have hend : logSeriesCoeff n * logSeriesCoeff 0 + logSeriesCoeff 0 * logSeriesCoeff n =
      2 / (n : ℝ) := by simp [logSeriesCoeff, hn0]; ring
  have hmid : ∑ k ∈ Finset.Ico 1 n, logSeriesCoeff k * logSeriesCoeff (n - k) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico 1 n, (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk0 : k ≠ 0 := by omega
    have hnk0 : n - k ≠ 0 := by omega
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hnkr : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk0
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk.2.le
    simp only [logSeriesCoeff, hk0, hnk0, ↓reduceIte]
    rw [hsub] at hnkr ⊢; field_simp [hnr, hkr, hnkr]; ring
  have hrefl : ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / k := by
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro b hb; rw [Finset.mem_Ico] at hb
      exact ⟨n - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hsplit, hend, hmid, Finset.sum_add_distrib, hrefl]; ring

private lemma lhsCoeff_le_rhsCoeff (n : ℕ) : lhsCoeff n ≤ rhsCoeff n := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; simp [lhsCoeff, rhsCoeff, logSeriesCoeff]
  · simp [lhsCoeff, rhsCoeff, logSeriesCoeff, Finset.sum_range_succ]; norm_num
  · have h2 : 2 ≤ n := by omega
    rw [rhsCoeff_of_two_le h2]
    have hHnonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / k :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hn0 : n ≠ 0 := by omega
    by_cases hev : n % 2 = 0
    · have h1le : (1 : ℝ) ≤ ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / k := by
        simpa using Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / k)
          (fun _ _ ↦ by positivity) (Finset.mem_Ico.mpr ⟨le_rfl, h2⟩)
      have hrhs : 4 / (n : ℝ) ≤ (2 / (n : ℝ)) * (1 + ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / k) :=
        (show 4 / (n : ℝ) = (2 / (n : ℝ)) * (1 + 1) by ring).trans_le
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      simp only [lhsCoeff, hn0, hev, ↓reduceIte]
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have hlhs : 2 * (n : ℝ) / ((n : ℝ) ^ 2 - 1) ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
      exact hlhs.trans hrhs
    · simp only [lhsCoeff, hn0, hev, ↓reduceIte]
      exact (show 2 / (n : ℝ) = (2 / (n : ℝ)) * (1 + 0) by ring).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma series_ineq_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 + x) ^ 2 * artanhDivSeries x < (1 - Real.log (1 - x)) ^ 2 := by
  have hxabs : |x| < 1 := by rwa [abs_of_pos hx0]
  have hlhs := hasSum_lhsCoeff hxabs
  have hrhs := hasSum_rhsCoeff hxabs
  rw [← hlhs.tsum_eq, ← hrhs.tsum_eq]
  refine hrhs.summable.tsum_lt_tsum_of_nonneg (i := 2)
    (fun n ↦ mul_nonneg (lhsCoeff_nonneg n) (pow_nonneg hx0.le n))
    (fun n ↦ mul_le_mul_of_nonneg_right (lhsCoeff_le_rhsCoeff n) (pow_nonneg hx0.le n)) ?_
  have hlhs2 : lhsCoeff 2 = 4 / 3 := by rw [lhsCoeff]; norm_num
  rw [hlhs2, rhsCoeff_two]
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
  linarith

private lemma ksSpreadFactor_mul_one_sub_lt_of_mem_Ioo {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (1 - p) * ksSpreadFactor p < 1 + Real.log (1 / (2 * p)) := by
  set x : ℝ := 1 - 2 * p
  have hx0 : 0 < x := by dsimp [x]; linarith [hp.2]
  have hx1 : x < 1 := by dsimp [x]; linarith [hp.1]
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hlog : 1 + Real.log (1 / (2 * p)) = 1 - Real.log (1 - x) := by
    have h2p : 2 * p = 1 - x := by dsimp [x]; ring
    rw [h2p, one_div, Real.log_inv]
    ring
  have hratio : 2 * bernoulliLogOdds p / (1 - 2 * p) = 4 * artanhDivSeries x := by
    have h := two_mul_bernoulliLogOdds_div_eq_four_mul_artanhDiv hpIoo hp.2.ne
    rwa [abs_of_pos hx0] at h
  have hArtNonneg : 0 ≤ artanhDivSeries x :=
    tsum_nonneg fun j ↦ div_nonneg (pow_nonneg hx0.le _) (by positivity)
  have hsq : ((1 - p) * ksSpreadFactor p) ^ 2 < (1 + Real.log (1 / (2 * p))) ^ 2 := by
    rw [ksSpreadFactor_of_ne hp.2.ne, hratio, hlog, mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) hArtNonneg)]
    have h1p : (1 - p) ^ 2 * 4 = (1 + x) ^ 2 := by dsimp [x]; ring
    rw [← mul_assoc, h1p]
    exact series_ineq_lt hx0 hx1
  have hpos_lhs : 0 ≤ (1 - p) * ksSpreadFactor p :=
    mul_nonneg (by linarith [hp.2]) (ksSpreadFactor_pos hpIoo).le
  have hpos_rhs : 0 ≤ 1 + Real.log (1 / (2 * p)) := by
    have h1 : 1 ≤ 1 / (2 * p) :=
      (one_le_div (by linarith [hp.1] : 0 < 2 * p)).mpr (by linarith [hp.2])
    linarith [Real.log_nonneg h1]
  exact lt_of_pow_lt_pow_left₀ 2 hpos_rhs hsq

/-- Sharp open-interval form of Lemma A (`lem:A`, `app_se.tex:1216-1283`): for `p ∈ (0, 1 / 2)`,
`(1 - p) * √(2 * bernoulliLogOdds p / (1 - 2 * p)) < 1 + log (1 / (2 * p))`. -/
theorem sqrt_two_mul_logOdds_mul_one_sub_lt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (1 - p) * √(2 * bernoulliLogOdds p / (1 - 2 * p)) < 1 + Real.log (1 / (2 * p)) := by
  simpa only [ksSpreadFactor_of_ne hp.2.ne] using ksSpreadFactor_mul_one_sub_lt_of_mem_Ioo hp

/-- **Lemma A** (`lem:A`): for all `p ∈ (0, 1 / 2]`,
`(1 - p) * ksSpreadFactor p ≤ 1 + log (1 / (2 * p))`. -/
theorem ksSpreadFactor_mul_one_sub_le {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (1 - p) * ksSpreadFactor p ≤ 1 + Real.log (1 / (2 * p)) := by
  rcases hp.2.eq_or_lt with rfl | hlt
  · rw [ksSpreadFactor_half]
    norm_num
  · exact (ksSpreadFactor_mul_one_sub_lt_of_mem_Ioo ⟨hp.1, hlt⟩).le

/-- Equality case in **Lemma A** (`lem:A`): for `p ∈ (0, 1 / 2]`,
`(1 - p) * ksSpreadFactor p = 1 + log (1 / (2 * p)) ↔ p = 1 / 2`. -/
theorem ksSpreadFactor_mul_one_sub_eq_iff {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (1 - p) * ksSpreadFactor p = 1 + Real.log (1 / (2 * p)) ↔ p = 1 / 2 := by
  refine ⟨fun heq ↦ ?_, fun hhalf ↦ ?_⟩
  · by_contra hne
    have hlt := ksSpreadFactor_mul_one_sub_lt_of_mem_Ioo ⟨hp.1, lt_of_le_of_ne hp.2 hne⟩
    linarith
  · subst hhalf
    rw [ksSpreadFactor_half]
    norm_num

end LemmaA

/-! ### 6. Lemmas B, C, and D (`lem:B`, `lem:C`, `lem:D`) -/

section LemmasBCD

/-- **Lemma B** (`lem:B`): for all `p ∈ (0, 1 / 2]`,
`(1 - p) * bernoulliLogOdds p ≤ 1 + log (1 / (2 * p))`. -/
theorem one_sub_mul_bernoulliLogOdds_le {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (1 - p) * bernoulliLogOdds p ≤ 1 + Real.log (1 / (2 * p)) := by
  have hlog_nonneg : 0 ≤ bernoulliLogOdds p := bernoulliLogOdds_nonneg_of_le hp.1 hp.2
  have h1 : (1 - p) * bernoulliLogOdds p ≤ bernoulliLogOdds p :=
    mul_le_of_le_one_left hlog_nonneg (by linarith [hp.1])
  have h2 : bernoulliLogOdds p ≤ Real.log (1 / p) := by
    rw [bernoulliLogOdds_apply]
    exact Real.log_le_log (div_pos (by linarith [hp.2]) hp.1)
      (div_le_div_of_nonneg_right (by linarith [hp.1]) hp.1.le)
  have h3 : Real.log (1 / p) = Real.log (1 / (2 * p)) + Real.log 2 := by
    have hsplit : 1 / p = 1 / (2 * p) * 2 := by field_simp [hp.1.ne']
    rw [hsplit, Real.log_mul (div_pos one_pos (by linarith [hp.1])).ne' (by norm_num)]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-- Strict off-midpoint form of **Lemma C** (`lem:C`, `app_se.tex:1285-1306`): for `p ∈ (0, 1)`
with `p ≠ 1 / 2`, `p * (1 - p) * ksSpreadFactor p < 1 / 2`. -/
theorem mul_one_sub_mul_ksSpreadFactor_lt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hne : p ≠ 1 / 2) : p * (1 - p) * ksSpreadFactor p < 1 / 2 := by
  set x : ℝ := |1 - 2 * p|
  have hx0 : 0 < x := abs_pos.mpr (fun h ↦ hne (by linarith))
  have hx1 : x < 1 := abs_one_sub_two_mul_lt_one hp
  have hxabs : |x| < 1 := by rwa [abs_of_pos hx0]
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hsum_le : artanhDivSeries x ≤ 1 / (1 - x ^ 2) := by
    have hgeom : HasSum (fun j : ℕ ↦ (x ^ 2) ^ j) (1 - x ^ 2)⁻¹ :=
      hasSum_geometric_of_lt_one (sq_nonneg x) hx2
    rw [one_div, ← hgeom.tsum_eq]
    refine (summable_artanhDivSeries hxabs).tsum_le_tsum (fun j ↦ ?_) hgeom.summable
    rw [show x ^ (2 * j) = (x ^ 2) ^ j by rw [pow_mul]]
    exact div_le_self (pow_nonneg (sq_nonneg x) j) (by linarith)
  have hArtNonneg : 0 ≤ artanhDivSeries x :=
    tsum_nonneg fun j ↦ div_nonneg (pow_nonneg hx0.le _) (by positivity)
  have hratio : 2 * bernoulliLogOdds p / (1 - 2 * p) = 4 * artanhDivSeries x :=
    two_mul_bernoulliLogOdds_div_eq_four_mul_artanhDiv hp hne
  have hp1p : p * (1 - p) = (1 - x ^ 2) / 4 := by dsimp [x]; rw [sq_abs]; ring
  have hsq : (p * (1 - p) * ksSpreadFactor p) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [ksSpreadFactor_of_ne hne, hratio, mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) hArtNonneg), hp1p]
    have h1mx2 : 0 < 1 - x ^ 2 := sub_pos.mpr hx2
    calc
      ((1 - x ^ 2) / 4) ^ 2 * (4 * artanhDivSeries x)
          ≤ ((1 - x ^ 2) / 4) ^ 2 * (4 * (1 / (1 - x ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) (sq_nonneg _)
      _ = (1 - x ^ 2) / 4 := by field_simp [h1mx2.ne']
      _ < 1 / 4 := by have hx2pos : 0 < x ^ 2 := sq_pos_of_pos hx0; linarith
      _ = (1 / 2 : ℝ) ^ 2 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- Explicit radical form of **Lemma C** (`lem:C`): for `p ∈ (0, 1)` with `p ≠ 1 / 2`,
`p * (1 - p) * √(2 * bernoulliLogOdds p / (1 - 2 * p)) < 1 / 2`. -/
theorem mul_one_sub_mul_sqrt_two_mul_logOdds_lt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hne : p ≠ 1 / 2) : p * (1 - p) * √(2 * bernoulliLogOdds p / (1 - 2 * p)) < 1 / 2 := by
  simpa only [ksSpreadFactor_of_ne hne] using mul_one_sub_mul_ksSpreadFactor_lt hp hne

/-- **Lemma C** (`lem:C`): for all `p ∈ (0, 1)`, `p * (1 - p) * ksSpreadFactor p ≤ 1 / 2`. -/
theorem mul_one_sub_mul_ksSpreadFactor_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p * (1 - p) * ksSpreadFactor p ≤ 1 / 2 := by
  by_cases hne : p = 1 / 2
  · subst hne; rw [ksSpreadFactor_half]; norm_num
  · exact (mul_one_sub_mul_ksSpreadFactor_lt hp hne).le

/-- Equality case in **Lemma C** (`lem:C`): for `p ∈ (0, 1)`,
`p * (1 - p) * ksSpreadFactor p = 1 / 2 ↔ p = 1 / 2`. -/
theorem mul_one_sub_mul_ksSpreadFactor_eq_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p * (1 - p) * ksSpreadFactor p = 1 / 2 ↔ p = 1 / 2 := by
  refine ⟨fun heq ↦ ?_, fun hhalf ↦ ?_⟩
  · by_contra hne
    linarith [mul_one_sub_mul_ksSpreadFactor_lt hp hne]
  · subst hhalf; rw [ksSpreadFactor_half]; norm_num

private lemma one_sub_sq_mul_artanh_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 - x ^ 2) * Real.artanh x ≤ x - (2 / 3 : ℝ) * x ^ 3 := by
  have hxabs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hart := hasSum_artanh hxabs
  have h1 : HasSum (fun j : ℕ ↦ x ^ (2 * j + 3) / (2 * j + 3 : ℝ)) (Real.artanh x - x) := by
    have h := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) 1).mpr
      hart
    simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h
    refine h.congr_fun fun j ↦ ?_; push_cast; ring_nf
  have h2 : HasSum (fun j : ℕ ↦ x ^ (2 * j + 3) / (2 * j + 1 : ℝ)) (x ^ 2 * Real.artanh x) :=
    (hart.mul_left (x ^ 2)).congr_fun fun j ↦ by ring
  have hdiff : HasSum
      (fun j : ℕ ↦ x ^ (2 * j + 3) / (2 * j + 3 : ℝ) - x ^ (2 * j + 3) / (2 * j + 1 : ℝ))
      ((1 - x ^ 2) * Real.artanh x - x) := by
    have hs := h1.sub h2
    rwa [show Real.artanh x - x - x ^ 2 * Real.artanh x =
        (1 - x ^ 2) * Real.artanh x - x by ring] at hs
  have htail : HasSum
      (fun j : ℕ ↦ x ^ (2 * j + 5) / (2 * j + 5 : ℝ) - x ^ (2 * j + 5) / (2 * j + 3 : ℝ))
      ((1 - x ^ 2) * Real.artanh x - x + (2 / 3 : ℝ) * x ^ 3) := by
    have hs := (hasSum_nat_add_iff'
      (f := fun j : ℕ ↦ x ^ (2 * j + 3) / (2 * j + 3 : ℝ) -
        x ^ (2 * j + 3) / (2 * j + 1 : ℝ)) 1).mpr hdiff
    simp only [Finset.sum_range_one, mul_zero, zero_add, Nat.cast_zero] at hs
    rw [show (1 - x ^ 2) * Real.artanh x - x - (x ^ 3 / 3 - x ^ 3 / 1) =
        (1 - x ^ 2) * Real.artanh x - x + (2 / 3 : ℝ) * x ^ 3 by ring] at hs
    refine hs.congr_fun fun j ↦ ?_; push_cast; ring_nf
  have hnonneg : HasSum
      (fun j : ℕ ↦ x ^ (2 * j + 5) / (2 * j + 3 : ℝ) - x ^ (2 * j + 5) / (2 * j + 5 : ℝ))
      (-((1 - x ^ 2) * Real.artanh x - x + (2 / 3 : ℝ) * x ^ 3)) := by
    simpa only [neg_sub] using htail.neg
  have hpos : 0 ≤ -((1 - x ^ 2) * Real.artanh x - x + (2 / 3 : ℝ) * x ^ 3) :=
    hnonneg.nonneg fun j ↦ sub_nonneg.mpr
      (div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity) (by linarith))
  linarith

/-- **Lemma D** (`lem:D`, `app_se.tex:1308-1330`): for all `p ∈ (0, 1)`,
`p * (1 - p) * |bernoulliLogOdds p| ≤ √2 / 6`. -/
theorem mul_one_sub_mul_abs_bernoulliLogOdds_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p * (1 - p) * |bernoulliLogOdds p| ≤ √2 / 6 := by
  set x : ℝ := |1 - 2 * p|
  have hx0 : 0 ≤ x := abs_nonneg _
  have hx1 : x < 1 := abs_one_sub_two_mul_lt_one hp
  have hp1p : p * (1 - p) = (1 - x ^ 2) / 4 := by dsimp [x]; rw [sq_abs]; ring
  have hlog : |bernoulliLogOdds p| = 2 * Real.artanh x := abs_bernoulliLogOdds_eq_two_mul_artanh hp
  have hcubic : x - (2 / 3 : ℝ) * x ^ 3 ≤ √2 / 3 := by
    have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hid : √2 / 3 - (x - (2 / 3 : ℝ) * x ^ 3) =
        (2 / 3 : ℝ) * (x - 1 / √2) ^ 2 * (x + √2) := by
      have hcube : (√2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ, hsqrt2]
      field_simp [hsqrt_pos.ne']; ring_nf; rw [hsqrt2, hcube]; ring
    have hnonneg : 0 ≤ (2 / 3 : ℝ) * (x - 1 / √2) ^ 2 * (x + √2) := by positivity
    linarith
  have hbound : (1 - x ^ 2) * Real.artanh x ≤ √2 / 3 :=
    (one_sub_sq_mul_artanh_le hx0 hx1).trans hcubic
  rw [hp1p, hlog]
  linarith

end LemmasBCD

/-! ### 7. Endpoint weight power ratio (`lem:w`) -/

section WeightPowRatio

/-- The endpoint branch weight power ratio `w(p) = (1 - p) ^ (1 - 2 * p) * p ^ (2 * p)`
(`lem:w`). -/
noncomputable def weightPowRatio (p : ℝ) : ℝ :=
  (1 - p) ^ (1 - 2 * p) * p ^ (2 * p)

/-- Function-level definitional unfolding of `weightPowRatio`. -/
theorem weightPowRatio_def :
    weightPowRatio = fun p ↦ (1 - p) ^ (1 - 2 * p) * p ^ (2 * p) := by rfl

/-- Pointwise evaluation formula for `weightPowRatio`. -/
theorem weightPowRatio_apply (p : ℝ) :
    weightPowRatio p = (1 - p) ^ (1 - 2 * p) * p ^ (2 * p) := by rfl

/-- Strict positivity of `weightPowRatio p` for `p ∈ (0, 1)`. -/
theorem weightPowRatio_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < weightPowRatio p := by
  rw [weightPowRatio_apply]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _) (Real.rpow_pos_of_pos hp.1 _)

/-- Exponential log-odds representation `(1 - p) * exp (-2 * p * bernoulliLogOdds p) =
weightPowRatio p` for `p ∈ (0, 1)`. -/
theorem one_sub_mul_exp_neg_two_mul_logOdds_eq_weightPowRatio {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - p) * Real.exp (-2 * p * bernoulliLogOdds p) = weightPowRatio p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hexp : Real.exp (-2 * p * bernoulliLogOdds p) = ((1 - p) / p) ^ (-2 * p) := by
    rw [bernoulliLogOdds_apply, show -2 * p * Real.log ((1 - p) / p) =
        Real.log ((1 - p) / p) * (-2 * p) by ring, Real.rpow_def_of_pos (div_pos h1p hp.1)]
  rw [hexp, Real.div_rpow h1p.le hp.1.le, weightPowRatio_apply]
  have h1 : (1 - p) * (1 - p) ^ (-2 * p) = (1 - p) ^ (1 - 2 * p) := by
    nth_rw 1 [← Real.rpow_one (1 - p)]
    rw [← Real.rpow_add h1p, show (1 : ℝ) + -2 * p = 1 - 2 * p by ring]
  have h2 : (p ^ (-2 * p))⁻¹ = p ^ (2 * p) := by
    rw [← Real.rpow_neg hp.1.le, show -(-2 * p) = 2 * p by ring]
  rw [div_eq_mul_inv, ← mul_assoc, h1, h2]

/-- **Lemma W** (`lem:w`): for all `p ∈ (0, 1 / 2]`, `2 / 5 < weightPowRatio p`. -/
theorem two_fifths_lt_weightPowRatio {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (2 : ℝ) / 5 < weightPowRatio p := by
  have h1p : 0 < 1 - p := by linarith [hp.2]
  have hwpos : 0 < weightPowRatio p := weightPowRatio_pos ⟨hp.1, by linarith [hp.2]⟩
  have hlogw : Real.log (weightPowRatio p) =
      2 * p * Real.log p + (1 - 2 * p) * Real.log (1 - p) := by
    rw [weightPowRatio_apply,
      Real.log_mul (Real.rpow_pos_of_pos h1p _).ne' (Real.rpow_pos_of_pos hp.1 _).ne',
      Real.log_rpow h1p, Real.log_rpow hp.1]
    ring
  have hfirst : -(2 / Real.exp 1) ≤ 2 * p * Real.log p := by
    have hinv_pos : 0 < (p * Real.exp 1)⁻¹ := inv_pos.mpr (mul_pos hp.1 (Real.exp_pos 1))
    have hlog_inv := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv, Real.log_mul hp.1.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_inv
    have hneg : -Real.log p ≤ (p * Real.exp 1)⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg hp.1.le
    have hpe : p * (p * Real.exp 1)⁻¹ = 1 / Real.exp 1 := by
      field_simp [hp.1.ne', (Real.exp_pos 1).ne']
    rw [hpe] at hmul
    rw [show 2 * p * Real.log p = -2 * (p * -Real.log p) by ring]
    nlinarith [show 2 * (1 / Real.exp 1) = 2 / Real.exp 1 by ring]
  have hchord : -2 * p * Real.log 2 ≤ Real.log (1 - p) := by
    have hconc := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
      (by linarith [hp.2] : 0 ≤ 1 - 2 * p) (by linarith [hp.1] : 0 ≤ 2 * p) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
    have harg : (1 - 2 * p) * 1 + 2 * p * (1 / 2 : ℝ) = 1 - p := by ring
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [harg, hhalf] at hconc
    linarith
  have hsecond : -(Real.log 2 / 4) ≤ (1 - 2 * p) * Real.log (1 - p) := by
    have hmul := mul_le_mul_of_nonneg_left hchord (by linarith [hp.2] : 0 ≤ 1 - 2 * p)
    have hquad : p * (1 - 2 * p) ≤ 1 / 8 := by nlinarith [sq_nonneg (p - 1 / 4)]
    have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : -((Real.log 2) / 4) ≤ (1 - 2 * p) * (-2 * p * Real.log 2) := by nlinarith
    exact h1.trans hmul
  have hlog_gt : Real.log (2 / 5) < Real.log (weightPowRatio p) := by
    have h25 : Real.log (2 / 5 : ℝ) = -Real.log (5 / 2) := by
      rw [show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith [numeric_exp_log_two_lt]
  exact (Real.log_lt_log_iff (by norm_num) hwpos).mp hlog_gt

end WeightPowRatio

end Papers.arxiv_2609_02398
