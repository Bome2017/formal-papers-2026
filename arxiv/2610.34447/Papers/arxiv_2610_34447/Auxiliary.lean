module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Auxiliary Functions for Graphical Elasticae (`arXiv:2610.34447`, §2.1)

This module formalizes Section 2.1 of Marius Müller, *An Alt-Caffarelli problem for elastic
graphs* (`arXiv:2610.34447`):

* `Papers.arxiv_2610_34447.auxG`: the smooth, odd, strictly increasing diffeomorphism
  `G(z) = ∫ s in 0..z, (1 + s^2)^(-5/4)` mapping `ℝ` onto `(-c₀/2, c₀/2)`.
* `Papers.arxiv_2610_34447.c0`: the critical elastica constant
  `c₀ = ∫ s : ℝ, (1 + s^2)^(-5/4)` (`c₀ > 2`, ).
* `Papers.arxiv_2610_34447.auxGOrderIso`: the order isomorphism `ℝ ≃o Ioo (-c₀ / 2) (c₀ / 2)`
  induced by `G`.
* `Papers.arxiv_2610_34447.auxGInv`: the smooth inverse `G⁻¹ : (-c₀/2, c₀/2) → ℝ` (extended by
  `0` outside `(-c₀/2, c₀/2)`).
* `Papers.arxiv_2610_34447.auxUc`: the auxiliary symmetric graphical elastica profile
  `u_c : ℝ → ℝ` for `c ∈ (0, c₀)`, satisfying `u_c(0) = u_c(1) = 0`,
  `u_c(1 - x) = u_c(x)`, `u_c ≥ 0` on `[0, 1]`, `u_c'(x) = G⁻¹(c/2 - c x)`, and
  `u_c''(x) / (1 + u_c'(x)^2)^(5/4) = -c`.

## Main declarations

* `Papers.arxiv_2610_34447.auxG`, `Papers.arxiv_2610_34447.c0`,
  `Papers.arxiv_2610_34447.two_lt_c0`
* `Papers.arxiv_2610_34447.auxGOrderIso`, `Papers.arxiv_2610_34447.auxGInv`,
  `Papers.arxiv_2610_34447.contDiffOn_auxGInv`,
  `Papers.arxiv_2610_34447.tendsto_auxGInv_half_c0`
* `Papers.arxiv_2610_34447.auxUc`, `Papers.arxiv_2610_34447.deriv_auxUc`,
  `Papers.arxiv_2610_34447.auxUc_elastica_eq`

## Source correspondence

* `AltCaffarelliElastica.tex`, §2.1:
  * : `Papers.arxiv_2610_34447.two_lt_c0`.
  * : `Papers.arxiv_2610_34447.auxUc`, `Papers.arxiv_2610_34447.auxUc_zero`,
    `Papers.arxiv_2610_34447.auxUc_one`, `Papers.arxiv_2610_34447.auxUc_symm`,
    `Papers.arxiv_2610_34447.auxUc_nonneg`, `Papers.arxiv_2610_34447.deriv_auxUc`.
  * : `Papers.arxiv_2610_34447.auxUc_elastica_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2610_34447

/-! ### Integrand `(1 + s^2)^(-5/4)` and `auxG`, `c0` -/

/-- The integrand `s ↦ (1 + s^2)^(-5/4)` defining `G` and `c₀`. -/
private def elasticaIntegrand (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (-(5 / 4 : ℝ))

private lemma one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity

private lemma elasticaIntegrand_pos (s : ℝ) : 0 < elasticaIntegrand s :=
  Real.rpow_pos_of_pos (one_add_sq_pos s) _

private lemma elasticaIntegrand_even (s : ℝ) :
    elasticaIntegrand (-s) = elasticaIntegrand s := by
  simp [elasticaIntegrand]

private lemma contDiff_one_add_sq {n : ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ 1 + s ^ 2) :=
  contDiff_const.add (contDiff_id.pow 2)

private lemma contDiff_elasticaIntegrand {n : ℕ∞} :
    ContDiff ℝ n elasticaIntegrand :=
  contDiff_one_add_sq.rpow_const_of_ne fun s ↦ (one_add_sq_pos s).ne'

private lemma continuous_elasticaIntegrand : Continuous elasticaIntegrand :=
  (contDiff_elasticaIntegrand (n := 0)).continuous

private lemma integrable_elasticaIntegrand : Integrable elasticaIntegrand volume := by
  have hint : Integrable (fun s : ℝ ↦ (1 + ‖s‖ ^ 2) ^ (-(5 / 2 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 5 / 2)
      (by simp; norm_num)
  refine hint.congr (Eventually.of_forall fun s ↦ ?_)
  simp only [elasticaIntegrand, Real.norm_eq_abs, sq_abs]
  norm_num

/-- The auxiliary function `G(z) = ∫ s in 0..z, (1 + s^2)^(-5/4)` (`AltCaffarelliElastica.tex`,
eq. (2.1)). -/
def auxG (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..z, (1 + s ^ 2) ^ (-(5 / 4 : ℝ))

/-- Definitional formula for `Papers.arxiv_2610_34447.auxG`. -/
theorem auxG_def (z : ℝ) :
    auxG z = ∫ s in (0 : ℝ)..z, (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) := rfl

/-- The critical constant `c₀ = ∫ s : ℝ, (1 + s^2)^(-5/4)` (`AltCaffarelliElastica.tex`,
eq. (2.2)). -/
def c0 : ℝ :=
  ∫ s : ℝ, (1 + s ^ 2) ^ (-(5 / 4 : ℝ))

/-- Definitional formula for `Papers.arxiv_2610_34447.c0`. -/
theorem c0_def : c0 = ∫ s : ℝ, (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) := rfl

/-- At `0`, `auxG 0 = 0`. -/
@[simp, grind =]
theorem auxG_zero : auxG 0 = 0 := by
  simp [auxG]

/-- `auxG` has classical derivative `(1 + z^2)^(-5/4)` at every `z : ℝ`. -/
theorem hasDerivAt_auxG (z : ℝ) :
    HasDerivAt auxG ((1 + z ^ 2) ^ (-(5 / 4 : ℝ))) z :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_elasticaIntegrand.intervalIntegrable 0 z)
    (continuous_elasticaIntegrand.stronglyMeasurableAtFilter volume (𝓝 z))
    continuous_elasticaIntegrand.continuousAt

/-- Derivative formula for `auxG`. -/
@[simp, grind =]
theorem deriv_auxG (z : ℝ) :
    deriv auxG z = (1 + z ^ 2) ^ (-(5 / 4 : ℝ)) :=
  (hasDerivAt_auxG z).deriv

/-- `auxG` is smooth (`C^n` for every `n : ℕ∞`) on `ℝ`. -/
theorem contDiff_auxG {n : ℕ∞} : ContDiff ℝ n auxG := by
  have h1 : ContDiff ℝ ∞ auxG := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_auxG z).differentiableAt, ?_⟩
    have hd : deriv auxG = elasticaIntegrand := funext deriv_auxG
    rw [hd]
    exact contDiff_elasticaIntegrand
  exact h1.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `auxG` is continuous on `ℝ`. -/
theorem continuous_auxG : Continuous auxG :=
  (contDiff_auxG (n := 0)).continuous

/-- `auxG` is strictly increasing on `ℝ`. -/
theorem strictMono_auxG : StrictMono auxG :=
  strictMono_of_deriv_pos fun z ↦ by
    rw [deriv_auxG]
    exact elasticaIntegrand_pos z

/-- `auxG` is odd: `auxG (-z) = -auxG z`. -/
@[simp, grind =]
theorem auxG_neg (z : ℝ) : auxG (-z) = -auxG z := by
  change ∫ s in (0 : ℝ)..(-z), elasticaIntegrand s =
    -∫ s in (0 : ℝ)..z, elasticaIntegrand s
  have hcomp : (∫ s in (0 : ℝ)..z, elasticaIntegrand (-s)) =
      ∫ s in (-z)..(-(0 : ℝ)), elasticaIntegrand s :=
    intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := z) (f := elasticaIntegrand)
  simp only [elasticaIntegrand_even, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm (-z) 0, ← hcomp]

/-- `auxG z` is positive iff `0 < z`. -/
@[simp]
theorem auxG_pos_iff {z : ℝ} : 0 < auxG z ↔ 0 < z := by
  simpa only [auxG_zero] using strictMono_auxG.lt_iff_lt (a := 0) (b := z)

/-- `auxG z` is nonnegative iff `0 ≤ z`. -/
@[simp]
theorem auxG_nonneg_iff {z : ℝ} : 0 ≤ auxG z ↔ 0 ≤ z := by
  simpa only [auxG_zero] using strictMono_auxG.le_iff_le (a := 0) (b := z)

/-- Absolute value commutes with `auxG`: `|auxG z| = auxG |z|`. -/
theorem abs_auxG (z : ℝ) : |auxG z| = auxG |z| := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz, abs_of_nonneg (auxG_nonneg_iff.2 hz)]
  · have hgz : auxG z < 0 := by
      have hpos : 0 < auxG (-z) := auxG_pos_iff.2 (neg_pos.2 hz)
      rw [auxG_neg] at hpos
      linarith
    rw [abs_of_neg hz, abs_of_neg hgz, auxG_neg]

/-- Half-line representation `c₀ = 2 * ∫ s in Ioi 0, (1 + s^2)^(-5/4)`. -/
theorem c0_eq_two_mul_integral_Ioi :
    c0 = 2 * ∫ s in Ioi (0 : ℝ), (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) := by
  change ∫ s : ℝ, elasticaIntegrand s = 2 * ∫ s in Ioi (0 : ℝ), elasticaIntegrand s
  have hsplit : ∫ s : ℝ, elasticaIntegrand s =
      (∫ s in Iic (0 : ℝ), elasticaIntegrand s) + ∫ s in Ioi (0 : ℝ), elasticaIntegrand s := by
    have hcompl : (Iic (0 : ℝ))ᶜ = Ioi (0 : ℝ) := compl_Iic
    rw [← hcompl]
    exact (integral_add_compl measurableSet_Iic integrable_elasticaIntegrand).symm
  have hneg : ∫ s in Iic (0 : ℝ), elasticaIntegrand s =
      ∫ s in Ioi (0 : ℝ), elasticaIntegrand s := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) elasticaIntegrand
    simp only [elasticaIntegrand_even, neg_zero] at h1
    exact h1.symm
  linarith

/-- Limit at `+∞`: `auxG z → c₀ / 2` as `z → +∞` (`AltCaffarelliElastica.tex`, eq. (2.2)). -/
theorem tendsto_auxG_atTop : Tendsto auxG atTop (𝓝 (c0 / 2)) := by
  have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    integrable_elasticaIntegrand.integrableOn tendsto_id
  have heq : ∫ x in Ioi (0 : ℝ), elasticaIntegrand x = c0 / 2 := by
    have h := c0_eq_two_mul_integral_Ioi
    change c0 = 2 * ∫ x in Ioi (0 : ℝ), elasticaIntegrand x at h
    linarith
  rw [heq] at ht
  exact ht

/-- Limit at `-∞`: `auxG z → -c₀ / 2` as `z → -∞`. -/
theorem tendsto_auxG_atBot : Tendsto auxG atBot (𝓝 (-c0 / 2)) := by
  have ht : Tendsto (fun z : ℝ ↦ -auxG (-z)) atBot (𝓝 (-(c0 / 2))) :=
    (tendsto_auxG_atTop.comp tendsto_neg_atBot_atTop).neg
  have hfun : (fun z : ℝ ↦ -auxG (-z)) = auxG := funext fun z ↦ by simp
  have hneg : -(c0 / 2) = -c0 / 2 := by ring
  rwa [hfun, hneg] at ht

/-- Strict lower bound `2 < c₀` (, `AltCaffarelliElastica.tex`,
eq. (2.3)): `(1 + s^2)^(-5/4) > (1 + s^2)^(-3/2)` on `(0, ∞)` and
`∫_{0}^{∞} (1 + s^2)^(-3/2) ds = 1`. -/
theorem two_lt_c0 : 2 < c0 := by
  let g : ℝ → ℝ := fun s ↦ s / Real.sqrt (1 + s ^ 2)
  let g' : ℝ → ℝ := fun s ↦ (1 + s ^ 2) ^ (-(3 / 2 : ℝ))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hpos : 0 < 1 + s ^ 2 := one_add_sq_pos s
    have hsq_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 hpos
    have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
        (s / Real.sqrt (1 + s ^ 2)) s := by
      convert hd_inner.sqrt hpos.ne' using 1
      field_simp [hsq_pos.ne']
    have hd_quot := (hasDerivAt_id s).div hd_sqrt hsq_pos.ne'
    refine hd_quot.congr_deriv ?_
    dsimp only [id, g']
    have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
    have hnum : 1 * Real.sqrt (1 + s ^ 2) - s * (s / Real.sqrt (1 + s ^ 2)) =
        1 / Real.sqrt (1 + s ^ 2) := by
      field_simp [hsq_pos.ne']
      linarith [hsq]
    rw [hnum, div_div, ← pow_succ', show (2 : ℕ) + 1 = 3 from rfl]
    have hrpow : Real.sqrt (1 + s ^ 2) ^ 3 = (1 + s ^ 2) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3]
      rw [← Real.rpow_mul hpos.le]
      norm_num
    rw [hrpow, one_div, Real.rpow_neg hpos.le]
  have hg'_int : Integrable g' volume := by
    have hint : Integrable (fun s : ℝ ↦ (1 + ‖s‖ ^ 2) ^ (-(3 : ℝ) / 2)) volume :=
      integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3) (by simp)
    refine hint.congr (Eventually.of_forall fun s ↦ ?_)
    simp only [g', Real.norm_eq_abs, sq_abs]
    norm_num
  have hg_top : Tendsto g atTop (𝓝 (1 : ℝ)) := by
    have hz : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ + (1 : ℝ)) atTop (𝓝 (0 + 1)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add
        tendsto_const_nhds
    rw [zero_add] at hz
    have hsq : Tendsto (fun s : ℝ ↦ Real.sqrt ((s ^ 2)⁻¹ + 1)) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hz
      simpa only [Real.sqrt_one, Function.comp_def] using h1
    have hinv : Tendsto (fun s : ℝ ↦ (Real.sqrt ((s ^ 2)⁻¹ + 1))⁻¹) atTop (𝓝 1) := by
      simpa using hsq.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [g]
    have hrewrite : 1 + s ^ 2 = s ^ 2 * ((s ^ 2)⁻¹ + 1) := by
      field_simp [hs.ne']
    rw [hrewrite, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    field_simp [hs.ne']
  have hint_g' : ∫ s in Ioi (0 : ℝ), g' s = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 1)
      (fun s _ ↦ hg_deriv s) hg'_int.integrableOn hg_top
    have hg0 : g 0 = 0 := by simp [g]
    linarith
  have hstrict : ∫ s in Ioi (0 : ℝ), g' s < ∫ s in Ioi (0 : ℝ), elasticaIntegrand s := by
    have hsub : ∫ s in Ioi (0 : ℝ), (elasticaIntegrand s - g' s) =
        (∫ s in Ioi (0 : ℝ), elasticaIntegrand s) - ∫ s in Ioi (0 : ℝ), g' s :=
      integral_sub integrable_elasticaIntegrand.integrableOn hg'_int.integrableOn
    have hpos_on : ∀ s ∈ Ioi (0 : ℝ), 0 < elasticaIntegrand s - g' s := by
      intro s hs
      have hs_pos : 0 < s := hs
      have h1lt : 1 < 1 + s ^ 2 := by nlinarith
      have hlt : (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) < (1 + s ^ 2) ^ (-(5 / 4 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt h1lt (by norm_num)
      dsimp only [elasticaIntegrand, g']
      linarith
    have hpos_Icc : 0 < ∫ s in (1 : ℝ)..(2 : ℝ), (elasticaIntegrand s - g' s) :=
      intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2)
        (continuous_elasticaIntegrand.sub
          ((contDiff_one_add_sq (n := 0)).rpow_const_of_ne
            (fun s ↦ (one_add_sq_pos s).ne')).continuous).continuousOn
        (fun s hs ↦ (hpos_on s (lt_trans zero_lt_one hs.1)).le)
        ⟨1, ⟨le_rfl, by norm_num⟩, hpos_on 1 zero_lt_one⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hpos_Icc
    have hle : ∫ s in Ioc (1 : ℝ) 2, (elasticaIntegrand s - g' s) ≤
        ∫ s in Ioi (0 : ℝ), (elasticaIntegrand s - g' s) :=
      setIntegral_mono_set (integrable_elasticaIntegrand.integrableOn.sub hg'_int.integrableOn)
        ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun s hs ↦ (hpos_on s hs).le))
        (Eventually.of_forall fun s hs ↦ lt_trans zero_lt_one hs.1)
    linarith
  have hc0 := c0_eq_two_mul_integral_Ioi
  change c0 = 2 * ∫ s in Ioi (0 : ℝ), elasticaIntegrand s at hc0
  linarith

/-- `c₀` is strictly positive. -/
theorem c0_pos : 0 < c0 := by linarith [two_lt_c0]

/-- Pointwise bound `|auxG z| < c₀ / 2` for every `z : ℝ`. -/
theorem abs_auxG_lt_half_c0 (z : ℝ) : |auxG z| < c0 / 2 := by
  rw [abs_auxG]
  have hmono : auxG |z| < auxG (|z| + 1) := strictMono_auxG (lt_add_one |z|)
  have hle : auxG (|z| + 1) ≤ c0 / 2 :=
    ge_of_tendsto tendsto_auxG_atTop
      (eventually_ge_atTop (|z| + 1) |>.mono fun y hy ↦ strictMono_auxG.monotone hy)
  exact hmono.trans_le hle

/-- For every `z : ℝ`, `auxG z ∈ Ioo (-c₀ / 2) (c₀ / 2)`. -/
theorem auxG_mem_Ioo (z : ℝ) : auxG z ∈ Ioo (-c0 / 2) (c0 / 2) := by
  have h := abs_lt.1 (abs_auxG_lt_half_c0 z)
  exact ⟨by linarith [h.1], h.2⟩

/-- The range of `auxG` is precisely `Ioo (-c₀ / 2) (c₀ / 2)`. -/
theorem range_auxG : range auxG = Ioo (-c0 / 2) (c0 / 2) := by
  refine Subset.antisymm (range_subset_iff.2 auxG_mem_Ioo) ?_
  intro y hy
  obtain ⟨a, ha⟩ := (tendsto_order.1 tendsto_auxG_atBot).2 y hy.1 |>.exists
  obtain ⟨b, hb⟩ := (tendsto_order.1 tendsto_auxG_atTop).1 y hy.2 |>.exists
  exact intermediate_value_univ a b continuous_auxG ⟨ha.le, hb.le⟩

/-! ### Smooth inverse `auxGInv` on `(-c₀/2, c₀/2)` -/

/-- The order isomorphism `ℝ ≃o Ioo (-c₀ / 2) (c₀ / 2)` induced by `G`. -/
def auxGOrderIso : ℝ ≃o Ioo (-c0 / 2) (c0 / 2) :=
  StrictMono.orderIsoOfSurjective (fun z ↦ ⟨auxG z, auxG_mem_Ioo z⟩)
    (fun _ _ hxy ↦ strictMono_auxG hxy)
    (fun ⟨y, hy⟩ ↦ by
      obtain ⟨z, rfl⟩ := range_auxG.symm.subset hy
      exact ⟨z, rfl⟩)

/-- Forward evaluation of `auxGOrderIso`. -/
@[simp, grind =]
theorem auxGOrderIso_apply_coe (z : ℝ) : (auxGOrderIso z : ℝ) = auxG z := rfl

/-- The smooth inverse `G⁻¹ : ℝ → ℝ` agreeing with `auxG⁻¹` on `(-c₀/2, c₀/2)` and extended by
`0` outside `(-c₀/2, c₀/2)`. -/
def auxGInv (y : ℝ) : ℝ :=
  if hy : y ∈ Ioo (-c0 / 2) (c0 / 2) then auxGOrderIso.symm ⟨y, hy⟩ else 0

/-- Definitional formula for `Papers.arxiv_2610_34447.auxGInv`. -/
theorem auxGInv_def (y : ℝ) :
    auxGInv y = if hy : y ∈ Ioo (-c0 / 2) (c0 / 2) then auxGOrderIso.symm ⟨y, hy⟩ else 0 := rfl

/-- Left inverse identity `G⁻¹(G(z)) = z` for all `z : ℝ`. -/
@[simp, grind =]
theorem auxGInv_auxG (z : ℝ) : auxGInv (auxG z) = z := by
  have hmem := auxG_mem_Ioo z
  simp only [auxGInv_def, hmem, ↓reduceDIte]
  exact auxGOrderIso.symm_apply_apply z

/-- Right inverse identity `G(G⁻¹(y)) = y` for `y ∈ (-c₀/2, c₀/2)`. -/
theorem auxG_auxGInv {y : ℝ} (hy : y ∈ Ioo (-c0 / 2) (c0 / 2)) :
    auxG (auxGInv y) = y := by
  simp only [auxGInv_def, hy, ↓reduceDIte]
  exact congrArg Subtype.val (auxGOrderIso.apply_symm_apply ⟨y, hy⟩)

/-- At `0`, `G⁻¹(0) = 0`. -/
@[simp, grind =]
theorem auxGInv_zero : auxGInv 0 = 0 := by
  simpa using auxGInv_auxG 0

/-- Oddness of `G⁻¹`: `G⁻¹(-y) = -G⁻¹(y)`. -/
@[simp, grind =]
theorem auxGInv_neg (y : ℝ) : auxGInv (-y) = -auxGInv y := by
  by_cases hy : y ∈ Ioo (-c0 / 2) (c0 / 2)
  · have hny : -y ∈ Ioo (-c0 / 2) (c0 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    apply strictMono_auxG.injective
    rw [auxG_auxGInv hny, auxG_neg, auxG_auxGInv hy]
  · have hny : -y ∉ Ioo (-c0 / 2) (c0 / 2) := fun h ↦
      hy ⟨by linarith [h.2], by linarith [h.1]⟩
    simp only [auxGInv_def, hny, hy, ↓reduceDIte, neg_zero]

/-- Strict monotonicity of `G⁻¹` on `(-c₀/2, c₀/2)`. -/
theorem strictMonoOn_auxGInv : StrictMonoOn auxGInv (Ioo (-c0 / 2) (c0 / 2)) := by
  intro x hx y hy hxy
  simp only [auxGInv_def, hx, hy, ↓reduceDIte]
  exact auxGOrderIso.symm.strictMono hxy

/-- Monotonicity of `G⁻¹` on `(-c₀/2, c₀/2)`. -/
theorem monotoneOn_auxGInv : MonotoneOn auxGInv (Ioo (-c0 / 2) (c0 / 2)) :=
  strictMonoOn_auxGInv.monotoneOn

/-- Positivity of `G⁻¹(y)` for `y ∈ (0, c₀/2)`. -/
theorem auxGInv_pos {y : ℝ} (hy0 : 0 < y) (hyc : y < c0 / 2) : 0 < auxGInv y := by
  have h0mem : (0 : ℝ) ∈ Ioo (-c0 / 2) (c0 / 2) := ⟨by linarith [c0_pos], by linarith [c0_pos]⟩
  have hymem : y ∈ Ioo (-c0 / 2) (c0 / 2) := ⟨by linarith [c0_pos], hyc⟩
  simpa only [auxGInv_zero] using strictMonoOn_auxGInv h0mem hymem hy0

/-- Nonnegativity of `G⁻¹(y)` for `y ∈ [0, c₀/2)`. -/
theorem auxGInv_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hyc : y < c0 / 2) : 0 ≤ auxGInv y := by
  rcases eq_or_lt_of_le hy0 with rfl | hpos
  · simp
  · exact (auxGInv_pos hpos hyc).le

/-- Continuity of `G⁻¹` at every `y ∈ (-c₀/2, c₀/2)`. -/
theorem continuousAt_auxGInv {y : ℝ} (hy : y ∈ Ioo (-c0 / 2) (c0 / 2)) :
    ContinuousAt auxGInv y := by
  have hcont_symm : Continuous auxGOrderIso.toHomeomorph.symm :=
    auxGOrderIso.toHomeomorph.continuous_symm
  have hwithin : ContinuousWithinAt auxGInv (Ioo (-c0 / 2) (c0 / 2)) y := by
    have hsub : ContinuousOn auxGInv (Ioo (-c0 / 2) (c0 / 2)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont_symm.congr fun ⟨t, ht⟩ ↦ ?_
      simp [auxGInv_def, ht]
    exact hsub y hy
  exact hwithin.continuousAt (isOpen_Ioo.mem_nhds hy)

/-- `G⁻¹` is continuous on `(-c₀/2, c₀/2)`. -/
theorem continuousOn_auxGInv : ContinuousOn auxGInv (Ioo (-c0 / 2) (c0 / 2)) :=
  fun _ hy ↦ (continuousAt_auxGInv hy).continuousWithinAt

/-- Classical derivative `(G⁻¹)'(y) = (1 + G⁻¹(y)^2)^(5/4)` for `y ∈ (-c₀/2, c₀/2)`. -/
theorem hasDerivAt_auxGInv {y : ℝ} (hy : y ∈ Ioo (-c0 / 2) (c0 / 2)) :
    HasDerivAt auxGInv ((1 + auxGInv y ^ 2) ^ (5 / 4 : ℝ)) y := by
  have hdG := hasDerivAt_auxG (auxGInv y)
  have hne : (1 + auxGInv y ^ 2) ^ (-(5 / 4 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (one_add_sq_pos (auxGInv y)) _).ne'
  have hfg : ∀ᶠ t in 𝓝 y, auxG (auxGInv t) = t := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact auxG_auxGInv ht
  have hd := HasDerivAt.of_local_left_inverse (continuousAt_auxGInv hy) hdG hne hfg
  refine hd.congr_deriv ?_
  rw [← Real.rpow_neg (one_add_sq_pos (auxGInv y)).le, neg_neg]

/-- Derivative formula for `auxGInv` on `(-c₀/2, c₀/2)`. -/
theorem deriv_auxGInv {y : ℝ} (hy : y ∈ Ioo (-c0 / 2) (c0 / 2)) :
    deriv auxGInv y = (1 + auxGInv y ^ 2) ^ (5 / 4 : ℝ) :=
  (hasDerivAt_auxGInv hy).deriv

/-- `G⁻¹` is `C^n` at every `y ∈ (-c₀/2, c₀/2)` for every `n : ℕ∞`. -/
theorem contDiffAt_auxGInv {n : ℕ∞} {y : ℝ} (hy : y ∈ Ioo (-c0 / 2) (c0 / 2)) :
    ContDiffAt ℝ n auxGInv y := by
  have h1 : ContDiffOn ℝ ∞ auxGInv (Ioo (-c0 / 2) (c0 / 2)) := by
    have hboot : ∀ k : ℕ, ContDiffOn ℝ k auxGInv (Ioo (-c0 / 2) (c0 / 2)) := by
      intro k
      induction k with
      | zero => exact contDiffOn_zero.2 continuousOn_auxGInv
      | succ k ih =>
        rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
          contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun t ht ↦ (hasDerivAt_auxGInv ht).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        have hcomp : ContDiffOn ℝ k (fun t : ℝ ↦ (1 + auxGInv t ^ 2) ^ (5 / 4 : ℝ))
            (Ioo (-c0 / 2) (c0 / 2)) :=
          (contDiffOn_const.add (ih.pow 2)).rpow_const_of_ne fun t _ ↦
            (one_add_sq_pos (auxGInv t)).ne'
        exact hcomp.congr fun t ht ↦ deriv_auxGInv ht
    exact contDiffOn_infty.2 hboot
  exact ((h1.contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top))

/-- `G⁻¹` is `C^n` on `(-c₀/2, c₀/2)` for every `n : ℕ∞`. -/
theorem contDiffOn_auxGInv {n : ℕ∞} : ContDiffOn ℝ n auxGInv (Ioo (-c0 / 2) (c0 / 2)) :=
  fun _ hy ↦ (contDiffAt_auxGInv hy).contDiffWithinAt

/-- Limit `G⁻¹(y) → +∞` as `y → (c₀ / 2)⁻` (`AltCaffarelliElastica.tex`, §2.2). -/
theorem tendsto_auxGInv_half_c0 :
    Tendsto auxGInv (𝓝[<] (c0 / 2)) atTop := by
  rw [tendsto_atTop]
  intro M
  have hmem : auxG M < c0 / 2 := (auxG_mem_Ioo M).2
  have hgt : -c0 / 2 < auxG M := (auxG_mem_Ioo M).1
  filter_upwards [Ioo_mem_nhdsLT hmem] with y hy
  have hy_mem : y ∈ Ioo (-c0 / 2) (c0 / 2) := ⟨lt_trans hgt hy.1, hy.2⟩
  have hle : auxGInv (auxG M) ≤ auxGInv y :=
    monotoneOn_auxGInv (auxG_mem_Ioo M) hy_mem hy.1.le
  rwa [auxGInv_auxG] at hle

/-- Limit `G⁻¹(c / 2) → +∞` as `c → c₀⁻`. -/
theorem tendsto_auxGInv_half_at_c0 :
    Tendsto (fun c : ℝ ↦ auxGInv (c / 2)) (𝓝[<] c0) atTop := by
  refine tendsto_auxGInv_half_c0.comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((continuous_id.div_const 2).tendsto c0).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with c (hc : c < c0)
  change c / 2 < c0 / 2
  linarith

/-! ### Auxiliary profile `auxUc` ( and ) -/

/-- The auxiliary symmetric elastica profile `u_c` (,
`AltCaffarelliElastica.tex`, eq. (2.4)):
`u_c(x) = 2 / (c * (1 + G⁻¹(c/2 - c x)^2)^(1/4)) - 2 / (c * (1 + G⁻¹(c/2)^2)^(1/4))`. -/
def auxUc (c x : ℝ) : ℝ :=
  2 / (c * (1 + auxGInv (c / 2 - c * x) ^ 2) ^ (1 / 4 : ℝ)) -
    2 / (c * (1 + auxGInv (c / 2) ^ 2) ^ (1 / 4 : ℝ))

/-- Definitional formula for `Papers.arxiv_2610_34447.auxUc`. -/
theorem auxUc_def (c x : ℝ) :
    auxUc c x =
      2 / (c * (1 + auxGInv (c / 2 - c * x) ^ 2) ^ (1 / 4 : ℝ)) -
        2 / (c * (1 + auxGInv (c / 2) ^ 2) ^ (1 / 4 : ℝ)) := rfl

/-- Boundary value `u_c(0) = 0`. -/
@[simp, grind =]
theorem auxUc_zero (c : ℝ) : auxUc c 0 = 0 := by
  simp [auxUc]

/-- Boundary value `u_c(1) = 0`. -/
@[simp, grind =]
theorem auxUc_one (c : ℝ) : auxUc c 1 = 0 := by
  rw [auxUc_def]
  have harg : c / 2 - c * 1 = -(c / 2) := by ring
  rw [harg, auxGInv_neg, neg_sq, sub_self]

/-- Symmetry `u_c(1 - x) = u_c(x)`. -/
theorem auxUc_symm (c x : ℝ) : auxUc c (1 - x) = auxUc c x := by
  rw [auxUc_def, auxUc_def]
  have harg : c / 2 - c * (1 - x) = -(c / 2 - c * x) := by ring
  rw [harg, auxGInv_neg, neg_sq]

/-- For `c ∈ (0, c₀)` and `x ∈ [0, 1]`, `c / 2 - c * x ∈ (-c₀ / 2, c₀ / 2)`. -/
theorem half_sub_mul_mem_Ioo {c x : ℝ} (hc0 : 0 < c) (hcc0 : c < c0) (hx : x ∈ Icc (0 : ℝ) 1) :
    c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2) := by
  have h1 : -c / 2 ≤ c / 2 - c * x := by nlinarith [hx.2]
  have h2 : c / 2 - c * x ≤ c / 2 := by nlinarith [hx.1]
  exact ⟨by linarith, by linarith⟩

/-- Whenever `|c / 2 - c * x| < c₀ / 2`, we have `c / 2 - c * x ∈ (-c₀ / 2, c₀ / 2)`. -/
theorem mem_Ioo_of_abs_sub_half_lt {c x : ℝ}
    (hx : |c / 2 - c * x| < c0 / 2) :
    c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2) := by
  rcases abs_lt.1 hx with ⟨h1, h2⟩
  exact ⟨by linarith, h2⟩

/-- Nonnegativity `0 ≤ u_c(x)` for `c ∈ (0, c₀)` and `x ∈ [0, 1]`. -/
theorem auxUc_nonneg {c x : ℝ} (hc0 : 0 < c) (hcc0 : c < c0) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ auxUc c x := by
  rw [auxUc_def, sub_nonneg]
  have habs : |c / 2 - c * x| ≤ c / 2 := abs_le.2 ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
  have hhalf_lt : c / 2 < c0 / 2 := by linarith
  have harg_mem : |c / 2 - c * x| ∈ Ioo (-c0 / 2) (c0 / 2) :=
    ⟨by linarith [abs_nonneg (c / 2 - c * x), c0_pos], habs.trans_lt hhalf_lt⟩
  have hhalf_mem : c / 2 ∈ Ioo (-c0 / 2) (c0 / 2) := ⟨by linarith [c0_pos], hhalf_lt⟩
  have hinv_abs : |auxGInv (c / 2 - c * x)| = auxGInv |c / 2 - c * x| := by
    rcases le_or_gt 0 (c / 2 - c * x) with hnn | hneg
    · have hlt_pos : c / 2 - c * x < c0 / 2 := by
        have h := habs.trans_lt hhalf_lt
        rwa [abs_of_nonneg hnn] at h
      rw [abs_of_nonneg hnn, abs_of_nonneg (auxGInv_nonneg hnn hlt_pos)]
    · have hpos : 0 < -(c / 2 - c * x) := neg_pos.2 hneg
      have hlt : -(c / 2 - c * x) < c0 / 2 := by
        have h := habs.trans_lt hhalf_lt
        rwa [abs_of_neg hneg] at h
      have hinv_neg : auxGInv (c / 2 - c * x) < 0 := by
        have hp := auxGInv_pos hpos hlt
        rw [auxGInv_neg] at hp
        linarith
      rw [abs_of_neg hneg, abs_of_neg hinv_neg, auxGInv_neg]
  have hle_inv : |auxGInv (c / 2 - c * x)| ≤ auxGInv (c / 2) := by
    rw [hinv_abs]
    exact monotoneOn_auxGInv harg_mem hhalf_mem habs
  have hnn_rhs : 0 ≤ auxGInv (c / 2) := auxGInv_nonneg (by positivity) hhalf_lt
  have hsq_le : auxGInv (c / 2 - c * x) ^ 2 ≤ auxGInv (c / 2) ^ 2 := by
    rw [← sq_abs (auxGInv (c / 2 - c * x)), ← sq_abs (auxGInv (c / 2)), abs_of_nonneg hnn_rhs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle_inv 2
  have hrpow_le : (1 + auxGInv (c / 2 - c * x) ^ 2) ^ (1 / 4 : ℝ) ≤
      (1 + auxGInv (c / 2) ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  exact div_le_div_of_nonneg_left zero_le_two
    (mul_pos hc0 (Real.rpow_pos_of_pos (one_add_sq_pos _) _))
    (mul_le_mul_of_nonneg_left hrpow_le hc0.le)

/-- `u_c` is `C^n` at `x` whenever `c ≠ 0` and `c / 2 - c * x ∈ (-c₀ / 2, c₀ / 2)`. -/
theorem contDiffAt_auxUc {n : ℕ∞} {c x : ℝ} (hc : c ≠ 0)
    (hmem : c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2)) :
    ContDiffAt ℝ n (auxUc c) x := by
  have hlin : ContDiffAt ℝ n (fun t : ℝ ↦ c / 2 - c * t) x :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
  have hinv : ContDiffAt ℝ n (fun t : ℝ ↦ auxGInv (c / 2 - c * t)) x := by
    change ContDiffAt ℝ n (auxGInv ∘ fun t : ℝ ↦ c / 2 - c * t) x
    exact (contDiffAt_auxGInv hmem).comp x hlin
  have hrpow : ContDiffAt ℝ n
      (fun t : ℝ ↦ c * (1 + auxGInv (c / 2 - c * t) ^ 2) ^ (1 / 4 : ℝ)) x :=
    contDiffAt_const.mul ((contDiffAt_const.add (hinv.pow 2)).rpow_const_of_ne
      (one_add_sq_pos _).ne')
  have hden_ne : c * (1 + auxGInv (c / 2 - c * x) ^ 2) ^ (1 / 4 : ℝ) ≠ 0 :=
    mul_ne_zero hc (Real.rpow_pos_of_pos (one_add_sq_pos _) _).ne'
  exact (contDiffAt_const.div hrpow hden_ne).sub contDiffAt_const

/-- `u_c` is `C^n` on `[0, 1]` for every `c ∈ (0, c₀)` and `n : ℕ∞`. -/
theorem contDiffOn_auxUc {n : ℕ∞} {c : ℝ} (hc0 : 0 < c) (hcc0 : c < c0) :
    ContDiffOn ℝ n (auxUc c) (Icc 0 1) :=
  fun _ hx ↦ (contDiffAt_auxUc hc0.ne' (half_sub_mul_mem_Ioo hc0 hcc0 hx)).contDiffWithinAt

/-- Classical first derivative `HasDerivAt (auxUc c) (G⁻¹(c / 2 - c * x)) x`
(`AltCaffarelliElastica.tex`, eqs. (2.5)–(2.6)). -/
theorem hasDerivAt_auxUc {c x : ℝ} (hc : c ≠ 0)
    (hmem : c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2)) :
    HasDerivAt (auxUc c) (auxGInv (c / 2 - c * x)) x := by
  set y := c / 2 - c * x
  set z := auxGInv y
  have hpos : 0 < 1 + z ^ 2 := one_add_sq_pos z
  have hd_lin : HasDerivAt (fun t : ℝ ↦ c / 2 - c * t) (-c) x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_sub (c / 2)
  have hd_inv : HasDerivAt (fun t : ℝ ↦ auxGInv (c / 2 - c * t))
      ((1 + z ^ 2) ^ (5 / 4 : ℝ) * (-c)) x := by
    change HasDerivAt (auxGInv ∘ fun t : ℝ ↦ c / 2 - c * t) ((1 + z ^ 2) ^ (5 / 4 : ℝ) * (-c)) x
    exact (hasDerivAt_auxGInv hmem).comp x hd_lin
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 + auxGInv (c / 2 - c * t) ^ 2)
      (2 * z * ((1 + z ^ 2) ^ (5 / 4 : ℝ) * (-c))) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ auxGInv (c / 2 - c * t) ^ 2)
        (2 * z * ((1 + z ^ 2) ^ (5 / 4 : ℝ) * (-c))) x := by
      convert hd_inv.pow 2 using 1
      dsimp only [z, y]
      ring
    simpa using hsq.const_add 1
  have hd_rpow : HasDerivAt
      (fun t : ℝ ↦ (1 + auxGInv (c / 2 - c * t) ^ 2) ^ (-(1 / 4 : ℝ)))
      (-(1 / 4 : ℝ) * (1 + z ^ 2) ^ (-(5 / 4 : ℝ)) *
        (2 * z * ((1 + z ^ 2) ^ (5 / 4 : ℝ) * (-c)))) x := by
    have hr := hd_inner.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hpos.ne')
    refine hr.congr_deriv ?_
    have hexp : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
    rw [hexp]
    dsimp only [z, y]
    ring
  have hrewrite : (fun t : ℝ ↦ (2 / c) * (1 + auxGInv (c / 2 - c * t) ^ 2) ^ (-(1 / 4 : ℝ)) -
      2 / (c * (1 + auxGInv (c / 2) ^ 2) ^ (1 / 4 : ℝ))) = auxUc c := by
    funext t
    rw [auxUc_def, Real.rpow_neg (one_add_sq_pos _).le]
    field_simp [hc]
  rw [← hrewrite]
  have hd_tot := (hd_rpow.const_mul (2 / c)).sub_const
    (2 / (c * (1 + auxGInv (c / 2) ^ 2) ^ (1 / 4 : ℝ)))
  refine hd_tot.congr_deriv ?_
  have hcancel : (1 + z ^ 2) ^ (-(5 / 4 : ℝ)) * (1 + z ^ 2) ^ (5 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hpos]
    norm_num
  calc
    2 / c * (-(1 / 4 : ℝ) * (1 + z ^ 2) ^ (-(5 / 4 : ℝ)) *
        (2 * z * ((1 + z ^ 2) ^ (5 / 4 : ℝ) * -c)))
      = z * ((1 + z ^ 2) ^ (-(5 / 4 : ℝ)) * (1 + z ^ 2) ^ (5 / 4 : ℝ)) * (c / c) := by ring
    _ = z := by rw [hcancel, div_self hc, mul_one, mul_one]

/-- First derivative formula `(auxUc c)'(x) = G⁻¹(c / 2 - c * x)`. -/
theorem deriv_auxUc {c x : ℝ} (hc : c ≠ 0)
    (hmem : c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2)) :
    deriv (auxUc c) x = auxGInv (c / 2 - c * x) :=
  (hasDerivAt_auxUc hc hmem).deriv

/-- Second derivative `HasDerivAt (deriv (auxUc c)) (-c * (1 + G⁻¹(c/2 - c x)^2)^(5/4)) x`. -/
theorem hasDerivAt_deriv_auxUc {c x : ℝ} (hc0 : 0 < c)
    (hmem : c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2)) :
    HasDerivAt (deriv (auxUc c))
      (-c * (1 + auxGInv (c / 2 - c * x) ^ 2) ^ (5 / 4 : ℝ)) x := by
  have hlin_cont : Continuous (fun t : ℝ ↦ c / 2 - c * t) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hev : deriv (auxUc c) =ᶠ[𝓝 x] fun t ↦ auxGInv (c / 2 - c * t) := by
    filter_upwards [(isOpen_Ioo.preimage hlin_cont).mem_nhds hmem] with t ht
    exact deriv_auxUc hc0.ne' ht
  have hd_lin : HasDerivAt (fun t : ℝ ↦ c / 2 - c * t) (-c) x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_sub (c / 2)
  have hd_comp := (hasDerivAt_auxGInv hmem).comp x hd_lin
  refine (hd_comp.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Second derivative formula `u_c''(x) = -c * (1 + u_c'(x)^2)^(5/4)`. -/
theorem deriv2_auxUc {c x : ℝ} (hc0 : 0 < c)
    (hmem : c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2)) :
    deriv (deriv (auxUc c)) x = -c * (1 + deriv (auxUc c) x ^ 2) ^ (5 / 4 : ℝ) := by
  rw [(hasDerivAt_deriv_auxUc hc0 hmem).deriv, deriv_auxUc hc0.ne' hmem]

/-- Graphical elastica identity `u_c''(x) / (1 + u_c'(x)^2)^(5/4) = -c`
(, `AltCaffarelliElastica.tex`, eq. (2.7)). -/
theorem auxUc_elastica_eq {c x : ℝ} (hc0 : 0 < c)
    (hmem : c / 2 - c * x ∈ Ioo (-c0 / 2) (c0 / 2)) :
    deriv (deriv (auxUc c)) x / (1 + deriv (auxUc c) x ^ 2) ^ (5 / 4 : ℝ) = -c := by
  rw [deriv2_auxUc hc0 hmem]
  exact mul_div_cancel_right₀ (-c)
    (Real.rpow_pos_of_pos (one_add_sq_pos _) _).ne'

end Papers.arxiv_2610_34447
