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

public import Papers.arxiv_2609_02398.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Papers.arxiv_2609_02398.Hinge
import Papers.arxiv_2609_02398.LaplaceTransport

/-!
# Rademacher Lower Bound, Two-Point Optimal Scale, and Exact-Window Edge Members

This module formalizes four structural components of `arXiv:2609.02398v1` for the two-parameter
sub-exponential class `SE(σ^2, α)`:

1. **Rademacher lower bound (`eqn:emerge`)**: proof of `cosh x ≤ exp (x^2 / 2)` by series
   comparison via `(2 * m)! ≥ 2^m * m!`, membership of `σ * ε` (`ε` Rademacher) in `SE(σ^2, α)`
   for every `α > 0`, and the lower bound `σ ≤ c` for any Laplace benchmark dominating `σ * ε` in
   convex order (tested at `f x = |x|`).
2. **Laplace member remark**: exact characterization of when `laplaceMeasure 0 b` belongs to
   `SE(σ^2, α)` via monotonicity of `x ↦ -log(1 - x) / x` on `(0, 1)`, namely
   `b ≤ α * √(1 - exp(-σ^2 / (2 * α^2)))`, together with the upper bound `< σ` (and `≤ σ / √2`).
3. **Optimal scale of a fixed two-point law (`lem:single`)**: for `p ∈ (0, 1/2]` and `ν > 0`,
   characterization of `IsConvexOrderLe (twoPointLaw p ν) (laplaceMeasure 0 c)` by
   `(1 - p) * ν / (1 + log (1 / (2 * p))) ≤ c`, showing that the infimum is attained at this value.
4. **Exact-window symmetric edge member (`prop:edge`)**: explicit discrete symmetric probability
   measure `edgeMeasure a` (`a > 0`) on `ℤ` with `edgeMeasure a ∈ SE(1, a)` and infinite
   exponential moment `∫⁻ x, exp (l * x) ∂(edgeMeasure a) = ⊤` for all `|l| > a⁻¹`, forcing
   `a ≤ c` whenever `edgeMeasure a ≤cx laplaceMeasure 0 c` (and for any universal benchmark `W`).

## Main declarations

* `cosh_le_exp_sq_div_two`, `inSubExpClass_rademacher_mul`,
  `inSubExpClass_rademacherMeasure_map_mul`, `sigma_le_of_isConvexOrderLe_rademacher`,
  `sigma_le_of_isAdmissibleSubExp`
* `strictMonoOn_neg_log_one_sub_div`, `inSubExpClass_laplaceMeasure_iff`,
  `mul_sqrt_one_sub_exp_le_sigma_div_sqrt_two`, `mul_sqrt_one_sub_exp_lt_sigma`
* `twoPointLaw_isConvexOrderLe_laplaceMeasure`,
  `le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure`,
  `isConvexOrderLe_twoPointLaw_laplaceMeasure_iff`,
  `isLeast_twoPointLaw_isConvexOrderLe_laplaceMeasure`,
  `sInf_twoPointLaw_isConvexOrderLe_laplaceMeasure`
* `edgeNorm`, `edgeWeight`, `edgeKappa`, `edgeEps`, `edgeMeasure`,
  `isProbabilityMeasure_edgeMeasure`, `edgeMeasure_map_neg`,
  `cosh_sub_one_le_sq_div_two_mul_cosh`, `inSubExpClass_edgeMeasure`,
  `lintegral_exp_mul_edgeMeasure_eq_top`, `not_integrable_exp_mul_edgeMeasure`,
  `lintegral_exp_mul_eq_top_of_forall_inSubExpClass`,
  `not_integrable_exp_mul_of_forall_inSubExpClass`,
  `le_of_isConvexOrderLe_edgeMeasure_laplaceMeasure`, `le_of_isAdmissibleSubExp_one`

## Source correspondence

Read against `sections/app_se.tex` (`arXiv:2609.02398v1`):

* `\label{eqn:emerge}` (`app_se.tex:408-418`): `cosh_le_exp_sq_div_two`,
  `inSubExpClass_rademacher_mul`, `inSubExpClass_rademacherMeasure_map_mul`,
  `sigma_le_of_isConvexOrderLe_rademacher`, `sigma_le_of_isAdmissibleSubExp`.
* Laplace member remark (`app_se.tex:421-429`): `strictMonoOn_neg_log_one_sub_div`,
  `inSubExpClass_laplaceMeasure_iff`, `mul_sqrt_one_sub_exp_le_sigma_div_sqrt_two`,
  `mul_sqrt_one_sub_exp_lt_sigma`.
* `\label{lem:single}` (`app_se.tex:1080-1111`): `twoPointLaw_isConvexOrderLe_laplaceMeasure`,
  `le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure`,
  `isConvexOrderLe_twoPointLaw_laplaceMeasure_iff`,
  `isLeast_twoPointLaw_isConvexOrderLe_laplaceMeasure`,
  `sInf_twoPointLaw_isConvexOrderLe_laplaceMeasure`.
* `\label{prop:edge}` (`app_se.tex:1137-1176`): `edgeMeasure`, `isProbabilityMeasure_edgeMeasure`,
  `edgeMeasure_map_neg`, `cosh_sub_one_le_sq_div_two_mul_cosh`, `inSubExpClass_edgeMeasure`,
  `lintegral_exp_mul_edgeMeasure_eq_top`, `not_integrable_exp_mul_edgeMeasure`,
  `lintegral_exp_mul_eq_top_of_forall_inSubExpClass`,
  `not_integrable_exp_mul_of_forall_inSubExpClass`,
  `le_of_isConvexOrderLe_edgeMeasure_laplaceMeasure`, `le_of_isAdmissibleSubExp_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_02398

/-! ### 1. Rademacher lower bound (`eqn:emerge`) -/

section RademacherLowerBound

private lemma two_pow_mul_factorial_le_two_mul_factorial (m : ℕ) :
    2 ^ m * Nat.factorial m ≤ Nat.factorial (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 2 ^ (m + 1) * Nat.factorial (m + 1)
        = (2 * m + 2) * (2 ^ m * Nat.factorial m) := by
            rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ (2 * m + 2) * ((2 * m + 1) * Nat.factorial (2 * m)) :=
          Nat.mul_le_mul_left _ (ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      _ = Nat.factorial (2 * (m + 1)) := by
          rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ]

/-- Series comparison bound `cosh x ≤ exp (x ^ 2 / 2)` (`app_se.tex:410`), proved from
`(2 * m)! ≥ 2 ^ m * m!` term-by-term. -/
theorem cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hcosh := Real.hasSum_cosh x
  have hexp : HasSum (fun m : ℕ ↦ (x ^ 2 / 2) ^ m / (Nat.factorial m : ℝ))
      (Real.exp (x ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)
  refine hasSum_le (fun m ↦ ?_) hcosh hexp
  have hfac : ((2 ^ m * Nat.factorial m : ℕ) : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) :=
    Nat.cast_le.mpr (two_pow_mul_factorial_le_two_mul_factorial m)
  have hden : (0 : ℝ) < (2 : ℝ) ^ m * (Nat.factorial m : ℝ) := by positivity
  have hdiv : x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤
      x ^ (2 * m) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ)) := by
    refine div_le_div_of_nonneg_left ?_ hden ?_
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m
    · exact_mod_cast hfac
  refine hdiv.trans_eq ?_
  rw [div_pow, pow_mul, div_div]

/-- Scaled Rademacher variables `σ * ε` belong to `SE(σ^2, α)` for every `α > 0`. -/
theorem inSubExpClass_rademacher_mul (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    InSubExpClass (fun x ↦ σ * x) (σ ^ 2) α TauCeti.Probability.rademacherMeasure := by
  rw [inSubExpClass_iff]
  refine ⟨sq_nonneg σ, hα, fun _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _,
    fun l _ ↦ ?_⟩
  rw [mgf_const_mul, show (fun x : ℝ ↦ x) = id by rfl,
    TauCeti.Probability.mgf_id_rademacherMeasure]
  exact (cosh_le_exp_sq_div_two (σ * l)).trans_eq (by congr 1; ring)

/-- Pushforward version of `inSubExpClass_rademacher_mul`: `rademacherMeasure.map (σ * ·)`
belongs to `SE(σ^2, α)` for every `α > 0`. -/
theorem inSubExpClass_rademacherMeasure_map_mul (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    InSubExpClass id (σ ^ 2) α
      (TauCeti.Probability.rademacherMeasure.map (fun x ↦ σ * x)) := by
  have hm : AEMeasurable (fun x : ℝ ↦ σ * x) TauCeti.Probability.rademacherMeasure :=
    (measurable_const.mul measurable_id).aemeasurable
  exact (InSubExpClass.id_map_iff hm).mpr (inSubExpClass_rademacher_mul σ hα)

/-- Convex-order lower bound from the Rademacher member (`eqn:emerge`):
if `0 < σ`, `0 < c`, and `rademacherMeasure.map (σ * ·) ≤cx laplaceMeasure 0 c`, then `σ ≤ c`. -/
theorem sigma_le_of_isConvexOrderLe_rademacher {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (h : IsConvexOrderLe (TauCeti.Probability.rademacherMeasure.map (fun x ↦ σ * x))
      (TauCeti.Probability.laplaceMeasure 0 c)) : σ ≤ c := by
  have hm : Measurable (fun x : ℝ ↦ σ * x) := measurable_const.mul measurable_id
  have hconv : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := by
    simpa only [zero_sub, abs_neg] using convexOn_abs_sub_left (0 : ℝ)
  have hμ_int : Integrable (abs : ℝ → ℝ)
      (TauCeti.Probability.rademacherMeasure.map (fun x ↦ σ * x)) :=
    (integrable_map_measure continuous_abs.aestronglyMeasurable hm.aemeasurable).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hν_int : Integrable (abs : ℝ → ℝ) (TauCeti.Probability.laplaceMeasure 0 c) := by
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := c) 0 1
  have hle := h.integral_le hconv hμ_int hν_int
  have h_rad : ∫ x : ℝ, |x| ∂(TauCeti.Probability.rademacherMeasure.map (fun x ↦ σ * x)) = σ := by
    rw [integral_map hm.aemeasurable continuous_abs.aestronglyMeasurable,
      TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, mul_neg, mul_one, abs_neg, abs_of_pos hσ]
    ring
  rw [h_rad, integral_abs_laplaceMeasure_zero hc] at hle
  exact hle

/-- Every sub-exponentially admissible Laplace scale `c` for `SE(σ^2, α)` satisfies `σ ≤ c`. -/
theorem sigma_le_of_isAdmissibleSubExp {σ α c : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hc_pos : 0 < c)
    (hc : IsAdmissibleSubExp σ α c) : σ ≤ c := by
  have hm : AEMeasurable (fun x : ℝ ↦ σ * x) TauCeti.Probability.rademacherMeasure :=
    (measurable_const.mul measurable_id).aemeasurable
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.rademacherMeasure.map (fun x ↦ σ * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  exact sigma_le_of_isConvexOrderLe_rademacher hσ hc_pos
    (hc.isConvexOrderLe (inSubExpClass_rademacher_mul σ hα))

end RademacherLowerBound

/-! ### 2. Laplace members inside `SE(σ^2, α)` (`app_se.tex:421-429`) -/

section LaplaceMemberRemark

/-- Strict monotonicity of `x ↦ -Real.log (1 - x) / x` on `(0, 1)`. -/
theorem strictMonoOn_neg_log_one_sub_div :
    StrictMonoOn (fun x : ℝ ↦ -Real.log (1 - x) / x) (Set.Ioo 0 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -Real.log (1 - x) / x) (Set.Ioo 0 1) := by
    refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ hx.1.ne'
    refine ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hx.2]
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) ((1 - x)⁻¹) x := by
    refine (hd_sub.log hx1.ne').neg.congr_deriv ?_
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t) / t)
      (((1 - x)⁻¹ * x - -Real.log (1 - x) * 1) / x ^ 2) x :=
    hd_log.div (hasDerivAt_id x) hx.1.ne'
  rw [hd.deriv]
  have hlt : Real.log ((1 - x)⁻¹) < (1 - x)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hx1) (by rw [ne_eq, inv_eq_one]; linarith [hx.1])
  rw [Real.log_inv] at hlt
  have hnum : 0 < (1 - x)⁻¹ * x - -Real.log (1 - x) * 1 := by
    have hdiff : (1 - x)⁻¹ * x = (1 - x)⁻¹ - 1 := by field_simp [hx1.ne']; ring
    linarith
  exact div_pos hnum (sq_pos_of_pos hx.1)

/-- Exact membership of a centered Laplace law `laplaceMeasure 0 b` (`0 < b`) in `SE(σ^2, α)`:
`b ≤ α * √(1 - exp (-σ^2 / (2 * α^2)))`. -/
theorem inSubExpClass_laplaceMeasure_iff {b σ α : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hα : 0 < α) :
    InSubExpClass id (σ ^ 2) α (TauCeti.Probability.laplaceMeasure 0 b) ↔
      b ≤ α * √(1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) := by
  have hw_pos : 0 < σ ^ 2 / (2 * α ^ 2) := by positivity
  have hexp_lt : Real.exp (-σ ^ 2 / (2 * α ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr hw_pos)
  have hr_arg_pos : 0 < 1 - Real.exp (-σ ^ 2 / (2 * α ^ 2)) := sub_pos.mpr hexp_lt
  have hr_lt_one : √(1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith [Real.exp_pos (-σ ^ 2 / (2 * α ^ 2))])
  constructor
  · intro h
    have hwin : |α⁻¹| ≤ α⁻¹ := by rw [abs_of_pos (inv_pos.mpr hα)]
    have hint : Integrable (fun x ↦ Real.exp (α⁻¹ * x))
        (TauCeti.Probability.laplaceMeasure 0 b) := h.integrable_exp_mul hwin
    rw [TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hb 0 α⁻¹] at hint
    have hb_lt_α : b < α := (inv_lt_inv₀ hα hb).mp hint.2
    have hmgf := h.mgf_le hwin
    rw [TauCeti.Probability.mgf_id_laplaceMeasure 0 hint, zero_mul, Real.exp_zero, one_div] at hmgf
    have hden_pos : 0 < 1 - b ^ 2 * (α⁻¹) ^ 2 := by
      have hsq : b ^ 2 * (α⁻¹) ^ 2 < 1 := by
        calc b ^ 2 * (α⁻¹) ^ 2 = (b / α) ^ 2 := by ring
          _ < 1 ^ 2 := pow_lt_pow_left₀ ((div_lt_one hα).mpr hb_lt_α) (div_nonneg hb.le hα.le)
              two_ne_zero
          _ = 1 := one_pow 2
      exact sub_pos.mpr hsq
    have hexp_le : Real.exp (-σ ^ 2 / (2 * α ^ 2)) ≤ 1 - b ^ 2 * (α⁻¹) ^ 2 := by
      have hmgf' : (1 - b ^ 2 * (α⁻¹) ^ 2)⁻¹ ≤ (Real.exp (-(σ ^ 2 * (α⁻¹) ^ 2 / 2)))⁻¹ := by
        simpa [Real.exp_neg] using hmgf
      exact ((inv_le_inv₀ hden_pos (Real.exp_pos _)).mp hmgf').trans_eq' (by congr 1; ring)
    have hsq_le : b ^ 2 ≤ α ^ 2 * (1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) := by
      have hdiv_le : b ^ 2 / α ^ 2 ≤ 1 - Real.exp (-σ ^ 2 / (2 * α ^ 2)) := by
        linarith [show b ^ 2 * (α⁻¹) ^ 2 = b ^ 2 / α ^ 2 by ring]
      simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hα)).mp hdiv_le
    calc b = √(b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ ≤ √(α ^ 2 * (1 - Real.exp (-σ ^ 2 / (2 * α ^ 2)))) := Real.sqrt_le_sqrt hsq_le
      _ = α * √(1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) := by
          rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  · intro hb_le
    have hb_lt_α : b < α := hb_le.trans_lt (mul_lt_of_lt_one_right hα hr_lt_one)
    have hinv_lt : α⁻¹ < b⁻¹ := (inv_lt_inv₀ hα hb).mpr hb_lt_α
    have hmem : ∀ l : ℝ, |l| ≤ α⁻¹ → l ∈ Set.Ioo (-b⁻¹) b⁻¹ := fun l hl ↦
      ⟨by linarith [(abs_le.mp hl).1], by linarith [(abs_le.mp hl).2]⟩
    rw [inSubExpClass_iff]
    refine ⟨sq_nonneg σ, hα,
      fun l hl ↦ (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hb 0 l).mpr (hmem l hl),
      fun l hl ↦ ?_⟩
    rw [TauCeti.Probability.mgf_id_laplaceMeasure 0 (hmem l hl), zero_mul, Real.exp_zero, one_div]
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · have hl_pos : 0 < l ^ 2 := sq_pos_of_ne_zero hl0
      have hl_le : l ^ 2 ≤ (α⁻¹) ^ 2 := by
        rw [← sq_abs l]; exact pow_le_pow_left₀ (abs_nonneg l) hl 2
      have hx1_pos : 0 < b ^ 2 * l ^ 2 := mul_pos (sq_pos_of_pos hb) hl_pos
      have hx1_le_x2 : b ^ 2 * l ^ 2 ≤ b ^ 2 / α ^ 2 := by
        calc b ^ 2 * l ^ 2 ≤ b ^ 2 * (α⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hl_le (sq_nonneg b)
          _ = b ^ 2 / α ^ 2 := by ring
      have hx2_lt : b ^ 2 / α ^ 2 < 1 := by
        rw [← div_pow]
        simpa using pow_lt_pow_left₀ ((div_lt_one hα).mpr hb_lt_α)
          (div_nonneg hb.le hα.le) two_ne_zero
      have hx1_mem : b ^ 2 * l ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1_pos, hx1_le_x2.trans_lt hx2_lt⟩
      have hx2_mem : b ^ 2 / α ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (sq_pos_of_pos hb) (sq_pos_of_pos hα), hx2_lt⟩
      have hmul := mul_le_mul_of_nonneg_left
        (strictMonoOn_neg_log_one_sub_div.monotoneOn hx1_mem hx2_mem hx1_le_x2) hx1_pos.le
      rw [show b ^ 2 * l ^ 2 * (-Real.log (1 - b ^ 2 * l ^ 2) / (b ^ 2 * l ^ 2)) =
            -Real.log (1 - b ^ 2 * l ^ 2) by field_simp [hx1_pos.ne'],
        show b ^ 2 * l ^ 2 * (-Real.log (1 - b ^ 2 / α ^ 2) / (b ^ 2 / α ^ 2)) =
            (α ^ 2 * l ^ 2) * (-Real.log (1 - b ^ 2 / α ^ 2)) by field_simp [hb.ne', hα.ne']]
        at hmul
      have hb_sq : b ^ 2 ≤ α ^ 2 * (1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) := by
        have h := pow_le_pow_left₀ hb.le hb_le 2
        rwa [mul_pow, Real.sq_sqrt hr_arg_pos.le] at h
      have hexp_le : Real.exp (-σ ^ 2 / (2 * α ^ 2)) ≤ 1 - b ^ 2 / α ^ 2 := by
        have hdiv := (div_le_iff₀ (sq_pos_of_pos hα)).mpr (hb_sq.trans_eq (mul_comm _ _)); linarith
      have hlog_le : -Real.log (1 - b ^ 2 / α ^ 2) ≤ σ ^ 2 / (2 * α ^ 2) := by
        have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp, neg_div] at hlog; linarith
      have hlog_bound : -Real.log (1 - b ^ 2 * l ^ 2) ≤ σ ^ 2 * l ^ 2 / 2 :=
        hmul.trans ((mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq
          (by field_simp [hα.ne']))
      have hden_pos : 0 < 1 - b ^ 2 * l ^ 2 := sub_pos.mpr hx1_mem.2
      have hexp_lower : Real.exp (-(σ ^ 2 * l ^ 2 / 2)) ≤ 1 - b ^ 2 * l ^ 2 := by
        have hexp := Real.exp_le_exp.mpr (by linarith : -(σ ^ 2 * l ^ 2 / 2) ≤
          Real.log (1 - b ^ 2 * l ^ 2))
        rwa [Real.exp_log hden_pos] at hexp
      have hinv := (inv_le_inv₀ hden_pos (Real.exp_pos _)).mpr hexp_lower
      rwa [← Real.exp_neg, neg_neg] at hinv

/-- Upper bound `α * √(1 - exp (-σ^2 / (2 * α^2))) ≤ σ / √2` (`app_se.tex:428`). -/
theorem mul_sqrt_one_sub_exp_le_sigma_div_sqrt_two {σ α : ℝ} (hσ : 0 ≤ σ) (hα : 0 < α) :
    α * √(1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) ≤ σ / √2 := by
  have h1 : 1 - Real.exp (-σ ^ 2 / (2 * α ^ 2)) ≤ σ ^ 2 / (2 * α ^ 2) := by
    calc 1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))
        ≤ -(-σ ^ 2 / (2 * α ^ 2)) := by linarith [Real.add_one_le_exp (-σ ^ 2 / (2 * α ^ 2))]
      _ = σ ^ 2 / (2 * α ^ 2) := by ring
  have hsq : α ^ 2 * (1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) ≤ (σ / √2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
    refine hmul.trans_eq ?_
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hα.ne']
  calc α * √(1 - Real.exp (-σ ^ 2 / (2 * α ^ 2)))
      = √(α ^ 2 * (1 - Real.exp (-σ ^ 2 / (2 * α ^ 2)))) := by
          rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
    _ ≤ √((σ / √2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = σ / √2 := Real.sqrt_sq (div_nonneg hσ (Real.sqrt_nonneg 2))

/-- Strict upper bound `α * √(1 - exp (-σ^2 / (2 * α^2))) < σ` (`app_se.tex:428`), showing that
Laplace members in `SE(σ^2, α)` force strictly less than the Rademacher bound `σ`. -/
theorem mul_sqrt_one_sub_exp_lt_sigma {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    α * √(1 - Real.exp (-σ ^ 2 / (2 * α ^ 2))) < σ := by
  have hsqrt : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact (mul_sqrt_one_sub_exp_le_sigma_div_sqrt_two hσ.le hα).trans_lt (div_lt_self hσ hsqrt)

end LaplaceMemberRemark

/-! ### 3. Optimal scale of a fixed two-point law (`lem:single`) -/

section TwoPointOptimalScale

/-- Necessity direction of `lem:single`: if `twoPointLaw p ν ≤cx laplaceMeasure 0 c` (`c > 0`,
`p ∈ (0, 1/2]`, `ν > 0`), then `(1 - p) * ν / (1 + log (1 / (2 * p))) ≤ c`. -/
theorem le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure {p ν c : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hν : 0 < ν) (hc : 0 < c)
    (h : IsConvexOrderLe (twoPointLaw p ν) (TauCeti.Probability.laplaceMeasure 0 c)) :
    (1 - p) * ν / (1 + Real.log (1 / (2 * p))) ≤ c := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hc 0
  have hp0 : 0 < p := hp.1
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp.2.trans (by norm_num)⟩
  have hlog_nn : 0 ≤ Real.log (1 / (2 * p)) :=
    Real.log_nonneg ((one_le_div (by linarith [hp0] : 0 < 2 * p)).mpr (by linarith [hp.2]))
  let tp : ℝ := c * Real.log (1 / (2 * p))
  have htp_nn : 0 ≤ tp := mul_nonneg hc.le hlog_nn
  have hstop : callPriceMeasure (twoPointLaw p ν) tp ≤
      callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) tp :=
    (isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le.mp h).2.2.2 tp
  have hY : p * ((1 - p) * ν - tp) ≤ callPriceMeasure (twoPointLaw p ν) tp := by
    rw [callPriceMeasure_twoPointLaw_eq hp_Icc hν.le tp]
    exact le_max_right _ _
  have hL : callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) tp = c * p := by
    rw [callPriceMeasure_laplaceMeasure_eq hc htp_nn]
    have hdiv : -tp / c = -Real.log (1 / (2 * p)) := by
      simp only [tp]; field_simp [hc.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (2 * p)), one_div, inv_inv]
    ring
  have hlin : p * ((1 - p) * ν - tp) ≤ c * p := hY.trans (hstop.trans_eq hL)
  have hlin' : (1 - p) * ν - c * Real.log (1 / (2 * p)) ≤ c :=
    le_of_mul_le_mul_left (hlin.trans_eq (mul_comm c p)) hp0
  have hpos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp0 hp.2
  exact (div_le_iff₀ hpos).mpr (by linarith)

/-- Characterization of Laplace convex-order domination of a fixed two-point law (`lem:single`):
for `p ∈ (0, 1/2]`, `ν > 0`, `c > 0`, `twoPointLaw p ν ≤cx laplaceMeasure 0 c` holds iff
`(1 - p) * ν / (1 + log (1 / (2 * p))) ≤ c`. -/
theorem isConvexOrderLe_twoPointLaw_laplaceMeasure_iff {p ν c : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hν : 0 < ν) (hc : 0 < c) :
    IsConvexOrderLe (twoPointLaw p ν) (TauCeti.Probability.laplaceMeasure 0 c) ↔
      (1 - p) * ν / (1 + Real.log (1 / (2 * p))) ≤ c := by
  refine ⟨le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure hp hν hc, fun hle ↦ ?_⟩
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hc 0
  rw [isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le]
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.trans (by norm_num)⟩
  refine ⟨integrable_twoPointLaw p ν id, TauCeti.Probability.integrable_id_laplaceMeasure 0,
    ?_, fun t ↦ ?_⟩
  · rw [integral_id_twoPointLaw hp_Icc ν, TauCeti.Probability.integral_id_laplaceMeasure hc 0]
  · rw [callPriceMeasure_twoPointLaw_eq hp_Icc hν.le t]
    refine max_le (callPriceMeasure_laplaceMeasure_ge_max hc t).1 ?_
    have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
    have htan_pos : 0 < tangentFun p := tangentFun_pos hp.1 hp.2
    have hid : p * ((1 - p) * ν - t) =
        ((1 - p) * ν / (1 + Real.log (1 / (2 * p)))) * tangentFun p - p * t := by
      rw [tangentFun_apply, mul_comm p (1 + Real.log (1 / (2 * p))), ← mul_assoc,
        div_mul_cancel₀ _ hden_pos.ne']
      ring
    rw [hid]
    calc ((1 - p) * ν / (1 + Real.log (1 / (2 * p)))) * tangentFun p - p * t
        ≤ c * tangentFun p - p * t :=
          sub_le_sub_right (mul_le_mul_of_nonneg_right hle htan_pos.le) (p * t)
      _ ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t :=
          callPriceMeasure_laplaceMeasure_ge_tangentFun hc hp t

/-- Attainment in `lem:single`: `twoPointLaw p ν` is dominated in convex order by
`laplaceMeasure 0 ((1 - p) * ν / (1 + log (1 / (2 * p))))`. -/
theorem twoPointLaw_isConvexOrderLe_laplaceMeasure {p ν : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hν : 0 < ν) :
    IsConvexOrderLe (twoPointLaw p ν)
      (TauCeti.Probability.laplaceMeasure 0 ((1 - p) * ν / (1 + Real.log (1 / (2 * p))))) := by
  have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
  have hc_pos : 0 < (1 - p) * ν / (1 + Real.log (1 / (2 * p))) :=
    div_pos (mul_pos (sub_pos.mpr (by linarith [hp.2])) hν) hden_pos
  exact (isConvexOrderLe_twoPointLaw_laplaceMeasure_iff hp hν hc_pos).mpr le_rfl

/-- Least element characterization of the optimal Laplace scale for `twoPointLaw p ν`
(`lem:single`). -/
theorem isLeast_twoPointLaw_isConvexOrderLe_laplaceMeasure {p ν : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hν : 0 < ν) :
    IsLeast {c : ℝ | 0 < c ∧ IsConvexOrderLe (twoPointLaw p ν)
        (TauCeti.Probability.laplaceMeasure 0 c)}
      ((1 - p) * ν / (1 + Real.log (1 / (2 * p)))) := by
  have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2
  have hc_pos : 0 < (1 - p) * ν / (1 + Real.log (1 / (2 * p))) :=
    div_pos (mul_pos (sub_pos.mpr (by linarith [hp.2])) hν) hden_pos
  refine ⟨⟨hc_pos, twoPointLaw_isConvexOrderLe_laplaceMeasure hp hν⟩, fun c ⟨hc, hcx⟩ ↦ ?_⟩
  exact le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure hp hν hc hcx

/-- Infimum formula for the optimal Laplace scale of a fixed two-point law (`lem:single`):
`inf {c > 0 : twoPointLaw p ν ≤cx laplaceMeasure 0 c} = (1 - p) * ν / (1 + log (1 / (2 * p)))`. -/
theorem sInf_twoPointLaw_isConvexOrderLe_laplaceMeasure {p ν : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hν : 0 < ν) :
    sInf {c : ℝ | 0 < c ∧ IsConvexOrderLe (twoPointLaw p ν)
        (TauCeti.Probability.laplaceMeasure 0 c)} =
      (1 - p) * ν / (1 + Real.log (1 / (2 * p))) :=
  (isLeast_twoPointLaw_isConvexOrderLe_laplaceMeasure hp hν).csInf_eq

end TwoPointOptimalScale

/-! ### 4. Exact-window symmetric edge member (`prop:edge`) -/

section EdgeMember

/-- Normalization constant `N_a = ∑_{n ≥ 1} n^{-4} exp(-n / a)` for `edgeMeasure a`. -/
noncomputable def edgeNorm (a : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (-(n + 1 : ℝ) / a)

/-- Normalized weight `q_{n+1} = N_a^{-1} (n + 1)^{-4} exp(-(n + 1) / a)` for `n : ℕ`. -/
noncomputable def edgeWeight (a : ℝ) (n : ℕ) : ℝ :=
  (edgeNorm a)⁻¹ * (((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (-(n + 1 : ℝ) / a))

/-- Weighted hyperbolic second moment `κ_a = ∑_{n ≥ 1} q_n n^2 cosh (n / a)`. -/
noncomputable def edgeKappa (a : ℝ) : ℝ :=
  ∑' n : ℕ, edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a)

/-- Atom scaling `ε_a = min (1 / 2) (1 / (2 * κ_a))` keeping `edgeMeasure a` inside `SE(1, a)`. -/
noncomputable def edgeEps (a : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (1 / (2 * edgeKappa a))

/-- Explicit discrete symmetric measure (`prop:edge`) assigning mass `1 - 2 ε_a` to `0` and mass
`ε_a q_{n+1}` to each `±(n + 1)` (`n : ℕ`). -/
noncomputable def edgeMeasure (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - 2 * edgeEps a) • Measure.dirac (0 : ℝ) +
    Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (edgeEps a * edgeWeight a n) •
        (Measure.dirac (n + 1 : ℝ) + Measure.dirac (-(n + 1 : ℝ)))

theorem edgeNorm_def (a : ℝ) :
    edgeNorm a = ∑' n : ℕ, ((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (-(n + 1 : ℝ) / a) := by rfl

theorem edgeWeight_def (a : ℝ) (n : ℕ) :
    edgeWeight a n =
      (edgeNorm a)⁻¹ * (((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (-(n + 1 : ℝ) / a)) := by rfl

theorem edgeKappa_def (a : ℝ) :
    edgeKappa a =
      ∑' n : ℕ, edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a) := by rfl

theorem edgeEps_def (a : ℝ) :
    edgeEps a = min (1 / 2 : ℝ) (1 / (2 * edgeKappa a)) := by rfl

theorem edgeMeasure_def (a : ℝ) :
    edgeMeasure a = ENNReal.ofReal (1 - 2 * edgeEps a) • Measure.dirac (0 : ℝ) +
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (edgeEps a * edgeWeight a n) •
          (Measure.dirac (n + 1 : ℝ) + Measure.dirac (-(n + 1 : ℝ))) := by rfl

private lemma summable_inv_nat_add_one_pow {k : ℕ} (hk : 1 < k) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k)⁻¹ := by
  have h := (Real.summable_nat_rpow_inv.mpr (by exact_mod_cast hk : (1 : ℝ) < k)).comp_injective
    Nat.succ_injective
  simpa only [Function.comp_def, Nat.cast_succ, Real.rpow_natCast] using h

private lemma summable_edgeNorm_terms {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (-(n + 1 : ℝ) / a) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_inv_nat_add_one_pow (k := 4) (by norm_num))
  have hexp : Real.exp (-(n + 1 : ℝ) / a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ha.le)
  exact mul_le_of_le_one_right (by positivity) hexp

theorem edgeNorm_pos {a : ℝ} (ha : 0 < a) : 0 < edgeNorm a := by
  rw [edgeNorm_def]
  exact (summable_edgeNorm_terms ha).tsum_pos (fun n ↦ by positivity) 0
    (mul_pos (by norm_num) (Real.exp_pos _))

theorem edgeWeight_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < edgeWeight a n := by
  rw [edgeWeight_def]
  exact mul_pos (inv_pos.mpr (edgeNorm_pos ha)) (by positivity)

theorem summable_edgeWeight {a : ℝ} (ha : 0 < a) : Summable (edgeWeight a) := by
  have h : edgeWeight a =
      fun n : ℕ ↦ (edgeNorm a)⁻¹ * (((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (-(n + 1 : ℝ) / a)) :=
    funext (edgeWeight_def a)
  rw [h]
  exact (summable_edgeNorm_terms ha).mul_left (edgeNorm a)⁻¹

theorem tsum_edgeWeight {a : ℝ} (ha : 0 < a) : ∑' n : ℕ, edgeWeight a n = 1 := by
  simp_rw [edgeWeight_def]
  rw [tsum_mul_left, ← edgeNorm_def, inv_mul_cancel₀ (edgeNorm_pos ha).ne']

private lemma summable_edgeKappa_terms {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ ↦ edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (edgeWeight_pos ha n).le (sq_nonneg _)) (Real.cosh_pos _).le)
    (fun n ↦ ?_) ((summable_inv_nat_add_one_pow (k := 2) (by norm_num)).mul_left (edgeNorm a)⁻¹)
  have hexp_cosh : Real.exp (-(n + 1 : ℝ) / a) * Real.cosh ((n + 1 : ℝ) / a) ≤ 1 := by
    rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
    have h1 : Real.exp (-(n + 1 : ℝ) / a + (n + 1 : ℝ) / a) = 1 := by
      rw [show -(n + 1 : ℝ) / a + (n + 1 : ℝ) / a = 0 by ring, Real.exp_zero]
    have h2 : Real.exp (-(n + 1 : ℝ) / a + -((n + 1 : ℝ) / a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ (n + 1 : ℝ) / a := div_nonneg (by positivity) ha.le
        linarith [show -(n + 1 : ℝ) / a + -((n + 1 : ℝ) / a) = -(2 * ((n + 1 : ℝ) / a)) by ring])
    linarith
  have hsimp : edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a) =
      (edgeNorm a)⁻¹ * ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ *
        (Real.exp (-(n + 1 : ℝ) / a) * Real.cosh ((n + 1 : ℝ) / a)) := by
    rw [edgeWeight_def]
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hsimp]
  exact mul_le_of_le_one_right
    (mul_nonneg (inv_nonneg.mpr (edgeNorm_pos ha).le) (by positivity)) hexp_cosh

theorem edgeKappa_pos {a : ℝ} (ha : 0 < a) : 0 < edgeKappa a := by
  rw [edgeKappa_def]
  exact (summable_edgeKappa_terms ha).tsum_pos
    (fun n ↦ mul_nonneg (mul_nonneg (edgeWeight_pos ha n).le (sq_nonneg _)) (Real.cosh_pos _).le)
    0 (mul_pos (mul_pos (edgeWeight_pos ha 0) (by norm_num)) (Real.cosh_pos _))

theorem edgeEps_pos {a : ℝ} (ha : 0 < a) : 0 < edgeEps a :=
  lt_min (by norm_num) (one_div_pos.mpr (mul_pos two_pos (edgeKappa_pos ha)))

theorem edgeEps_le_half (a : ℝ) : edgeEps a ≤ 1 / 2 := min_le_left _ _

theorem edgeEps_mul_edgeKappa_le_half {a : ℝ} (ha : 0 < a) : edgeEps a * edgeKappa a ≤ 1 / 2 := by
  have hκ := edgeKappa_pos ha
  calc edgeEps a * edgeKappa a ≤ (1 / (2 * edgeKappa a)) * edgeKappa a :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hκ.le
    _ = 1 / 2 := by field_simp [hκ.ne']

/-- For `a > 0`, `edgeMeasure a` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_edgeMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (edgeMeasure a) := by
  refine ⟨?_⟩
  rw [edgeMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, Measure.sum_apply _ MeasurableSet.univ]
  have hsum : (∑' n : ℕ, (ENNReal.ofReal (edgeEps a * edgeWeight a n) •
        (Measure.dirac (n + 1 : ℝ) + Measure.dirac (-(n + 1 : ℝ)))) Set.univ) =
      ENNReal.ofReal (2 * edgeEps a) := by
    have hpt : (fun n : ℕ ↦ (ENNReal.ofReal (edgeEps a * edgeWeight a n) •
          (Measure.dirac (n + 1 : ℝ) + Measure.dirac (-(n + 1 : ℝ)))) Set.univ) =
        fun n ↦ ENNReal.ofReal (2 * edgeEps a * edgeWeight a n) := by
      ext n
      simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul]
      rw [one_add_one_eq_two, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (mul_nonneg (edgeEps_pos ha).le (edgeWeight_pos ha n).le)]
      congr 1; ring
    rw [hpt, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (mul_nonneg two_pos.le (edgeEps_pos ha).le) (edgeWeight_pos ha n).le)
        ((summable_edgeWeight ha).mul_left (2 * edgeEps a)),
      tsum_mul_left, tsum_edgeWeight ha, mul_one]
  rw [hsum, ← ENNReal.ofReal_add (sub_nonneg.mpr (by linarith [edgeEps_le_half a]))
    (mul_nonneg two_pos.le (edgeEps_pos ha).le)]
  norm_num

/-- Symmetry of `edgeMeasure a` under sign flip `x ↦ -x` (`prop:edge`). -/
theorem edgeMeasure_map_neg (a : ℝ) : (edgeMeasure a).map Neg.neg = edgeMeasure a := by
  rw [edgeMeasure_def, Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac' measurable_neg, neg_zero,
    Measure.map_sum measurable_neg.aemeasurable]
  congr 1
  refine Measure.sum_congr fun n ↦ ?_
  rw [Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_add _ _ measurable_neg,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]

/-- Series comparison inequality `cosh x - 1 ≤ (x ^ 2 / 2) * cosh x` (`app_se.tex:1153`),
proved from `(2 * k)! ≥ 2 * (2 * k - 2)!` for `k ≥ 1`. -/
theorem cosh_sub_one_le_sq_div_two_mul_cosh (x : ℝ) :
    Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.cosh x := by
  have hshift : HasSum (fun m : ℕ ↦ x ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ))
      (Real.cosh x - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh x)
    simpa only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, add_comm 1] using h0
  have hrhs : HasSum (fun m : ℕ ↦ x ^ 2 / 2 * (x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)))
      (x ^ 2 / 2 * Real.cosh x) := (Real.hasSum_cosh x).mul_left (x ^ 2 / 2)
  refine hasSum_le (fun m ↦ ?_) hshift hrhs
  have hfac : 2 * Nat.factorial (2 * m) ≤ Nat.factorial (2 * (m + 1)) := by
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : 2 ≤ (2 * m + 2) * (2 * m + 1) := by nlinarith
    calc 2 * Nat.factorial (2 * m)
        ≤ (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := Nat.mul_le_mul_right _ h1
      _ = (2 * m + 2) * ((2 * m + 1) * Nat.factorial (2 * m)) := by ring
  have hdiv : x ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) ≤
      x ^ (2 * (m + 1)) / (2 * (Nat.factorial (2 * m) : ℝ)) :=
    div_le_div_of_nonneg_left (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) (m + 1))
      (by positivity) (by exact_mod_cast hfac)
  refine hdiv.trans_eq ?_
  rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]; ring

private lemma cosh_mul_nat_add_one_le {a l : ℝ} (ha : 0 < a) (hl : |l| ≤ a⁻¹) (n : ℕ) :
    Real.cosh (l * (n + 1 : ℝ)) ≤ Real.cosh ((n + 1 : ℝ) / a) := by
  rw [Real.cosh_le_cosh, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
    abs_of_pos (div_pos (by positivity) ha), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

private lemma integral_exp_mul_edgeAtom {a l : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x : ℝ, Real.exp (l * x) ∂(ENNReal.ofReal (edgeEps a * edgeWeight a n) •
      (Measure.dirac (n + 1 : ℝ) + Measure.dirac (-(n + 1 : ℝ))))) =
    2 * edgeEps a * (edgeWeight a n * Real.cosh (l * (n + 1 : ℝ))) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal
      (mul_nonneg (edgeEps_pos ha).le (edgeWeight_pos ha n).le),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac _ (n + 1 : ℝ), integral_dirac _ (-(n + 1 : ℝ))]
  simp only [smul_eq_mul, mul_neg]
  rw [Real.cosh_eq]
  ring

private lemma integrable_exp_mul_edgeMeasure {a l : ℝ} (ha : 0 < a) (hl : |l| ≤ a⁻¹) :
    Integrable (fun x ↦ Real.exp (l * x)) (edgeMeasure a) := by
  rw [edgeMeasure_def, integrable_add_measure]
  refine ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integrable_sum_measure_iff]
  refine ⟨fun n ↦ ((integrable_dirac (by simp)).add_measure
      (integrable_dirac (by simp))).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have hnorm_pt : ∀ n : ℕ,
      (∫ x : ℝ, ‖Real.exp (l * x)‖ ∂(ENNReal.ofReal (edgeEps a * edgeWeight a n) •
        (Measure.dirac (n + 1 : ℝ) + Measure.dirac (-(n + 1 : ℝ))))) =
      2 * edgeEps a * (edgeWeight a n * Real.cosh (l * (n + 1 : ℝ))) := fun n ↦ by
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact integral_exp_mul_edgeAtom ha n
  simp_rw [hnorm_pt]
  refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg two_pos.le (edgeEps_pos ha).le)
        (mul_nonneg (edgeWeight_pos ha n).le (Real.cosh_pos _).le))
      (fun n ↦ ?_) ((summable_edgeKappa_terms ha).mul_left (2 * edgeEps a))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
  have hcosh2 : Real.cosh (l * (n + 1 : ℝ)) ≤
      (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a) :=
    (cosh_mul_nat_add_one_le ha hl n).trans (le_mul_of_one_le_left (Real.cosh_pos _).le hsq)
  calc 2 * edgeEps a * (edgeWeight a n * Real.cosh (l * (n + 1 : ℝ)))
      ≤ 2 * edgeEps a * (edgeWeight a n * ((n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcosh2 (edgeWeight_pos ha n).le)
          (mul_nonneg two_pos.le (edgeEps_pos ha).le)
    _ = 2 * edgeEps a * (edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a)) := by
        ring

private lemma mgf_id_edgeMeasure {a l : ℝ} (ha : 0 < a) (hl : |l| ≤ a⁻¹) :
    mgf id (edgeMeasure a) l =
      1 + 2 * edgeEps a * ∑' n : ℕ, edgeWeight a n * (Real.cosh (l * (n + 1 : ℝ)) - 1) := by
  have hint := integrable_exp_mul_edgeMeasure ha hl
  rw [mgf]
  simp only [id_eq]
  rw [edgeMeasure_def] at hint ⊢
  rw [integrable_add_measure] at hint
  rw [integral_add_measure hint.1 hint.2, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by linarith [edgeEps_le_half a])),
    integral_dirac _ (0 : ℝ), integral_sum_measure hint.2]
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one]
  simp_rw [integral_exp_mul_edgeAtom ha]
  have hsum_cosh : Summable fun n : ℕ ↦ edgeWeight a n * Real.cosh (l * (n + 1 : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (edgeWeight_pos ha n).le (Real.cosh_pos _).le)
      (fun n ↦ ?_) (summable_edgeKappa_terms ha)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsq : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
    calc edgeWeight a n * Real.cosh (l * (n + 1 : ℝ))
        ≤ edgeWeight a n * ((n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a)) :=
          mul_le_mul_of_nonneg_left
            ((cosh_mul_nat_add_one_le ha hl n).trans
              (le_mul_of_one_le_left (Real.cosh_pos _).le hsq))
            (edgeWeight_pos ha n).le
      _ = edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a) := by ring
  have hsub : (∑' n : ℕ, edgeWeight a n * (Real.cosh (l * (n + 1 : ℝ)) - 1)) =
      (∑' n : ℕ, edgeWeight a n * Real.cosh (l * (n + 1 : ℝ))) - 1 := by
    simp_rw [mul_sub, mul_one]
    rw [Summable.tsum_sub hsum_cosh (summable_edgeWeight ha), tsum_edgeWeight ha]
  rw [tsum_mul_left, hsub]
  ring

/-- Membership of `edgeMeasure a` in `SE(1, a)` for every `a > 0` (`prop:edge`). -/
theorem inSubExpClass_edgeMeasure {a : ℝ} (ha : 0 < a) :
    InSubExpClass id 1 a (edgeMeasure a) := by
  rw [inSubExpClass_iff]
  refine ⟨zero_le_one, ha, fun l hl ↦ integrable_exp_mul_edgeMeasure ha hl, fun l hl ↦ ?_⟩
  rw [mgf_id_edgeMeasure ha hl, one_mul]
  have hsum_le : (∑' n : ℕ, edgeWeight a n * (Real.cosh (l * (n + 1 : ℝ)) - 1)) ≤
      l ^ 2 / 2 * edgeKappa a := by
    have hterm_le : ∀ n : ℕ, edgeWeight a n * (Real.cosh (l * (n + 1 : ℝ)) - 1) ≤
        l ^ 2 / 2 * (edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a)) := fun n ↦ by
      calc edgeWeight a n * (Real.cosh (l * (n + 1 : ℝ)) - 1)
          ≤ edgeWeight a n * ((l * (n + 1 : ℝ)) ^ 2 / 2 * Real.cosh (l * (n + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (cosh_sub_one_le_sq_div_two_mul_cosh _)
              (edgeWeight_pos ha n).le
        _ ≤ edgeWeight a n * ((l * (n + 1 : ℝ)) ^ 2 / 2 * Real.cosh ((n + 1 : ℝ) / a)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (cosh_mul_nat_add_one_le ha hl n) (by positivity))
              (edgeWeight_pos ha n).le
        _ = l ^ 2 / 2 * (edgeWeight a n * (n + 1 : ℝ) ^ 2 * Real.cosh ((n + 1 : ℝ) / a)) := by
            ring
    have hs_lhs : Summable fun n : ℕ ↦ edgeWeight a n * (Real.cosh (l * (n + 1 : ℝ)) - 1) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (edgeWeight_pos ha n).le (sub_nonneg.mpr (Real.one_le_cosh _)))
        hterm_le ((summable_edgeKappa_terms ha).mul_left (l ^ 2 / 2))
    rw [edgeKappa_def, ← tsum_mul_left]
    exact hs_lhs.tsum_le_tsum hterm_le ((summable_edgeKappa_terms ha).mul_left (l ^ 2 / 2))
  have hbound : 1 + 2 * edgeEps a * ∑' n : ℕ,
        edgeWeight a n * (Real.cosh (l * (n + 1 : ℝ)) - 1) ≤ 1 + l ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg two_pos.le (edgeEps_pos ha).le)
    have h2 : 2 * edgeEps a * (l ^ 2 / 2 * edgeKappa a) ≤ 1 / 2 * l ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right (edgeEps_mul_edgeKappa_le_half ha) (sq_nonneg l)
      linarith
    linarith
  exact hbound.trans (by linarith [Real.add_one_le_exp (l ^ 2 / 2)])

private lemma lintegral_exp_mul_edgeMeasure_eq_top_of_inv_lt {a l : ℝ} (ha : 0 < a)
    (hl : a⁻¹ < l) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂edgeMeasure a = ⊤ := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (l * x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id).exp
  rw [edgeMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' 0 hm,
    lintegral_sum_measure]
  simp only [smul_eq_mul, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' _ hm]
  set δ : ℝ := l - a⁻¹
  have hδ : 0 < δ := sub_pos.mpr hl
  set c₀ : ℝ := edgeEps a * (edgeNorm a)⁻¹ * (δ ^ 5 / 120)
  have hc₀ : 0 < c₀ :=
    mul_pos (mul_pos (edgeEps_pos ha) (inv_pos.mpr (edgeNorm_pos ha))) (by positivity)
  have hterm_ge : ∀ n : ℕ, ENNReal.ofReal c₀ ≤
      ENNReal.ofReal (edgeEps a * edgeWeight a n) *
        (ENNReal.ofReal (Real.exp (l * (n + 1 : ℝ))) +
          ENNReal.ofReal (Real.exp (l * -(n + 1 : ℝ)))) := fun n ↦ by
    have hn_ge : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : δ ^ 5 / 120 * (n + 1 : ℝ) ^ 4 ≤ Real.exp (δ * (n + 1 : ℝ)) := by
      have hexp_ge := Real.pow_div_factorial_le_exp (δ * (n + 1 : ℝ)) (by positivity) 5
      have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
      have hmul : (δ * (n + 1 : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) =
          (δ ^ 5 / 120 * (n + 1 : ℝ) ^ 4) * (n + 1 : ℝ) := by rw [h5]; ring
      exact (le_mul_of_one_le_right (by positivity) hn_ge).trans (hmul ▸ hexp_ge)
    have hinv_pow : δ ^ 5 / 120 ≤ ((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (δ * (n + 1 : ℝ)) := by
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      calc δ ^ 5 / 120 = ((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * (δ ^ 5 / 120 * (n + 1 : ℝ) ^ 4) := by
            field_simp
        _ ≤ ((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (δ * (n + 1 : ℝ)) := by gcongr
    have hweight_exp : edgeWeight a n * Real.exp (l * (n + 1 : ℝ)) =
        (edgeNorm a)⁻¹ * (((n + 1 : ℝ) ^ (4 : ℕ))⁻¹ * Real.exp (δ * (n + 1 : ℝ))) := by
      rw [edgeWeight_def, mul_assoc, mul_assoc]
      congr 2; rw [← Real.exp_add]; congr 1; simp only [δ]; ring
    have hreal_le : c₀ ≤ edgeEps a * edgeWeight a n * Real.exp (l * (n + 1 : ℝ)) := by
      rw [mul_assoc, hweight_exp]
      dsimp only [c₀]
      rw [mul_assoc (edgeEps a)]
      have hε := (edgeEps_pos ha).le
      have hN := inv_nonneg.mpr (edgeNorm_pos ha).le
      gcongr
    calc ENNReal.ofReal c₀
        ≤ ENNReal.ofReal (edgeEps a * edgeWeight a n * Real.exp (l * (n + 1 : ℝ))) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (edgeEps a * edgeWeight a n) *
            ENNReal.ofReal (Real.exp (l * (n + 1 : ℝ))) :=
          ENNReal.ofReal_mul (mul_nonneg (edgeEps_pos ha).le (edgeWeight_pos ha n).le)
      _ ≤ ENNReal.ofReal (edgeEps a * edgeWeight a n) *
            (ENNReal.ofReal (Real.exp (l * (n + 1 : ℝ))) +
              ENNReal.ofReal (Real.exp (l * -(n + 1 : ℝ)))) := by
          gcongr; exact le_self_add
  have htsum_top : (∑' n : ℕ, ENNReal.ofReal (edgeEps a * edgeWeight a n) *
      (ENNReal.ofReal (Real.exp (l * (n + 1 : ℝ))) +
        ENNReal.ofReal (Real.exp (l * -(n + 1 : ℝ))))) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₀).ne' (α := ℕ)]
    exact tsum_le_tsum hterm_ge
  rw [htsum_top, add_top]

/-- Blow-up outside the frequency window (`prop:edge`): for `a > 0` and `|l| > a⁻¹`,
`∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂(edgeMeasure a) = ⊤`. -/
theorem lintegral_exp_mul_edgeMeasure_eq_top {a l : ℝ} (ha : 0 < a) (hl : a⁻¹ < |l|) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂edgeMeasure a = ⊤ := by
  rcases lt_abs.mp hl with hl_pos | hl_neg
  · exact lintegral_exp_mul_edgeMeasure_eq_top_of_inv_lt ha hl_pos
  · calc ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂edgeMeasure a
        = ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂((edgeMeasure a).map Neg.neg) := by
            rw [edgeMeasure_map_neg]
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-l * x)) ∂edgeMeasure a := by
            rw [lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (l * x)))
              (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id).exp)
              measurable_neg]
            refine lintegral_congr fun x ↦ ?_
            rw [mul_neg, neg_mul]
      _ = ⊤ := lintegral_exp_mul_edgeMeasure_eq_top_of_inv_lt ha hl_neg

/-- Non-integrability of `x ↦ exp (l * x)` against `edgeMeasure a` for `|l| > a⁻¹`
(`prop:edge`). -/
theorem not_integrable_exp_mul_edgeMeasure {a l : ℝ} (ha : 0 < a) (hl : a⁻¹ < |l|) :
    ¬Integrable (fun x ↦ Real.exp (l * x)) (edgeMeasure a) := by
  intro hint
  have hfin := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  rw [lintegral_exp_mul_edgeMeasure_eq_top ha hl] at hfin
  exact ENNReal.ofReal_ne_top hfin

/-- Universal window obstruction (`prop:edge`): any probability measure `W` dominating every
member of `SE(1, a)` in convex order has `∫⁻ y, exp (l * y) ∂W = ⊤` (and non-integrable
`exp (l * ·)`) for every `|l| > a⁻¹`. -/
theorem lintegral_exp_mul_eq_top_of_forall_inSubExpClass {a : ℝ} (ha : 0 < a) {W : Measure ℝ}
    [IsProbabilityMeasure W]
    (hW : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], InSubExpClass id 1 a μ → IsConvexOrderLe μ W)
    {l : ℝ} (hl : a⁻¹ < |l|) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (l * y)) ∂W = ⊤ := by
  have : IsProbabilityMeasure (edgeMeasure a) := isProbabilityMeasure_edgeMeasure ha
  have hcx : IsConvexOrderLe (edgeMeasure a) W := hW (edgeMeasure a) (inSubExpClass_edgeMeasure ha)
  have hle := lintegral_exp_mul_le_of_isConvexOrderLe hcx l
  rw [lintegral_exp_mul_edgeMeasure_eq_top ha hl] at hle
  exact top_le_iff.mp hle

/-- Non-integrability counterpart of `lintegral_exp_mul_eq_top_of_forall_inSubExpClass`
(`prop:edge`). -/
theorem not_integrable_exp_mul_of_forall_inSubExpClass {a : ℝ} (ha : 0 < a) {W : Measure ℝ}
    [IsProbabilityMeasure W]
    (hW : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], InSubExpClass id 1 a μ → IsConvexOrderLe μ W)
    {l : ℝ} (hl : a⁻¹ < |l|) :
    ¬Integrable (fun y ↦ Real.exp (l * y)) W := by
  intro hint
  have hfin := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  rw [lintegral_exp_mul_eq_top_of_forall_inSubExpClass ha hW hl] at hfin
  exact ENNReal.ofReal_ne_top hfin

/-- Scale lower bound from `edgeMeasure a` against a centered Laplace benchmark (`prop:edge`):
if `0 < a`, `0 < c`, and `edgeMeasure a ≤cx laplaceMeasure 0 c`, then `a ≤ c`. -/
theorem le_of_isConvexOrderLe_edgeMeasure_laplaceMeasure {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : IsConvexOrderLe (edgeMeasure a) (TauCeti.Probability.laplaceMeasure 0 c)) : a ≤ c := by
  have : IsProbabilityMeasure (edgeMeasure a) := isProbabilityMeasure_edgeMeasure ha
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hc 0
  by_contra hlt
  have hca : c < a := lt_of_not_ge hlt
  have hinv : a⁻¹ < c⁻¹ := (inv_lt_inv₀ ha hc).mpr hca
  let l : ℝ := (a⁻¹ + c⁻¹) / 2
  have hl_pos : 0 < l := by positivity
  have hl_gt : a⁻¹ < |l| := by rw [abs_of_pos hl_pos]; dsimp only [l]; linarith
  have hl_mem : l ∈ Set.Ioo (-c⁻¹) c⁻¹ :=
    ⟨by dsimp only [l]; linarith [inv_pos.mpr ha, inv_pos.mpr hc], by dsimp only [l]; linarith⟩
  have hL_int : Integrable (fun y ↦ Real.exp (l * y)) (TauCeti.Probability.laplaceMeasure 0 c) :=
    (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hc 0 l).mpr hl_mem
  have h_edge_int := (mgf_le_of_isConvexOrderLe h hL_int).1
  exact not_integrable_exp_mul_edgeMeasure ha hl_gt h_edge_int

/-- Any admissible Laplace scale `c` for `SE(1, a)` satisfies `a ≤ c` (`prop:edge`). -/
theorem le_of_isAdmissibleSubExp_one {a c : ℝ} (ha : 0 < a) (hc_pos : 0 < c)
    (hc : IsAdmissibleSubExp 1 a c) : a ≤ c := by
  have : IsProbabilityMeasure (edgeMeasure a) := isProbabilityMeasure_edgeMeasure ha
  have hcx : IsConvexOrderLe ((edgeMeasure a).map id) (TauCeti.Probability.laplaceMeasure 0 c) := by
    have h1 := inSubExpClass_edgeMeasure ha
    rw [← one_pow 2] at h1
    exact hc.isConvexOrderLe h1
  rw [Measure.map_id] at hcx
  exact le_of_isConvexOrderLe_edgeMeasure_laplaceMeasure ha hc_pos hcx

end EdgeMember

end Papers.arxiv_2609_02398
